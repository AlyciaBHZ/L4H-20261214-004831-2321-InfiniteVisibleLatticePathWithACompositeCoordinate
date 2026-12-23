import Erdos1212Kernel.Part006
import Erdos1212Kernel.Part023
import Erdos1212Kernel.Part024
import Erdos1212Kernel.Part025
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Erdos1212Kernel.IwaniecPaperSupportFinite -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def iwaniecPaperFiniteSupport (rank : Nat) (level z : Real) : Finset (List Nat) := by
  classical
  exact (iwaniecOrderedFactorSublists (iwaniecStrictPrimePool z)).filter fun xs =>
    xs.length ≤ rank ∧ iwaniecCubicRealAdmissible (if Even rank then 1 else 0) level xs ∧
      (xs.prod : Real) < level

theorem iwaniecPaperFiniteSupport_card (rank : Nat) (level z : Real) :
    (iwaniecPaperFiniteSupport rank level z).card = iwaniecPaperSupportCount rank level z := by
  classical
  have hmap : (iwaniecPaperFiniteSupport rank level z : Set (List Nat)).MapsTo List.length
      (Finset.range (rank + 1)) := by
    intro xs hxs
    have hlen := (Finset.mem_filter.mp hxs).2.1
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  unfold iwaniecPaperSupportCount
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ rank := by have hh := Finset.mem_range.mp hk; omega
  let factors := iwaniecDescendingFactors (iwaniecStrictPrimePool z)
  let pred := fun xs : List Nat => decide
    (iwaniecCubicRealAdmissible (if Even rank then 1 else 0) level xs ∧ (xs.prod : Real) < level)
  have hset : (iwaniecPaperFiniteSupport rank level z).filter (fun xs => xs.length = k) =
      ((factors.sublistsLen k).filter pred).toFinset := by
    ext xs
    simp only [iwaniecPaperFiniteSupport, Finset.mem_filter, mem_iwaniecOrderedFactorSublists,
      List.mem_toFinset, List.mem_filter, List.mem_sublistsLen, pred, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hsub, hlen, hadm, hprod⟩, hlength⟩
      exact ⟨⟨hsub, hlength⟩, hadm, hprod⟩
    · rintro ⟨⟨hsub, hlength⟩, hadm, hprod⟩
      exact ⟨⟨hsub, by omega, hadm, hprod⟩, hlength⟩
  rw [hset]
  have hnodup : factors.Nodup := Finset.sort_nodup _ _
  exact List.toFinset_card_of_nodup ((List.nodup_sublistsLen k hnodup).filter pred)

theorem iwaniecPaperFiniteSupport_prod_injOn (rank : Nat) (level z : Real) :
    Set.InjOn List.prod (iwaniecPaperFiniteSupport rank level z : Set (List Nat)) := by
  classical
  intro xs hxs ys hys hprod
  have hxsub := mem_iwaniecOrderedFactorSublists.mp (Finset.mem_filter.mp hxs).1
  have hysub := mem_iwaniecOrderedFactorSublists.mp (Finset.mem_filter.mp hys).1
  have hxn : xs.Nodup := (Finset.sort_nodup (iwaniecStrictPrimePool z) (fun a b : Nat => b ≤ a)).sublist hxsub
  have hyn : ys.Nodup := (Finset.sort_nodup (iwaniecStrictPrimePool z) (fun a b : Nat => b ≤ a)).sublist hysub
  have hxp : ∀ p ∈ xs.toFinset, p.Prime := by
    intro p hp
    have hpList : p ∈ xs := List.mem_toFinset.mp hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by
      simpa only [iwaniecDescendingFactors, Finset.mem_sort] using hxsub.subset hpList
    exact (mem_iwaniecStrictPrimePool.mp hpPool).1
  have hyp : ∀ p ∈ ys.toFinset, p.Prime := by
    intro p hp
    have hpList : p ∈ ys := List.mem_toFinset.mp hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by
      simpa only [iwaniecDescendingFactors, Finset.mem_sort] using hysub.subset hpList
    exact (mem_iwaniecStrictPrimePool.mp hpPool).1
  have hprodX : xs.toFinset.prod id = xs.prod := by simpa using List.prod_toFinset id hxn
  have hprodY : ys.toFinset.prod id = ys.prod := by simpa using List.prod_toFinset id hyn
  have hset : xs.toFinset = ys.toFinset := by
    calc
      _ = (xs.toFinset.prod id).primeFactors := by simpa using (Nat.primeFactors_prod hxp).symm
      _ = (ys.toFinset.prod id).primeFactors := by rw [hprodX, hprodY, hprod]
      _ = _ := by simpa using Nat.primeFactors_prod hyp
  rw [← iwaniecDescendingFactors_toFinset_of_orderedSublist hxsub,
    ← iwaniecDescendingFactors_toFinset_of_orderedSublist hysub, hset]

theorem iwaniecPaperSupportCount_le_floor (rank : Nat) {level z : Real} (hy : 1 < level) :
    iwaniecPaperSupportCount rank level z ≤ Nat.floor level := by
  classical
  let S := iwaniecPaperFiniteSupport rank level z
  have hsub : S.image List.prod ⊆ Finset.Icc 1 (Nat.floor level) := by
    intro n hn
    obtain ⟨xs, hxs, rfl⟩ := Finset.mem_image.mp hn
    have hdata := Finset.mem_filter.mp hxs
    have hxsub := mem_iwaniecOrderedFactorSublists.mp hdata.1
    have hpos : 0 < xs.prod := by
      apply List.prod_pos
      intro p hp
      have hpPool : p ∈ iwaniecStrictPrimePool z := by
        simpa only [iwaniecDescendingFactors, Finset.mem_sort] using hxsub.subset hp
      exact (mem_iwaniecStrictPrimePool.mp hpPool).1.pos
    have hupper := (Nat.le_floor_iff (show 0 ≤ level by linarith)).mpr hdata.2.2.2.le
    exact Finset.mem_Icc.mpr ⟨hpos, hupper⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (iwaniecPaperFiniteSupport_prod_injOn rank level z)] at hcard
  simpa only [S, iwaniecPaperFiniteSupport_card, Nat.card_Icc, Nat.add_sub_cancel] using hcard

theorem iwaniecPaperSupportCount_le_level (rank : Nat) {level z : Real} (hy : 1 < level) :
    (iwaniecPaperSupportCount rank level z : Real) ≤ level := by
  exact (show (iwaniecPaperSupportCount rank level z : Real) ≤ (Nat.floor level : Real) by
    exact_mod_cast iwaniecPaperSupportCount_le_floor rank hy).trans (Nat.floor_le (by linarith))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecXiRounding -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


def iwaniecXiSplit (xi : Real) : Real := xi - xi / Real.log xi

def iwaniecXiSplitThreshold (xi : Real) : Nat := ⌈iwaniecXiSplit xi⌉₊

theorem iwaniecXiSplit_pos {xi : Real} (hxi : 1 < xi) (hlog : 1 < Real.log xi) :
    0 < iwaniecXiSplit xi := by
  unfold iwaniecXiSplit
  have hdiv : xi / Real.log xi < xi := by
    rw [div_lt_iff₀ (by linarith : 0 < Real.log xi)]
    nlinarith
  linarith

/-- Exact classification of the paper's short indices `k < xi_1`. -/
theorem iwaniecXiSplitThreshold_short_iff (xi : Real) (k : Nat) :
    k < iwaniecXiSplitThreshold xi ↔ (k : Real) < iwaniecXiSplit xi :=
  Nat.lt_ceil

theorem iwaniecXiSplitThreshold_long_iff (xi : Real) (k : Nat) :
    iwaniecXiSplitThreshold xi ≤ k ↔ iwaniecXiSplit xi ≤ (k : Real) :=
  Nat.ceil_le

theorem iwaniecXiSplitThreshold_pos {xi : Real} (hxi : 1 < xi)
    (hlog : 1 < Real.log xi) :
    0 < iwaniecXiSplitThreshold xi := Nat.ceil_pos.mpr (iwaniecXiSplit_pos hxi hlog)

theorem iwaniecXiSplitThreshold_pred_lt {xi : Real} (hxi : 1 < xi)
    (hlog : 1 < Real.log xi) :
    ((iwaniecXiSplitThreshold xi - 1 : Nat) : Real) < iwaniecXiSplit xi := by
  rw [← iwaniecXiSplitThreshold_short_iff]
  have hK := iwaniecXiSplitThreshold_pos hxi hlog
  omega

theorem iwaniecXiSplit_le_threshold (xi : Real) :
    iwaniecXiSplit xi ≤ (iwaniecXiSplitThreshold xi : Real) := Nat.le_ceil _

theorem iwaniecXiSplitThreshold_lt_add_one {xi : Real} (hxi : 1 < xi)
    (hlog : 1 < Real.log xi) :
    (iwaniecXiSplitThreshold xi : Real) < iwaniecXiSplit xi + 1 :=
  Nat.ceil_lt_add_one (iwaniecXiSplit_pos hxi hlog).le

/-- The paper's logarithm is `log (2*xi)`, not `(log xi)^2`. -/
theorem iwaniecXiSplit_ratio_bound
    {xi : Real} (hxi : 1 < xi) (hlog : 1 < Real.log xi)
    (hslack : Real.log xi ^ 2 ≤ xi * Real.log 2) :
    iwaniecXiSplit xi / (xi - 1) ≤ 1 - 1 / Real.log (2 * xi) := by
  let t := Real.log xi
  let a := Real.log 2
  have ht : 0 < t := by dsimp [t]; linarith
  have ha : 0 < a := Real.log_pos (by norm_num)
  have haOne : a ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
    dsimp [a]
    linarith
  have hats : 0 < a + t := by positivity
  have hlogMul : Real.log (2 * xi) = a + t :=
    Real.log_mul (by norm_num) (by linarith)
  have halgebra : (xi - 1) * t ≤ (xi - t) * (a + t) := by
    change t ^ 2 ≤ xi * a at hslack
    nlinarith [mul_nonneg (sub_nonneg.mpr haOne) ht.le]
  have hdivision : xi - 1 ≤ (xi / t - 1) * (a + t) := by
    have h := (le_div_iff₀ ht).2 halgebra
    have heq : ((xi - t) * (a + t)) / t = (xi / t - 1) * (a + t) := by
      field_simp
    rwa [heq] at h
  have hpay : (xi - 1) / (a + t) ≤ xi / t - 1 :=
    (div_le_iff₀ hats).2 hdivision
  rw [hlogMul, div_le_iff₀ (by linarith : 0 < xi - 1)]
  change xi - xi / t ≤ (1 - 1 / (a + t)) * (xi - 1)
  calc
    xi - xi / t ≤ xi - 1 - (xi - 1) / (a + t) := by linarith
    _ = (1 - 1 / (a + t)) * (xi - 1) := by ring

theorem iwaniecXiSplitThreshold_pred_ratio_bound
    {xi : Real} (hxi : 1 < xi) (hlog : 1 < Real.log xi)
    (hslack : Real.log xi ^ 2 ≤ xi * Real.log 2) :
    ((iwaniecXiSplitThreshold xi - 1 : Nat) : Real) / (xi - 1) ≤
      1 - 1 / Real.log (2 * xi) := by
  exact (div_le_div_of_nonneg_right (iwaniecXiSplitThreshold_pred_lt hxi hlog).le
    (by linarith)).trans (iwaniecXiSplit_ratio_bound hxi hlog hslack)

theorem eventually_iwaniecXiSplit_slack :
    ∀ᶠ xi : Real in atTop,
      2 < xi ∧ 1 < Real.log xi ∧ Real.log xi ^ 2 ≤ xi * Real.log 2 := by
  have hratio : Tendsto (fun xi : Real => Real.log xi ^ 2 / xi) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsmall := hratio.eventually
    (gt_mem_nhds (Real.log_pos (show (1 : Real) < 2 by norm_num)))
  filter_upwards [eventually_gt_atTop (2 : Real),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : Real)), hsmall]
    with xi hxi hlog hratio
  refine ⟨hxi, hlog, ?_⟩
  have h := (div_lt_iff₀ (by linarith : 0 < xi)).1 hratio
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecXiScaleGrowth -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


/-- The exact parameter in Iwaniec 1971: `log y/(log log(3y))^(11/5)`. -/
def iwaniecPaperXi (level : Real) : Real :=
  Real.log level / (Real.log (Real.log (3 * level))) ^ (11 / 5 : Real)

theorem tendsto_iwaniecLogLog_atTop :
    Tendsto (fun level : Real => Real.log (Real.log level)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem tendsto_iwaniecShiftedLogLog_difference :
    Tendsto (fun level : Real =>
      Real.log (Real.log (3 * level)) - Real.log (Real.log level)) atTop (nhds 0) := by
  have h := (Real.tendsto_log_comp_add_sub_log (Real.log 3)).comp
    Real.tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with level hlevel
  rw [Real.log_mul (by norm_num) hlevel.ne']
  simp only [Function.comp_apply, add_comm]

theorem eventually_iwaniecXi_denominator_bound :
    ∀ᶠ level : Real in atTop,
      1 < level ∧ 1 ≤ Real.log (Real.log level) ∧
      0 < Real.log (Real.log (3 * level)) ∧
      (Real.log (Real.log (3 * level))) ^ (11 / 5 : Real) ≤
        8 * Real.log (Real.log level) ^ 3 := by
  have hsmall := tendsto_iwaniecShiftedLogLog_difference.eventually
    (gt_mem_nhds (show (0 : Real) < 1 by norm_num))
  filter_upwards [eventually_gt_atTop (1 : Real),
    tendsto_iwaniecLogLog_atTop.eventually (eventually_ge_atTop (1 : Real)), hsmall]
    with level hlevel ht hdiff
  have hlogLevel : Real.log level ≤ Real.log (3 * level) :=
    Real.log_le_log (zero_lt_one.trans hlevel) (by linarith)
  have hlu : Real.log (Real.log level) ≤ Real.log (Real.log (3 * level)) :=
    Real.log_le_log (Real.log_pos hlevel) hlogLevel
  have huPos : 0 < Real.log (Real.log (3 * level)) := by linarith
  have huUpper : Real.log (Real.log (3 * level)) ≤ 2 * Real.log (Real.log level) := by
    linarith
  refine ⟨hlevel, ht, huPos, ?_⟩
  calc
    (Real.log (Real.log (3 * level))) ^ (11 / 5 : Real) ≤
        (2 * Real.log (Real.log level)) ^ (11 / 5 : Real) :=
      Real.rpow_le_rpow huPos.le huUpper (by norm_num)
    _ ≤ (2 * Real.log (Real.log level)) ^ (3 : Real) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = 8 * Real.log (Real.log level) ^ 3 := by
      norm_num [mul_pow]

theorem tendsto_iwaniecLog_over_loglog_four_atTop :
    Tendsto (fun level : Real =>
      Real.log level / (8 * Real.log (Real.log level) ^ 4)) atTop atTop := by
  have hzero : Tendsto (fun level : Real =>
      8 * Real.log (Real.log level) ^ 4 / Real.log level) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
      Real.tendsto_log_atTop
    have h8 := h.const_mul 8
    simpa only [Function.comp_def, one_mul, add_zero, mul_zero, ← mul_div_assoc] using h8
  have hpos : ∀ᶠ level : Real in atTop,
      0 < 8 * Real.log (Real.log level) ^ 4 / Real.log level := by
    filter_upwards [eventually_gt_atTop (1 : Real),
      tendsto_iwaniecLogLog_atTop.eventually (eventually_gt_atTop (0 : Real))]
      with level hlevel ht
    have hlog := Real.log_pos hlevel
    positivity
  have hwithin : Tendsto (fun level : Real =>
      8 * Real.log (Real.log level) ^ 4 / Real.log level)
      atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp hwithin
  simpa only [Function.comp_def, inv_div] using hinv

theorem eventually_iwaniecPaperXi_div_loglog_lower :
    ∀ᶠ level : Real in atTop,
      Real.log level / (8 * Real.log (Real.log level) ^ 4) ≤
        iwaniecPaperXi level / Real.log (Real.log level) := by
  filter_upwards [eventually_iwaniecXi_denominator_bound] with level hlevel
  obtain ⟨hy, ht, hu, hden⟩ := hlevel
  have htPos : 0 < Real.log (Real.log level) := by linarith
  have hpowPos : 0 < (Real.log (Real.log (3 * level))) ^ (11 / 5 : Real) :=
    Real.rpow_pos_of_pos hu _
  have hdenMul : (Real.log (Real.log (3 * level))) ^ (11 / 5 : Real) *
      Real.log (Real.log level) ≤ 8 * Real.log (Real.log level) ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hden htPos.le
    nlinarith
  have hdiv := div_le_div_of_nonneg_left (Real.log_pos hy).le
    (mul_pos hpowPos htPos) hdenMul
  simpa only [iwaniecPaperXi, div_div] using hdiv

theorem tendsto_iwaniecPaperXi_div_loglog_atTop :
    Tendsto (fun level : Real => iwaniecPaperXi level / Real.log (Real.log level))
      atTop atTop :=
  tendsto_atTop_mono' atTop eventually_iwaniecPaperXi_div_loglog_lower
    tendsto_iwaniecLog_over_loglog_four_atTop

theorem tendsto_iwaniecPaperXi_atTop :
    Tendsto iwaniecPaperXi atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_iwaniecPaperXi_div_loglog_atTop
  filter_upwards [eventually_iwaniecXi_denominator_bound] with level hlevel
  obtain ⟨hy, ht, hu, hden⟩ := hlevel
  have hxi : 0 ≤ iwaniecPaperXi level := by
    unfold iwaniecPaperXi
    exact div_nonneg (Real.log_pos hy).le (Real.rpow_nonneg hu.le _)
  exact div_le_self hxi ht

theorem eventually_iwaniecPaperXiSplit_ge_six_loglog :
    ∀ᶠ level : Real in atTop,
      6 * Real.log (Real.log level) ≤ iwaniecXiSplit (iwaniecPaperXi level) := by
  have hxiLog : Tendsto (fun level : Real => Real.log (iwaniecPaperXi level))
      atTop atTop := Real.tendsto_log_atTop.comp tendsto_iwaniecPaperXi_atTop
  filter_upwards [hxiLog.eventually (eventually_ge_atTop (2 : Real)),
    tendsto_iwaniecPaperXi_div_loglog_atTop.eventually (eventually_ge_atTop (12 : Real)),
    tendsto_iwaniecLogLog_atTop.eventually (eventually_ge_atTop (1 : Real))]
    with level hlog hratio ht
  have htPos : 0 < Real.log (Real.log level) := by linarith
  have hlarge := (le_div_iff₀ htPos).1 hratio
  have hxiPos : 0 ≤ iwaniecPaperXi level := by linarith
  have hhalf : iwaniecPaperXi level / Real.log (iwaniecPaperXi level) ≤
      iwaniecPaperXi level / 2 :=
    div_le_div_of_nonneg_left hxiPos (by norm_num) hlog
  unfold iwaniecXiSplit
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryWindowComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxMWindowWeight_lt_of_lt {x y : Real} (hx : 2 ≤ x) (hxy : x < y) :
    iwaniecAuxMWindowWeight x < iwaniecAuxMWindowWeight y := by
  have hxPos : 0 < x := by linarith
  have hden : 0 < 2 * x ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hxPos)
  have hdenLt : 2 * x ^ 2 < 2 * y ^ 2 := by nlinarith
  have hinv := one_div_lt_one_div_of_lt hden hdenLt
  unfold iwaniecAuxMWindowWeight
  linarith

/-- Exact coefficient at the last weighted-window substitution in Lemma 7.
It is `(s-1)^2/s`, which is strictly smaller than `s-1`; the printed
display's last equality can therefore be replaced by an inequality. -/
theorem iwaniecAuxM_window_div_left_weight {s : Real} (hs : 3 ≤ s) :
    (∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x) /
      iwaniecAuxMWindowWeight (s - 1) = (s - 1) ^ 2 / s * iwaniecAuxM s := by
  have hw := iwaniecAuxM_window_identity hs
  change iwaniecAuxMCoefficient s * iwaniecAuxM s =
    ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x at hw
  rw [← hw]
  have hsNe : s ≠ 0 := by linarith
  have hsubNe : s - 1 ≠ 0 := by linarith
  apply (div_eq_iff (iwaniecAuxMWindowWeight_pos (by linarith : 2 ≤ s - 1)).ne').2
  unfold iwaniecAuxMCoefficient iwaniecAuxMWindowWeight
  field_simp [hsNe, hsubNe] <;> ring

theorem iwaniecAuxM_unweighted_window_lt {s : Real} (hs : 3 ≤ s) :
    (∫ x in (s - 1)..s, iwaniecAuxM x) < (s - 1) * iwaniecAuxM s := by
  let w := iwaniecAuxMWindowWeight (s - 1)
  have hwPos : 0 < w := iwaniecAuxMWindowWeight_pos (by linarith)
  have hcontM : ContinuousOn iwaniecAuxM (Set.Icc (s - 1) s) := by
    apply iwaniecAuxM_continuousOn.mono
    intro x hx
    change (2 : Real) ≤ x
    linarith [hx.1]
  have hcontW : ContinuousOn (fun x => iwaniecAuxMWindowKernel x / w)
      (Set.Icc (s - 1) s) := by
    apply (iwaniecAuxMWindowKernel_continuousOn.div_const w).mono
    intro x hx
    change (1 : Real) < x
    linarith [hx.1]
  have hpoint : ∀ x : Real, s - 1 < x →
      iwaniecAuxM x < iwaniecAuxMWindowKernel x / w := by
    intro x hx
    rw [lt_div_iff₀ hwPos]
    have hweight := iwaniecAuxMWindowWeight_lt_of_lt (by linarith : 2 ≤ s - 1) hx
    have hmul := mul_lt_mul_of_pos_right hweight (iwaniecAuxM_pos (s := x) (by linarith))
    simpa only [w, iwaniecAuxMWindowKernel, mul_comm] using hmul
  have hIntegral : (∫ x in (s - 1)..s, iwaniecAuxM x) <
      ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x / w := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith) hcontM hcontW
    · intro x hx
      exact (hpoint x hx.1).le
    · exact ⟨s, ⟨by linarith, le_rfl⟩, hpoint s (by linarith)⟩
  rw [intervalIntegral.integral_div] at hIntegral
  change (∫ x in (s - 1)..s, iwaniecAuxM x) <
    (∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x) /
      iwaniecAuxMWindowWeight (s - 1) at hIntegral
  rw [iwaniecAuxM_window_div_left_weight hs] at hIntegral
  have hcoef : (s - 1) ^ 2 / s < s - 1 := by
    rw [div_lt_iff₀ (show 0 < s by linarith)]
    nlinarith
  exact hIntegral.trans (mul_lt_mul_of_pos_right hcoef (iwaniecAuxM_pos (by linarith)))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryHalfWindow -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- First half of the literal conserved window, as in source Lemma 8. -/
theorem iwaniecAuxM_half_window_lower {s : Real} (hs : 3 ≤ s) :
    s / (2 * (s - 1) ^ 2) * iwaniecAuxM (s - 1 / 2) < iwaniecAuxM s := by
  let mid := s - (1 / 2 : Real)
  let w := iwaniecAuxMWindowWeight (s - 1)
  have hwPos : 0 < w := iwaniecAuxMWindowWeight_pos (by linarith)
  have hmid : 2 ≤ mid := by dsimp [mid]; linarith
  have hMmid := iwaniecAuxM_pos hmid
  have hLeftInt := iwaniecIntervalIntegrable_of_continuousOn_one _
    iwaniecAuxMWindowKernel_continuousOn (a := s - 1) (b := mid) (by linarith) (by dsimp [mid]; linarith)
  have hRightInt := iwaniecIntervalIntegrable_of_continuousOn_one _
    iwaniecAuxMWindowKernel_continuousOn (a := mid) (b := s) (by dsimp [mid]; linarith) (by linarith)
  have hleftBound : w * iwaniecAuxM mid / 2 ≤
      ∫ x in (s - 1)..mid, iwaniecAuxMWindowKernel x := by
    have hp : ∀ x ∈ Set.Icc (s - 1) mid,
        w * iwaniecAuxM mid ≤ iwaniecAuxMWindowKernel x := by
      intro x hx
      have hxTwo : 2 ≤ x := by linarith [hx.1]
      have hwle : w ≤ iwaniecAuxMWindowWeight x := by
        rcases eq_or_lt_of_le hx.1 with heq | hlt
        · rw [← heq]
        · exact (iwaniecAuxMWindowWeight_lt_of_lt (by linarith) hlt).le
      have hmle := iwaniecAuxM_antitoneOn hxTwo hmid hx.2
      exact mul_le_mul hwle hmle hMmid.le (iwaniecAuxMWindowWeight_pos hxTwo).le
    have h := intervalIntegral.integral_mono_on (show s - 1 ≤ mid by dsimp [mid]; linarith)
      (f := fun _x : Real => w * iwaniecAuxM mid) intervalIntegrable_const hLeftInt hp
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    convert h using 1 <;> dsimp [mid] <;> ring
  have hrightPos : 0 < ∫ x in mid..s, iwaniecAuxMWindowKernel x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hRightInt _ (by dsimp [mid]; linarith)
    intro x hx
    have hxTwo : 2 ≤ x := by dsimp [mid] at hx; linarith [hx.1]
    exact mul_pos (iwaniecAuxMWindowWeight_pos hxTwo) (iwaniecAuxM_pos hxTwo)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hLeftInt hRightInt
  have hstrict : w * iwaniecAuxM mid / 2 <
      ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x := by linarith
  have hdiv := (lt_div_iff₀ hwPos).mpr (show iwaniecAuxM mid / 2 * w <
      ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x by nlinarith)
  change iwaniecAuxM mid / 2 <
    (∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x) / iwaniecAuxMWindowWeight (s - 1) at hdiv
  rw [iwaniecAuxM_window_div_left_weight hs] at hdiv
  have hsPos : 0 < s := by linarith
  have hden : 0 < 2 * (s - 1) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  have hmul := mul_lt_mul_of_pos_right hdiv hsPos
  have hcancel : ((s - 1) ^ 2 / s * iwaniecAuxM s) * s = (s - 1) ^ 2 * iwaniecAuxM s := by
    field_simp [hsPos.ne']
  rw [hcancel] at hmul
  dsimp [mid] at hmul
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryInitialHalf -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxDelayKernel_le_three_fourths {t : Real} (ht : 3 ≤ t) :
    iwaniecAuxDelayKernel t ≤ 3 / 4 := by
  unfold iwaniecAuxDelayKernel
  rw [div_le_iff₀ (sq_pos_of_pos (show 0 < t - 1 by linarith))]
  nlinarith [sq_nonneg (t - 3)]

/-- Rational lower bound for the short initial branch of source Lemma 8.
This follows from the exact defining integral on `[3,7/2]`, not numerics. -/
theorem iwaniecAuxM_seven_halves_lower : (3 / 8 : Real) ≤ iwaniecAuxM (7 / 2) := by
  have hkernel : ContinuousOn iwaniecAuxDelayKernel (Set.Icc (3 : Real) (7 / 2)) := by
    intro t ht
    exact (iwaniecAuxDelayKernel_continuousAt (by linarith [ht.1])).continuousWithinAt
  have hshift : ContinuousOn (fun t : Real => iwaniecAuxM (t - 1))
      (Set.Icc (3 : Real) (7 / 2)) := by
    apply iwaniecAuxM_continuousOn.comp (continuousOn_id.sub continuousOn_const)
    intro t ht
    change (2 : Real) ≤ t - 1
    linarith [ht.1]
  have hint : IntervalIntegrable (fun t => iwaniecAuxDelayKernel t * iwaniecAuxM (t - 1))
      volume (3 : Real) (7 / 2) := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le (show (3 : Real) ≤ 7 / 2 by norm_num)] using! hkernel.mul hshift
  have hpoint : ∀ t ∈ Set.Icc (3 : Real) (7 / 2),
      iwaniecAuxDelayKernel t * iwaniecAuxM (t - 1) ≤ 9 / 4 := by
    intro t ht
    have hk := iwaniecAuxDelayKernel_le_three_fourths ht.1
    have hM := iwaniecAuxM_le_three (s := t - 1) (by linarith [ht.1])
    have hpos := (iwaniecAuxM_pos (s := t - 1) (by linarith [ht.1])).le
    have hmul := mul_le_mul hk hM hpos (by norm_num : (0 : Real) ≤ 3 / 4)
    norm_num at hmul
    exact hmul
  have hInt := intervalIntegral.integral_mono_on
    (show (3 : Real) ≤ 7 / 2 by norm_num) hint
    (g := fun _t : Real => (9 / 4 : Real)) intervalIntegrable_const hpoint
  norm_num only [intervalIntegral.integral_const, smul_eq_mul] at hInt
  have hrep := iwaniecAuxFunction_integral_equation (-1) (s := (7 / 2 : Real)) (by norm_num)
  have hrep' : iwaniecAuxM (7 / 2) = 5 / 2 - Real.log 2 -
      ∫ t in (3 : Real)..(7 / 2), iwaniecAuxDelayKernel t * iwaniecAuxM (t - 1) := by
    norm_num [iwaniecAuxBase, iwaniecAuxInitial] at hrep
    simpa only [iwaniecAuxM, sub_eq_add_neg] using hrep
  have hlog := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
  linarith

theorem iwaniecAuxM_lag_lt_four_square_low
    {s : Real} (hs : s ∈ Set.Icc (3 : Real) (7 / 2)) :
    iwaniecAuxM (s - 1) < 4 * s ^ 2 * iwaniecAuxM s := by
  have hMprev := iwaniecAuxM_le_three (s := s - 1) (by linarith [hs.1])
  have hMlow : (3 / 8 : Real) ≤ iwaniecAuxM s :=
    iwaniecAuxM_seven_halves_lower.trans
      (iwaniecAuxM_antitoneOn (show (2 : Real) ≤ s by linarith [hs.1]) (by norm_num) hs.2)
  have hsSquare : (9 : Real) ≤ s ^ 2 := by nlinarith [hs.1]
  have hmul := mul_le_mul hsSquare hMlow (by norm_num : (0 : Real) ≤ 3 / 8)
    (sq_nonneg s)
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryLagRatio -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecAuxM_half_lag_upper {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxM (s - 1 / 2) < (2 * (s - 1) ^ 2 / s) * iwaniecAuxM s := by
  have h := iwaniecAuxM_half_window_lower hs
  have hsPos : 0 < s := by linarith
  have hden : 0 < 2 * (s - 1) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden] at h
  rw [div_mul_eq_mul_div, lt_div_iff₀ hsPos]
  nlinarith

theorem iwaniecAuxM_lag_lt_four_square_high {s : Real} (hs : 7 / 2 ≤ s) :
    iwaniecAuxM (s - 1) < 4 * s ^ 2 * iwaniecAuxM s := by
  have h1 := iwaniecAuxM_half_lag_upper (s := s) (by linarith)
  have h2 := iwaniecAuxM_half_lag_upper (s := s - 1 / 2) (by linarith)
  rw [show s - (1 / 2 : Real) - 1 / 2 = s - 1 by ring] at h2
  have hcoef1 : 2 * (s - 1) ^ 2 / s ≤ 2 * s := by
    rw [div_le_iff₀ (show 0 < s by linarith)]
    nlinarith
  have hcoef2 : 2 * (s - 1 / 2 - 1) ^ 2 / (s - 1 / 2) ≤ 2 * s := by
    rw [div_le_iff₀ (show 0 < s - 1 / 2 by linarith)]
    nlinarith
  have hM := iwaniecAuxM_pos (s := s) (by linarith)
  have hMid := iwaniecAuxM_pos (s := s - 1 / 2) (by linarith)
  have hfirst := h2.trans_le (mul_le_mul_of_nonneg_right hcoef2 hMid.le)
  have hsecond := h1.trans_le (mul_le_mul_of_nonneg_right hcoef1 hM.le)
  have hmul := mul_lt_mul_of_pos_left hsecond (show 0 < 2 * s by linarith)
  convert hfirst.trans hmul using 1 <;> ring

theorem iwaniecAuxM_lag_lt_four_square {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxM (s - 1) < 4 * s ^ 2 * iwaniecAuxM s := by
  by_cases hsHigh : 7 / 2 ≤ s
  · exact iwaniecAuxM_lag_lt_four_square_high hsHigh
  · exact iwaniecAuxM_lag_lt_four_square_low ⟨hs, (lt_of_not_ge hsHigh).le⟩

/-- Source Lemma 8, with the precise denominator and the closed endpoint
`s=3`. Both the short initial branch and the double half-window branch
are consumed in this premise-free inequality. -/
theorem iwaniecAuxM_lag_ratio_lt {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxM (s - 1) / iwaniecAuxM s < 4 * s ^ 2 := by
  rw [div_lt_iff₀ (iwaniecAuxM_pos (by linarith : 2 ≤ s))]
  exact iwaniecAuxM_lag_lt_four_square hs

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryLogRatio -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The literal ratio introduced in source Lemma 10. -/
def iwaniecAuxEta (s : Real) : Real := iwaniecAuxM (s - 1) / iwaniecAuxM s

theorem iwaniecAuxEta_pos {s : Real} (hs : 3 ≤ s) : 0 < iwaniecAuxEta s :=
  div_pos (iwaniecAuxM_pos (by linarith)) (iwaniecAuxM_pos (by linarith))

theorem iwaniecAuxEta_continuousOn : ContinuousOn iwaniecAuxEta (Set.Ici (3 : Real)) := by
  have hshift : ContinuousOn (fun s : Real => iwaniecAuxM (s - 1)) (Set.Ici (3 : Real)) := by
    apply iwaniecAuxM_continuousOn.comp (continuousOn_id.sub continuousOn_const)
    intro s hs
    change (2 : Real) ≤ s - 1
    linarith [hs.out]
  apply hshift.div (iwaniecAuxM_continuousOn.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
  intro s hs
  exact (iwaniecAuxM_pos (by linarith [hs.out] : 2 ≤ s)).ne'

theorem iwaniecAuxMCoefficient_le_eta {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxMCoefficient s ≤ iwaniecAuxEta s := by
  have hint := iwaniecIntervalIntegrable_of_continuousOn_one _
    iwaniecAuxMWindowKernel_continuousOn (a := s - 1) (b := s) (by linarith) (by linarith)
  have hpoint : ∀ x ∈ Set.Icc (s - 1) s,
      iwaniecAuxMWindowKernel x ≤ iwaniecAuxM (s - 1) := by
    intro x hx
    have hxTwo : 2 ≤ x := by linarith [hx.1]
    have hweight : iwaniecAuxMWindowWeight x ≤ 1 := by
      unfold iwaniecAuxMWindowWeight
      have hnn : 0 ≤ (1 : Real) / (2 * x ^ 2) :=
        div_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg x))
      linarith
    exact (mul_le_of_le_one_left (iwaniecAuxM_pos hxTwo).le hweight).trans
      (iwaniecAuxM_antitoneOn (show 2 ≤ s - 1 by linarith) hxTwo hx.1)
  have hbound := intervalIntegral.integral_mono_on (show s - 1 ≤ s by linarith)
    hint (g := fun _x : Real => iwaniecAuxM (s - 1)) intervalIntegrable_const hpoint
  simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul, one_mul] at hbound
  have hw := iwaniecAuxM_window_identity hs
  change iwaniecAuxMCoefficient s * iwaniecAuxM s =
    ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x at hw
  unfold iwaniecAuxEta
  rw [le_div_iff₀ (iwaniecAuxM_pos (by linarith : 2 ≤ s)), hw]
  exact hbound

theorem iwaniecAuxEta_bounds {s : Real} (hs : 3 ≤ s) :
    s - 2 ≤ iwaniecAuxEta s ∧ iwaniecAuxEta s < 4 * s ^ 2 := by
  constructor
  · apply le_trans _ (iwaniecAuxMCoefficient_le_eta hs)
    unfold iwaniecAuxMCoefficient
    rw [le_div_iff₀ (show 0 < s by linarith)]
    nlinarith
  · exact iwaniecAuxM_lag_ratio_lt hs

theorem neg_log_iwaniecAuxM_hasDerivAt {s : Real} (hs : 3 < s) :
    HasDerivAt (fun t : Real => -Real.log (iwaniecAuxM t))
      (iwaniecAuxEta s * s / (s - 1) ^ 2) s := by
  have hraw := ((iwaniecAuxM_hasDerivAt hs).log
    (iwaniecAuxM_pos (by linarith : 2 ≤ s)).ne').neg
  convert hraw using 1
  unfold iwaniecAuxEta
  ring

/-- Exact first integral identity in source Lemma 10. No monotonicity of
eta, or estimate of this integral by its endpoint value, is assumed. -/
theorem log_iwaniecAuxEta_eq_integral {s : Real} (hs : 4 < s) :
    Real.log (iwaniecAuxEta s) =
      ∫ x in (s - 1)..s, iwaniecAuxEta x * x / (x - 1) ^ 2 := by
  have hcont : ContinuousOn (fun x : Real => iwaniecAuxEta x * x / (x - 1) ^ 2)
      (Set.Icc (s - 1) s) := by
    have heta := iwaniecAuxEta_continuousOn.mono (show Set.Icc (s - 1) s ⊆ Set.Ici (3 : Real) by
      intro x hx
      change (3 : Real) ≤ x
      linarith [hx.1])
    apply (heta.mul continuousOn_id).div ((continuousOn_id.sub continuousOn_const).pow 2)
    intro x hx
    exact pow_ne_zero 2 (show x - 1 ≠ 0 by linarith [hx.1])
  have hint : IntervalIntegrable (fun x : Real => iwaniecAuxEta x * x / (x - 1) ^ 2)
      volume (s - 1) s := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le (show s - 1 ≤ s by linarith)] using hcont
  have hd : ∀ x ∈ Set.uIcc (s - 1) s,
      HasDerivAt (fun t : Real => -Real.log (iwaniecAuxM t))
        (iwaniecAuxEta x * x / (x - 1) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le (show s - 1 ≤ s by linarith)] at hx
    exact neg_log_iwaniecAuxM_hasDerivAt (by linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  unfold iwaniecAuxEta
  rw [Real.log_div (iwaniecAuxM_pos (by linarith : 2 ≤ s - 1)).ne'
    (iwaniecAuxM_pos (by linarith : 2 ≤ s)).ne']
  ring

theorem log_iwaniecAuxEta_lower {s : Real} (hs : 3 ≤ s) :
    Real.log (s - 2) ≤ Real.log (iwaniecAuxEta s) :=
  Real.log_le_log (by linarith) (iwaniecAuxEta_bounds hs).1

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryWeightRatio -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxMWindowWeight_hasDerivAt {s : Real} (hs : s ≠ 0) :
    HasDerivAt iwaniecAuxMWindowWeight (1 / s ^ 3) s := by
  have hraw := (hasDerivAt_const s (1 : Real)).sub
    ((hasDerivAt_const s (1 : Real)).div (((hasDerivAt_id s).pow 2).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)))
  refine hraw.congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  field_simp [hs] <;> ring

def iwaniecAuxWeightRatio (s : Real) : Real :=
  iwaniecAuxMWindowWeight (s - 1) / iwaniecAuxMWindowWeight s

theorem iwaniecAuxWeightRatio_hasDerivAt {s : Real} (hs : 3 ≤ s) :
    HasDerivAt iwaniecAuxWeightRatio
      ((1 / (s - 1) ^ 3 * iwaniecAuxMWindowWeight s -
        iwaniecAuxMWindowWeight (s - 1) * (1 / s ^ 3)) / iwaniecAuxMWindowWeight s ^ 2) s := by
  have hlag := (iwaniecAuxMWindowWeight_hasDerivAt (s := s - 1) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hraw := hlag.div (iwaniecAuxMWindowWeight_hasDerivAt (s := s) (by linarith))
    (iwaniecAuxMWindowWeight_pos (by linarith : 2 ≤ s)).ne'
  simpa only [mul_one, id_eq] using! hraw

theorem iwaniecAuxWeightRatio_deriv_pos {s : Real} (hs : 3 ≤ s) :
    0 < deriv iwaniecAuxWeightRatio s := by
  rw [(iwaniecAuxWeightRatio_hasDerivAt hs).deriv]
  have hsPos : 0 < s := by linarith
  have huPos : 0 < s - 1 := by linarith
  have heq : 1 / (s - 1) ^ 3 * iwaniecAuxMWindowWeight s -
      iwaniecAuxMWindowWeight (s - 1) * (1 / s ^ 3) =
      (3 * s ^ 2 - 3 * s + 1 / 2) / (s ^ 3 * (s - 1) ^ 3) := by
    unfold iwaniecAuxMWindowWeight
    field_simp [hsPos.ne', huPos.ne'] <;> ring
  rw [heq]
  apply div_pos
  · exact div_pos (by nlinarith [sq_nonneg (s - 1)])
      (mul_pos (pow_pos hsPos 3) (pow_pos huPos 3))
  · exact sq_pos_of_pos (iwaniecAuxMWindowWeight_pos (by linarith))

theorem iwaniecAuxWeightRatio_strictMonoOn :
    StrictMonoOn iwaniecAuxWeightRatio (Set.Ici (3 : Real)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (3 : Real))
    (fun s hs => (iwaniecAuxWeightRatio_hasDerivAt hs).continuousAt.continuousWithinAt)
  intro s hs
  rw [interior_Ici] at hs
  exact iwaniecAuxWeightRatio_deriv_pos hs.le

def iwaniecAuxHazard (s : Real) : Real := iwaniecAuxEta s * iwaniecAuxDelayKernel s

theorem iwaniecAuxDelayKernel_pos {s : Real} (hs : 2 ≤ s) :
    0 < iwaniecAuxDelayKernel s :=
  div_pos (by linarith) (sq_pos_of_pos (by linarith))

theorem iwaniecAuxMCoefficient_mul_delay {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxMCoefficient s * iwaniecAuxDelayKernel s = iwaniecAuxMWindowWeight (s - 1) := by
  unfold iwaniecAuxMCoefficient iwaniecAuxDelayKernel iwaniecAuxMWindowWeight
  field_simp [show s ≠ 0 by linarith, show s - 1 ≠ 0 by linarith] <;> ring

theorem iwaniecAuxHazard_lower {s : Real} (hs : 3 ≤ s) : (7 / 8 : Real) ≤ iwaniecAuxHazard s := by
  have hprod := mul_le_mul_of_nonneg_right (iwaniecAuxMCoefficient_le_eta hs)
    (iwaniecAuxDelayKernel_pos (by linarith : 2 ≤ s)).le
  rw [iwaniecAuxMCoefficient_mul_delay hs] at hprod
  have hw : (7 / 8 : Real) ≤ iwaniecAuxMWindowWeight (s - 1) := by
    have ht : 2 ≤ s - 1 := by linarith
    rcases ht.eq_or_lt with heq | hlt
    · rw [← heq]
      norm_num [iwaniecAuxMWindowWeight]
    · have h := (iwaniecAuxMWindowWeight_lt_of_lt (show (2 : Real) ≤ 2 by norm_num) hlt).le
      norm_num [iwaniecAuxMWindowWeight] at h ⊢
      exact h
  exact hw.trans hprod

theorem iwaniecAuxHazard_continuousOn :
    ContinuousOn iwaniecAuxHazard (Set.Ici (3 : Real)) := by
  apply iwaniecAuxEta_continuousOn.mul
  intro s hs
  exact (iwaniecAuxDelayKernel_continuousAt (by linarith [hs.out])).continuousWithinAt

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryEtaDifferential -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxM_hasDerivAt_initial {s : Real} (hs : 1 < s) (hsThree : s < 3) :
    HasDerivAt iwaniecAuxM (-iwaniecAuxDelayKernel s) s := by
  have hne : s - 1 ≠ 0 := by linarith
  have hd := (hasDerivAt_id s).sub_const 1
  have hraw := ((hasDerivAt_const s (2 : Real)).add
    ((hasDerivAt_const s (1 : Real)).div hd hne)).sub (hd.log hne)
  have hformula : HasDerivAt (fun t : Real => 2 + 1 / (t - 1) - Real.log (t - 1))
      (-iwaniecAuxDelayKernel s) s := by
    refine hraw.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply, id_eq]
    unfold iwaniecAuxDelayKernel
    field_simp [hne] <;> ring
  apply hformula.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hsThree] with t ht
  exact iwaniecAuxM_initial ht.le

theorem iwaniecAux_initial_hazard_scalar {u : Real} (hu : u ∈ Set.Icc (1 : Real) 2) :
    (u + 1) / u ^ 2 ≤ (2 / 3 : Real) * (2 + 1 / u - Real.log u) := by
  have huPos : 0 < u := by linarith [hu.1]
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos huPos) (sq_nonneg u)
  have hquad : 0 ≤ -2 * u ^ 2 + 4 * u + 3 := by
    have hprod := mul_nonneg huPos.le (show 0 ≤ 2 - u by linarith [hu.2])
    nlinarith
  have hfactor := mul_nonneg (show 0 ≤ u - 1 by linarith [hu.1]) hquad
  rw [div_le_iff₀ (sq_pos_of_pos huPos)]
  have heq : (2 / 3 : Real) * (2 + 1 / u - Real.log u) * u ^ 2 =
      (2 / 3 : Real) * (2 * u ^ 2 + u - u ^ 2 * Real.log u) := by
    field_simp [huPos.ne'] <;> ring
  rw [heq]
  nlinarith

theorem iwaniecAux_initial_hazard_le {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    iwaniecAuxDelayKernel s / iwaniecAuxM s ≤ 2 / 3 := by
  rw [div_le_iff₀ (iwaniecAuxM_pos hs.1), iwaniecAuxM_initial hs.2]
  have h := iwaniecAux_initial_hazard_scalar (u := s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simpa only [iwaniecAuxDelayKernel, sub_add_cancel] using h

theorem iwaniecAuxEta_hasDerivAt_initial {s : Real} (hs : 3 < s) (hsFour : s < 4) :
    HasDerivAt iwaniecAuxEta
      (iwaniecAuxEta s * (iwaniecAuxHazard s -
        iwaniecAuxDelayKernel (s - 1) / iwaniecAuxM (s - 1))) s := by
  have hlag := (iwaniecAuxM_hasDerivAt_initial (s := s - 1) (by linarith) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hraw := hlag.div (iwaniecAuxM_hasDerivAt hs) (iwaniecAuxM_pos (by linarith : 2 ≤ s)).ne'
  refine hraw.congr_deriv ?_
  simp only [mul_one, id_eq, Function.comp_apply]
  simp only [iwaniecAuxHazard, iwaniecAuxEta, iwaniecAuxDelayKernel]
  field_simp [(iwaniecAuxM_pos (s := s) (by linarith)).ne',
    (iwaniecAuxM_pos (s := s - 1) (by linarith)).ne']
  <;> ring

theorem iwaniecAuxEta_deriv_pos_initial {s : Real} (hs : 3 < s) (hsFour : s < 4) :
    0 < deriv iwaniecAuxEta s := by
  rw [(iwaniecAuxEta_hasDerivAt_initial hs hsFour).deriv]
  apply mul_pos (iwaniecAuxEta_pos hs.le)
  have hH := iwaniecAuxHazard_lower hs.le
  have hi := iwaniecAux_initial_hazard_le (s := s - 1) ⟨by linarith, by linarith⟩
  linarith

theorem iwaniecAuxEta_strictMonoOn_initial :
    StrictMonoOn iwaniecAuxEta (Set.Icc (3 : Real) 4) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (3 : Real) 4)
    (iwaniecAuxEta_continuousOn.mono (fun _ hx => hx.1))
  intro s hs
  rw [interior_Icc] at hs
  exact iwaniecAuxEta_deriv_pos_initial hs.1 hs.2

theorem iwaniecAuxEta_hasDerivAt_high {s : Real} (hs : 4 < s) :
    HasDerivAt iwaniecAuxEta
      (iwaniecAuxEta s * (iwaniecAuxHazard s - iwaniecAuxHazard (s - 1))) s := by
  have hlag := (iwaniecAuxM_hasDerivAt (s := s - 1) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hraw := hlag.div (iwaniecAuxM_hasDerivAt (by linarith))
    (iwaniecAuxM_pos (by linarith : 2 ≤ s)).ne'
  refine hraw.congr_deriv ?_
  simp only [mul_one, id_eq, Function.comp_apply]
  simp only [iwaniecAuxHazard, iwaniecAuxEta, iwaniecAuxDelayKernel]
  field_simp [(iwaniecAuxM_pos (s := s) (by linarith)).ne',
    (iwaniecAuxM_pos (s := s - 1) (by linarith)).ne']
  <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryEtaWindow -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxWeightRatio_pos {s : Real} (hs : 3 ≤ s) : 0 < iwaniecAuxWeightRatio s :=
  div_pos (iwaniecAuxMWindowWeight_pos (by linarith)) (iwaniecAuxMWindowWeight_pos (by linarith))

theorem iwaniecAuxEta_weighted_point {x : Real} (hx : 3 ≤ x) :
    iwaniecAuxWeightRatio x * iwaniecAuxEta x * iwaniecAuxMWindowKernel x =
      iwaniecAuxMWindowKernel (x - 1) := by
  unfold iwaniecAuxWeightRatio iwaniecAuxEta iwaniecAuxMWindowKernel
  field_simp [(iwaniecAuxMWindowWeight_pos (s := x) (by linarith)).ne',
    (iwaniecAuxM_pos (s := x) (by linarith)).ne']

theorem iwaniecAuxEta_weighted_window {s : Real} (hs : 4 ≤ s) :
    (∫ x in (s - 1)..s,
      iwaniecAuxWeightRatio x * iwaniecAuxEta x * iwaniecAuxMWindowKernel x) =
      iwaniecAuxMCoefficient (s - 1) * iwaniecAuxM (s - 1) := by
  have heq : (∫ x in (s - 1)..s,
      iwaniecAuxWeightRatio x * iwaniecAuxEta x * iwaniecAuxMWindowKernel x) =
      ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel (x - 1) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (show s - 1 ≤ s by linarith)] at hx
    exact iwaniecAuxEta_weighted_point (by linarith [hx.1])
  rw [heq, intervalIntegral.integral_comp_sub_right]
  exact (iwaniecAuxM_window_identity (s := s - 1) (by linarith)).symm

theorem iwaniecAuxWeightRatio_delay_balance {s : Real} (hs : 4 ≤ s) :
    iwaniecAuxWeightRatio (s - 1) * iwaniecAuxMCoefficient s * iwaniecAuxDelayKernel s =
      iwaniecAuxMCoefficient (s - 1) * iwaniecAuxDelayKernel (s - 1) := by
  rw [mul_assoc, iwaniecAuxMCoefficient_mul_delay (by linarith : 3 ≤ s),
    iwaniecAuxMCoefficient_mul_delay (by linarith : 3 ≤ s - 1)]
  unfold iwaniecAuxWeightRatio
  exact div_mul_cancel₀ _ (iwaniecAuxMWindowWeight_pos (by linarith : 2 ≤ s - 1)).ne'

theorem iwaniecAuxM_mul_hazard {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxM s * iwaniecAuxHazard s = iwaniecAuxM (s - 1) * iwaniecAuxDelayKernel s := by
  unfold iwaniecAuxHazard iwaniecAuxEta
  field_simp [(iwaniecAuxM_pos (by linarith : 2 ≤ s)).ne']

/-- A monotone past window forces a strictly positive next hazard
increment. This is the missing producer in the first-contact proof of
eta monotonicity; it uses both exact weighted M windows. -/
theorem iwaniecAuxHazard_lag_lt_of_eta_window
    {s : Real} (hs : 4 ≤ s)
    (heta : ∀ x ∈ Set.Icc (s - 1) s, iwaniecAuxEta (s - 1) ≤ iwaniecAuxEta x) :
    iwaniecAuxHazard (s - 1) < iwaniecAuxHazard s := by
  let c := iwaniecAuxWeightRatio (s - 1) * iwaniecAuxEta (s - 1)
  have hcLeft : ContinuousOn (fun x => c * iwaniecAuxMWindowKernel x) (Set.Icc (s - 1) s) := by
    apply (continuousOn_const.mul iwaniecAuxMWindowKernel_continuousOn).mono
    intro x hx
    change (1 : Real) < x
    linarith [hx.1]
  have hcRight : ContinuousOn
      (fun x => iwaniecAuxWeightRatio x * iwaniecAuxEta x * iwaniecAuxMWindowKernel x)
      (Set.Icc (s - 1) s) := by
    have hwr : ContinuousOn iwaniecAuxWeightRatio (Set.Icc (s - 1) s) := by
      intro x hx
      exact (iwaniecAuxWeightRatio_hasDerivAt (by linarith [hx.1])).continuousAt.continuousWithinAt
    have her := iwaniecAuxEta_continuousOn.mono (show Set.Icc (s - 1) s ⊆ Set.Ici (3 : Real) by
      intro x hx
      change (3 : Real) ≤ x
      linarith [hx.1])
    apply (hwr.mul her).mul (iwaniecAuxMWindowKernel_continuousOn.mono _)
    intro x hx
    change (1 : Real) < x
    linarith [hx.1]
  have hpoint : ∀ x ∈ Set.Ioc (s - 1) s,
      c * iwaniecAuxMWindowKernel x <
        iwaniecAuxWeightRatio x * iwaniecAuxEta x * iwaniecAuxMWindowKernel x := by
    intro x hx
    have hxThree : 3 ≤ x := by linarith [hx.1]
    have hratio := iwaniecAuxWeightRatio_strictMonoOn
      (show (3 : Real) ≤ s - 1 by linarith) hxThree hx.1
    have hmul := (mul_lt_mul_of_pos_right hratio (iwaniecAuxEta_pos (s := s - 1) (by linarith))).trans_le
      (mul_le_mul_of_nonneg_left (heta x ⟨hx.1.le, hx.2⟩) (iwaniecAuxWeightRatio_pos hxThree).le)
    exact mul_lt_mul_of_pos_right hmul
      (mul_pos (iwaniecAuxMWindowWeight_pos (by linarith)) (iwaniecAuxM_pos (by linarith)))
  have hi : (∫ x in (s - 1)..s, c * iwaniecAuxMWindowKernel x) <
      ∫ x in (s - 1)..s,
        iwaniecAuxWeightRatio x * iwaniecAuxEta x * iwaniecAuxMWindowKernel x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith) hcLeft hcRight
    · intro x hx
      exact (hpoint x hx).le
    · exact ⟨s, ⟨by linarith, le_rfl⟩, hpoint s ⟨by linarith, le_rfl⟩⟩
  rw [intervalIntegral.integral_const_mul, iwaniecAuxEta_weighted_window hs] at hi
  have hw := iwaniecAuxM_window_identity (s := s) (by linarith)
  change iwaniecAuxMCoefficient s * iwaniecAuxM s =
    ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x at hw
  rw [← hw] at hi
  have hscaled := mul_lt_mul_of_pos_right hi (iwaniecAuxDelayKernel_pos (s := s) (by linarith))
  have hleft : (c * (iwaniecAuxMCoefficient s * iwaniecAuxM s)) * iwaniecAuxDelayKernel s =
      (iwaniecAuxMCoefficient (s - 1) * iwaniecAuxM s) * iwaniecAuxHazard (s - 1) := by
    calc
      _ = (iwaniecAuxWeightRatio (s - 1) * iwaniecAuxMCoefficient s * iwaniecAuxDelayKernel s) *
          iwaniecAuxM s * iwaniecAuxEta (s - 1) := by dsimp [c]; ring
      _ = _ := by rw [iwaniecAuxWeightRatio_delay_balance hs]; unfold iwaniecAuxHazard; ring
  have hright : (iwaniecAuxMCoefficient (s - 1) * iwaniecAuxM (s - 1)) * iwaniecAuxDelayKernel s =
      (iwaniecAuxMCoefficient (s - 1) * iwaniecAuxM s) * iwaniecAuxHazard s := by
    rw [mul_assoc, ← iwaniecAuxM_mul_hazard (by linarith : 3 ≤ s)]
    ring
  rw [hleft, hright] at hscaled
  exact (mul_lt_mul_iff_right₀
    (mul_pos (iwaniecAuxMCoefficient_pos (by linarith : 3 ≤ s - 1))
      (iwaniecAuxM_pos (by linarith : 2 ≤ s)))).mp hscaled

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryEtaMonotonicity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecAuxHazardGap (s : Real) : Real := iwaniecAuxHazard s - iwaniecAuxHazard (s - 1)

theorem iwaniecAuxHazardGap_continuousOn :
    ContinuousOn iwaniecAuxHazardGap (Set.Ici (4 : Real)) := by
  have hshift : ContinuousOn (fun s : Real => iwaniecAuxHazard (s - 1)) (Set.Ici (4 : Real)) := by
    apply iwaniecAuxHazard_continuousOn.comp (continuousOn_id.sub continuousOn_const)
    intro s hs
    change (3 : Real) ≤ s - 1
    linarith [hs.out]
  exact (iwaniecAuxHazard_continuousOn.mono (Set.Ici_subset_Ici.mpr (by norm_num))).sub hshift

theorem iwaniecAuxHazardGap_four_pos : 0 < iwaniecAuxHazardGap 4 := by
  apply sub_pos.mpr
  apply iwaniecAuxHazard_lag_lt_of_eta_window (by norm_num : (4 : Real) ≤ 4)
  intro x hx
  have hxIcc : x ∈ Set.Icc (3 : Real) 4 := by norm_num at hx; exact hx
  norm_num only [show (4 : Real) - 1 = 3 by norm_num]
  exact iwaniecAuxEta_strictMonoOn_initial.monotoneOn (by norm_num) hxIcc hxIcc.1

/-- First contact of the continuous hazard increment, with the derivative
join at 4 kept out of both open derivative intervals. The exact two-window
producer rules out the first nonpositive increment. -/
theorem iwaniecAuxHazardGap_pos {s : Real} (hs : 4 ≤ s) : 0 < iwaniecAuxHazardGap s := by
  by_contra hnot
  have hsBad : iwaniecAuxHazardGap s ≤ 0 := le_of_not_gt hnot
  let bad : Set Real := Set.Icc 4 s ∩ iwaniecAuxHazardGap ⁻¹' Set.Iic 0
  have hc := iwaniecAuxHazardGap_continuousOn.mono (show Set.Icc (4 : Real) s ⊆ Set.Ici 4 from
    fun _ hx => hx.1)
  have hclosed : IsClosed bad := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  have hnonempty : bad.Nonempty := ⟨s, ⟨⟨hs, le_rfl⟩, hsBad⟩⟩
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast hnonempty
  have haFour : 4 ≤ a := ha.1.1.1
  have haUpper : a ≤ s := ha.1.1.2
  have haBad : iwaniecAuxHazardGap a ≤ 0 := ha.1.2
  have hbefore : ∀ x : Real, 4 ≤ x → x < a → 0 < iwaniecAuxHazardGap x := by
    intro x hx hxa
    by_contra hnotx
    have hxBad : x ∈ bad := ⟨⟨hx, hxa.le.trans haUpper⟩, le_of_not_gt hnotx⟩
    have hax := ha.2 hxBad
    linarith
  have hhigh : StrictMonoOn iwaniecAuxEta (Set.Icc (4 : Real) a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (4 : Real) a)
      (iwaniecAuxEta_continuousOn.mono (by
        intro x hx
        change (3 : Real) ≤ x
        linarith [hx.1]))
    intro x hx
    rw [interior_Icc] at hx
    rw [(iwaniecAuxEta_hasDerivAt_high hx.1).deriv]
    exact mul_pos (iwaniecAuxEta_pos (by linarith [hx.1])) (hbefore x hx.1.le hx.2)
  have hmono : MonotoneOn iwaniecAuxEta (Set.Icc (3 : Real) a) := by
    intro x hx y hy hxy
    by_cases hyFour : y ≤ 4
    · exact iwaniecAuxEta_strictMonoOn_initial.monotoneOn
        ⟨hx.1, hxy.trans hyFour⟩ ⟨hy.1, hyFour⟩ hxy
    · have hyHigh : 4 ≤ y := (lt_of_not_ge hyFour).le
      by_cases hxFour : x ≤ 4
      · exact (iwaniecAuxEta_strictMonoOn_initial.monotoneOn ⟨hx.1, hxFour⟩ (by norm_num) hxFour).trans
          (hhigh.monotoneOn ⟨le_rfl, haFour⟩ ⟨hyHigh, hy.2⟩ hyHigh)
      · exact hhigh.monotoneOn ⟨(lt_of_not_ge hxFour).le, hx.2⟩ ⟨hyHigh, hy.2⟩ hxy
  have hinc := iwaniecAuxHazard_lag_lt_of_eta_window haFour (fun x hx =>
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1)
  have hpos : 0 < iwaniecAuxHazardGap a := sub_pos.mpr hinc
  linarith

theorem iwaniecAuxEta_strictMonoOn_high : StrictMonoOn iwaniecAuxEta (Set.Ici (4 : Real)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (4 : Real))
    (iwaniecAuxEta_continuousOn.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
  intro s hs
  rw [interior_Ici] at hs
  rw [(iwaniecAuxEta_hasDerivAt_high hs).deriv]
  exact mul_pos (iwaniecAuxEta_pos (by linarith [hs.out])) (iwaniecAuxHazardGap_pos hs.le)

theorem iwaniecAuxEta_monotoneOn : MonotoneOn iwaniecAuxEta (Set.Ici (3 : Real)) := by
  intro x hx y hy hxy
  by_cases hyFour : y ≤ 4
  · exact iwaniecAuxEta_strictMonoOn_initial.monotoneOn
      ⟨hx, hxy.trans hyFour⟩ ⟨hy, hyFour⟩ hxy
  · have hyHigh : 4 ≤ y := (lt_of_not_ge hyFour).le
    by_cases hxFour : x ≤ 4
    · exact (iwaniecAuxEta_strictMonoOn_initial.monotoneOn ⟨hx, hxFour⟩ (by norm_num) hxFour).trans
        (iwaniecAuxEta_strictMonoOn_high.monotoneOn (by norm_num) hyHigh hyHigh)
    · exact iwaniecAuxEta_strictMonoOn_high.monotoneOn (lt_of_not_ge hxFour).le hyHigh hxy

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryLemmaTen -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxEtaKernel_continuousOn :
    ContinuousOn (fun x : Real => iwaniecAuxEta x * x / (x - 1) ^ 2) (Set.Ici (3 : Real)) := by
  apply (iwaniecAuxEta_continuousOn.mul continuousOn_id).div
    ((continuousOn_id.sub continuousOn_const).pow 2)
  intro x hx
  exact pow_ne_zero 2 (show x - 1 ≠ 0 by linarith [hx.out])

theorem iwaniecAuxDelayKernel_lt_window_bound
    {s x : Real} (hs : 4 < s) (hx : s - 1 ≤ x) :
    iwaniecAuxDelayKernel x < 1 / (s - 3) := by
  have hxPos : 0 < x := by linarith
  unfold iwaniecAuxDelayKernel
  rw [div_lt_div_iff₀ (sq_pos_of_pos (show 0 < x - 1 by linarith)) (show 0 < s - 3 by linarith)]
  have hprod := mul_nonneg hxPos.le (show 0 ≤ x - (s - 1) by linarith)
  nlinarith

/-- The exact integral comparison used in source Lemma 10. Eta's
monotonicity is now supplied by its producer, not by a premise. -/
theorem log_iwaniecAuxEta_lt_endpoint {s : Real} (hs : 4 < s) :
    Real.log (iwaniecAuxEta s) < iwaniecAuxEta s / (s - 3) := by
  rw [log_iwaniecAuxEta_eq_integral hs]
  have hc := iwaniecAuxEtaKernel_continuousOn.mono (show Set.Icc (s - 1) s ⊆ Set.Ici (3 : Real) by
    intro x hx
    change (3 : Real) ≤ x
    linarith [hx.1])
  have hpoint : ∀ x ∈ Set.Icc (s - 1) s,
      iwaniecAuxEta x * x / (x - 1) ^ 2 < iwaniecAuxEta s / (s - 3) := by
    intro x hx
    have hxThree : 3 ≤ x := by linarith [hx.1]
    have hmono := iwaniecAuxEta_monotoneOn hxThree (show 3 ≤ s by linarith) hx.2
    have hfirst := mul_le_mul_of_nonneg_right hmono (iwaniecAuxDelayKernel_pos (by linarith : 2 ≤ x)).le
    have hlast := mul_lt_mul_of_pos_left (iwaniecAuxDelayKernel_lt_window_bound hs hx.1)
      (iwaniecAuxEta_pos (by linarith : 3 ≤ s))
    simpa only [iwaniecAuxDelayKernel, ← mul_div_assoc, mul_one] using hfirst.trans_lt hlast
  have hi : (∫ x in (s - 1)..s, iwaniecAuxEta x * x / (x - 1) ^ 2) <
      ∫ _x in (s - 1)..s, iwaniecAuxEta s / (s - 3) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith) hc continuousOn_const
    · intro x hx
      exact (hpoint x ⟨hx.1.le, hx.2⟩).le
    · exact ⟨s, ⟨by linarith, le_rfl⟩, hpoint s ⟨by linarith, le_rfl⟩⟩
  simpa only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul, one_mul] using hi

theorem iwaniecAuxEta_gt_shift_log {s : Real} (hs : 4 < s) :
    (s - 3) * Real.log (s - 2) < iwaniecAuxEta s := by
  have hlog := log_iwaniecAuxEta_lower (s := s) (by linarith)
  have hbound := log_iwaniecAuxEta_lt_endpoint hs
  rw [lt_div_iff₀ (show 0 < s - 3 by linarith)] at hbound
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ s - 3 by linarith)
  nlinarith

theorem iwaniecAuxEta_gt_quarter_s_log {s : Real} (hs : 6 ≤ s) :
    s * Real.log s / 4 < iwaniecAuxEta s := by
  have hsPos : 0 < s := by linarith
  have hsubPos : 0 < s - 2 := by linarith
  have hsquare : s ≤ (s - 2) ^ 2 := by nlinarith
  have hlog := Real.log_le_log hsPos hsquare
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hlogNonneg : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hscale : s / 2 ≤ s - 3 := by linarith
  have hlogScale : Real.log s / 2 ≤ Real.log (s - 2) := by linarith
  have hmul := mul_le_mul hscale hlogScale (by positivity : 0 ≤ Real.log s / 2)
    (show 0 ≤ s - 3 by linarith)
  have hbound := iwaniecAuxEta_gt_shift_log (s := s) (by linarith)
  nlinarith

/-- An explicit absolute bound proving the O(1) in source Lemma 10. -/
theorem iwaniecAuxLemmaTen_bound {s : Real} (hs : 6 ≤ s) :
    s * Real.log s / iwaniecAuxEta s < 4 := by
  rw [div_lt_iff₀ (iwaniecAuxEta_pos (by linarith : 3 ≤ s))]
  linarith [iwaniecAuxEta_gt_quarter_s_log hs]

theorem iwaniecAuxM_s_log_lt_four_lag {s : Real} (hs : 6 ≤ s) :
    iwaniecAuxM s * s * Real.log s < 4 * iwaniecAuxM (s - 1) := by
  have h := iwaniecAuxEta_gt_quarter_s_log hs
  unfold iwaniecAuxEta at h
  rw [lt_div_iff₀ (iwaniecAuxM_pos (by linarith : 2 ≤ s))] at h
  nlinarith

/-- Source Lemma 10 in its original M-normalization, not an eta alias. -/
theorem iwaniecAuxLemmaTen :
    (fun s : Real => iwaniecAuxM s * s * Real.log s / iwaniecAuxM (s - 1))
      =O[atTop] (fun _s : Real => (1 : Real)) := by
  apply Asymptotics.IsBigO.of_bound 4
  filter_upwards [eventually_ge_atTop (6 : Real)] with s hs
  have hM := iwaniecAuxM_pos (s := s) (by linarith)
  have hlag := iwaniecAuxM_pos (s := s - 1) (by linarith)
  have hlog : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hnn : 0 ≤ iwaniecAuxM s * s * Real.log s / iwaniecAuxM (s - 1) :=
    div_nonneg (mul_nonneg (mul_nonneg hM.le (by linarith)) hlog) hlag.le
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn, abs_one, mul_one]
  rw [div_le_iff₀ hlag]
  exact (iwaniecAuxM_s_log_lt_four_lag hs).le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryCorollaryHigh -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The literal quotient in the corollary to source Lemma 10. -/
def iwaniecAuxCorollaryRatio (rank : Nat) (s : Real) : Real :=
  iwaniecAuxG (rank + 1) s * (s - 1) ^ 2 * Real.log s /
    (iwaniecAuxG rank (s - 1) * s)

theorem iwaniecAuxG_le_two (rank : Nat) {s : Real} (hs : 2 ≤ s) : iwaniecAuxG rank s ≤ 2 := by
  have hb := (iwaniecAuxG_bounds rank hs).2
  have hM := iwaniecAuxM_le_three hs
  linarith

theorem iwaniecAuxCorollaryRatio_lt_eight (rank : Nat) {s : Real} (hs : 6 ≤ s) :
    iwaniecAuxCorollaryRatio rank s < 8 := by
  have hsPos : 0 < s := by linarith
  have hlog : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hM := iwaniecAuxM_pos (s := s) (by linarith)
  have hlag := iwaniecAuxM_pos (s := s - 1) (by linarith)
  have hGPos := iwaniecAuxG_pos rank (s := s - 1) (by linarith)
  have htop := (iwaniecAuxG_bounds (rank + 1) (s := s) (by linarith)).2
  have hbottom := (iwaniecAuxG_bounds rank (s := s - 1) (by linarith)).1
  have hsq : (s - 1) ^ 2 ≤ s ^ 2 := by nlinarith
  have hmain := iwaniecAuxM_s_log_lt_four_lag hs
  have hfirst : iwaniecAuxG (rank + 1) s * (s - 1) ^ 2 * Real.log s ≤
      (2 * iwaniecAuxM s / 3) * s ^ 2 * Real.log s := by
    apply mul_le_mul_of_nonneg_right _ hlog
    exact mul_le_mul htop hsq (sq_nonneg (s - 1)) (by positivity)
  have hsecond : (2 * iwaniecAuxM s / 3) * s ^ 2 * Real.log s <
      (8 * iwaniecAuxM (s - 1) / 3) * s := by
    have h := mul_lt_mul_of_pos_right hmain (show 0 < 2 * s / 3 by linarith)
    convert h using 1 <;> ring
  have hthird : (8 * iwaniecAuxM (s - 1) / 3) * s ≤
      8 * (iwaniecAuxG rank (s - 1) * s) := by
    have h := mul_le_mul_of_nonneg_right hbottom (show 0 ≤ 8 * s by linarith)
    convert h using 1 <;> ring
  unfold iwaniecAuxCorollaryRatio
  rw [div_lt_iff₀ (mul_pos hGPos hsPos)]
  exact (hfirst.trans_lt hsecond).trans_le hthird

theorem iwaniecAuxCorollaryRatio_initial_bound
    (rank : Nat) {s : Real} (hs : s ∈ Set.Icc (3 : Real) 6) :
    iwaniecAuxCorollaryRatio rank s ≤ 300 / iwaniecAuxM 5 := by
  have hsPos : 0 < s := by linarith [hs.1]
  have hlog : 0 ≤ Real.log s := Real.log_nonneg (by linarith [hs.1])
  have hlogUpper : Real.log s ≤ 6 := by
    have h := Real.log_le_sub_one_of_pos hsPos
    linarith [hs.2]
  have hsq : (s - 1) ^ 2 ≤ 25 := by nlinarith [hs.1, hs.2]
  have htop := iwaniecAuxG_le_two (rank + 1) (s := s) (by linarith [hs.1])
  have htopPos := iwaniecAuxG_pos (rank + 1) (s := s) (by linarith [hs.1])
  have hbottomPos := iwaniecAuxG_pos rank (s := s - 1) (by linarith [hs.1])
  have hM5 := iwaniecAuxM_pos (s := 5) (by norm_num)
  have hMprev : iwaniecAuxM 5 ≤ iwaniecAuxM (s - 1) :=
    iwaniecAuxM_antitoneOn (show 2 ≤ s - 1 by linarith [hs.1]) (by norm_num) (by linarith [hs.2])
  have hbottom := (iwaniecAuxG_bounds rank (s := s - 1) (by linarith [hs.1])).1
  have hden : iwaniecAuxM 5 ≤ iwaniecAuxG rank (s - 1) * s := by
    have hthree : 3 * iwaniecAuxG rank (s - 1) ≤ iwaniecAuxG rank (s - 1) * s := by
      nlinarith [hs.1]
    linarith
  have hnum : iwaniecAuxG (rank + 1) s * (s - 1) ^ 2 * Real.log s ≤ 300 := by
    have hprod := mul_le_mul htop hsq (sq_nonneg (s - 1)) (by norm_num : (0 : Real) ≤ 2)
    have hscaled := mul_le_mul hprod hlogUpper hlog (by norm_num : (0 : Real) ≤ 2 * 25)
    norm_num at hscaled
    exact hscaled
  unfold iwaniecAuxCorollaryRatio
  have hnumNonneg : 0 ≤ iwaniecAuxG (rank + 1) s * (s - 1) ^ 2 * Real.log s :=
    mul_nonneg (mul_nonneg htopPos.le (sq_nonneg (s - 1))) hlog
  exact (div_le_div_of_nonneg_left hnumNonneg hM5 hden).trans
    (div_le_div_of_nonneg_right hnum hM5.le)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryCorollary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecAuxCorollaryConstant : Real := 1000 / iwaniecAuxM 5

theorem iwaniecAuxCorollaryConstant_gt_three_hundred : (300 : Real) < iwaniecAuxCorollaryConstant := by
  unfold iwaniecAuxCorollaryConstant
  rw [lt_div_iff₀ (iwaniecAuxM_pos (by norm_num : (2 : Real) ≤ 5))]
  have hM := iwaniecAuxM_le_three (s := 5) (by norm_num)
  linarith

theorem iwaniecAuxCorollaryRatio_lt_constant_highDomain
    (rank : Nat) {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxCorollaryRatio rank s < iwaniecAuxCorollaryConstant := by
  by_cases hsSix : 6 ≤ s
  · exact (iwaniecAuxCorollaryRatio_lt_eight rank hsSix).trans
      (lt_trans (by norm_num : (8 : Real) < 300) iwaniecAuxCorollaryConstant_gt_three_hundred)
  · have h := iwaniecAuxCorollaryRatio_initial_bound rank ⟨hs, (lt_of_not_ge hsSix).le⟩
    apply h.trans_lt
    unfold iwaniecAuxCorollaryConstant
    exact div_lt_div_of_pos_right (by norm_num) (iwaniecAuxM_pos (by norm_num : (2 : Real) ≤ 5))

theorem iwaniecAuxCorollaryRatio_odd_initial
    (rank : Nat) (hr : ¬Even rank) {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    iwaniecAuxCorollaryRatio rank s ≤ 12 := by
  have hbottom : iwaniecAuxG rank (s - 1) = 1 := by
    rw [iwaniecAuxG, if_neg hr, iwaniecAuxUpper_initial (by linarith [hs.2])]
  have htop := iwaniecAuxG_le_two (rank + 1) hs.1
  have htopPos := iwaniecAuxG_pos (rank + 1) hs.1
  have hlog : 0 ≤ Real.log s := Real.log_nonneg (by linarith [hs.1])
  have hlogUpper : Real.log s ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s by linarith [hs.1])
    linarith [hs.2]
  have hsq : (s - 1) ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2]
  have hprod := mul_le_mul htop hsq (sq_nonneg (s - 1)) (by norm_num : (0 : Real) ≤ 2)
  have hnum := mul_le_mul hprod hlogUpper hlog (by norm_num : (0 : Real) ≤ 2 * 4)
  unfold iwaniecAuxCorollaryRatio
  rw [hbottom, one_mul, div_le_iff₀ (show 0 < s by linarith [hs.1])]
  nlinarith [hs.1]

/-- Corollary to source Lemma 10 with one proved absolute fixedValue and
the literal parity-dependent open endpoint `(5+(-1)^rank)/2`. -/
theorem iwaniecAuxLemmaTenCorollary (rank : Nat) {s : Real}
    (hs : (5 + (-1 : Real) ^ rank) / 2 < s) :
    iwaniecAuxG (rank + 1) s * (s - 1) ^ 2 * Real.log s /
        (iwaniecAuxG rank (s - 1) * s) < iwaniecAuxCorollaryConstant := by
  change iwaniecAuxCorollaryRatio rank s < iwaniecAuxCorollaryConstant
  by_cases hsThree : 3 ≤ s
  · exact iwaniecAuxCorollaryRatio_lt_constant_highDomain rank hsThree
  · have hr : ¬Even rank := by
      intro heven
      rw [neg_one_pow_eq_ite, if_pos heven] at hs
      norm_num at hs
      linarith
    have hsTwo : 2 ≤ s := by
      rw [neg_one_pow_eq_ite, if_neg hr] at hs
      norm_num at hs
      linarith
    exact (iwaniecAuxCorollaryRatio_odd_initial rank hr ⟨hsTwo, (lt_of_not_ge hsThree).le⟩).trans_lt
      (lt_trans (by norm_num : (12 : Real) < 300) iwaniecAuxCorollaryConstant_gt_three_hundred)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryXiRange -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The literal lower threshold in source Lemma 11. -/
def iwaniecAuxSZero : Real := Real.exp ((120 * iwaniecAuxCorollaryConstant) ^ (5 / 2 : Real))

theorem iwaniecAuxSZero_large : (12288 : Real) < iwaniecAuxSZero := by
  have hC := iwaniecAuxCorollaryConstant_gt_three_hundred
  have hb : 1 ≤ 120 * iwaniecAuxCorollaryConstant := by linarith
  have hp := Real.self_le_rpow_of_one_le hb (by norm_num : (1 : Real) ≤ 5 / 2)
  have he := Real.add_one_le_exp ((120 * iwaniecAuxCorollaryConstant) ^ (5 / 2 : Real))
  unfold iwaniecAuxSZero
  linarith

theorem iwaniecAuxSZero_log_threshold {s : Real} (hs : iwaniecAuxSZero < s) :
    (120 * iwaniecAuxCorollaryConstant) ^ (5 / 2 : Real) < Real.log s := by
  have h := Real.log_lt_log (Real.exp_pos ((120 * iwaniecAuxCorollaryConstant) ^ (5 / 2 : Real))) hs
  simpa only [iwaniecAuxSZero, Real.log_exp] using h

theorem iwaniecAuxSZero_log_two_fifths {s : Real} (hs : iwaniecAuxSZero < s) :
    120 * iwaniecAuxCorollaryConstant < Real.log s ^ (2 / 5 : Real) := by
  have hC := iwaniecAuxCorollaryConstant_gt_three_hundred
  have hb : 0 ≤ 120 * iwaniecAuxCorollaryConstant := by linarith
  have h := Real.rpow_lt_rpow (Real.rpow_nonneg hb _) (iwaniecAuxSZero_log_threshold hs)
    (by norm_num : (0 : Real) < 2 / 5)
  rw [← Real.rpow_mul hb] at h
  norm_num at h
  exact h

theorem log_three_ge_sixteen_fifteenths : (16 / 15 : Real) ≤ Real.log 3 := by
  have htwo := Real.le_log_one_add_of_nonneg (show (0 : Real) ≤ 1 by norm_num)
  have hhalf := Real.le_log_one_add_of_nonneg (show (0 : Real) ≤ 1 / 2 by norm_num)
  norm_num at htwo hhalf
  have heq : Real.log (3 : Real) = Real.log (3 / 2 : Real) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (3 / 2 : Real) ≠ 0) (by norm_num : (2 : Real) ≠ 0)]
    norm_num
  linarith

theorem loglog_three_ge_two_thirty_firsts : (2 / 31 : Real) ≤ Real.log (Real.log 3) := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : Real) ≤ 1 / 15 by norm_num)
  norm_num at h
  exact h.trans (Real.log_le_log (by norm_num : (0 : Real) < 16 / 15) log_three_ge_sixteen_fifteenths)

theorem iwaniecShiftedLogLog_gt_sixteenth {level : Real} (hy : 1 < level) :
    (1 / 16 : Real) < Real.log (Real.log (3 * level)) := by
  have hlog3 : 0 < Real.log (3 : Real) := Real.log_pos (by norm_num)
  have hinner : Real.log (3 : Real) ≤ Real.log (3 * level) :=
    Real.log_le_log (by norm_num) (by linarith)
  have houter := Real.log_le_log hlog3 hinner
  linarith [loglog_three_ge_two_thirty_firsts]

theorem iwaniecPaperXi_le_small_when_loglog_small
    {level : Real} (hy : 1 < level) (hu : Real.log (Real.log (3 * level)) ≤ 1) :
    iwaniecPaperXi level ≤ 12288 := by
  let u := Real.log (Real.log (3 * level))
  have huLower : (1 / 16 : Real) < u := iwaniecShiftedLogLog_gt_sixteenth hy
  have huPos : 0 < u := by linarith
  have huOne : u ≤ 1 := hu
  have hpow : (1 / 4096 : Real) ≤ u ^ (11 / 5 : Real) := by
    have hcube : (1 / 4096 : Real) ≤ u ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 1 / 16) huLower.le 3
      norm_num at h
      exact h
    have hexponent := Real.rpow_le_rpow_of_exponent_ge huPos huOne (show (11 / 5 : Real) ≤ 3 by norm_num)
    norm_num at hexponent
    exact hcube.trans hexponent
  have hlogInner : 0 < Real.log (3 * level) := Real.log_pos (by linarith)
  have hupperInner : Real.log (3 * level) ≤ Real.exp 1 := by
    have h := Real.exp_le_exp.mpr hu
    rw [Real.exp_log hlogInner] at h
    exact h
  have hL : Real.log level < 3 :=
    (Real.log_le_log (by linarith : 0 < level) (by linarith : level ≤ 3 * level)).trans_lt
      (hupperInner.trans_lt Real.exp_one_lt_three)
  unfold iwaniecPaperXi
  change Real.log level / u ^ (11 / 5 : Real) ≤ 12288
  rw [div_le_iff₀ (Real.rpow_pos_of_pos huPos _)]
  linarith

theorem iwaniecAuxRange_loglog_gt_one
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s ≤ iwaniecPaperXi level) :
    1 < Real.log (Real.log (3 * level)) := by
  by_contra hnot
  have hsmall := iwaniecPaperXi_le_small_when_loglog_small hy (le_of_not_gt hnot)
  linarith [iwaniecAuxSZero_large]

theorem iwaniecAuxRange_log_le_shiftedLogLog
    {level s : Real} (hy : 1 < level) (hs : iwaniecAuxSZero < s) (hxi : s ≤ iwaniecPaperXi level) :
    Real.log s ≤ Real.log (Real.log (3 * level)) := by
  have hu := iwaniecAuxRange_loglog_gt_one hy hs hxi
  have hden : 1 ≤ Real.log (Real.log (3 * level)) ^ (11 / 5 : Real) :=
    Real.one_le_rpow hu.le (by norm_num)
  have hL := Real.log_pos hy
  have hxiL : iwaniecPaperXi level ≤ Real.log level := by
    exact div_le_self hL.le hden
  have hsPos : 0 < s := by linarith [iwaniecAuxSZero_large]
  have hLUpper : Real.log level ≤ Real.log (3 * level) := Real.log_le_log (by linarith) (by linarith)
  exact Real.log_le_log hsPos ((hxi.trans hxiL).trans hLUpper)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryWeightCalculus -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Literal base in the source's Lemmas 11 and 12; the first parameter
is y itself, so the denominator is exactly `(log y)^2`. -/
def iwaniecAuxWeightBase (level s : Real) : Real :=
  1 + s ^ 2 * Real.log s ^ 5 / Real.log level ^ 2

def iwaniecAuxWeightPower (level s : Real) : Real :=
  iwaniecAuxWeightBase level s ^ (5 * s)

def iwaniecAuxWeightLowerPower (level s : Real) : Real :=
  iwaniecAuxWeightBase level s ^ (5 * (s - 1))

def iwaniecAuxWeightLogDerivative (level s : Real) : Real :=
  5 * Real.log (iwaniecAuxWeightBase level s) +
    5 * s * (2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) /
      (s ^ 2 * Real.log s ^ 5 + Real.log level ^ 2)

theorem iwaniecAuxWeightBase_one_le (level : Real) {s : Real} (hs : 1 ≤ s) :
    1 ≤ iwaniecAuxWeightBase level s := by
  have hl := Real.log_nonneg hs
  unfold iwaniecAuxWeightBase
  have hnn := div_nonneg (mul_nonneg (sq_nonneg s) (pow_nonneg hl 5)) (sq_nonneg (Real.log level))
  linarith

theorem iwaniecAuxWeightBase_pos (level : Real) {s : Real} (hs : 1 ≤ s) :
    0 < iwaniecAuxWeightBase level s := lt_of_lt_of_le zero_lt_one (iwaniecAuxWeightBase_one_le level hs)

theorem iwaniecAuxWeightPower_pos (level : Real) {s : Real} (hs : 1 ≤ s) :
    0 < iwaniecAuxWeightPower level s := Real.rpow_pos_of_pos (iwaniecAuxWeightBase_pos level hs) _

theorem iwaniecAuxWeightLowerPower_pos (level : Real) {s : Real} (hs : 1 ≤ s) :
    0 < iwaniecAuxWeightLowerPower level s := Real.rpow_pos_of_pos (iwaniecAuxWeightBase_pos level hs) _

theorem iwaniecAuxWeightBase_hasDerivAt (level : Real) {s : Real} (hs : 0 < s) :
    HasDerivAt (iwaniecAuxWeightBase level)
      ((2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) / Real.log level ^ 2) s := by
  have hlog := (hasDerivAt_id s).log hs.ne'
  have hraw := ((((hasDerivAt_id s).pow 2).mul (hlog.pow 5)).div_const (Real.log level ^ 2)).const_add 1
  refine hraw.congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  field_simp [hs.ne'] <;> ring

theorem iwaniecAuxWeightBase_logDerivative_identity
    {level s : Real} (hy : 1 < level) (hs : 1 ≤ s) :
    ((2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) / Real.log level ^ 2) /
      iwaniecAuxWeightBase level s =
        (2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) /
          (s ^ 2 * Real.log s ^ 5 + Real.log level ^ 2) := by
  have hlog := Real.log_nonneg hs
  have hL := Real.log_pos hy
  have hden : 0 < s ^ 2 * Real.log s ^ 5 + Real.log level ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg s) (pow_nonneg hlog 5)) (sq_pos_of_pos hL)
  unfold iwaniecAuxWeightBase
  field_simp [hL.ne', hden.ne'] <;> ring

theorem iwaniecAuxWeightPower_hasDerivAt
    {level s : Real} (hy : 1 < level) (hs : 1 ≤ s) :
    HasDerivAt (iwaniecAuxWeightPower level)
      (iwaniecAuxWeightPower level s * iwaniecAuxWeightLogDerivative level s) s := by
  have hbase := iwaniecAuxWeightBase_hasDerivAt level (show 0 < s by linarith)
  have hexp : HasDerivAt (fun t : Real => 5 * t) 5 s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 5
  have hraw := hbase.rpow hexp (iwaniecAuxWeightBase_pos level hs)
  refine hraw.congr_deriv ?_
  rw [Real.rpow_sub_one (iwaniecAuxWeightBase_pos level hs).ne']
  have hf := iwaniecAuxWeightBase_logDerivative_identity hy hs
  unfold iwaniecAuxWeightPower iwaniecAuxWeightLogDerivative
  calc
    _ = (iwaniecAuxWeightBase level s ^ (5 * s)) *
        (5 * Real.log (iwaniecAuxWeightBase level s) + 5 * s *
          (((2 * s * Real.log s ^ 5 + 5 * s * Real.log s ^ 4) / Real.log level ^ 2) /
            iwaniecAuxWeightBase level s)) := by ring
    _ = _ := by rw [hf]; ring

theorem iwaniecAuxWeightPower_split (level : Real) {s : Real} (hs : 1 ≤ s) :
    iwaniecAuxWeightPower level s =
      iwaniecAuxWeightLowerPower level s * iwaniecAuxWeightBase level s ^ 5 := by
  unfold iwaniecAuxWeightPower iwaniecAuxWeightLowerPower
  rw [show (5 : Real) * s = 5 * (s - 1) + 5 by ring,
    Real.rpow_add (iwaniecAuxWeightBase_pos level hs)]
  norm_num

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperABoundedLevel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecPaperAMajorant (C : Real) (rank : Nat) (level s : Real) : Real :=
  C * ((rank : Real) / ((rank : Real) + 1)) * iwaniecAuxWeightPower level s *
    iwaniecAuxG (rank + 1) s / Real.log level ^ 2 * level

theorem iwaniecAuxG_lower_anchor (rank : Nat) {s T : Real}
    (hs : iwaniecAuxGStart rank ≤ s) (hT : 2 ≤ T) (hsT : s ≤ T) :
    iwaniecAuxM T / 3 ≤ iwaniecAuxG rank s :=
  (iwaniecAuxG_bounds rank hT).1.trans
    (iwaniecAuxG_antitoneOn_exactDomain rank hs (hs.trans hsT) hsT)

theorem iwaniecPaperXi_le_bounded_log {level Y : Real}
    (hy : 1 < level) (hY : level ≤ Y) (hlogY : 12288 ≤ Real.log Y) :
    iwaniecPaperXi level ≤ 2 * Real.log Y := by
  by_cases hu : Real.log (Real.log (3 * level)) ≤ 1
  · have hh := iwaniecPaperXi_le_small_when_loglog_small hy hu
    linarith
  · have hu1 : 1 ≤ Real.log (Real.log (3 * level)) := (lt_of_not_ge hu).le
    have hpow := Real.one_le_rpow hu1 (by norm_num : (0 : Real) ≤ 11 / 5)
    have hlog := Real.log_le_log (by linarith : 0 < level) hY
    have hxi : iwaniecPaperXi level ≤ Real.log level := div_le_self (Real.log_pos hy).le hpow
    linarith

theorem iwaniecPaperAMajorant_factor_lower {C L M f W G : Real}
    (hM : 0 < M) (hC : 6 * L ^ 2 / M ≤ C) (hf : (1 / 2 : Real) ≤ f)
    (hW : 1 ≤ W) (hG : M / 3 ≤ G) :
    L ^ 2 ≤ C * f * W * G := by
  have hC0 : 0 ≤ C := (div_nonneg (by positivity) hM.le).trans hC
  have hf0 : 0 ≤ f := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hfirst := mul_le_mul hC hf (by norm_num : (0 : Real) ≤ 1 / 2) hC0
  have hsecond := mul_le_mul hfirst hW (by norm_num : (0 : Real) ≤ 1) (mul_nonneg hC0 hf0)
  have hthird := mul_le_mul hsecond hG (by positivity : 0 ≤ M / 3) (mul_nonneg (mul_nonneg hC0 hf0) hW0)
  have heq : (6 * L ^ 2 / M) * (1 / 2) * 1 * (M / 3) = L ^ 2 := by
    field_simp [hM.ne']
    <;> ring
  rwa [heq] at hthird

/-- The actual bounded-level branch of the count induction, using the
first term of the paper's c7 choice and its original rank prefactor. -/
theorem iwaniecPaperA_bounded_level_bound {C Y level s : Real} {rank : Nat}
    (hlogY : 12288 ≤ Real.log Y)
    (hC : (1 + Real.log Y) ^ 3 / iwaniecAuxM (2 * Real.log Y) ≤ C)
    (hr : 1 ≤ rank) (hy : 1 < level) (hyY : level ≤ Y)
    (hs : iwaniecAuxGStart (rank + 1) ≤ s) (hsxi : s ≤ iwaniecPaperXi level) :
    (iwaniecPaperA rank level s : Real) ≤ iwaniecPaperAMajorant C rank level s := by
  let LY := Real.log Y
  let L := Real.log level
  let M := iwaniecAuxM (2 * LY)
  have hL : 0 < L := Real.log_pos hy
  have hLY : 0 < LY := by dsimp [LY]; linarith
  have hM : 0 < M := iwaniecAuxM_pos (by dsimp [LY]; linarith)
  have hLLY : L ≤ LY := Real.log_le_log (by linarith) hyY
  have hLsq : L ^ 2 ≤ LY ^ 2 := by nlinarith only [hL, hLLY]
  have hpoly : 6 * LY ^ 2 ≤ (1 + LY) ^ 3 := by
    have hLY3 : 3 ≤ LY := by dsimp [LY]; linarith
    have hh : 0 ≤ LY ^ 2 * (LY - 3) := mul_nonneg (sq_nonneg LY) (sub_nonneg.mpr hLY3)
    nlinarith only [hh, hLY]
  have hCsmall : 6 * L ^ 2 / M ≤ C :=
    (div_le_div_of_nonneg_right (by nlinarith only [hLsq, hpoly] : 6 * L ^ 2 ≤ (1 + LY) ^ 3) hM.le).trans hC
  have hstart1 : 1 ≤ iwaniecAuxGStart (rank + 1) := by unfold iwaniecAuxGStart; split_ifs <;> norm_num
  have hs1 : 1 ≤ s := hstart1.trans hs
  have hW : 1 ≤ iwaniecAuxWeightPower level s :=
    Real.one_le_rpow (iwaniecAuxWeightBase_one_le level hs1) (by linarith)
  have hanchor := iwaniecAuxG_lower_anchor (rank + 1) hs
    (show 2 ≤ 2 * LY by dsimp [LY]; linarith) (hsxi.trans (iwaniecPaperXi_le_bounded_log hy hyY hlogY))
  have hrR : (1 : Real) ≤ rank := by exact_mod_cast hr
  have hratio : (1 / 2 : Real) ≤ (rank : Real) / ((rank : Real) + 1) := by
    apply (le_div_iff₀ (show 0 < (rank : Real) + 1 by positivity)).mpr
    linarith only [hrR]
  have hfactor := iwaniecPaperAMajorant_factor_lower hM hCsmall hratio hW hanchor
  have hnormalized : 1 ≤ (C * ((rank : Real) / ((rank : Real) + 1)) * iwaniecAuxWeightPower level s *
      iwaniecAuxG (rank + 1) s) / L ^ 2 := (le_div_iff₀ (sq_pos_of_pos hL)).mpr (by simpa using hfactor)
  have hcount := iwaniecPaperSupportCount_le_level rank (z := Real.exp (Real.log level / s)) hy
  have hscaled := mul_le_mul_of_nonneg_right hnormalized (show 0 ≤ level by linarith)
  exact hcount.trans (by simpa only [one_mul, iwaniecPaperAMajorant, L] using hscaled)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQInitialAnchor -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniec_seven_twelfths_le_log_two : (7 / 12 : Real) ≤ Real.log 2 := by
  have hfour := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : Real) < 4 / 3)
  have hthree := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : Real) < 3 / 2)
  have hsplit : Real.log (4 / 3 : Real) + Real.log (3 / 2 : Real) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (4 / 3 : Real) ≠ 0)
      (by norm_num : (3 / 2 : Real) ≠ 0)]
    norm_num
  norm_num at hfour hthree
  linarith only [hfour, hthree, hsplit]

/-- A strict margin inside the source's `2 log y` parameter range, paid
by the first admissible prime, not assumed for zero stopped mass. -/
theorem iwaniecPaperQ_positive_parameter_sharp (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : iwaniecAuxGStart rank ≤ s)
    (hQ : 0 < iwaniecPaperQ rank level s) : s < (12 / 7) * Real.log level := by
  have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
  have hs0 : 0 < s := by linarith
  have hcutoff : 2 < Real.exp (Real.log level / s) := by
    by_contra hn
    have hz := iwaniecPaperQ_zero_of_cutoff rank hy hs (le_of_not_gt hn)
    rw [hz] at hQ
    linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : Real) < 2) hcutoff
  rw [Real.log_exp] at hlog
  have hmul := (lt_div_iff₀ hs0).mp hlog
  have hsmall := mul_le_mul_of_nonneg_right iwaniec_seven_twelfths_le_log_two hs0.le
  nlinarith only [hmul, hsmall]

theorem iwaniecPaperQ_positive_bounded_margin (rank : Nat) {level Y s : Real}
    (hy : 1 < level) (hyY : level ≤ Y) (hY : 4 ≤ Real.log Y)
    (hs : iwaniecAuxGStart rank ≤ s) (hQ : 0 < iwaniecPaperQ rank level s) :
    s ≤ 2 * Real.log Y - 1 := by
  have hsharp := iwaniecPaperQ_positive_parameter_sharp rank hy hs hQ
  have hlog := Real.log_le_log (zero_lt_one.trans hy) hyY
  linarith only [hsharp, hlog, hY]

/-- The one-step gain from the literal auxiliary window identity (3.12). -/
theorem iwaniecAuxM_one_step_lower {T : Real} (hT : 3 ≤ T) :
    (T - 2) * iwaniecAuxM T ≤ iwaniecAuxM (T - 1) := by
  have hratio := (iwaniecAuxEta_bounds hT).1
  exact (le_div_iff₀ (iwaniecAuxM_pos (by linarith : 2 ≤ T))).mp hratio

theorem iwaniecAuxG_bounded_shifted_anchor (rank : Nat) {s L : Real}
    (hL : 2 ≤ L) (hs : iwaniecAuxGStart rank ≤ s) (hsL : s ≤ 2 * L - 1) :
    L * iwaniecAuxM (2 * L) / 3 ≤ iwaniecAuxG rank s := by
  have hM := iwaniecAuxM_pos (show 2 ≤ 2 * L by linarith)
  have hstep := iwaniecAuxM_one_step_lower (show 3 ≤ 2 * L by linarith)
  have hlinear : L * iwaniecAuxM (2 * L) ≤ iwaniecAuxM (2 * L - 1) :=
    (mul_le_mul_of_nonneg_right (by linarith : L ≤ 2 * L - 2) hM.le).trans hstep
  exact (div_le_div_of_nonneg_right hlinear (by norm_num : (0 : Real) ≤ 3)).trans
    (iwaniecAuxG_lower_anchor rank hs (by linarith : 2 ≤ 2 * L - 1) hsL)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQBoundedLevel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The literal Q main/error expression in Theorem 4: the full parity
profile, and G at rank r (not the support-count rank r+1). -/
def iwaniecPaperQMajorant (C : Real) (rank : Nat) (level s : Real) : Real :=
  iwaniecParitySieveProfile rank s / Real.log level +
    C * ((rank : Real) / ((rank : Real) + 1)) * iwaniecAuxWeightPower level s *
      iwaniecAuxG rank s / Real.log level ^ 2

theorem iwaniecPaperQMajorant_pos {C level s : Real} {rank : Nat}
    (hC : 0 < C) (hr : 1 ≤ rank) (hy : 1 < level)
    (hs : iwaniecAuxGStart rank ≤ s) : 0 < iwaniecPaperQMajorant C rank level s := by
  have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
  have hf := iwaniecParitySieveProfile_nonneg_exactDomain rank hs
  have hW := iwaniecAuxWeightPower_pos level (hstart.trans hs)
  have hG := iwaniecAuxG_pos_exactDomain rank hs
  have hr0 : (0 : Real) < rank := by exact_mod_cast (show 0 < rank by omega)
  have hlog := Real.log_pos hy
  unfold iwaniecPaperQMajorant
  exact add_pos_of_nonneg_of_pos (div_nonneg hf hlog.le) (by positivity)

theorem iwaniecPaperQMajorant_factor_lower {C X M f W G : Real}
    (hX : 0 ≤ X) (hM : 0 < M) (hC : (1 + X) ^ 3 / M ≤ C)
    (hf : (1 / 2 : Real) ≤ f) (hW : 1 ≤ W) (hG : X * M / 3 ≤ G) :
    (1 + X) ^ 3 * X / 6 ≤ C * f * W * G := by
  have hC0 : 0 ≤ C := (div_nonneg (by positivity) hM.le).trans hC
  have hf0 : 0 ≤ f := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hfirst := mul_le_mul hC hf (by norm_num : (0 : Real) ≤ 1 / 2) hC0
  have hsecond := mul_le_mul hfirst hW (by norm_num : (0 : Real) ≤ 1) (mul_nonneg hC0 hf0)
  have hthird := mul_le_mul hsecond hG (by positivity : 0 ≤ X * M / 3)
    (mul_nonneg (mul_nonneg hC0 hf0) hW0)
  have heq : ((1 + X) ^ 3 / M) * (1 / 2) * 1 * (X * M / 3) = (1 + X) ^ 3 * X / 6 := by
    field_simp [hM.ne']
    <;> ring
  rwa [heq] at hthird

theorem iwaniecPaperQ_initial_polynomial_budget {L X : Real}
    (hL : 0 ≤ L) (hLX : L ≤ X) (hX : 64 ≤ X) :
    3 * (1 + X) * L ^ 2 ≤ (1 + X) ^ 3 * X / 6 := by
  have hX0 : 0 ≤ X := by linarith
  have hsq : L ^ 2 ≤ X ^ 2 := by nlinarith only [hL, hLX]
  have hpoly : 18 * X ≤ (1 + X) ^ 2 := by
    have hh := mul_nonneg hX0 (show 0 ≤ X - 16 by linarith)
    nlinarith only [hh]
  have hscaled := mul_le_mul_of_nonneg_right hpoly (show 0 ≤ (1 + X) * X by positivity)
  have hsmall := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 3 * (1 + X) by positivity)
  nlinarith only [hscaled, hsmall]

/-- The bounded-level case of source (4.8), with exp(gamma), the rank
prefactor, and the actual weighted Q all paid by the source c7 term.
Zero mass is separated before deriving a nonempty-carrier parameter bound. -/
theorem iwaniecPaperQ_bounded_level_bound {C Y level s : Real} {rank : Nat}
    (hlogY : 64 ≤ Real.log Y)
    (hC : (1 + Real.log Y) ^ 3 / iwaniecAuxM (2 * Real.log Y) ≤ C)
    (hr : 1 ≤ rank) (hy : 1 < level) (hyY : level ≤ Y)
    (hs : iwaniecAuxGStart rank ≤ s) :
    Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ rank level s <
      iwaniecPaperQMajorant C rank level s := by
  let X := Real.log Y
  let L := Real.log level
  let M := iwaniecAuxM (2 * X)
  have hX : 64 ≤ X := hlogY
  have hX0 : 0 ≤ X := by linarith
  have hL : 0 < L := Real.log_pos hy
  have hM : 0 < M := iwaniecAuxM_pos (by dsimp [X]; linarith)
  have hC0 : 0 < C := (div_pos (by positivity : 0 < (1 + X) ^ 3) hM).trans_le hC
  by_cases hQ : 0 < iwaniecPaperQ rank level s
  · have hmargin := iwaniecPaperQ_positive_bounded_margin rank hy hyY (by linarith) hs hQ
    have hanchor := iwaniecAuxG_bounded_shifted_anchor rank (by linarith : 2 ≤ X) hs hmargin
    have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
    have hs1 : 1 ≤ s := hstart.trans hs
    have hW : 1 ≤ iwaniecAuxWeightPower level s :=
      Real.one_le_rpow (iwaniecAuxWeightBase_one_le level hs1) (by linarith)
    have hrR : (1 : Real) ≤ rank := by exact_mod_cast hr
    have hratio : (1 / 2 : Real) ≤ (rank : Real) / ((rank : Real) + 1) := by
      apply (le_div_iff₀ (show 0 < (rank : Real) + 1 by positivity)).mpr
      linarith only [hrR]
    have hfactor := iwaniecPaperQMajorant_factor_lower hX0 hM hC hratio hW hanchor
    have hlog := Real.log_le_log (zero_lt_one.trans hy) hyY
    have hpoly := iwaniecPaperQ_initial_polynomial_budget hL.le hlog hlogY
    have hnormalized : 3 * (1 + X) ≤
        C * ((rank : Real) / ((rank : Real) + 1)) * iwaniecAuxWeightPower level s *
          iwaniecAuxG rank s / L ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hL)).mpr (hpoly.trans hfactor)
    have hprofile : 0 ≤ iwaniecParitySieveProfile rank s / Real.log level :=
      div_nonneg (iwaniecParitySieveProfile_nonneg_exactDomain rank hs) hL.le
    have hexp : Real.exp Real.eulerMascheroniConstant < 3 :=
      (Real.exp_lt_exp.mpr (show Real.eulerMascheroniConstant < 1 by
        linarith [Real.eulerMascheroniConstant_lt_two_thirds])).trans Real.exp_one_lt_three
    have hmass := iwaniecPaperQ_bounded_level_log_bound rank hy hyY hs
    have hscaled : Real.exp Real.eulerMascheroniConstant * iwaniecPaperQ rank level s < 3 * (1 + X) :=
      (mul_lt_mul_of_pos_left hmass (Real.exp_pos _)).trans
        (mul_lt_mul_of_pos_right hexp (by positivity : 0 < 1 + X))
    unfold iwaniecPaperQMajorant
    have hh := hscaled.trans_le hnormalized
    dsimp [L] at hh
    linarith only [hh, hprofile]
  · have hz : iwaniecPaperQ rank level s = 0 :=
      le_antisymm (le_of_not_gt hQ) (iwaniecPaperQ_nonneg rank level s)
    rw [hz, mul_zero]
    exact iwaniecPaperQMajorant_pos hC0 hr hy hs

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperAEvenInitial -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperFiniteSupport_mono_cutoff (rank : Nat) (level : Real)
    {z Z : Real} (hz : z ≤ Z) :
    iwaniecPaperFiniteSupport rank level z ⊆ iwaniecPaperFiniteSupport rank level Z := by
  classical
  intro xs hxs
  obtain ⟨hordered, hdata⟩ := Finset.mem_filter.mp hxs
  have hsub := mem_iwaniecOrderedFactorSublists.mp hordered
  have hpool := iwaniecDescendingFactors_sublist_of_subset (iwaniecStrictPrimePool_mono hz)
  exact Finset.mem_filter.mpr ⟨mem_iwaniecOrderedFactorSublists.mpr (hsub.trans hpool), hdata⟩

theorem iwaniecPaperA_antitone_parameter (rank : Nat) {level s S : Real}
    (hy : 1 < level) (hs : 0 < s) (hsS : s ≤ S) :
    iwaniecPaperA rank level S ≤ iwaniecPaperA rank level s := by
  have hh := Finset.card_le_card (iwaniecPaperFiniteSupport_mono_cutoff rank level
    (iwaniecPaperCutoff_antitone hy hs hsS))
  simpa only [iwaniecPaperFiniteSupport_card, iwaniecPaperA] using hh

theorem iwaniecCubicFirst_all_cube_lt {level : Real} (xs : List Nat)
    (horder : xs.Pairwise (fun p q => q ≤ p)) (hadm : iwaniecCubicRealAdmissible 1 level xs) :
    ∀ p ∈ xs, (p : Real) ^ 3 < level := by
  cases xs with
  | nil => simp
  | cons q tail =>
      have hhead : (q : Real) ^ 3 < level := by simpa [iwaniecCubicRealAdmissible] using hadm.1
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hhead
      · have hpq := (List.pairwise_cons.mp horder).1 p hp
        exact (pow_le_pow_left₀ (Nat.cast_nonneg p : (0 : Real) ≤ p)
          (by exact_mod_cast hpq) 3).trans_lt hhead

theorem iwaniec_cube_lt_imp_lt_cutoff {level : Real} (hy : 1 < level) {p : Nat}
    (hp : (p : Real) ^ 3 < level) : (p : Real) < Real.exp (Real.log level / 3) := by
  have hcube : (Real.exp (Real.log level / 3)) ^ 3 = level := by
    calc
      _ = Real.exp (3 * (Real.log level / 3)) := (Real.exp_nat_mul (Real.log level / 3) 3).symm
      _ = Real.exp (Real.log level) := by congr 1; ring
      _ = level := Real.exp_log (show 0 < level by linarith)
  by_contra hn
  have hpow := pow_le_pow_left₀ (Real.exp_pos (Real.log level / 3)).le (le_of_not_gt hn) 3
  rw [hcube] at hpow
  linarith

theorem iwaniecPaperFiniteSupport_even_capped {rank : Nat} (hr : Even rank)
    {level z : Real} (hy : 1 < level) (hz : Real.exp (Real.log level / 3) ≤ z) :
    iwaniecPaperFiniteSupport rank level z =
      iwaniecPaperFiniteSupport rank level (Real.exp (Real.log level / 3)) := by
  classical
  apply Finset.Subset.antisymm _ (iwaniecPaperFiniteSupport_mono_cutoff rank level hz)
  intro xs hxs
  obtain ⟨hordered, hdata⟩ := Finset.mem_filter.mp hxs
  have hsub := mem_iwaniecOrderedFactorSublists.mp hordered
  have hadm : iwaniecCubicRealAdmissible 1 level xs := by simpa only [if_pos hr] using hdata.2.1
  have horder := (Finset.pairwise_sort (iwaniecStrictPrimePool z) (fun p q : Nat => q ≤ p)).sublist hsub
  have hcubes := iwaniecCubicFirst_all_cube_lt xs horder hadm
  have hsubset : xs.toFinset ⊆ iwaniecStrictPrimePool (Real.exp (Real.log level / 3)) := by
    intro p hp
    have hpList := List.mem_toFinset.mp hp
    have hpOld : p ∈ iwaniecStrictPrimePool z := by
      simpa only [iwaniecDescendingFactors, Finset.mem_sort] using hsub.subset hpList
    exact mem_iwaniecStrictPrimePool.mpr
      ⟨(mem_iwaniecStrictPrimePool.mp hpOld).1, iwaniec_cube_lt_imp_lt_cutoff hy (hcubes p hpList)⟩
  have hnew := iwaniecDescendingFactors_sublist_of_subset hsubset
  rw [iwaniecDescendingFactors_toFinset_of_orderedSublist hsub] at hnew
  exact Finset.mem_filter.mpr ⟨mem_iwaniecOrderedFactorSublists.mpr hnew, hdata⟩

theorem iwaniecPaperA_even_initial {rank : Nat} (hr : Even rank)
    {level s : Real} (hy : 1 < level) (hs : 0 < s) (hs3 : s ≤ 3) :
    iwaniecPaperA rank level s = iwaniecPaperA rank level 3 := by
  have hcap := iwaniecPaperFiniteSupport_even_capped hr hy (iwaniecPaperCutoff_antitone hy hs hs3)
  have hh := congrArg Finset.card hcap
  simpa only [iwaniecPaperFiniteSupport_card, iwaniecPaperA] using hh

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryGKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecAuxGKernel (rank : Nat) (s : Real) : Real :=
  iwaniecAuxG rank (s - 1) * s / (s - 1) ^ 2

theorem iwaniecAuxGKernel_pos (rank : Nat) {s : Real} (hs : 3 ≤ s) :
    0 < iwaniecAuxGKernel rank s :=
  div_pos (mul_pos (iwaniecAuxG_pos rank (by linarith)) (by linarith))
    (sq_pos_of_pos (by linarith))

theorem iwaniecAuxG_succ_hasDerivAt (rank : Nat) {s : Real} (hs : 3 < s) :
    HasDerivAt (iwaniecAuxG (rank + 1)) (-iwaniecAuxGKernel rank s) s := by
  by_cases hr : Even rank
  · have hf : iwaniecAuxG (rank + 1) = iwaniecAuxUpper := by
      funext t
      simp only [iwaniecAuxG, Nat.even_add_one, hr, not_true_eq_false, if_false]
    have hd : -iwaniecAuxGKernel rank s = -s / (s - 1) ^ 2 * iwaniecAuxLower (s - 1) := by
      unfold iwaniecAuxGKernel
      rw [iwaniecAuxG, if_pos hr]
      ring
    rw [hf, hd]
    exact iwaniecAuxUpper_hasDerivAt hs
  · have hf : iwaniecAuxG (rank + 1) = iwaniecAuxLower := by
      funext t
      simp only [iwaniecAuxG, Nat.even_add_one, hr, not_false_eq_true, if_true]
    have hd : -iwaniecAuxGKernel rank s = -s / (s - 1) ^ 2 * iwaniecAuxUpper (s - 1) := by
      unfold iwaniecAuxGKernel
      rw [iwaniecAuxG, if_neg hr]
      ring
    rw [hf, hd]
    exact iwaniecAuxLower_hasDerivAt hs

theorem iwaniecAuxGKernel_continuousOn (rank : Nat) :
    ContinuousOn (iwaniecAuxGKernel rank) (Set.Ioi (3 : Real)) := by
  have hshift : ContinuousOn (fun s : Real => iwaniecAuxG rank (s - 1)) (Set.Ioi (3 : Real)) := by
    apply (iwaniecAuxG_continuousOn rank).comp (continuousOn_id.sub continuousOn_const)
    intro s hs
    change (1 : Real) < s - 1
    linarith [hs.out]
  apply (hshift.mul continuousOn_id).div ((continuousOn_id.sub continuousOn_const).pow 2)
  intro s hs
  exact pow_ne_zero 2 (by linarith [hs.out] : s - 1 ≠ 0)

/-- The source corollary transported to its exact derivative kernel. -/
theorem iwaniecAuxG_log_lt_kernel (rank : Nat) {s : Real} (hs : 3 < s) :
    iwaniecAuxG (rank + 1) s * Real.log s < iwaniecAuxCorollaryConstant * iwaniecAuxGKernel rank s := by
  have hstart : (5 + (-1 : Real) ^ rank) / 2 < s := by
    rw [neg_one_pow_eq_ite]
    split_ifs <;> linarith
  have h := iwaniecAuxLemmaTenCorollary rank hstart
  rw [div_lt_iff₀ (mul_pos (iwaniecAuxG_pos rank (by linarith : 2 ≤ s - 1)) (by linarith))] at h
  unfold iwaniecAuxGKernel
  rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos (show 0 < s - 1 by linarith))]
  nlinarith

end

end Erdos1212Kernel
end
