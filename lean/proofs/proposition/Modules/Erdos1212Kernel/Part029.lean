import Erdos1212Kernel.Part025
import Erdos1212Kernel.Part026
import Erdos1212Kernel.Part027
import Erdos1212Kernel.Part028
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- Erdos1212Kernel.IwaniecXiShortDecay -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem iwaniecPaperXi_log
    {level : Real} (hlevel : 1 < level)
    (hu : 0 < Real.log (Real.log (3 * level))) :
    Real.log (iwaniecPaperXi level) =
      Real.log (Real.log level) -
        (11 / 5 : Real) * Real.log (Real.log (Real.log (3 * level))) := by
  unfold iwaniecPaperXi
  rw [Real.log_div (Real.log_pos hlevel).ne' (Real.rpow_pos_of_pos hu _).ne',
    Real.log_rpow hu]

theorem eventually_iwaniecLog_two_xi_le_shiftedLogLog :
    ∀ᶠ level : Real in atTop,
      Real.log (2 * iwaniecPaperXi level) ≤ Real.log (Real.log (3 * level)) := by
  filter_upwards [eventually_iwaniecXi_denominator_bound,
    tendsto_iwaniecLogLog_atTop.eventually (eventually_ge_atTop (2 : Real))]
    with level hdata ht
  obtain ⟨hy, htOne, hu, hden⟩ := hdata
  have hlogLevel : Real.log level ≤ Real.log (3 * level) :=
    Real.log_le_log (zero_lt_one.trans hy) (by linarith)
  have hlu : Real.log (Real.log level) ≤ Real.log (Real.log (3 * level)) :=
    Real.log_le_log (Real.log_pos hy) hlogLevel
  have huTwo : 2 ≤ Real.log (Real.log (3 * level)) := ht.trans hlu
  have hlogu : Real.log 2 ≤ Real.log (Real.log (Real.log (3 * level))) :=
    Real.log_le_log (by norm_num) huTwo
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxiPos : 0 < iwaniecPaperXi level :=
    div_pos (Real.log_pos hy) (Real.rpow_pos_of_pos hu _)
  rw [Real.log_mul (by norm_num) hxiPos.ne', iwaniecPaperXi_log hy hu]
  nlinarith

/-- Exact source-scale comparison for the short sum. -/
theorem eventually_iwaniecXi_short_exponent_bound :
    ∀ᶠ level : Real in atTop,
      iwaniecPaperXi level * Real.log (iwaniecPaperXi level) ^ (6 / 5 : Real) ≤
        Real.log level / Real.log (2 * iwaniecPaperXi level) := by
  filter_upwards [eventually_iwaniecXi_denominator_bound,
    eventually_iwaniecLog_two_xi_le_shiftedLogLog,
    tendsto_iwaniecPaperXi_atTop.eventually (eventually_gt_atTop (1 : Real))]
    with level hdata hlogUpper hxi
  obtain ⟨hy, ht, hu, hden⟩ := hdata
  have hxiPos : 0 < iwaniecPaperXi level := zero_lt_one.trans hxi
  have hlogXiPos : 0 < Real.log (iwaniecPaperXi level) := Real.log_pos hxi
  have hlogOrder : Real.log (iwaniecPaperXi level) ≤
      Real.log (2 * iwaniecPaperXi level) :=
    Real.log_le_log hxiPos (by linarith)
  have hlogTwoPos : 0 < Real.log (2 * iwaniecPaperXi level) :=
    hlogXiPos.trans_le hlogOrder
  have hpowLow := Real.rpow_le_rpow hlogXiPos.le hlogOrder
    (show (0 : Real) ≤ 6 / 5 by norm_num)
  have hpowHigh := Real.rpow_le_rpow hlogTwoPos.le hlogUpper
    (show (0 : Real) ≤ 11 / 5 by norm_num)
  have hquot := div_le_div_of_nonneg_right hpowHigh hlogTwoPos.le
  have hidentity : Real.log (2 * iwaniecPaperXi level) ^ (6 / 5 : Real) =
      Real.log (2 * iwaniecPaperXi level) ^ (11 / 5 : Real) /
        Real.log (2 * iwaniecPaperXi level) := by
    convert Real.rpow_sub_one hlogTwoPos.ne' (11 / 5 : Real) using 1 <;> norm_num
  have hbase : Real.log (iwaniecPaperXi level) ^ (6 / 5 : Real) ≤
      Real.log (Real.log (3 * level)) ^ (11 / 5 : Real) /
        Real.log (2 * iwaniecPaperXi level) := by
    exact hpowLow.trans (by rw [hidentity]; exact hquot)
  have hscaled := mul_le_mul_of_nonneg_left hbase hxiPos.le
  have hcancel : iwaniecPaperXi level *
      Real.log (Real.log (3 * level)) ^ (11 / 5 : Real) = Real.log level := by
    unfold iwaniecPaperXi
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu _).ne'
  rwa [← mul_div_assoc, hcancel] at hscaled

theorem eventually_iwaniecXiShortMajorant_source_bound :
    ∀ᶠ level : Real in atTop,
      iwaniecXiShortMajorant level ≤
        level * Real.exp
          (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) ^ (6 / 5 : Real) +
            iwaniecPaperXi level) := by
  have hexpXi := (Real.tendsto_exp_atTop.comp tendsto_iwaniecPaperXi_atTop).eventually
    (eventually_ge_atTop (3 : Real))
  filter_upwards [eventually_iwaniecXi_short_exponent_bound,
    eventually_gt_atTop (1 : Real), hexpXi] with level hexponent hlevel hthree
  have hdecay : Real.exp (-Real.log level / Real.log (2 * iwaniecPaperXi level)) ≤
      Real.exp (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) ^ (6 / 5 : Real)) := by
    apply Real.exp_le_exp.mpr
    convert neg_le_neg hexponent using 1 <;> ring
  unfold iwaniecXiShortMajorant
  calc
    3 * level * Real.exp (-Real.log level / Real.log (2 * iwaniecPaperXi level)) ≤
        3 * level * Real.exp
          (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) ^ (6 / 5 : Real)) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ ≤ Real.exp (iwaniecPaperXi level) *
        (level * Real.exp (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) ^ (6 / 5 : Real))) := by
      have h := mul_le_mul_of_nonneg_right hthree
        (show 0 ≤ level * Real.exp
          (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) ^ (6 / 5 : Real)) by positivity)
      simp only [Function.comp_apply] at h
      convert h using 1 <;> ring
    _ = _ := by rw [Real.exp_add]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecQXiLogComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem iwaniec_log_twenty_thirds_lt_two : Real.log (20 / 3 : Real) < 2 := by
  have he : (8 / 3 : Real) ≤ Real.exp 1 := by
    have hh := Real.sum_le_exp_of_nonneg (x := (1 : Real)) (by norm_num) 4
    norm_num [Finset.sum_range_succ] at hh
    exact hh
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : Real) ≤ 8 / 3) he 2
  have he2 : (20 / 3 : Real) < Real.exp 2 := by
    rw [show (2 : Real) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [hsq]
  exact (Real.log_lt_iff_lt_exp (by norm_num : (0 : Real) < 20 / 3)).mpr he2

theorem eventually_iwaniecQ_loglog_le_four_thirds_log_xi :
    ∀ᶠ level : Real in atTop, 1 < level ∧
      Real.log (Real.log level) ≤ (4 / 3 : Real) * Real.log (iwaniecPaperXi level) := by
  have hratio := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_iwaniecLogLogThree_atTop
  filter_upwards [eventually_gt_atTop (1 : Real), tendsto_iwaniecLogLog_atTop.eventually_ge_atTop 1,
    tendsto_iwaniecLogLogThree_atTop.eventually_ge_atTop 1,
    tendsto_iwaniecShiftedLogLog_difference.eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num)),
    hratio.eventually (Iio_mem_nhds (show (0 : Real) < 1 / 20 by norm_num))]
    with level hy ht hu hdiff hsmall
  let u := Real.log (Real.log (3 * level))
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hlogu : Real.log u ≤ u / 20 := by
    have hh := (div_lt_iff₀ hu0).mp (show Real.log u / u < 1 / 20 from hsmall)
    linarith
  have hd : u - Real.log (Real.log level) < 1 := hdiff
  refine ⟨hy, ?_⟩
  rw [iwaniecPaperXi_log hy hu0]
  change Real.log (Real.log level) ≤ (4 / 3 : Real) * (Real.log (Real.log level) - (11 / 5 : Real) * Real.log u)
  linarith only [hlogu, hd, ht]

theorem iwaniecQFar_power_lt_exponential {xi T : Real} (hxi : 1 < xi) (hT : 0 < T)
    (hlog : T ≤ (4 / 3 : Real) * Real.log xi) :
    (5 * T / xi) ^ xi < Real.exp (-xi * Real.log xi + xi * Real.log (Real.log xi) + 2 * xi) := by
  have hxi0 : 0 < xi := zero_lt_one.trans hxi
  have hlogxi : 0 < Real.log xi := Real.log_pos hxi
  have hnum : 5 * T ≤ (20 / 3 : Real) * Real.log xi := by nlinarith only [hlog]
  have hlognum := Real.log_le_log (show 0 < 5 * T by positivity) hnum
  rw [Real.log_mul (by norm_num : (20 / 3 : Real) ≠ 0) hlogxi.ne'] at hlognum
  have htop : Real.log (5 * T) < Real.log (Real.log xi) + 2 := by
    linarith [iwaniec_log_twenty_thirds_lt_two]
  rw [Real.rpow_def_of_pos (show 0 < 5 * T / xi by positivity),
    Real.log_div (by positivity : 5 * T ≠ 0) hxi0.ne']
  apply Real.exp_lt_exp.mpr
  have hh := mul_lt_mul_of_pos_left htop hxi0
  nlinarith only [hh]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQFarSource -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


/-- First displayed far-tail bound in the proof of Theorem 4, with
the actual Q carrier and one threshold uniform over every rank. -/
theorem eventually_iwaniecPaperQ_far_power_bound :
    ∀ᶠ level : Real in atTop, 1 < level ∧ 15 ≤ iwaniecPaperXi level ∧ ∀ rank : Nat,
      iwaniecPaperQ rank level (iwaniecPaperXi level - 1) <
        (5 * Real.log (Real.log level) / iwaniecPaperXi level) ^ iwaniecPaperXi level := by
  have hmargin := tendsto_iwaniecPaperXi_atTop.eventually eventually_iwaniecQFar_rounding_margin
  filter_upwards [eventually_iwaniecPaperQ_far_factorial_bound, hmargin,
    tendsto_iwaniecLogLog_atTop.eventually_ge_atTop 1,
    tendsto_iwaniecPaperXi_div_loglog_atTop.eventually_ge_atTop 6]
    with level hfactorial hround ht hratio
  have hT : 0 < Real.log (Real.log level) := by linarith
  have hscale := (le_div_iff₀ hT).mp hratio
  have hsmall : 5 * Real.log (Real.log level) < iwaniecPaperXi level := by linarith
  have hK := (iwaniecQFarDepth_bounds hfactorial.2.1).2.1.le
  refine ⟨hfactorial.1, hround.1, ?_⟩
  intro rank
  exact (hfactorial.2.2 rank).trans_lt
    (iwaniecQFar_rounded_power_lt hround.1 hround.2 ht hsmall hK)

/-- The source exponential far-tail rate, not an asymptotic placeholder.
No support-count bound or extra factor of level occurs in this mass estimate. -/
theorem eventually_iwaniecPaperQ_far_source_bound :
    ∀ᶠ level : Real in atTop, 1 < level ∧ ∀ rank : Nat,
      iwaniecPaperQ rank level (iwaniecPaperXi level - 1) <
        Real.exp (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) +
          iwaniecPaperXi level * Real.log (Real.log (iwaniecPaperXi level)) + 2 * iwaniecPaperXi level) := by
  filter_upwards [eventually_iwaniecPaperQ_far_power_bound, eventually_iwaniecQ_loglog_le_four_thirds_log_xi,
    tendsto_iwaniecLogLog_atTop.eventually_ge_atTop 1] with level hpower hlog ht
  refine ⟨hpower.1, ?_⟩
  intro rank
  exact (hpower.2.2 rank).trans
    (iwaniecQFar_power_lt_exponential (by linarith [hpower.2.1]) (by linarith) hlog.2)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecFarExponentComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem eventually_iwaniec_loglog_le_eighth_log :
    ∀ᶠ x : Real in atTop, 2 ≤ Real.log x ∧ Real.log (Real.log x) ≤ Real.log x / 8 := by
  have hlim := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,
    hlim.eventually (Iio_mem_nhds (show (0 : Real) < 1 / 8 by norm_num))] with x hx hh
  have hlog : 0 < Real.log x := by linarith
  have hscaled := (div_lt_iff₀ hlog).mp (show Real.log (Real.log x) / Real.log x < 1 / 8 from hh)
  exact ⟨hx, by linarith⟩

/-- The source's two far-exponent comparisons (4.4)--(4.5), before
substituting its actual xi(y). -/
theorem eventually_iwaniec_far_exponent_comparisons (C : Real) :
    ∀ᶠ x : Real in atTop, 3 ≤ x ∧
      Real.exp (-x * Real.log x + x * Real.log (Real.log x) + 2 * x) <
        Real.exp (-(x / 2) * Real.log x - x * Real.log (Real.log x) - 2 * C * x) ∧
      Real.exp (-x * Real.log x + x * Real.log (Real.log x) + 2 * x) <
        Real.exp (-x * Real.log x + 2 * x * Real.log (Real.log x) - 3 * C * x) := by
  filter_upwards [eventually_ge_atTop (3 : Real), eventually_iwaniec_loglog_le_eighth_log,
    Real.tendsto_log_atTop.eventually_gt_atTop (16 * C + 16),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop (3 * C + 2)]
    with x hx hlog hC hll
  have hx0 : 0 < x := by linarith
  change 3 * C + 2 < Real.log (Real.log x) at hll
  have hfirst : 4 * Real.log (Real.log x) + 4 * C + 4 < Real.log x := by linarith [hlog.1, hlog.2]
  refine ⟨hx, Real.exp_lt_exp.mpr ?_, Real.exp_lt_exp.mpr ?_⟩
  · have hh := mul_lt_mul_of_pos_left hfirst hx0
    nlinarith only [hh]
  · have hh := mul_lt_mul_of_pos_left hll hx0
    nlinarith only [hh]

def iwaniecFarHighExponent (C s : Real) : Real :=
  -s * Real.log s + 2 * s * Real.log (Real.log s) - 3 * C * s

theorem iwaniecFarHighExponent_hasDerivAt (C : Real) {s : Real} (hs : 1 < s) :
    HasDerivAt (iwaniecFarHighExponent C)
      (-Real.log s - 1 + 2 * Real.log (Real.log s) + 2 / Real.log s - 3 * C) s := by
  have hs0 : s ≠ 0 := by linarith
  have hlog : Real.log s ≠ 0 := (Real.log_pos hs).ne'
  have hd := (hasDerivAt_id s).log hs0
  have hdd := hd.log hlog
  have hh := (((hasDerivAt_id s).mul hd).neg.add
    (((hasDerivAt_id s).mul hdd).const_mul 2)).sub ((hasDerivAt_id s).const_mul (3 * C))
  unfold iwaniecFarHighExponent
  convert hh using 1
  · funext t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, id_eq]
    ring
  · simp only [id_eq]
    field_simp [hs0, hlog]
    <;> ring

theorem exists_iwaniecFarHighExponent_antitone {C : Real} (hC : 0 ≤ C) :
    ∃ S : Real, 3 ≤ S ∧ AntitoneOn (iwaniecFarHighExponent C) (Set.Ici S) := by
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.1 eventually_iwaniec_loglog_le_eighth_log
  let S := max S₀ 3
  refine ⟨S, le_max_right _ _, ?_⟩
  apply antitoneOn_of_deriv_nonpos (convex_Ici S)
  · intro s hs
    have hs3 : 3 ≤ s := (le_max_right _ _).trans hs
    exact (iwaniecFarHighExponent_hasDerivAt C (by linarith)).continuousAt.continuousWithinAt
  · intro s hs
    have hsi : s ∈ Set.Ici S := interior_subset hs
    have hs3 : 3 ≤ s := (le_max_right _ _).trans hsi
    exact (iwaniecFarHighExponent_hasDerivAt C (by linarith)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hsi : s ∈ Set.Ici S := interior_subset hs
    have hs3 : 3 ≤ s := (le_max_right _ _).trans hsi
    obtain ⟨hlog, hll⟩ := hS₀ s ((le_max_left _ _).trans hsi)
    have hinv : 2 / Real.log s ≤ 1 := (div_le_one₀ (by linarith)).mpr hlog
    rw [(iwaniecFarHighExponent_hasDerivAt C (by linarith)).deriv]
    linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecInductionFixedWeight -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem iwaniecWeightPower_fixed_linear_bound {level t : Real}
    (hy : 1 < level) (ht : 1 ≤ t)
    (hsmall : 5 * t ^ 3 * Real.log t ^ 5 / Real.log level ^ 2 ≤ 1) :
    iwaniecAuxWeightPower level t ≤ 1 + 10 * t ^ 3 * Real.log t ^ 5 / Real.log level ^ 2 := by
  let D := 5 * t ^ 3 * Real.log t ^ 5 / Real.log level ^ 2
  have ht0 : 0 ≤ t := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlogbase := Real.log_le_sub_one_of_pos (iwaniecAuxWeightBase_pos level ht)
  have hlogbound : Real.log (iwaniecAuxWeightBase level t) * (5 * t) ≤ D := by
    calc
      _ ≤ (iwaniecAuxWeightBase level t - 1) * (5 * t) :=
        mul_le_mul_of_nonneg_right hlogbase (show 0 ≤ 5 * t by positivity)
      _ = D := by dsimp [D]; unfold iwaniecAuxWeightBase; ring
  have hexp := Real.abs_exp_sub_one_le (x := D) (by rw [abs_of_nonneg hD]; exact hsmall)
  rw [abs_of_nonneg hD] at hexp
  have hupper : Real.exp D ≤ 1 + 2 * D := by have hh := (abs_le.mp hexp).2; linarith
  unfold iwaniecAuxWeightPower
  rw [Real.rpow_def_of_pos (iwaniecAuxWeightBase_pos level ht)]
  calc
    _ ≤ Real.exp D := Real.exp_le_exp.mpr hlogbound
    _ ≤ 1 + 2 * D := hupper
    _ = _ := by dsimp [D]; ring

theorem eventually_iwaniecWeightPower_fixed_linear_bound {t : Real} (ht : 1 ≤ t) :
    ∀ᶠ level : Real in atTop, 1 < level ∧
      iwaniecAuxWeightPower level t ≤ 1 + 10 * t ^ 3 * Real.log t ^ 5 / Real.log level ^ 2 := by
  let A := 5 * t ^ 3 * Real.log t ^ 5
  have hA : 0 ≤ A := by have hlog := Real.log_nonneg ht; dsimp [A]; positivity
  filter_upwards [eventually_gt_atTop (1 : Real), Real.tendsto_log_atTop.eventually_ge_atTop (max 1 A)]
    with level hy hL
  have hL1 : 1 ≤ Real.log level := (le_max_left _ _).trans hL
  have hAL : A ≤ Real.log level := (le_max_right _ _).trans hL
  have hsmall : A / Real.log level ^ 2 ≤ 1 := by
    apply (div_le_one₀ (sq_pos_of_pos (Real.log_pos hy))).mpr
    nlinarith only [hL1, hAL]
  exact ⟨hy, iwaniecWeightPower_fixed_linear_bound hy ht hsmall⟩

theorem iwaniec_induction_slack_scalar {q v a K : Real}
    (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hvq : v * q ≤ 1) (hlarge : a + K + a * K < v) :
    (1 - v * q) * (1 + a * q) * (1 + K * q) < 1 := by
  let D := a + K + a * K
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hv : 0 < v := hD.trans_lt hlarge
  have hprod : (1 + a * q) * (1 + K * q) ≤ 1 + D * q := by
    have hqSq : q ^ 2 ≤ q := by nlinarith only [hq, hq1]
    have hh := mul_le_mul_of_nonneg_left hqSq (mul_nonneg ha hK)
    dsimp [D]
    nlinarith only [hh]
  have hscaled := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 1 - v * q by linarith)
  have hstrict : (1 - v * q) * (1 + D * q) < 1 := by
    have hpos : 0 < (v - D) * q := mul_pos (sub_pos.mpr hlarge) hq
    have hcross : 0 ≤ v * D * q ^ 2 := by positivity
    nlinarith only [hpos, hcross]
  simpa only [mul_assoc] using hscaled.trans_lt hstrict

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecFarWeightLower -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem iwaniecFar_weight_base_lower {level s : Real}
    (hy : 1 < level) (hs : 3 ≤ s)
    (hu : 1 ≤ Real.log (Real.log (3 * level)))
    (hhalf : iwaniecPaperXi level / 2 ≤ s)
    (hlog : Real.log (Real.log (3 * level)) / 2 ≤ Real.log s) :
    Real.log (Real.log (3 * level)) ^ (3 / 5 : Real) / 128 ≤ iwaniecAuxWeightBase level s := by
  let u := Real.log (Real.log (3 * level))
  let L := Real.log level
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hL : 0 < L := Real.log_pos hy
  have hs0 : 0 < s := by linarith
  have hden : 0 < u ^ (11 / 5 : Real) := Real.rpow_pos_of_pos hu0 _
  have hLscale : L ≤ 2 * s * u ^ (11 / 5 : Real) := by
    apply (div_le_iff₀ hden).mp
    change iwaniecPaperXi level ≤ 2 * s
    linarith only [hhalf]
  have hLs := pow_le_pow_left₀ hL.le hLscale 2
  have hdenSq : (u ^ (11 / 5 : Real)) ^ 2 = u ^ (22 / 5 : Real) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu0.le]
    norm_num
  have hLs' : L ^ 2 ≤ 4 * s ^ 2 * u ^ (22 / 5 : Real) := by
    rw [mul_pow, mul_pow, hdenSq] at hLs
    norm_num at hLs
    exact hLs
  have hpowers : u ^ (3 / 5 : Real) * u ^ (22 / 5 : Real) = u ^ 5 := by
    rw [← Real.rpow_add hu0]
    norm_num
  have hscale := mul_le_mul_of_nonneg_left hLs' (Real.rpow_nonneg hu0.le (3 / 5 : Real))
  have hscale' : u ^ (3 / 5 : Real) * L ^ 2 ≤ 4 * s ^ 2 * u ^ 5 := by
    have heq : u ^ (3 / 5 : Real) * (4 * s ^ 2 * u ^ (22 / 5 : Real)) = 4 * s ^ 2 * u ^ 5 := by
      calc
        _ = 4 * s ^ 2 * (u ^ (3 / 5 : Real) * u ^ (22 / 5 : Real)) := by ring
        _ = _ := by rw [hpowers]
    rwa [heq] at hscale
  have hlogpow := pow_le_pow_left₀ (show 0 ≤ u / 2 by positivity) hlog 5
  have hlogpow' : u ^ 5 ≤ 32 * Real.log s ^ 5 := by nlinarith only [hlogpow]
  have hprod := mul_le_mul_of_nonneg_left hlogpow' (show 0 ≤ 4 * s ^ 2 by positivity)
  have hraw : u ^ (3 / 5 : Real) / 128 ≤ s ^ 2 * Real.log s ^ 5 / L ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    nlinarith only [hscale', hprod]
  unfold iwaniecAuxWeightBase
  exact hraw.trans (by dsimp [L]; linarith)

theorem iwaniecFar_weight_power_lower {level s : Real}
    (hy : 1 < level) (hs : 3 ≤ s)
    (hu : 1 ≤ Real.log (Real.log (3 * level)))
    (hhalf : iwaniecPaperXi level / 2 ≤ s)
    (hloglo : Real.log (Real.log (3 * level)) / 2 ≤ Real.log s)
    (hloghi : Real.log s ≤ Real.log (Real.log (3 * level))) :
    Real.exp (3 * s * Real.log (Real.log s) - (5 * Real.log 128) * s) ≤
      iwaniecAuxWeightPower level s := by
  let u := Real.log (Real.log (3 * level))
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hs0 : 0 < s := by linarith
  have hlogpos : 0 < Real.log s := Real.log_pos (by linarith)
  have hbase := iwaniecFar_weight_base_lower hy hs hu hhalf hloglo
  have hlogbase := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hu0 (3 / 5 : Real)) (by norm_num)) hbase
  rw [Real.log_div (Real.rpow_pos_of_pos hu0 (3 / 5 : Real)).ne' (by norm_num : (128 : Real) ≠ 0),
    Real.log_rpow hu0] at hlogbase
  have hloglog := Real.log_le_log hlogpos hloghi
  have hfirst := mul_le_mul_of_nonneg_right hlogbase (show 0 ≤ 5 * s by positivity)
  have hsecond := mul_le_mul_of_nonneg_left hloglog (show 0 ≤ 3 * s by positivity)
  unfold iwaniecAuxWeightPower
  rw [Real.rpow_def_of_pos (iwaniecAuxWeightBase_pos level (by linarith))]
  apply Real.exp_le_exp.mpr
  nlinarith only [hfirst, hsecond]

theorem eventually_iwaniecFar_log_comparisons :
    ∀ᶠ level : Real in atTop, 1 < level ∧ 1 ≤ Real.log (Real.log (3 * level)) ∧
      ∀ s : Real, iwaniecPaperXi level / 2 ≤ s → s ≤ iwaniecPaperXi level →
        3 ≤ s ∧ Real.log (Real.log (3 * level)) / 2 ≤ Real.log s ∧
          Real.log s ≤ Real.log (Real.log (3 * level)) := by
  have hratio := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_iwaniecLogLogThree_atTop
  filter_upwards [eventually_gt_atTop (1 : Real),
    tendsto_iwaniecLogLogThree_atTop.eventually_ge_atTop (max 10 (4 * (1 + Real.log 2))),
    tendsto_iwaniecPaperXi_atTop.eventually_ge_atTop 6,
    tendsto_iwaniecShiftedLogLog_difference.eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num)),
    hratio.eventually (Iio_mem_nhds (show (0 : Real) < 1 / 10 by norm_num))]
    with level hy hu hξ hdiff hsmall
  let u := Real.log (Real.log (3 * level))
  have hu10 : 10 ≤ u := (le_max_left _ _).trans hu
  have huconst : 4 * (1 + Real.log 2) ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hL : 0 < Real.log level := Real.log_pos hy
  have hξ0 : 0 < iwaniecPaperXi level := by linarith
  have hlogu : Real.log u ≤ u / 10 := by
    have hh := (div_lt_iff₀ hu0).mp (show Real.log u / u < 1 / 10 from hsmall)
    linarith only [hh]
  have hlogξ : Real.log (iwaniecPaperXi level) = Real.log (Real.log level) - (11 / 5 : Real) * Real.log u := by
    unfold iwaniecPaperXi
    rw [Real.log_div hL.ne' (Real.rpow_pos_of_pos hu0 _).ne', Real.log_rpow hu0]
  have hloghalf : u / 2 ≤ Real.log (iwaniecPaperXi level / 2) := by
    rw [Real.log_div hξ0.ne' (by norm_num : (2 : Real) ≠ 0), hlogξ]
    change u - Real.log (Real.log level) < 1 at hdiff
    nlinarith only [hdiff, hlogu, huconst, hu10]
  refine ⟨hy, by dsimp [u] at hu10; linarith, ?_⟩
  intro s hs hstop
  have hs3 : 3 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hlo := Real.log_le_log (div_pos hξ0 (by norm_num)) hs
  have hhi := Real.log_le_log hs0 (hstop.trans (iwaniecPaperXi_le_exp_loglog hy (by dsimp [u] at hu10; linarith)))
  rw [Real.log_exp] at hhi
  exact ⟨hs3, hloghalf.trans hlo, hhi⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecFarPointwiseComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniec_log_four_power_exp {L : Real} (hL : 0 < L) :
    L ^ 4 = Real.exp (4 * Real.log L) := by
  have hh := Real.exp_nat_mul (Real.log L) 4
  rw [Real.exp_log hL] at hh
  simpa only [Nat.cast_ofNat] using hh.symm

theorem iwaniecFar_small_parameter_compare (rank : Nat)
    {level C ξ s : Real} (hy : 1 < level) (hC : 0 ≤ C) (hξ : 6 ≤ ξ)
    (hlogξ : 1 ≤ Real.log ξ) (hs : iwaniecAuxGStart rank ≤ s) (hhalf : s ≤ ξ / 2)
    (hscale : 4 * Real.log (Real.log level) ≤ C * ξ)
    (hG : Real.exp (-(ξ / 2) * Real.log (ξ / 2) - (ξ / 2) * Real.log (Real.log (ξ / 2)) - C * (ξ / 2)) ≤
      iwaniecAuxG rank (ξ / 2)) :
    Real.exp (-(ξ / 2) * Real.log ξ - ξ * Real.log (Real.log ξ) - 2 * C * ξ) ≤
      iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 4 := by
  have hL := Real.log_pos hy
  have hξ0 : 0 < ξ := by linarith
  have hhalf0 : 0 < ξ / 2 := by linarith
  have hloghalf : 0 < Real.log (ξ / 2) := Real.log_pos (by linarith)
  have hlogOrder := Real.log_le_log hhalf0 (show ξ / 2 ≤ ξ by linarith)
  have hloglogOrder := Real.log_le_log hloghalf hlogOrder
  have hloglog0 : 0 ≤ Real.log (Real.log ξ) := Real.log_nonneg hlogξ
  have hterm1 := mul_le_mul_of_nonneg_left hlogOrder hhalf0.le
  have hterm2a := mul_le_mul_of_nonneg_left hloglogOrder hhalf0.le
  have hterm2b := mul_le_mul_of_nonneg_right (show ξ / 2 ≤ ξ by linarith) hloglog0
  have hterm2 := hterm2a.trans hterm2b
  have hterm3 := mul_le_mul_of_nonneg_left (show ξ / 2 ≤ ξ by linarith) hC
  have hexponent :
      (-(ξ / 2) * Real.log ξ - ξ * Real.log (Real.log ξ) - 2 * C * ξ) +
        4 * Real.log (Real.log level) ≤
      -(ξ / 2) * Real.log (ξ / 2) - (ξ / 2) * Real.log (Real.log (ξ / 2)) - C * (ξ / 2) := by
    nlinarith only [hterm1, hterm2, hterm3, hscale]
  have hGorder := iwaniecAuxG_antitoneOn_exactDomain rank hs (hs.trans hhalf) hhalf
  have hGsource := hG.trans hGorder
  have hnormalized : Real.exp (-(ξ / 2) * Real.log ξ - ξ * Real.log (Real.log ξ) - 2 * C * ξ) ≤
      iwaniecAuxG rank s / Real.log level ^ 4 := by
    apply (le_div_iff₀ (pow_pos hL 4)).mpr
    rw [iwaniec_log_four_power_exp hL, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr hexponent).trans hGsource
  have hstart1 : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split_ifs <;> norm_num
  have hW : 1 ≤ iwaniecAuxWeightPower level s :=
    Real.one_le_rpow (iwaniecAuxWeightBase_one_le level (hstart1.trans hs)) (by linarith)
  have hWG := mul_le_mul_of_nonneg_right hW (iwaniecAuxG_pos_exactDomain rank hs).le
  exact hnormalized.trans (div_le_div_of_nonneg_right (by simpa only [one_mul] using hWG) (pow_nonneg hL.le 4))

theorem iwaniecFar_large_parameter_compare (rank : Nat)
    {level C s : Real} (hy : 1 < level) (hs : 3 ≤ s)
    (hscale : 4 * Real.log (Real.log level) ≤ C * s)
    (hG : Real.exp (-s * Real.log s - s * Real.log (Real.log s) - C * s) ≤ iwaniecAuxG rank s)
    (hW : Real.exp (3 * s * Real.log (Real.log s) - C * s) ≤ iwaniecAuxWeightPower level s) :
    Real.exp (iwaniecFarHighExponent C s) ≤
      iwaniecAuxWeightPower level s * iwaniecAuxG rank s / Real.log level ^ 4 := by
  have hL := Real.log_pos hy
  have hprod := mul_le_mul hW hG (Real.exp_pos _).le
    (iwaniecAuxWeightPower_pos level (by linarith)).le
  have hprodeq : Real.exp (3 * s * Real.log (Real.log s) - C * s) *
      Real.exp (-s * Real.log s - s * Real.log (Real.log s) - C * s) =
      Real.exp (-s * Real.log s + 2 * s * Real.log (Real.log s) - 2 * C * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hprodeq] at hprod
  apply (le_div_iff₀ (pow_pos hL 4)).mpr
  rw [iwaniec_log_four_power_exp hL, ← Real.exp_add]
  apply le_trans _ hprod
  apply Real.exp_le_exp.mpr
  unfold iwaniecFarHighExponent
  linarith only [hscale]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecXiPrimeCutoff -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


def iwaniecXiPrimeCutoff (level : Real) : Real :=
  Real.exp (Real.log level / (iwaniecPaperXi level - 1))

theorem iwaniecShiftedLogLog_ge_logLog
    {level : Real} (hlevel : 1 < level) :
    Real.log (Real.log level) ≤ Real.log (Real.log (3 * level)) := by
  apply Real.log_le_log (Real.log_pos hlevel)
  exact Real.log_le_log (zero_lt_one.trans hlevel) (by linarith)

theorem tendsto_iwaniecShiftedLogLog_atTop :
    Tendsto (fun level : Real => Real.log (Real.log (3 * level))) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_iwaniecLogLog_atTop
  filter_upwards [eventually_gt_atTop (1 : Real)] with level hlevel
  exact iwaniecShiftedLogLog_ge_logLog hlevel

theorem iwaniecLogLevel_div_xi
    {level : Real} (hlevel : 1 < level)
    (hu : 0 < Real.log (Real.log (3 * level))) :
    Real.log level / iwaniecPaperXi level =
      Real.log (Real.log (3 * level)) ^ (11 / 5 : Real) := by
  unfold iwaniecPaperXi
  field_simp [(Real.log_pos hlevel).ne', (Real.rpow_pos_of_pos hu _).ne']

theorem tendsto_iwaniecXiPrimeCutoff_log_atTop :
    Tendsto (fun level : Real => Real.log level / (iwaniecPaperXi level - 1))
      atTop atTop := by
  have hpow := (tendsto_rpow_atTop (show (0 : Real) < 11 / 5 by norm_num)).comp
    tendsto_iwaniecShiftedLogLog_atTop
  apply tendsto_atTop_mono' atTop _ hpow
  filter_upwards [eventually_iwaniecXi_denominator_bound,
    tendsto_iwaniecPaperXi_atTop.eventually (eventually_gt_atTop (1 : Real))]
    with level hdata hxi
  obtain ⟨hy, ht, hu, hden⟩ := hdata
  dsimp only [Function.comp_def]
  rw [← iwaniecLogLevel_div_xi hy hu]
  exact div_le_div_of_nonneg_left (Real.log_pos hy).le (by linarith) (by linarith)

theorem tendsto_iwaniecXiPrimeCutoff_atTop :
    Tendsto iwaniecXiPrimeCutoff atTop atTop :=
  Real.tendsto_exp_atTop.comp tendsto_iwaniecXiPrimeCutoff_log_atTop

theorem eventually_iwaniecXiPrimeCutoff_loglog_upper :
    ∀ᶠ level : Real in atTop,
      Real.log (Real.log (iwaniecXiPrimeCutoff level)) ≤
        Real.log 2 + (11 / 5 : Real) * Real.log (Real.log (Real.log (3 * level))) := by
  filter_upwards [eventually_iwaniecXi_denominator_bound,
    tendsto_iwaniecPaperXi_atTop.eventually (eventually_ge_atTop (2 : Real))]
    with level hdata hxi
  obtain ⟨hy, ht, hu, hden⟩ := hdata
  have hxiPos : 0 < iwaniecPaperXi level := by linarith
  have hxiSub : 0 < iwaniecPaperXi level - 1 := by linarith
  have hratio : Real.log level / (iwaniecPaperXi level - 1) ≤
      2 * (Real.log level / iwaniecPaperXi level) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hxiSub hxiPos]
    nlinarith [Real.log_pos hy]
  rw [iwaniecLogLevel_div_xi hy hu] at hratio
  have hlog := Real.log_le_log (div_pos (Real.log_pos hy) hxiSub) hratio
  unfold iwaniecXiPrimeCutoff
  rw [Real.log_exp]
  rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hu _).ne', Real.log_rpow hu] at hlog

theorem eventually_iwaniecXiPrimeReciprocal_loglog_bound :
    ∀ᶠ level : Real in atTop,
      iwaniecStrictPrimeReciprocalSum (iwaniecXiPrimeCutoff level) ≤
        20 * (1 + Real.log (Real.log (Real.log level))) := by
  have hM := tendsto_iwaniecXiPrimeCutoff_atTop.eventually
    eventually_iwaniecStrictPrimeReciprocalSum_le_three_loglog
  have hdiff := tendsto_iwaniecShiftedLogLog_difference.eventually
    (gt_mem_nhds (show (0 : Real) < 1 by norm_num))
  filter_upwards [hM, hdiff, eventually_iwaniecXi_denominator_bound,
    eventually_iwaniecXiPrimeCutoff_loglog_upper]
    with level hM hdiff hdata hcutoff
  obtain ⟨hy, ht, hu, hden⟩ := hdata
  have huUpper : Real.log (Real.log (3 * level)) ≤ 2 * Real.log (Real.log level) := by
    linarith
  have hlogu := Real.log_le_log hu huUpper
  have htPos : 0 < Real.log (Real.log level) := by linarith
  rw [Real.log_mul (by norm_num) htPos.ne'] at hlogu
  have hlogt : 0 ≤ Real.log (Real.log (Real.log level)) := Real.log_nonneg ht
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
    linarith
  have hrecip := hM (iwaniecXiPrimeCutoff level) le_rfl
  linarith

theorem tendsto_iwaniecLog_over_sqrt_zero :
    Tendsto (fun t : Real => 60 * (1 + Real.log t) / Real.sqrt t) atTop (nhds 0) := by
  have hlog : Tendsto (fun t : Real => Real.log t / Real.sqrt t) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : Real)) (by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.sqrt_eq_rpow] using h
  have hone : Tendsto (fun t : Real => (1 : Real) / Real.sqrt t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h := (hone.add hlog).const_mul 60
  simpa only [add_zero, mul_zero, ← add_div, ← mul_div_assoc] using h

/-- Retain the actual prime cutoff of the paper's far point.  Its reciprocal
sum is much smaller than the upper bound at `y` itself. -/
theorem eventually_iwaniecXiPrimeReciprocal_exp_le_sqrt_loglog :
    ∀ᶠ level : Real in atTop,
      Real.exp 1 * iwaniecStrictPrimeReciprocalSum (iwaniecXiPrimeCutoff level) ≤
        Real.sqrt (Real.log (Real.log level)) := by
  have hsmall := (tendsto_iwaniecLog_over_sqrt_zero.comp tendsto_iwaniecLogLog_atTop).eventually
    (gt_mem_nhds (show (0 : Real) < 1 by norm_num))
  filter_upwards [eventually_iwaniecXiPrimeReciprocal_loglog_bound, hsmall,
    tendsto_iwaniecLogLog_atTop.eventually (eventually_ge_atTop (1 : Real))]
    with level hM hsmall ht
  have hMNonneg : 0 ≤ iwaniecStrictPrimeReciprocalSum (iwaniecXiPrimeCutoff level) :=
    Finset.sum_nonneg (fun p _hp => inv_nonneg.mpr (Nat.cast_nonneg p))
  have heM : Real.exp 1 * iwaniecStrictPrimeReciprocalSum (iwaniecXiPrimeCutoff level) ≤
      60 * (1 + Real.log (Real.log (Real.log level))) := by
    have he := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hMNonneg
    linarith
  have hroot : 0 < Real.sqrt (Real.log (Real.log level)) := Real.sqrt_pos.mpr (by linarith)
  have hbound := (div_lt_iff₀ hroot).1 hsmall
  exact heM.trans (by linarith)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecXiTailScalar -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Scalar long-tail comparison with the source's real split.  The small
prime sum will be supplied at the actual far cutoff, not at a larger pool. -/
theorem iwaniecXi_sqrt_tail_scalar
    {xi t : Real} (hxi : 2 ≤ xi) (hv : 2 ≤ Real.log xi)
    (hlogv : 6 ≤ Real.log (Real.log xi)) (ht : 1 ≤ t)
    (htv : t ≤ 2 * Real.log xi) :
    2 * (Real.sqrt t / iwaniecXiSplit xi) ^ iwaniecXiSplit xi ≤
      Real.exp (-xi * Real.log xi + xi * Real.log (Real.log xi)) := by
  let v := Real.log xi
  let q := 1 - 1 / v
  let a := iwaniecXiSplit xi
  have hxiPos : 0 < xi := by linarith
  have hvPos : 0 < v := by dsimp [v]; linarith
  have hvSub : 0 < v - 1 := by dsimp [v]; linarith
  have hqEq : q = (v - 1) / v := by dsimp [q]; field_simp
  have hqPos : 0 < q := by rw [hqEq]; exact div_pos hvSub hvPos
  have haEq : a = xi * q := by dsimp [a, q, iwaniecXiSplit, v]; ring
  have haPos : 0 < a := by rw [haEq]; exact mul_pos hxiPos hqPos
  have haLe : a ≤ xi := by
    dsimp [a, iwaniecXiSplit]
    exact sub_le_self _ (div_nonneg hxiPos.le hvPos.le)
  have hlogq := Real.one_sub_inv_le_log_of_pos hqPos
  have hinv : 1 - q⁻¹ = -1 / (v - 1) := by
    rw [hqEq]
    field_simp [hvSub.ne', hvPos.ne']
    ring
  rw [hinv] at hlogq
  have hrecip : (1 : Real) / (v - 1) ≤ 2 / v := by
    rw [div_le_div_iff₀ hvSub hvPos]
    dsimp [v]
    linarith
  have hlogqLower : -2 / v ≤ Real.log q := by
    have hneg : -2 / v ≤ -1 / (v - 1) := by
      simpa only [neg_div] using neg_le_neg hrecip
    exact hneg.trans hlogq
  have hloga : v - 2 / v ≤ Real.log a := by
    rw [haEq, Real.log_mul hxiPos.ne' hqPos.ne']
    convert add_le_add (le_refl v) hlogqLower using 1 <;> dsimp [v] <;> ring
  have haV : a * v = xi * (v - 1) := by
    dsimp [a, iwaniecXiSplit, v]
    field_simp [hvPos.ne']
  have hproduct : xi * (v - 1) - 2 * xi / v ≤ a * Real.log a := by
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left haLe (show (0 : Real) ≤ 2 by norm_num)) hvPos.le
    calc
      xi * (v - 1) - 2 * xi / v ≤ xi * (v - 1) - 2 * a / v := by linarith
      _ = a * (v - 2 / v) := by rw [← haV]; ring
      _ ≤ a * Real.log a := mul_le_mul_of_nonneg_left hloga haPos.le
  have htPos : 0 < t := by linarith
  have hrootPos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htPos
  have hrootOne : 1 ≤ Real.sqrt t := by
    simpa using Real.sqrt_le_sqrt ht
  have hlogRootNonneg : 0 ≤ Real.log (Real.sqrt t) := Real.log_nonneg hrootOne
  have hlogt : Real.log t ≤ Real.log 2 + Real.log v := by
    have h := Real.log_le_log htPos htv
    rwa [Real.log_mul (by norm_num) hvPos.ne'] at h
  have hlogRoot : Real.log (Real.sqrt t) ≤ (Real.log 2 + Real.log v) / 2 := by
    rw [Real.log_sqrt htPos.le]
    linarith
  have hnumerator : a * Real.log (Real.sqrt t) ≤
      xi * ((Real.log 2 + Real.log v) / 2) :=
    mul_le_mul haLe hlogRoot hlogRootNonneg hxiPos.le
  have hdivSmall : 2 * xi / v ≤ xi := by
    rw [div_le_iff₀ hvPos]
    change 2 ≤ v at hv
    nlinarith
  have hlog2Le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
    linarith
  have hcoeff : Real.log 2 ≤ xi / 2 := by linarith
  have hlogvMul : 6 * xi ≤ xi * Real.log v := by
    have h := mul_le_mul_of_nonneg_left hlogv hxiPos.le
    dsimp [v] at h ⊢
    nlinarith
  have hlogBound : Real.log 2 + a * Real.log (Real.sqrt t / a) ≤
      -xi * v + xi * Real.log v := by
    rw [Real.log_div hrootPos.ne' haPos.ne']
    have hlog2Mul := mul_le_mul_of_nonneg_left hlog2Le hxiPos.le
    nlinarith
  have hpowEq : 2 * (Real.sqrt t / a) ^ a =
      Real.exp (Real.log 2 + a * Real.log (Real.sqrt t / a)) := by
    rw [Real.rpow_def_of_pos (div_pos hrootPos haPos), Real.exp_add,
      Real.exp_log (show (0 : Real) < 2 by norm_num)]
    congr 1
    congr 1
    ring
  change 2 * (Real.sqrt t / a) ^ a ≤ _
  rw [hpowEq]
  exact Real.exp_le_exp.mpr hlogBound

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecXiLongDecay -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem eventually_iwaniecLogLog_le_two_log_xi :
    ∀ᶠ level : Real in atTop,
      Real.log (Real.log level) ≤ 2 * Real.log (iwaniecPaperXi level) := by
  have hsmall := (tendsto_iwaniecLog_over_sqrt_zero.comp tendsto_iwaniecLogLog_atTop).eventually
    (gt_mem_nhds (show (0 : Real) < 1 by norm_num))
  have hdiff := tendsto_iwaniecShiftedLogLog_difference.eventually
    (gt_mem_nhds (show (0 : Real) < 1 by norm_num))
  filter_upwards [eventually_iwaniecXi_denominator_bound, hsmall, hdiff,
    tendsto_iwaniecLogLog_atTop.eventually (eventually_ge_atTop (4 : Real))]
    with level hdata hsmall hdiff ht
  obtain ⟨hy, htOne, hu, hden⟩ := hdata
  have htPos : 0 < Real.log (Real.log level) := by linarith
  have hrootPos := Real.sqrt_pos.mpr htPos
  have hpoly := (div_lt_iff₀ hrootPos).1 hsmall
  have huUpper : Real.log (Real.log (3 * level)) ≤ 2 * Real.log (Real.log level) := by
    linarith
  have hlogu := Real.log_le_log hu huUpper
  rw [Real.log_mul (by norm_num) htPos.ne'] at hlogu
  have hlogt : 0 ≤ Real.log (Real.log (Real.log level)) := Real.log_nonneg htOne
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
    linarith
  have hrootSmall : Real.sqrt (Real.log (Real.log level)) ≤
      Real.log (Real.log level) / 2 := by
    have hsquare := Real.sq_sqrt htPos.le
    have hrootNonneg := Real.sqrt_nonneg (Real.log (Real.log level))
    nlinarith
  rw [iwaniecPaperXi_log hy hu]
  linarith

/-- Long-tail bound on the actual strict prime pool of the far point. -/
theorem eventually_iwaniecPaperA_far_point_short_plus_long :
    ∀ᶠ level : Real in atTop, ∀ rank : Nat,
      (iwaniecPaperA rank level (iwaniecPaperXi level - 1) : Real) ≤
        iwaniecXiShortMajorant level +
          level * Real.exp
            (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) +
              iwaniecPaperXi level * Real.log (Real.log (iwaniecPaperXi level))) := by
  have hlogXi := Real.tendsto_log_atTop.comp tendsto_iwaniecPaperXi_atTop
  have hloglogXi := Real.tendsto_log_atTop.comp hlogXi
  have hslack := tendsto_iwaniecPaperXi_atTop.eventually eventually_iwaniecXiSplit_slack
  filter_upwards [eventually_iwaniecXiPrimeReciprocal_exp_le_sqrt_loglog,
    eventually_iwaniecPaperXiSplit_ge_six_loglog, eventually_iwaniecLogLog_le_two_log_xi,
    hslack, hlogXi.eventually (eventually_ge_atTop (2 : Real)),
    hloglogXi.eventually (eventually_ge_atTop (6 : Real)),
    tendsto_iwaniecLogLog_atTop.eventually (eventually_ge_atTop (1 : Real)),
    eventually_gt_atTop (1 : Real)]
    with level hM hsplit htv hxi hlog hloglog ht hy
  intro rank
  let xi := iwaniecPaperXi level
  let t := Real.log (Real.log level)
  let K := iwaniecXiSplitThreshold xi
  let z := iwaniecXiPrimeCutoff level
  let M := iwaniecStrictPrimeReciprocalSum z
  have hxiOne : 1 < xi := by dsimp [xi]; linarith [hxi.1]
  have hlogOne : 1 < Real.log xi := by dsimp [xi]; linarith
  have hK : 0 < K := iwaniecXiSplitThreshold_pos hxiOne hlogOne
  have hKPos : (0 : Real) < K := by exact_mod_cast hK
  have htPos : 0 < t := by dsimp [t]; linarith
  have hrootPos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htPos
  have hrootLe : Real.sqrt t ≤ t := by
    have hsq := Real.sq_sqrt htPos.le
    have hroot := Real.sqrt_nonneg t
    change 1 ≤ t at ht
    nlinarith
  have hMNonneg : 0 ≤ M :=
    Finset.sum_nonneg (fun p _hp => inv_nonneg.mpr (Nat.cast_nonneg p))
  have hMLe : M ≤ Real.sqrt t := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    have h := mul_le_mul_of_nonneg_right he hMNonneg
    change Real.exp 1 * M ≤ Real.sqrt t at hM
    nlinarith
  have hKLower : 6 * t ≤ (K : Real) :=
    hsplit.trans (iwaniecXiSplit_le_threshold xi)
  have hthreshold : 2 * M ≤ (K + 1 : Nat) := by
    push_cast
    linarith
  have hzOne : 1 ≤ z := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_pos hy).le (by linarith [hxi.1]))
  have hcount := iwaniecPaperSupportCount_sharp_short_long_bound rank K hK
    (zero_le_one.trans hy.le) hzOne hthreshold
  change (iwaniecPaperA rank level (xi - 1) : Real) ≤
    3 * z ^ (K - 1) + 2 * level * M ^ K / K.factorial at hcount
  have hstirling := iwaniecFactorialTerm_le_stirling_power hMNonneg K hK
  have hbase := div_le_div_of_nonneg_right hM hKPos.le
  have hterm : iwaniecFactorialTerm M K ≤ (Real.sqrt t / (K : Real)) ^ K :=
    hstirling.trans (pow_le_pow_left₀ (by positivity) hbase K)
  have hrootSplit : Real.sqrt t ≤ iwaniecXiSplit xi := by
    change 6 * t ≤ iwaniecXiSplit xi at hsplit
    linarith
  have hround := iwaniecXiSplitThreshold_long_power_le hxiOne hlogOne hrootPos hrootSplit
  have hscalar := iwaniecXi_sqrt_tail_scalar (by linarith [hxi.1])
    hlog hloglog ht htv
  have hlongTerm : 2 * iwaniecFactorialTerm M K ≤
      Real.exp (-xi * Real.log xi + xi * Real.log (Real.log xi)) :=
    (mul_le_mul_of_nonneg_left (hterm.trans hround) (show (0 : Real) ≤ 2 by norm_num)).trans hscalar
  have hlong : 2 * level * M ^ K / K.factorial ≤
      level * Real.exp (-xi * Real.log xi + xi * Real.log (Real.log xi)) := by
    have h := mul_le_mul_of_nonneg_left hlongTerm (zero_le_one.trans hy.le)
    convert h using 1 <;> unfold iwaniecFactorialTerm <;> ring
  have hzPower : z ^ (K - 1) =
      Real.exp (((K - 1 : Nat) : Real) * Real.log level / (xi - 1)) := by
    dsimp [z, iwaniecXiPrimeCutoff, xi]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hshort : 3 * z ^ (K - 1) ≤ iwaniecXiShortMajorant level := by
    rw [hzPower]
    have h := mul_le_mul_of_nonneg_left
      (iwaniecXiSplitThreshold_short_exp_le hxiOne hlogOne hxi.2.2 hy)
      (show (0 : Real) ≤ 3 by norm_num)
    convert h using 1 <;> dsimp [iwaniecXiShortMajorant, xi, K] <;> ring
  exact hcount.trans (add_le_add hshort hlong)

/-- The source's far-point exponential envelope, now for the actual `A`
carrier and uniformly in its rank. -/
theorem eventually_iwaniecPaperA_far_point_source_bound :
    ∀ᶠ level : Real in atTop, ∀ rank : Nat,
      (iwaniecPaperA rank level (iwaniecPaperXi level - 1) : Real) ≤
        level * Real.exp
          (-iwaniecPaperXi level * Real.log (iwaniecPaperXi level) +
            iwaniecPaperXi level * Real.log (Real.log (iwaniecPaperXi level)) +
            2 * iwaniecPaperXi level) := by
  have hlogXi := Real.tendsto_log_atTop.comp tendsto_iwaniecPaperXi_atTop
  have hloglogXi := Real.tendsto_log_atTop.comp hlogXi
  filter_upwards [eventually_iwaniecPaperA_far_point_short_plus_long,
    eventually_iwaniecXiShortMajorant_source_bound, eventually_gt_atTop (1 : Real),
    tendsto_iwaniecPaperXi_atTop.eventually (eventually_ge_atTop (1 : Real)),
    hlogXi.eventually (eventually_ge_atTop (1 : Real)),
    hloglogXi.eventually (eventually_ge_atTop (1 : Real))]
    with level hA hshort hy hxi hlog hloglog
  intro rank
  let xi := iwaniecPaperXi level
  let exponent := -xi * Real.log xi + xi * Real.log (Real.log xi)
  change 1 ≤ Real.log xi at hlog
  change 1 ≤ Real.log (Real.log xi) at hloglog
  have hpow : Real.log xi ≤ Real.log xi ^ (6 / 5 : Real) := by
    have h := Real.rpow_le_rpow_of_exponent_le hlog (show (1 : Real) ≤ 6 / 5 by norm_num)
    simpa using h
  have hshortExponent : -xi * Real.log xi ^ (6 / 5 : Real) + xi ≤ exponent := by
    have h1 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ xi by dsimp [xi]; linarith)
    have h2 := mul_le_mul_of_nonneg_left hloglog (show 0 ≤ xi by dsimp [xi]; linarith)
    dsimp [exponent]
    nlinarith
  have hshortBase : iwaniecXiShortMajorant level ≤ level * Real.exp exponent :=
    hshort.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hshortExponent)
      (zero_le_one.trans hy.le))
  have htwo : (2 : Real) ≤ Real.exp (2 * xi) :=
    Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by dsimp [xi]; linarith))
  calc
    (iwaniecPaperA rank level (xi - 1) : Real) ≤
        iwaniecXiShortMajorant level + level * Real.exp exponent := hA rank
    _ ≤ level * Real.exp exponent + level * Real.exp exponent :=
      add_le_add hshortBase le_rfl
    _ = 2 * (level * Real.exp exponent) := by ring
    _ ≤ Real.exp (2 * xi) * (level * Real.exp exponent) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by
      change Real.exp (2 * xi) * (level * Real.exp exponent) =
        level * Real.exp (exponent + 2 * xi)
      conv_rhs => rw [Real.exp_add]
      ring

end

end Erdos1212Kernel
end
