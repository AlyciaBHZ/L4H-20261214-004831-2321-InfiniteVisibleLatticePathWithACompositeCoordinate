import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/- Erdos1212Kernel.IwaniecDickmanConstruction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- Method of steps for the rho defined in Iwaniec's Lemma 9. Values at
nonpositive arguments are a fixedValue totalization; all source consumers
use its restriction to nonnegative arguments. -/
def iwaniecDickmanApprox : Nat → Real → Real
  | 0 => fun _s => 1
  | n + 1 => fun s => 1 - ∫ t in (1 : Real)..(max 1 s), iwaniecDickmanApprox n (t - 1) / t

theorem iwaniecDickmanApprox_stable_succ (n : Nat) {s : Real} (hs : s ≤ (n : Real) + 1) :
    iwaniecDickmanApprox (n + 1) s = iwaniecDickmanApprox n s := by
  induction n generalizing s with
  | zero => simp [iwaniecDickmanApprox, max_eq_left (by simpa using hs)]
  | succ n ih =>
      change 1 - (∫ t in (1 : Real)..(max 1 s), iwaniecDickmanApprox (n + 1) (t - 1) / t) =
        1 - (∫ t in (1 : Real)..(max 1 s), iwaniecDickmanApprox n (t - 1) / t)
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : Real) s)] at ht
      have hup : max (1 : Real) s ≤ (n : Real) + 2 := by
        apply max_le
        · have hn : (0 : Real) ≤ n := by positivity
          linarith
        · push_cast at hs
          linarith
      dsimp only
      rw [ih (s := t - 1) (by have := ht.2.trans hup; linarith)]

theorem iwaniecDickmanApprox_stable {m n : Nat} (hmn : m ≤ n) {s : Real} (hs : s ≤ (m : Real) + 1) :
    iwaniecDickmanApprox n s = iwaniecDickmanApprox m s := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [iwaniecDickmanApprox_stable_succ n (by
        have hcast : (m : Real) ≤ n := by exact_mod_cast hmn
        linarith), ih]

def iwaniecDickman (s : Real) : Real := iwaniecDickmanApprox ⌈s⌉₊ s

theorem iwaniecDickman_eq_approx (n : Nat) {s : Real} (hs : s ≤ (n : Real) + 1) :
    iwaniecDickman s = iwaniecDickmanApprox n s := by
  unfold iwaniecDickman
  rcases le_total n ⌈s⌉₊ with hle | hge
  · exact iwaniecDickmanApprox_stable hle hs
  · symm
    apply iwaniecDickmanApprox_stable hge
    have hceil := Nat.le_ceil s
    linarith

theorem iwaniecDickman_initial {s : Real} (hs : s ≤ 1) : iwaniecDickman s = 1 := by
  rw [iwaniecDickman_eq_approx 0 (by simpa using hs)]
  rfl

theorem iwaniecDickman_eventuallyEq_approx (n : Nat) {s : Real} (hs : s < (n : Real) + 1) :
    iwaniecDickman =ᶠ[nhds s] iwaniecDickmanApprox n := by
  filter_upwards [Iio_mem_nhds hs] with t ht
  exact iwaniecDickman_eq_approx n ht.le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecDickmanRegularity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecDickmanApproxKernel (n : Nat) (s : Real) : Real := iwaniecDickmanApprox n (s - 1) / s

theorem iwaniecDickmanApproxKernel_continuousOn_of_approx (n : Nat)
    (hc : Continuous (iwaniecDickmanApprox n)) :
    ContinuousOn (iwaniecDickmanApproxKernel n) (Set.Ioi (0 : Real)) := by
  apply (hc.comp (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id
  intro s hs
  exact (show 0 < s from hs).ne'

theorem iwaniecDickmanApproxKernel_intervalIntegrable (n : Nat)
    (hc : Continuous (iwaniecDickmanApprox n)) {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (iwaniecDickmanApproxKernel n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (iwaniecDickmanApproxKernel_continuousOn_of_approx n hc).mono
  intro s hs
  exact lt_of_lt_of_le (lt_min ha hb) hs.1

theorem iwaniecDickmanApproxPrimitive_hasDerivAt (n : Nat)
    (hc : Continuous (iwaniecDickmanApprox n)) {s : Real} (hs : 0 < s) :
    HasDerivAt (fun t => ∫ x in (1 : Real)..t, iwaniecDickmanApproxKernel n x)
      (iwaniecDickmanApproxKernel n s) s := by
  have hk := iwaniecDickmanApproxKernel_continuousOn_of_approx n hc
  exact intervalIntegral.integral_hasDerivAt_right
    (iwaniecDickmanApproxKernel_intervalIntegrable n hc (by norm_num) hs)
    (hk.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hk.continuousAt (Ioi_mem_nhds hs))

theorem iwaniecDickmanApprox_continuous (n : Nat) : Continuous (iwaniecDickmanApprox n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      apply continuous_iff_continuousAt.mpr
      intro s
      have hm : 0 < max (1 : Real) s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hp := (iwaniecDickmanApproxPrimitive_hasDerivAt n ih hm).continuousAt
      have hmax : ContinuousAt (fun t : Real => max 1 t) s := continuousAt_const.max continuousAt_id
      exact continuousAt_const.sub (hp.comp hmax)

theorem iwaniecDickmanApprox_succ_hasDerivAt (n : Nat) {s : Real} (hs : 1 < s) :
    HasDerivAt (iwaniecDickmanApprox (n + 1)) (-iwaniecDickmanApprox n (s - 1) / s) s := by
  have hp := iwaniecDickmanApproxPrimitive_hasDerivAt n (iwaniecDickmanApprox_continuous n) (by linarith : 0 < s)
  have hmodel : HasDerivAt (fun t : Real => 1 - ∫ x in (1 : Real)..t, iwaniecDickmanApproxKernel n x)
      (-iwaniecDickmanApprox n (s - 1) / s) s := by
    simpa only [zero_sub, iwaniecDickmanApproxKernel, neg_div] using! (hasDerivAt_const s (1 : Real)).sub hp
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  change (1 : Real) < t at ht
  simp only [iwaniecDickmanApprox, max_eq_right ht.le, iwaniecDickmanApproxKernel]

theorem iwaniecDickman_continuous : Continuous iwaniecDickman := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hceil := Nat.le_ceil s
  have heq := iwaniecDickman_eventuallyEq_approx ⌈s⌉₊ (by linarith)
  exact (iwaniecDickmanApprox_continuous ⌈s⌉₊).continuousAt.congr_of_eventuallyEq heq

theorem iwaniecDickman_hasDerivAt {s : Real} (hs : 1 < s) :
    HasDerivAt iwaniecDickman (-iwaniecDickman (s - 1) / s) s := by
  let n := ⌈s⌉₊
  have hceil : s ≤ (n : Real) := Nat.le_ceil s
  have heq := iwaniecDickman_eventuallyEq_approx (n + 1) (by push_cast; linarith)
  have hraw := (iwaniecDickmanApprox_succ_hasDerivAt n hs).congr_of_eventuallyEq heq
  rw [iwaniecDickman_eq_approx n (s := s - 1) (by linarith)]
  exact hraw

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecDickmanConservation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecDickmanPrimitive (s : Real) : Real := ∫ x in (0 : Real)..s, iwaniecDickman x

theorem iwaniecDickmanPrimitive_hasDerivAt (s : Real) :
    HasDerivAt iwaniecDickmanPrimitive (iwaniecDickman s) s := by
  have hc : ContinuousOn iwaniecDickman (Set.univ : Set Real) := iwaniecDickman_continuous.continuousOn
  exact intervalIntegral.integral_hasDerivAt_right (iwaniecDickman_continuous.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter isOpen_univ s (Set.mem_univ s))
    iwaniecDickman_continuous.continuousAt

theorem iwaniecDickmanPrimitive_continuous : Continuous iwaniecDickmanPrimitive :=
  continuous_iff_continuousAt.mpr (fun s => (iwaniecDickmanPrimitive_hasDerivAt s).continuousAt)

theorem iwaniecDickmanPrimitive_window (s : Real) :
    iwaniecDickmanPrimitive s - iwaniecDickmanPrimitive (s - 1) =
      ∫ x in (s - 1)..s, iwaniecDickman x := by
  unfold iwaniecDickmanPrimitive
  exact intervalIntegral.integral_interval_sub_left
    (iwaniecDickman_continuous.intervalIntegrable 0 s) (iwaniecDickman_continuous.intervalIntegrable 0 (s - 1))

def iwaniecDickmanConservation (s : Real) : Real :=
  s * iwaniecDickman s - (iwaniecDickmanPrimitive s - iwaniecDickmanPrimitive (s - 1))

theorem iwaniecDickmanConservation_hasDerivAt {s : Real} (hs : 1 < s) :
    HasDerivAt iwaniecDickmanConservation 0 s := by
  have hprod := (hasDerivAt_id s).mul (iwaniecDickman_hasDerivAt hs)
  have hwindow := (iwaniecDickmanPrimitive_hasDerivAt s).sub
    ((iwaniecDickmanPrimitive_hasDerivAt (s - 1)).comp s ((hasDerivAt_id s).sub_const 1))
  have h := hprod.sub hwindow
  refine h.congr_deriv ?_
  simp only [id_eq, one_mul, mul_one]
  field_simp [show s ≠ 0 by linarith] <;> ring

theorem iwaniecDickmanConservation_continuous : Continuous iwaniecDickmanConservation :=
  (continuous_id.mul iwaniecDickman_continuous).sub
    (iwaniecDickmanPrimitive_continuous.sub
      (iwaniecDickmanPrimitive_continuous.comp (continuous_id.sub continuous_const)))

theorem iwaniecDickman_initial_integral : (∫ x in (0 : Real)..1, iwaniecDickman x) = 1 := by
  have h : (∫ x in (0 : Real)..1, iwaniecDickman x) = ∫ _x in (0 : Real)..1, (1 : Real) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (show (0 : Real) ≤ 1 by norm_num)] at hx
    exact iwaniecDickman_initial hx.2
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using h

theorem iwaniecDickmanConservation_one : iwaniecDickmanConservation 1 = 0 := by
  unfold iwaniecDickmanConservation
  rw [iwaniecDickmanPrimitive_window, iwaniecDickman_initial (by norm_num : (1 : Real) ≤ 1)]
  norm_num only [sub_self, one_mul]
  rw [iwaniecDickman_initial_integral]
  ring

theorem iwaniecDickmanConservation_zero {s : Real} (hs : 1 ≤ s) : iwaniecDickmanConservation s = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    iwaniecDickmanConservation_continuous.continuousOn
    (f' := fun _t : Real => 0) (fun t ht => iwaniecDickmanConservation_hasDerivAt ht.1)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, iwaniecDickmanConservation_one, sub_zero] at h
  exact h.symm

theorem iwaniecDickman_window_identity {s : Real} (hs : 1 ≤ s) :
    s * iwaniecDickman s = ∫ x in (s - 1)..s, iwaniecDickman x := by
  have h := iwaniecDickmanConservation_zero hs
  unfold iwaniecDickmanConservation at h
  rw [iwaniecDickmanPrimitive_window] at h
  exact sub_eq_zero.mp h

theorem iwaniecDickman_window_average {s : Real} (hs : 1 ≤ s) :
    iwaniecDickman s = (1 / s) * ∫ x in (s - 1)..s, iwaniecDickman x := by
  have h := iwaniecDickman_window_identity hs
  rw [← h]
  field_simp [show s ≠ 0 by linarith]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecDickmanPositivity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecDickman_pos {s : Real} (hs : 0 ≤ s) : 0 < iwaniecDickman s := by
  by_contra hnot
  have hsBad : iwaniecDickman s ≤ 0 := le_of_not_gt hnot
  have hsHigh : 1 < s := by
    by_contra hnotHigh
    rw [iwaniecDickman_initial (le_of_not_gt hnotHigh)] at hsBad
    linarith
  let bad : Set Real := Set.Icc 1 s ∩ iwaniecDickman ⁻¹' Set.Iic 0
  have hc : ContinuousOn iwaniecDickman (Set.Icc (1 : Real) s) := iwaniecDickman_continuous.continuousOn
  have hclosed : IsClosed bad := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast (show bad.Nonempty from ⟨s, ⟨⟨hsHigh.le, le_rfl⟩, hsBad⟩⟩)
  have haOne : 1 ≤ a := ha.1.1.1
  have haUpper : a ≤ s := ha.1.1.2
  have haBad : iwaniecDickman a ≤ 0 := ha.1.2
  have hbefore : ∀ x : Real, 0 ≤ x → x < a → 0 < iwaniecDickman x := by
    intro x hx hxa
    by_cases hxOne : x ≤ 1
    · rw [iwaniecDickman_initial hxOne]
      norm_num
    · by_contra hnotx
      have hxBad : x ∈ bad := ⟨⟨(lt_of_not_ge hxOne).le, hxa.le.trans haUpper⟩, le_of_not_gt hnotx⟩
      have hax := ha.2 hxBad
      linarith
  have hi : 0 < ∫ x in (a - 1)..a, iwaniecDickman x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (iwaniecDickman_continuous.intervalIntegrable (a - 1) a)
      (fun x hx => hbefore x (by linarith [hx.1]) hx.2) (by linarith)
  have hw := iwaniecDickman_window_identity haOne
  have hleft : a * iwaniecDickman a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) haBad
  linarith

theorem iwaniecDickman_strictAntiOn_high : StrictAntiOn iwaniecDickman (Set.Ici (1 : Real)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (1 : Real)) iwaniecDickman_continuous.continuousOn
  intro s hs
  rw [interior_Ici] at hs
  rw [(iwaniecDickman_hasDerivAt hs).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (iwaniecDickman_pos (by linarith [hs.out]))) (by linarith [hs.out])

theorem iwaniecDickman_antitoneOn : AntitoneOn iwaniecDickman (Set.Ici (0 : Real)) := by
  intro x hx y hy hxy
  by_cases hyOne : y ≤ 1
  · rw [iwaniecDickman_initial (hxy.trans hyOne), iwaniecDickman_initial hyOne]
  · have hyHigh : 1 ≤ y := (lt_of_not_ge hyOne).le
    by_cases hxOne : x ≤ 1
    · have h := iwaniecDickman_strictAntiOn_high.antitoneOn (show (1 : Real) ∈ Set.Ici 1 by simp) hyHigh hyHigh
      rw [iwaniecDickman_initial (by norm_num : (1 : Real) ≤ 1)] at h
      rw [iwaniecDickman_initial hxOne]
      exact h
    · exact iwaniecDickman_strictAntiOn_high.antitoneOn (lt_of_not_ge hxOne).le hyHigh hxy

theorem iwaniecDickman_le_one {s : Real} (hs : 0 ≤ s) : iwaniecDickman s ≤ 1 := by
  have h := iwaniecDickman_antitoneOn (show (0 : Real) ∈ Set.Ici 0 by simp) hs hs
  rw [iwaniecDickman_initial (by norm_num : (0 : Real) ≤ 1)] at h
  exact h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnDickmanZeroExtension -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The literal zero extension required in de Bruijn 1951, Section 2.
This is distinct from the totalization used to construct the positive-domain rho. -/
def deBruijnRho (s : Real) : Real := (Set.Ici (0 : Real)).indicator iwaniecDickman s

theorem deBruijnRho_eq_dickman {s : Real} (hs : 0 ≤ s) : deBruijnRho s = iwaniecDickman s := by
  exact Set.indicator_of_mem hs _

theorem deBruijnRho_eq_zero {s : Real} (hs : s < 0) : deBruijnRho s = 0 := by
  exact Set.indicator_of_notMem (not_le.mpr hs) _

theorem deBruijnRho_initial {s : Real} (hs : s ∈ Set.Icc (0 : Real) 1) : deBruijnRho s = 1 := by
  rw [deBruijnRho_eq_dickman hs.1, iwaniecDickman_initial hs.2]

theorem deBruijnRho_measurable : Measurable deBruijnRho :=
  iwaniecDickman_continuous.measurable.indicator measurableSet_Ici

theorem deBruijnRho_abs_le_one (s : Real) : |deBruijnRho s| ≤ 1 := by
  by_cases hs : 0 ≤ s
  · rw [deBruijnRho_eq_dickman hs, abs_of_pos (iwaniecDickman_pos hs)]
    exact iwaniecDickman_le_one hs
  · rw [deBruijnRho_eq_zero (lt_of_not_ge hs)]
    norm_num

theorem deBruijnRho_intervalIntegrable (a b : Real) : IntervalIntegrable deBruijnRho volume a b := by
  have hc : IntervalIntegrable (fun _s : Real => (1 : Real)) volume a b := intervalIntegrable_const
  apply hc.mono_fun' deBruijnRho_measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun s => by simpa only [Real.norm_eq_abs] using deBruijnRho_abs_le_one s)

theorem deBruijnRho_integral_nonpositive {a b : Real} (hab : a ≤ b) (hb : b ≤ 0) :
    (∫ x in a..b, deBruijnRho x) = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards [volume.ae_ne (0 : Real)] with x hx hmem
  rw [Set.uIoc_of_le hab] at hmem
  have hxNeg : x < 0 := lt_of_le_of_ne (hmem.2.trans hb) hx
  exact deBruijnRho_eq_zero hxNeg

theorem deBruijnRho_integral_initial {u : Real} (hu : u ∈ Set.Icc (0 : Real) 1) :
    (∫ x in (0 : Real)..u, deBruijnRho x) = u := by
  have heq : (∫ x in (0 : Real)..u, deBruijnRho x) = ∫ _x in (0 : Real)..u, (1 : Real) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hu.1] at hx
    exact deBruijnRho_initial ⟨hx.1, hx.2.trans hu.2⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using heq

theorem deBruijnRho_window_identity (u : Real) :
    u * deBruijnRho u = ∫ x in (u - 1)..u, deBruijnRho x := by
  by_cases huHigh : 1 ≤ u
  · rw [deBruijnRho_eq_dickman (by linarith : 0 ≤ u), iwaniecDickman_window_identity huHigh]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (show u - 1 ≤ u by linarith)] at hx
    exact (deBruijnRho_eq_dickman (by linarith [hx.1] : 0 ≤ x)).symm
  · by_cases huLow : u ≤ 0
    · rw [deBruijnRho_integral_nonpositive (by linarith) huLow]
      rcases huLow.eq_or_lt with rfl | hneg
      · simp
      · rw [deBruijnRho_eq_zero hneg, mul_zero]
    · have hu : u ∈ Set.Icc (0 : Real) 1 := ⟨(lt_of_not_ge huLow).le, (lt_of_not_ge huHigh).le⟩
      rw [deBruijnRho_initial hu, mul_one]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (deBruijnRho_intervalIntegrable (u - 1) 0) (deBruijnRho_intervalIntegrable 0 u)
      rw [deBruijnRho_integral_nonpositive (by linarith [hu.2]) (by norm_num),
        deBruijnRho_integral_initial hu, zero_add] at hsplit
      exact hsplit

/-- Equation (2.1), including negative u and the discontinuity at zero,
for the actual source zero extension. -/
theorem deBruijnRho_convolution_identity (u : Real) :
    u * deBruijnRho u = ∫ t in (0 : Real)..1, deBruijnRho (u - t) := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  exact deBruijnRho_window_identity u

theorem deBruijnRho_continuousOn_positive : ContinuousOn deBruijnRho (Set.Ioi (0 : Real)) := by
  apply iwaniecDickman_continuous.continuousOn.congr
  intro s hs
  exact deBruijnRho_eq_dickman hs.le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- De Bruijn 1950 (4.4), with the support convention (1.2). -/
def deBruijnRhoVolterraKernel (x t : Real) : Real :=
  (Set.Icc (0 : Real) 1).indicator (fun t => deBruijnRho (x - t) / (x * deBruijnRho x)) t

theorem deBruijnRhoVolterraKernel_source (x : Real) {t : Real} (ht : t ∈ Set.Icc (0 : Real) 1) :
    deBruijnRhoVolterraKernel x t = deBruijnRho (x - t) / (x * deBruijnRho x) :=
  Set.indicator_of_mem ht _

theorem deBruijnRhoVolterraKernel_zero (x : Real) {t : Real} (ht : t ∉ Set.Icc (0 : Real) 1) :
    deBruijnRhoVolterraKernel x t = 0 := Set.indicator_of_notMem ht _

theorem deBruijnRhoVolterraKernel_eq_dickman {x t : Real} (hx : 1 ≤ x) (ht : t ∈ Set.Icc (0 : Real) 1) :
    deBruijnRhoVolterraKernel x t = iwaniecDickman (x - t) / (x * iwaniecDickman x) := by
  rw [deBruijnRhoVolterraKernel_source x ht,
    deBruijnRho_eq_dickman (by linarith [ht.2] : 0 ≤ x - t),
    deBruijnRho_eq_dickman (by linarith : 0 ≤ x)]

theorem deBruijnRhoVolterraKernel_continuousOn {x : Real} (hx : 1 ≤ x) :
    ContinuousOn (deBruijnRhoVolterraKernel x) (Set.Icc (0 : Real) 1) := by
  have hc : Continuous (fun t : Real => iwaniecDickman (x - t) / (x * iwaniecDickman x)) :=
    (iwaniecDickman_continuous.comp (continuous_const.sub continuous_id)).div_const _
  apply hc.continuousOn.congr
  intro t ht
  exact deBruijnRhoVolterraKernel_eq_dickman hx ht

theorem deBruijnRhoVolterraKernel_intervalIntegrable {x : Real} (hx : 1 ≤ x) :
    IntervalIntegrable (deBruijnRhoVolterraKernel x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le (by norm_num : (0 : Real) ≤ 1)] using deBruijnRhoVolterraKernel_continuousOn hx

theorem deBruijnRhoVolterraKernel_pos {x t : Real} (hx : 1 ≤ x) (ht : t ∈ Set.Icc (0 : Real) 1) :
    0 < deBruijnRhoVolterraKernel x t := by
  rw [deBruijnRhoVolterraKernel_eq_dickman hx ht]
  exact div_pos (iwaniecDickman_pos (by linarith [ht.2]))
    (mul_pos (by linarith) (iwaniecDickman_pos (by linarith)))

theorem deBruijnRhoVolterraKernel_nonneg {x : Real} (hx : 1 ≤ x) (t : Real) :
    0 ≤ deBruijnRhoVolterraKernel x t := by
  by_cases ht : t ∈ Set.Icc (0 : Real) 1
  · exact (deBruijnRhoVolterraKernel_pos hx ht).le
  · rw [deBruijnRhoVolterraKernel_zero x ht]

theorem deBruijnRhoVolterraKernel_integral {x : Real} (hx : 1 ≤ x) :
    (∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel x t) = 1 := by
  have heq : (∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel x t) =
      ∫ t in (0 : Real)..1, deBruijnRho (x - t) / (x * deBruijnRho x) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : Real) ≤ 1)] at ht
    exact deBruijnRhoVolterraKernel_source x ht
  rw [heq, intervalIntegral.integral_div, ← deBruijnRho_convolution_identity x,
    deBruijnRho_eq_dickman (by linarith : 0 ≤ x)]
  exact div_self (mul_ne_zero (by linarith) (iwaniecDickman_pos (by linarith)).ne')

theorem deBruijnRhoVolterraKernel_lower {x t : Real} (hx : 1 ≤ x) (ht : t ∈ Set.Icc (0 : Real) 1) :
    1 / x ≤ deBruijnRhoVolterraKernel x t := by
  have hxPos : 0 < x := by linarith
  have hp := iwaniecDickman_pos hxPos.le
  have hmono := iwaniecDickman_antitoneOn (by linarith [ht.2] : 0 ≤ x - t) hxPos.le (by linarith [ht.1] : x - t ≤ x)
  rw [deBruijnRhoVolterraKernel_eq_dickman hx ht]
  calc
    1 / x = iwaniecDickman x / (x * iwaniecDickman x) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hmono (mul_pos hxPos hp).le

theorem deBruijnRhoVolterraKernel_monotoneOn {x : Real} (hx : 1 ≤ x) :
    MonotoneOn (deBruijnRhoVolterraKernel x) (Set.Icc (0 : Real) 1) := by
  intro s hs t ht hst
  rw [deBruijnRhoVolterraKernel_eq_dickman hx hs, deBruijnRhoVolterraKernel_eq_dickman hx ht]
  apply div_le_div_of_nonneg_right
  · exact iwaniecDickman_antitoneOn (by linarith [ht.2] : 0 ≤ x - t)
      (by linarith [hs.2] : 0 ≤ x - s) (by linarith)
  · exact (mul_pos (by linarith : 0 < x) (iwaniecDickman_pos (by linarith))).le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraRatio -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def DeBruijnRhoVolterraEquation (f : Real → Real) : Prop :=
  ∀ x : Real, 1 ≤ x → f x = ∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel x t * f (x - t)

def deBruijnRhoSolutionRatio (F : Real → Real) (x : Real) : Real := F x / deBruijnRho x

theorem deBruijnRhoSolutionRatio_continuousOn {F : Real → Real}
    (hF : ContinuousOn F (Set.Ici (0 : Real))) :
    ContinuousOn (deBruijnRhoSolutionRatio F) (Set.Ici (0 : Real)) := by
  have hc : ContinuousOn (fun x : Real => F x / iwaniecDickman x) (Set.Ici (0 : Real)) :=
    hF.div iwaniecDickman_continuous.continuousOn (fun x hx => (iwaniecDickman_pos hx).ne')
  apply hc.congr
  intro x hx
  rw [deBruijnRhoSolutionRatio, deBruijnRho_eq_dickman hx]

/-- The exact transport (4.3), not a postulated ratio equation. -/
theorem deBruijnRhoSolutionRatio_equation {F : Real → Real}
    (hF : ∀ x : Real, 1 ≤ x → x * F x = ∫ t in (0 : Real)..1, F (x - t)) :
    DeBruijnRhoVolterraEquation (deBruijnRhoSolutionRatio F) := by
  intro x hx
  have hxPos : 0 < x := by linarith
  have hρ : deBruijnRho x ≠ 0 := by
    rw [deBruijnRho_eq_dickman hxPos.le]
    exact (iwaniecDickman_pos hxPos.le).ne'
  have hi : (∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel x t * deBruijnRhoSolutionRatio F (x - t)) =
      ∫ t in (0 : Real)..1, F (x - t) / (x * deBruijnRho x) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : Real) ≤ 1)] at ht
    have hρt : deBruijnRho (x - t) ≠ 0 := by
      rw [deBruijnRho_eq_dickman (by linarith [ht.2] : 0 ≤ x - t)]
      exact (iwaniecDickman_pos (by linarith [ht.2])).ne'
    dsimp only
    rw [deBruijnRhoVolterraKernel_source x ht, deBruijnRhoSolutionRatio]
    field_simp
  rw [hi, intervalIntegral.integral_div, ← hF x hx]
  unfold deBruijnRhoSolutionRatio
  field_simp

theorem deBruijnRhoVolterra_lag_continuousOn {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    ContinuousOn (fun t : Real => f (x - t)) (Set.Icc (0 : Real) 1) := by
  apply hf.comp (continuousOn_const.sub continuousOn_id)
  intro t ht
  change 0 ≤ x - t
  linarith [ht.2]

theorem deBruijnRhoVolterra_product_intervalIntegrable {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    IntervalIntegrable (fun t : Real => deBruijnRhoVolterraKernel x t * f (x - t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  simpa only [Set.uIcc_of_le (by norm_num : (0 : Real) ≤ 1)] using!
    (deBruijnRhoVolterraKernel_continuousOn hx).mul (deBruijnRhoVolterra_lag_continuousOn hf hx)

theorem DeBruijnRhoVolterraEquation.neg {f : Real → Real} (hf : DeBruijnRhoVolterraEquation f) :
    DeBruijnRhoVolterraEquation (fun x : Real => -f x) := by
  intro x hx
  simp only [mul_neg, intervalIntegral.integral_neg, ← hf x hx]

theorem deBruijnRhoVolterra_gap_integral {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {x : Real} (hx : 1 ≤ x) (M : Real) :
    (∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel x t * (M - f (x - t))) = M - f x := by
  have hiK := deBruijnRhoVolterraKernel_intervalIntegrable hx
  have hiF := deBruijnRhoVolterra_product_intervalIntegrable hf hx
  calc
    _ = ∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel x t * M - deBruijnRhoVolterraKernel x t * f (x - t) := by
      apply intervalIntegral.integral_congr
      intro t _ht
      ring
    _ = (∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel x t * M) -
        ∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel x t * f (x - t) :=
      intervalIntegral.integral_sub (hiK.mul_const M) hiF
    _ = M - f x := by rw [intervalIntegral.integral_mul_const, deBruijnRhoVolterraKernel_integral hx, one_mul, ← heq x hx]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraRegularity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- Upgrade the source's almost-everywhere window bounds only after
proving the continuous representative has the same bounds at endpoints. -/
theorem deBruijn_continuous_bounds_of_ae_Icc {f : Real → Real} {a b m M : Real}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hbound : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), m ≤ f x ∧ f x ≤ M) :
    ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M := by
  have hclosure : Set.Icc a b ⊆ closure (interior (Set.Icc a b)) := by
    rw [interior_Icc, closure_Ioo hab.ne]
  have hmin : (fun x : Real => min (f x) M) =ᵐ[volume.restrict (Set.Icc a b)] f := by
    filter_upwards [hbound] with x hx
    exact min_eq_left hx.2
  have hmax : (fun x : Real => max (f x) m) =ᵐ[volume.restrict (Set.Icc a b)] f := by
    filter_upwards [hbound] with x hx
    exact max_eq_left hx.1
  have hminEq := Measure.eqOn_of_ae_eq hmin (hf.inf continuousOn_const) hf hclosure
  have hmaxEq := Measure.eqOn_of_ae_eq hmax (hf.sup continuousOn_const) hf hclosure
  intro x hx
  constructor
  · calc
      m ≤ max (f x) m := le_max_right _ _
      _ = f x := hmaxEq hx
  · calc
      f x = min (f x) M := (hminEq hx).symm
      _ ≤ M := min_le_right _ _

/-- The first-contact proof in the source's Theorem 1, for its actual
rho kernel. No future-window bound is an input to this theorem. -/
theorem deBruijnRhoVolterra_upper_propagation {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {a M : Real} (ha : 1 ≤ a) (hinit : ∀ x ∈ Set.Icc (a - 1) a, f x ≤ M) :
    ∀ b : Real, a ≤ b → f b ≤ M := by
  intro b hab
  by_contra hnot
  have hbBad : M < f b := lt_of_not_ge hnot
  let bad : Set Real := Set.Icc a b ∩ f ⁻¹' Set.Ici (f b)
  have hc : ContinuousOn f (Set.Icc a b) := hf.mono (fun x hx => by change 0 ≤ x; linarith [hx.1])
  have hclosed : IsClosed bad := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  obtain ⟨c, hcLeast⟩ := hcompact.exists_isLeast
    (show bad.Nonempty from ⟨b, ⟨⟨hab, le_rfl⟩, (show f b ≤ f b from le_rfl)⟩⟩)
  have hca : a ≤ c := hcLeast.1.1.1
  have hcb : c ≤ b := hcLeast.1.1.2
  have hcBad : f b ≤ f c := hcLeast.1.2
  have hcOne : 1 ≤ c := ha.trans hca
  have hbefore : ∀ y : Real, a - 1 ≤ y → y < c → f y < f b := by
    intro y hy hyc
    by_cases hya : y ≤ a
    · exact (hinit y ⟨hy, hya⟩).trans_lt hbBad
    · by_contra hny
      have hyBad : y ∈ bad := ⟨⟨(lt_of_not_ge hya).le, hyc.le.trans hcb⟩, le_of_not_gt hny⟩
      have hcy := hcLeast.2 hyBad
      linarith
  have hgapCont : ContinuousOn (fun t : Real => deBruijnRhoVolterraKernel c t * (f b - f (c - t)))
      (Set.Icc (0 : Real) 1) :=
    (deBruijnRhoVolterraKernel_continuousOn hcOne).mul
      (continuousOn_const.sub (deBruijnRhoVolterra_lag_continuousOn hf hcOne))
  have hgapInt : IntervalIntegrable (fun t : Real => deBruijnRhoVolterraKernel c t * (f b - f (c - t))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le (by norm_num : (0 : Real) ≤ 1)] using hgapCont
  have hpos : 0 < ∫ t in (0 : Real)..1, deBruijnRhoVolterraKernel c t * (f b - f (c - t)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hgapInt _ (by norm_num)
    intro t ht
    exact mul_pos (deBruijnRhoVolterraKernel_pos hcOne ⟨ht.1.le, ht.2.le⟩)
      (sub_pos.mpr (hbefore (c - t) (by linarith [ht.2]) (by linarith [ht.1])))
  rw [deBruijnRhoVolterra_gap_integral hf heq hcOne (f b)] at hpos
  linarith

theorem deBruijnRhoVolterra_lower_propagation {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {a m : Real} (ha : 1 ≤ a) (hinit : ∀ x ∈ Set.Icc (a - 1) a, m ≤ f x) :
    ∀ b : Real, a ≤ b → m ≤ f b := by
  have h := deBruijnRhoVolterra_upper_propagation (f := fun x : Real => -f x) hf.neg heq.neg ha
    (M := -m) (fun x hx => neg_le_neg (hinit x hx))
  intro b hb
  exact neg_le_neg_iff.mp (h b hb)

def DeBruijnVolterraRegular (f : Real → Real) : Prop :=
  ∀ a : Real, 1 ≤ a → ∀ m M : Real,
    (∀ᵐ x ∂(volume.restrict (Set.Icc (a - 1) a)), m ≤ f x ∧ f x ≤ M) →
    ∀ x : Real, a < x → m ≤ f x ∧ f x ≤ M

theorem deBruijnRhoVolterra_continuous_regular {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) :
    DeBruijnVolterraRegular f := by
  intro a ha m M hbound x hx
  have hc : ContinuousOn f (Set.Icc (a - 1) a) := hf.mono (fun y hy => by change 0 ≤ y; linarith [hy.1])
  have hb := deBruijn_continuous_bounds_of_ae_Icc (by linarith : a - 1 < a) hc hbound
  exact ⟨deBruijnRhoVolterra_lower_propagation hf heq ha (fun y hy => (hb y hy).1) x hx.le,
    deBruijnRhoVolterra_upper_propagation hf heq ha (fun y hy => (hb y hy).2) x hx.le⟩

theorem deBruijnRhoSolutionRatio_regular {F : Real → Real}
    (hc : ContinuousOn F (Set.Ici (0 : Real)))
    (heq : ∀ x : Real, 1 ≤ x → x * F x = ∫ t in (0 : Real)..1, F (x - t)) :
    DeBruijnVolterraRegular (deBruijnRhoSolutionRatio F) :=
  deBruijnRhoVolterra_continuous_regular (deBruijnRhoSolutionRatio_continuousOn hc)
    (deBruijnRhoSolutionRatio_equation heq)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraWindowExtrema -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The paper's effective maximum and minimum, on the literal unit window. -/
def deBruijnVolterraWindowMax (f : Real → Real) (x : Real) : Real := essSup f (volume.restrict (Set.Icc (x - 1) x))

def deBruijnVolterraWindowMin (f : Real → Real) (x : Real) : Real := essInf f (volume.restrict (Set.Icc (x - 1) x))

def deBruijnVolterraOscillation (f : Real → Real) (x : Real) : Real :=
  deBruijnVolterraWindowMax f x - deBruijnVolterraWindowMin f x

theorem deBruijnVolterraWindow_measure_ne_zero (x : Real) :
    volume.restrict (Set.Icc (x - 1) x) ≠ 0 := by
  intro hzero
  have h := Measure.restrict_eq_zero.mp hzero
  rw [Real.volume_Icc] at h
  norm_num at h

theorem deBruijnVolterraWindow_continuousOn {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    ContinuousOn f (Set.Icc (x - 1) x) :=
  hf.mono (fun y hy => by change 0 ≤ y; linarith [hy.1])

theorem deBruijnVolterraWindow_boundedAbove {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Set.Icc (x - 1) x))) f :=
  BddAbove.isBoundedUnder (ae_restrict_mem measurableSet_Icc)
    (isCompact_Icc.bddAbove_image (deBruijnVolterraWindow_continuousOn hf hx))

theorem deBruijnVolterraWindow_boundedBelow {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    IsBoundedUnder (· ≥ ·) (ae (volume.restrict (Set.Icc (x - 1) x))) f :=
  BddBelow.isBoundedUnder (ae_restrict_mem measurableSet_Icc)
    (isCompact_Icc.bddBelow_image (deBruijnVolterraWindow_continuousOn hf hx))

theorem deBruijnVolterraWindow_bounds_ae {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    ∀ᵐ y ∂(volume.restrict (Set.Icc (x - 1) x)),
      deBruijnVolterraWindowMin f x ≤ f y ∧ f y ≤ deBruijnVolterraWindowMax f x :=
  (ae_essInf_le (deBruijnVolterraWindow_boundedBelow hf hx)).and
    (ae_le_essSup (deBruijnVolterraWindow_boundedAbove hf hx))

theorem deBruijnVolterraWindow_bounds {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    ∀ y ∈ Set.Icc (x - 1) x, deBruijnVolterraWindowMin f x ≤ f y ∧ f y ≤ deBruijnVolterraWindowMax f x :=
  deBruijn_continuous_bounds_of_ae_Icc (by linarith) (deBruijnVolterraWindow_continuousOn hf hx)
    (deBruijnVolterraWindow_bounds_ae hf hx)

theorem deBruijnVolterraWindow_future_bounds {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {x : Real} (hx : 1 ≤ x) :
    ∀ y : Real, x - 1 ≤ y → deBruijnVolterraWindowMin f x ≤ f y ∧ f y ≤ deBruijnVolterraWindowMax f x := by
  intro y hy
  by_cases hxy : y ≤ x
  · exact deBruijnVolterraWindow_bounds hf hx y ⟨hy, hxy⟩
  · exact deBruijnRhoVolterra_continuous_regular hf heq x hx _ _
      (deBruijnVolterraWindow_bounds_ae hf hx) y (lt_of_not_ge hxy)

theorem deBruijnVolterraWindowMax_antitoneOn {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) :
    AntitoneOn (deBruijnVolterraWindowMax f) (Set.Ici (1 : Real)) := by
  intro a ha b hb hab
  letI : NeZero (volume.restrict (Set.Icc (b - 1) b)) := ⟨deBruijnVolterraWindow_measure_ne_zero b⟩
  apply essSup_le_of_ae_le (deBruijnVolterraWindowMax f a) _
    (deBruijnVolterraWindow_boundedBelow hf hb).isCoboundedUnder_le
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact (deBruijnVolterraWindow_future_bounds hf heq ha y (by linarith [hy.1])).2

theorem deBruijnVolterraWindowMin_monotoneOn {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) :
    MonotoneOn (deBruijnVolterraWindowMin f) (Set.Ici (1 : Real)) := by
  intro a ha b hb hab
  letI : NeZero (volume.restrict (Set.Icc (b - 1) b)) := ⟨deBruijnVolterraWindow_measure_ne_zero b⟩
  apply le_essInf_of_ae_le (deBruijnVolterraWindowMin f a) _
    (deBruijnVolterraWindow_boundedAbove hf hb).isCoboundedUnder_ge
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact (deBruijnVolterraWindow_future_bounds hf heq ha y (by linarith [hy.1])).1

theorem deBruijnVolterraOscillation_nonneg {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    0 ≤ deBruijnVolterraOscillation f x := by
  have hb := deBruijnVolterraWindow_bounds hf hx x ⟨by linarith, le_rfl⟩
  exact sub_nonneg.mpr (hb.1.trans hb.2)

theorem deBruijnVolterraOscillation_antitoneOn {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) :
    AntitoneOn (deBruijnVolterraOscillation f) (Set.Ici (1 : Real)) := by
  intro a ha b hb hab
  exact sub_le_sub (deBruijnVolterraWindowMax_antitoneOn hf heq ha hb hab)
    (deBruijnVolterraWindowMin_monotoneOn hf heq ha hb hab)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraWindowMean -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnVolterraPrimitive (f : Real → Real) (x : Real) : Real := ∫ t in (0 : Real)..x, f t

def deBruijnVolterraWindowMean (f : Real → Real) (x : Real) : Real := ∫ t in (x - 1)..x, f t

theorem deBruijnVolterra_intervalIntegrable {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.mono (fun x hx => (le_min ha hb).trans hx.1)

theorem deBruijnVolterraPrimitive_hasDerivAt {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 0 < x) :
    HasDerivAt (deBruijnVolterraPrimitive f) (f x) x := by
  have hc : ContinuousOn f (Set.Ioi (0 : Real)) := hf.mono Set.Ioi_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right (deBruijnVolterra_intervalIntegrable hf le_rfl hx.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (Ioi_mem_nhds hx))

theorem deBruijnVolterraWindowMean_eq_primitive {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    deBruijnVolterraWindowMean f x = deBruijnVolterraPrimitive f x - deBruijnVolterraPrimitive f (x - 1) := by
  exact (intervalIntegral.integral_interval_sub_left
    (deBruijnVolterra_intervalIntegrable hf le_rfl (by linarith : 0 ≤ x))
    (deBruijnVolterra_intervalIntegrable hf le_rfl (by linarith : 0 ≤ x - 1))).symm

theorem deBruijnVolterraWindowMean_hasDerivAt {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 < x) :
    HasDerivAt (deBruijnVolterraWindowMean f) (f x - f (x - 1)) x := by
  have hshift : HasDerivAt (fun y : Real => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have h := (deBruijnVolterraPrimitive_hasDerivAt hf (by linarith : 0 < x)).sub
    ((deBruijnVolterraPrimitive_hasDerivAt hf (by linarith : 0 < x - 1)).comp x hshift)
  simp only [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact deBruijnVolterraWindowMean_eq_primitive hf hy.le

theorem deBruijnVolterraWindowMean_continuousOn_segment {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {n : Real} (hn : 1 ≤ n) :
    ContinuousOn (deBruijnVolterraWindowMean f) (Set.Icc n (n + 2)) := by
  have hzero : (0 : Real) ∈ Set.uIcc (0 : Real) (n + 2) := Set.left_mem_uIcc
  have hP := intervalIntegral.continuousOn_primitive_interval'
    (deBruijnVolterra_intervalIntegrable hf le_rfl (by linarith : 0 ≤ n + 2)) hzero
  rw [Set.uIcc_of_le (show (0 : Real) ≤ n + 2 by linarith)] at hP
  have hp : ContinuousOn (deBruijnVolterraPrimitive f) (Set.Icc n (n + 2)) :=
    hP.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  have hnP : ContinuousOn (fun x : Real => deBruijnVolterraPrimitive f (x - 1)) (Set.Icc n (n + 2)) := by
    apply hP.comp (continuousOn_id.sub continuousOn_const)
    intro x hx
    change 0 ≤ x - 1 ∧ x - 1 ≤ n + 2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply (hp.sub hnP).congr
  intro x hx
  exact deBruijnVolterraWindowMean_eq_primitive hf (hn.trans hx.1)

theorem deBruijnVolterraWindowMean_lag (f : Real → Real) (x : Real) :
    (∫ t in (0 : Real)..1, f (x - t)) = deBruijnVolterraWindowMean f x := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  rfl

theorem deBruijnVolterraWindowMean_bounds_of_bounds {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x m M : Real} (hx : 1 ≤ x)
    (hb : ∀ y ∈ Set.Icc (x - 1) x, m ≤ f y ∧ f y ≤ M) :
    m ≤ deBruijnVolterraWindowMean f x ∧ deBruijnVolterraWindowMean f x ≤ M := by
  have hi := deBruijnVolterra_intervalIntegrable hf (by linarith : 0 ≤ x - 1) (by linarith : 0 ≤ x)
  have hlo := intervalIntegral.integral_mono_on (by linarith : x - 1 ≤ x)
    (_root_.intervalIntegrable_const (c := m)) hi (fun y hy => (hb y hy).1)
  have hup := intervalIntegral.integral_mono_on (by linarith : x - 1 ≤ x)
    hi (_root_.intervalIntegrable_const (c := M)) (fun y hy => (hb y hy).2)
  simp only [intervalIntegral.integral_const, sub_sub_cancel, one_smul] at hlo hup
  exact ⟨hlo, hup⟩

theorem deBruijnVolterraWindowMean_bounds {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x : Real} (hx : 1 ≤ x) :
    deBruijnVolterraWindowMin f x ≤ deBruijnVolterraWindowMean f x ∧
      deBruijnVolterraWindowMean f x ≤ deBruijnVolterraWindowMax f x :=
  deBruijnVolterraWindowMean_bounds_of_bounds hf hx (deBruijnVolterraWindow_bounds hf hx)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraThresholdIntegrals -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnVolterra_subinterval_integrable {g : Real → Real}
    (hg : ContinuousOn g (Set.Icc (0 : Real) 1)) {a b : Real}
    (ha : a ∈ Set.Icc (0 : Real) 1) (hb : b ∈ Set.Icc (0 : Real) 1) :
    IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hg.mono
  intro t ht
  exact ⟨(le_min ha.1 hb.1).trans ht.1, ht.2.trans (max_le ha.2 hb.2)⟩

def deBruijnRhoVolterraPrefix (x q : Real) : Real := ∫ t in (0 : Real)..q, deBruijnRhoVolterraKernel x t

theorem deBruijnRhoVolterraPrefix_lower {x q : Real} (hx : 1 ≤ x) (hq : q ∈ Set.Icc (0 : Real) 1) :
    q / x ≤ deBruijnRhoVolterraPrefix x q := by
  have hi := deBruijnVolterra_subinterval_integrable (deBruijnRhoVolterraKernel_continuousOn hx)
    (show (0 : Real) ∈ Set.Icc 0 1 by norm_num) hq
  have h := intervalIntegral.integral_mono_on hq.1 (_root_.intervalIntegrable_const (c := 1 / x)) hi
    (fun t ht => deBruijnRhoVolterraKernel_lower hx ⟨ht.1, ht.2.trans hq.2⟩)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv, one_mul] using! h

theorem deBruijnVolterra_plain_gap_integral {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x a b : Real} (hx : 1 ≤ x)
    (ha : a ∈ Set.Icc (0 : Real) 1) (hb : b ∈ Set.Icc (0 : Real) 1) (c : Real) :
    (∫ t in a..b, c - f (x - t)) = c * (b - a) - ∫ t in a..b, f (x - t) := by
  rw [intervalIntegral.integral_sub _root_.intervalIntegrable_const
    (deBruijnVolterra_subinterval_integrable (deBruijnRhoVolterra_lag_continuousOn hf hx) ha hb),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem deBruijnVolterra_weighted_gap_integral {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {x a b : Real} (hx : 1 ≤ x)
    (ha : a ∈ Set.Icc (0 : Real) 1) (hb : b ∈ Set.Icc (0 : Real) 1) (c : Real) :
    (∫ t in a..b, deBruijnRhoVolterraKernel x t * (c - f (x - t))) =
      c * (∫ t in a..b, deBruijnRhoVolterraKernel x t) - ∫ t in a..b, deBruijnRhoVolterraKernel x t * f (x - t) := by
  have hK := deBruijnRhoVolterraKernel_continuousOn hx
  have hF := deBruijnRhoVolterra_lag_continuousOn hf hx
  have hiK := deBruijnVolterra_subinterval_integrable hK ha hb
  have hiKF := deBruijnVolterra_subinterval_integrable (hK.mul hF) ha hb
  calc
    _ = ∫ t in a..b, deBruijnRhoVolterraKernel x t * c - deBruijnRhoVolterraKernel x t * f (x - t) := by
      apply intervalIntegral.integral_congr
      intro t _ht
      ring
    _ = (∫ t in a..b, deBruijnRhoVolterraKernel x t * c) -
        ∫ t in a..b, deBruijnRhoVolterraKernel x t * f (x - t) := intervalIntegral.integral_sub (hiK.mul_const c) hiKF
    _ = _ := by rw [intervalIntegral.integral_mul_const]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraThresholdBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- Source Lemma 2, with its threshold set E chosen as [0,q] for the
proved monotone rho kernel. Both of the paper's signed gap inequalities
are used before their unweighted terms cancel. -/
theorem deBruijnVolterra_upper_threshold {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {x m M q : Real} (hx : 1 ≤ x) (hq : q ∈ Set.Icc (0 : Real) 1)
    (hbound : ∀ y ∈ Set.Icc (x - 1) x, m ≤ f y ∧ f y ≤ M)
    (hmean : deBruijnVolterraWindowMean f x = q * m + (1 - q) * M) :
    f x ≤ M - (M - m) * deBruijnRhoVolterraPrefix x q := by
  let p := deBruijnRhoVolterraKernel x q
  have hzero : (0 : Real) ∈ Set.Icc 0 1 := by norm_num
  have hone : (1 : Real) ∈ Set.Icc 0 1 := by norm_num
  have hK := deBruijnRhoVolterraKernel_continuousOn hx
  have hF := deBruijnRhoVolterra_lag_continuousOn hf hx
  have hK0 := deBruijnVolterra_subinterval_integrable hK hzero hq
  have hK1 := deBruijnVolterra_subinterval_integrable hK hq hone
  have hF0 := deBruijnVolterra_subinterval_integrable hF hzero hq
  have hF1 := deBruijnVolterra_subinterval_integrable hF hq hone
  have hKF0 := deBruijnVolterra_subinterval_integrable (hK.mul hF) hzero hq
  have hKF1 := deBruijnVolterra_subinterval_integrable (hK.mul hF) hq hone
  have hlow := intervalIntegral.integral_mono_on hq.1
    (deBruijnVolterra_subinterval_integrable (continuousOn_const.mul (continuousOn_const.sub hF)) hzero hq)
    (deBruijnVolterra_subinterval_integrable (hK.mul (continuousOn_const.sub hF)) hzero hq)
    (show ∀ t ∈ Set.Icc (0 : Real) q,
      p * (m - f (x - t)) ≤ deBruijnRhoVolterraKernel x t * (m - f (x - t)) from by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : Real) 1 := ⟨ht.1, ht.2.trans hq.2⟩
      have hft := (hbound (x - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩).1
      exact mul_le_mul_of_nonpos_right (deBruijnRhoVolterraKernel_monotoneOn hx ht' hq ht.2) (sub_nonpos.mpr hft))
  have hhigh := intervalIntegral.integral_mono_on hq.2
    (deBruijnVolterra_subinterval_integrable (continuousOn_const.mul (continuousOn_const.sub hF)) hq hone)
    (deBruijnVolterra_subinterval_integrable (hK.mul (continuousOn_const.sub hF)) hq hone)
    (show ∀ t ∈ Set.Icc q (1 : Real),
      p * (M - f (x - t)) ≤ deBruijnRhoVolterraKernel x t * (M - f (x - t)) from by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : Real) 1 := ⟨hq.1.trans ht.1, ht.2⟩
      have hft := (hbound (x - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩).2
      exact mul_le_mul_of_nonneg_right (deBruijnRhoVolterraKernel_monotoneOn hx hq ht' ht.1) (sub_nonneg.mpr hft))
  simp only [Pi.mul_apply, Pi.sub_apply] at hlow hhigh
  rw [intervalIntegral.integral_const_mul, deBruijnVolterra_plain_gap_integral hf hx hzero hq m,
    deBruijnVolterra_weighted_gap_integral hf hx hzero hq m] at hlow
  rw [intervalIntegral.integral_const_mul, deBruijnVolterra_plain_gap_integral hf hx hq hone M,
    deBruijnVolterra_weighted_gap_integral hf hx hq hone M] at hhigh
  simp only [sub_zero] at hlow
  have hsK := intervalIntegral.integral_add_adjacent_intervals hK0 hK1
  rw [deBruijnRhoVolterraKernel_integral hx] at hsK
  have hsF := intervalIntegral.integral_add_adjacent_intervals hF0 hF1
  rw [deBruijnVolterraWindowMean_lag] at hsF
  have hsKF := intervalIntegral.integral_add_adjacent_intervals hKF0 hKF1
  simp only [Pi.mul_apply] at hsKF
  rw [← heq x hx] at hsKF
  have htK : (∫ t in q..1, deBruijnRhoVolterraKernel x t) =
      1 - ∫ t in (0 : Real)..q, deBruijnRhoVolterraKernel x t := by linarith
  have htF : (∫ t in q..1, f (x - t)) =
      deBruijnVolterraWindowMean f x - ∫ t in (0 : Real)..q, f (x - t) := by linarith
  have htKF : (∫ t in q..1, deBruijnRhoVolterraKernel x t * f (x - t)) =
      f x - ∫ t in (0 : Real)..q, deBruijnRhoVolterraKernel x t * f (x - t) := by linarith
  rw [htK, htF, htKF, hmean] at hhigh
  have hsum := add_le_add hlow hhigh
  unfold deBruijnRhoVolterraPrefix
  nlinarith [hsum]

theorem deBruijnVolterra_lower_threshold {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {x m M q : Real} (hx : 1 ≤ x) (hq : q ∈ Set.Icc (0 : Real) 1)
    (hbound : ∀ y ∈ Set.Icc (x - 1) x, m ≤ f y ∧ f y ≤ M)
    (hmean : deBruijnVolterraWindowMean f x = (1 - q) * m + q * M) :
    m + (M - m) * deBruijnRhoVolterraPrefix x q ≤ f x := by
  have hb : ∀ y ∈ Set.Icc (x - 1) x, -M ≤ -f y ∧ -f y ≤ -m := by
    intro y hy
    exact ⟨neg_le_neg (hbound y hy).2, neg_le_neg (hbound y hy).1⟩
  have hm : deBruijnVolterraWindowMean (fun y : Real => -f y) x = q * (-M) + (1 - q) * (-m) := by
    change (∫ y in (x - 1)..x, -f y) = _
    rw [intervalIntegral.integral_neg]
    change -deBruijnVolterraWindowMean f x = _
    rw [hmean]
    ring
  have h := deBruijnVolterra_upper_threshold (f := fun y : Real => -f y) hf.neg heq.neg hx hq hb hm
  try dsimp only at h
  nlinarith

end

end Erdos1212Kernel
end
