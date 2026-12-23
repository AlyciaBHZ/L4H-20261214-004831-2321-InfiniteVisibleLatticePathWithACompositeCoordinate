import Erdos1212Kernel.Part040
import Mathlib.Analysis.Asymptotics.Defs

/- Erdos1212Kernel.DeBruijnSaddleLogWindow -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem tendsto_deBruijn_log_power_div (n : Nat) :
    Tendsto (fun u : Real => (Real.log u) ^ n / u) atTop (nhds 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp Real.tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with u hu
  simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hu, div_eq_mul_inv]

theorem eventually_deBruijn_log_square_le : ∀ᶠ u : Real in atTop, (Real.log u) ^ 2 ≤ u := by
  have h := (tendsto_deBruijn_log_power_div 2).eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num))
  filter_upwards [h, eventually_gt_atTop (0 : Real)] with u hu hu0
  have hmul := (div_lt_iff₀ hu0).mp hu
  simpa only [one_mul] using hmul.le

theorem deBruijnSaddle_log_upper {u : Real} (hu : 1 < u) (hL : 4 ≤ Real.log u)
    (hU : (Real.log u) ^ 2 ≤ u) : deBruijnSaddle u ≤ 2 * Real.log u := by
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < Real.log u := by linarith
  have h4 : 4 * Real.log u ≤ u := by nlinarith
  have he : Real.exp (2 * Real.log u) = u ^ 2 := by
    rw [show 2 * Real.log u = Real.log u + Real.log u by ring, Real.exp_add, Real.exp_log hu0]
    ring
  apply deBruijnSaddleAverage_strictMono.le_iff_le.mp
  rw [deBruijnSaddle_average hu, deBruijnSaddleAverage_eq_quot (show 2 * Real.log u ≠ 0 by positivity), he]
  apply (le_div_iff₀ (show 0 < 2 * Real.log u by positivity)).mpr
  have hmul := mul_le_mul_of_nonneg_left h4 hu0.le
  nlinarith

theorem deBruijnSaddle_log_width {u : Real} (hu : 1 < u) (hL : 4 ≤ Real.log u)
    (hU : (Real.log u) ^ 2 ≤ u) :
    0 ≤ deBruijnSaddle u - Real.log u ∧ deBruijnSaddle u - Real.log u ≤ Real.log (Real.log u) + 2 := by
  have hL0 : 0 < Real.log u := by linarith
  have hξ := deBruijnSaddle_pos hu
  have hxiL := deBruijnSaddle_log_lower hu
  have hlog := Real.log_le_log hξ (deBruijnSaddle_log_upper hu hL hU)
  rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) hL0.ne'] at hlog
  have hlogTwo : Real.log 2 ≤ 1 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2); linarith
  have hδ := deBruijnSaddleLogCorrection_le_inverse hu (by linarith : 1 ≤ deBruijnSaddle u)
  have hi : 1 / u ≤ 1 := (div_le_iff₀ (show 0 < u by linarith)).mpr (by linarith)
  have hid := deBruijnSaddle_log_split hu
  exact ⟨by linarith, by linarith⟩

theorem deBruijnSaddle_log_two_term_lower {u : Real} (hu : 1 < u) (hL : 0 < Real.log u) :
    0 ≤ deBruijnSaddle u - Real.log u - Real.log (Real.log u) := by
  have hlog := Real.log_le_log hL (deBruijnSaddle_log_lower hu).le
  have hδ := (deBruijnSaddleLogCorrection_bounds hu).1
  linarith [deBruijnSaddle_log_split hu]

theorem deBruijnSaddle_log_increment_identity {u : Real} (hu : 1 < u) (hL : 0 < Real.log u) :
    Real.log (deBruijnSaddle u) = Real.log (Real.log u) +
      Real.log (1 + (deBruijnSaddle u - Real.log u) / Real.log u) := by
  have harg : deBruijnSaddle u = Real.log u * (1 + (deBruijnSaddle u - Real.log u) / Real.log u) := by
    field_simp
    <;> ring
  have ht : 0 ≤ (deBruijnSaddle u - Real.log u) / Real.log u :=
    div_nonneg (sub_nonneg.mpr (deBruijnSaddle_log_lower hu).le) hL.le
  calc
    _ = Real.log (Real.log u * (1 + (deBruijnSaddle u - Real.log u) / Real.log u)) := by rw [← harg]
    _ = _ := Real.log_mul hL.ne' (by positivity)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxSharpExponent -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

/-- The literal main exponent in Iwaniec 1971, Lemma 9. -/
def iwaniecAuxSharpExponent (s : Real) : Real := s * Real.log s + s * Real.log (Real.log s)

theorem iwaniecAuxSharpExponent_continuousOn : ContinuousOn iwaniecAuxSharpExponent (Set.Ioi (1 : Real)) := by
  intro s hs
  have hs0 : 0 < s := by linarith [hs.out]
  have hL := Real.continuousAt_log hs0.ne'
  have hll := (Real.continuousAt_log (Real.log_pos hs).ne').comp hL
  exact ((continuousAt_id.mul hL).add (continuousAt_id.mul hll)).continuousWithinAt

theorem iwaniec_tendsto_loglog_div_log :
    Tendsto (fun s : Real => Real.log (Real.log s) / Real.log s) atTop (nhds 0) := by
  simpa only [pow_one, Function.comp_apply] using! (tendsto_deBruijn_log_power_div 1).comp Real.tendsto_log_atTop

theorem iwaniec_tendsto_log_inverse : Tendsto (fun s : Real => 1 / Real.log s) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

theorem iwaniec_tendsto_loglog_div_self :
    Tendsto (fun s : Real => Real.log (Real.log s) / s) atTop (nhds 0) := by
  have hlog : Tendsto (fun s : Real => Real.log s / s) atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_deBruijn_log_power_div 1
  have h := iwaniec_tendsto_loglog_div_log.mul hlog
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with s hs
  field_simp [(Real.log_pos hs).ne']

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnLogIterationEstimate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- Quantitative error accounting for the source iteration
x=L+l+log(1+(x-L)/L)+delta. -/
theorem deBruijn_log_iteration_estimate {L l x δ : Real} (hL : 4 ≤ L) (hl : 1 ≤ l)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / L ^ 2)
    (hx0 : 0 ≤ x - L) (hx : x - L ≤ l + 2)
    (hid : x = L + l + Real.log (1 + (x - L) / L) + δ) :
    |x - (L + l + l / L)| ≤ 10 * l ^ 2 / L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 ≤ l := by linarith
  let t := (x - L) / L
  let b := x - L - l
  have ht0 : 0 ≤ t := div_nonneg hx0 hL0.le
  have ht : t ≤ 3 * l / L := by
    apply div_le_div_of_nonneg_right _ hL0.le
    linarith
  have hTaylor := deBruijn_log_one_add_error ht0
  have hbEq : b = Real.log (1 + t) + δ := by dsimp [b, t]; linarith
  have hb0 : 0 ≤ b := by rw [hbEq]; exact add_nonneg (Real.log_nonneg (by linarith)) hδ0
  have hb : b ≤ 3 * l / L + 1 / L ^ 2 := by
    rw [hbEq]
    linarith [hTaylor.1]
  have hbDiv : b / L ≤ 4 * l ^ 2 / L ^ 2 := by
    have hi : 1 / L ^ 3 ≤ 1 / L ^ 2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos hL0)
      nlinarith [mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1 by linarith)]
    calc
      _ ≤ (3 * l / L + 1 / L ^ 2) / L := div_le_div_of_nonneg_right hb hL0.le
      _ = 3 * l / L ^ 2 + 1 / L ^ 3 := by field_simp
      _ ≤ 3 * l / L ^ 2 + 1 / L ^ 2 := add_le_add le_rfl hi
      _ = (3 * l + 1) / L ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have htSq : t ^ 2 ≤ 9 * l ^ 2 / L ^ 2 := by
    calc
      _ ≤ (3 * l / L) ^ 2 := pow_le_pow_left₀ ht0 ht 2
      _ = _ := by ring
  have hδScale : δ ≤ l ^ 2 / L ^ 2 := by
    apply hδ.trans
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have hscale : 0 ≤ l ^ 2 / L ^ 2 := div_nonneg (sq_nonneg l) (sq_nonneg L)
  have herr : x - (L + l + l / L) = b / L + (Real.log (1 + t) - t) + δ := by
    have hbt : b - l / L = b / L + (b - t) := by dsimp [b, t]; field_simp; ring
    calc
      _ = b - l / L := by dsimp [b]; ring
      _ = b / L + (b - t) := hbt
      _ = _ := by rw [hbEq]; ring
  rw [herr]
  simp only [mul_div_assoc] at hbDiv htSq ⊢
  apply abs_le.mpr
  constructor
  · have hbD0 : 0 ≤ b / L := div_nonneg hb0 hL0.le
    linarith only [hTaylor.2, htSq, hbD0, hδ0, hscale]
  · linarith only [hTaylor.1, hbDiv, hδScale, hscale]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleLogExpansion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnSaddleLogMain (u : Real) : Real :=
  Real.log u + Real.log (Real.log u) + Real.log (Real.log u) / Real.log u

def deBruijnSaddleLogErrorScale (u : Real) : Real :=
  (Real.log (Real.log u)) ^ 2 / (Real.log u) ^ 2

theorem deBruijnSaddle_log_expansion_bound {u : Real} (hu : 1 < u) (hL : 4 ≤ Real.log u)
    (hl : 1 ≤ Real.log (Real.log u)) (hU : (Real.log u) ^ 2 ≤ u) :
    |deBruijnSaddle u - deBruijnSaddleLogMain u| ≤ 10 * deBruijnSaddleLogErrorScale u := by
  have hL0 : 0 < Real.log u := by linarith
  have hξ1 : 1 ≤ deBruijnSaddle u := by linarith [deBruijnSaddle_log_lower hu]
  have hδ : deBruijnSaddleLogCorrection u ≤ 1 / (Real.log u) ^ 2 :=
    (deBruijnSaddleLogCorrection_le_inverse hu hξ1).trans (one_div_le_one_div_of_le (sq_pos_of_pos hL0) hU)
  have hid := deBruijnSaddle_log_split hu
  rw [deBruijnSaddle_log_increment_identity hu hL0] at hid
  have hiter : deBruijnSaddle u = Real.log u + Real.log (Real.log u) +
      Real.log (1 + (deBruijnSaddle u - Real.log u) / Real.log u) + deBruijnSaddleLogCorrection u := by linarith
  have hwidth := deBruijnSaddle_log_width hu hL hU
  have h := deBruijn_log_iteration_estimate hL hl (deBruijnSaddleLogCorrection_bounds hu).1 hδ hwidth.1 hwidth.2 hiter
  simpa only [deBruijnSaddleLogMain, deBruijnSaddleLogErrorScale, mul_div_assoc] using h

theorem eventually_deBruijnSaddle_log_expansion_bound :
    ∀ᶠ u : Real in atTop, |deBruijnSaddle u - deBruijnSaddleLogMain u| ≤ 10 * deBruijnSaddleLogErrorScale u := by
  have hloglog : Tendsto (fun u : Real => Real.log (Real.log u)) atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : Real), Real.tendsto_log_atTop.eventually_ge_atTop 4,
    hloglog.eventually_ge_atTop 1, eventually_deBruijn_log_square_le] with u hu hL hl hU
  exact deBruijnSaddle_log_expansion_bound hu hL hl hU

theorem deBruijnSaddle_log_expansion :
    Asymptotics.IsBigO atTop (fun u : Real => deBruijnSaddle u - deBruijnSaddleLogMain u) deBruijnSaddleLogErrorScale := by
  apply Asymptotics.IsBigO.of_bound 10
  filter_upwards [eventually_deBruijnSaddle_log_expansion_bound] with u hu
  have he : 0 ≤ deBruijnSaddleLogErrorScale u := div_nonneg (sq_nonneg _) (sq_nonneg _)
  simpa only [Real.norm_eq_abs, abs_of_nonneg he] using hu

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnLogPrimitiveCalculus -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The exact elementary exponent main term in source (1.8). -/
def deBruijnRhoLogMain (u : Real) : Real :=
  u * (Real.log u + Real.log (Real.log u) - 1 - 1 / Real.log u + Real.log (Real.log u) / Real.log u)

def deBruijnRhoLogMainDerivative (u : Real) : Real :=
  Real.log u + Real.log (Real.log u) + Real.log (Real.log u) / Real.log u +
    (2 - Real.log (Real.log u)) / (Real.log u) ^ 2

def deBruijnRhoLogErrorScale (u : Real) : Real :=
  u * ((Real.log (Real.log u)) ^ 2 / (Real.log u) ^ 2)

def deBruijnRhoLogErrorDerivative (u : Real) : Real :=
  ((Real.log (Real.log u)) ^ 2 / (Real.log u) ^ 2) * (1 - 2 / Real.log u) +
    2 * Real.log (Real.log u) / (Real.log u) ^ 3

theorem deBruijnRhoLogMain_hasDerivAt {u : Real} (hu : 1 < u) :
    HasDerivAt deBruijnRhoLogMain (deBruijnRhoLogMainDerivative u) u := by
  have hu0 : 0 < u := by linarith
  have hL0 := Real.log_pos hu
  have hL := Real.hasDerivAt_log hu0.ne'
  have hl := hL.log hL0.ne'
  have hinv := (hasDerivAt_const u (1 : Real)).div hL hL0.ne'
  have hquot := hl.div hL hL0.ne'
  have h := (hasDerivAt_id u).mul ((((hL.add hl).sub_const 1).sub hinv).add hquot)
  apply h.congr_deriv
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, id_eq]
  unfold deBruijnRhoLogMainDerivative
  field_simp [hu0.ne', hL0.ne']
  <;> ring

theorem deBruijnRhoLogErrorScale_hasDerivAt {u : Real} (hu : 1 < u) :
    HasDerivAt deBruijnRhoLogErrorScale (deBruijnRhoLogErrorDerivative u) u := by
  have hu0 : 0 < u := by linarith
  have hL0 := Real.log_pos hu
  have hL := Real.hasDerivAt_log hu0.ne'
  have hl := hL.log hL0.ne'
  have h := (hasDerivAt_id u).mul ((hl.pow 2).div (hL.pow 2) (pow_ne_zero 2 hL0.ne'))
  apply h.congr_deriv
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, id_eq]
  unfold deBruijnRhoLogErrorDerivative
  field_simp [hu0.ne', hL0.ne']
  <;> ring

theorem deBruijnRhoLogMainDerivative_continuousOn :
    ContinuousOn deBruijnRhoLogMainDerivative (Set.Ioi (1 : Real)) := by
  intro u hu
  have hu0 : 0 < u := by linarith [hu.out]
  have hL0 := Real.log_pos hu
  have hL : ContinuousAt Real.log u := Real.continuousAt_log hu0.ne'
  have hl : ContinuousAt (fun x : Real => Real.log (Real.log x)) u := (Real.continuousAt_log hL0.ne').comp hL
  apply ContinuousAt.continuousWithinAt
  unfold deBruijnRhoLogMainDerivative
  exact ((hL.add hl).add (hl.div hL hL0.ne')).add ((continuousAt_const.sub hl).div (hL.pow 2) (pow_ne_zero 2 hL0.ne'))

theorem deBruijnRhoLogErrorDerivative_continuousOn :
    ContinuousOn deBruijnRhoLogErrorDerivative (Set.Ioi (1 : Real)) := by
  intro u hu
  have hu0 : 0 < u := by linarith [hu.out]
  have hL0 := Real.log_pos hu
  have hL : ContinuousAt Real.log u := Real.continuousAt_log hu0.ne'
  have hl : ContinuousAt (fun x : Real => Real.log (Real.log x)) u := (Real.continuousAt_log hL0.ne').comp hL
  apply ContinuousAt.continuousWithinAt
  unfold deBruijnRhoLogErrorDerivative
  exact (((hl.pow 2).div (hL.pow 2) (pow_ne_zero 2 hL0.ne')).mul
    (continuousAt_const.sub (continuousAt_const.div hL hL0.ne'))).add
      ((continuousAt_const.mul hl).div (hL.pow 3) (pow_ne_zero 3 hL0.ne'))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnLogPrimitiveBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnRhoLogErrorDerivative_lower {u : Real} (hL : 4 ≤ Real.log u) (hl : 1 ≤ Real.log (Real.log u)) :
    deBruijnSaddleLogErrorScale u / 2 ≤ deBruijnRhoLogErrorDerivative u := by
  have hL0 : 0 < Real.log u := by linarith
  have hl0 : 0 ≤ Real.log (Real.log u) := by linarith
  have hw : 0 ≤ deBruijnSaddleLogErrorScale u := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi : 2 / Real.log u ≤ (1 / 2 : Real) := (div_le_iff₀ hL0).mpr (by linarith)
  have hprod := mul_le_mul_of_nonneg_left (show (1 / 2 : Real) ≤ 1 - 2 / Real.log u by linarith) hw
  have htail : 0 ≤ 2 * Real.log (Real.log u) / (Real.log u) ^ 3 := by positivity
  unfold deBruijnRhoLogErrorDerivative
  change deBruijnSaddleLogErrorScale u / 2 ≤ deBruijnSaddleLogErrorScale u * (1 - 2 / Real.log u) + _
  linarith

theorem deBruijnRhoLogMainDerivative_remainder {u : Real} (hL : 0 < Real.log u) (hl : 1 ≤ Real.log (Real.log u)) :
    |deBruijnRhoLogMainDerivative u - deBruijnSaddleLogMain u| ≤ deBruijnSaddleLogErrorScale u := by
  have hnum : |2 - Real.log (Real.log u)| ≤ (Real.log (Real.log u)) ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (Real.log (Real.log u) - 1)]
  have he : deBruijnRhoLogMainDerivative u - deBruijnSaddleLogMain u =
      (2 - Real.log (Real.log u)) / (Real.log u) ^ 2 := by
    unfold deBruijnRhoLogMainDerivative deBruijnSaddleLogMain
    ring
  rw [he, abs_div, abs_of_pos (sq_pos_of_pos hL)]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg _)

theorem eventually_deBruijnSaddle_primitive_error_bound :
    ∀ᶠ u : Real in atTop, |deBruijnSaddle u - deBruijnRhoLogMainDerivative u| ≤ 22 * deBruijnRhoLogErrorDerivative u := by
  have hloglog : Tendsto (fun u : Real => Real.log (Real.log u)) atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_deBruijnSaddle_log_expansion_bound, Real.tendsto_log_atTop.eventually_ge_atTop 4,
    hloglog.eventually_ge_atTop 1] with u hu hL hl
  have hrem := deBruijnRhoLogMainDerivative_remainder (by linarith : 0 < Real.log u) hl
  have hderiv := deBruijnRhoLogErrorDerivative_lower hL hl
  have htri : |deBruijnSaddle u - deBruijnRhoLogMainDerivative u| ≤
      |deBruijnSaddle u - deBruijnSaddleLogMain u| + |deBruijnRhoLogMainDerivative u - deBruijnSaddleLogMain u| := by
    have h := abs_add_le (deBruijnSaddle u - deBruijnSaddleLogMain u)
      (-(deBruijnRhoLogMainDerivative u - deBruijnSaddleLogMain u))
    rw [abs_neg, show deBruijnSaddle u - deBruijnSaddleLogMain u + -(deBruijnRhoLogMainDerivative u - deBruijnSaddleLogMain u) =
      deBruijnSaddle u - deBruijnRhoLogMainDerivative u by ring] at h
    exact h
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnLogErrorScaleLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

theorem eventually_deBruijn_log_cube_le : ∀ᶠ u : Real in atTop, (Real.log u) ^ 3 ≤ u := by
  have h := (tendsto_deBruijn_log_power_div 3).eventually (Iio_mem_nhds (show (0 : Real) < 1 by norm_num))
  filter_upwards [h, eventually_gt_atTop (0 : Real)] with u hu hu0
  have hmul := (div_lt_iff₀ hu0).mp hu
  simpa only [one_mul] using hmul.le

theorem eventually_deBruijnRhoLogErrorScale_ge_log :
    ∀ᶠ u : Real in atTop, Real.log u ≤ deBruijnRhoLogErrorScale u := by
  have hloglog : Tendsto (fun u : Real => Real.log (Real.log u)) atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0 : Real), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hloglog.eventually_ge_atTop 1, eventually_deBruijn_log_cube_le] with u hu hL hl hcube
  have hL0 : 0 < Real.log u := by linarith
  have hlSq : 1 ≤ (Real.log (Real.log u)) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlSq hu.le
  unfold deBruijnRhoLogErrorScale
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hL0)]
  nlinarith

theorem tendsto_deBruijnRhoLogErrorScale : Tendsto deBruijnRhoLogErrorScale atTop atTop :=
  tendsto_atTop_mono' atTop eventually_deBruijnRhoLogErrorScale_ge_log Real.tendsto_log_atTop

end

end Erdos1212Kernel
end
