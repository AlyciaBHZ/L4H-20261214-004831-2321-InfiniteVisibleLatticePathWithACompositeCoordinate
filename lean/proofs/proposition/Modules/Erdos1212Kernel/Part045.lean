import Erdos1212Kernel.Part040
import Erdos1212Kernel.Part041
import Erdos1212Kernel.Part043
import Erdos1212Kernel.Part044
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/- Erdos1212Kernel.DeBruijnF1SaddleContour -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1_upper_tail_integrable (u : Complex) {r : Real} (hr : 0 ≤ r) :
    IntegrableOn (fun x : Real => deBruijnF1Integrand u ((x : Complex) + (Real.pi : Complex) * Complex.I)) (Set.Ioi r) :=
  (deBruijnF1_upper_ray_integrable u).mono_set (Set.Ioi_subset_Ioi hr)

theorem deBruijnF1_lower_tail_integrable (u : Complex) {r : Real} (hr : 0 ≤ r) :
    IntegrableOn (fun x : Real => deBruijnF1Integrand u ((x : Complex) - (Real.pi : Complex) * Complex.I)) (Set.Ioi r) :=
  (deBruijnF1_lower_ray_integrable u).mono_set (Set.Ioi_subset_Ioi hr)

theorem deBruijnF1_shifted_vertical_integrable (u : Complex) (r : Real) :
    IntervalIntegrable (fun t : Real => deBruijnF1Integrand u ((r : Complex) + (t : Complex) * Complex.I) * Complex.I)
      volume (-Real.pi) Real.pi :=
  (((deBruijnF1Integrand_continuous u).comp (continuous_const.add (Complex.continuous_ofReal.mul_const Complex.I))).mul_const Complex.I).intervalIntegrable _ _

theorem deBruijnF1_rectangle_identity (u : Complex) (r : Real) :
    (∫ x in (0 : Real)..r, deBruijnF1Integrand u ((x : Complex) - (Real.pi : Complex) * Complex.I)) -
      (∫ x in (0 : Real)..r, deBruijnF1Integrand u ((x : Complex) + (Real.pi : Complex) * Complex.I)) +
      (∫ t in (-Real.pi)..Real.pi, deBruijnF1Integrand u ((r : Complex) + (t : Complex) * Complex.I) * Complex.I) -
      deBruijnF1VerticalIntegral u = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (deBruijnF1Integrand u)
    (⟨0, -Real.pi⟩ : Complex) (⟨r, Real.pi⟩ : Complex)
    (fun z _hz => (deBruijnF1Integrand_hasDerivAt u z).differentiableAt.differentiableWithinAt)
  dsimp only at h
  simp only [Complex.ofReal_zero, Complex.ofReal_neg, neg_mul, zero_add, ← sub_eq_add_neg, smul_eq_mul] at h
  have hvR : (∫ t in (-Real.pi)..Real.pi, deBruijnF1Integrand u ((r : Complex) + (t : Complex) * Complex.I) * Complex.I) =
      Complex.I * (∫ t in (-Real.pi)..Real.pi, deBruijnF1Integrand u ((r : Complex) + (t : Complex) * Complex.I)) := by
    rw [intervalIntegral.integral_mul_const]
    ring
  have hvL : deBruijnF1VerticalIntegral u =
      Complex.I * (∫ t in (-Real.pi)..Real.pi, deBruijnF1Integrand u ((t : Complex) * Complex.I)) := by
    unfold deBruijnF1VerticalIntegral
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [hvR, hvL]
  exact h

/-- The original W contour is moved to the parallel three-piece contour
through r without dropping either infinite tail or changing orientation. -/
theorem deBruijnF1ContourIntegral_deformation (u : Complex) {r : Real} (hr : 0 ≤ r) :
    deBruijnF1ContourIntegral u =
      -(∫ x in Set.Ioi r, deBruijnF1Integrand u ((x : Complex) - (Real.pi : Complex) * Complex.I)) +
      (∫ t in (-Real.pi)..Real.pi, deBruijnF1Integrand u ((r : Complex) + (t : Complex) * Complex.I) * Complex.I) +
      (∫ x in Set.Ioi r, deBruijnF1Integrand u ((x : Complex) + (Real.pi : Complex) * Complex.I)) := by
  have hL := intervalIntegral.integral_interval_add_Ioi (deBruijnF1_lower_ray_integrable u) (deBruijnF1_lower_tail_integrable u hr)
  have hU := intervalIntegral.integral_interval_add_Ioi (deBruijnF1_upper_ray_integrable u) (deBruijnF1_upper_tail_integrable u hr)
  change (∫ x in (0 : Real)..r, deBruijnF1Integrand u ((x : Complex) - (Real.pi : Complex) * Complex.I)) +
    (∫ x in Set.Ioi r, deBruijnF1Integrand u ((x : Complex) - (Real.pi : Complex) * Complex.I)) = deBruijnF1LowerIntegral u at hL
  change (∫ x in (0 : Real)..r, deBruijnF1Integrand u ((x : Complex) + (Real.pi : Complex) * Complex.I)) +
    (∫ x in Set.Ioi r, deBruijnF1Integrand u ((x : Complex) + (Real.pi : Complex) * Complex.I)) = deBruijnF1UpperIntegral u at hU
  have hrect := sub_eq_zero.mp (deBruijnF1_rectangle_identity u r)
  unfold deBruijnF1ContourIntegral
  rw [← hL, ← hU, ← hrect]
  ring

theorem deBruijnF1Complex_saddle_contour {u : Real} (hu : 1 < u) :
    deBruijnF1Complex (u : Complex) = (1 / (2 * (Real.pi : Complex) * Complex.I)) *
      (-(∫ x in Set.Ioi (deBruijnSaddle u), deBruijnF1Integrand (u : Complex) ((x : Complex) - (Real.pi : Complex) * Complex.I)) +
        (∫ t in (-Real.pi)..Real.pi, deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) + (t : Complex) * Complex.I) * Complex.I) +
        (∫ x in Set.Ioi (deBruijnSaddle u), deBruijnF1Integrand (u : Complex) ((x : Complex) + (Real.pi : Complex) * Complex.I))) := by
  unfold deBruijnF1Complex
  rw [deBruijnF1ContourIntegral_deformation (u : Complex) (deBruijnSaddle_pos hu).le]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1SaddlePieces -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

def deBruijnSaddleHeight (u : Real) : Real :=
  Real.exp (-u * deBruijnSaddle u + deBruijn1951ExpIntegral (deBruijnSaddle u))

theorem deBruijnSaddleHeight_pos (u : Real) : 0 < deBruijnSaddleHeight u := Real.exp_pos _

theorem deBruijnF1Integrand_saddle_value (u : Real) :
    deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex) = (deBruijnSaddleHeight u : Complex) := by
  rw [deBruijnF1Integrand_eq_saddlePhase, deBruijnSaddlePhase_ofReal, ← Complex.ofReal_exp]
  rfl

theorem deBruijnF1Integrand_saddle_norm (u : Real) :
    ‖deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)‖ = deBruijnSaddleHeight u := by
  rw [deBruijnF1Integrand_saddle_value, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (deBruijnSaddleHeight_pos u)]

def deBruijnF1SaddleUpper (u : Real) : Complex :=
  ∫ x in Set.Ioi (deBruijnSaddle u), deBruijnF1Integrand (u : Complex) ((x : Complex) + (Real.pi : Complex) * Complex.I)

def deBruijnF1SaddleLower (u : Real) : Complex :=
  ∫ x in Set.Ioi (deBruijnSaddle u), deBruijnF1Integrand (u : Complex) ((x : Complex) - (Real.pi : Complex) * Complex.I)

def deBruijnF1SaddleVertical (u : Real) : Complex :=
  ∫ t in (-Real.pi)..Real.pi, deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) + (t : Complex) * Complex.I) * Complex.I

theorem deBruijnF1_saddle_pieces {u : Real} (hu : 1 < u) :
    deBruijnF1Complex (u : Complex) = (1 / (2 * (Real.pi : Complex) * Complex.I)) *
      (-deBruijnF1SaddleLower u + deBruijnF1SaddleVertical u + deBruijnF1SaddleUpper u) :=
  deBruijnF1Complex_saddle_contour hu

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1RealPhase -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnRealSaddlePhase (u x : Real) : Real := -u * x + deBruijn1951ExpIntegral x

theorem deBruijnExpIntegral_hasDerivAt_average (x : Real) :
    HasDerivAt deBruijn1951ExpIntegral (deBruijnSaddleAverage x) x := by
  have h := (deBruijnComplexExpIntegral_hasDerivAt (x : Complex)).real_of_complex
  simpa only [deBruijnComplexExpIntegral_ofReal, ← deBruijnSaddleAverage_ofReal, Complex.ofReal_re] using h

theorem deBruijnRealSaddlePhase_hasDerivAt (u x : Real) :
    HasDerivAt (deBruijnRealSaddlePhase u) (deBruijnSaddleAverage x - u) x := by
  have h := ((hasDerivAt_id x).const_mul (-u)).add (deBruijnExpIntegral_hasDerivAt_average x)
  apply h.congr_deriv
  simp only [mul_one]
  ring

theorem deBruijnRealSaddlePhase_continuous (u : Real) : Continuous (deBruijnRealSaddlePhase u) :=
  continuous_iff_continuousAt.mpr (fun x => (deBruijnRealSaddlePhase_hasDerivAt u x).continuousAt)

theorem deBruijnRealSaddlePhase_complex (u x : Real) :
    (deBruijnRealSaddlePhase u x : Complex) = deBruijnSaddlePhase u (x : Complex) := by
  rw [deBruijnSaddlePhase_ofReal]
  rfl

theorem deBruijnSaddleHeight_eq_phase (u : Real) :
    deBruijnSaddleHeight u = Real.exp (deBruijnRealSaddlePhase u (deBruijnSaddle u)) := rfl

def deBruijnG1CurvatureFloor (u : Real) : Real := Real.exp (-1) * deBruijnSaddleCurvature u

theorem deBruijnG1CurvatureFloor_pos (u : Real) : 0 < deBruijnG1CurvatureFloor u :=
  mul_pos (Real.exp_pos _) (deBruijnSaddleCurvature_pos u)

theorem deBruijnSaddleMoment_lower_near {u x : Real} (hx : deBruijnSaddle u - 1 ≤ x) :
    deBruijnG1CurvatureFloor u ≤ deBruijnSaddleMoment x := by
  have hi0 := (deBruijnSaddleMoment_intervalIntegrable (deBruijnSaddle u)).const_mul (Real.exp (-1))
  have hix := deBruijnSaddleMoment_intervalIntegrable x
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : Real) ≤ 1) hi0 hix (by
    intro t ht
    have he : t * deBruijnSaddle u - 1 ≤ t * x := by
      have hm := mul_le_mul_of_nonneg_left hx ht.1
      nlinarith [ht.2]
    have hE := Real.exp_le_exp.mpr he
    have hmult := mul_le_mul_of_nonneg_left hE ht.1
    rw [Real.exp_sub] at hmult
    have heq : Real.exp (t * deBruijnSaddle u) / Real.exp 1 = Real.exp (-1) * Real.exp (t * deBruijnSaddle u) := by
      rw [Real.exp_neg]
      ring
    rw [heq] at hmult
    nlinarith)
  rw [intervalIntegral.integral_const_mul] at h
  exact h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1HeightBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnExpIntegral_eq_average_integral (x : Real) :
    deBruijn1951ExpIntegral x = ∫ t in (0 : Real)..x, deBruijnSaddleAverage t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ht => deBruijnExpIntegral_hasDerivAt_average t)
    (deBruijnSaddleAverage_continuous.intervalIntegrable 0 x)
  have h0 : deBruijn1951ExpIntegral 0 = 0 := by simp [deBruijn1951ExpIntegral]
  rw [h0, sub_zero] at h
  exact h.symm

theorem deBruijnSaddle_le_two_mul {u : Real} (hu : 1 < u) : deBruijnSaddle u ≤ 2 * u := by
  have h := deBruijnSaddleAverage_lower (deBruijnSaddle u)
  rw [deBruijnSaddle_average hu] at h
  linarith

theorem deBruijnSaddleAverage_half_factor {x : Real} (hx : 0 < x) :
    deBruijnSaddleAverage x = deBruijnSaddleAverage (x / 2) * (Real.exp (x / 2) + 1) / 2 := by
  rw [deBruijnSaddleAverage_eq_quot hx.ne', deBruijnSaddleAverage_eq_quot (half_pos hx).ne']
  have he : Real.exp x = Real.exp (x / 2) ^ 2 := by
    calc
      _ = Real.exp (x / 2 + x / 2) := by congr 1; ring
      _ = Real.exp (x / 2) * Real.exp (x / 2) := Real.exp_add _ _
      _ = _ := by ring
  rw [he]
  field_simp
  <;> ring

theorem deBruijnSaddleAverage_half_le {x : Real} (hx : 4 ≤ x) :
    deBruijnSaddleAverage (x / 2) ≤ deBruijnSaddleAverage x / 2 := by
  have he : 3 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have hp : 0 ≤ deBruijnSaddleAverage (x / 2) := by linarith [deBruijnSaddleAverage_lower (x / 2)]
  have hmul := mul_nonneg hp (sub_nonneg.mpr he)
  rw [deBruijnSaddleAverage_half_factor (by linarith : 0 < x)]
  nlinarith

theorem deBruijnExpIntegral_saddle_upper {u : Real} (hu : 1 < u) (hξ : 4 ≤ deBruijnSaddle u) :
    deBruijn1951ExpIntegral (deBruijnSaddle u) ≤ (3 / 4 : Real) * u * deBruijnSaddle u := by
  have hξ0 := (deBruijnSaddle_pos hu).le
  have hhalf := deBruijnSaddleAverage_half_le hξ
  rw [deBruijnSaddle_average hu] at hhalf
  have hi0 : IntervalIntegrable deBruijnSaddleAverage volume 0 (deBruijnSaddle u / 2) :=
    deBruijnSaddleAverage_continuous.intervalIntegrable 0 (deBruijnSaddle u / 2)
  have hi1 : IntervalIntegrable deBruijnSaddleAverage volume (deBruijnSaddle u / 2) (deBruijnSaddle u) :=
    deBruijnSaddleAverage_continuous.intervalIntegrable (deBruijnSaddle u / 2) (deBruijnSaddle u)
  have hlow := intervalIntegral.integral_mono_on (by positivity : (0 : Real) ≤ deBruijnSaddle u / 2)
    hi0 (_root_.intervalIntegrable_const (c := u / 2)) (by
      intro t ht
      exact (deBruijnSaddleAverage_strictMono.monotone ht.2).trans hhalf)
  have hhigh := intervalIntegral.integral_mono_on (by linarith : deBruijnSaddle u / 2 ≤ deBruijnSaddle u)
    hi1 (_root_.intervalIntegrable_const (c := u)) (by
      intro t ht
      have h := deBruijnSaddleAverage_strictMono.monotone ht.2
      rw [deBruijnSaddle_average hu] at h
      exact h)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlow hhigh
  rw [deBruijnExpIntegral_eq_average_integral, ← intervalIntegral.integral_add_adjacent_intervals hi0 hi1]
  nlinarith

theorem deBruijnSaddleHeight_exponential_bound {u : Real} (hu : 1 < u) (hξ : 4 ≤ deBruijnSaddle u) :
    deBruijnSaddleHeight u ≤ Real.exp (-u * deBruijnSaddle u / 4) := by
  unfold deBruijnSaddleHeight
  apply Real.exp_le_exp.mpr
  linarith [deBruijnExpIntegral_saddle_upper hu hξ]

theorem eventually_deBruijnSaddleHeight_small :
    ∀ᶠ u : Real in atTop, deBruijnSaddleHeight u ≤ Real.exp (-4 * u) := by
  filter_upwards [eventually_gt_atTop (1 : Real), tendsto_deBruijnSaddle.eventually_ge_atTop 16] with u hu hξ
  apply (deBruijnSaddleHeight_exponential_bound hu (by linarith)).trans
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hξ (show 0 ≤ u by linarith)
  nlinarith

theorem deBruijnSaddleCurvature_lower_half {u : Real} (hu : 1 < u) (hξ : 2 ≤ deBruijnSaddle u) :
    u / 2 ≤ deBruijnSaddleCurvature u := by
  have hd : (u - 1) / deBruijnSaddle u ≤ u / 2 := by
    rw [div_le_iff₀ (deBruijnSaddle_pos hu)]
    have h := mul_le_mul_of_nonneg_left hξ (show 0 ≤ u by linarith)
    nlinarith
  rw [deBruijnSaddleCurvature_formula hu]
  linarith

theorem deBruijnSaddle_sqrt_le_parameter {u : Real} (hu : 1 < u) :
    Real.sqrt (deBruijnSaddleCurvature u) ≤ u := by
  have hsq := Real.sq_sqrt (deBruijnSaddleCurvature_pos u).le
  have hC := deBruijnSaddleCurvature_le hu
  nlinarith [Real.sqrt_nonneg (deBruijnSaddleCurvature u)]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijn1951SaddleDisplay -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The literal exponent integral displayed in de Bruijn 1951 (1.6). -/
def deBruijn1951SaddleIntegral (x : Real) : Real :=
  ∫ s in (0 : Real)..x, (s * Real.exp s - Real.exp s + 1) / s

theorem deBruijn1951SaddleIntegral_eq (x : Real) :
    deBruijn1951SaddleIntegral x = Real.exp x - 1 - deBruijn1951ExpIntegral x := by
  calc
    _ = ∫ s in (0 : Real)..x, Real.exp s - deBruijnSaddleAverage s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne (0 : Real)] with s hs _hmem
      rw [deBruijnSaddleAverage_eq_quot hs]
      field_simp <;> ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (Real.continuous_exp.intervalIntegrable 0 x)
        (deBruijnSaddleAverage_continuous.intervalIntegrable 0 x), integral_exp,
        Real.exp_zero, ← deBruijnExpIntegral_eq_average_integral]

theorem deBruijn1951SaddleIntegral_saddle {u : Real} (hu : 1 < u) :
    deBruijn1951SaddleIntegral (deBruijnSaddle u) = u * deBruijnSaddle u - deBruijn1951ExpIntegral (deBruijnSaddle u) := by
  rw [deBruijn1951SaddleIntegral_eq, deBruijnSaddle_equation hu]

theorem deBruijn1951SaddleIntegral_height {u : Real} (hu : 1 < u) :
    Real.exp (-deBruijn1951SaddleIntegral (deBruijnSaddle u)) = deBruijnSaddleHeight u := by
  rw [deBruijn1951SaddleIntegral_saddle hu]
  unfold deBruijnSaddleHeight
  congr 1
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleIntegralTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnSaddleMoment_source_density {s : Real} (hs : s ≠ 0) :
    s * deBruijnSaddleMoment s = (s * Real.exp s - Real.exp s + 1) / s := by
  rw [deBruijnSaddleMoment_eq_quot hs]
  field_simp
  <;> ring

/-- The actual eta=(exp(s)-1)/s substitution, not a substituted phase. -/
theorem deBruijnSaddleIntegral_change_variables {u : Real} (hu : 1 < u) :
    (∫ s in (0 : Real)..(deBruijnSaddle u), s * deBruijnSaddleMoment s) =
      ∫ η in (1 : Real)..u, deBruijnSaddle η := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : Real)) (b := deBruijnSaddle u) (g := deBruijnSaddle)
    deBruijnSaddleAverage_continuous.continuousOn
    (fun s _hs => deBruijnSaddleAverage_hasDerivAt s)
    (fun s _hs => (deBruijnSaddleMoment_pos s).le)
  rw [deBruijnSaddleAverage_zero, deBruijnSaddle_average hu] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (deBruijnSaddle_pos hu).le] at hs
  dsimp only [Function.comp_apply]
  rw [deBruijnSaddle_average_inverse hs.1]

/-- Literal de Bruijn 1951 (1.7), including both source endpoints. -/
theorem deBruijn1951_saddle_integral_formula {u : Real} (hu : 1 < u) :
    (∫ s in (0 : Real)..(deBruijnSaddle u), (s * Real.exp s - Real.exp s + 1) / s) =
      ∫ η in (1 : Real)..u, deBruijnSaddle η := by
  rw [← deBruijnSaddleIntegral_change_variables hu]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (0 : Real)] with s hs _hmem
  exact (deBruijnSaddleMoment_source_density hs).symm

theorem deBruijn1951SaddleIntegral_eq_inverse_integral {u : Real} (hu : 1 < u) :
    deBruijn1951SaddleIntegral (deBruijnSaddle u) = ∫ η in (1 : Real)..u, deBruijnSaddle η :=
  deBruijn1951_saddle_integral_formula hu

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnLogIntegralBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnSaddle_log_integral_bound {A u : Real} (hA : 1 < A) (hu : A ≤ u)
    (hbound : ∀ x ≥ A, |deBruijnSaddle x - deBruijnRhoLogMainDerivative x| ≤ 22 * deBruijnRhoLogErrorDerivative x) :
    |(∫ x in (1 : Real)..u, deBruijnSaddle x) - deBruijnRhoLogMain u| ≤
      22 * deBruijnRhoLogErrorScale u + |(∫ x in (1 : Real)..A, deBruijnSaddle x) - deBruijnRhoLogMain A| +
        22 * |deBruijnRhoLogErrorScale A| := by
  have hset : Set.uIcc A u ⊆ Set.Ioi (1 : Real) := by
    rw [Set.uIcc_of_le hu]
    intro x hx
    exact hA.trans_le hx.1
  have hiD : IntervalIntegrable deBruijnRhoLogMainDerivative volume A u :=
    (deBruijnRhoLogMainDerivative_continuousOn.mono hset).intervalIntegrable
  have hiE : IntervalIntegrable deBruijnRhoLogErrorDerivative volume A u :=
    (deBruijnRhoLogErrorDerivative_continuousOn.mono hset).intervalIntegrable
  have hD := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => deBruijnRhoLogMain_hasDerivAt (hset hx)) hiD
  have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => deBruijnRhoLogErrorScale_hasDerivAt (hset hx)) hiE
  have hn := intervalIntegral.norm_integral_le_of_norm_le (f := fun x => deBruijnSaddle x - deBruijnRhoLogMainDerivative x)
    (g := fun x => 22 * deBruijnRhoLogErrorDerivative x) hu (by
      filter_upwards with x hx
      simpa only [Real.norm_eq_abs] using hbound x hx.1.le) (hiE.const_mul 22)
  rw [intervalIntegral.integral_sub (deBruijnSaddle_intervalIntegrable A u) hiD,
    intervalIntegral.integral_const_mul, hD, hE, Real.norm_eq_abs] at hn
  have hsum := intervalIntegral.integral_add_adjacent_intervals (deBruijnSaddle_intervalIntegrable 1 A)
    (deBruijnSaddle_intervalIntegrable A u)
  have hid : (∫ x in (1 : Real)..u, deBruijnSaddle x) - deBruijnRhoLogMain u =
      ((∫ x in (1 : Real)..A, deBruijnSaddle x) - deBruijnRhoLogMain A) +
      ((∫ x in A..u, deBruijnSaddle x) - (deBruijnRhoLogMain u - deBruijnRhoLogMain A)) := by
    rw [← hsum]
    ring
  rw [hid]
  have ht := abs_add_le ((∫ x in (1 : Real)..A, deBruijnSaddle x) - deBruijnRhoLogMain A)
    ((∫ x in A..u, deBruijnSaddle x) - (deBruijnRhoLogMain u - deBruijnRhoLogMain A))
  linarith [neg_le_abs (deBruijnRhoLogErrorScale A)]

theorem deBruijnSaddle_integral_log_expansion :
    Asymptotics.IsBigO atTop (fun u : Real => (∫ x in (1 : Real)..u, deBruijnSaddle x) - deBruijnRhoLogMain u)
      deBruijnRhoLogErrorScale := by
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp eventually_deBruijnSaddle_primitive_error_bound
  let A := max A₀ 2
  have hA : 1 < A := by dsimp [A]; linarith [le_max_right A₀ (2 : Real)]
  have hbound : ∀ x ≥ A, |deBruijnSaddle x - deBruijnRhoLogMainDerivative x| ≤ 22 * deBruijnRhoLogErrorDerivative x := by
    intro x hx
    exact hA₀ x ((le_max_left A₀ 2).trans hx)
  let D := |(∫ x in (1 : Real)..A, deBruijnSaddle x) - deBruijnRhoLogMain A| + 22 * |deBruijnRhoLogErrorScale A|
  apply Asymptotics.IsBigO.of_bound 23
  filter_upwards [eventually_ge_atTop A, tendsto_deBruijnRhoLogErrorScale.eventually_ge_atTop D,
    tendsto_deBruijnRhoLogErrorScale.eventually_ge_atTop 0] with u hu hD hpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  have h := deBruijnSaddle_log_integral_bound hA hu hbound
  dsimp [D] at hD
  linarith

theorem deBruijn1951SaddleIntegral_log_expansion :
    Asymptotics.IsBigO atTop (fun u : Real => deBruijn1951SaddleIntegral (deBruijnSaddle u) - deBruijnRhoLogMain u)
      deBruijnRhoLogErrorScale := by
  apply deBruijnSaddle_integral_log_expansion.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  rw [deBruijn1951SaddleIntegral_eq_inverse_integral hu]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVerticalPhaseLoss -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnVerticalLossDensity (x y t : Real) : Real := Real.exp (t * x) * (Real.cos (t * y) - 1) / t

theorem deBruijnVerticalLossDensity_eq_re (x y t : Real) :
    (deBruijnComplexPhaseIntegrand ((x : Complex) + (y : Complex) * Complex.I) t -
      deBruijnComplexPhaseIntegrand (x : Complex) t).re = deBruijnVerticalLossDensity x y t := by
  unfold deBruijnComplexPhaseIntegrand deBruijnVerticalLossDensity
  simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.exp_re, Complex.one_re,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    zero_add, mul_one, Real.cos_zero]
  ring

theorem deBruijnVerticalLossDensity_intervalIntegrable (x y : Real) :
    IntervalIntegrable (deBruijnVerticalLossDensity x y) volume 0 1 := by
  have hi := (deBruijnComplexPhaseIntegrand_intervalIntegrable ((x : Complex) + (y : Complex) * Complex.I)).sub
    (deBruijnComplexPhaseIntegrand_intervalIntegrable (x : Complex))
  have hr : IntervalIntegrable (fun t : Real =>
      (deBruijnComplexPhaseIntegrand ((x : Complex) + (y : Complex) * Complex.I) t -
        deBruijnComplexPhaseIntegrand (x : Complex) t).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hi.1, Complex.reCLM.integrable_comp hi.2⟩
  apply hr.congr
  intro t _ht
  exact deBruijnVerticalLossDensity_eq_re x y t

theorem deBruijnSaddlePhase_vertical_loss (u x y : Real) :
    (deBruijnSaddlePhase u ((x : Complex) + (y : Complex) * Complex.I) -
      deBruijnSaddlePhase u (x : Complex)).re = ∫ t in (0 : Real)..1, deBruijnVerticalLossDensity x y t := by
  have h1 := deBruijnComplexPhaseIntegrand_intervalIntegrable ((x : Complex) + (y : Complex) * Complex.I)
  have h0 := deBruijnComplexPhaseIntegrand_intervalIntegrable (x : Complex)
  have hi : IntervalIntegrable (fun t : Real =>
      deBruijnComplexPhaseIntegrand ((x : Complex) + (y : Complex) * Complex.I) t -
        deBruijnComplexPhaseIntegrand (x : Complex) t) volume 0 1 := h1.sub h0
  have hp : (deBruijnSaddlePhase u ((x : Complex) + (y : Complex) * Complex.I) - deBruijnSaddlePhase u (x : Complex)).re =
      (deBruijnComplexExpIntegral ((x : Complex) + (y : Complex) * Complex.I) - deBruijnComplexExpIntegral (x : Complex)).re := by
    unfold deBruijnSaddlePhase
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      neg_zero, sub_zero, add_zero]
    ring
  rw [hp, deBruijnComplexExpIntegral_eq_parametric, deBruijnComplexExpIntegral_eq_parametric,
    ← intervalIntegral.integral_sub h1 h0]
  have hr : (∫ t in (0 : Real)..1,
      deBruijnComplexPhaseIntegrand ((x : Complex) + (y : Complex) * Complex.I) t -
        deBruijnComplexPhaseIntegrand (x : Complex) t).re =
      ∫ t in (0 : Real)..1, (deBruijnComplexPhaseIntegrand ((x : Complex) + (y : Complex) * Complex.I) t -
        deBruijnComplexPhaseIntegrand (x : Complex) t).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  rw [hr]
  apply intervalIntegral.integral_congr
  intro t _ht
  exact deBruijnVerticalLossDensity_eq_re x y t

theorem deBruijnVerticalLossDensity_upper (x : Real) {y t : Real} (hy : |y| ≤ Real.pi) (ht : t ∈ Set.Icc (0 : Real) 1) :
    deBruijnVerticalLossDensity x y t ≤ (-(2 / Real.pi ^ 2) * y ^ 2) * (t * Real.exp (t * x)) := by
  rcases ht.1.eq_or_lt with rfl | htPos
  · simp [deBruijnVerticalLossDensity]
  · have hty : |t * y| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos htPos]
      have h := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg y)
      simp only [one_mul] at h
      exact h.trans hy
    have hc := Real.cos_le_one_sub_mul_cos_sq hty
    have hc' : Real.cos (t * y) - 1 ≤ -(2 / Real.pi ^ 2) * (t * y) ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left hc' (Real.exp_pos (t * x)).le
    unfold deBruijnVerticalLossDensity
    apply (div_le_iff₀ htPos).mpr
    calc
      _ ≤ Real.exp (t * x) * (-(2 / Real.pi ^ 2) * (t * y) ^ 2) := hm
      _ = _ := by ring

theorem deBruijnVerticalLoss_integral_upper (x : Real) {y : Real} (hy : |y| ≤ Real.pi) :
    (∫ t in (0 : Real)..1, deBruijnVerticalLossDensity x y t) ≤
      (-(2 / Real.pi ^ 2) * y ^ 2) * deBruijnSaddleMoment x := by
  have hb := (deBruijnSaddleMoment_intervalIntegrable x).const_mul (-(2 / Real.pi ^ 2) * y ^ 2)
  have hi := intervalIntegral.integral_mono_on (by norm_num : (0 : Real) ≤ 1)
    (deBruijnVerticalLossDensity_intervalIntegrable x y) hb (fun t ht => deBruijnVerticalLossDensity_upper x hy ht)
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi

theorem deBruijnSaddlePhase_vertical_upper (u : Real) {y : Real} (hy : |y| ≤ Real.pi) :
    (deBruijnSaddlePhase u ((deBruijnSaddle u : Complex) + (y : Complex) * Complex.I) -
      deBruijnSaddlePhase u (deBruijnSaddle u : Complex)).re ≤
        (-(2 / Real.pi ^ 2) * y ^ 2) * deBruijnSaddleCurvature u := by
  rw [deBruijnSaddlePhase_vertical_loss]
  exact deBruijnVerticalLoss_integral_upper (deBruijnSaddle u) hy

theorem deBruijnF1_vertical_ratio_bound (u : Real) {y : Real} (hy : |y| ≤ Real.pi) :
    ‖deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) + (y : Complex) * Complex.I) /
      deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)‖ ≤
      Real.exp ((-(2 / Real.pi ^ 2) * y ^ 2) * deBruijnSaddleCurvature u) := by
  rw [deBruijnF1Integrand_eq_saddlePhase, deBruijnF1Integrand_eq_saddlePhase, ← Complex.exp_sub, Complex.norm_exp]
  exact Real.exp_le_exp.mpr (deBruijnSaddlePhase_vertical_upper u hy)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1ScaledDensity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The full shifted vertical segment, after its literal curvature
rescaling. The growing support is not replaced by a fixed cutoff. -/
def deBruijnF1ScaledDensity (u v : Real) : Complex :=
  (Set.Icc (-(Real.pi * Real.sqrt (deBruijnSaddleCurvature u))) (Real.pi * Real.sqrt (deBruijnSaddleCurvature u))).indicator
    (fun v => deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) +
      ((v / Real.sqrt (deBruijnSaddleCurvature u) : Real) : Complex) * Complex.I) /
      deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)) v

theorem deBruijnF1ScaledDensity_measurable (u : Real) : Measurable (deBruijnF1ScaledDensity u) := by
  have hc : Continuous (fun v : Real => deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) +
      ((v / Real.sqrt (deBruijnSaddleCurvature u) : Real) : Complex) * Complex.I) /
      deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)) :=
    ((deBruijnF1Integrand_continuous (u : Complex)).comp
      (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).mul_const Complex.I))).div_const _
  exact hc.measurable.indicator measurableSet_Icc

theorem deBruijnF1ScaledDensity_norm (u v : Real) :
    ‖deBruijnF1ScaledDensity u v‖ ≤ Real.exp (-(2 / Real.pi ^ 2) * v ^ 2) := by
  have hC := deBruijnSaddleCurvature_pos u
  have hs : 0 < Real.sqrt (deBruijnSaddleCurvature u) := Real.sqrt_pos.mpr hC
  by_cases hv : v ∈ Set.Icc (-(Real.pi * Real.sqrt (deBruijnSaddleCurvature u))) (Real.pi * Real.sqrt (deBruijnSaddleCurvature u))
  · rw [deBruijnF1ScaledDensity, Set.indicator_of_mem hv]
    have hθ : |v / Real.sqrt (deBruijnSaddleCurvature u)| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hs]
      exact (div_le_iff₀ hs).mpr (abs_le.mpr hv)
    have h := deBruijnF1_vertical_ratio_bound u hθ
    have hsq : (v / Real.sqrt (deBruijnSaddleCurvature u)) ^ 2 * deBruijnSaddleCurvature u = v ^ 2 := by
      rw [div_pow, Real.sq_sqrt hC.le]
      exact div_mul_cancel₀ _ hC.ne'
    have he : (-(2 / Real.pi ^ 2) * (v / Real.sqrt (deBruijnSaddleCurvature u)) ^ 2) * deBruijnSaddleCurvature u =
        -(2 / Real.pi ^ 2) * v ^ 2 := by rw [mul_assoc, hsq]
    rw [he] at h
    exact h
  · rw [deBruijnF1ScaledDensity, Set.indicator_of_notMem hv, norm_zero]
    exact (Real.exp_pos _).le

theorem deBruijnF1ScaledDensity_integrable (u : Real) : Integrable (deBruijnF1ScaledDensity u) := by
  have hg := integrable_exp_neg_mul_sq (show (0 : Real) < 2 / Real.pi ^ 2 by positivity)
  apply hg.mono' (deBruijnF1ScaledDensity_measurable u).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun v => deBruijnF1ScaledDensity_norm u v)

theorem tendsto_deBruijnF1ScaledDensity (v : Real) :
    Tendsto (fun u : Real => deBruijnF1ScaledDensity u v) atTop (nhds ((Real.exp (-v ^ 2 / 2) : Real) : Complex)) := by
  have hr : Tendsto (fun u : Real => Real.pi * Real.sqrt (deBruijnSaddleCurvature u)) atTop atTop :=
    tendsto_deBruijnSaddle_sqrt_curvature.const_mul_atTop Real.pi_pos
  apply (deBruijnF1_vertical_local_gaussian v).congr'
  filter_upwards [hr.eventually_ge_atTop |v|] with u hu
  have hm : v ∈ Set.Icc (-(Real.pi * Real.sqrt (deBruijnSaddleCurvature u))) (Real.pi * Real.sqrt (deBruijnSaddleCurvature u)) :=
    abs_le.mp hu
  rw [deBruijnF1ScaledDensity, Set.indicator_of_mem hm]

theorem deBruijn_real_gaussian_integral :
    (∫ v : Real, Real.exp (-v ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : Real)
  have he : (fun v : Real => Real.exp (-(1 / 2 : Real) * v ^ 2)) = (fun v : Real => Real.exp (-v ^ 2 / 2)) := by
    funext v
    congr 1
    ring
  rw [he, show Real.pi / (1 / 2 : Real) = 2 * Real.pi by ring] at h
  exact h

theorem tendsto_deBruijnF1ScaledDensity_integral :
    Tendsto (fun u : Real => ∫ v : Real, deBruijnF1ScaledDensity u v) atTop (nhds (Real.sqrt (2 * Real.pi) : Complex)) := by
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun v : Real => Real.exp (-(2 / Real.pi ^ 2) * v ^ 2))
    (Filter.Eventually.of_forall (fun u : Real => (deBruijnF1ScaledDensity_measurable u).aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun u : Real => Filter.Eventually.of_forall (fun v => deBruijnF1ScaledDensity_norm u v)))
    (integrable_exp_neg_mul_sq (show (0 : Real) < 2 / Real.pi ^ 2 by positivity))
    (Filter.Eventually.of_forall (fun v : Real => tendsto_deBruijnF1ScaledDensity v))
  rw [integral_complex_ofReal, deBruijn_real_gaussian_integral] at h
  exact h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1VerticalLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1ScaledDensity_integral_rescale (u : Real) :
    (∫ v : Real, deBruijnF1ScaledDensity u v) = (Real.sqrt (deBruijnSaddleCurvature u) : Complex) *
      ((∫ t in (-Real.pi)..Real.pi, deBruijnF1Integrand (u : Complex)
        ((deBruijnSaddle u : Complex) + (t : Complex) * Complex.I)) /
        deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)) := by
  let s := Real.sqrt (deBruijnSaddleCurvature u)
  let f := fun v : Real => deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) + ((v / s : Real) : Complex) * Complex.I) /
    deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)
  have hs : 0 < s := Real.sqrt_pos.mpr (deBruijnSaddleCurvature_pos u)
  have hR : -(Real.pi * s) ≤ Real.pi * s := by nlinarith [Real.pi_pos]
  have hD : (∫ v : Real, deBruijnF1ScaledDensity u v) = ∫ v in (-(Real.pi * s))..(Real.pi * s), f v := by
    change (∫ v : Real, (Set.Icc (-(Real.pi * s)) (Real.pi * s)).indicator f v) = _
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hR]
  have hscale := intervalIntegral.smul_integral_comp_mul_right (a := -Real.pi) (b := Real.pi) (f := f) s
  simp only [neg_mul] at hscale
  have hfun : (fun t : Real => f (t * s)) = (fun t : Real => deBruijnF1Integrand (u : Complex)
      ((deBruijnSaddle u : Complex) + (t : Complex) * Complex.I) /
      deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)) := by
    funext t
    dsimp [f]
    rw [mul_div_cancel_right₀ _ hs.ne']
  rw [hD, ← hscale, Complex.real_smul, hfun, intervalIntegral.integral_div]

theorem deBruijnF1SaddleVertical_normalized (u : Real) :
    (Real.sqrt (deBruijnSaddleCurvature u) : Complex) * deBruijnF1SaddleVertical u / (deBruijnSaddleHeight u : Complex) =
      Complex.I * ∫ v : Real, deBruijnF1ScaledDensity u v := by
  rw [deBruijnF1ScaledDensity_integral_rescale, deBruijnF1Integrand_saddle_value]
  unfold deBruijnF1SaddleVertical
  rw [intervalIntegral.integral_mul_const]
  ring

/-- The limit of the entire original shifted vertical segment, with its
differential, Jacobian, and amplitude retained. -/
theorem tendsto_deBruijnF1SaddleVertical_normalized :
    Tendsto (fun u : Real => (Real.sqrt (deBruijnSaddleCurvature u) : Complex) * deBruijnF1SaddleVertical u /
      (deBruijnSaddleHeight u : Complex)) atTop (nhds (Complex.I * (Real.sqrt (2 * Real.pi) : Complex))) := by
  have h := tendsto_deBruijnF1ScaledDensity_integral.const_mul Complex.I
  apply h.congr'
  filter_upwards with u
  exact (deBruijnF1SaddleVertical_normalized u).symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1RayTailControl -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1RayPhase_antitoneOn_nonnegative : AntitoneOn deBruijnF1RayPhase (Set.Ici (0 : Real)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : Real)) deBruijnF1RayPhase_continuous.continuousOn
  · intro x _hx
    exact (deBruijnF1RayPhase_hasDerivAt x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(deBruijnF1RayPhase_hasDerivAt x).deriv]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx.le
    · positivity

theorem deBruijnF1_upper_ray_norm_eq (u x : Real) :
    ‖deBruijnF1Integrand (u : Complex) ((x : Complex) + (Real.pi : Complex) * Complex.I)‖ =
      Real.exp (-u * x + deBruijnF1RayPhase x) := by
  unfold deBruijnF1Integrand deBruijnF1RayPhase
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, neg_zero, sub_zero, add_zero]

theorem deBruijnF1_lower_ray_norm_eq (u x : Real) :
    ‖deBruijnF1Integrand (u : Complex) ((x : Complex) - (Real.pi : Complex) * Complex.I)‖ =
      Real.exp (-u * x + deBruijnF1RayPhase x) := by
  have h := deBruijnF1Integrand_conj (u : Complex) ((x : Complex) + (Real.pi : Complex) * Complex.I)
  rw [Complex.conj_ofReal, deBruijnF1_ray_conj] at h
  rw [h, Complex.norm_conj]
  exact deBruijnF1_upper_ray_norm_eq u x

theorem deBruijnF1_upper_ray_decay (u : Real) {r x : Real} (hr : 0 ≤ r) (hrx : r ≤ x) :
    ‖deBruijnF1Integrand (u : Complex) ((x : Complex) + (Real.pi : Complex) * Complex.I)‖ ≤
      ‖deBruijnF1Integrand (u : Complex) ((r : Complex) + (Real.pi : Complex) * Complex.I)‖ * Real.exp (-u * (x - r)) := by
  rw [deBruijnF1_upper_ray_norm_eq, deBruijnF1_upper_ray_norm_eq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := deBruijnF1RayPhase_antitoneOn_nonnegative hr (hr.trans hrx) hrx
  nlinarith

theorem deBruijnF1_lower_ray_decay (u : Real) {r x : Real} (hr : 0 ≤ r) (hrx : r ≤ x) :
    ‖deBruijnF1Integrand (u : Complex) ((x : Complex) - (Real.pi : Complex) * Complex.I)‖ ≤
      ‖deBruijnF1Integrand (u : Complex) ((r : Complex) - (Real.pi : Complex) * Complex.I)‖ * Real.exp (-u * (x - r)) := by
  rw [deBruijnF1_lower_ray_norm_eq, deBruijnF1_lower_ray_norm_eq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := deBruijnF1RayPhase_antitoneOn_nonnegative hr (hr.trans hrx) hrx
  nlinarith

theorem deBruijnF1_upper_saddle_endpoint_bound (u : Real) :
    ‖deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) + (Real.pi : Complex) * Complex.I)‖ ≤ deBruijnSaddleHeight u := by
  have h := deBruijnF1_vertical_ratio_bound u (y := Real.pi) (by rw [abs_of_pos Real.pi_pos])
  have hc : -(2 / Real.pi ^ 2) * Real.pi ^ 2 = (-2 : Real) := by field_simp
  rw [hc] at h
  have he : Real.exp (-2 * deBruijnSaddleCurvature u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [deBruijnSaddleCurvature_pos u])
  have hb := h.trans he
  rw [norm_div, deBruijnF1Integrand_saddle_norm] at hb
  have h' := (div_le_iff₀ (deBruijnSaddleHeight_pos u)).mp hb
  simpa only [one_mul] using h'

theorem deBruijnF1_lower_saddle_endpoint_bound (u : Real) :
    ‖deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) - (Real.pi : Complex) * Complex.I)‖ ≤ deBruijnSaddleHeight u := by
  rw [deBruijnF1_lower_ray_norm_eq, ← deBruijnF1_upper_ray_norm_eq]
  exact deBruijnF1_upper_saddle_endpoint_bound u

theorem deBruijnF1_upper_saddle_tail_pointwise {u x : Real} (hu : 1 < u) (hx : deBruijnSaddle u ≤ x) :
    ‖deBruijnF1Integrand (u : Complex) ((x : Complex) + (Real.pi : Complex) * Complex.I)‖ ≤
      deBruijnSaddleHeight u * Real.exp (-u * (x - deBruijnSaddle u)) :=
  (deBruijnF1_upper_ray_decay u (deBruijnSaddle_pos hu).le hx).trans
    (mul_le_mul_of_nonneg_right (deBruijnF1_upper_saddle_endpoint_bound u) (Real.exp_pos _).le)

theorem deBruijnF1_lower_saddle_tail_pointwise {u x : Real} (hu : 1 < u) (hx : deBruijnSaddle u ≤ x) :
    ‖deBruijnF1Integrand (u : Complex) ((x : Complex) - (Real.pi : Complex) * Complex.I)‖ ≤
      deBruijnSaddleHeight u * Real.exp (-u * (x - deBruijnSaddle u)) :=
  (deBruijnF1_lower_ray_decay u (deBruijnSaddle_pos hu).le hx).trans
    (mul_le_mul_of_nonneg_right (deBruijnF1_lower_saddle_endpoint_bound u) (Real.exp_pos _).le)

end

end Erdos1212Kernel
end
