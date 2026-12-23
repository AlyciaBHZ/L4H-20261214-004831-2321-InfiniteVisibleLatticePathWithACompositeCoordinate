import Erdos1212Kernel.Part043
import Erdos1212Kernel.Part045
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/- Erdos1212Kernel.DeBruijnF1TailLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn_shifted_exponential_integrable {u : Real} (hu : 0 < u) (r : Real) :
    IntegrableOn (fun x : Real => Real.exp (-u * (x - r))) (Set.Ioi r) := by
  have h := (integrableOn_exp_mul_Ioi (a := -u) (by linarith) r).const_mul (Real.exp (u * r))
  apply h.congr
  filter_upwards with x
  rw [← Real.exp_add]
  congr 1
  ring

theorem deBruijn_shifted_exponential_integral {u : Real} (hu : 0 < u) (r : Real) :
    (∫ x in Set.Ioi r, Real.exp (-u * (x - r))) = 1 / u := by
  have hfun : (fun x : Real => Real.exp (-u * (x - r))) =
      (fun x : Real => Real.exp (u * r) * Real.exp (-u * x)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (a := -u) (by linarith) r]
  rw [neg_div_neg_eq, ← mul_div_assoc, ← Real.exp_add]
  simp only [add_neg_cancel, neg_mul, Real.exp_zero]

theorem deBruijnF1SaddleUpper_norm_bound {u : Real} (hu : 1 < u) :
    ‖deBruijnF1SaddleUpper u‖ ≤ deBruijnSaddleHeight u / u := by
  have hi := (deBruijn_shifted_exponential_integrable (show 0 < u by linarith) (deBruijnSaddle u)).const_mul (deBruijnSaddleHeight u)
  have h := MeasureTheory.norm_integral_le_of_norm_le
    (f := fun x : Real => deBruijnF1Integrand (u : Complex) ((x : Complex) + (Real.pi : Complex) * Complex.I)) hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact deBruijnF1_upper_saddle_tail_pointwise hu hx.le)
  rw [MeasureTheory.integral_const_mul, deBruijn_shifted_exponential_integral (show 0 < u by linarith)] at h
  simpa only [div_eq_mul_inv, one_mul] using! h

theorem deBruijnF1SaddleLower_norm_bound {u : Real} (hu : 1 < u) :
    ‖deBruijnF1SaddleLower u‖ ≤ deBruijnSaddleHeight u / u := by
  have hi := (deBruijn_shifted_exponential_integrable (show 0 < u by linarith) (deBruijnSaddle u)).const_mul (deBruijnSaddleHeight u)
  have h := MeasureTheory.norm_integral_le_of_norm_le
    (f := fun x : Real => deBruijnF1Integrand (u : Complex) ((x : Complex) - (Real.pi : Complex) * Complex.I)) hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact deBruijnF1_lower_saddle_tail_pointwise hu hx.le)
  rw [MeasureTheory.integral_const_mul, deBruijn_shifted_exponential_integral (show 0 < u by linarith)] at h
  simpa only [div_eq_mul_inv, one_mul] using! h

theorem deBruijnF1_normalized_tail_norm {u : Real} (hu : 1 < u) (z : Complex)
    (hz : ‖z‖ ≤ deBruijnSaddleHeight u / u) :
    ‖(Real.sqrt (deBruijnSaddleCurvature u) : Complex) * z / (deBruijnSaddleHeight u : Complex)‖ ≤
      1 / Real.sqrt (deBruijnSaddleCurvature u) := by
  have hC := deBruijnSaddleCurvature_pos u
  have hs : 0 < Real.sqrt (deBruijnSaddleCurvature u) := Real.sqrt_pos.mpr hC
  have hH := deBruijnSaddleHeight_pos u
  have hu0 : 0 < u := by linarith
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hH]
  calc
    _ ≤ Real.sqrt (deBruijnSaddleCurvature u) * (deBruijnSaddleHeight u / u) / deBruijnSaddleHeight u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hs.le) hH.le
    _ = Real.sqrt (deBruijnSaddleCurvature u) / u := by field_simp
    _ ≤ 1 / Real.sqrt (deBruijnSaddleCurvature u) := by
      rw [div_le_div_iff₀ hu0 hs]
      nlinarith [Real.sq_sqrt hC.le, deBruijnSaddleCurvature_le hu]

theorem tendsto_deBruijnF1SaddleUpper_normalized :
    Tendsto (fun u : Real => (Real.sqrt (deBruijnSaddleCurvature u) : Complex) * deBruijnF1SaddleUpper u /
      (deBruijnSaddleHeight u : Complex)) atTop (nhds 0) := by
  apply squeeze_zero_norm' (a := fun u : Real => 1 / Real.sqrt (deBruijnSaddleCurvature u)) _ tendsto_deBruijnSaddle_gaussian_width
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  exact deBruijnF1_normalized_tail_norm hu _ (deBruijnF1SaddleUpper_norm_bound hu)

theorem tendsto_deBruijnF1SaddleLower_normalized :
    Tendsto (fun u : Real => (Real.sqrt (deBruijnSaddleCurvature u) : Complex) * deBruijnF1SaddleLower u /
      (deBruijnSaddleHeight u : Complex)) atTop (nhds 0) := by
  apply squeeze_zero_norm' (a := fun u : Real => 1 / Real.sqrt (deBruijnSaddleCurvature u)) _ tendsto_deBruijnSaddle_gaussian_width
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  exact deBruijnF1_normalized_tail_norm hu _ (deBruijnF1SaddleLower_norm_bound hu)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1SaddleNormalized -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnF1GaussianCoefficient : Real := Real.sqrt (2 * Real.pi) / (2 * Real.pi)

theorem deBruijnF1GaussianCoefficient_pos : 0 < deBruijnF1GaussianCoefficient := by
  unfold deBruijnF1GaussianCoefficient
  positivity

theorem tendsto_deBruijnF1Complex_normalized :
    Tendsto (fun u : Real => (Real.sqrt (deBruijnSaddleCurvature u) : Complex) * deBruijnF1Complex (u : Complex) /
      (deBruijnSaddleHeight u : Complex)) atTop (nhds (deBruijnF1GaussianCoefficient : Complex)) := by
  have h := ((tendsto_deBruijnF1SaddleLower_normalized.neg.add tendsto_deBruijnF1SaddleVertical_normalized).add
    tendsto_deBruijnF1SaddleUpper_normalized).const_mul (1 / (2 * (Real.pi : Complex) * Complex.I))
  simp only [neg_zero, zero_add, add_zero] at h
  have hπ : (Real.pi : Complex) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (1 / (2 * (Real.pi : Complex) * Complex.I)) * (Complex.I * (Real.sqrt (2 * Real.pi) : Complex)) =
      (deBruijnF1GaussianCoefficient : Complex) := by
    unfold deBruijnF1GaussianCoefficient
    push_cast
    field_simp [hπ, Complex.I_ne_zero]
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  rw [deBruijnF1_saddle_pieces hu]
  ring

def deBruijnF1Normalized (u : Real) : Real :=
  Real.sqrt (deBruijnSaddleCurvature u) * deBruijnF1 u / deBruijnSaddleHeight u

theorem tendsto_deBruijnF1Normalized :
    Tendsto deBruijnF1Normalized atTop (nhds deBruijnF1GaussianCoefficient) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp tendsto_deBruijnF1Complex_normalized
  simp only [Complex.ofReal_re] at h
  apply h.congr'
  filter_upwards with u
  change (((Real.sqrt (deBruijnSaddleCurvature u) : Complex) * deBruijnF1Complex (u : Complex) /
    (deBruijnSaddleHeight u : Complex)).re) = Real.sqrt (deBruijnSaddleCurvature u) * deBruijnF1 u / deBruijnSaddleHeight u
  rw [← deBruijnF1_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1SaddleEstimate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The full displayed main term in de Bruijn 1951 (2.5), retaining
the actual source curvature rather than substituting u. -/
def deBruijnF1SaddleMain (u : Real) : Real :=
  deBruijnSaddleHeight u / (2 * Real.pi) * Real.sqrt (2 * Real.pi / deBruijnSaddleCurvature u)

theorem deBruijnF1SaddleMain_pos (u : Real) : 0 < deBruijnF1SaddleMain u := by
  have hH := deBruijnSaddleHeight_pos u
  have hC := deBruijnSaddleCurvature_pos u
  unfold deBruijnF1SaddleMain
  positivity

theorem deBruijnF1SaddleMain_eq (u : Real) :
    deBruijnF1SaddleMain u = deBruijnSaddleHeight u / Real.sqrt (deBruijnSaddleCurvature u) * deBruijnF1GaussianCoefficient := by
  unfold deBruijnF1SaddleMain deBruijnF1GaussianCoefficient
  rw [Real.sqrt_div (show 0 ≤ 2 * Real.pi by positivity) (deBruijnSaddleCurvature u)]
  ring

theorem deBruijnF1_saddle_ratio_eq (u : Real) :
    deBruijnF1 u / deBruijnF1SaddleMain u = deBruijnF1Normalized u / deBruijnF1GaussianCoefficient := by
  rw [deBruijnF1SaddleMain_eq]
  unfold deBruijnF1Normalized
  have hs : 0 < Real.sqrt (deBruijnSaddleCurvature u) := Real.sqrt_pos.mpr (deBruijnSaddleCurvature_pos u)
  field_simp [(deBruijnSaddleHeight_pos u).ne', hs.ne', deBruijnF1GaussianCoefficient_pos.ne']
  <;> ring

theorem tendsto_deBruijnF1_saddle_ratio :
    Tendsto (fun u : Real => deBruijnF1 u / deBruijnF1SaddleMain u) atTop (nhds 1) := by
  have h := tendsto_deBruijnF1Normalized.div_const deBruijnF1GaussianCoefficient
  rw [div_self deBruijnF1GaussianCoefficient_pos.ne'] at h
  apply h.congr'
  filter_upwards with u
  exact (deBruijnF1_saddle_ratio_eq u).symm

theorem deBruijnF1_saddle_asymptotic :
    Asymptotics.IsEquivalent atTop deBruijnF1 deBruijnF1SaddleMain :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_deBruijnF1_saddle_ratio

/-- Literal real display of (2.5) for the source contour function. -/
theorem deBruijn1951_F1_saddle_formula :
    Tendsto (fun u : Real => deBruijnF1 u /
      (Real.exp (-u * deBruijnSaddle u + deBruijn1951ExpIntegral (deBruijnSaddle u)) / (2 * Real.pi) *
        Real.sqrt (2 * Real.pi / deBruijnSaddleCurvature u))) atTop (nhds 1) :=
  tendsto_deBruijnF1_saddle_ratio

end

end Erdos1212Kernel
end
