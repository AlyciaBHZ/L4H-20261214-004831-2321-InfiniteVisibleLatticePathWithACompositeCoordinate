import Erdos1212Kernel.Part040
import Erdos1212Kernel.Part042
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- Erdos1212Kernel.DeBruijnSaddleRemainderBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnExpThirdRemainder (w : Complex) : Complex := Complex.exp w - 1 - w - w ^ 2 / 2

def deBruijnPhaseThirdRemainder (x : Real) (h : Complex) (t : Real) : Complex :=
  Complex.exp ((t : Complex) * (x : Complex)) * deBruijnExpThirdRemainder ((t : Complex) * h) / (t : Complex)

theorem deBruijnExpThirdRemainder_norm (w : Complex) :
    ‖deBruijnExpThirdRemainder w‖ ≤ ‖w‖ ^ 3 * Real.exp ‖w‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
  have he : Complex.exp w - (∑ k ∈ Finset.range 3, w ^ k / (k.factorial : Complex)) = deBruijnExpThirdRemainder w := by
    norm_num [Finset.sum_range_succ, deBruijnExpThirdRemainder] <;> ring
  rw [he] at h
  exact h

theorem deBruijnPhaseThirdRemainder_norm {x t : Real} (h : Complex) (ht : t ∈ Set.Icc (0 : Real) 1) :
    ‖deBruijnPhaseThirdRemainder x h t‖ ≤ (‖h‖ ^ 3 * Real.exp ‖h‖) * (t ^ 2 * Real.exp (t * x)) := by
  rcases ht.1.eq_or_lt with rfl | htPos
  · simp [deBruijnPhaseThirdRemainder, deBruijnExpThirdRemainder]
  · have htN : ‖(t : Complex)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos htPos]
    have heN : ‖Complex.exp ((t : Complex) * (x : Complex))‖ = Real.exp (t * x) := by
      rw [← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re]
    have he : Real.exp (t * ‖h‖) ≤ Real.exp ‖h‖ := by
      apply Real.exp_le_exp.mpr
      nlinarith [norm_nonneg h, ht.2]
    have hR := deBruijnExpThirdRemainder_norm ((t : Complex) * h)
    rw [norm_mul, htN] at hR
    have hR' := hR.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (t * ‖h‖) ^ 3))
    have hm := mul_le_mul_of_nonneg_left hR' (Real.exp_pos (t * x)).le
    calc
      _ = Real.exp (t * x) * ‖deBruijnExpThirdRemainder ((t : Complex) * h)‖ / t := by
        rw [deBruijnPhaseThirdRemainder, norm_div, norm_mul, heN, htN]
      _ ≤ Real.exp (t * x) * ((t * ‖h‖) ^ 3 * Real.exp ‖h‖) / t := div_le_div_of_nonneg_right hm htPos.le
      _ = _ := by field_simp

theorem deBruijnPhaseThirdRemainder_point_identity (x : Real) (h : Complex) {t : Real} (ht : t ≠ 0) :
    deBruijnComplexPhaseIntegrand ((x : Complex) + h) t - deBruijnComplexPhaseIntegrand (x : Complex) t -
      h * Complex.exp ((t : Complex) * (x : Complex)) -
      (h ^ 2 / 2) * ((t : Complex) * Complex.exp ((t : Complex) * (x : Complex))) =
        deBruijnPhaseThirdRemainder x h t := by
  have htC : (t : Complex) ≠ 0 := by exact_mod_cast ht
  have he : Complex.exp ((t : Complex) * ((x : Complex) + h)) =
      Complex.exp ((t : Complex) * (x : Complex)) * Complex.exp ((t : Complex) * h) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold deBruijnComplexPhaseIntegrand deBruijnPhaseThirdRemainder deBruijnExpThirdRemainder
  rw [he]
  field_simp
  <;> ring

theorem deBruijnSaddle_second_moment_nonneg (x : Real) :
    0 ≤ ∫ t in (0 : Real)..1, t ^ 2 * Real.exp (t * x) := by
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : Real) ≤ 1)
  intro t _ht
  positivity

theorem deBruijnSaddle_second_moment_le (x : Real) :
    (∫ t in (0 : Real)..1, t ^ 2 * Real.exp (t * x)) ≤ deBruijnSaddleMoment x := by
  have hi : IntervalIntegrable (fun t : Real => t ^ 2 * Real.exp (t * x)) volume 0 1 :=
    ((continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_id.mul_const x))).intervalIntegrable 0 1
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : Real) ≤ 1) hi (deBruijnSaddleMoment_intervalIntegrable x)
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [ht.1, ht.2]

theorem deBruijnPhaseThirdRemainder_integral_norm (x : Real) (h : Complex) :
    ‖∫ t in (0 : Real)..1, deBruijnPhaseThirdRemainder x h t‖ ≤
      (‖h‖ ^ 3 * Real.exp ‖h‖) * deBruijnSaddleMoment x := by
  have hb : IntervalIntegrable (fun t : Real => (‖h‖ ^ 3 * Real.exp ‖h‖) * (t ^ 2 * Real.exp (t * x))) volume 0 1 :=
    (((continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_id.mul_const x))).const_mul _).intervalIntegrable 0 1
  have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le (f := deBruijnPhaseThirdRemainder x h) (by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : Real) ≤ 1)] at ht
    exact deBruijnPhaseThirdRemainder_norm h ⟨ht.1.le, ht.2⟩) hb
  rw [intervalIntegral.integral_const_mul] at hnorm
  have hk : 0 ≤ ‖h‖ ^ 3 * Real.exp ‖h‖ := by positivity
  rw [abs_of_nonneg (mul_nonneg hk (deBruijnSaddle_second_moment_nonneg x))] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left (deBruijnSaddle_second_moment_le x) hk)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleGeometry -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The exact psi in the source's saddle-point calculation. -/
def deBruijnSaddlePhase (u : Real) (z : Complex) : Complex := -(u : Complex) * z + deBruijnComplexExpIntegral z

def deBruijnSaddleCurvature (u : Real) : Real := deBruijnSaddleMoment (deBruijnSaddle u)

theorem deBruijnF1Integrand_eq_saddlePhase (u : Real) (z : Complex) :
    deBruijnF1Integrand (u : Complex) z = Complex.exp (deBruijnSaddlePhase u z) := rfl

theorem deBruijnSaddlePhase_ofReal (u x : Real) :
    deBruijnSaddlePhase u (x : Complex) = ((-u * x + deBruijn1951ExpIntegral x : Real) : Complex) := by
  unfold deBruijnSaddlePhase
  rw [deBruijnComplexExpIntegral_ofReal]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]

theorem deBruijnSaddlePhase_hasDerivAt (u : Real) (z : Complex) :
    HasDerivAt (deBruijnSaddlePhase u) (-(u : Complex) + deBruijnComplexExpAverage z) z := by
  have h := ((hasDerivAt_id z).const_mul (-(u : Complex))).add (deBruijnComplexExpIntegral_hasDerivAt z)
  simpa only [mul_one] using! h

theorem deBruijnSaddlePhase_deriv (u : Real) (z : Complex) :
    deriv (deBruijnSaddlePhase u) z = -(u : Complex) + deBruijnComplexExpAverage z :=
  (deBruijnSaddlePhase_hasDerivAt u z).deriv

theorem deBruijnSaddlePhase_critical {u : Real} (hu : 1 < u) :
    HasDerivAt (deBruijnSaddlePhase u) 0 (deBruijnSaddle u : Complex) := by
  have h := deBruijnSaddlePhase_hasDerivAt u (deBruijnSaddle u : Complex)
  rw [← deBruijnSaddleAverage_ofReal, deBruijnSaddle_average hu] at h
  simpa only [neg_add_cancel] using h

theorem deBruijnSaddlePhase_second_hasDerivAt (u : Real) (z : Complex) :
    HasDerivAt (deriv (deBruijnSaddlePhase u)) (deBruijnComplexSaddleMoment z) z := by
  have h := (deBruijnComplexExpAverage_hasDerivAt z).const_add (-(u : Complex))
  apply h.congr_of_eventuallyEq
  filter_upwards with w
  exact deBruijnSaddlePhase_deriv u w

theorem deBruijnSaddlePhase_second_at_saddle (u : Real) :
    deriv (deriv (deBruijnSaddlePhase u)) (deBruijnSaddle u : Complex) = (deBruijnSaddleCurvature u : Complex) := by
  rw [(deBruijnSaddlePhase_second_hasDerivAt u (deBruijnSaddle u : Complex)).deriv,
    ← deBruijnSaddleMoment_ofReal]
  rfl

theorem deBruijnSaddleCurvature_pos (u : Real) : 0 < deBruijnSaddleCurvature u := deBruijnSaddleMoment_pos _

theorem deBruijnSaddleCurvature_le {u : Real} (hu : 1 < u) : deBruijnSaddleCurvature u ≤ u := by
  have h := deBruijnSaddleMoment_le_average (deBruijnSaddle u)
  rw [deBruijnSaddle_average hu] at h
  exact h

/-- The exact displayed identity (2.6) for the actual second derivative. -/
theorem deBruijnSaddleCurvature_formula {u : Real} (hu : 1 < u) :
    deBruijnSaddleCurvature u = u - (u - 1) / deBruijnSaddle u := by
  unfold deBruijnSaddleCurvature
  rw [deBruijnSaddleMoment_eq_quot (deBruijnSaddle_pos hu).ne']
  have he : Real.exp (deBruijnSaddle u) = 1 + u * deBruijnSaddle u := by linarith [deBruijnSaddle_equation hu]
  rw [he]
  field_simp [(deBruijnSaddle_pos hu).ne']
  <;> ring

theorem deBruijnSaddleCurvature_ratio {u : Real} (hu : 1 < u) :
    deBruijnSaddleCurvature u / u = 1 - (1 - 1 / u) / deBruijnSaddle u := by
  rw [deBruijnSaddleCurvature_formula hu]
  field_simp [(deBruijnSaddle_pos hu).ne', show u ≠ 0 by linarith]
  <;> ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleTaylor -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnComplexTaylorDifference (x : Real) (h : Complex) (t : Real) : Complex :=
  deBruijnComplexPhaseIntegrand ((x : Complex) + h) t - deBruijnComplexPhaseIntegrand (x : Complex) t -
    h * Complex.exp ((t : Complex) * (x : Complex)) -
    (h ^ 2 / 2) * ((t : Complex) * Complex.exp ((t : Complex) * (x : Complex)))

theorem deBruijnComplexTaylorDifference_intervalIntegrable (x : Real) (h : Complex) :
    IntervalIntegrable (deBruijnComplexTaylorDifference x h) volume 0 1 := by
  have hc : Continuous (fun t : Real => Complex.exp ((t : Complex) * (x : Complex))) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const (x : Complex))
  have hiExp : IntervalIntegrable (fun t : Real => Complex.exp ((t : Complex) * (x : Complex))) volume 0 1 := hc.intervalIntegrable 0 1
  have hiMom : IntervalIntegrable (fun t : Real => (t : Complex) * Complex.exp ((t : Complex) * (x : Complex))) volume 0 1 :=
    (Complex.continuous_ofReal.mul hc).intervalIntegrable 0 1
  exact (((deBruijnComplexPhaseIntegrand_intervalIntegrable ((x : Complex) + h)).sub
    (deBruijnComplexPhaseIntegrand_intervalIntegrable (x : Complex))).sub (hiExp.const_mul h)).sub (hiMom.const_mul (h ^ 2 / 2))

theorem deBruijnPhaseThirdRemainder_intervalIntegrable (x : Real) (h : Complex) :
    IntervalIntegrable (deBruijnPhaseThirdRemainder x h) volume 0 1 := by
  have hi := (deBruijnComplexTaylorDifference_intervalIntegrable x h).1
  have hR : IntegrableOn (deBruijnPhaseThirdRemainder x h) (Set.Ioc (0 : Real) 1) := by
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact deBruijnPhaseThirdRemainder_point_identity x h ht.1.ne'
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : Real) ≤ 1)).mpr hR

theorem deBruijnComplexExpIntegral_taylor_integral (x : Real) (h : Complex) :
    deBruijnComplexExpIntegral ((x : Complex) + h) - deBruijnComplexExpIntegral (x : Complex) -
      h * deBruijnComplexExpAverage (x : Complex) - (h ^ 2 / 2) * deBruijnComplexSaddleMoment (x : Complex) =
        ∫ t in (0 : Real)..1, deBruijnPhaseThirdRemainder x h t := by
  have hc : Continuous (fun t : Real => Complex.exp ((t : Complex) * (x : Complex))) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const (x : Complex))
  have hiE : IntervalIntegrable (fun t : Real => Complex.exp ((t : Complex) * (x : Complex))) volume 0 1 :=
    hc.intervalIntegrable 0 1
  have hiM : IntervalIntegrable (fun t : Real => (t : Complex) * Complex.exp ((t : Complex) * (x : Complex))) volume 0 1 :=
    (Complex.continuous_ofReal.mul hc).intervalIntegrable 0 1
  have hi1 := deBruijnComplexPhaseIntegrand_intervalIntegrable ((x : Complex) + h)
  have hi0 := deBruijnComplexPhaseIntegrand_intervalIntegrable (x : Complex)
  have hp1 : IntervalIntegrable (fun t : Real => deBruijnComplexPhaseIntegrand ((x : Complex) + h) t -
      deBruijnComplexPhaseIntegrand (x : Complex) t) volume 0 1 := hi1.sub hi0
  have hp2 : IntervalIntegrable (fun t : Real => deBruijnComplexPhaseIntegrand ((x : Complex) + h) t -
      deBruijnComplexPhaseIntegrand (x : Complex) t - h * Complex.exp ((t : Complex) * (x : Complex))) volume 0 1 := hp1.sub (hiE.const_mul h)
  calc
    _ = ∫ t in (0 : Real)..1, deBruijnComplexTaylorDifference x h t := by
      unfold deBruijnComplexTaylorDifference
      rw [intervalIntegral.integral_sub hp2 (hiM.const_mul (h ^ 2 / 2)),
        intervalIntegral.integral_sub hp1 (hiE.const_mul h), intervalIntegral.integral_sub hi1 hi0,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ← deBruijnComplexExpIntegral_eq_parametric, ← deBruijnComplexExpIntegral_eq_parametric]
      rfl
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : Real) ≤ 1)] at ht
      exact deBruijnPhaseThirdRemainder_point_identity x h ht.1.ne'

theorem deBruijnComplexExpIntegral_taylor_bound (x : Real) (h : Complex) :
    ‖deBruijnComplexExpIntegral ((x : Complex) + h) - deBruijnComplexExpIntegral (x : Complex) -
      h * deBruijnComplexExpAverage (x : Complex) - (h ^ 2 / 2) * deBruijnComplexSaddleMoment (x : Complex)‖ ≤
      (‖h‖ ^ 3 * Real.exp ‖h‖) * deBruijnSaddleMoment x := by
  rw [deBruijnComplexExpIntegral_taylor_integral]
  exact deBruijnPhaseThirdRemainder_integral_norm x h

/-- The Taylor bound is for the original psi at its actual saddle;
its linear term vanishes by the proved saddle equation. -/
theorem deBruijnSaddlePhase_taylor_bound {u : Real} (hu : 1 < u) (h : Complex) :
    ‖deBruijnSaddlePhase u ((deBruijnSaddle u : Complex) + h) - deBruijnSaddlePhase u (deBruijnSaddle u : Complex) -
      (h ^ 2 / 2) * (deBruijnSaddleCurvature u : Complex)‖ ≤
      (‖h‖ ^ 3 * Real.exp ‖h‖) * deBruijnSaddleCurvature u := by
  have hA : deBruijnComplexExpAverage (deBruijnSaddle u : Complex) = (u : Complex) := by
    rw [← deBruijnSaddleAverage_ofReal, deBruijnSaddle_average hu]
  have hM : deBruijnComplexSaddleMoment (deBruijnSaddle u : Complex) = (deBruijnSaddleCurvature u : Complex) := by
    rw [← deBruijnSaddleMoment_ofReal]
    rfl
  have ht := deBruijnComplexExpIntegral_taylor_bound (deBruijnSaddle u) h
  rw [hA, hM] at ht
  have he : deBruijnSaddlePhase u ((deBruijnSaddle u : Complex) + h) - deBruijnSaddlePhase u (deBruijnSaddle u : Complex) -
      (h ^ 2 / 2) * (deBruijnSaddleCurvature u : Complex) =
      deBruijnComplexExpIntegral ((deBruijnSaddle u : Complex) + h) - deBruijnComplexExpIntegral (deBruijnSaddle u : Complex) -
        h * (u : Complex) - (h ^ 2 / 2) * (deBruijnSaddleCurvature u : Complex) := by
    unfold deBruijnSaddlePhase
    ring
  rw [he]
  exact ht

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleScale -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem tendsto_deBruijnSaddleCurvature_ratio :
    Tendsto (fun u : Real => deBruijnSaddleCurvature u / u) atTop (nhds 1) := by
  have hi : Tendsto (fun u : Real => 1 / u) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ha : Tendsto (fun u : Real => 1 - 1 / u) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : Real))).sub hi
  have hb := ha.div_atTop tendsto_deBruijnSaddle
  have h := (tendsto_const_nhds (x := (1 : Real))).sub hb
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  exact (deBruijnSaddleCurvature_ratio hu).symm

theorem tendsto_deBruijnSaddleCurvature : Tendsto deBruijnSaddleCurvature atTop atTop := by
  have hhalf := tendsto_deBruijnSaddleCurvature_ratio.eventually (Ioi_mem_nhds (show (1 / 2 : Real) < 1 by norm_num))
  apply tendsto_atTop_mono' atTop _
    ((tendsto_id : Tendsto (fun u : Real => u) atTop atTop).const_mul_atTop (show (0 : Real) < 1 / 2 by norm_num))
  filter_upwards [hhalf, eventually_gt_atTop (1 : Real)] with u hh hu
  have h := (lt_div_iff₀ (show 0 < u by linarith)).mp hh
  exact h.le

theorem tendsto_deBruijnSaddleCurvature_inverse_ratio :
    Tendsto (fun u : Real => u / deBruijnSaddleCurvature u) atTop (nhds 1) := by
  have h := tendsto_deBruijnSaddleCurvature_ratio.inv₀ (by norm_num : (1 : Real) ≠ 0)
  simpa only [inv_div, inv_one] using h

theorem tendsto_deBruijnSaddle_inverse :
    Tendsto (fun u : Real => 1 / deBruijnSaddle u) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_deBruijnSaddle

theorem tendsto_deBruijnSaddleCurvature_inverse :
    Tendsto (fun u : Real => 1 / deBruijnSaddleCurvature u) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_deBruijnSaddleCurvature

theorem tendsto_deBruijnSaddle_sqrt_curvature :
    Tendsto (fun u : Real => Real.sqrt (deBruijnSaddleCurvature u)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_deBruijnSaddleCurvature

theorem tendsto_deBruijnSaddle_gaussian_width :
    Tendsto (fun u : Real => 1 / Real.sqrt (deBruijnSaddleCurvature u)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_deBruijnSaddle_sqrt_curvature

theorem tendsto_deBruijnSaddle_normalization_factor :
    Tendsto (fun u : Real => Real.exp (deBruijnSaddle u) /
      (deBruijnSaddle u * deBruijnSaddleCurvature u)) atTop (nhds 1) := by
  have h := tendsto_deBruijnSaddleCurvature_inverse_ratio.add
    (tendsto_deBruijnSaddle_inverse.mul tendsto_deBruijnSaddleCurvature_inverse)
  simp only [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  have he : Real.exp (deBruijnSaddle u) = 1 + u * deBruijnSaddle u := by linarith [deBruijnSaddle_equation hu]
  rw [he]
  field_simp [(deBruijnSaddle_pos hu).ne', (deBruijnSaddleCurvature_pos u).ne']
  <;> ring

theorem tendsto_deBruijnSaddle_shifted_factor :
    Tendsto (fun u : Real => u / (deBruijnSaddle u * deBruijnSaddleCurvature u)) atTop (nhds 0) := by
  have h := tendsto_deBruijnSaddleCurvature_inverse_ratio.mul tendsto_deBruijnSaddle_inverse
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  field_simp [(deBruijnSaddle_pos hu).ne', (deBruijnSaddleCurvature_pos u).ne']

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleLocalGaussian -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnSaddleScaledPhase (u : Real) (w : Complex) : Complex :=
  deBruijnSaddlePhase u ((deBruijnSaddle u : Complex) + w / (Real.sqrt (deBruijnSaddleCurvature u) : Complex)) -
    deBruijnSaddlePhase u (deBruijnSaddle u : Complex)

theorem deBruijnSaddleScaledPhase_error_bound {u : Real} (hu : 1 < u) (w : Complex) :
    ‖deBruijnSaddleScaledPhase u w - w ^ 2 / 2‖ ≤
      ‖w‖ ^ 3 * Real.exp (‖w‖ / Real.sqrt (deBruijnSaddleCurvature u)) / Real.sqrt (deBruijnSaddleCurvature u) := by
  let s := Real.sqrt (deBruijnSaddleCurvature u)
  have hs : 0 < s := Real.sqrt_pos.mpr (deBruijnSaddleCurvature_pos u)
  have hsq : s ^ 2 = deBruijnSaddleCurvature u := Real.sq_sqrt (deBruijnSaddleCurvature_pos u).le
  have hsC : (s : Complex) ≠ 0 := by exact_mod_cast hs.ne'
  have hsqC : (s : Complex) ^ 2 = (deBruijnSaddleCurvature u : Complex) := by exact_mod_cast hsq
  have hquad : ((w / (s : Complex)) ^ 2 / 2) * (deBruijnSaddleCurvature u : Complex) = w ^ 2 / 2 := by
    rw [← hsqC]
    field_simp
    <;> ring
  have hn : ‖w / (s : Complex)‖ = ‖w‖ / s := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hb : (‖w‖ / s) ^ 3 * Real.exp (‖w‖ / s) * deBruijnSaddleCurvature u =
      ‖w‖ ^ 3 * Real.exp (‖w‖ / s) / s := by
    rw [← hsq]
    field_simp
    <;> ring
  have h := deBruijnSaddlePhase_taylor_bound hu (w / (s : Complex))
  rw [hquad, hn, hb] at h
  exact h

theorem tendsto_deBruijnSaddleScaledPhase_error (w : Complex) :
    Tendsto (fun u : Real => deBruijnSaddleScaledPhase u w - w ^ 2 / 2) atTop (nhds 0) := by
  have h1 : Tendsto (fun u : Real => ‖w‖ / Real.sqrt (deBruijnSaddleCurvature u)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_deBruijnSaddle_sqrt_curvature
  have h3 : Tendsto (fun u : Real => ‖w‖ ^ 3 / Real.sqrt (deBruijnSaddleCurvature u)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_deBruijnSaddle_sqrt_curvature
  have he : Tendsto (fun u : Real => Real.exp (‖w‖ / Real.sqrt (deBruijnSaddleCurvature u))) atTop (nhds 1) := by
    simpa only [Real.exp_zero] using! (Real.continuous_exp.tendsto (0 : Real)).comp h1
  have hb : Tendsto (fun u : Real => ‖w‖ ^ 3 * Real.exp (‖w‖ / Real.sqrt (deBruijnSaddleCurvature u)) /
      Real.sqrt (deBruijnSaddleCurvature u)) atTop (nhds 0) := by
    simpa only [div_mul_eq_mul_div, zero_mul] using h3.mul he
  apply squeeze_zero_norm' (a := fun u : Real => ‖w‖ ^ 3 * Real.exp (‖w‖ / Real.sqrt (deBruijnSaddleCurvature u)) /
    Real.sqrt (deBruijnSaddleCurvature u)) _ hb
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  exact deBruijnSaddleScaledPhase_error_bound hu w

theorem tendsto_deBruijnSaddleScaledPhase (w : Complex) :
    Tendsto (fun u : Real => deBruijnSaddleScaledPhase u w) atTop (nhds (w ^ 2 / 2)) := by
  have h := (tendsto_deBruijnSaddleScaledPhase_error w).add_const (w ^ 2 / 2)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards with u
  ring

theorem deBruijnF1_scaled_integrand_identity (u : Real) (w : Complex) :
    deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) + w / (Real.sqrt (deBruijnSaddleCurvature u) : Complex)) /
      deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex) = Complex.exp (deBruijnSaddleScaledPhase u w) := by
  rw [deBruijnF1Integrand_eq_saddlePhase, deBruijnF1Integrand_eq_saddlePhase, ← Complex.exp_sub]
  rfl

theorem tendsto_deBruijnF1_scaled_integrand (w : Complex) :
    Tendsto (fun u : Real =>
      deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) + w / (Real.sqrt (deBruijnSaddleCurvature u) : Complex)) /
        deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)) atTop (nhds (Complex.exp (w ^ 2 / 2))) := by
  have h := Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_deBruijnSaddleScaledPhase w)
  apply h.congr'
  filter_upwards with u
  exact (deBruijnF1_scaled_integrand_identity u w).symm

theorem deBruijnSaddle_vertical_coordinate (u v : Real) :
    (((v / Real.sqrt (deBruijnSaddleCurvature u) : Real) : Complex) * Complex.I) =
      ((v : Complex) * Complex.I) / (Real.sqrt (deBruijnSaddleCurvature u) : Complex) := by
  rw [Complex.ofReal_div, div_mul_eq_mul_div]

/-- Pointwise Gaussian limit for the actual F1 integrand along the
vertical line through the source saddle, at its proved curvature scale. -/
theorem deBruijnF1_vertical_local_gaussian (v : Real) :
    Tendsto (fun u : Real =>
      deBruijnF1Integrand (u : Complex) ((deBruijnSaddle u : Complex) +
        ((v / Real.sqrt (deBruijnSaddleCurvature u) : Real) : Complex) * Complex.I) /
      deBruijnF1Integrand (u : Complex) (deBruijnSaddle u : Complex)) atTop
        (nhds ((Real.exp (-v ^ 2 / 2) : Real) : Complex)) := by
  have h := tendsto_deBruijnF1_scaled_integrand ((v : Complex) * Complex.I)
  have he : Complex.exp (((v : Complex) * Complex.I) ^ 2 / 2) = ((Real.exp (-v ^ 2 / 2) : Real) : Complex) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards with u
  rw [deBruijnSaddle_vertical_coordinate]

end

end Erdos1212Kernel
end
