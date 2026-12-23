import Erdos1212Kernel.Part040
import Erdos1212Kernel.Part044
import Mathlib.MeasureTheory.Integral.Prod

/- Erdos1212Kernel.DeBruijnF1ProductIntegrability -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1_upper_shift_product_integrable (u : Complex) :
    Integrable (fun p : Real × Real => deBruijnF1Integrand (u - (p.1 : Complex))
      ((p.2 : Complex) + (Real.pi : Complex) * Complex.I))
      ((volume.restrict (Set.Ioc (0 : Real) 1)).prod (volume.restrict (Set.Ioi (0 : Real)))) := by
  have hg : IntegrableOn (fun x : Real => Real.exp (-(1 / 16 : Real) * x ^ 2)) (Set.Ioi (0 : Real)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : Real) < 1 / 16)).integrableOn
  have hm : Integrable (fun p : Real × Real => deBruijnF1RayAmplitude (‖u‖ + 1) * Real.exp (-(1 / 16 : Real) * p.2 ^ 2))
      ((volume.restrict (Set.Ioc (0 : Real) 1)).prod (volume.restrict (Set.Ioi (0 : Real)))) :=
    (hg.const_mul _).comp_snd _
  apply hm.mono'
  · exact (deBruijnF1_shift_joint_continuous u (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    exact deBruijnF1Integrand_upper_ray_bound hp.2.le (deBruijnF1_shift_parameter_norm u ⟨hp.1.1.le, hp.1.2⟩)

theorem deBruijnF1_lower_shift_product_integrable (u : Complex) :
    Integrable (fun p : Real × Real => deBruijnF1Integrand (u - (p.1 : Complex))
      ((p.2 : Complex) - (Real.pi : Complex) * Complex.I))
      ((volume.restrict (Set.Ioc (0 : Real) 1)).prod (volume.restrict (Set.Ioi (0 : Real)))) := by
  have hg : IntegrableOn (fun x : Real => Real.exp (-(1 / 16 : Real) * x ^ 2)) (Set.Ioi (0 : Real)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : Real) < 1 / 16)).integrableOn
  have hm : Integrable (fun p : Real × Real => deBruijnF1RayAmplitude (‖u‖ + 1) * Real.exp (-(1 / 16 : Real) * p.2 ^ 2))
      ((volume.restrict (Set.Ioc (0 : Real) 1)).prod (volume.restrict (Set.Ioi (0 : Real)))) :=
    (hg.const_mul _).comp_snd _
  apply hm.mono'
  · exact (deBruijnF1_shift_joint_continuous u (Complex.continuous_ofReal.sub continuous_const)).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    exact deBruijnF1Integrand_lower_ray_bound hp.2.le (deBruijnF1_shift_parameter_norm u ⟨hp.1.1.le, hp.1.2⟩)

theorem deBruijnF1_vertical_shift_product_integrable (u : Complex) :
    Integrable (fun p : Real × Real => deBruijnF1Integrand (u - (p.1 : Complex)) ((p.2 : Complex) * Complex.I) * Complex.I)
      ((volume.restrict (Set.Ioc (0 : Real) 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
  let B := Real.exp ((‖u‖ + 1) * Real.pi + Real.pi * Real.exp Real.pi)
  have hB : IntegrableOn (fun _x : Real => B) (Set.Ioc (-Real.pi) Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)).mp _root_.intervalIntegrable_const
  have hm : Integrable (fun _p : Real × Real => B)
      ((volume.restrict (Set.Ioc (0 : Real) 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := hB.comp_snd _
  apply hm.mono'
  · exact ((deBruijnF1_shift_joint_continuous u (Complex.continuous_ofReal.mul_const Complex.I)).mul_const Complex.I).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hz : ‖(p.2 : Complex) * Complex.I‖ ≤ Real.pi := by
      simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr ⟨hp.2.1.le, hp.2.2⟩
    have h := deBruijnF1Integrand_norm_on_balls (deBruijnF1_shift_parameter_norm u ⟨hp.1.1.le, hp.1.2⟩) hz
    simpa only [norm_mul, Complex.norm_I, mul_one] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1Fubini -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1UpperIntegral_shift_average (u : Complex) :
    (∫ t in (0 : Real)..1, deBruijnF1UpperIntegral (u - (t : Complex))) =
      ∫ x in Set.Ioi (0 : Real), deBruijnF1ShiftAverage u ((x : Complex) + (Real.pi : Complex) * Complex.I) := by
  have hi : Integrable (Function.uncurry (fun t x : Real => deBruijnF1Integrand (u - (t : Complex))
      ((x : Complex) + (Real.pi : Complex) * Complex.I)))
      ((volume.restrict (Set.uIoc (0 : Real) 1)).prod (volume.restrict (Set.Ioi (0 : Real)))) := by
    simpa only [Set.uIoc_of_le (by norm_num : (0 : Real) ≤ 1)] using! deBruijnF1_upper_shift_product_integrable u
  unfold deBruijnF1UpperIntegral
  rw [intervalIntegral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _hx
  exact (deBruijnF1ShiftAverage_eq_integral u _).symm

theorem deBruijnF1LowerIntegral_shift_average (u : Complex) :
    (∫ t in (0 : Real)..1, deBruijnF1LowerIntegral (u - (t : Complex))) =
      ∫ x in Set.Ioi (0 : Real), deBruijnF1ShiftAverage u ((x : Complex) - (Real.pi : Complex) * Complex.I) := by
  have hi : Integrable (Function.uncurry (fun t x : Real => deBruijnF1Integrand (u - (t : Complex))
      ((x : Complex) - (Real.pi : Complex) * Complex.I)))
      ((volume.restrict (Set.uIoc (0 : Real) 1)).prod (volume.restrict (Set.Ioi (0 : Real)))) := by
    simpa only [Set.uIoc_of_le (by norm_num : (0 : Real) ≤ 1)] using! deBruijnF1_lower_shift_product_integrable u
  unfold deBruijnF1LowerIntegral
  rw [intervalIntegral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _hx
  exact (deBruijnF1ShiftAverage_eq_integral u _).symm

theorem deBruijnF1VerticalIntegral_shift_average (u : Complex) :
    (∫ t in (0 : Real)..1, deBruijnF1VerticalIntegral (u - (t : Complex))) =
      ∫ x in (-Real.pi)..Real.pi, deBruijnF1ShiftAverage u ((x : Complex) * Complex.I) * Complex.I := by
  have hi : Integrable (Function.uncurry (fun t x : Real =>
      deBruijnF1Integrand (u - (t : Complex)) ((x : Complex) * Complex.I) * Complex.I))
      ((volume.restrict (Set.uIoc (0 : Real) 1)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    simpa only [Set.uIoc_of_le (by norm_num : (0 : Real) ≤ 1)] using! deBruijnF1_vertical_shift_product_integrable u
  unfold deBruijnF1VerticalIntegral
  simp only [intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
  rw [intervalIntegral_integral_swap hi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _hx
  dsimp only
  rw [intervalIntegral.integral_mul_const, ← deBruijnF1ShiftAverage_eq_integral]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1ShiftBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1ShiftAverage_norm {u z : Complex} {C : Real}
    (hbound : ∀ t ∈ Set.Icc (0 : Real) 1, ‖deBruijnF1Integrand (u - (t : Complex)) z‖ ≤ C) :
    ‖deBruijnF1ShiftAverage u z‖ ≤ C := by
  rw [deBruijnF1ShiftAverage_eq_integral]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : Real)) (b := 1)
    (f := fun t : Real => deBruijnF1Integrand (u - (t : Complex)) z) (C := C) (by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : Real) ≤ 1)] at ht
      exact hbound t ⟨ht.1.le, ht.2⟩)
  simpa only [sub_zero, abs_one, mul_one] using h

theorem deBruijnF1ShiftAverage_upper_ray_bound (u : Complex) {x : Real} (hx : 0 ≤ x) :
    ‖deBruijnF1ShiftAverage u ((x : Complex) + (Real.pi : Complex) * Complex.I)‖ ≤
      deBruijnF1RayAmplitude (‖u‖ + 1) * Real.exp (-(1 / 16 : Real) * x ^ 2) := by
  apply deBruijnF1ShiftAverage_norm
  intro t ht
  exact deBruijnF1Integrand_upper_ray_bound hx (deBruijnF1_shift_parameter_norm u ht)

theorem deBruijnF1ShiftAverage_lower_ray_bound (u : Complex) {x : Real} (hx : 0 ≤ x) :
    ‖deBruijnF1ShiftAverage u ((x : Complex) - (Real.pi : Complex) * Complex.I)‖ ≤
      deBruijnF1RayAmplitude (‖u‖ + 1) * Real.exp (-(1 / 16 : Real) * x ^ 2) := by
  apply deBruijnF1ShiftAverage_norm
  intro t ht
  exact deBruijnF1Integrand_lower_ray_bound hx (deBruijnF1_shift_parameter_norm u ht)

theorem deBruijnF1ShiftAverage_upper_ray_integrable (u : Complex) :
    IntegrableOn (fun x : Real => deBruijnF1ShiftAverage u ((x : Complex) + (Real.pi : Complex) * Complex.I)) (Set.Ioi (0 : Real)) := by
  have hg : IntegrableOn (fun x : Real => Real.exp (-(1 / 16 : Real) * x ^ 2)) (Set.Ioi (0 : Real)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : Real) < 1 / 16)).integrableOn
  apply (hg.const_mul (deBruijnF1RayAmplitude (‖u‖ + 1))).mono'
  · exact ((deBruijnF1ShiftAverage_continuous u).comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact deBruijnF1ShiftAverage_upper_ray_bound u hx.le

theorem deBruijnF1ShiftAverage_lower_ray_integrable (u : Complex) :
    IntegrableOn (fun x : Real => deBruijnF1ShiftAverage u ((x : Complex) - (Real.pi : Complex) * Complex.I)) (Set.Ioi (0 : Real)) := by
  have hg : IntegrableOn (fun x : Real => Real.exp (-(1 / 16 : Real) * x ^ 2)) (Set.Ioi (0 : Real)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : Real) < 1 / 16)).integrableOn
  apply (hg.const_mul (deBruijnF1RayAmplitude (‖u‖ + 1))).mono'
  · exact ((deBruijnF1ShiftAverage_continuous u).comp (Complex.continuous_ofReal.sub continuous_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact deBruijnF1ShiftAverage_lower_ray_bound u hx.le

theorem deBruijnF1ShiftAverage_vertical_integrable (u : Complex) :
    IntervalIntegrable (fun t : Real => deBruijnF1ShiftAverage u ((t : Complex) * Complex.I) * Complex.I) volume (-Real.pi) Real.pi :=
  (((deBruijnF1ShiftAverage_continuous u).comp (Complex.continuous_ofReal.mul_const Complex.I)).mul_const Complex.I).intervalIntegrable _ _

theorem deBruijnF1SpatialFlux_upper_ray_integrable (u : Complex) :
    IntegrableOn (fun x : Real => deBruijnF1SpatialFlux u ((x : Complex) + (Real.pi : Complex) * Complex.I)) (Set.Ioi (0 : Real)) := by
  apply (((deBruijnF1_upper_ray_integrable u).const_mul (-u)).add (deBruijnF1ShiftAverage_upper_ray_integrable u)).congr
  filter_upwards with x
  exact (deBruijnF1SpatialFlux_eq u _).symm

theorem deBruijnF1SpatialFlux_lower_ray_integrable (u : Complex) :
    IntegrableOn (fun x : Real => deBruijnF1SpatialFlux u ((x : Complex) - (Real.pi : Complex) * Complex.I)) (Set.Ioi (0 : Real)) := by
  apply (((deBruijnF1_lower_ray_integrable u).const_mul (-u)).add (deBruijnF1ShiftAverage_lower_ray_integrable u)).congr
  filter_upwards with x
  exact (deBruijnF1SpatialFlux_eq u _).symm

theorem deBruijnF1SpatialFlux_vertical_integrable (u : Complex) :
    IntervalIntegrable (fun t : Real => deBruijnF1SpatialFlux u ((t : Complex) * Complex.I) * Complex.I) volume (-Real.pi) Real.pi :=
  (((deBruijnF1SpatialFlux_continuous u).comp (Complex.continuous_ofReal.mul_const Complex.I)).mul_const Complex.I).intervalIntegrable _ _

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1SpatialBoundary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1_upper_ray_hasDerivAt (u : Complex) (x : Real) :
    HasDerivAt (fun y : Real => deBruijnF1Integrand u ((y : Complex) + (Real.pi : Complex) * Complex.I))
      (deBruijnF1SpatialFlux u ((x : Complex) + (Real.pi : Complex) * Complex.I)) x := by
  have hl : HasDerivAt (fun y : Real => (y : Complex) + (Real.pi : Complex) * Complex.I) (1 : Complex) x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((Real.pi : Complex) * Complex.I)
  have h := (deBruijnF1Integrand_hasDerivAt u ((x : Complex) + (Real.pi : Complex) * Complex.I)).comp x hl
  simpa only [mul_one, deBruijnF1SpatialFlux] using! h

theorem deBruijnF1_lower_ray_hasDerivAt (u : Complex) (x : Real) :
    HasDerivAt (fun y : Real => deBruijnF1Integrand u ((y : Complex) - (Real.pi : Complex) * Complex.I))
      (deBruijnF1SpatialFlux u ((x : Complex) - (Real.pi : Complex) * Complex.I)) x := by
  have hl : HasDerivAt (fun y : Real => (y : Complex) - (Real.pi : Complex) * Complex.I) (1 : Complex) x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const ((Real.pi : Complex) * Complex.I)
  have h := (deBruijnF1Integrand_hasDerivAt u ((x : Complex) - (Real.pi : Complex) * Complex.I)).comp x hl
  simpa only [mul_one, deBruijnF1SpatialFlux] using! h

theorem deBruijnF1_vertical_hasDerivAt (u : Complex) (x : Real) :
    HasDerivAt (fun y : Real => deBruijnF1Integrand u ((y : Complex) * Complex.I))
      (deBruijnF1SpatialFlux u ((x : Complex) * Complex.I) * Complex.I) x := by
  have hl : HasDerivAt (fun y : Real => (y : Complex) * Complex.I) Complex.I x := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
  have h := (deBruijnF1Integrand_hasDerivAt u ((x : Complex) * Complex.I)).comp x hl
  simpa only [deBruijnF1SpatialFlux] using! h

theorem tendsto_deBruijnF1_gaussian :
    Tendsto (fun x : Real => Real.exp (-(1 / 16 : Real) * x ^ 2)) atTop (nhds 0) := by
  have hs : Tendsto (fun x : Real => (1 / 16 : Real) * x ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : Nat) ≠ 0)).const_mul_atTop (by norm_num)
  simpa only [neg_mul] using! Real.tendsto_exp_neg_atTop_nhds_zero.comp hs

theorem tendsto_deBruijnF1_upper_ray (u : Complex) :
    Tendsto (fun x : Real => deBruijnF1Integrand u ((x : Complex) + (Real.pi : Complex) * Complex.I)) atTop (nhds 0) := by
  apply squeeze_zero_norm' (a := fun x : Real => deBruijnF1RayAmplitude ‖u‖ * Real.exp (-(1 / 16 : Real) * x ^ 2))
  · filter_upwards [eventually_ge_atTop (0 : Real)] with x hx
    exact deBruijnF1Integrand_upper_ray_bound hx le_rfl
  · simpa only [mul_zero] using tendsto_deBruijnF1_gaussian.const_mul (deBruijnF1RayAmplitude ‖u‖)

theorem tendsto_deBruijnF1_lower_ray (u : Complex) :
    Tendsto (fun x : Real => deBruijnF1Integrand u ((x : Complex) - (Real.pi : Complex) * Complex.I)) atTop (nhds 0) := by
  apply squeeze_zero_norm' (a := fun x : Real => deBruijnF1RayAmplitude ‖u‖ * Real.exp (-(1 / 16 : Real) * x ^ 2))
  · filter_upwards [eventually_ge_atTop (0 : Real)] with x hx
    exact deBruijnF1Integrand_lower_ray_bound hx le_rfl
  · simpa only [mul_zero] using tendsto_deBruijnF1_gaussian.const_mul (deBruijnF1RayAmplitude ‖u‖)

theorem deBruijnF1SpatialFlux_upper_integral (u : Complex) :
    (∫ x in Set.Ioi (0 : Real), deBruijnF1SpatialFlux u ((x : Complex) + (Real.pi : Complex) * Complex.I)) =
      -deBruijnF1Integrand u ((Real.pi : Complex) * Complex.I) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((deBruijnF1Integrand_continuous u).comp (Complex.continuous_ofReal.add continuous_const)).continuousAt.continuousWithinAt
    (fun x _hx => deBruijnF1_upper_ray_hasDerivAt u x)
    (deBruijnF1SpatialFlux_upper_ray_integrable u) (tendsto_deBruijnF1_upper_ray u)
  simpa only [zero_sub, Function.comp_apply, Pi.add_apply, Complex.ofReal_zero, zero_add] using h

theorem deBruijnF1SpatialFlux_lower_integral (u : Complex) :
    (∫ x in Set.Ioi (0 : Real), deBruijnF1SpatialFlux u ((x : Complex) - (Real.pi : Complex) * Complex.I)) =
      -deBruijnF1Integrand u (-((Real.pi : Complex) * Complex.I)) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((deBruijnF1Integrand_continuous u).comp (Complex.continuous_ofReal.sub continuous_const)).continuousAt.continuousWithinAt
    (fun x _hx => deBruijnF1_lower_ray_hasDerivAt u x)
    (deBruijnF1SpatialFlux_lower_ray_integrable u) (tendsto_deBruijnF1_lower_ray u)
  simpa only [Function.comp_apply, Pi.sub_apply, Complex.ofReal_zero, zero_sub] using! h

theorem deBruijnF1SpatialFlux_vertical_integral (u : Complex) :
    (∫ x in (-Real.pi)..Real.pi, deBruijnF1SpatialFlux u ((x : Complex) * Complex.I) * Complex.I) =
      deBruijnF1Integrand u ((Real.pi : Complex) * Complex.I) - deBruijnF1Integrand u (-((Real.pi : Complex) * Complex.I)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _hx => deBruijnF1_vertical_hasDerivAt u x)
    (deBruijnF1SpatialFlux_vertical_integrable u)
  simpa only [Complex.ofReal_neg, neg_mul] using h

end

end Erdos1212Kernel
end
