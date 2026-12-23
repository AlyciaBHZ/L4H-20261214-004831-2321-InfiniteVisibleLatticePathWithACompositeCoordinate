import Erdos1212Kernel.Part039
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/- Erdos1212Kernel.DeBruijnF1Shift -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnComplexExpAverage_continuous : Continuous deBruijnComplexExpAverage := by
  have hc : Continuous (fun p : Complex × Real => Complex.exp ((p.2 : Complex) * p.1)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)
  have h : Continuous (fun z : Complex => ∫ t in Set.Icc (0 : Real) 1, Complex.exp ((t : Complex) * z)) :=
    continuous_parametric_integral_of_continuous hc isCompact_Icc
  have hfun : (fun z : Complex => ∫ t in Set.Icc (0 : Real) 1, Complex.exp ((t : Complex) * z)) =
      deBruijnComplexExpAverage := by
    funext z
    rw [deBruijnComplexExpAverage, intervalIntegral.integral_of_le (show (0 : Real) ≤ 1 by norm_num)]
    exact integral_Icc_eq_integral_Ioc
  rw [hfun] at h
  exact h

theorem deBruijnF1Integrand_joint_continuous :
    Continuous (fun p : Complex × Complex => deBruijnF1Integrand p.1 p.2) :=
  Complex.continuous_exp.comp ((continuous_fst.neg.mul continuous_snd).add
    (deBruijnComplexExpIntegral_continuous.comp continuous_snd))

theorem deBruijnF1_shift_joint_continuous (u : Complex) {r : Real → Complex} (hr : Continuous r) :
    Continuous (fun p : Real × Real => deBruijnF1Integrand (u - (p.1 : Complex)) (r p.2)) :=
  deBruijnF1Integrand_joint_continuous.comp
    ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).prodMk (hr.comp continuous_snd))

theorem deBruijnF1_shift_parameter_norm (u : Complex) {t : Real} (ht : t ∈ Set.Icc (0 : Real) 1) :
    ‖u - (t : Complex)‖ ≤ ‖u‖ + 1 := by
  have hnorm : ‖(t : Complex)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have h := norm_sub_le u (t : Complex)
  rw [hnorm] at h
  linarith [ht.2]

theorem deBruijnF1Integrand_shift (u z : Complex) (t : Real) :
    deBruijnF1Integrand (u - (t : Complex)) z = Complex.exp ((t : Complex) * z) * deBruijnF1Integrand u z := by
  unfold deBruijnF1Integrand
  rw [← Complex.exp_add]
  congr 1
  ring

def deBruijnF1ShiftAverage (u z : Complex) : Complex := deBruijnComplexExpAverage z * deBruijnF1Integrand u z

theorem deBruijnF1ShiftAverage_eq_integral (u z : Complex) :
    deBruijnF1ShiftAverage u z = ∫ t in (0 : Real)..1, deBruijnF1Integrand (u - (t : Complex)) z := by
  calc
    _ = ∫ t in (0 : Real)..1, Complex.exp ((t : Complex) * z) * deBruijnF1Integrand u z := by
      rw [intervalIntegral.integral_mul_const]
      rfl
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _ht
      exact (deBruijnF1Integrand_shift u z t).symm

theorem deBruijnF1ShiftAverage_continuous (u : Complex) : Continuous (deBruijnF1ShiftAverage u) :=
  deBruijnComplexExpAverage_continuous.mul (deBruijnF1Integrand_continuous u)

def deBruijnF1SpatialFlux (u z : Complex) : Complex := (-u + deBruijnComplexExpAverage z) * deBruijnF1Integrand u z

theorem deBruijnF1SpatialFlux_eq (u z : Complex) :
    deBruijnF1SpatialFlux u z = -u * deBruijnF1Integrand u z + deBruijnF1ShiftAverage u z := by
  unfold deBruijnF1SpatialFlux deBruijnF1ShiftAverage
  ring

theorem deBruijnF1SpatialFlux_continuous (u : Complex) : Continuous (deBruijnF1SpatialFlux u) :=
  (continuous_const.add deBruijnComplexExpAverage_continuous).mul (deBruijnF1Integrand_continuous u)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleAverage -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The real restriction of the already-proved source phase derivative. -/
def deBruijnSaddleAverage (x : Real) : Real := ∫ t in (0 : Real)..1, Real.exp (t * x)

theorem deBruijnSaddleAverage_ofReal (x : Real) :
    (deBruijnSaddleAverage x : Complex) = deBruijnComplexExpAverage (x : Complex) := by
  unfold deBruijnSaddleAverage deBruijnComplexExpAverage
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t _ht
  dsimp only
  rw [Complex.ofReal_exp, Complex.ofReal_mul]

theorem deBruijnSaddleAverage_continuous : Continuous deBruijnSaddleAverage := by
  have hc : Continuous (fun x : Real => (deBruijnComplexExpAverage (x : Complex)).re) :=
    Complex.continuous_re.comp (deBruijnComplexExpAverage_continuous.comp Complex.continuous_ofReal)
  apply hc.congr
  intro x
  have h := congrArg Complex.re (deBruijnSaddleAverage_ofReal x)
  simpa only [Complex.ofReal_re] using h.symm

theorem deBruijnSaddleAverage_integrand_intervalIntegrable (x a b : Real) :
    IntervalIntegrable (fun t : Real => Real.exp (t * x)) volume a b :=
  (Real.continuous_exp.comp (continuous_id.mul_const x)).intervalIntegrable a b

theorem deBruijnSaddleAverage_zero : deBruijnSaddleAverage 0 = 1 := by
  simp [deBruijnSaddleAverage]

theorem deBruijnSaddleAverage_strictMono : StrictMono deBruijnSaddleAverage := by
  intro x y hxy
  have hx := deBruijnSaddleAverage_integrand_intervalIntegrable x 0 1
  have hy := deBruijnSaddleAverage_integrand_intervalIntegrable y 0 1
  have hi : IntervalIntegrable (fun t : Real => Real.exp (t * y) - Real.exp (t * x)) volume 0 1 := hy.sub hx
  have hp : 0 < ∫ t in (0 : Real)..1, Real.exp (t * y) - Real.exp (t * x) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ (by norm_num)
    intro t ht
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy ht.1))
  rw [intervalIntegral.integral_sub hy hx] at hp
  exact sub_pos.mp hp

theorem deBruijnSaddleAverage_mul (x : Real) : x * deBruijnSaddleAverage x = Real.exp x - 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]
  rw [deBruijnSaddleAverage_ofReal]
  exact deBruijnComplexExpAverage_mul (x : Complex)

theorem deBruijnSaddleAverage_eq_quot {x : Real} (hx : x ≠ 0) :
    deBruijnSaddleAverage x = (Real.exp x - 1) / x := by
  apply (eq_div_iff hx).mpr
  simpa only [mul_comm] using deBruijnSaddleAverage_mul x

theorem deBruijnSaddleAverage_lower (x : Real) : 1 + x / 2 ≤ deBruijnSaddleAverage x := by
  have ht : IntervalIntegrable (fun t : Real => t * x) volume 0 1 := (continuous_id.mul_const x).intervalIntegrable 0 1
  have hc : IntervalIntegrable (fun _t : Real => (1 : Real)) volume 0 1 := _root_.intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : Real) ≤ 1) (ht.add hc)
    (deBruijnSaddleAverage_integrand_intervalIntegrable x 0 1) (fun t _ht => Real.add_one_le_exp (t * x))
  rw [intervalIntegral.integral_add ht hc, intervalIntegral.integral_mul_const] at h
  rw [integral_id, intervalIntegral.integral_const] at h
  norm_num at h
  change 1 / 2 * x + 1 ≤ deBruijnSaddleAverage x at h
  linarith

theorem deBruijnSaddleAverage_lt_exp {x : Real} (hx : 0 < x) : deBruijnSaddleAverage x < Real.exp x := by
  have hc : IntervalIntegrable (fun _t : Real => Real.exp x) volume 0 1 := _root_.intervalIntegrable_const
  have hi := deBruijnSaddleAverage_integrand_intervalIntegrable x 0 1
  have hp : 0 < ∫ t in (0 : Real)..1, Real.exp x - Real.exp (t * x) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.sub hi) _ (by norm_num)
    intro t ht
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 hx
  rw [intervalIntegral.integral_sub hc hi, intervalIntegral.integral_const] at hp
  simp only [sub_zero, one_smul] at hp
  exact sub_pos.mp hp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddlePoint -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnSaddle_exists_unique {u : Real} (hu : 1 < u) :
    ∃! x : Real, 0 < x ∧ Real.exp x - 1 = u * x := by
  have hlow : deBruijnSaddleAverage 0 ≤ u := by rw [deBruijnSaddleAverage_zero]; exact hu.le
  have hhigh : u ≤ deBruijnSaddleAverage (2 * u) := by
    have h := deBruijnSaddleAverage_lower (2 * u)
    linarith
  obtain ⟨x, hx, hAx⟩ := intermediate_value_Icc (by linarith : (0 : Real) ≤ 2 * u)
    deBruijnSaddleAverage_continuous.continuousOn ⟨hlow, hhigh⟩
  have hxPos : 0 < x := by
    by_contra hnot
    have hx0 : x = 0 := le_antisymm (le_of_not_gt hnot) hx.1
    rw [hx0, deBruijnSaddleAverage_zero] at hAx
    linarith
  have hroot : Real.exp x - 1 = u * x := by
    rw [← deBruijnSaddleAverage_mul, hAx]
    ring
  refine ⟨x, ⟨hxPos, hroot⟩, ?_⟩
  intro y hy
  have hyA : deBruijnSaddleAverage y = u := by
    rw [deBruijnSaddleAverage_eq_quot hy.1.ne', hy.2, mul_div_cancel_right₀ _ hy.1.ne']
  exact deBruijnSaddleAverage_strictMono.injective (hyA.trans hAx.symm)

/-- The positive root in the source. Its harmless totalization outside
u>1 is never used as a saddle in any theorem below. -/
def deBruijnSaddle (u : Real) : Real :=
  if hu : 1 < u then Classical.choose (deBruijnSaddle_exists_unique hu) else 0

theorem deBruijnSaddle_spec {u : Real} (hu : 1 < u) :
    0 < deBruijnSaddle u ∧ Real.exp (deBruijnSaddle u) - 1 = u * deBruijnSaddle u := by
  unfold deBruijnSaddle
  rw [dif_pos hu]
  exact (Classical.choose_spec (deBruijnSaddle_exists_unique hu)).1

theorem deBruijnSaddle_pos {u : Real} (hu : 1 < u) : 0 < deBruijnSaddle u := (deBruijnSaddle_spec hu).1

theorem deBruijnSaddle_equation {u : Real} (hu : 1 < u) :
    Real.exp (deBruijnSaddle u) - 1 = u * deBruijnSaddle u := (deBruijnSaddle_spec hu).2

theorem deBruijnSaddle_average {u : Real} (hu : 1 < u) : deBruijnSaddleAverage (deBruijnSaddle u) = u := by
  rw [deBruijnSaddleAverage_eq_quot (deBruijnSaddle_pos hu).ne', deBruijnSaddle_equation hu,
    mul_div_cancel_right₀ _ (deBruijnSaddle_pos hu).ne']

theorem deBruijnSaddle_unique {u x : Real} (hu : 1 < u) (hx : 0 < x) (hroot : Real.exp x - 1 = u * x) :
    x = deBruijnSaddle u := by
  unfold deBruijnSaddle
  rw [dif_pos hu]
  exact (Classical.choose_spec (deBruijnSaddle_exists_unique hu)).2 x ⟨hx, hroot⟩

theorem deBruijnSaddle_strictMonoOn : StrictMonoOn deBruijnSaddle (Set.Ioi (1 : Real)) := by
  intro u hu v hv huv
  apply deBruijnSaddleAverage_strictMono.lt_iff_lt.mp
  rw [deBruijnSaddle_average hu, deBruijnSaddle_average hv]
  exact huv

theorem deBruijnSaddle_log_lower {u : Real} (hu : 1 < u) : Real.log u < deBruijnSaddle u := by
  apply (Real.log_lt_iff_lt_exp (by linarith : 0 < u)).mpr
  calc
    u = deBruijnSaddleAverage (deBruijnSaddle u) := (deBruijnSaddle_average hu).symm
    _ < _ := deBruijnSaddleAverage_lt_exp (deBruijnSaddle_pos hu)

theorem tendsto_deBruijnSaddle : Tendsto deBruijnSaddle atTop atTop := by
  apply tendsto_atTop_mono' atTop _ Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  exact (deBruijnSaddle_log_lower hu).le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleInverse -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

theorem deBruijnSaddle_eq_zero {u : Real} (hu : u ≤ 1) : deBruijnSaddle u = 0 := by
  unfold deBruijnSaddle
  rw [dif_neg (not_lt.mpr hu)]

theorem deBruijnSaddle_nonneg (u : Real) : 0 ≤ deBruijnSaddle u := by
  by_cases hu : 1 < u
  · exact (deBruijnSaddle_pos hu).le
  · rw [deBruijnSaddle_eq_zero (le_of_not_gt hu)]

theorem deBruijnSaddle_average_of_ge {u : Real} (hu : 1 ≤ u) : deBruijnSaddleAverage (deBruijnSaddle u) = u := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [deBruijnSaddle_eq_zero le_rfl, deBruijnSaddleAverage_zero]
  · exact deBruijnSaddle_average hu

/-- The exact inverse substitution in (1.7), including its endpoint s=0. -/
theorem deBruijnSaddle_average_inverse {x : Real} (hx : 0 ≤ x) :
    deBruijnSaddle (deBruijnSaddleAverage x) = x := by
  have hA : 1 ≤ deBruijnSaddleAverage x := by
    simpa only [deBruijnSaddleAverage_zero] using deBruijnSaddleAverage_strictMono.monotone hx
  exact deBruijnSaddleAverage_strictMono.injective (deBruijnSaddle_average_of_ge hA)

theorem deBruijnSaddle_monotone : Monotone deBruijnSaddle := by
  intro u v huv
  by_cases hu : 1 < u
  · exact deBruijnSaddle_strictMonoOn.monotoneOn hu (hu.trans_le huv) huv
  · rw [deBruijnSaddle_eq_zero (le_of_not_gt hu)]
    exact deBruijnSaddle_nonneg v

theorem deBruijnSaddle_intervalIntegrable (a b : Real) : IntervalIntegrable deBruijnSaddle volume a b :=
  deBruijnSaddle_monotone.intervalIntegrable

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnSaddleLogIdentity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn_log_one_add_error {t : Real} (ht : 0 ≤ t) :
    0 ≤ t - Real.log (1 + t) ∧ t - Real.log (1 + t) ≤ t ^ 2 := by
  have hupper := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
  have hlower := Real.le_log_one_add_of_nonneg ht
  have hpoly : t - t ^ 2 ≤ 2 * t / (t + 2) := by
    rw [le_div_iff₀ (show 0 < t + 2 by linarith)]
    nlinarith [sq_nonneg t, mul_nonneg ht (sq_nonneg t)]
  constructor <;> linarith

theorem deBruijnSaddle_log_fixed_point {u : Real} (hu : 1 < u) :
    deBruijnSaddle u = Real.log (1 + u * deBruijnSaddle u) := by
  have he : Real.exp (deBruijnSaddle u) = 1 + u * deBruijnSaddle u := by linarith [deBruijnSaddle_equation hu]
  rw [← he, Real.log_exp]

def deBruijnSaddleLogCorrection (u : Real) : Real :=
  Real.log (1 + 1 / (u * deBruijnSaddle u))

theorem deBruijnSaddle_log_split {u : Real} (hu : 1 < u) :
    deBruijnSaddle u = Real.log u + Real.log (deBruijnSaddle u) + deBruijnSaddleLogCorrection u := by
  have hu0 : 0 < u := by linarith
  have hξ := deBruijnSaddle_pos hu
  have hp : 0 < u * deBruijnSaddle u := mul_pos hu0 hξ
  have hcor : 0 < 1 + 1 / (u * deBruijnSaddle u) := by positivity
  have hfactor : 1 + u * deBruijnSaddle u = (u * deBruijnSaddle u) * (1 + 1 / (u * deBruijnSaddle u)) := by
    field_simp
    ring
  calc
    _ = Real.log (1 + u * deBruijnSaddle u) := deBruijnSaddle_log_fixed_point hu
    _ = Real.log (u * deBruijnSaddle u) + Real.log (1 + 1 / (u * deBruijnSaddle u)) := by
      rw [hfactor, Real.log_mul hp.ne' hcor.ne']
    _ = _ := by rw [Real.log_mul hu0.ne' hξ.ne']; rfl

theorem deBruijnSaddleLogCorrection_bounds {u : Real} (hu : 1 < u) :
    0 ≤ deBruijnSaddleLogCorrection u ∧ deBruijnSaddleLogCorrection u ≤ 1 / (u * deBruijnSaddle u) := by
  have ht : 0 ≤ 1 / (u * deBruijnSaddle u) := by have hξ := deBruijnSaddle_pos hu; positivity
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have h := (deBruijn_log_one_add_error ht).1
  change Real.log (1 + 1 / (u * deBruijnSaddle u)) ≤ _
  linarith

theorem deBruijnSaddleLogCorrection_le_inverse {u : Real} (hu : 1 < u) (hξ : 1 ≤ deBruijnSaddle u) :
    deBruijnSaddleLogCorrection u ≤ 1 / u := by
  have hu0 : 0 < u := by linarith
  apply (deBruijnSaddleLogCorrection_bounds hu).2.trans
  apply one_div_le_one_div_of_le hu0
  nlinarith

end

end Erdos1212Kernel
end
