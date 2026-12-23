import Erdos1212Kernel.Part045

/- Erdos1212Kernel.DeBruijnG1Concentration -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnG1_tilted_average_hasDerivAt (u x : Real) :
    HasDerivAt (fun t : Real => deBruijnSaddleAverage t - deBruijnG1CurvatureFloor u * t)
      (deBruijnSaddleMoment x - deBruijnG1CurvatureFloor u) x := by
  simpa only [mul_one] using! (deBruijnSaddleAverage_hasDerivAt x).sub ((hasDerivAt_id x).const_mul (deBruijnG1CurvatureFloor u))

theorem deBruijnG1_tilted_average_monotone (u : Real) :
    MonotoneOn (fun x : Real => deBruijnSaddleAverage x - deBruijnG1CurvatureFloor u * x)
      (Set.Ici (deBruijnSaddle u - 1)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (deBruijnSaddle u - 1))
    (deBruijnSaddleAverage_continuous.sub (continuous_const.mul continuous_id)).continuousOn
  · intro x _hx
    exact (deBruijnG1_tilted_average_hasDerivAt u x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 0 ≤ deriv (fun t : Real => deBruijnSaddleAverage t - deBruijnG1CurvatureFloor u * t) x
    rw [(deBruijnG1_tilted_average_hasDerivAt u x).deriv]
    exact sub_nonneg.mpr (deBruijnSaddleMoment_lower_near hx.le)

def deBruijnG1QuadraticPhase (u x : Real) : Real :=
  deBruijnRealSaddlePhase u x - (deBruijnG1CurvatureFloor u / 2) * (x - deBruijnSaddle u) ^ 2

theorem deBruijnG1QuadraticPhase_hasDerivAt (u x : Real) :
    HasDerivAt (deBruijnG1QuadraticPhase u)
      (deBruijnSaddleAverage x - u - deBruijnG1CurvatureFloor u * (x - deBruijnSaddle u)) x := by
  have h := (deBruijnRealSaddlePhase_hasDerivAt u x).sub
    ((((hasDerivAt_id x).sub_const (deBruijnSaddle u)).pow 2).const_mul (deBruijnG1CurvatureFloor u / 2))
  apply h.congr_deriv
  simp only [id_eq, pow_one, mul_one]
  ring

theorem deBruijnG1QuadraticPhase_continuous (u : Real) : Continuous (deBruijnG1QuadraticPhase u) :=
  continuous_iff_continuousAt.mpr (fun x => (deBruijnG1QuadraticPhase_hasDerivAt u x).continuousAt)

theorem deBruijnG1QuadraticPhase_monotone {u : Real} (hu : 1 < u) :
    MonotoneOn (deBruijnG1QuadraticPhase u) (Set.Ici (deBruijnSaddle u)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (deBruijnSaddle u)) (deBruijnG1QuadraticPhase_continuous u).continuousOn
  · intro x _hx
    exact (deBruijnG1QuadraticPhase_hasDerivAt u x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(deBruijnG1QuadraticPhase_hasDerivAt u x).deriv]
    have h := deBruijnG1_tilted_average_monotone u
      (show deBruijnSaddle u - 1 ≤ deBruijnSaddle u by linarith)
      (show deBruijnSaddle u - 1 ≤ x by linarith [hx.out]) hx.le
    dsimp only at h
    rw [deBruijnSaddle_average hu] at h
    nlinarith

theorem deBruijnG1QuadraticPhase_antitone {u : Real} (hu : 1 < u) :
    AntitoneOn (deBruijnG1QuadraticPhase u) (Set.Icc (deBruijnSaddle u - 1) (deBruijnSaddle u)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (deBruijnG1QuadraticPhase_continuous u).continuousOn
  · intro x _hx
    exact (deBruijnG1QuadraticPhase_hasDerivAt u x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(deBruijnG1QuadraticPhase_hasDerivAt u x).deriv]
    have h := deBruijnG1_tilted_average_monotone u hx.1.le
      (show deBruijnSaddle u - 1 ≤ deBruijnSaddle u by linarith) hx.2.le
    dsimp only at h
    rw [deBruijnSaddle_average hu] at h
    nlinarith

/-- The actual phase has a uniform quadratic lower bound on the whole
half-line starting one unit before the source saddle. -/
theorem deBruijnRealSaddlePhase_quadratic_lower {u x : Real} (hu : 1 < u) (hx : deBruijnSaddle u - 1 ≤ x) :
    (deBruijnG1CurvatureFloor u / 2) * (x - deBruijnSaddle u) ^ 2 ≤
      deBruijnRealSaddlePhase u x - deBruijnRealSaddlePhase u (deBruijnSaddle u) := by
  have hQ : deBruijnG1QuadraticPhase u (deBruijnSaddle u) ≤ deBruijnG1QuadraticPhase u x := by
    by_cases hxx : x ≤ deBruijnSaddle u
    · exact deBruijnG1QuadraticPhase_antitone hu ⟨hx, hxx⟩ ⟨by linarith, le_rfl⟩ hxx
    · exact deBruijnG1QuadraticPhase_monotone hu (show deBruijnSaddle u ∈ Set.Ici (deBruijnSaddle u) by simp)
        (le_of_lt (lt_of_not_ge hxx)) (le_of_lt (lt_of_not_ge hxx))
  simp only [deBruijnG1QuadraticPhase, sub_self, zero_pow (by decide : (2 : Nat) ≠ 0), mul_zero, sub_zero] at hQ
  linarith

theorem deBruijnRealSaddlePhase_left_slope {u : Real} (hu : 1 < u) :
    deBruijnSaddleAverage (deBruijnSaddle u - 1) - u ≤ -deBruijnG1CurvatureFloor u := by
  have h := deBruijnG1_tilted_average_monotone u
    (show deBruijnSaddle u - 1 ∈ Set.Ici (deBruijnSaddle u - 1) by simp)
    (show deBruijnSaddle u - 1 ≤ deBruijnSaddle u by linarith)
    (show deBruijnSaddle u - 1 ≤ deBruijnSaddle u by linarith)
  dsimp only at h
  rw [deBruijnSaddle_average hu] at h
  nlinarith

theorem deBruijnRealSaddlePhase_left_linear_lower {u x : Real} (hu : 1 < u) (hx : x ≤ deBruijnSaddle u - 1) :
    deBruijnG1CurvatureFloor u / 2 + deBruijnG1CurvatureFloor u * (deBruijnSaddle u - 1 - x) ≤
      deBruijnRealSaddlePhase u x - deBruijnRealSaddlePhase u (deBruijnSaddle u) := by
  have hd (t : Real) : HasDerivAt (fun y : Real => deBruijnRealSaddlePhase u y + deBruijnG1CurvatureFloor u * y)
      (deBruijnSaddleAverage t - u + deBruijnG1CurvatureFloor u) t := by
    simpa only [mul_one] using! (deBruijnRealSaddlePhase_hasDerivAt u t).add ((hasDerivAt_id t).const_mul (deBruijnG1CurvatureFloor u))
  have hanti : AntitoneOn (fun y : Real => deBruijnRealSaddlePhase u y + deBruijnG1CurvatureFloor u * y)
      (Set.Iic (deBruijnSaddle u - 1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _) ((deBruijnRealSaddlePhase_continuous u).add (continuous_const.mul continuous_id)).continuousOn
    · intro t _ht
      exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      change deriv (fun y : Real => deBruijnRealSaddlePhase u y + deBruijnG1CurvatureFloor u * y) t ≤ 0
      rw [(hd t).deriv]
      have hA := deBruijnSaddleAverage_strictMono.monotone ht.le
      linarith [deBruijnRealSaddlePhase_left_slope hu]
  have hl := hanti hx (show deBruijnSaddle u - 1 ∈ Set.Iic (deBruijnSaddle u - 1) by simp) hx
  dsimp only at hl
  have hb := deBruijnRealSaddlePhase_quadratic_lower hu (x := deBruijnSaddle u - 1) le_rfl
  rw [show (deBruijnSaddle u - 1 - deBruijnSaddle u) ^ 2 = 1 by ring, mul_one] at hb
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1LocalKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnRealSaddlePhase_scaled_identity (u v : Real) :
    (deBruijnSaddleScaledPhase u (v : Complex)).re =
      deBruijnRealSaddlePhase u (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)) -
        deBruijnRealSaddlePhase u (deBruijnSaddle u) := by
  unfold deBruijnSaddleScaledPhase
  rw [← Complex.ofReal_div, ← Complex.ofReal_add, ← deBruijnRealSaddlePhase_complex, ← deBruijnRealSaddlePhase_complex,
    ← Complex.ofReal_sub, Complex.ofReal_re]

theorem tendsto_deBruijnRealSaddlePhase_scaled (v : Real) :
    Tendsto (fun u : Real =>
      deBruijnRealSaddlePhase u (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)) -
        deBruijnRealSaddlePhase u (deBruijnSaddle u)) atTop (nhds (v ^ 2 / 2)) := by
  have h := tendsto_deBruijnSaddleScaledPhase (v : Complex)
  have hv : (v : Complex) ^ 2 / 2 = ((v ^ 2 / 2 : Real) : Complex) := by push_cast <;> rfl
  rw [hv] at h
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  simp only [Complex.ofReal_re] at hr
  apply hr.congr'
  filter_upwards with u
  exact deBruijnRealSaddlePhase_scaled_identity u v

def deBruijnG1ScaledKernel (u b v : Real) : Real :=
  Real.exp (-(deBruijnRealSaddlePhase u (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)) -
    deBruijnRealSaddlePhase u (deBruijnSaddle u))) * Real.exp (b * (v / Real.sqrt (deBruijnSaddleCurvature u))) *
      deBruijnSaddle u / (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u))

theorem deBruijnG1ScaledKernel_measurable (u b : Real) : Measurable (deBruijnG1ScaledKernel u b) := by
  have hx : Continuous (fun v : Real => deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)) :=
    continuous_const.add (continuous_id.div_const _)
  have hp : Continuous (fun v : Real => Real.exp (-(deBruijnRealSaddlePhase u
      (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)) - deBruijnRealSaddlePhase u (deBruijnSaddle u)))) :=
    Real.continuous_exp.comp ((((deBruijnRealSaddlePhase_continuous u).comp hx).sub continuous_const).neg)
  have hb : Continuous (fun v : Real => Real.exp (b * (v / Real.sqrt (deBruijnSaddleCurvature u)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.div_const _))
  exact ((hp.mul hb).mul_const (deBruijnSaddle u)).measurable.div hx.measurable

theorem tendsto_deBruijnG1ScaledKernel (b v : Real) :
    Tendsto (fun u : Real => deBruijnG1ScaledKernel u b v) atTop (nhds (Real.exp (-v ^ 2 / 2))) := by
  have hd : Tendsto (fun u : Real => v / Real.sqrt (deBruijnSaddleCurvature u)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_deBruijnSaddle_sqrt_curvature
  have he : Tendsto (fun u : Real => Real.exp (b * (v / Real.sqrt (deBruijnSaddleCurvature u)))) atTop (nhds 1) := by
    have hb := hd.const_mul b
    simp only [mul_zero] at hb
    simpa only [Real.exp_zero] using! (Real.continuous_exp.tendsto (0 : Real)).comp hb
  have hsmall := hd.div_atTop tendsto_deBruijnSaddle
  have hbase : Tendsto (fun u : Real => 1 + (v / Real.sqrt (deBruijnSaddleCurvature u)) / deBruijnSaddle u) atTop (nhds 1) := by
    simpa only [add_zero] using hsmall.const_add 1
  have hratio : Tendsto (fun u : Real => deBruijnSaddle u / (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)))
      atTop (nhds 1) := by
    have h := hbase.inv₀ (by norm_num : (1 : Real) ≠ 0)
    simp only [inv_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
    have hsum : 1 + (v / Real.sqrt (deBruijnSaddleCurvature u)) / deBruijnSaddle u =
        (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)) / deBruijnSaddle u := by
      field_simp [(deBruijnSaddle_pos hu).ne']
    rw [hsum, inv_div]
  have hphase := (Real.continuous_exp.tendsto (-(v ^ 2 / 2))).comp (tendsto_deBruijnRealSaddlePhase_scaled v).neg
  have h := (hphase.mul he).mul hratio
  simpa only [deBruijnG1ScaledKernel, mul_div_assoc, mul_one, neg_div] using! h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1KernelMajorant -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnG1GaussianConstant : Real := Real.exp (-1) / 2

def deBruijnG1GaussianMajorant (v : Real) : Real :=
  2 * Real.exp (2 / deBruijnG1GaussianConstant) * Real.exp (-(deBruijnG1GaussianConstant / 2) * v ^ 2)

theorem deBruijnG1GaussianConstant_pos : 0 < deBruijnG1GaussianConstant := by unfold deBruijnG1GaussianConstant; positivity

theorem deBruijnG1_abs_quadratic_bound (v : Real) :
    |v| ≤ deBruijnG1GaussianConstant / 2 * v ^ 2 + 2 / deBruijnG1GaussianConstant := by
  have hc := deBruijnG1GaussianConstant_pos
  by_cases hv : |v| ≤ 2 / deBruijnG1GaussianConstant
  · have hq : 0 ≤ deBruijnG1GaussianConstant / 2 * v ^ 2 := by positivity
    linarith
  · have htwo : 2 ≤ deBruijnG1GaussianConstant * |v| := by
      have h := (div_lt_iff₀ hc).mp (lt_of_not_ge hv)
      nlinarith
    have hq : 2 * |v| ≤ deBruijnG1GaussianConstant * v ^ 2 := by
      calc
        _ ≤ (deBruijnG1GaussianConstant * |v|) * |v| := mul_le_mul_of_nonneg_right htwo (abs_nonneg v)
        _ = deBruijnG1GaussianConstant * |v| ^ 2 := by ring
        _ = _ := by rw [sq_abs]
    have hconst : 0 ≤ 2 / deBruijnG1GaussianConstant := by positivity
    linarith

theorem deBruijnG1GaussianMajorant_integrable : Integrable deBruijnG1GaussianMajorant := by
  have hc : 0 < deBruijnG1GaussianConstant / 2 := by have h := deBruijnG1GaussianConstant_pos; positivity
  exact (integrable_exp_neg_mul_sq hc).const_mul (2 * Real.exp (2 / deBruijnG1GaussianConstant))

theorem deBruijnG1ScaledKernel_bound {u b v : Real} (hu : 1 < u) (hξ : 2 ≤ deBruijnSaddle u)
    (hs1 : 1 ≤ Real.sqrt (deBruijnSaddleCurvature u)) (hb : b ∈ Set.Icc (0 : Real) 1)
    (hv : -Real.sqrt (deBruijnSaddleCurvature u) ≤ v) :
    |deBruijnG1ScaledKernel u b v| ≤ deBruijnG1GaussianMajorant v := by
  let s := Real.sqrt (deBruijnSaddleCurvature u)
  have hs : 0 < s := Real.sqrt_pos.mpr (deBruijnSaddleCurvature_pos u)
  have hd : -1 ≤ v / s := (le_div_iff₀ hs).mpr (by change -1 * s ≤ v; dsimp [s]; linarith)
  have hx : 0 < deBruijnSaddle u + v / s := by linarith
  have hr : deBruijnSaddle u / (deBruijnSaddle u + v / s) ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
  have hr0 : 0 ≤ deBruijnSaddle u / (deBruijnSaddle u + v / s) := div_nonneg (deBruijnSaddle_pos hu).le hx.le
  have hP := deBruijnRealSaddlePhase_quadratic_lower hu (x := deBruijnSaddle u + v / s) (by linarith)
  have hsq : (v / s) ^ 2 * deBruijnSaddleCurvature u = v ^ 2 := by
    rw [div_pow, show s ^ 2 = deBruijnSaddleCurvature u from Real.sq_sqrt (deBruijnSaddleCurvature_pos u).le]
    exact div_mul_cancel₀ _ (deBruijnSaddleCurvature_pos u).ne'
  have heq : deBruijnG1CurvatureFloor u / 2 * (deBruijnSaddle u + v / s - deBruijnSaddle u) ^ 2 =
      deBruijnG1GaussianConstant * v ^ 2 := by
    have harg : deBruijnSaddle u + v / s - deBruijnSaddle u = v / s := by ring
    rw [harg]
    unfold deBruijnG1CurvatureFloor deBruijnG1GaussianConstant
    calc
      _ = (Real.exp (-1) / 2) * ((v / s) ^ 2 * deBruijnSaddleCurvature u) := by ring
      _ = _ := by rw [hsq]
  rw [heq] at hP
  have hEP := Real.exp_le_exp.mpr (neg_le_neg hP)
  have hdabs : |v / s| ≤ |v| := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_self (abs_nonneg v) hs1
  have hbδ : b * (v / s) ≤ |v| := by
    calc
      _ ≤ b * |v / s| := mul_le_mul_of_nonneg_left (le_abs_self _) hb.1
      _ ≤ |v / s| := by nlinarith [abs_nonneg (v / s), hb.2]
      _ ≤ _ := hdabs
  have hEB := Real.exp_le_exp.mpr hbδ
  have hprod := mul_le_mul hEP hEB (Real.exp_pos _).le (Real.exp_pos _).le
  have htriple := mul_le_mul hprod hr hr0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hnonneg : 0 ≤ deBruijnG1ScaledKernel u b v := by
    unfold deBruijnG1ScaledKernel
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (deBruijnSaddle_pos hu).le) hx.le
  rw [abs_of_nonneg hnonneg]
  calc
    _ = (Real.exp (-(deBruijnRealSaddlePhase u (deBruijnSaddle u + v / s) - deBruijnRealSaddlePhase u (deBruijnSaddle u))) *
        Real.exp (b * (v / s))) * (deBruijnSaddle u / (deBruijnSaddle u + v / s)) := by unfold deBruijnG1ScaledKernel; ring
    _ ≤ (Real.exp (-(deBruijnG1GaussianConstant * v ^ 2)) * Real.exp |v|) * 2 := htriple
    _ = 2 * Real.exp (|v| - deBruijnG1GaussianConstant * v ^ 2) := by
      rw [← Real.exp_add, show -(deBruijnG1GaussianConstant * v ^ 2) + |v| = |v| - deBruijnG1GaussianConstant * v ^ 2 by ring]
      ring
    _ ≤ 2 * Real.exp (2 / deBruijnG1GaussianConstant - (deBruijnG1GaussianConstant / 2) * v ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : Real) ≤ 2)
      apply Real.exp_le_exp.mpr
      linarith [deBruijnG1_abs_quadratic_bound v]
    _ = _ := by
      unfold deBruijnG1GaussianMajorant
      rw [show 2 / deBruijnG1GaussianConstant - deBruijnG1GaussianConstant / 2 * v ^ 2 =
        2 / deBruijnG1GaussianConstant + (-(deBruijnG1GaussianConstant / 2) * v ^ 2) by ring, Real.exp_add]
      ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1CentralDensity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnG1CentralDensity (u b v : Real) : Real :=
  (Set.Ioi (-Real.sqrt (deBruijnSaddleCurvature u))).indicator (deBruijnG1ScaledKernel u b) v

theorem deBruijnG1CentralDensity_measurable (u b : Real) : Measurable (deBruijnG1CentralDensity u b) :=
  (deBruijnG1ScaledKernel_measurable u b).indicator measurableSet_Ioi

theorem eventually_deBruijnG1CentralDensity_bound {b : Real} (hb : b ∈ Set.Icc (0 : Real) 1) :
    ∀ᶠ u : Real in atTop, ∀ v : Real, |deBruijnG1CentralDensity u b v| ≤ deBruijnG1GaussianMajorant v := by
  filter_upwards [eventually_gt_atTop (1 : Real), tendsto_deBruijnSaddle.eventually_ge_atTop 2,
    tendsto_deBruijnSaddle_sqrt_curvature.eventually_ge_atTop 1] with u hu hξ hs
  intro v
  by_cases hv : v ∈ Set.Ioi (-Real.sqrt (deBruijnSaddleCurvature u))
  · rw [deBruijnG1CentralDensity, Set.indicator_of_mem hv]
    exact deBruijnG1ScaledKernel_bound hu hξ hs hb hv.le
  · rw [deBruijnG1CentralDensity, Set.indicator_of_notMem hv, abs_zero]
    unfold deBruijnG1GaussianMajorant
    positivity

theorem tendsto_deBruijnG1CentralDensity (b v : Real) :
    Tendsto (fun u : Real => deBruijnG1CentralDensity u b v) atTop (nhds (Real.exp (-v ^ 2 / 2))) := by
  apply (tendsto_deBruijnG1ScaledKernel b v).congr'
  filter_upwards [tendsto_deBruijnSaddle_sqrt_curvature.eventually_gt_atTop (-v)] with u hu
  have hv : v ∈ Set.Ioi (-Real.sqrt (deBruijnSaddleCurvature u)) := by change -Real.sqrt (deBruijnSaddleCurvature u) < v; linarith
  rw [deBruijnG1CentralDensity, Set.indicator_of_mem hv]

theorem tendsto_deBruijnG1CentralDensity_integral {b : Real} (hb : b ∈ Set.Icc (0 : Real) 1) :
    Tendsto (fun u : Real => ∫ v : Real, deBruijnG1CentralDensity u b v) atTop (nhds (Real.sqrt (2 * Real.pi))) := by
  have hbound : ∀ᶠ u : Real in atTop, ∀ᵐ v : Real, ‖deBruijnG1CentralDensity u b v‖ ≤ deBruijnG1GaussianMajorant v := by
    filter_upwards [eventually_deBruijnG1CentralDensity_bound hb] with u hu
    filter_upwards with v
    simpa only [Real.norm_eq_abs] using hu v
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence deBruijnG1GaussianMajorant
    (Filter.Eventually.of_forall (fun u : Real => (deBruijnG1CentralDensity_measurable u b).aestronglyMeasurable))
    hbound deBruijnG1GaussianMajorant_integrable (Filter.Eventually.of_forall (fun v => tendsto_deBruijnG1CentralDensity b v))
  rw [deBruijn_real_gaussian_integral] at h
  exact h

end

end Erdos1212Kernel
end
