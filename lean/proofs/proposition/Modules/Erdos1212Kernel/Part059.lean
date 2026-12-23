import Erdos1212Kernel.Part046
import Erdos1212Kernel.Part053
import Erdos1212Kernel.Part054
import Erdos1212Kernel.Part058
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/- Erdos1212Kernel.DeBruijnG1LeftTailBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn_left_exponential_integral {m : Real} (hm : 0 < m) (a : Real) :
    (∫ x in (1 : Real)..a, Real.exp (-m * (a - x))) = (1 - Real.exp (-m * (a - 1))) / m := by
  have hd (x : Real) : HasDerivAt (fun t : Real => Real.exp (-m * (a - t)) / m)
      (Real.exp (-m * (a - x))) x := by
    have h := ((((hasDerivAt_const x a).sub (hasDerivAt_id x)).const_mul (-m)).exp).div_const m
    apply h.congr_deriv
    simp only [zero_sub, mul_neg_one, neg_neg]
    field_simp
    rfl
  have hi : IntervalIntegrable (fun x : Real => Real.exp (-m * (a - x))) volume 1 a :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 1 a
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _hx => hd x) hi
  simpa only [sub_self, mul_zero, Real.exp_zero, sub_div] using h

theorem deBruijn_left_exponential_integral_le {m : Real} (hm : 0 < m) (a : Real) :
    (∫ x in (1 : Real)..a, Real.exp (-m * (a - x))) ≤ 1 / m := by
  rw [deBruijn_left_exponential_integral hm]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-m * (a - 1))]) hm.le

theorem deBruijnG1_normalized_left_density_bound {u b x : Real} (hu : 1 < u)
    (hb : 0 ≤ b) (hx1 : 1 ≤ x) (hx : x ≤ deBruijnSaddle u - 1) :
    deBruijnG1Normalizer u b * deBruijnG1LaplaceDensity u b x ≤
      (Real.sqrt (deBruijnSaddleCurvature u) * deBruijnSaddle u * Real.exp (-deBruijnG1CurvatureFloor u / 2)) *
        Real.exp (-deBruijnG1CurvatureFloor u * (deBruijnSaddle u - 1 - x)) := by
  have hξ := deBruijnSaddle_pos hu
  have hx0 : 0 < x := by linarith
  have hs := Real.sqrt_nonneg (deBruijnSaddleCurvature u)
  have hP := deBruijnRealSaddlePhase_left_linear_lower hu hx
  have hE : Real.exp (-(deBruijnRealSaddlePhase u x - deBruijnRealSaddlePhase u (deBruijnSaddle u))) ≤
      Real.exp (-deBruijnG1CurvatureFloor u / 2) * Real.exp (-deBruijnG1CurvatureFloor u * (deBruijnSaddle u - 1 - x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hbE : Real.exp (b * (x - deBruijnSaddle u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb (by linarith))
  have hr : deBruijnSaddle u / x ≤ deBruijnSaddle u := by
    rw [div_le_iff₀ hx0]
    nlinarith
  have hprod := mul_le_mul hE hbE (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hall := mul_le_mul hprod hr (div_nonneg hξ.le hx0.le) (by positivity)
  calc
    _ = Real.sqrt (deBruijnSaddleCurvature u) *
        ((deBruijnSaddleHeight u * deBruijnSaddle u * Real.exp (-b * deBruijnSaddle u)) * deBruijnG1LaplaceDensity u b x) := by
      unfold deBruijnG1Normalizer
      ring
    _ = Real.sqrt (deBruijnSaddleCurvature u) *
        ((Real.exp (-(deBruijnRealSaddlePhase u x - deBruijnRealSaddlePhase u (deBruijnSaddle u))) *
          Real.exp (b * (x - deBruijnSaddle u))) * (deBruijnSaddle u / x)) := by
      rw [deBruijnG1LaplaceDensity_normalized]
      ring
    _ ≤ Real.sqrt (deBruijnSaddleCurvature u) *
        (((Real.exp (-deBruijnG1CurvatureFloor u / 2) * Real.exp (-deBruijnG1CurvatureFloor u * (deBruijnSaddle u - 1 - x))) * 1) *
          deBruijnSaddle u) := mul_le_mul_of_nonneg_left hall hs
    _ = _ := by ring

def deBruijnG1LeftTail (u b : Real) : Real :=
  ∫ x in (1 : Real)..(deBruijnSaddle u - 1), deBruijnG1LaplaceDensity u b x

theorem deBruijnG1LeftTail_integrable {u : Real} (hξ : 2 ≤ deBruijnSaddle u) (b : Real) :
    IntervalIntegrable (deBruijnG1LaplaceDensity u b) volume 1 (deBruijnSaddle u - 1) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : 1 ≤ deBruijnSaddle u - 1)).mpr
  exact (deBruijnG1LaplaceDensity_integrable u b (by norm_num : (0 : Real) < 1)).mono_set Set.Ioc_subset_Ioi_self

theorem deBruijnG1LeftTail_nonneg {u : Real} (hξ : 2 ≤ deBruijnSaddle u) (b : Real) :
    0 ≤ deBruijnG1LeftTail u b := by
  apply intervalIntegral.integral_nonneg (by linarith : 1 ≤ deBruijnSaddle u - 1)
  intro x hx
  exact (deBruijnG1LaplaceDensity_pos u b (by linarith [hx.1] : 0 < x)).le

theorem deBruijnG1_normalized_left_bound {u b : Real} (hu : 1 < u) (hξ : 2 ≤ deBruijnSaddle u) (hb : 0 ≤ b) :
    |deBruijnG1Normalizer u b * deBruijnG1LeftTail u b| ≤
      (Real.sqrt (deBruijnSaddleCurvature u) * deBruijnSaddle u * Real.exp (-deBruijnG1CurvatureFloor u / 2)) /
        deBruijnG1CurvatureFloor u := by
  let K := Real.sqrt (deBruijnSaddleCurvature u) * deBruijnSaddle u * Real.exp (-deBruijnG1CurvatureFloor u / 2)
  have hK : 0 ≤ K := by have h := deBruijnSaddle_pos hu; dsimp [K]; positivity
  have hi := deBruijnG1LeftTail_integrable hξ b
  have he : IntervalIntegrable (fun x : Real => Real.exp (-deBruijnG1CurvatureFloor u * (deBruijnSaddle u - 1 - x)))
      volume 1 (deBruijnSaddle u - 1) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith : 1 ≤ deBruijnSaddle u - 1)
    (hi.const_mul (deBruijnG1Normalizer u b)) (he.const_mul K) (by
      intro x hx
      exact deBruijnG1_normalized_left_density_bound hu hb hx.1 hx.2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  rw [abs_of_nonneg (mul_nonneg (deBruijnG1Normalizer_pos hu b).le (deBruijnG1LeftTail_nonneg hξ b))]
  calc
    _ ≤ K * ∫ x in (1 : Real)..(deBruijnSaddle u - 1), Real.exp (-deBruijnG1CurvatureFloor u * (deBruijnSaddle u - 1 - x)) := hmono
    _ ≤ K * (1 / deBruijnG1CurvatureFloor u) :=
      mul_le_mul_of_nonneg_left (deBruijn_left_exponential_integral_le (deBruijnG1CurvatureFloor_pos u) _) hK
    _ = _ := by dsimp [K]; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnDickmanAbelianBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn1951_exp_tail_scaled {a : Real} (ha : 0 < a) (R C : Real) :
    a * (∫ x in Set.Ioi R, C * Real.exp (-a * x)) = C * Real.exp (-a * R) := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (show -a < 0 by linarith)]
  field_simp [ha.ne'] <;> ring

theorem deBruijn1951BoundaryAverage_lower {a : Real} (ha : 0 < a) :
    Real.exp Real.eulerMascheroniConstant * Real.exp (-a) ≤ deBruijn1951BoundaryAverage a := by
  have hlo := (exp_neg_integrableOn_Ioi (1 : Real) ha).const_mul (Real.exp Real.eulerMascheroniConstant)
  have hi := setIntegral_mono_on hlo (deBruijn1951BoundaryKernel_integrable ha) measurableSet_Ioi
    (show ∀ x ∈ Set.Ioi (1 : Real),
      Real.exp Real.eulerMascheroniConstant * Real.exp (-a * x) ≤ deBruijn1951BoundaryKernel a x from by
      intro x hx
      have h := mul_le_mul_of_nonneg_left (deBruijn1951Phi_bounds (show 1 ≤ x from hx.le)).1
        (Real.exp_pos (-a * x)).le
      simpa only [deBruijn1951BoundaryKernel, mul_comm] using h)
  have h := mul_le_mul_of_nonneg_left hi ha.le
  rw [deBruijn1951_exp_tail_scaled ha] at h
  simpa only [mul_one, deBruijn1951BoundaryAverage] using h

theorem deBruijn1951BoundaryAverage_upper {a R : Real} (ha : 0 < a) (hR : 1 ≤ R) :
    deBruijn1951BoundaryAverage a ≤
      a * (deBruijn1951Phi 1 * (R - 1)) + deBruijn1951Phi R * Real.exp (-a * R) := by
  have hHeadCont : ContinuousOn (deBruijn1951BoundaryKernel a) (Set.Icc (1 : Real) R) := by
    apply (deBruijn1951BoundaryKernel_continuousOn a).mono
    intro x hx
    change (0 : Real) < x
    linarith [hx.1]
  have hHeadInt : IntervalIntegrable (deBruijn1951BoundaryKernel a) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hR] using hHeadCont
  have hTailInt : IntegrableOn (deBruijn1951BoundaryKernel a) (Set.Ioi R) :=
    (deBruijn1951BoundaryKernel_integrable ha).mono_set (Set.Ioi_subset_Ioi hR)
  have hHead : (∫ x in (1 : Real)..R, deBruijn1951BoundaryKernel a x) ≤ deBruijn1951Phi 1 * (R - 1) := by
    have hpoint : ∀ x ∈ Set.Icc (1 : Real) R, deBruijn1951BoundaryKernel a x ≤ deBruijn1951Phi 1 := by
      intro x hx
      have hphi := (deBruijn1951Phi_bounds hx.1).2
      have hexp : Real.exp (-a * x) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (show -a ≤ 0 by linarith) (show 0 ≤ x by linarith [hx.1]))
      unfold deBruijn1951BoundaryKernel
      exact (mul_le_mul_of_nonneg_left hphi (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left (deBruijn1951Phi_pos (by norm_num : (0 : Real) < 1)).le hexp)
    have h := intervalIntegral.integral_mono_on hR hHeadInt
      (g := fun _x : Real => deBruijn1951Phi 1) _root_.intervalIntegrable_const hpoint
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have hTail : a * (∫ x in Set.Ioi R, deBruijn1951BoundaryKernel a x) ≤
      deBruijn1951Phi R * Real.exp (-a * R) := by
    have hmajor := (exp_neg_integrableOn_Ioi R ha).const_mul (deBruijn1951Phi R)
    have hi := setIntegral_mono_on hTailInt hmajor measurableSet_Ioi
      (show ∀ x ∈ Set.Ioi R, deBruijn1951BoundaryKernel a x ≤ deBruijn1951Phi R * Real.exp (-a * x) from by
        intro x hx
        have hphi := deBruijn1951Phi_antitoneOn hR (hR.trans hx.le) hx.le
        have h := mul_le_mul_of_nonneg_left hphi (Real.exp_pos (-a * x)).le
        simpa only [deBruijn1951BoundaryKernel, mul_comm] using h)
    have h := mul_le_mul_of_nonneg_left hi ha.le
    rw [deBruijn1951_exp_tail_scaled ha] at h
    exact h
  have hsplit := intervalIntegral.integral_interval_add_Ioi' hHeadInt hTailInt
  unfold deBruijn1951BoundaryAverage
  rw [← hsplit, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hHead ha.le) hTail

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1RegularPartBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn1951NegativeTail_nonneg {v : Real} (hv : 0 ≤ v) : 0 ≤ deBruijn1951NegativeTail v := by
  unfold deBruijn1951NegativeTail
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (Real.exp_pos _).le (deBruijn1951Phi_pos (by linarith [hx.out] : 0 < x)).le

theorem deBruijn1951NegativeTail_le_phi {v : Real} (hv : 0 ≤ v) :
    deBruijn1951NegativeTail v ≤ deBruijn1951Phi 1 := by
  have h := deBruijn1951BoundaryAverage_upper (a := v + 1) (R := 1) (by linarith) le_rfl
  simp only [sub_self, mul_zero, zero_add, mul_one] at h
  change (v + 1) * deBruijn1951NegativeTail v ≤ deBruijn1951Phi 1 * Real.exp (-(v + 1)) at h
  have he : Real.exp (-(v + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hphi := deBruijn1951Phi_pos (x := 1) (by norm_num)
  have heMul := mul_le_mul_of_nonneg_left he hphi.le
  have hn := deBruijn1951NegativeTail_nonneg hv
  nlinarith

theorem deBruijnG1RegularPart_abs_bound {u b : Real} (hu : 1 < u) (hb : b ∈ Set.Icc (0 : Real) 1) :
    |deBruijnG1RegularPart u b| ≤ deBruijn1951NearBound (u + 1) + deBruijn1951Phi 1 := by
  have hM : |(u - 1 + b) + 1| ≤ u + 1 := by
    rw [show (u - 1 + b) + 1 = u + b by ring, abs_of_pos (show 0 < u + b by linarith [hb.1])]
    linarith [hb.2]
  have hnear := deBruijn1951NearIntegral_abs_le hM
  have hv : 0 ≤ u - 1 + b := by linarith [hb.1]
  have hneg : |deBruijn1951NegativeTail (u - 1 + b)| ≤ deBruijn1951Phi 1 := by
    rw [abs_of_nonneg (deBruijn1951NegativeTail_nonneg hv)]
    exact deBruijn1951NegativeTail_le_phi hv
  unfold deBruijnG1RegularPart
  calc
    _ ≤ |deBruijn1951NearIntegral (u - 1 + b)| + |deBruijn1951NegativeTail (u - 1 + b)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (deBruijn1951NearIntegral (u - 1 + b)) (-deBruijn1951NegativeTail (u - 1 + b))
    _ ≤ _ := add_le_add hnear hneg

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1RegularPartLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn_polynomial_exp_decay (n : Nat) {a : Real} (ha : 0 < a) :
    Tendsto (fun u : Real => u ^ n * Real.exp (-a * u)) atTop (nhds 0) := by
  have hs : Tendsto (fun u : Real => a * u) atTop atTop := tendsto_id.const_mul_atTop ha
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hs).div_const (a ^ n)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards with u
  simp only [Function.comp_apply, mul_pow, neg_mul]
  field_simp [pow_ne_zero n ha.ne']

def deBruijnG1RegularMajorant (u : Real) : Real :=
  (2 * u ^ 2 * Real.exp (-4 * u)) * (deBruijn1951NearBound (u + 1) + deBruijn1951Phi 1)

theorem deBruijnG1RegularMajorant_expand (u : Real) :
    deBruijnG1RegularMajorant u =
      4 * Real.exp (1 + Real.exp 1) * (u ^ 3 * Real.exp (-3 * u) + (1 + Real.exp 1) * (u ^ 2 * Real.exp (-3 * u))) +
        (2 * deBruijn1951Phi 1) * (u ^ 2 * Real.exp (-4 * u)) := by
  let c := 1 + Real.exp 1
  have he : Real.exp (-4 * u) * Real.exp (u + c) = Real.exp c * Real.exp (-3 * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hN : deBruijn1951NearBound (u + 1) = 2 * (u + c) * Real.exp (u + c) := by
    unfold deBruijn1951NearBound
    have harg : u + 1 + Real.exp 1 = u + c := by dsimp [c]; ring
    rw [harg]
  unfold deBruijnG1RegularMajorant
  rw [hN]
  calc
    _ = 4 * u ^ 2 * (u + c) * (Real.exp (-4 * u) * Real.exp (u + c)) +
        (2 * deBruijn1951Phi 1) * (u ^ 2 * Real.exp (-4 * u)) := by ring
    _ = 4 * u ^ 2 * (u + c) * (Real.exp c * Real.exp (-3 * u)) +
        (2 * deBruijn1951Phi 1) * (u ^ 2 * Real.exp (-4 * u)) := by rw [he]
    _ = _ := by dsimp [c]; ring

theorem tendsto_deBruijnG1RegularMajorant : Tendsto deBruijnG1RegularMajorant atTop (nhds 0) := by
  have h3 := deBruijn_polynomial_exp_decay 3 (a := (3 : Real)) (by norm_num)
  have h2 := deBruijn_polynomial_exp_decay 2 (a := (3 : Real)) (by norm_num)
  have h4 := deBruijn_polynomial_exp_decay 2 (a := (4 : Real)) (by norm_num)
  have h := ((h3.add (h2.const_mul (1 + Real.exp 1))).const_mul (4 * Real.exp (1 + Real.exp 1))).add
    (h4.const_mul (2 * deBruijn1951Phi 1))
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards with u
  exact (deBruijnG1RegularMajorant_expand u).symm

theorem tendsto_deBruijnG1_normalized_regular {b : Real} (hb : b ∈ Set.Icc (0 : Real) 1) :
    Tendsto (fun u : Real => deBruijnG1Normalizer u b * deBruijnG1RegularPart u b) atTop (nhds 0) := by
  apply squeeze_zero_norm' (a := deBruijnG1RegularMajorant) _ tendsto_deBruijnG1RegularMajorant
  filter_upwards [eventually_gt_atTop (1 : Real), eventually_deBruijnSaddleHeight_small] with u hu hH
  have hN : deBruijnG1Normalizer u b ≤ 2 * u ^ 2 * Real.exp (-4 * u) :=
    (deBruijnG1Normalizer_upper hu hb.1).trans (mul_le_mul_of_nonneg_left hH (by positivity))
  have hR := deBruijnG1RegularPart_abs_bound hu hb
  have hNpos := deBruijnG1Normalizer_pos hu b
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hNpos]
  exact mul_le_mul hN hR (abs_nonneg _) (by positivity)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1LeftTailLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem tendsto_deBruijnG1CurvatureFloor : Tendsto deBruijnG1CurvatureFloor atTop atTop :=
  tendsto_deBruijnSaddleCurvature.const_mul_atTop (Real.exp_pos (-1))

def deBruijnG1LeftMajorant (u : Real) : Real :=
  2 * u ^ 2 * Real.exp (-(Real.exp (-1) / 4) * u)

theorem tendsto_deBruijnG1LeftMajorant : Tendsto deBruijnG1LeftMajorant atTop (nhds 0) := by
  have h := (deBruijn_polynomial_exp_decay 2 (a := Real.exp (-1) / 4) (by positivity)).const_mul 2
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards with u
  unfold deBruijnG1LeftMajorant
  ring

theorem eventually_deBruijnG1_normalized_left_bound {b : Real} (hb : 0 ≤ b) :
    ∀ᶠ u : Real in atTop, |deBruijnG1Normalizer u b * deBruijnG1LeftTail u b| ≤ deBruijnG1LeftMajorant u := by
  filter_upwards [eventually_gt_atTop (1 : Real), tendsto_deBruijnSaddle.eventually_ge_atTop 2,
    tendsto_deBruijnG1CurvatureFloor.eventually_ge_atTop 1] with u hu hξ hm
  have hC := deBruijnSaddleCurvature_lower_half hu hξ
  have hmU : Real.exp (-1) * (u / 2) ≤ deBruijnG1CurvatureFloor u :=
    mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le
  have hE : Real.exp (-deBruijnG1CurvatureFloor u / 2) ≤ Real.exp (-(Real.exp (-1) / 4) * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hξ0 := (deBruijnSaddle_pos hu).le
  have hs0 := Real.sqrt_nonneg (deBruijnSaddleCurvature u)
  have hp : Real.sqrt (deBruijnSaddleCurvature u) * deBruijnSaddle u ≤ 2 * u ^ 2 := by
    have h := mul_le_mul (deBruijnSaddle_sqrt_le_parameter hu) (deBruijnSaddle_le_two_mul hu)
      hξ0 (show 0 ≤ u by linarith)
    nlinarith
  calc
    _ ≤ (Real.sqrt (deBruijnSaddleCurvature u) * deBruijnSaddle u * Real.exp (-deBruijnG1CurvatureFloor u / 2)) /
        deBruijnG1CurvatureFloor u := deBruijnG1_normalized_left_bound hu hξ hb
    _ ≤ Real.sqrt (deBruijnSaddleCurvature u) * deBruijnSaddle u * Real.exp (-deBruijnG1CurvatureFloor u / 2) :=
      div_le_self (by positivity) hm
    _ ≤ 2 * u ^ 2 * Real.exp (-(Real.exp (-1) / 4) * u) :=
      mul_le_mul hp hE (Real.exp_pos _).le (by positivity)
    _ = _ := rfl

theorem tendsto_deBruijnG1_normalized_left {b : Real} (hb : 0 ≤ b) :
    Tendsto (fun u : Real => deBruijnG1Normalizer u b * deBruijnG1LeftTail u b) atTop (nhds 0) := by
  apply squeeze_zero_norm' (a := deBruijnG1LeftMajorant) _ tendsto_deBruijnG1LeftMajorant
  simpa only [Real.norm_eq_abs] using eventually_deBruijnG1_normalized_left_bound hb

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1SaddleNormalized -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

theorem deBruijnG1_saddle_decomposition {u b : Real} (hu : 1 < u)
    (hξ : 2 ≤ deBruijnSaddle u) (hb : 0 ≤ b) :
    deBruijn1951G1 (u - 1 + b) = deBruijnG1LeftTail u b +
      (∫ x in Set.Ioi (deBruijnSaddle u - 1), deBruijnG1LaplaceDensity u b x) + deBruijnG1RegularPart u b := by
  rw [deBruijnG1_laplace_decomposition hu hb]
  have h := intervalIntegral.integral_interval_add_Ioi
    (deBruijnG1LaplaceDensity_integrable u b (by norm_num : (0 : Real) < 1))
    (deBruijnG1LaplaceDensity_integrable u b (by linarith : 0 < deBruijnSaddle u - 1))
  rw [← h]
  rfl

/-- Both original G1 integrals, with their original common saddle, including
the principal-value remainder and the whole left tail. -/
theorem tendsto_deBruijnG1_normalized {b : Real} (hb : b ∈ Set.Icc (0 : Real) 1) :
    Tendsto (fun u : Real => deBruijnG1Normalizer u b * deBruijn1951G1 (u - 1 + b))
      atTop (nhds (Real.sqrt (2 * Real.pi))) := by
  have h := ((tendsto_deBruijnG1_normalized_left hb.1).add (tendsto_deBruijnG1_central_integral hb)).add
    (tendsto_deBruijnG1_normalized_regular hb)
  simp only [zero_add, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real), tendsto_deBruijnSaddle.eventually_ge_atTop 2] with u hu hξ
  rw [deBruijnG1_saddle_decomposition hu hξ hb.1]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1SaddleEstimate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The two source main terms, b=1 in (2.10) and b=0 in (2.11).
In both cases the saddle and curvature are evaluated at u, not u-1. -/
def deBruijnG1SaddleMain (u b : Real) : Real :=
  Real.exp (-deBruijnRealSaddlePhase u (deBruijnSaddle u)) * Real.exp (b * deBruijnSaddle u) /
    deBruijnSaddle u * Real.sqrt (2 * Real.pi / deBruijnSaddleCurvature u)

theorem deBruijnG1SaddleMain_pos {u : Real} (hu : 1 < u) (b : Real) : 0 < deBruijnG1SaddleMain u b := by
  have hξ := deBruijnSaddle_pos hu
  have hC := deBruijnSaddleCurvature_pos u
  unfold deBruijnG1SaddleMain
  positivity

theorem deBruijnG1SaddleMain_normalized {u : Real} (hu : 1 < u) (b : Real) :
    deBruijnG1Normalizer u b * deBruijnG1SaddleMain u b = Real.sqrt (2 * Real.pi) := by
  have hξ := (deBruijnSaddle_pos hu).ne'
  have hs := (Real.sqrt_pos.mpr (deBruijnSaddleCurvature_pos u)).ne'
  have he : deBruijnSaddleHeight u * Real.exp (-b * deBruijnSaddle u) *
      Real.exp (-deBruijnRealSaddlePhase u (deBruijnSaddle u)) * Real.exp (b * deBruijnSaddle u) = 1 := by
    rw [deBruijnSaddleHeight_eq_phase]
    simp only [← Real.exp_add]
    rw [show deBruijnRealSaddlePhase u (deBruijnSaddle u) + -b * deBruijnSaddle u +
      -deBruijnRealSaddlePhase u (deBruijnSaddle u) + b * deBruijnSaddle u = 0 by ring, Real.exp_zero]
  unfold deBruijnG1Normalizer deBruijnG1SaddleMain
  rw [Real.sqrt_div (show 0 ≤ 2 * Real.pi by positivity) (deBruijnSaddleCurvature u)]
  calc
    _ = (deBruijnSaddleHeight u * Real.exp (-b * deBruijnSaddle u) *
        Real.exp (-deBruijnRealSaddlePhase u (deBruijnSaddle u)) * Real.exp (b * deBruijnSaddle u)) *
        (deBruijnSaddle u / deBruijnSaddle u) *
        (Real.sqrt (deBruijnSaddleCurvature u) / Real.sqrt (deBruijnSaddleCurvature u)) * Real.sqrt (2 * Real.pi) := by ring
    _ = _ := by rw [he, div_self hξ, div_self hs]; ring

theorem deBruijnG1_saddle_ratio_eq {u : Real} (hu : 1 < u) (b : Real) :
    deBruijn1951G1 (u - 1 + b) / deBruijnG1SaddleMain u b =
      (deBruijnG1Normalizer u b * deBruijn1951G1 (u - 1 + b)) / Real.sqrt (2 * Real.pi) := by
  rw [← deBruijnG1SaddleMain_normalized hu b]
  field_simp [(deBruijnG1Normalizer_pos hu b).ne', (deBruijnG1SaddleMain_pos hu b).ne']

theorem tendsto_deBruijnG1_saddle_ratio {b : Real} (hb : b ∈ Set.Icc (0 : Real) 1) :
    Tendsto (fun u : Real => deBruijn1951G1 (u - 1 + b) / deBruijnG1SaddleMain u b) atTop (nhds 1) := by
  have h := (tendsto_deBruijnG1_normalized hb).div_const (Real.sqrt (2 * Real.pi))
  rw [div_self (show Real.sqrt (2 * Real.pi) ≠ 0 by positivity)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  exact (deBruijnG1_saddle_ratio_eq hu b).symm

theorem deBruijnG1_saddle_asymptotic {b : Real} (hb : b ∈ Set.Icc (0 : Real) 1) :
    Asymptotics.IsEquivalent atTop (fun u : Real => deBruijn1951G1 (u - 1 + b)) (fun u => deBruijnG1SaddleMain u b) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_deBruijnG1_saddle_ratio hb)

/-- Literal display of de Bruijn 1951 (2.10). -/
theorem deBruijn1951_G1_saddle_formula :
    Tendsto (fun u : Real => deBruijn1951G1 u /
      (Real.exp (-(-u * deBruijnSaddle u + deBruijn1951ExpIntegral (deBruijnSaddle u))) *
        Real.exp (deBruijnSaddle u) / deBruijnSaddle u *
        Real.sqrt (2 * Real.pi / deBruijnSaddleCurvature u))) atTop (nhds 1) := by
  simpa only [sub_add_cancel, deBruijnG1SaddleMain, deBruijnRealSaddlePhase, one_mul] using
    (tendsto_deBruijnG1_saddle_ratio (b := 1) (by constructor <;> norm_num))

/-- Literal display of de Bruijn 1951 (2.11), retaining xi(u), not xi(u-1). -/
theorem deBruijn1951_G1_shifted_saddle_formula :
    Tendsto (fun u : Real => deBruijn1951G1 (u - 1) /
      (Real.exp (-(-u * deBruijnSaddle u + deBruijn1951ExpIntegral (deBruijnSaddle u))) /
        deBruijnSaddle u * Real.sqrt (2 * Real.pi / deBruijnSaddleCurvature u))) atTop (nhds 1) := by
  simpa only [add_zero, deBruijnG1SaddleMain, deBruijnRealSaddlePhase, zero_mul, Real.exp_zero, mul_one] using
    (tendsto_deBruijnG1_saddle_ratio (b := 0) (by constructor <;> norm_num))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1G1SaddleProducts -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1G1_saddle_main_product (u b : Real) :
    deBruijnF1SaddleMain u * deBruijnG1SaddleMain u b =
      Real.exp (b * deBruijnSaddle u) / (deBruijnSaddle u * deBruijnSaddleCurvature u) := by
  have he : deBruijnSaddleHeight u * Real.exp (-deBruijnRealSaddlePhase u (deBruijnSaddle u)) = 1 := by
    rw [deBruijnSaddleHeight_eq_phase, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs : Real.sqrt (2 * Real.pi / deBruijnSaddleCurvature u) ^ 2 = 2 * Real.pi / deBruijnSaddleCurvature u :=
    Real.sq_sqrt (div_nonneg (by positivity) (deBruijnSaddleCurvature_pos u).le)
  calc
    _ = (deBruijnSaddleHeight u * Real.exp (-deBruijnRealSaddlePhase u (deBruijnSaddle u))) *
        Real.exp (b * deBruijnSaddle u) / deBruijnSaddle u *
        (Real.sqrt (2 * Real.pi / deBruijnSaddleCurvature u) ^ 2) / (2 * Real.pi) := by
      unfold deBruijnF1SaddleMain deBruijnG1SaddleMain
      ring
    _ = _ := by rw [he, hs]; field_simp [Real.pi_ne_zero]

theorem deBruijnF1G1_product_identity {u : Real} (hu : 1 < u) (b : Real) :
    deBruijnF1 u * deBruijn1951G1 (u - 1 + b) =
      ((deBruijnF1 u / deBruijnF1SaddleMain u) * (deBruijn1951G1 (u - 1 + b) / deBruijnG1SaddleMain u b)) *
        (Real.exp (b * deBruijnSaddle u) / (deBruijnSaddle u * deBruijnSaddleCurvature u)) := by
  rw [← deBruijnF1G1_saddle_main_product]
  field_simp [(deBruijnF1SaddleMain_pos u).ne', (deBruijnG1SaddleMain_pos hu b).ne']

/-- First asymptotic equivalence in source (2.12), before taking its limit. -/
theorem deBruijnF1G1_product_asymptotic :
    Asymptotics.IsEquivalent atTop (fun u : Real => deBruijnF1 u * deBruijn1951G1 u)
      (fun u => Real.exp (deBruijnSaddle u) / (deBruijnSaddle u * deBruijnSaddleCurvature u)) := by
  have h := deBruijnF1_saddle_asymptotic.mul (deBruijnG1_saddle_asymptotic (b := 1) (by constructor <;> norm_num))
  change Asymptotics.IsEquivalent atTop (fun u : Real => deBruijnF1 u * deBruijn1951G1 (u - 1 + 1))
    (fun u : Real => deBruijnF1SaddleMain u * deBruijnG1SaddleMain u 1) at h
  simpa only [sub_add_cancel, deBruijnF1G1_saddle_main_product, one_mul] using h

theorem tendsto_deBruijnF1G1_product :
    Tendsto (fun u : Real => deBruijnF1 u * deBruijn1951G1 u) atTop (nhds 1) := by
  have h := (tendsto_deBruijnF1_saddle_ratio.mul
    (tendsto_deBruijnG1_saddle_ratio (b := 1) (by constructor <;> norm_num))).mul tendsto_deBruijnSaddle_normalization_factor
  simp only [one_mul, sub_add_cancel] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  simpa only [sub_add_cancel, one_mul] using (deBruijnF1G1_product_identity hu 1).symm

/-- Source (2.13) is used with its actual vanishing factor, not merely
with pointwise saddle limits for the separate functions. -/
theorem tendsto_deBruijnF1G1_shifted_product :
    Tendsto (fun u : Real => u * deBruijnF1 u * deBruijn1951G1 (u - 1)) atTop (nhds 0) := by
  have h := (tendsto_deBruijnF1_saddle_ratio.mul
    (tendsto_deBruijnG1_saddle_ratio (b := 0) (by constructor <;> norm_num))).mul tendsto_deBruijnSaddle_shifted_factor
  simp only [one_mul, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : Real)] with u hu
  have hid := deBruijnF1G1_product_identity hu 0
  simp only [add_zero, zero_mul, Real.exp_zero] at hid
  calc
    _ = u * (((deBruijnF1 u / deBruijnF1SaddleMain u) * (deBruijn1951G1 (u - 1) / deBruijnG1SaddleMain u 0)) *
        (1 / (deBruijnSaddle u * deBruijnSaddleCurvature u))) := by ring
    _ = u * (deBruijnF1 u * deBruijn1951G1 (u - 1)) := by rw [← hid]
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnComparisonErrorLimits -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The actual source comparison defect on printed page 30. -/
def deBruijnComparisonError (C u : Real) : Real := deBruijnF1 u - C * deBruijnRho u

theorem deBruijnComparisonError_ratio_limit {C : Real} (hC : 0 < C)
    (hInv : Tendsto (fun u : Real => deBruijnRho u / deBruijnF1 u) atTop (nhds (1 / C))) :
    Tendsto (fun u : Real => deBruijnComparisonError C u / deBruijnF1 u) atTop (nhds 0) := by
  have h := (tendsto_const_nhds (x := (1 : Real))).sub (hInv.const_mul C)
  have hv : 1 - C * (1 / C) = 0 := by field_simp; norm_num
  rw [hv] at h
  apply h.congr'
  filter_upwards [eventually_deBruijnF1_pos] with u hu
  unfold deBruijnComparisonError
  field_simp [hu.ne']

theorem deBruijnComparisonError_product_limit {C : Real} (hC : 0 < C)
    (hInv : Tendsto (fun u : Real => deBruijnRho u / deBruijnF1 u) atTop (nhds (1 / C))) :
    Tendsto (fun u : Real => deBruijnComparisonError C u * deBruijn1951G1 u) atTop (nhds 0) := by
  have h := (deBruijnComparisonError_ratio_limit hC hInv).mul tendsto_deBruijnF1G1_product
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_deBruijnF1_pos] with u hu
  field_simp [hu.ne']

theorem deBruijnComparisonError_shifted_product_limit {C : Real} (hC : 0 < C)
    (hInv : Tendsto (fun u : Real => deBruijnRho u / deBruijnF1 u) atTop (nhds (1 / C))) :
    Tendsto (fun u : Real => u * deBruijnComparisonError C u * deBruijn1951G1 (u - 1)) atTop (nhds 0) := by
  have h := (deBruijnComparisonError_ratio_limit hC hInv).mul tendsto_deBruijnF1G1_shifted_product
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_deBruijnF1_pos] with u hu
  field_simp [hu.ne']

end

end Erdos1212Kernel
end
