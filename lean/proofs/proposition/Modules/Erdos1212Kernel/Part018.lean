import Erdos1212Kernel.Part017
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Erdos1212Kernel.TaoPerronPoleBoundary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Set Complex


theorem tao_horizontal_inv_integral_eq_log_sub
    {a b Y : Real} (hY : Y ≠ 0) :
    (∫ u : Real in a..b,
        1 / (((u : Complex) - 1) + (Y : Complex) * I)) =
      Complex.log (((b : Complex) - 1) + (Y : Complex) * I) -
        Complex.log (((a : Complex) - 1) + (Y : Complex) * I) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u _hu
    have hinner : HasDerivAt
        (fun v : Real => ((v : Complex) - 1) + (Y : Complex) * I) 1 u := by
      have hc : HasDerivAt
          (fun z : Complex => (z - 1) + (Y : Complex) * I) 1 (u : Complex) := by
        exact ((hasDerivAt_id (x := (u : Complex))).sub_const 1).add_const
          ((Y : Complex) * I)
      exact hc.comp_ofReal
    have hslit : ((u : Complex) - 1) + (Y : Complex) * I ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      simpa using hY
    simpa only [one_div] using hinner.clog_real hslit
  · apply ContinuousOn.intervalIntegrable
    intro u _hu
    have hne : ((u : Complex) - 1) + (Y : Complex) * I ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      exact hY him
    have hnum : ContinuousAt (fun _ : Real => (1 : Complex)) u := continuousAt_const
    have hden : ContinuousAt
        (fun v : Real => ((v : Complex) - 1) + (Y : Complex) * I) u := by
      fun_prop
    exact (hnum.div hden hne).continuousWithinAt

theorem tao_vertical_inv_integral_eq_log_sub
    {A a b : Real} (hA : 1 < A) :
    I * (∫ v : Real in a..b,
        1 / (((A : Complex) - 1) + (v : Complex) * I)) =
      Complex.log (((A : Complex) - 1) + (b : Complex) * I) -
        Complex.log (((A : Complex) - 1) + (a : Complex) * I) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro v _hv
    have hinner : HasDerivAt
        (fun t : Real => ((A : Complex) - 1) + (t : Complex) * I) I v := by
      have hc : HasDerivAt
          (fun z : Complex => ((A : Complex) - 1) + z * I) I (v : Complex) := by
        simpa only [Pi.add_apply, id_eq, zero_add, one_mul] using!
          (((hasDerivAt_const (x := (v : Complex)) (c := (A : Complex))).sub_const 1).add
            ((hasDerivAt_id (x := (v : Complex))).mul_const I))
      exact hc.comp_ofReal
    have hslit : ((A : Complex) - 1) + (v : Complex) * I ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp
      linarith
    convert hinner.clog_real hslit using 1 <;> ring
  · apply ContinuousOn.intervalIntegrable
    intro v _hv
    have hne : ((A : Complex) - 1) + (v : Complex) * I ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hnum : ContinuousAt (fun _ : Real => (1 : Complex)) v := continuousAt_const
    have hden : ContinuousAt
        (fun t : Real => ((A : Complex) - 1) + (t : Complex) * I) v := by
      fun_prop
    exact ((continuousAt_const.mul (hnum.div hden hne))).continuousWithinAt

theorem tao_vertical_inv_integral_negBranch_eq_log_sub
    {A a b : Real} (hA : A < 1) :
    I * (∫ v : Real in a..b,
        1 / (((A : Complex) - 1) + (v : Complex) * I)) =
      Complex.log (-(((A : Complex) - 1) + (b : Complex) * I)) -
        Complex.log (-(((A : Complex) - 1) + (a : Complex) * I)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro v _hv
    have horiginal : HasDerivAt
        (fun t : Real => ((A : Complex) - 1) + (t : Complex) * I) I v := by
      have hc : HasDerivAt
          (fun z : Complex => ((A : Complex) - 1) + z * I) I (v : Complex) := by
        simpa only [Pi.add_apply, id_eq, zero_add, one_mul] using!
          (((hasDerivAt_const (x := (v : Complex)) (c := (A : Complex))).sub_const 1).add
            ((hasDerivAt_id (x := (v : Complex))).mul_const I))
      exact hc.comp_ofReal
    have hinner : HasDerivAt
        (fun t : Real => -(((A : Complex) - 1) + (t : Complex) * I)) (-I) v :=
      horiginal.neg
    have hslit : -(((A : Complex) - 1) + (v : Complex) * I) ∈
        Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp
      linarith
    convert hinner.clog_real hslit using 1 <;> field_simp <;> ring
  · apply ContinuousOn.intervalIntegrable
    intro v _hv
    have hne : ((A : Complex) - 1) + (v : Complex) * I ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hnum : ContinuousAt (fun _ : Real => (1 : Complex)) v := continuousAt_const
    have hden : ContinuousAt
        (fun t : Real => ((A : Complex) - 1) + (t : Complex) * I) v := by
      fun_prop
    exact ((continuousAt_const.mul (hnum.div hden hne))).continuousWithinAt

theorem complex_log_neg_eq_log_add_pi_mul_I_of_im_neg
    {z : Complex} (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z + (Real.pi : Complex) * I := by
  apply Complex.ext
  · simp only [Complex.log_re, Complex.neg_re, norm_neg, add_re,
      mul_re, Complex.ofReal_re, I_re, Complex.ofReal_im, I_im]
    ring
  · simp only [Complex.log_im, Complex.neg_im, add_im,
      mul_im, Complex.ofReal_re, I_im, Complex.ofReal_im, I_re]
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
    ring

theorem complex_log_neg_eq_log_sub_pi_mul_I_of_im_pos
    {z : Complex} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z - (Real.pi : Complex) * I := by
  apply Complex.ext
  · simp only [Complex.log_re, Complex.neg_re, norm_neg, sub_re,
      mul_re, Complex.ofReal_re, I_re, Complex.ofReal_im, I_im]
    ring
  · simp only [Complex.log_im, Complex.neg_im, sub_im,
      mul_im, Complex.ofReal_re, I_im, Complex.ofReal_im, I_re]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
    ring

theorem tao_rectangle_inv_sub_one_boundary_eq_two_pi_I
    {β σ T : Real} (hβ : β < 1) (hσ : 1 < σ) (hT : 0 < T) :
    (∫ u : Real in β..σ,
        1 / (((u : Complex) - 1) + ((-T : Real) : Complex) * I)) -
      (∫ u : Real in β..σ,
        1 / (((u : Complex) - 1) + (T : Complex) * I)) +
      I * (∫ v : Real in (-T)..T,
        1 / (((σ : Complex) - 1) + (v : Complex) * I)) -
      I * (∫ v : Real in (-T)..T,
        1 / (((β : Complex) - 1) + (v : Complex) * I)) =
      2 * (Real.pi : Complex) * I := by
  have hbottom := tao_horizontal_inv_integral_eq_log_sub
    (a := β) (b := σ) (Y := -T) (neg_ne_zero.mpr hT.ne')
  have htop := tao_horizontal_inv_integral_eq_log_sub
    (a := β) (b := σ) (Y := T) hT.ne'
  have hright := tao_vertical_inv_integral_eq_log_sub
    (A := σ) (a := -T) (b := T) hσ
  have hleft := tao_vertical_inv_integral_negBranch_eq_log_sub
    (A := β) (a := -T) (b := T) hβ
  rw [hbottom, htop, hright, hleft]
  let Lb : Complex := ((β : Complex) - 1) + ((-T : Real) : Complex) * I
  let Lt : Complex := ((β : Complex) - 1) + (T : Complex) * I
  have hLbIm : Lb.im < 0 := by simp [Lb, hT]
  have hLtIm : 0 < Lt.im := by simp [Lt, hT]
  have hlogb := complex_log_neg_eq_log_add_pi_mul_I_of_im_neg hLbIm
  have hlogt := complex_log_neg_eq_log_sub_pi_mul_I_of_im_pos hLtIm
  change Complex.log (((σ : Complex) - 1) + ((-T : Real) : Complex) * I) -
      Complex.log Lb -
      (Complex.log (((σ : Complex) - 1) + (T : Complex) * I) -
        Complex.log Lt) +
      (Complex.log (((σ : Complex) - 1) + (T : Complex) * I) -
        Complex.log (((σ : Complex) - 1) + ((-T : Real) : Complex) * I)) -
      (Complex.log (-Lt) - Complex.log (-Lb)) =
        2 * (Real.pi : Complex) * I
  rw [hlogb, hlogt]
  ring

theorem tao_rectangle_const_mul_inv_sub_one_boundary
    {β σ T : Real} (c : Complex)
    (hβ : β < 1) (hσ : 1 < σ) (hT : 0 < T) :
    (∫ u : Real in β..σ,
        c * (1 / (((u : Complex) - 1) + ((-T : Real) : Complex) * I))) -
      (∫ u : Real in β..σ,
        c * (1 / (((u : Complex) - 1) + (T : Complex) * I))) +
      I * (∫ v : Real in (-T)..T,
        c * (1 / (((σ : Complex) - 1) + (v : Complex) * I))) -
      I * (∫ v : Real in (-T)..T,
        c * (1 / (((β : Complex) - 1) + (v : Complex) * I))) =
      c * (2 * (Real.pi : Complex) * I) := by
  simp_rw [intervalIntegral.integral_const_mul]
  have hbase := tao_rectangle_inv_sub_one_boundary_eq_two_pi_I hβ hσ hT
  linear_combination c * hbase

theorem intervalIntegrable_tao_horizontal_const_mul_inv
    {a b Y : Real} (c : Complex) (hY : Y ≠ 0) :
    IntervalIntegrable (fun u : Real =>
      c * (1 / (((u : Complex) - 1) + (Y : Complex) * I))) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro u _hu
  have hne : ((u : Complex) - 1) + (Y : Complex) * I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hY him
  have hnum : ContinuousAt (fun _ : Real => (1 : Complex)) u := continuousAt_const
  have hden : ContinuousAt
      (fun v : Real => ((v : Complex) - 1) + (Y : Complex) * I) u := by
    fun_prop
  exact (continuousWithinAt_const.mul
    (hnum.div hden hne).continuousWithinAt)

theorem intervalIntegrable_tao_vertical_const_mul_inv
    {a b A : Real} (c : Complex) (hA : A ≠ 1) :
    IntervalIntegrable (fun v : Real =>
      c * (1 / (((A : Complex) - 1) + (v : Complex) * I))) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro v _hv
  have hne : ((A : Complex) - 1) + (v : Complex) * I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    exact hA (by linarith)
  have hnum : ContinuousAt (fun _ : Real => (1 : Complex)) v := continuousAt_const
  have hden : ContinuousAt
      (fun t : Real => ((A : Complex) - 1) + (t : Complex) * I) v := by
    fun_prop
  exact (continuousWithinAt_const.mul
    (hnum.div hden hne).continuousWithinAt)

theorem taoPerron_decomposed_rectangle_boundary
    {β σ T x : Real} (hβ0 : 0 < β) (hβ : β < 1) (hσ : 1 < σ)
    (hT : 0 < T) (hx : 0 < x)
    (hzero : ∀ s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T,
      s = 1 ∨ riemannZeta s ≠ 0) :
    (∫ u : Real in β..σ,
        (x : Complex) / 2 *
            (1 / (((u : Complex) - 1) + ((-T : Real) : Complex) * I)) +
          taoPerronHolomorphicRemainder x
            ((u : Complex) + ((-T : Real) : Complex) * I)) -
      (∫ u : Real in β..σ,
        (x : Complex) / 2 *
            (1 / (((u : Complex) - 1) + (T : Complex) * I)) +
          taoPerronHolomorphicRemainder x
            ((u : Complex) + (T : Complex) * I)) +
      I * (∫ v : Real in (-T)..T,
        (x : Complex) / 2 *
            (1 / (((σ : Complex) - 1) + (v : Complex) * I)) +
          taoPerronHolomorphicRemainder x
            ((σ : Complex) + (v : Complex) * I)) -
      I * (∫ v : Real in (-T)..T,
        (x : Complex) / 2 *
            (1 / (((β : Complex) - 1) + (v : Complex) * I)) +
          taoPerronHolomorphicRemainder x
            ((β : Complex) + (v : Complex) * I)) =
      (x : Complex) * (Real.pi : Complex) * I := by
  have hβσ : β ≤ σ := hβ.le.trans hσ.le
  have hT0 : 0 ≤ T := hT.le
  have hcont := continuousOn_taoPerronHolomorphicRemainder_rectangle
    (β := β) (σ := σ) (T := T) hβ0 hx hzero
  have hRb : IntervalIntegrable (fun u : Real =>
      taoPerronHolomorphicRemainder x
        ((u : Complex) + ((-T : Real) : Complex) * I)) volume β σ := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.comp (by fun_prop)
    intro u hu
    rw [Set.uIcc_of_le hβσ] at hu
    rw [Complex.mem_reProdIm]
    simpa using (show u ∈ Set.Icc β σ ∧ -T ≤ -T ∧ -T ≤ T from
      ⟨hu, le_rfl, neg_le_self hT0⟩)
  have hRt : IntervalIntegrable (fun u : Real =>
      taoPerronHolomorphicRemainder x
        ((u : Complex) + (T : Complex) * I)) volume β σ := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.comp (by fun_prop)
    intro u hu
    rw [Set.uIcc_of_le hβσ] at hu
    rw [Complex.mem_reProdIm]
    simpa using (show u ∈ Set.Icc β σ ∧ -T ≤ T ∧ T ≤ T from
      ⟨hu, neg_le_self hT0, le_rfl⟩)
  have hRr : IntervalIntegrable (fun v : Real =>
      taoPerronHolomorphicRemainder x
        ((σ : Complex) + (v : Complex) * I)) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.comp (by fun_prop)
    intro v hv
    rw [Set.uIcc_of_le (neg_le_self hT0)] at hv
    rw [Complex.mem_reProdIm]
    simpa using (show β ≤ σ ∧ σ ≤ σ ∧ v ∈ Set.Icc (-T) T from
      ⟨hβσ, le_rfl, hv⟩)
  have hRl : IntervalIntegrable (fun v : Real =>
      taoPerronHolomorphicRemainder x
        ((β : Complex) + (v : Complex) * I)) volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.comp (by fun_prop)
    intro v hv
    rw [Set.uIcc_of_le (neg_le_self hT0)] at hv
    rw [Complex.mem_reProdIm]
    simpa using (show β ≤ β ∧ β ≤ σ ∧ v ∈ Set.Icc (-T) T from
      ⟨le_rfl, hβσ, hv⟩)
  have hPb := intervalIntegrable_tao_horizontal_const_mul_inv
    ((x : Complex) / 2) (a := β) (b := σ) (Y := -T)
      (neg_ne_zero.mpr hT.ne')
  have hPt := intervalIntegrable_tao_horizontal_const_mul_inv
    ((x : Complex) / 2) (a := β) (b := σ) (Y := T) hT.ne'
  have hPr := intervalIntegrable_tao_vertical_const_mul_inv
    ((x : Complex) / 2) (a := -T) (b := T) (A := σ) hσ.ne'
  have hPl := intervalIntegrable_tao_vertical_const_mul_inv
    ((x : Complex) / 2) (a := -T) (b := T) (A := β) hβ.ne
  rw [intervalIntegral.integral_add hPb hRb,
    intervalIntegral.integral_add hPt hRt,
    intervalIntegral.integral_add hPr hRr,
    intervalIntegral.integral_add hPl hRl]
  have hpole := tao_rectangle_const_mul_inv_sub_one_boundary
    ((x : Complex) / 2) hβ hσ hT
  have hrem := taoPerronHolomorphicRemainder_rectangle_boundary_eq_zero
    hβ0 hβσ hT0 hx hzero
  linear_combination hpole + hrem

def taoPerronFullIntegrand (x : Real) (s : Complex) : Complex :=
  taoZetaLogDerivative s * taoPerronAnalyticFactor x s

theorem taoPerronFullIntegrand_rectangle_boundary
    {β σ T x : Real} (hβ0 : 0 < β) (hβ : β < 1) (hσ : 1 < σ)
    (hT : 0 < T) (hx : 0 < x)
    (hzero : ∀ s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T,
      s = 1 ∨ riemannZeta s ≠ 0) :
    (∫ u : Real in β..σ,
        taoPerronFullIntegrand x
          ((u : Complex) + ((-T : Real) : Complex) * I)) -
      (∫ u : Real in β..σ,
        taoPerronFullIntegrand x
          ((u : Complex) + (T : Complex) * I)) +
      I * (∫ v : Real in (-T)..T,
        taoPerronFullIntegrand x
          ((σ : Complex) + (v : Complex) * I)) -
      I * (∫ v : Real in (-T)..T,
        taoPerronFullIntegrand x
          ((β : Complex) + (v : Complex) * I)) =
      (x : Complex) * (Real.pi : Complex) * I := by
  have hβσ : β ≤ σ := hβ.le.trans hσ.le
  have hT0 : 0 ≤ T := hT.le
  have hdecomp {s : Complex}
      (hmem : s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T) (hs : s ≠ 1) :
      taoPerronFullIntegrand x s =
        ((x : Complex) / 2) / (s - 1) +
          taoPerronHolomorphicRemainder x s := by
    unfold taoPerronFullIntegrand
    exact taoPerron_full_integrand_decomposition hs
      ((hzero s hmem).resolve_left hs)
  have hbottom (u : Real) (hu : u ∈ Set.Icc β σ) :
      taoPerronFullIntegrand x
          ((u : Complex) + ((-T : Real) : Complex) * I) =
        (x : Complex) / 2 *
            (1 / (((u : Complex) - 1) + ((-T : Real) : Complex) * I)) +
          taoPerronHolomorphicRemainder x
            ((u : Complex) + ((-T : Real) : Complex) * I) := by
    let s : Complex := (u : Complex) + ((-T : Real) : Complex) * I
    have hs : s ≠ 1 := by
      intro hs
      have him := congrArg Complex.im hs
      simp [s] at him
      linarith
    have hmem : s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T := by
      rw [Complex.mem_reProdIm]
      simp only [s, add_re, Complex.ofReal_re, mul_re, I_re, Complex.ofReal_im,
        I_im, mul_zero, zero_mul, sub_zero, add_zero, Set.mem_Icc, add_im,
        mul_im, mul_one, zero_add]
      exact ⟨hu, le_rfl, neg_le_self hT0⟩
    have hd := hdecomp hmem hs
    rw [show s - 1 = ((u : Complex) - 1) + ((-T : Real) : Complex) * I by
      simp [s]; ring] at hd
    simpa only [s, div_eq_mul_inv, one_div, one_mul] using hd
  have htop (u : Real) (hu : u ∈ Set.Icc β σ) :
      taoPerronFullIntegrand x ((u : Complex) + (T : Complex) * I) =
        (x : Complex) / 2 *
            (1 / (((u : Complex) - 1) + (T : Complex) * I)) +
          taoPerronHolomorphicRemainder x
            ((u : Complex) + (T : Complex) * I) := by
    let s : Complex := (u : Complex) + (T : Complex) * I
    have hs : s ≠ 1 := by
      intro hs
      have him := congrArg Complex.im hs
      simp [s] at him
      linarith
    have hmem : s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T := by
      rw [Complex.mem_reProdIm]
      simp only [s, add_re, Complex.ofReal_re, mul_re, I_re, Complex.ofReal_im,
        I_im, mul_zero, zero_mul, sub_zero, add_zero, Set.mem_Icc, add_im,
        mul_im, mul_one, zero_add]
      exact ⟨hu, neg_le_self hT0, le_rfl⟩
    have hd := hdecomp hmem hs
    rw [show s - 1 = ((u : Complex) - 1) + (T : Complex) * I by
      simp [s]; ring] at hd
    simpa only [s, div_eq_mul_inv, one_div, one_mul] using hd
  have hright (v : Real) (hv : v ∈ Set.Icc (-T) T) :
      taoPerronFullIntegrand x ((σ : Complex) + (v : Complex) * I) =
        (x : Complex) / 2 *
            (1 / (((σ : Complex) - 1) + (v : Complex) * I)) +
          taoPerronHolomorphicRemainder x
            ((σ : Complex) + (v : Complex) * I) := by
    let s : Complex := (σ : Complex) + (v : Complex) * I
    have hs : s ≠ 1 := by
      intro hs
      have hre := congrArg Complex.re hs
      simp [s] at hre
      linarith
    have hmem : s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T := by
      rw [Complex.mem_reProdIm]
      simp only [s, add_re, Complex.ofReal_re, mul_re, I_re, Complex.ofReal_im,
        I_im, mul_zero, zero_mul, sub_zero, add_zero, Set.mem_Icc, add_im,
        mul_im, mul_one, zero_add]
      exact ⟨⟨hβσ, le_rfl⟩, hv⟩
    have hd := hdecomp hmem hs
    rw [show s - 1 = ((σ : Complex) - 1) + (v : Complex) * I by
      simp [s]; ring] at hd
    simpa only [s, div_eq_mul_inv, one_div, one_mul] using hd
  have hleft (v : Real) (hv : v ∈ Set.Icc (-T) T) :
      taoPerronFullIntegrand x ((β : Complex) + (v : Complex) * I) =
        (x : Complex) / 2 *
            (1 / (((β : Complex) - 1) + (v : Complex) * I)) +
          taoPerronHolomorphicRemainder x
            ((β : Complex) + (v : Complex) * I) := by
    let s : Complex := (β : Complex) + (v : Complex) * I
    have hs : s ≠ 1 := by
      intro hs
      have hre := congrArg Complex.re hs
      simp [s] at hre
      linarith
    have hmem : s ∈ Set.Icc β σ ×ℂ Set.Icc (-T) T := by
      rw [Complex.mem_reProdIm]
      simp only [s, add_re, Complex.ofReal_re, mul_re, I_re, Complex.ofReal_im,
        I_im, mul_zero, zero_mul, sub_zero, add_zero, Set.mem_Icc, add_im,
        mul_im, mul_one, zero_add]
      exact ⟨⟨le_rfl, hβσ⟩, hv⟩
    have hd := hdecomp hmem hs
    rw [show s - 1 = ((β : Complex) - 1) + (v : Complex) * I by
      simp [s]; ring] at hd
    simpa only [s, div_eq_mul_inv, one_div, one_mul] using hd
  rw [intervalIntegral.integral_congr (fun u hu => hbottom u (by
      simpa only [Set.uIcc_of_le hβσ] using hu)),
    intervalIntegral.integral_congr (fun u hu => htop u (by
      simpa only [Set.uIcc_of_le hβσ] using hu)),
    intervalIntegral.integral_congr (fun v hv => hright v (by
      simpa only [Set.uIcc_of_le (neg_le_self hT0)] using hv)),
    intervalIntegral.integral_congr (fun v hv => hleft v (by
      simpa only [Set.uIcc_of_le (neg_le_self hT0)] using hv))]
  exact taoPerron_decomposed_rectangle_boundary hβ0 hβ hσ hT hx hzero

theorem exists_taoPerronFullIntegrand_zero_free_rectangle_boundary :
    ∃ c : Real, 0 < c ∧
      ∀ H β σ T x : Real,
        0 ≤ H → 0 < T → T ≤ H →
        0 < β → β < 1 → 1 < σ → 0 < x →
        1 - c / Real.log (3 + H) < β →
        (∫ u : Real in β..σ,
            taoPerronFullIntegrand x
              ((u : Complex) + ((-T : Real) : Complex) * I)) -
          (∫ u : Real in β..σ,
            taoPerronFullIntegrand x
              ((u : Complex) + (T : Complex) * I)) +
          I * (∫ v : Real in (-T)..T,
            taoPerronFullIntegrand x
              ((σ : Complex) + (v : Complex) * I)) -
          I * (∫ v : Real in (-T)..T,
            taoPerronFullIntegrand x
              ((β : Complex) + (v : Complex) * I)) =
          (x : Complex) * (Real.pi : Complex) * I := by
  obtain ⟨c, hc, hzero⟩ := exists_taoZeta_zero_free_closed_rectangles
  refine ⟨c, hc, ?_⟩
  intro H β σ T x hH hT hTH hβ0 hβ hσ hx hstrip
  apply taoPerronFullIntegrand_rectangle_boundary hβ0 hβ hσ hT hx
  intro s hs
  exact Or.inr (hzero H β σ T hH hT.le hTH hstrip (hβ.le.trans hσ.le) s hs)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoBorelOffCenter -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric Set


theorem norm_deriv_le_twenty_four_mul_div_of_re_le_of_mem_third
    {H : Complex → Complex} {c z : Complex} {R M : Real}
    (hR : 0 < R) (hM : 0 < M)
    (hH : DifferentiableOn Complex H (ball c R))
    (hHc : H c = 0)
    (hRe : ∀ w ∈ ball c R, (H w).re ≤ M)
    (hz : z ∈ ball c (R / 3)) :
    ‖deriv H z‖ ≤ 24 * M / R := by
  let F : Complex → Complex := fun w => H (c + w)
  have hmem {w : Complex} (hw : w ∈ ball 0 R) : c + w ∈ ball c R := by
    rw [mem_ball, Complex.dist_eq]
    simpa using (mem_ball_zero_iff.mp hw)
  have hF : DifferentiableOn Complex F (ball 0 R) := by
    intro w hw
    have houter := (hH (c + w) (hmem hw)).differentiableAt
      (isOpen_ball.mem_nhds (hmem hw))
    exact (houter.comp w (by fun_prop : DifferentiableAt Complex (fun x => c + x) w)).differentiableWithinAt
  have hFmaps : MapsTo F (ball 0 R) {w | w.re ≤ M} := by
    intro w hw
    exact hRe (c + w) (hmem hw)
  have hF0 : F 0 = 0 := by simp [F, hHc]
  have hFbound : ∀ w ∈ ball 0 (R / 2), ‖F w‖ ≤ 2 * M := by
    intro w hw
    have hwR : w ∈ ball 0 R := (ball_subset_ball (by linarith)) hw
    have hb := Complex.borelCaratheodory_zero hM hF hFmaps hR hwR hF0
    have hwnorm : ‖w‖ < R / 2 := mem_ball_zero_iff.mp hw
    have hden : 0 < R - ‖w‖ := by linarith
    have hbound : 2 * M * ‖w‖ / (R - ‖w‖) ≤ 2 * M := by
      apply (div_le_iff₀ hden).2
      nlinarith
    simpa only [hF0, dist_zero_right] using hb.trans hbound
  let w0 : Complex := z - c
  have hw0 : w0 ∈ ball 0 (R / 3) := by
    rw [mem_ball_zero_iff]
    have hzc := mem_ball.mp hz
    simpa only [w0, Complex.dist_eq, norm_sub_rev] using hzc
  have hlocal : ball w0 (R / 6) ⊆ ball 0 (R / 2) := by
    intro w hw
    rw [mem_ball] at hw ⊢
    calc
      dist w 0 ≤ dist w w0 + dist w0 0 := dist_triangle _ _ _
      _ < R / 6 + R / 3 := add_lt_add hw (mem_ball.mp hw0)
      _ = R / 2 := by ring
  have hlocalDiff : DifferentiableOn Complex F (ball w0 (R / 6)) :=
    hF.mono (hlocal.trans (ball_subset_ball (by linarith)))
  have hw0half : w0 ∈ ball 0 (R / 2) :=
    (ball_subset_ball (by linarith)) hw0
  have hlocalMaps : MapsTo F (ball w0 (R / 6))
      (closedBall (F w0) (4 * M)) := by
    intro w hw
    rw [mem_closedBall, Complex.dist_eq]
    calc
      ‖F w - F w0‖ ≤ ‖F w‖ + ‖F w0‖ := norm_sub_le _ _
      _ ≤ 2 * M + 2 * M := add_le_add (hFbound w (hlocal hw))
        (hFbound w0 hw0half)
      _ = 4 * M := by ring
  have hr : 0 < R / 6 := by positivity
  have hs := Complex.norm_deriv_le_div_of_mapsTo_ball
    hlocalDiff hlocalMaps hr
  have hzR : z ∈ ball c R :=
    (ball_subset_ball (by linarith : R / 3 ≤ R)) hz
  have hFderiv : HasDerivAt F (deriv H z) w0 := by
    have hHat := (hH z hzR).differentiableAt (isOpen_ball.mem_nhds hzR)
    have hcz : c + w0 = z := by
      dsimp [w0]
      ring
    have houter : HasDerivAt H (deriv H z) (c + w0) := by
      rw [hcz]
      exact hHat.hasDerivAt
    have hshift : HasDerivAt (fun x : Complex => c + x) 1 w0 := by
      simpa only [add_comm] using! (hasDerivAt_id w0).const_add c
    have hcomp := houter.comp w0 hshift
    simpa only [F, mul_one] using! hcomp
  rw [hFderiv.deriv] at hs
  exact hs.trans_eq (by field_simp; ring)

theorem norm_logDeriv_le_twenty_four_mul_div_of_log_norm_sub_le_of_mem_third
    {g : Complex → Complex} {c z : Complex} {R M : Real}
    (hR : 0 < R) (hM : 0 < M)
    (hg : DifferentiableOn Complex g (ball c R))
    (hgn : ∀ w ∈ ball c R, g w ≠ 0)
    (hlogNorm : ∀ w ∈ ball c R,
      Real.log ‖g w‖ - Real.log ‖g c‖ ≤ M)
    (hz : z ∈ ball c (R / 3)) :
    ‖logDeriv g z‖ ≤ 24 * M / R := by
  obtain ⟨H, hHc, hH, hHre⟩ :=
    exists_normalizedAnalyticLogOn_ball_with_re hR hg hgn
  have hHdiff : DifferentiableOn Complex H (ball c R) := by
    intro w hw
    exact (hH w hw).differentiableAt.differentiableWithinAt
  have hbound := norm_deriv_le_twenty_four_mul_div_of_re_le_of_mem_third
    hR hM hHdiff hHc
      (fun w hw => (hHre w hw).le.trans (hlogNorm w hw)) hz
  have hzR : z ∈ ball c R :=
    (ball_subset_ball (by linarith : R / 3 ≤ R)) hz
  rw [(hH z hzR).deriv] at hbound
  exact hbound

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronKernelBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Complex


theorem norm_taoPerronAnalyticFactor_eq
    {x : Real} (hx : 0 < x) (s : Complex) :
    ‖taoPerronAnalyticFactor x s‖ =
      x ^ s.re * ‖taoRieszMellinKernel s‖ := by
  unfold taoPerronAnalyticFactor
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

theorem norm_taoRieszMellinKernel_vertical_le
    {σ t : Real} (hσ : 0 < σ) :
    ‖taoRieszMellinKernel ((σ : Complex) + (t : Complex) * I)‖ ≤
      1 / (σ ^ 2 + t ^ 2) := by
  let z : Complex := (σ : Complex) + (t : Complex) * I
  have hzNormSq : ‖z‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm]
    simp [z, normSq_apply]
    ring
  have hplus : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg z) (norm_nonneg (z + 1))).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [z, normSq_apply]
    nlinarith
  have hz : z ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    simp [z] at hre
    linarith
  have hz1 : z + 1 ≠ 0 := by
    intro hz1
    have hre := congrArg Complex.re hz1
    simp [z] at hre
    linarith
  have hdenpos : 0 < ‖z‖ * ‖z + 1‖ := by positivity
  unfold taoRieszMellinKernel
  rw [norm_div, norm_one, norm_mul]
  exact one_div_le_one_div_of_le (by positivity : 0 < σ ^ 2 + t ^ 2) (calc
    σ ^ 2 + t ^ 2 = ‖z‖ ^ 2 := hzNormSq.symm
    _ ≤ ‖z‖ * ‖z + 1‖ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hplus (norm_nonneg z))

theorem norm_taoRieszMellinKernel_le_inv_im_sq
    {s : Complex} (him : s.im ≠ 0) :
    ‖taoRieszMellinKernel s‖ ≤ 1 / s.im ^ 2 := by
  have hs : s ≠ 0 := by
    intro hs
    subst s
    simp at him
  have hs1 : s + 1 ≠ 0 := by
    intro hs1
    have hi := congrArg Complex.im hs1
    simp at hi
    exact him hi
  have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : |s.im| ≤ ‖s + 1‖ := by
    simpa using Complex.abs_im_le_norm (s + 1)
  have hden : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  unfold taoRieszMellinKernel
  rw [norm_div, norm_one, norm_mul]
  exact one_div_le_one_div_of_le (sq_pos_of_ne_zero him) hden

theorem norm_taoPerronAnalyticFactor_vertical_le
    {x σ t : Real} (hx : 0 < x) (hσ : 0 < σ) :
    ‖taoPerronAnalyticFactor x ((σ : Complex) + (t : Complex) * I)‖ ≤
      x ^ σ * (1 / (σ ^ 2 + t ^ 2)) := by
  rw [norm_taoPerronAnalyticFactor_eq hx]
  simp only [add_re, Complex.ofReal_re, mul_re, Complex.ofReal_im, I_re,
    I_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_le_mul_of_nonneg_left
    (norm_taoRieszMellinKernel_vertical_le hσ) (Real.rpow_nonneg hx.le _)

theorem norm_taoPerronAnalyticFactor_horizontal_le
    {x u T : Real} (hx : 0 < x) (hT : T ≠ 0) :
    ‖taoPerronAnalyticFactor x ((u : Complex) + (T : Complex) * I)‖ ≤
      x ^ u * (1 / T ^ 2) := by
  rw [norm_taoPerronAnalyticFactor_eq hx]
  simp only [add_re, Complex.ofReal_re, mul_re, Complex.ofReal_im, I_re,
    I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hk := norm_taoRieszMellinKernel_le_inv_im_sq
    (s := ((u : Complex) + (T : Complex) * I)) (by simpa using hT)
  simp only [add_im, Complex.ofReal_im, mul_im, Complex.ofReal_re, I_im,
    I_re, zero_mul, mul_one, zero_add, add_zero] at hk
  exact mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hx.le _)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaPoleRemovedBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem norm_taoZetaPoleRemoved_le_of_ne_one
    {s : Complex} (hs : s ≠ 1) {C D : Real}
    (hzeta : ‖riemannZeta s‖ ≤ C) (hdist : ‖s - 1‖ ≤ D) :
    ‖taoZetaPoleRemoved s‖ ≤ D * C := by
  rw [taoZetaPoleRemoved_of_ne_one hs, norm_mul]
  have hD0 : 0 ≤ D := (norm_nonneg (s - 1)).trans hdist
  exact mul_le_mul hdist hzeta (norm_nonneg _) hD0

theorem log_norm_taoZetaPoleRemoved_center_lower
    {α t : Real} (hα : 1 < α) :
    Real.log (α - 1) -
        4 * Real.log (1 + 1 / (α - 1)) ≤
      Real.log ‖taoZetaPoleRemoved
        ((α : Complex) + (t : Complex) * Complex.I)‖ := by
  let c : Complex := (α : Complex) + (t : Complex) * Complex.I
  have hc1 : c ≠ 1 := by
    intro hc
    have hre := congrArg Complex.re hc
    simp [c] at hre
    linarith
  have hzeta : riemannZeta c ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    simp [c, hα]
  have hsub : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hsubpos : 0 < ‖c - 1‖ := norm_pos_iff.mpr hsub
  have hzetapos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr hzeta
  have hreal : α - 1 ≤ ‖c - 1‖ := by
    have hre := Complex.abs_re_le_norm (c - 1)
    have hα0 : 0 ≤ α - 1 := by linarith
    simpa [c, abs_of_nonneg hα0] using hre
  have hlogSub : Real.log (α - 1) ≤ Real.log ‖c - 1‖ :=
    Real.log_le_log (by linarith) hreal
  have hlogZeta : -4 * Real.log (1 + 1 / (α - 1)) ≤
      Real.log ‖riemannZeta c‖ := by
    simpa only [c] using
      neg_four_mul_log_pseriesBound_le_log_norm_riemannZeta α t hα
  rw [taoZetaPoleRemoved_of_ne_one hc1, norm_mul,
    Real.log_mul hsubpos.ne' hzetapos.ne']
  linarith

theorem log_norm_taoZetaPoleRemoved_le_of_bounds
    {s : Complex} (hs : s ≠ 1) (hH : taoZetaPoleRemoved s ≠ 0)
    {C D : Real} (hC : 0 < C) (hD : 0 < D)
    (hzeta : ‖riemannZeta s‖ ≤ C) (hdist : ‖s - 1‖ ≤ D) :
    Real.log ‖taoZetaPoleRemoved s‖ ≤ Real.log (D * C) := by
  have hHpos : 0 < ‖taoZetaPoleRemoved s‖ := norm_pos_iff.mpr hH
  have hDCpos : 0 < D * C := mul_pos hD hC
  exact Real.log_le_log hHpos
    (norm_taoZetaPoleRemoved_le_of_ne_one hs hzeta hdist)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaPoleRemovedOffCenter -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric Set


theorem norm_logDeriv_taoZetaPoleRemoved_le_off_center
    {α t R E : Real} {z : Complex}
    (hα : 1 < α) (hR : 0 < R)
    (hz : z ∈ ball ((α : Complex) + (t : Complex) * Complex.I) (R / 3))
    (hHnz : ∀ w ∈ ball ((α : Complex) + (t : Complex) * Complex.I) R,
      taoZetaPoleRemoved w ≠ 0)
    (hHupper : ∀ w ∈ ball ((α : Complex) + (t : Complex) * Complex.I) R,
      ‖taoZetaPoleRemoved w‖ ≤ E) :
    ‖logDeriv taoZetaPoleRemoved z‖ ≤
      24 * (1 + Real.log E - Real.log (α - 1) +
        4 * Real.log (1 + 1 / (α - 1))) / R := by
  let c : Complex := (α : Complex) + (t : Complex) * Complex.I
  let M : Real := 1 + Real.log E - Real.log (α - 1) +
    4 * Real.log (1 + 1 / (α - 1))
  have hc : c ∈ ball c R := mem_ball_self hR
  have hHc : taoZetaPoleRemoved c ≠ 0 := hHnz c hc
  have hHcpos : 0 < ‖taoZetaPoleRemoved c‖ := norm_pos_iff.mpr hHc
  have hEpos : 0 < E := hHcpos.trans_le (hHupper c hc)
  have hcenterLower : Real.log (α - 1) -
      4 * Real.log (1 + 1 / (α - 1)) ≤
      Real.log ‖taoZetaPoleRemoved c‖ := by
    simpa only [c] using log_norm_taoZetaPoleRemoved_center_lower hα
  have hcenterUpper : Real.log ‖taoZetaPoleRemoved c‖ ≤ Real.log E :=
    Real.log_le_log hHcpos (hHupper c hc)
  have hM : 0 < M := by
    dsimp only [M]
    linarith
  have hdiff : DifferentiableOn Complex taoZetaPoleRemoved (ball c R) := by
    intro w _hw
    exact (analyticAt_taoZetaPoleRemoved_global w).differentiableAt.differentiableWithinAt
  have hlogNorm : ∀ w ∈ ball c R,
      Real.log ‖taoZetaPoleRemoved w‖ -
        Real.log ‖taoZetaPoleRemoved c‖ ≤ M := by
    intro w hw
    have hHw : taoZetaPoleRemoved w ≠ 0 := hHnz w hw
    have hHwpos : 0 < ‖taoZetaPoleRemoved w‖ := norm_pos_iff.mpr hHw
    have hupper : Real.log ‖taoZetaPoleRemoved w‖ ≤ Real.log E :=
      Real.log_le_log hHwpos (hHupper w hw)
    dsimp only [M]
    linarith
  have hmain :=
    norm_logDeriv_le_twenty_four_mul_div_of_log_norm_sub_le_of_mem_third
      hR hM hdiff hHnz hlogNorm hz
  simpa only [M, c] using hmain

theorem norm_taoZetaLogDerivative_le_of_poleRemoved_bound
    {s : Complex} (hs : s ≠ 1) (hzeta : riemannZeta s ≠ 0)
    {B : Real} (hB : ‖logDeriv taoZetaPoleRemoved s‖ ≤ B) :
    ‖taoZetaLogDerivative s‖ ≤ 1 / ‖s - 1‖ + B := by
  rw [taoZetaLogDerivative_eq_inv_sub_logDeriv_poleRemoved_of_ne_zero hs hzeta]
  calc
    ‖1 / (s - 1) - logDeriv taoZetaPoleRemoved s‖ ≤
        ‖1 / (s - 1)‖ + ‖logDeriv taoZetaPoleRemoved s‖ := norm_sub_le _ _
    _ ≤ 1 / ‖s - 1‖ + B := by
      rw [norm_div, norm_one]
      exact add_le_add le_rfl hB

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaPoleRemovedHighDisk -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric Set


theorem norm_taoZetaPoleRemoved_le_high_disk
    {t α R U : Real}
    (hU : U = taoLogFrequency t)
    (hU4 : 4 ≤ U) (hlogU : 1 ≤ Real.log U)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hα1 : 1 ≤ α)
    (hleft : 1 - taoZeroFreeBaseRadius U / 4 ≤ α - R)
    (hright : α + R ≤ 2)
    (hnear : ∀ V ∈ Set.Icc (U - 1) (U + 1),
      TaoLittlewoodFinalFrequencyConditions V ∧
      4 ≤ V ∧ 1 ≤ Real.log V ∧
      taoZeroFreeBaseRadius U / 4 ≤
        taoLittlewoodWidth V (taoLittlewoodR V) ∧
      Real.log V ≤ 2 * Real.log U)
    {z : Complex}
    (hz : z ∈ ball ((α : Complex) + (t : Complex) * Complex.I) R) :
    ‖taoZetaPoleRemoved z‖ ≤
      (2 : Real) ^ 52 * U * (Real.log U) ^ 2 := by
  let c : Complex := (α : Complex) + (t : Complex) * Complex.I
  have hdist : dist z c < R := mem_ball.mp hz
  have hfreqDist : |taoLogFrequency z.im - U| < 1 := by
    have hbase := abs_taoLogFrequency_sub_le_dist_imaginary_centers z α t
    rw [← hU] at hbase
    exact hbase.trans_lt (hdist.trans_le hR1)
  have hVmem : taoLogFrequency z.im ∈ Set.Icc (U - 1) (U + 1) := by
    rw [Set.mem_Icc]
    rw [abs_lt] at hfreqDist
    constructor <;> linarith
  obtain ⟨hcond, hV4, hlogV, hwidth, hlogCompare⟩ :=
    hnear (taoLogFrequency z.im) hVmem
  have hreDist := abs_re_sub_le_dist z c
  have hcre : c.re = α := by simp [c]
  rw [hcre] at hreDist
  have hzLower : 1 - taoLittlewoodWidth (taoLogFrequency z.im)
      (taoLittlewoodR (taoLogFrequency z.im)) ≤ z.re := by
    have hzre : α - R < z.re := by
      have habs : |z.re - α| < R := hreDist.trans_lt hdist
      rw [abs_lt] at habs
      linarith
    linarith
  have hzUpper : z.re ≤ 2 := by
    have hzre : z.re < α + R := by
      have := lt_of_le_of_lt hreDist hdist
      rw [abs_lt] at this
      linarith
    linarith
  have hzeta : ‖riemannZeta z‖ ≤
      (2 : Real) ^ 48 * (Real.log U) ^ 2 := by
    have hzeta0 := riemannZeta_norm_le_two_sided_littlewood_log_sq
      z.im z.re hcond hV4 hlogV hzLower hzUpper
    have hzeta1 : ‖riemannZeta z‖ ≤ (2 : Real) ^ 46 *
        (Real.log (taoLogFrequency z.im)) ^ 2 := by
      simpa only [Complex.re_add_im] using hzeta0
    have hlogU0 : 0 ≤ Real.log U := by linarith
    have hlogV0 : 0 ≤ Real.log (taoLogFrequency z.im) := by linarith
    have hsq : (Real.log (taoLogFrequency z.im)) ^ 2 ≤
        4 * (Real.log U) ^ 2 := by nlinarith
    calc
      _ ≤ (2 : Real) ^ 46 *
          (Real.log (taoLogFrequency z.im)) ^ 2 := hzeta1
      _ ≤ (2 : Real) ^ 46 * (4 * (Real.log U) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 : Real) ^ 48 * (Real.log U) ^ 2 := by ring
  have hα2 : α ≤ 2 := by linarith
  have hαsub : |α - 1| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ α - 1)]
    linarith
  have htU : |t| = (2 * Real.pi) * U := by
    rw [hU]
    unfold taoLogFrequency
    field_simp [Real.pi_ne_zero]
  have hcNorm : ‖c - 1‖ ≤ 1 + 8 * U := by
    calc
      ‖c - 1‖ ≤ |(c - 1).re| + |(c - 1).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |α - 1| + |t| := by simp [c]
      _ ≤ 1 + (2 * Real.pi) * U := by rw [htU]; linarith
      _ ≤ 1 + 8 * U := by
        have hpi := Real.pi_le_four
        nlinarith

  have hzDistOne : ‖z - 1‖ ≤ 10 * U := by
    have hzc : ‖z - c‖ < R := by simpa only [Complex.dist_eq] using hdist
    calc
      ‖z - 1‖ ≤ ‖z - c‖ + ‖c - 1‖ := by
        have := norm_add_le (z - c) (c - 1)
        convert this using 1 <;> ring
      _ ≤ R + (1 + 8 * U) := add_le_add hzc.le hcNorm
      _ ≤ 10 * U := by linarith
  by_cases hz1 : z = 1
  · subst z
    rw [taoZetaPoleRemoved_one, norm_one]
    have hlogSq : 1 ≤ (Real.log U) ^ 2 := one_le_pow₀ hlogU
    have hUpos : 0 < U := by linarith
    nlinarith
  · have hprod := norm_taoZetaPoleRemoved_le_of_ne_one hz1 hzeta hzDistOne
    calc
      _ ≤ (10 * U) * ((2 : Real) ^ 48 * (Real.log U) ^ 2) := hprod
      _ ≤ (2 : Real) ^ 52 * U * (Real.log U) ^ 2 := by
        have hU0 : 0 ≤ U := by linarith
        have hlogSq0 : 0 ≤ (Real.log U) ^ 2 := sq_nonneg _
        nlinarith

theorem norm_logDeriv_taoZetaPoleRemoved_le_high_disk
    {t α R U : Real} {z : Complex}
    (hU : U = taoLogFrequency t)
    (hU4 : 4 ≤ U) (hlogU : 1 ≤ Real.log U)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hα : 1 < α)
    (hleft : 1 - taoZeroFreeBaseRadius U / 4 ≤ α - R)
    (hright : α + R ≤ 2)
    (hnear : ∀ V ∈ Set.Icc (U - 1) (U + 1),
      TaoLittlewoodFinalFrequencyConditions V ∧
      4 ≤ V ∧ 1 ≤ Real.log V ∧
      taoZeroFreeBaseRadius U / 4 ≤
        taoLittlewoodWidth V (taoLittlewoodR V) ∧
      Real.log V ≤ 2 * Real.log U)
    (hHnz : ∀ w ∈ ball ((α : Complex) + (t : Complex) * Complex.I) R,
      taoZetaPoleRemoved w ≠ 0)
    (hz : z ∈ ball ((α : Complex) + (t : Complex) * Complex.I) (R / 3)) :
    ‖logDeriv taoZetaPoleRemoved z‖ ≤
      24 * (1 + Real.log ((2 : Real) ^ 52 * U * (Real.log U) ^ 2) -
        Real.log (α - 1) +
        4 * Real.log (1 + 1 / (α - 1))) / R := by
  apply norm_logDeriv_taoZetaPoleRemoved_le_off_center hα hR hz hHnz
  intro w hw
  exact norm_taoZetaPoleRemoved_le_high_disk hU hU4 hlogU hR hR1
    hα.le hleft hright hnear hw

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTDiskGeometry -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric Set


theorem exists_taoPNT_zero_free_disk_parameter :
    ∃ d : Real, 0 < d ∧
      ∀ t : Real,
        1 ≤ Real.log (taoPNTFrequency t) →
        let δ := d / Real.log (taoPNTFrequency t)
        let α := 1 + δ / 100
        let β := 1 - δ
        let R := 4 * δ
        0 < δ ∧ R ≤ 1 ∧ 1 < α ∧ α + R ≤ 2 ∧ 0 < β ∧ β < 1 ∧
          ((β : Complex) + (t : Complex) * Complex.I) ∈
            ball ((α : Complex) + (t : Complex) * Complex.I) (R / 3) ∧
          ∀ w ∈ ball ((α : Complex) + (t : Complex) * Complex.I) R,
            taoZetaPoleRemoved w ≠ 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_riemannZeta_global_zero_free_region_log
  let d : Real := min (c / 1000) (1 / 1000)
  have hd : 0 < d := lt_min (div_pos hc (by norm_num)) (by norm_num)
  have hdc : d ≤ c / 1000 := min_le_left _ _
  have hdsmall : d ≤ 1 / 1000 := min_le_right _ _
  refine ⟨d, hd, ?_⟩
  intro t hL1
  let L : Real := Real.log (taoPNTFrequency t)
  let δ : Real := d / L
  let α : Real := 1 + δ / 100
  let β : Real := 1 - δ
  let R : Real := 4 * δ
  have hL : 0 < L := by dsimp [L]; linarith
  have hδ : 0 < δ := div_pos hd hL
  have hδle : δ ≤ d := by
    dsimp [δ]
    exact (div_le_iff₀ hL).2 (by
      have hd0 : 0 ≤ d := hd.le
      nlinarith)
  have hR1 : R ≤ 1 := by
    dsimp [R]
    linarith
  have hα : 1 < α := by dsimp [α]; linarith
  have hright : α + R ≤ 2 := by
    dsimp [α, R]
    have : δ ≤ 1 / 1000 := hδle.trans hdsmall
    linarith
  have hβ0 : 0 < β := by
    dsimp [β]
    have : δ ≤ 1 / 1000 := hδle.trans hdsmall
    linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have htarget : ((β : Complex) + (t : Complex) * Complex.I) ∈
      ball ((α : Complex) + (t : Complex) * Complex.I) (R / 3) := by
    rw [mem_ball, Complex.dist_eq]
    have hdiff : ((β : Complex) + (t : Complex) * Complex.I) -
        ((α : Complex) + (t : Complex) * Complex.I) =
        ((β - α : Real) : Complex) := by push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have hba : β - α = -(101 / 100 : Real) * δ := by
      dsimp [β, α]
      ring
    rw [hba, abs_mul, abs_neg, abs_of_nonneg hδ.le]
    norm_num
    dsimp [R]
    nlinarith
  refine ⟨hδ, hR1, hα, hright, hβ0, hβ1, htarget, ?_⟩
  intro w hw
  by_cases hw1 : w = 1
  · subst w
    simp
  · apply taoZetaPoleRemoved_ne_zero_of_eq_one_or_zeta_ne_zero
    right
    have hdist : dist w ((α : Complex) + (t : Complex) * Complex.I) < R :=
      mem_ball.mp hw
    have hreDist := abs_re_sub_le_dist w
      ((α : Complex) + (t : Complex) * Complex.I)
    have hcre : (((α : Complex) + (t : Complex) * Complex.I)).re = α := by simp
    rw [hcre] at hreDist
    have hwre : 1 - (399 / 100 : Real) * δ < w.re := by
      have habs : |w.re - α| < R := hreDist.trans_lt hdist
      rw [abs_lt] at habs
      dsimp [α, R] at habs
      linarith
    have him : |w.im - t| ≤
        dist w ((α : Complex) + (t : Complex) * Complex.I) := by
      have hi := Complex.abs_im_le_norm
        (w - ((α : Complex) + (t : Complex) * Complex.I))
      rw [Complex.dist_eq]
      convert hi using 1 <;> simp
    have him1 : |w.im - t| < 1 :=
      him.trans_lt (hdist.trans_le hR1)
    have habsIm : |w.im| ≤ |t| + 1 := by
      calc
        |w.im| = |(w.im - t) + t| := by rw [sub_add_cancel]
        _ ≤ |w.im - t| + |t| := abs_add_le _ _
        _ ≤ |t| + 1 := by linarith
    have hfreq : taoPNTFrequency w.im ≤ 2 * taoPNTFrequency t := by
      unfold taoPNTFrequency
      linarith [abs_nonneg t]
    have hfreqW : 0 < taoPNTFrequency w.im := by
      unfold taoPNTFrequency
      linarith [abs_nonneg w.im]
    have hfreqT : 0 < taoPNTFrequency t := by
      exact (taoPNTFrequency_gt_one t).trans' zero_lt_one
    have hlogWpos : 0 < Real.log (taoPNTFrequency w.im) :=
      Real.log_pos (taoPNTFrequency_gt_one w.im)
    have hlogWle : Real.log (taoPNTFrequency w.im) ≤ 2 * L := by
      have hmono := Real.log_le_log hfreqW hfreq
      rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) hfreqT.ne'] at hmono
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
        norm_num at h
        exact h
      dsimp only [L]
      linarith
    have hloss : (399 / 100 : Real) * δ ≤
        c / Real.log (taoPNTFrequency w.im) := by
      have hfirst : (399 / 100 : Real) * δ ≤ c / (2 * L) := by
        rw [show (399 / 100 : Real) * δ =
            ((399 / 100 : Real) * d) / L by
              dsimp [δ]
              ring]
        rw [show c / (2 * L) = (c / 2) / L by ring]
        apply (div_le_div_iff_of_pos_right hL).2
        have hdc' : 1000 * d ≤ c := by linarith
        nlinarith
      have hsecond : c / (2 * L) ≤
          c / Real.log (taoPNTFrequency w.im) :=
        div_le_div_of_nonneg_left hc.le hlogWpos hlogWle
      exact hfirst.trans hsecond
    have hzeta := hzero w.im w.re (by
      have : 1 - c / Real.log (taoPNTFrequency w.im) ≤
          1 - (399 / 100 : Real) * δ := by linarith
      exact this.trans_lt hwre)
    simpa only [Complex.re_add_im] using hzeta

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTScaleComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem eventually_taoPNT_delta_le_zeroFreeBaseRadius (d : Real) (hd : 0 ≤ d) :
    ∀ᶠ U : Real in atTop,
      (399 / 100 : Real) *
          (d / Real.log (3 + (2 * Real.pi) * U)) ≤
        taoZeroFreeBaseRadius U / 4 := by
  have hU : ∀ᶠ U : Real in atTop, 1 < U := eventually_gt_atTop 1
  have hloglog : ∀ᶠ U : Real in atTop,
      1596 * d ≤ Real.log (Real.log U) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (1596 * d)
  filter_upwards [hU, hloglog] with U hU hll
  have hlogU : 0 < Real.log U := Real.log_pos hU
  have harg : 0 < 3 + (2 * Real.pi) * U := by positivity
  have hUarg : U ≤ 3 + (2 * Real.pi) * U := by
    have hpi := Real.pi_gt_three
    nlinarith
  have hlogOrder : Real.log U ≤ Real.log (3 + (2 * Real.pi) * U) :=
    Real.log_le_log (by positivity) hUarg
  have hlogArg : 0 < Real.log (3 + (2 * Real.pi) * U) :=
    hlogU.trans_le hlogOrder
  have hdelta : d / Real.log (3 + (2 * Real.pi) * U) ≤
      d / Real.log U :=
    div_le_div_of_nonneg_left hd hlogU hlogOrder
  calc
    (399 / 100 : Real) *
        (d / Real.log (3 + (2 * Real.pi) * U)) ≤
      (399 / 100 : Real) * (d / Real.log U) :=
        mul_le_mul_of_nonneg_left hdelta (by norm_num)
    _ ≤ Real.log (Real.log U) / (400 * Real.log U) := by
      rw [show (399 / 100 : Real) * (d / Real.log U) =
          ((399 / 100 : Real) * d) / Real.log U by ring]
      rw [show Real.log (Real.log U) / (400 * Real.log U) =
          (Real.log (Real.log U) / 400) / Real.log U by ring]
      apply (div_le_div_iff_of_pos_right hlogU).2
      nlinarith
    _ = taoZeroFreeBaseRadius U / 4 := by
      unfold taoZeroFreeBaseRadius
      ring

theorem exists_taoPNT_delta_zeroFreeBaseRadius_threshold
    (d : Real) (hd : 0 ≤ d) :
    ∃ U₀ : Real, ∀ U, U₀ ≤ U →
      (399 / 100 : Real) *
          (d / Real.log (3 + (2 * Real.pi) * U)) ≤
        taoZeroFreeBaseRadius U / 4 := by
  exact Filter.eventually_atTop.1
    (eventually_taoPNT_delta_le_zeroFreeBaseRadius d hd)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTLogDerivativeHigh -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Metric Set Topology


theorem exists_eventual_taoPNT_poleRemoved_logDerivative_bound :
    ∃ d U₀ : Real, 0 < d ∧
      ∀ t : Real,
        U₀ ≤ taoLogFrequency t →
        let L := Real.log (taoPNTFrequency t)
        let δ := d / L
        let α := 1 + δ / 100
        let β := 1 - δ
        let R := 4 * δ
        ∀ γ : Real, β ≤ γ → γ ≤ 1 + δ →
          (‖logDeriv taoZetaPoleRemoved
              ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤
            24 * (1 + Real.log ((2 : Real) ^ 52 *
                taoLogFrequency t * (Real.log (taoLogFrequency t)) ^ 2) -
              Real.log (α - 1) +
              4 * Real.log (1 + 1 / (α - 1))) / R) ∧
            riemannZeta ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨d, hd, hgeom⟩ := exists_taoPNT_zero_free_disk_parameter
  obtain ⟨Un, hUn⟩ := exists_taoNearbyFrequencyThreshold
  obtain ⟨Us, hUs⟩ := exists_taoPNT_delta_zeroFreeBaseRadius_threshold d hd.le
  obtain ⟨Ul, hUl⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  let U₀ : Real := max (max Un Us) (max Ul 4)
  refine ⟨d, U₀, hd, ?_⟩
  intro t ht
  let U : Real := taoLogFrequency t
  let L : Real := Real.log (taoPNTFrequency t)
  let δ : Real := d / L
  let α : Real := 1 + δ / 100
  let β : Real := 1 - δ
  let R : Real := 4 * δ
  have hUnU : Un ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_left (max Un Us) (max Ul 4), le_max_left Un Us]
  have hUsU : Us ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_left (max Un Us) (max Ul 4), le_max_right Un Us]
  have hUlU : Ul ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_right (max Un Us) (max Ul 4), le_max_left Ul 4]
  have hU4 : 4 ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_right (max Un Us) (max Ul 4), le_max_right Ul 4]
  have hlogU : 1 ≤ Real.log U := hUl U hUlU
  have hUpos : 0 < U := by linarith
  have htU : |t| = (2 * Real.pi) * U := by
    dsimp [U]
    unfold taoLogFrequency
    field_simp [Real.pi_ne_zero]
  have hPNT : taoPNTFrequency t = 3 + (2 * Real.pi) * U := by
    unfold taoPNTFrequency
    rw [htU]
  have hUPNT : U ≤ taoPNTFrequency t := by
    rw [hPNT]
    have hpi := Real.pi_gt_three
    nlinarith
  have hLP : 1 ≤ L := by
    dsimp [L]
    exact hlogU.trans (Real.log_le_log hUpos hUPNT)
  obtain ⟨hδ, hR1, hα, hright, hβ0, hβ1, htarget, hHnz⟩ :=
    hgeom t hLP
  have hscale0 := hUs U hUsU
  have hscale : (399 / 100 : Real) * δ ≤
      taoZeroFreeBaseRadius U / 4 := by
    dsimp [δ, L]
    rw [hPNT]
    exact hscale0
  have hleft : 1 - taoZeroFreeBaseRadius U / 4 ≤ α - R := by
    dsimp [α, R]
    linarith
  have hnear : ∀ V ∈ Set.Icc (U - 1) (U + 1),
      TaoLittlewoodFinalFrequencyConditions V ∧
      4 ≤ V ∧ 1 ≤ Real.log V ∧
      taoZeroFreeBaseRadius U / 4 ≤
        taoLittlewoodWidth V (taoLittlewoodR V) ∧
      Real.log V ≤ 2 * Real.log U := by
    intro V hV
    exact hUn U V hUnU hV
  have hRpos : 0 < R := by dsimp [R]; positivity
  change ∀ γ : Real, β ≤ γ → γ ≤ 1 + δ →
    (‖logDeriv taoZetaPoleRemoved
        ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤
      24 * (1 + Real.log ((2 : Real) ^ 52 * U * (Real.log U) ^ 2) -
        Real.log (α - 1) +
        4 * Real.log (1 + 1 / (α - 1))) / R) ∧
      riemannZeta ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0
  intro γ hβγ hγ1
  have htargetγ : ((γ : Complex) + (t : Complex) * Complex.I) ∈
      ball ((α : Complex) + (t : Complex) * Complex.I) (R / 3) := by
    rw [mem_ball, Complex.dist_eq]
    have hdiff : ((γ : Complex) + (t : Complex) * Complex.I) -
        ((α : Complex) + (t : Complex) * Complex.I) =
        ((γ - α : Real) : Complex) := by push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_lt]
    dsimp [α, β, R] at hβγ hγ1 ⊢
    constructor <;> nlinarith
  have hmain := norm_logDeriv_taoZetaPoleRemoved_le_high_disk
    (t := t) (α := α) (R := R) (U := U)
    (z := ((γ : Complex) + (t : Complex) * Complex.I))
    rfl hU4 hlogU hRpos hR1 hα hleft hright hnear hHnz htargetγ
  have htargetR : ((γ : Complex) + (t : Complex) * Complex.I) ∈
      ball ((α : Complex) + (t : Complex) * Complex.I) R :=
    (ball_subset_ball (by linarith : R / 3 ≤ R)) htargetγ
  have hHtarget := hHnz _ htargetR
  have hs1 : ((γ : Complex) + (t : Complex) * Complex.I) ≠ 1 := by
    intro hs
    have him := congrArg Complex.im hs
    simp at him
    subst t
    norm_num [U, taoLogFrequency] at hU4
  have hzeta : riemannZeta
      ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
    intro hz
    rw [taoZetaPoleRemoved_of_ne_one hs1, hz, mul_zero] at hHtarget
    exact hHtarget rfl
  exact ⟨by simpa only [U, L, δ, α, β, R] using hmain, hzeta⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTLogDerivativeRate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


def taoPNTBorelConstant (d : Real) : Real :=
  200 + |Real.log d| + 400 / d

theorem taoPNT_borel_numerator_le
    {d U P : Real} (hd : 0 < d) (hU : 0 < U) (hP : 0 < P)
    (hlogU : 1 ≤ Real.log U) (hUP : U ≤ P)
    (hlogP : 1 ≤ Real.log P) :
    1 + Real.log ((2 : Real) ^ 52 * U * (Real.log U) ^ 2) -
        Real.log (d / Real.log P / 100) +
        4 * Real.log (1 + 1 / (d / Real.log P / 100)) ≤
      taoPNTBorelConstant d * Real.log P := by
  let LU : Real := Real.log U
  let LP : Real := Real.log P
  have hLU : 0 < LU := by dsimp [LU]; linarith
  have hLP : 0 < LP := by dsimp [LP]; linarith
  have hLULP : LU ≤ LP := by
    dsimp [LU, LP]
    exact Real.log_le_log hU hUP
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    norm_num at h
    exact h
  have hlogLU : Real.log LU ≤ LU := by
    have h := Real.log_le_sub_one_of_pos hLU
    linarith
  have hlogE :
      Real.log ((2 : Real) ^ 52 * U * LU ^ 2) ≤ 55 * LP := by
    rw [Real.log_mul
      (mul_ne_zero (pow_ne_zero 52 (by norm_num : (2 : Real) ≠ 0)) hU.ne')
      (pow_ne_zero 2 hLU.ne'),
      Real.log_mul (pow_ne_zero 52 (by norm_num : (2 : Real) ≠ 0)) hU.ne',
      Real.log_pow, Real.log_pow]
    norm_num
    nlinarith
  have hlog100 : Real.log 100 ≤ 100 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 100)
    linarith
  have hlogLP : Real.log LP ≤ LP := by
    have h := Real.log_le_sub_one_of_pos hLP
    linarith
  have ha : d / LP / 100 = d / (100 * LP) := by ring
  have hloga : -Real.log (d / LP / 100) ≤
      |Real.log d| + 100 + LP := by
    rw [ha, Real.log_div hd.ne' (mul_ne_zero (by norm_num) hLP.ne'),
      Real.log_mul (by norm_num : (100 : Real) ≠ 0) hLP.ne']
    have habs : -Real.log d ≤ |Real.log d| := neg_le_abs _
    linarith
  have hainv : 1 / (d / LP / 100) = 100 * LP / d := by
    field_simp [hd.ne', hLP.ne']
  have hlogOne : Real.log (1 + 1 / (d / LP / 100)) ≤
      100 * LP / d := by
    have harg : 0 < 1 + 1 / (d / LP / 100) := by positivity
    have h := Real.log_le_sub_one_of_pos harg
    calc
      Real.log (1 + 1 / (d / LP / 100)) ≤
          1 / (d / LP / 100) := by
        simpa only [add_sub_cancel_left] using h
      _ = 100 * LP / d := hainv
  have hconst : 1 + |Real.log d| + 100 ≤
      (101 + |Real.log d|) * LP := by
    have habs0 : 0 ≤ |Real.log d| := abs_nonneg _
    nlinarith
  dsimp [taoPNTBorelConstant]
  dsimp [LU, LP] at hlogE hloga hlogOne hconst hLULP hLU hLP ⊢
  have hfour : 4 * Real.log (1 + 1 / (d / Real.log P / 100)) ≤
      4 * (100 * Real.log P / d) :=
    mul_le_mul_of_nonneg_left hlogOne (by norm_num)
  calc
    1 + Real.log ((2 : Real) ^ 52 * U * (Real.log U) ^ 2) -
          Real.log (d / Real.log P / 100) +
          4 * Real.log (1 + 1 / (d / Real.log P / 100)) ≤
        1 + 55 * Real.log P +
          (|Real.log d| + 100 + Real.log P) +
          4 * (100 * Real.log P / d) := by
      rw [sub_eq_add_neg]
      exact add_le_add (add_le_add (add_le_add le_rfl hlogE) hloga) hfour
    _ = (56 + 400 / d) * Real.log P +
          (1 + |Real.log d| + 100) := by
      field_simp [hd.ne']
      ring
    _ ≤ (56 + 400 / d) * Real.log P +
          (101 + |Real.log d|) * Real.log P :=
      add_le_add_right hconst _
    _ ≤ (200 + |Real.log d| + 400 / d) * Real.log P := by
      have hLP0 : 0 ≤ Real.log P := by linarith
      nlinarith

theorem exists_eventual_taoPNT_poleRemoved_logDerivative_log_sq :
    ∃ d C U₀ : Real, 0 < d ∧ 0 < C ∧
      ∀ t : Real,
        U₀ ≤ taoLogFrequency t →
        let L := Real.log (taoPNTFrequency t)
        let δ := d / L
        let β := 1 - δ
        ∀ γ : Real, β ≤ γ → γ ≤ 1 + δ →
          (‖logDeriv taoZetaPoleRemoved
              ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤
            C * L ^ 2) ∧
            riemannZeta ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨d, U₁, hd, hraw⟩ :=
    exists_eventual_taoPNT_poleRemoved_logDerivative_bound
  let C : Real := 6 * taoPNTBorelConstant d / d
  obtain ⟨Ul, hUl⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  let U₀ : Real := max U₁ (max Ul 4)
  have hQpos : 0 < taoPNTBorelConstant d := by
    unfold taoPNTBorelConstant
    have habs := abs_nonneg (Real.log d)
    have hinv : 0 < 400 / d := div_pos (by norm_num) hd
    linarith
  have hC : 0 < C := div_pos (mul_pos (by norm_num) hQpos) hd
  refine ⟨d, C, U₀, hd, hC, ?_⟩
  intro t ht
  let U : Real := taoLogFrequency t
  let P : Real := taoPNTFrequency t
  let L : Real := Real.log P
  let δ : Real := d / L
  let α : Real := 1 + δ / 100
  let β : Real := 1 - δ
  let R : Real := 4 * δ
  have hU1 : U₁ ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_left U₁ (max Ul 4)]
  have hUlU : Ul ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_right U₁ (max Ul 4), le_max_left Ul 4]
  have hU4 : 4 ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_right U₁ (max Ul 4), le_max_right Ul 4]
  have hlogU : 1 ≤ Real.log U := hUl U hUlU
  have hUpos : 0 < U := by linarith
  have htU : |t| = (2 * Real.pi) * U := by
    dsimp [U]
    unfold taoLogFrequency
    field_simp [Real.pi_ne_zero]
  have hPpos : 0 < P := by
    dsimp [P]
    exact (taoPNTFrequency_gt_one t).trans' zero_lt_one
  have hUP : U ≤ P := by
    dsimp [P]
    unfold taoPNTFrequency
    rw [htU]
    have hpi := Real.pi_gt_three
    nlinarith
  have hlogP : 1 ≤ L := by
    dsimp [L]
    exact hlogU.trans (Real.log_le_log hUpos hUP)
  have hnum := taoPNT_borel_numerator_le hd hUpos hPpos hlogU hUP hlogP
  have hrawt := hraw t hU1
  have hδ : 0 < δ := div_pos hd (by dsimp [L]; linarith)
  have hR : R = 4 * δ := rfl
  have hbound : 24 *
      (1 + Real.log ((2 : Real) ^ 52 * U * (Real.log U) ^ 2) -
        Real.log (α - 1) +
        4 * Real.log (1 + 1 / (α - 1))) / R ≤ C * L ^ 2 := by
    have hαsub : α - 1 = δ / 100 := by dsimp [α]; ring
    rw [hαsub]
    have hnum' : 1 + Real.log ((2 : Real) ^ 52 * U * (Real.log U) ^ 2) -
        Real.log (δ / 100) +
        4 * Real.log (1 + 1 / (δ / 100)) ≤
        taoPNTBorelConstant d * L := by
      simpa only [δ, L, U, P] using hnum
    have hRpos : 0 < R := by dsimp [R]; positivity
    calc
      24 * (1 + Real.log ((2 : Real) ^ 52 * U * (Real.log U) ^ 2) -
          Real.log (δ / 100) +
          4 * Real.log (1 + 1 / (δ / 100))) / R ≤
        24 * (taoPNTBorelConstant d * L) / R :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum' (by norm_num)) hRpos.le
      _ = C * L ^ 2 := by
        dsimp [C, R, δ]
        field_simp [hd.ne', (by dsimp [L]; linarith : L ≠ 0)]
        ring
  change ∀ γ : Real, β ≤ γ → γ ≤ 1 + δ →
    (‖logDeriv taoZetaPoleRemoved
        ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2) ∧
      riemannZeta ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0
  intro γ hβγ hγ1
  have hrawγ := hrawt γ hβγ hγ1
  exact ⟨hrawγ.1.trans hbound, hrawγ.2⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTZetaLogDerivativeRate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Topology


theorem exists_eventual_taoPNT_zetaLogDerivative_log_sq :
    ∃ d C U₀ : Real, 0 < d ∧ 0 < C ∧
      ∀ t : Real,
        U₀ ≤ taoLogFrequency t →
        let L := Real.log (taoPNTFrequency t)
        let δ := d / L
        let β := 1 - δ
        ∀ γ : Real, β ≤ γ → γ ≤ 1 →
          (‖taoZetaLogDerivative
              ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤
            C * L ^ 2) ∧
            riemannZeta ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨d, C₀, U₁, hd, hC₀, hraw⟩ :=
    exists_eventual_taoPNT_poleRemoved_logDerivative_log_sq
  obtain ⟨Ul, hUl⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  let C : Real := C₀ + 1
  let U₀ : Real := max U₁ (max Ul 4)
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨d, C, U₀, hd, hC, ?_⟩
  intro t ht
  let U : Real := taoLogFrequency t
  let P : Real := taoPNTFrequency t
  let L : Real := Real.log P
  let δ : Real := d / L
  let β : Real := 1 - δ
  have hU1 : U₁ ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_left U₁ (max Ul 4)]
  have hUlU : Ul ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_right U₁ (max Ul 4), le_max_left Ul 4]
  have hU4 : 4 ≤ U := by dsimp [U, U₀] at ht ⊢; linarith [le_max_right U₁ (max Ul 4), le_max_right Ul 4]
  have hlogU : 1 ≤ Real.log U := hUl U hUlU
  have hUpos : 0 < U := by linarith
  have htU : |t| = (2 * Real.pi) * U := by
    dsimp [U]
    unfold taoLogFrequency
    field_simp [Real.pi_ne_zero]
  have hPpos : 0 < P := by
    dsimp [P]
    exact (taoPNTFrequency_gt_one t).trans' zero_lt_one
  have hUP : U ≤ P := by
    dsimp [P]
    unfold taoPNTFrequency
    rw [htU]
    have hpi := Real.pi_gt_three
    nlinarith
  have hlogP : 1 ≤ L := by
    dsimp [L]
    exact hlogU.trans (Real.log_le_log hUpos hUP)
  change ∀ γ : Real, β ≤ γ → γ ≤ 1 →
    (‖taoZetaLogDerivative
        ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2) ∧
      riemannZeta ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0
  intro γ hβγ hγ1
  have hδpos : 0 < δ := div_pos hd (by dsimp [L]; linarith)
  obtain ⟨hH, hzeta⟩ := hraw t hU1 γ hβγ (by linarith)
  let s : Complex := (γ : Complex) + (t : Complex) * Complex.I
  have hs1 : s ≠ 1 := by
    intro hs
    have him := congrArg Complex.im hs
    simp [s] at him
    subst t
    norm_num [U, taoLogFrequency] at hU4
  have him : |t| ≤ ‖s - 1‖ := by
    have hi := Complex.abs_im_le_norm (s - 1)
    simpa [s] using hi
  have htOne : 1 ≤ |t| := by
    rw [htU]
    have hpi := Real.pi_gt_three
    nlinarith
  have hpole : 1 / ‖s - 1‖ ≤ 1 := by
    apply (div_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).2
    exact htOne.trans him
  have hfull := norm_taoZetaLogDerivative_le_of_poleRemoved_bound
    hs1 (by simpa only [s] using hzeta)
      (B := C₀ * L ^ 2) (by simpa only [s, β, δ, L] using hH)
  have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hlogP
  refine ⟨?_, by simpa only [s, β, δ, L] using hzeta⟩
  calc
    ‖taoZetaLogDerivative s‖ ≤ 1 / ‖s - 1‖ + C₀ * L ^ 2 := hfull
    _ ≤ 1 + C₀ * L ^ 2 := add_le_add_left hpole _
    _ ≤ C * L ^ 2 := by dsimp [C]; nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTFixedContourLogDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_taoPNT_fixed_left_logDerivative_log_sq :
    ∃ d C U₀ : Real, 0 < d ∧ 0 < C ∧
      ∀ H t : Real,
        0 ≤ H → |t| ≤ H → U₀ ≤ taoLogFrequency t →
        let L := Real.log (3 + H)
        let β := 1 - d / L
        ∀ γ : Real, β ≤ γ → γ ≤ 1 →
          (‖taoZetaLogDerivative
              ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤
            C * L ^ 2) ∧
            riemannZeta ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨d, C, U₀, hd, hC, hstrip⟩ :=
    exists_eventual_taoPNT_zetaLogDerivative_log_sq
  refine ⟨d, C, U₀, hd, hC, ?_⟩
  intro H t hH ht hhigh
  let Pt : Real := taoPNTFrequency t
  let PH : Real := 3 + H
  let Lt : Real := Real.log Pt
  let LH : Real := Real.log PH
  let βt : Real := 1 - d / Lt
  let βH : Real := 1 - d / LH
  have hPt : 1 < Pt := taoPNTFrequency_gt_one t
  have hPH : 1 < PH := by dsimp [PH]; linarith
  have hPtpos : 0 < Pt := hPt.trans' zero_lt_one
  have hPHpos : 0 < PH := hPH.trans' zero_lt_one
  have hPtPH : Pt ≤ PH := by
    dsimp [Pt, PH]
    unfold taoPNTFrequency
    linarith
  have hlogOrder : Lt ≤ LH := by
    dsimp [Lt, LH]
    exact Real.log_le_log hPtpos hPtPH
  have hLt : 0 < Lt := by dsimp [Lt]; exact Real.log_pos hPt
  have hLH : 0 < LH := by dsimp [LH]; exact Real.log_pos hPH
  have hdiv : d / LH ≤ d / Lt :=
    div_le_div_of_nonneg_left hd.le hLt hlogOrder
  have hβ : βt ≤ βH := by dsimp [βt, βH]; linarith
  have hβH1 : βH ≤ 1 := by
    dsimp [βH]
    have := div_pos hd hLH
    linarith
  change ∀ γ : Real, βH ≤ γ → γ ≤ 1 →
    (‖taoZetaLogDerivative
        ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * LH ^ 2) ∧
      riemannZeta ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0
  intro γ hβHγ hγ1
  obtain ⟨hbound, hzeta⟩ := hstrip t hhigh γ (hβ.trans hβHγ) hγ1
  have hsq : Lt ^ 2 ≤ LH ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · exact hbound.trans (mul_le_mul_of_nonneg_left hsq hC.le)
  · exact hzeta

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTLogDerivativeLow -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric Set


theorem exists_taoPNT_low_frequency_poleRemoved_bound
    (A : Real) (hA : 0 ≤ A) :
    ∃ e K : Real, 0 < e ∧ e ≤ 1 / 2 ∧ 0 < K ∧
      ∀ t γ : Real,
        taoLogFrequency t ≤ A →
        1 - e ≤ γ → γ ≤ 1 + e →
        taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 ∧
        ‖logDeriv taoZetaPoleRemoved
          ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ K := by
  obtain ⟨g, hg, hzero⟩ := exists_bounded_frequency_zeta_zero_free_strip A hA
  let e : Real := min (g / 2) (1 / 2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have hehalf : e ≤ 1 / 2 := min_le_right _ _
  have heg : e < g := (min_le_left (g / 2) (1 / 2)).trans_lt (half_lt_self hg)
  let T : Real := (2 * Real.pi) * A
  let S : Set Complex := Set.Icc (1 - e) (1 + e) ×ℂ Set.Icc (-T) T
  have hcompact : IsCompact S := by
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hHnz : ∀ s ∈ S, taoZetaPoleRemoved s ≠ 0 := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    by_cases hs1 : s = 1
    · subst s
      simp
    · apply taoZetaPoleRemoved_ne_zero_of_eq_one_or_zeta_ne_zero
      right
      have hfreq : taoLogFrequency s.im ≤ A := by
        unfold taoLogFrequency
        have him : |s.im| ≤ T := abs_le.mpr hs.2
        dsimp [T] at him
        have hden : 0 < 2 * Real.pi := by positivity
        exact (div_le_iff₀ hden).2 (by simpa [mul_comm] using him)
      have hre : 1 - g < s.re := by
        have := hs.1.1
        linarith
      have hz := hzero s.im s.re hfreq hre
      simpa only [Complex.re_add_im] using hz
  have hcont : ContinuousOn (logDeriv taoZetaPoleRemoved) S := by
    intro s hs
    exact (analyticAt_logDeriv_taoZetaPoleRemoved (hHnz s hs)).continuousAt.continuousWithinAt
  obtain ⟨K₀, hK₀⟩ := hcompact.exists_bound_of_continuousOn hcont
  let K : Real := |K₀| + 1
  have hK : 0 < K := by dsimp [K]; linarith [abs_nonneg K₀]
  refine ⟨e, K, he, hehalf, hK, ?_⟩
  intro t γ ht hγ0 hγ1
  have htAbs : |t| ≤ T := by
    unfold taoLogFrequency at ht
    have hden : 0 < 2 * Real.pi := by positivity
    have := (div_le_iff₀ hden).1 ht
    simpa only [T, mul_comm] using this
  have hmem : ((γ : Complex) + (t : Complex) * Complex.I) ∈ S := by
    rw [Complex.mem_reProdIm]
    simpa using (show γ ∈ Set.Icc (1 - e) (1 + e) ∧ t ∈ Set.Icc (-T) T from
      ⟨⟨hγ0, hγ1⟩, abs_le.mp htAbs⟩)
  refine ⟨hHnz _ hmem, ?_⟩
  have hb := hK₀ _ hmem
  dsimp [K]
  exact hb.trans (by linarith [le_abs_self K₀])

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTFixedContourGlobalLogDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_taoPNT_fixed_left_global_logDerivative_log_sq :
    ∃ d C H₀ : Real, 0 < d ∧ 0 < C ∧
      ∀ H t : Real,
        H₀ ≤ H → |t| ≤ H →
        let L := Real.log (3 + H)
        let β := 1 - d / L
        0 < β ∧ β < 1 ∧
          (‖taoZetaLogDerivative
              ((β : Complex) + (t : Complex) * Complex.I)‖ ≤
            C * L ^ 2) ∧
          riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨d, Ch, U₀, hd, hCh, hhigh⟩ :=
    exists_taoPNT_fixed_left_logDerivative_log_sq
  let A : Real := max U₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  obtain ⟨e, K, he, hehalf, hK, hlow⟩ :=
    exists_taoPNT_low_frequency_poleRemoved_bound A hA
  let C : Real := max Ch (1 / d + K)
  have hC : 0 < C := hCh.trans_le (le_max_left _ _)
  let B : Real := max 1 (d / e)
  let H₀ : Real := Real.exp B
  refine ⟨d, C, H₀, hd, hC, ?_⟩
  intro H t hH ht
  let L : Real := Real.log (3 + H)
  let β : Real := 1 - d / L
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBde : d / e ≤ B := le_max_right _ _
  have hHpos : 0 < H := by
    have hexp : 0 < Real.exp B := Real.exp_pos B
    dsimp [H₀] at hH
    linarith
  have harg : 0 < 3 + H := by linarith
  have hlogLower : B ≤ L := by
    have hmono := Real.log_le_log (Real.exp_pos B)
      (show Real.exp B ≤ 3 + H by
        dsimp [H₀] at hH
        linarith)
    rw [Real.log_exp] at hmono
    simpa only [L] using hmono
  have hL1 : 1 ≤ L := hB1.trans hlogLower
  have hL : 0 < L := by linarith
  have hde : d / L ≤ e := by
    apply (div_le_iff₀ hL).2
    have hmul : d ≤ e * B := by
      have := (div_le_iff₀ he).1 hBde
      nlinarith
    nlinarith
  have hβ0 : 0 < β := by
    dsimp [β]
    have : e ≤ 1 / 2 := hehalf
    linarith
  have hβ1 : β < 1 := by
    dsimp [β]
    have := div_pos hd hL
    linarith
  have hpair :
      (‖taoZetaLogDerivative
          ((β : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2) ∧
        riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
    by_cases hfreq : U₀ ≤ taoLogFrequency t
    · have hh := hhigh H t hHpos.le ht hfreq
      obtain ⟨hb, hz⟩ := hh β le_rfl hβ1.le
      exact ⟨hb.trans (mul_le_mul_of_nonneg_right (le_max_left Ch (1 / d + K))
        (sq_nonneg L)), hz⟩
    · have hfreqA : taoLogFrequency t ≤ A := by
        dsimp [A]
        have hlt : taoLogFrequency t < U₀ := lt_of_not_ge hfreq
        exact hlt.le.trans (le_max_left _ _)
      have hβstrip : 1 - e ≤ β := by dsimp [β]; linarith
      obtain ⟨hHnz, hHbound⟩ := hlow t β hfreqA hβstrip (by linarith [he])
      let s : Complex := (β : Complex) + (t : Complex) * Complex.I
      have hs1 : s ≠ 1 := by
        intro hs
        have hre := congrArg Complex.re hs
        simp [s] at hre
        linarith
      have hzeta : riemannZeta s ≠ 0 := by
        intro hz
        rw [taoZetaPoleRemoved_of_ne_one hs1, hz, mul_zero] at hHnz
        exact hHnz rfl
      have hfull := norm_taoZetaLogDerivative_le_of_poleRemoved_bound
        hs1 hzeta (B := K) (by simpa only [s] using hHbound)
      have hreNorm : d / L ≤ ‖s - 1‖ := by
        have hre := Complex.abs_re_le_norm (s - 1)
        have hdL : 0 ≤ d / L := (div_pos hd hL).le
        simpa [s, β, abs_of_nonneg hdL] using hre
      have hpole : 1 / ‖s - 1‖ ≤ L / d := by
        have hdLpos : 0 < d / L := div_pos hd hL
        have hinv := one_div_le_one_div_of_le hdLpos hreNorm
        calc
          1 / ‖s - 1‖ ≤ 1 / (d / L) := hinv
          _ = L / d := by field_simp [hd.ne', hL.ne']
      have hlowBound : L / d + K ≤ (1 / d + K) * L ^ 2 := by
        have hK0 : 0 ≤ K := hK.le
        have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL1
        have hLin : L ≤ L ^ 2 := by nlinarith
        have hdInv : 0 < 1 / d := one_div_pos.mpr hd
        calc
          L / d + K = (1 / d) * L + K := by ring
          _ ≤ (1 / d) * L ^ 2 + K * L ^ 2 := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hLin hdInv.le)
              (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLsq hK0)
          _ = (1 / d + K) * L ^ 2 := by ring
      have hCdom : 1 / d + K ≤ C := le_max_right _ _
      exact ⟨hfull.trans (add_le_add_left hpole K) |>.trans hlowBound |>.trans
          (mul_le_mul_of_nonneg_right hCdom (sq_nonneg L)),
        by simpa only [s] using hzeta⟩
  simpa only [L, β] using
    (show 0 < β ∧ β < 1 ∧
        ‖taoZetaLogDerivative
          ((β : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2 ∧
        riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 from
      ⟨hβ0, hβ1, hpair.1, hpair.2⟩)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronLeftBoundaryBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Set Complex


theorem integral_inv_sq_add_sq_neg_le_pi_div
    {β H : Real} (hβ : 0 < β) :
    (∫ t : Real in (-H)..H, (β ^ 2 + t ^ 2)⁻¹) ≤ Real.pi / β := by
  rw [integral_inv_sq_add_sq hβ.ne']
  have hdiff : Real.arctan (H / β) - Real.arctan (-H / β) ≤ Real.pi := by
    have htop := Real.arctan_lt_pi_div_two (H / β)
    have hbot := Real.neg_pi_div_two_lt_arctan (-H / β)
    linarith
  have hbinv : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ.le
  calc
    β⁻¹ * (Real.arctan (H / β) - Real.arctan (-H / β)) ≤
        β⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hdiff hbinv
    _ = Real.pi / β := by ring

theorem norm_intervalIntegral_le_const_mul_pi_div
    {f : Real → Complex} {A β H : Real}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hβ : 0 < β)
    (hf : IntervalIntegrable f volume (-H) H)
    (hbound : ∀ t ∈ Set.Icc (-H) H,
      ‖f t‖ ≤ A * (β ^ 2 + t ^ 2)⁻¹) :
    ‖∫ t : Real in (-H)..H, f t‖ ≤ A * (Real.pi / β) := by
  have hmajor : IntervalIntegrable
      (fun t : Real => A * (β ^ 2 + t ^ 2)⁻¹) volume (-H) H := by
    apply Continuous.intervalIntegrable
    have hden : ∀ t : Real, β ^ 2 + t ^ 2 ≠ 0 := by
      intro t
      have : 0 < β ^ 2 + t ^ 2 := by nlinarith [sq_pos_of_pos hβ, sq_nonneg t]
      exact this.ne'
    have hc : Continuous (fun t : Real => β ^ 2 + t ^ 2) := by fun_prop
    exact continuous_const.mul (hc.inv₀ hden)
  calc
    ‖∫ t : Real in (-H)..H, f t‖ ≤
        ∫ t : Real in (-H)..H, ‖f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ t : Real in (-H)..H, A * (β ^ 2 + t ^ 2)⁻¹ :=
      intervalIntegral.integral_mono_on (by linarith) hf.norm hmajor hbound
    _ = A * ∫ t : Real in (-H)..H, (β ^ 2 + t ^ 2)⁻¹ := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ A * (Real.pi / β) :=
      mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_neg_le_pi_div hβ) hA

theorem continuousAt_taoPerronFullIntegrand
    {x : Real} (hx : 0 < x) {s : Complex}
    (hs1 : s ≠ 1) (hzeta : riemannZeta s ≠ 0)
    (hs0 : s ≠ 0) (hsplus : s + 1 ≠ 0) :
    ContinuousAt (taoPerronFullIntegrand x) s := by
  have hzAn : AnalyticAt Complex riemannZeta s :=
    analyticOn_riemannZeta s (by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hs1)
  have hlog : ContinuousAt taoZetaLogDerivative s := by
    unfold taoZetaLogDerivative
    exact hzAn.deriv.continuousAt.neg.div hzAn.continuousAt hzeta
  have hfactor :=
    (differentiableAt_taoPerronAnalyticFactor hx hs0 hsplus).continuousAt
  unfold taoPerronFullIntegrand
  exact hlog.mul hfactor

theorem exists_taoPerron_left_boundary_pointwise_bound :
    ∃ d C H₀ : Real, 0 < d ∧ 0 < C ∧ 0 ≤ H₀ ∧
      ∀ H t x : Real,
        H₀ ≤ H → |t| ≤ H → 0 < x →
        let L := Real.log (3 + H)
        let β := 1 - d / L
        0 < β ∧ β < 1 ∧
          (‖taoPerronFullIntegrand x
              ((β : Complex) + (t : Complex) * Complex.I)‖ ≤
            C * L ^ 2 * x ^ β * (β ^ 2 + t ^ 2)⁻¹) ∧
          riemannZeta ((β : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
  obtain ⟨d, C, H₁, hd, hC, hlog⟩ :=
    exists_taoPNT_fixed_left_global_logDerivative_log_sq
  let H₀ : Real := max H₁ 0
  have hH₀ : 0 ≤ H₀ := le_max_right _ _
  refine ⟨d, C, H₀, hd, hC, hH₀, ?_⟩
  intro H t x hH ht hx
  let L : Real := Real.log (3 + H)
  let β : Real := 1 - d / L
  have hH1 : H₁ ≤ H := (le_max_left H₁ 0).trans hH
  obtain ⟨hβ, hβ1, hL, hzeta⟩ := hlog H t hH1 ht
  have hfactor := norm_taoPerronAnalyticFactor_vertical_le
    (x := x) (σ := β) (t := t) hx hβ
  refine ⟨hβ, hβ1, ?_, hzeta⟩
  change ‖taoPerronFullIntegrand x
      ((β : Complex) + (t : Complex) * Complex.I)‖ ≤
    C * L ^ 2 * x ^ β * (β ^ 2 + t ^ 2)⁻¹
  unfold taoPerronFullIntegrand
  rw [norm_mul]
  calc
    ‖taoZetaLogDerivative (↑β + ↑t * Complex.I)‖ *
        ‖taoPerronAnalyticFactor x (↑β + ↑t * Complex.I)‖ ≤
      (C * L ^ 2) * (x ^ β * (1 / (β ^ 2 + t ^ 2))) := by
        exact mul_le_mul hL hfactor (norm_nonneg _) (by positivity)
    _ = C * L ^ 2 * x ^ β * (β ^ 2 + t ^ 2)⁻¹ := by
      rw [one_div]
      ring

theorem exists_taoPerron_left_boundary_integral_bound :
    ∃ d C H₀ : Real, 0 < d ∧ 0 < C ∧ 0 ≤ H₀ ∧
      ∀ H x : Real,
        H₀ ≤ H → 0 < x →
        let L := Real.log (3 + H)
        let β := 1 - d / L
        ‖∫ t : Real in (-H)..H,
            taoPerronFullIntegrand x
              ((β : Complex) + (t : Complex) * Complex.I)‖ ≤
          C * L ^ 2 * x ^ β * (Real.pi / β) := by
  obtain ⟨d, C, H₀, hd, hC, hH₀, hpoint⟩ :=
    exists_taoPerron_left_boundary_pointwise_bound
  refine ⟨d, C, H₀, hd, hC, hH₀, ?_⟩
  intro H x hH hx
  let L : Real := Real.log (3 + H)
  let β : Real := 1 - d / L
  have hH0 : 0 ≤ H := hH₀.trans hH
  have hdata (t : Real) (ht : t ∈ Set.Icc (-H) H) :=
    hpoint H t x hH (abs_le.mpr ht) hx
  have hzeroMem : (0 : Real) ∈ Set.Icc (-H) H := ⟨by linarith, hH0⟩
  have hβ : 0 < β := (hdata 0 hzeroMem).1
  have hf : IntervalIntegrable (fun t : Real =>
      taoPerronFullIntegrand x
        ((β : Complex) + (t : Complex) * Complex.I)) volume (-H) H := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have htIcc : t ∈ Set.Icc (-H) H := by
      rwa [Set.uIcc_of_le (by linarith)] at ht
    have hdt := hdata t htIcc
    have hβ0 : 0 < β := hdt.1
    have hβ1 : β < 1 := hdt.2.1
    have hzeta := hdt.2.2.2
    let s : Complex := (β : Complex) + (t : Complex) * Complex.I
    have hs1 : s ≠ 1 := by
      intro hs
      have hre := congrArg Complex.re hs
      simp [s] at hre
      linarith
    have hs0 : s ≠ 0 := by
      intro hs
      have hre := congrArg Complex.re hs
      simp [s] at hre
      linarith
    have hsplus : s + 1 ≠ 0 := by
      intro hs
      have hre := congrArg Complex.re hs
      simp [s] at hre
      linarith
    have hline : Continuous (fun u : Real =>
        (β : Complex) + (u : Complex) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have houter := continuousAt_taoPerronFullIntegrand hx hs1
      (by simpa only [s] using hzeta) hs0 hsplus
    have hcomp : ContinuousAt
        (taoPerronFullIntegrand x ∘ fun u : Real =>
          (β : Complex) + (u : Complex) * Complex.I) t :=
      houter.comp (f := fun u : Real =>
        (β : Complex) + (u : Complex) * Complex.I) hline.continuousAt
    simpa only [Function.comp_apply, s] using! hcomp.continuousWithinAt
  apply norm_intervalIntegral_le_const_mul_pi_div hH0
    (mul_nonneg (mul_nonneg hC.le (sq_nonneg L)) (Real.rpow_nonneg hx.le _)) hβ hf
  intro t ht
  simpa only [L, β, mul_assoc] using (hdata t ht).2.2.1

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPNTHolomorphicStripBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_taoPNT_fixed_holomorphic_high_strip :
    ∃ d C U₀ : Real, 0 < d ∧ 0 < C ∧
      ∀ H t γ : Real,
        0 ≤ H → |t| ≤ H → U₀ ≤ taoLogFrequency t →
        let L := Real.log (3 + H)
        let β := 1 - d / L
        β ≤ γ → γ ≤ 1 + d / L →
        taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 ∧
        ‖logDeriv taoZetaPoleRemoved
          ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2 := by
  obtain ⟨d, C, U₀, hd, hC, hstrip⟩ :=
    exists_eventual_taoPNT_poleRemoved_logDerivative_log_sq
  refine ⟨d, C, U₀, hd, hC, ?_⟩
  intro H t γ hH ht hhigh
  let Pt : Real := taoPNTFrequency t
  let PH : Real := 3 + H
  let Lt : Real := Real.log Pt
  let LH : Real := Real.log PH
  let βt : Real := 1 - d / Lt
  let βH : Real := 1 - d / LH
  change βH ≤ γ → γ ≤ 1 + d / LH →
    taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 ∧
      ‖logDeriv taoZetaPoleRemoved
        ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * LH ^ 2
  intro hβHγ hγ1
  have hPt : 1 < Pt := taoPNTFrequency_gt_one t
  have hPH : 1 < PH := by dsimp [PH]; linarith
  have hPtpos : 0 < Pt := hPt.trans' zero_lt_one
  have hPtPH : Pt ≤ PH := by
    dsimp [Pt, PH]
    unfold taoPNTFrequency
    linarith
  have hlogOrder : Lt ≤ LH := by
    dsimp [Lt, LH]
    exact Real.log_le_log hPtpos hPtPH
  have hLt : 0 < Lt := by dsimp [Lt]; exact Real.log_pos hPt
  have hLH : 0 < LH := by dsimp [LH]; exact Real.log_pos hPH
  have hdiv : d / LH ≤ d / Lt :=
    div_le_div_of_nonneg_left hd.le hLt hlogOrder
  have hβ : βt ≤ βH := by dsimp [βt, βH]; linarith
  obtain ⟨hbound, hzeta⟩ := hstrip t hhigh γ (hβ.trans hβHγ) (by linarith)
  have hsq : Lt ^ 2 ≤ LH ^ 2 := by nlinarith
  have hHnz : taoZetaPoleRemoved
      ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 := by
    by_cases hs1 : ((γ : Complex) + (t : Complex) * Complex.I) = 1
    · rw [hs1]
      simp
    · rw [taoZetaPoleRemoved_of_ne_one hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) hzeta
  refine ⟨hHnz, ?_⟩
  exact hbound.trans (mul_le_mul_of_nonneg_left hsq hC.le)

theorem exists_taoPNT_fixed_holomorphic_global_strip :
    ∃ d C H₀ : Real, 0 < d ∧ 0 < C ∧
      ∀ H t γ : Real,
        H₀ ≤ H → |t| ≤ H →
        let L := Real.log (3 + H)
        let β := 1 - d / L
        0 < β ∧ β < 1 ∧
        (β ≤ γ → γ ≤ 1 + d / L →
          taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 ∧
          ‖logDeriv taoZetaPoleRemoved
            ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2) := by
  obtain ⟨d, Ch, U₀, hd, hCh, hhigh⟩ :=
    exists_taoPNT_fixed_holomorphic_high_strip
  let A : Real := max U₀ 0
  obtain ⟨e, K, he, hehalf, hK, hlow⟩ :=
    exists_taoPNT_low_frequency_poleRemoved_bound A (le_max_right _ _)
  let C : Real := max Ch K
  have hC : 0 < C := hCh.trans_le (le_max_left _ _)
  let B : Real := max 1 (d / e)
  let H₀ : Real := Real.exp B
  refine ⟨d, C, H₀, hd, hC, ?_⟩
  intro H t γ hH ht
  let L : Real := Real.log (3 + H)
  let β : Real := 1 - d / L
  change 0 < β ∧ β < 1 ∧
    (β ≤ γ → γ ≤ 1 + d / L →
      taoZetaPoleRemoved ((γ : Complex) + (t : Complex) * Complex.I) ≠ 0 ∧
      ‖logDeriv taoZetaPoleRemoved
        ((γ : Complex) + (t : Complex) * Complex.I)‖ ≤ C * L ^ 2)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBde : d / e ≤ B := le_max_right _ _
  have hHpos : 0 < H := by
    dsimp [H₀] at hH
    linarith [Real.exp_pos B]
  have hlogLower : B ≤ L := by
    have hmono := Real.log_le_log (Real.exp_pos B)
      (show Real.exp B ≤ 3 + H by
        dsimp [H₀] at hH
        linarith)
    rw [Real.log_exp] at hmono
    simpa only [L] using hmono
  have hL1 : 1 ≤ L := hB1.trans hlogLower
  have hL : 0 < L := by linarith
  have hde : d / L ≤ e := by
    apply (div_le_iff₀ hL).2
    have := (div_le_iff₀ he).1 hBde
    nlinarith
  have hβ0 : 0 < β := by dsimp [β]; linarith [hehalf]
  have hβ1 : β < 1 := by dsimp [β]; linarith [div_pos hd hL]
  refine ⟨hβ0, hβ1, ?_⟩
  intro hβγ hγ1
  by_cases hfreq : U₀ ≤ taoLogFrequency t
  · obtain ⟨hHnz, hb⟩ := hhigh H t γ hHpos.le ht hfreq hβγ hγ1
    exact ⟨hHnz, hb.trans (mul_le_mul_of_nonneg_right
      (le_max_left Ch K) (sq_nonneg L))⟩
  · have hfreqA : taoLogFrequency t ≤ A := by
      have hlt := (lt_of_not_ge hfreq).le
      exact hlt.trans (le_max_left _ _)
    have hβstrip : 1 - e ≤ β := by dsimp [β]; linarith
    obtain ⟨hHnz, hb⟩ := hlow t γ hfreqA (hβstrip.trans hβγ) (by linarith)
    exact ⟨hHnz, (hb.trans (le_max_right Ch K)).trans
      (by have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL1
          have hC0 : 0 ≤ C := hC.le
          nlinarith)⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronHorizontalBoundaryBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Set Complex


theorem taoPerron_horizontal_boundary_bound_of_strip
    {δ C L H x : Real} (hδpos : 0 < δ) (hC : 0 ≤ C)
    (hHpos : 0 < H) (hx : 1 ≤ x)
    (hstrip : ∀ T u : Real, |T| ≤ H → 1 - δ ≤ u → u ≤ 1 + δ →
      taoZetaPoleRemoved ((u : Complex) + (T : Complex) * I) ≠ 0 ∧
      ‖logDeriv taoZetaPoleRemoved ((u : Complex) + (T : Complex) * I)‖ ≤ C * L ^ 2) :
        let β := 1 - δ
        let σ := 1 + δ
        ‖(∫ u : Real in β..σ,
              taoPerronFullIntegrand x
                ((u : Complex) + ((-H : Real) : Complex) * Complex.I)) -
            ∫ u : Real in β..σ,
              taoPerronFullIntegrand x
                ((u : Complex) + (H : Complex) * Complex.I)‖ ≤
          4 * δ * (1 / H + C * L ^ 2) * x ^ σ * (1 / H ^ 2) := by
  let β : Real := 1 - δ
  let σ : Real := 1 + δ
  have hβσ : β ≤ σ := by dsimp [β, σ]; linarith
  have hpoint (T u : Real) (hT : T = H ∨ T = -H)
      (huβ : β ≤ u) (huσ : u ≤ σ) :
      ‖taoPerronFullIntegrand x
          ((u : Complex) + (T : Complex) * Complex.I)‖ ≤
        (1 / H + C * L ^ 2) * x ^ σ * (1 / H ^ 2) := by
    have hTabs : |T| = H := by rcases hT with rfl | rfl <;> simp [hHpos.le]
    obtain ⟨hHnz, hHlog⟩ := hstrip T u hTabs.le huβ huσ
    let s : Complex := (u : Complex) + (T : Complex) * Complex.I
    have hs1 : s ≠ 1 := by
      intro hs
      have him := congrArg Complex.im hs
      simp [s] at him
      have hTne : T ≠ 0 := by intro h; rw [h, abs_zero] at hTabs; linarith
      exact hTne him
    have hzeta : riemannZeta s ≠ 0 := by
      intro hz
      rw [taoZetaPoleRemoved_of_ne_one hs1, hz, mul_zero] at hHnz
      exact hHnz rfl
    have hlogFull := norm_taoZetaLogDerivative_le_of_poleRemoved_bound
      hs1 hzeta (B := C * L ^ 2) (by simpa only [s] using hHlog)
    have himNorm : H ≤ ‖s - 1‖ := by
      have hi := Complex.abs_im_le_norm (s - 1)
      simpa [s, hTabs] using hi
    have hpole : 1 / ‖s - 1‖ ≤ 1 / H :=
      one_div_le_one_div_of_le hHpos himNorm
    have hlogBound : ‖taoZetaLogDerivative s‖ ≤ 1 / H + C * L ^ 2 :=
      hlogFull.trans (add_le_add_left hpole _)
    have hfactor0 := norm_taoPerronAnalyticFactor_horizontal_le
      (x := x) (u := u) (T := T) (by linarith) (by
        intro hT0
        rw [hT0, abs_zero] at hTabs
        linarith)
    have hpow : x ^ u ≤ x ^ σ :=
      Real.rpow_le_rpow_of_exponent_le hx huσ
    have hfactor : ‖taoPerronAnalyticFactor x s‖ ≤
        x ^ σ * (1 / H ^ 2) := by
      have hsq : T ^ 2 = H ^ 2 := by nlinarith [sq_abs T, sq_abs H, hTabs]
      simpa only [s, hsq] using hfactor0.trans
        (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 1 / T ^ 2))
    unfold taoPerronFullIntegrand
    rw [norm_mul]
    have hm := mul_le_mul hlogBound hfactor (norm_nonneg
      (taoPerronAnalyticFactor x s)) (by positivity : 0 ≤ 1 / H + C * L ^ 2)
    simpa only [s, mul_assoc] using hm
  have hbottom := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := β) (b := σ)
    (C := (1 / H + C * L ^ 2) * x ^ σ * (1 / H ^ 2))
    (fun u hu => by
      have hu' := Set.uIoc_subset_uIcc hu
      rw [Set.uIcc_of_le hβσ] at hu'
      exact hpoint (-H) u (Or.inr rfl) hu'.1 hu'.2)
  have htop := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := β) (b := σ)
    (C := (1 / H + C * L ^ 2) * x ^ σ * (1 / H ^ 2))
    (fun u hu => by
      have hu' := Set.uIoc_subset_uIcc hu
      rw [Set.uIcc_of_le hβσ] at hu'
      exact hpoint H u (Or.inl rfl) hu'.1 hu'.2)
  have hwidth : |σ - β| = 2 * δ := by
    dsimp [σ, β]
    rw [abs_of_pos (by linarith)]
    ring
  calc
    ‖(∫ u : Real in β..σ, taoPerronFullIntegrand x (↑u + ↑(-H) * Complex.I)) -
        ∫ u : Real in β..σ, taoPerronFullIntegrand x (↑u + ↑H * Complex.I)‖ ≤
      ‖∫ u : Real in β..σ, taoPerronFullIntegrand x (↑u + ↑(-H) * Complex.I)‖ +
        ‖∫ u : Real in β..σ, taoPerronFullIntegrand x (↑u + ↑H * Complex.I)‖ := norm_sub_le _ _
    _ ≤ 2 * ((1 / H + C * L ^ 2) * x ^ σ * (1 / H ^ 2) * |σ - β|) := by linarith
    _ = 4 * δ * (1 / H + C * L ^ 2) * x ^ σ * (1 / H ^ 2) := by
      rw [hwidth]
      ring

theorem exists_taoPerron_horizontal_boundary_bound :
    ∃ d C H₀ : Real, 0 < d ∧ 0 < C ∧
      ∀ H x : Real,
        H₀ ≤ H → 1 ≤ x →
        let L := Real.log (3 + H)
        let δ := d / L
        let β := 1 - δ
        let σ := 1 + δ
        ‖(∫ u : Real in β..σ,
              taoPerronFullIntegrand x ((u : Complex) + ((-H : Real) : Complex) * I)) -
            ∫ u : Real in β..σ,
              taoPerronFullIntegrand x ((u : Complex) + (H : Complex) * I)‖ ≤
          4 * δ * (1 / H + C * L ^ 2) * x ^ σ * (1 / H ^ 2) := by
  obtain ⟨d, C, H₁, hd, hC, hstrip⟩ := exists_taoPNT_fixed_holomorphic_global_strip
  refine ⟨d, C, max H₁ 1, hd, hC, ?_⟩
  intro H x hH hx
  have hH1 := (le_max_left H₁ 1).trans hH
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one ((le_max_right H₁ 1).trans hH)
  have hLpos : 0 < Real.log (3 + H) := Real.log_pos (by linarith)
  apply taoPerron_horizontal_boundary_bound_of_strip (div_pos hd hLpos) hC.le hHpos hx
  intro T u hT hu0 hu1
  exact (hstrip H T u hH1 hT).2.2 hu0 hu1

end

end Erdos1212Kernel
end
