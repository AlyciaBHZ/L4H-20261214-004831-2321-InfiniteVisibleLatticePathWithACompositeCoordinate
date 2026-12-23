import Erdos1212Kernel.Part011
import Erdos1212Kernel.Part018
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Chebyshev

/- Erdos1212Kernel.TaoPerronContourEstimates -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Set Complex


theorem taoPerron_vertical_intervalIntegrable
    {β H x : Real} (hβ : 0 < β) (hβ1 : β ≠ 1) (hH : 0 ≤ H) (hx : 0 < x)
    (hnz : ∀ t ∈ Icc (-H) H, riemannZeta ((β : Complex) + (t : Complex) * I) ≠ 0) :
    IntervalIntegrable (fun t : Real =>
      taoPerronFullIntegrand x ((β : Complex) + (t : Complex) * I)) volume (-H) H := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have ht' : t ∈ Icc (-H) H := by simpa only [uIcc_of_le (neg_le_self hH)] using ht
  let s : Complex := (β : Complex) + (t : Complex) * I
  have hs1 : s ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp [s] at hr
    exact hβ1 hr
  have hs0 : s ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [s] at hr
    linarith
  have hsplus : s + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [s] at hr
    linarith
  have hout := continuousAt_taoPerronFullIntegrand hx hs1 (hnz t ht') hs0 hsplus
  have hline : Continuous (fun u : Real => (β : Complex) + (u : Complex) * I) := by fun_prop
  exact (hout.comp (f := fun u : Real => (β : Complex) + (u : Complex) * I)
    hline.continuousAt).continuousWithinAt

theorem taoPerron_left_integral_bound_of_holomorphic
    {δ B H x : Real} (hδ : 0 < δ) (hδ1 : δ < 1) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hx : 0 < x)
    (hstrip : ∀ t : Real, |t| ≤ H →
      taoZetaPoleRemoved (((1 - δ : Real) : Complex) + (t : Complex) * I) ≠ 0 ∧
      ‖logDeriv taoZetaPoleRemoved
        (((1 - δ : Real) : Complex) + (t : Complex) * I)‖ ≤ B) :
    ‖∫ t : Real in (-H)..H,
      taoPerronFullIntegrand x (((1 - δ : Real) : Complex) + (t : Complex) * I)‖ ≤
        (1 / δ + B) * x ^ (1 - δ) * (Real.pi / (1 - δ)) := by
  let β : Real := 1 - δ
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hdata (t : Real) (ht : |t| ≤ H) :
      riemannZeta ((β : Complex) + (t : Complex) * I) ≠ 0 ∧
      ‖taoZetaLogDerivative ((β : Complex) + (t : Complex) * I)‖ ≤ 1 / δ + B := by
    obtain ⟨hHnz, hHbound⟩ := hstrip t ht
    let s : Complex := (β : Complex) + (t : Complex) * I
    have hs1 : s ≠ 1 := by
      intro h
      have hr := congrArg Complex.re h
      simp [s] at hr
      linarith
    have hnz : riemannZeta s ≠ 0 := by
      intro h
      rw [taoZetaPoleRemoved_of_ne_one hs1, h, mul_zero] at hHnz
      exact hHnz rfl
    have hdist : δ ≤ ‖s - 1‖ := by
      simpa [s, β, abs_of_pos hδ] using Complex.abs_re_le_norm (s - 1)
    have hpole := one_div_le_one_div_of_le hδ hdist
    exact ⟨hnz, (norm_taoZetaLogDerivative_le_of_poleRemoved_bound hs1 hnz hHbound).trans
      (add_le_add hpole le_rfl)⟩
  have hint := taoPerron_vertical_intervalIntegrable hβ hβ1.ne hH hx
    (fun t ht => (hdata t (abs_le.mpr ht)).1)
  apply norm_intervalIntegral_le_const_mul_pi_div hH (by positivity) hβ hint
  intro t ht
  have hlog := (hdata t (abs_le.mpr ht)).2
  have hk := norm_taoPerronAnalyticFactor_vertical_le (t := t) hx hβ
  have hm := mul_le_mul hlog hk (norm_nonneg _) (by positivity : 0 ≤ 1 / δ + B)
  simpa only [taoPerronFullIntegrand, norm_mul, one_div, mul_assoc] using hm

theorem taoPerron_truncated_right_error_of_strip
    {δ C L H x : Real} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 ≤ C)
    (hH : 0 < H) (hx : 1 ≤ x)
    (hstrip : ∀ t u : Real, |t| ≤ H → 1 - δ ≤ u → u ≤ 1 + δ →
      taoZetaPoleRemoved ((u : Complex) + (t : Complex) * I) ≠ 0 ∧
      ‖logDeriv taoZetaPoleRemoved ((u : Complex) + (t : Complex) * I)‖ ≤ C * L ^ 2) :
    ‖(∫ t : Real in (-H)..H,
        taoPerronFullIntegrand x (((1 + δ : Real) : Complex) + (t : Complex) * I)) -
        (x : Complex) * (Real.pi : Complex)‖ ≤
      (1 / δ + C * L ^ 2) * x ^ (1 - δ) * (Real.pi / (1 - δ)) +
        4 * δ * (1 / H + C * L ^ 2) * x ^ (1 + δ) * (1 / H ^ 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hβ0 : 0 < 1 - δ := by linarith
  have hβ1 : 1 - δ < 1 := by linarith
  have hσ : 1 < 1 + δ := by linarith
  have hzero : ∀ s ∈ Icc (1 - δ) (1 + δ) ×ℂ Icc (-H) H,
      s = 1 ∨ riemannZeta s ≠ 0 := by
    intro s hs
    rcases eq_or_ne s 1 with hs1 | hs1
    · exact Or.inl hs1
    · right
      have hmem := Complex.mem_reProdIm.mp hs
      have hHnz := (hstrip s.im s.re (abs_le.mpr hmem.2) hmem.1.1 hmem.1.2).1
      rw [Complex.re_add_im, taoZetaPoleRemoved_of_ne_one hs1] at hHnz
      exact (mul_ne_zero_iff.mp hHnz).2
  have hboundary := taoPerronFullIntegrand_rectangle_boundary hβ0 hβ1 hσ hH hx0 hzero
  have hleft := taoPerron_left_integral_bound_of_holomorphic hδ hδ1
    (mul_nonneg hC (sq_nonneg L)) hH.le hx0
    (fun t ht => hstrip t (1 - δ) ht le_rfl (by linarith))
  have hhorizontal := taoPerron_horizontal_boundary_bound_of_strip hδ hC hH hx hstrip
  let V (u : Real) : Complex := ∫ t : Real in (-H)..H,
    taoPerronFullIntegrand x ((u : Complex) + (t : Complex) * I)
  let E : Complex := (∫ u : Real in (1 - δ)..(1 + δ),
      taoPerronFullIntegrand x ((u : Complex) + ((-H : Real) : Complex) * I)) -
    ∫ u : Real in (1 - δ)..(1 + δ),
      taoPerronFullIntegrand x ((u : Complex) + (H : Complex) * I)
  have hboundary' : E + I * V (1 + δ) - I * V (1 - δ) = (x : Complex) * Real.pi * I :=
    hboundary
  have hidentity : V (1 + δ) - (x : Complex) * Real.pi = V (1 - δ) + I * E := by
    have hm := congrArg (fun z : Complex => -I * z) hboundary'
    simp only [mul_sub, mul_add, neg_mul, ← mul_assoc, I_mul_I, neg_neg, one_mul] at hm
    have hIR : -(I * (x : Complex) * Real.pi * I) = (x : Complex) * Real.pi := by
      calc
        _ = -((x : Complex) * Real.pi * (I * I)) := by ring
        _ = _ := by rw [I_mul_I]; ring
    rw [hIR] at hm
    linear_combination hm
  change ‖V (1 + δ) - (x : Complex) * Real.pi‖ ≤ _
  rw [hidentity]
  calc
    ‖V (1 - δ) + I * E‖ ≤ ‖V (1 - δ)‖ + ‖I * E‖ := norm_add_le _ _
    _ = ‖V (1 - δ)‖ + ‖E‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ _ := add_le_add hleft hhorizontal

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronRightLine -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Set Complex


def taoPerronRightLineConstant (σ : Real) : Real :=
  (Real.log 4 + 4) * (1 + 1 / (σ - 1))

theorem taoPerronRightLineConstant_pos {σ : Real} (hσ : 1 < σ) :
    0 < taoPerronRightLineConstant σ := by
  unfold taoPerronRightLineConstant
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hd : 0 < σ - 1 := by linarith
  positivity

theorem norm_taoZetaLogDerivative_right_line {σ : Real} (hσ : 1 < σ) (t : Real) :
    ‖taoZetaLogDerivative ((σ : Complex) + (t : Complex) * I)‖ ≤
      taoPerronRightLineConstant σ := by
  have hs : 1 < ((σ : Complex) + (t : Complex) * I).re := by simpa using hσ
  rw [taoZetaLogDerivative_eq_vonMangoldtLSeries hs]
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  rw [hsum.norm.tsum_eq_zero_add]
  simp only [LSeries.term_zero, norm_zero, zero_add]
  have heq : (∑' n : Nat,
      ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : Complex))
        ((σ : Complex) + (t : Complex) * I) (n + 1)‖) =
      ∑' n : Nat, ArithmeticFunction.vonMangoldt (n + 1) *
        ((n + 1 : Nat) : Real) ^ (-σ) := by
    apply tsum_congr
    intro n
    rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero n)]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hre : ((σ : Complex) + (t : Complex) * I).re = σ := by simp
    rw [hre, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  rw [heq]
  exact taoVonMangoldt_dirichlet_tsum_le hσ

theorem norm_taoPerronFullIntegrand_right_line {σ x : Real}
    (hσ : 1 < σ) (hx : 0 < x) (t : Real) :
    ‖taoPerronFullIntegrand x ((σ : Complex) + (t : Complex) * I)‖ ≤
      (taoPerronRightLineConstant σ * x ^ σ) * (1 + t ^ 2)⁻¹ := by
  have hlog := norm_taoZetaLogDerivative_right_line hσ t
  have hk := norm_taoPerronAnalyticFactor_vertical_le (t := t) hx (by linarith : 0 < σ)
  have hinv : 1 / (σ ^ 2 + t ^ 2) ≤ (1 + t ^ 2)⁻¹ := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hk' := hk.trans (mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hx.le _))
  have hm := mul_le_mul hlog hk' (norm_nonneg _)
    (taoPerronRightLineConstant_pos hσ).le
  simpa only [taoPerronFullIntegrand, norm_mul, mul_assoc] using hm

theorem integrable_taoPerronFullIntegrand_right_line {σ x : Real}
    (hσ : 1 < σ) (hx : 0 < x) :
    Integrable (fun t : Real => taoPerronFullIntegrand x ((σ : Complex) + (t : Complex) * I)) := by
  have hmajor := integrable_inv_one_add_sq.const_mul (taoPerronRightLineConstant σ * x ^ σ)
  apply hmajor.mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro t
    let s : Complex := (σ : Complex) + (t : Complex) * I
    have hsre : s.re = σ := by simp [s]
    have hs1 : s ≠ 1 := by
      intro h; have hh := congrArg Complex.re h; rw [hsre] at hh; norm_num at hh; linarith
    have hs0 : s ≠ 0 := by
      intro h; have hh := congrArg Complex.re h; rw [hsre] at hh; norm_num at hh; linarith
    have hsp : s + 1 ≠ 0 := by
      intro h; have hh := congrArg Complex.re h; simp [hsre] at hh; linarith
    have hnz := riemannZeta_ne_zero_of_one_lt_re (s := s) (by rwa [hsre])
    have hout := continuousAt_taoPerronFullIntegrand hx hs1 hnz hs0 hsp
    exact hout.comp (f := fun u : Real => (σ : Complex) + (u : Complex) * I) (by fun_prop)
  · filter_upwards with t
    exact norm_taoPerronFullIntegrand_right_line hσ hx t

theorem tao_abs_arctan_le_abs (q : Real) : |Real.arctan q| ≤ |q| := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := q) (C := 1) (f := fun t : Real => (1 + t ^ 2)⁻¹) (by
      intro t _ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))
  simpa only [integral_inv_one_add_sq, Real.arctan_zero, sub_zero, one_mul,
    Real.norm_eq_abs] using hb

theorem tao_integral_tail_inv_one_add_sq {H : Real} (hH : 0 < H) :
    (∫ t : Real in (Ioc (-H) H)ᶜ, (1 + t ^ 2)⁻¹) ≤ 2 / H := by
  rw [compl_Ioc, setIntegral_union (Iic_disjoint_Ioi (by linarith)) measurableSet_Ioi
    integrable_inv_one_add_sq.integrableOn integrable_inv_one_add_sq.integrableOn,
    integral_Iic_inv_one_add_sq, integral_Ioi_inv_one_add_sq, Real.arctan_neg]
  have hsmall : Real.arctan H⁻¹ ≤ 1 / H := by
    exact (le_abs_self _).trans (by simpa [abs_of_pos hH] using tao_abs_arctan_le_abs H⁻¹)
  rw [Real.arctan_inv_of_pos hH] at hsmall
  calc
    -Real.arctan H + Real.pi / 2 + (Real.pi / 2 - Real.arctan H) =
        2 * (Real.pi / 2 - Real.arctan H) := by ring
    _ ≤ 2 * (1 / H) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ = 2 / H := by ring

theorem taoPerron_right_line_tail_bound {σ x H : Real}
    (hσ : 1 < σ) (hx : 0 < x) (hH : 0 < H) :
    ‖(∫ t : Real, taoPerronFullIntegrand x ((σ : Complex) + (t : Complex) * I)) -
      ∫ t : Real in (-H)..H,
        taoPerronFullIntegrand x ((σ : Complex) + (t : Complex) * I)‖ ≤
      (taoPerronRightLineConstant σ * x ^ σ) * (2 / H) := by
  have hint := integrable_taoPerronFullIntegrand_right_line hσ hx
  rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_compl measurableSet_Ioc hint]
  have hmajor := (integrable_inv_one_add_sq.const_mul
    (taoPerronRightLineConstant σ * x ^ σ)).integrableOn (s := (Ioc (-H) H)ᶜ)
  calc
    _ ≤ ∫ t : Real in (Ioc (-H) H)ᶜ,
        (taoPerronRightLineConstant σ * x ^ σ) * (1 + t ^ 2)⁻¹ := by
      apply norm_integral_le_of_norm_le hmajor
      exact Filter.Eventually.of_forall (norm_taoPerronFullIntegrand_right_line hσ hx)
    _ = (taoPerronRightLineConstant σ * x ^ σ) *
        ∫ t : Real in (Ioc (-H) H)ᶜ, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (tao_integral_tail_inv_one_add_sq hH) (by
      exact mul_nonneg (taoPerronRightLineConstant_pos hσ).le (Real.rpow_nonneg hx.le _))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronRieszError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory Set Complex


def taoPerronErrorBudget (δ C L H x : Real) : Real :=
  (taoPerronRightLineConstant (1 + δ) * x ^ (1 + δ)) * (2 / H) +
  ((1 / δ + C * L ^ 2) * x ^ (1 - δ) * (Real.pi / (1 - δ)) +
    4 * δ * (1 / H + C * L ^ 2) * x ^ (1 + δ) * (1 / H ^ 2))

theorem taoVonMangoldtRieszSum_error_of_strip
    {δ C L H x : Real} (hδ : 0 < δ) (hδ1 : δ < 1) (hC : 0 ≤ C)
    (hH : 0 < H) (hx : 1 ≤ x)
    (hstrip : ∀ t u : Real, |t| ≤ H → 1 - δ ≤ u → u ≤ 1 + δ →
      taoZetaPoleRemoved ((u : Complex) + (t : Complex) * I) ≠ 0 ∧
      ‖logDeriv taoZetaPoleRemoved ((u : Complex) + (t : Complex) * I)‖ ≤ C * L ^ 2) :
    ‖taoVonMangoldtRieszSum x - (x : Complex) / 2‖ ≤
      taoPerronErrorBudget δ C L H x / (2 * Real.pi) := by
  have hσ : 1 < 1 + δ := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let J : Complex := ∫ t : Real,
    taoPerronFullIntegrand x (((1 + δ : Real) : Complex) + (t : Complex) * I)
  let JH : Complex := ∫ t : Real in (-H)..H,
    taoPerronFullIntegrand x (((1 + δ : Real) : Complex) + (t : Complex) * I)
  have htail := taoPerron_right_line_tail_bound hσ hx0 hH
  have hfinite := taoPerron_truncated_right_error_of_strip hδ hδ1 hC hH hx hstrip
  have herror : ‖J - (x : Complex) * Real.pi‖ ≤ taoPerronErrorBudget δ C L H x := by
    calc
      ‖J - (x : Complex) * Real.pi‖ ≤ ‖J - JH‖ + ‖JH - (x : Complex) * Real.pi‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add htail hfinite
  have hperron : taoVonMangoldtRieszSum x = ((1 / (2 * Real.pi) : Real) : Complex) * J := by
    simpa only [J, taoPerronFullIntegrand, taoPerronAnalyticFactor, mul_assoc] using
      taoVonMangoldtRieszSum_perron_identity hσ hx0
  have hid : taoVonMangoldtRieszSum x - (x : Complex) / 2 =
      ((1 / (2 * Real.pi) : Real) : Complex) * (J - (x : Complex) * Real.pi) := by
    rw [hperron]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    <;> ring
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  calc
    _ ≤ (1 / (2 * Real.pi)) * taoPerronErrorBudget δ C L H x :=
      mul_le_mul_of_nonneg_left herror (by positivity)
    _ = _ := by ring

theorem exists_taoVonMangoldtRieszSum_quantitative_error :
    ∃ d C H₀ : Real, 0 < d ∧ 0 < C ∧ 1 ≤ H₀ ∧
      ∀ H x : Real, H₀ ≤ H → 1 ≤ x →
        let L := Real.log (3 + H)
        let δ := d / L
        0 < δ ∧ δ < 1 ∧
          ‖taoVonMangoldtRieszSum x - (x : Complex) / 2‖ ≤
            taoPerronErrorBudget δ C L H x / (2 * Real.pi) := by
  obtain ⟨d, C, H₁, hd, hC, hstrip⟩ := exists_taoPNT_fixed_holomorphic_global_strip
  refine ⟨d, C, max H₁ 1, hd, hC, le_max_right _ _, ?_⟩
  intro H x hH hx
  let L : Real := Real.log (3 + H)
  let δ : Real := d / L
  have hH1 : H₁ ≤ H := (le_max_left H₁ 1).trans hH
  have hHone : 1 ≤ H := (le_max_right H₁ 1).trans hH
  have hHpos : 0 < H := by linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hδpos : 0 < δ := div_pos hd hLpos
  have hδ1 : δ < 1 := by
    have hβ := (hstrip H 0 1 hH1 (by simpa using hHpos.le)).1
    change 0 < 1 - δ at hβ
    linarith
  refine ⟨hδpos, hδ1, ?_⟩
  apply taoVonMangoldtRieszSum_error_of_strip hδpos hδ1 hC.le hHpos hx
  intro t u ht hu0 hu1
  exact (hstrip H t u hH1 ht).2.2 hu0 hu1

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronErrorSimplification -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoPerronScalarConstant (d C : Real) : Real :=
  2 * (Real.log 4 + 4) * (1 + 1 / d) +
    2 * Real.pi * (1 / d + C) + 2 * (1 + C)

theorem taoPerronScalarConstant_pos {d C : Real} (hd : 0 < d) (hC : 0 ≤ C) :
    0 < taoPerronScalarConstant d C := by
  unfold taoPerronScalarConstant
  have hp : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

theorem taoPerronErrorBudget_simplified
    {d C L H x : Real} (hd : 0 < d) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hH : 1 ≤ H) (hx : 0 < x) (hhalf : d / L ≤ 1 / 2) :
    taoPerronErrorBudget (d / L) C L H x / (2 * Real.pi) ≤
      taoPerronScalarConstant d C * L ^ 2 *
        (x ^ (1 - d / L) + x ^ (1 + d / L) / H) := by
  let δ : Real := d / L
  let P : Real := Real.log 4 + 4
  let Z : Real := x ^ (1 - δ) + x ^ (1 + δ) / H
  have hLpos : 0 < L := by linarith
  have hHpos : 0 < H := by linarith
  have hδ : 0 < δ := div_pos hd hLpos
  have hP : 0 ≤ P := by dsimp [P]; linarith [Real.log_nonneg (by norm_num : (1 : Real) ≤ 4)]
  have hS1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hLS : L ≤ L ^ 2 := by nlinarith
  have hrecip : 1 / δ = L / d := by dsimp [δ]; field_simp
  have hrecipBound : 1 / δ ≤ (1 / d) * L ^ 2 := by
    rw [hrecip]
    calc
      L / d = (1 / d) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLS (by positivity)
  have hleftCoeff : 1 / δ + C * L ^ 2 ≤ (1 / d + C) * L ^ 2 := by
    calc
      _ ≤ (1 / d) * L ^ 2 + C * L ^ 2 := add_le_add hrecipBound le_rfl
      _ = _ := by ring
  have hrightCoeff : 1 + 1 / δ ≤ (1 + 1 / d) * L ^ 2 := by
    calc
      _ ≤ L ^ 2 + (1 / d) * L ^ 2 := add_le_add hS1 hrecipBound
      _ = _ := by ring
  have hbeta : 1 / 2 ≤ 1 - δ := by dsimp [δ]; linarith
  have hpi : Real.pi / (1 - δ) ≤ 2 * Real.pi := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - δ)).2
    nlinarith [Real.pi_pos]
  have h1H : 1 / H ≤ 1 := (div_le_one₀ hHpos).2 hH
  have h1HSq : 1 / H ^ 2 ≤ 1 / H :=
    one_div_le_one_div_of_le hHpos (by nlinarith)
  have hhorizontalCoeff : 1 / H + C * L ^ 2 ≤ (1 + C) * L ^ 2 := by
    calc
      _ ≤ L ^ 2 + C * L ^ 2 := add_le_add (h1H.trans hS1) le_rfl
      _ = _ := by ring
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hZleft : x ^ (1 - δ) ≤ Z := le_add_of_nonneg_right (by positivity)
  have hZright : x ^ (1 + δ) / H ≤ Z := le_add_of_nonneg_left (by positivity)
  have ht : (taoPerronRightLineConstant (1 + δ) * x ^ (1 + δ)) * (2 / H) ≤
      (2 * P * (1 + 1 / d)) * L ^ 2 * Z := by
    have hconst : taoPerronRightLineConstant (1 + δ) = P * (1 + 1 / δ) := by
      unfold taoPerronRightLineConstant
      simp only [add_sub_cancel_left, P]
    rw [hconst]
    calc
      _ = 2 * P * (1 + 1 / δ) * (x ^ (1 + δ) / H) := by ring
      _ ≤ 2 * P * ((1 + 1 / d) * L ^ 2) * Z := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hrightCoeff (by positivity)
        · exact hZright
        · positivity
        · positivity
      _ = _ := by ring
  have hl : (1 / δ + C * L ^ 2) * x ^ (1 - δ) * (Real.pi / (1 - δ)) ≤
      (2 * Real.pi * (1 / d + C)) * L ^ 2 * Z := by
    calc
      _ ≤ ((1 / d + C) * L ^ 2) * Z * (2 * Real.pi) := by
        apply mul_le_mul
        · exact mul_le_mul hleftCoeff hZleft (by positivity) (by positivity)
        · exact hpi
        · positivity
        · positivity
      _ = _ := by ring
  have hh : 4 * δ * (1 / H + C * L ^ 2) * x ^ (1 + δ) * (1 / H ^ 2) ≤
      (2 * (1 + C)) * L ^ 2 * Z := by
    have hδhalf : 4 * δ ≤ 2 := by dsimp [δ]; linarith
    calc
      _ ≤ 2 * ((1 + C) * L ^ 2) * x ^ (1 + δ) * (1 / H) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
          exact mul_le_mul hδhalf hhorizontalCoeff (by positivity) (by norm_num)
        · exact h1HSq
        · positivity
        · positivity
      _ = (2 * (1 + C)) * L ^ 2 * (x ^ (1 + δ) / H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZright (by positivity)
  have hb : taoPerronErrorBudget δ C L H x ≤ taoPerronScalarConstant d C * L ^ 2 * Z := by
    have hs := add_le_add ht (add_le_add hl hh)
    simpa only [taoPerronErrorBudget, taoPerronScalarConstant, P, add_mul, add_assoc] using hs
  have hbudget0 : 0 ≤ taoPerronErrorBudget δ C L H x := by
    unfold taoPerronErrorBudget
    have hδ1 : 0 < 1 - δ := by linarith
    have hpc := (taoPerronRightLineConstant_pos (show 1 < 1 + δ by linarith)).le
    positivity
  exact (div_le_self hbudget0 (by nlinarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)).trans hb

theorem exists_taoVonMangoldtRieszSum_two_term_error :
    ∃ d D H₀ : Real, 0 < d ∧ 0 < D ∧ 1 ≤ H₀ ∧
      ∀ H x : Real, H₀ ≤ H → 1 ≤ x →
        let L := Real.log (3 + H)
        ‖taoVonMangoldtRieszSum x - (x : Complex) / 2‖ ≤
          D * L ^ 2 * (x ^ (1 - d / L) + x ^ (1 + d / L) / H) := by
  obtain ⟨d, C, H₁, hd, hC, hH₁, herr⟩ := exists_taoVonMangoldtRieszSum_quantitative_error
  let B : Real := max 1 (2 * d)
  let H₀ : Real := max H₁ (Real.exp B)
  refine ⟨d, taoPerronScalarConstant d C, H₀, hd,
    taoPerronScalarConstant_pos hd hC.le, hH₁.trans (le_max_left _ _), ?_⟩
  intro H x hH hx
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have hHone : 1 ≤ H := hH₁.trans hH1
  have hB : B ≤ Real.log (3 + H) := by
    have harg : Real.exp B ≤ 3 + H := by linarith [(le_max_right H₁ (Real.exp B)).trans hH]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos B) harg
  have hL : 1 ≤ Real.log (3 + H) := (le_max_left 1 (2 * d)).trans hB
  have hhalf : d / Real.log (3 + H) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log (3 + H))).2
    linarith [le_max_right 1 (2 * d)]
  exact (herr H x hH1 hx).2.2.trans
    (taoPerronErrorBudget_simplified hd hC.le hL hHone (by linarith) hhalf)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPerronHeightChoice -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem taoPerron_height_log_bounds {d q : Real} (hd : 0 < d) (hq : 1 ≤ q) :
    (d + 1) * q ≤ Real.log (3 + Real.exp ((d + 1) * q)) ∧
      Real.log (3 + Real.exp ((d + 1) * q)) ≤ (d + 4) * q := by
  have hH : 1 ≤ Real.exp ((d + 1) * q) := Real.one_le_exp (by positivity)
  have hlow := Real.log_le_log (Real.exp_pos ((d + 1) * q))
    (show Real.exp ((d + 1) * q) ≤ 3 + Real.exp ((d + 1) * q) by linarith)
  rw [Real.log_exp] at hlow
  have harg : 3 + Real.exp ((d + 1) * q) ≤ 4 * Real.exp ((d + 1) * q) := by linarith
  have hu := Real.log_le_log (by positivity : 0 < 3 + Real.exp ((d + 1) * q)) harg
  rw [Real.log_mul (by norm_num : (4 : Real) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hu
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 4)
    norm_num at h
    exact h
  exact ⟨hlow, by linarith⟩

theorem taoPerron_height_power_bounds {d q : Real} (hd : 0 < d) (hq : 1 ≤ q) :
    let H := Real.exp ((d + 1) * q)
    let L := Real.log (3 + H)
    let b := d / (d + 4)
    (Real.exp (q ^ 2)) ^ (1 - d / L) ≤ Real.exp (q ^ 2) * Real.exp (-b * q) ∧
      (Real.exp (q ^ 2)) ^ (1 + d / L) / H ≤ Real.exp (q ^ 2) * Real.exp (-b * q) := by
  let H := Real.exp ((d + 1) * q)
  let L := Real.log (3 + H)
  let b := d / (d + 4)
  change (Real.exp (q ^ 2)) ^ (1 - d / L) ≤ Real.exp (q ^ 2) * Real.exp (-b * q) ∧
    (Real.exp (q ^ 2)) ^ (1 + d / L) / H ≤ Real.exp (q ^ 2) * Real.exp (-b * q)
  obtain ⟨hlow, hupp⟩ := taoPerron_height_log_bounds hd hq
  change (d + 1) * q ≤ L at hlow
  change L ≤ (d + 4) * q at hupp
  have hqpos : 0 < q := by linarith
  have hLpos : 0 < L := (mul_pos (by linarith) hqpos).trans_le hlow
  have hLq : q ≤ L := by nlinarith
  have hb : 0 < b := div_pos hd (by linarith)
  have hb1 : b ≤ 1 := (div_le_one₀ (by linarith : 0 < d + 4)).2 (by linarith)
  have hgap : b * q ≤ d * q ^ 2 / L := by
    apply (le_div_iff₀ hLpos).2
    calc
      b * q * L ≤ b * q * ((d + 4) * q) := mul_le_mul_of_nonneg_left hupp (by positivity)
      _ = d * q ^ 2 := by dsimp [b]; field_simp
  have hright : d * q ^ 2 / L ≤ d * q := by
    apply (div_le_iff₀ hLpos).2
    simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hLq
      (show 0 ≤ d * q by positivity)
  constructor
  · rw [← Real.exp_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show q ^ 2 * (1 - d / L) = q ^ 2 - d * q ^ 2 / L by ring]
    linarith
  · change (Real.exp (q ^ 2)) ^ (1 + d / L) / Real.exp ((d + 1) * q) ≤ _
    rw [← Real.exp_mul, ← Real.exp_sub, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show q ^ 2 * (1 + d / L) = q ^ 2 + d * q ^ 2 / L by ring]
    nlinarith

theorem tao_sq_mul_exp_decay_le {b q : Real} (hb : 0 < b) (hq : 0 ≤ q) :
    q ^ 2 * Real.exp (-b * q) ≤ (8 / b ^ 2) * Real.exp (-(b / 2) * q) := by
  have ht := Real.pow_div_factorial_le_exp (x := b * q / 2) (by positivity) 2
  norm_num at ht
  have hqexp : q ^ 2 ≤ (8 / b ^ 2) * Real.exp (b * q / 2) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hb)).2
    nlinarith
  calc
    _ ≤ ((8 / b ^ 2) * Real.exp (b * q / 2)) * Real.exp (-b * q) :=
      mul_le_mul_of_nonneg_right hqexp (Real.exp_pos _).le
    _ = (8 / b ^ 2) * Real.exp (-(b / 2) * q) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoRieszRootLogError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_taoVonMangoldtRieszSum_exp_sq_error :
    ∃ a A Q₀ : Real, 0 < a ∧ 0 < A ∧ 1 ≤ Q₀ ∧
      ∀ q : Real, Q₀ ≤ q →
        ‖taoVonMangoldtRieszSum (Real.exp (q ^ 2)) - (Real.exp (q ^ 2) : Complex) / 2‖ ≤
          A * Real.exp (q ^ 2) * Real.exp (-a * q) := by
  obtain ⟨d, D, H₀, hd, hD, hH₀, herr⟩ := exists_taoVonMangoldtRieszSum_two_term_error
  let b : Real := d / (d + 4)
  let A : Real := 16 * D * (d + 4) ^ 2 / b ^ 2
  let Q₀ : Real := max 1 (Real.log H₀)
  have hb : 0 < b := div_pos hd (by linarith)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨b / 2, A, Q₀, by positivity, hA, le_max_left _ _, ?_⟩
  intro q hq
  have hq1 : 1 ≤ q := (le_max_left 1 (Real.log H₀)).trans hq
  have hq0 : 0 ≤ q := by linarith
  let H : Real := Real.exp ((d + 1) * q)
  let L : Real := Real.log (3 + H)
  have hH : H₀ ≤ H := by
    have hlogH : Real.log H₀ ≤ (d + 1) * q := by
      have hh := (le_max_right 1 (Real.log H₀)).trans hq
      nlinarith
    have he := Real.exp_le_exp.mpr hlogH
    simpa only [Real.exp_log (show 0 < H₀ by linarith), H] using he
  have hx : 1 ≤ Real.exp (q ^ 2) := Real.one_le_exp (sq_nonneg q)
  have hraw := herr H (Real.exp (q ^ 2)) hH hx
  obtain ⟨hLlow, hLup⟩ := taoPerron_height_log_bounds hd hq1
  have hLpos : 0 ≤ L := by
    change 0 ≤ Real.log (3 + Real.exp ((d + 1) * q))
    exact (show 0 ≤ (d + 1) * q by positivity).trans hLlow
  have hLs : L ^ 2 ≤ (d + 4) ^ 2 * q ^ 2 := by
    have hmul := mul_self_le_mul_self hLpos hLup
    nlinarith
  obtain ⟨hp1, hp2⟩ := taoPerron_height_power_bounds hd hq1
  have hpsum : (Real.exp (q ^ 2)) ^ (1 - d / L) +
      (Real.exp (q ^ 2)) ^ (1 + d / L) / H ≤
        2 * Real.exp (q ^ 2) * Real.exp (-b * q) := by
    have hs := add_le_add hp1 hp2
    simpa only [H, L, b, two_mul, add_mul] using hs
  have habsorb := tao_sq_mul_exp_decay_le hb hq0
  calc
    _ ≤ D * L ^ 2 * ((Real.exp (q ^ 2)) ^ (1 - d / L) +
        (Real.exp (q ^ 2)) ^ (1 + d / L) / H) := hraw
    _ ≤ D * ((d + 4) ^ 2 * q ^ 2) *
        (2 * Real.exp (q ^ 2) * Real.exp (-b * q)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hLs hD.le) hpsum (by positivity) (by positivity)
    _ = (2 * D * (d + 4) ^ 2) * Real.exp (q ^ 2) *
        (q ^ 2 * Real.exp (-b * q)) := by ring
    _ ≤ (2 * D * (d + 4) ^ 2) * Real.exp (q ^ 2) *
        ((8 / b ^ 2) * Real.exp (-(b / 2) * q)) :=
      mul_le_mul_of_nonneg_left habsorb (by positivity)
    _ = A * Real.exp (q ^ 2) * Real.exp (-(b / 2) * q) := by dsimp [A]; ring

theorem exists_taoVonMangoldtRieszSum_root_log_error :
    ∃ a A X₀ : Real, 0 < a ∧ 0 < A ∧ 1 ≤ X₀ ∧
      ∀ x : Real, X₀ ≤ x →
        ‖taoVonMangoldtRieszSum x - (x : Complex) / 2‖ ≤
          A * x * Real.exp (-a * Real.sqrt (Real.log x)) := by
  obtain ⟨a, A, Q₀, ha, hA, hQ, herr⟩ := exists_taoVonMangoldtRieszSum_exp_sq_error
  let X₀ : Real := Real.exp (Q₀ ^ 2)
  refine ⟨a, A, X₀, ha, hA, Real.one_le_exp (sq_nonneg Q₀), ?_⟩
  intro x hx
  have hx0 : 0 < x := (Real.exp_pos (Q₀ ^ 2)).trans_le hx
  have hlog : Q₀ ^ 2 ≤ Real.log x := by
    have hmono := Real.log_le_log (Real.exp_pos (Q₀ ^ 2)) hx
    simpa only [X₀, Real.log_exp] using hmono
  have hlog0 : 0 ≤ Real.log x := (sq_nonneg Q₀).trans hlog
  have hq : Q₀ ≤ Real.sqrt (Real.log x) := by
    have hmono := Real.sqrt_le_sqrt hlog
    simpa only [Real.sqrt_sq (show 0 ≤ Q₀ by linarith)] using hmono
  have hex : Real.exp ((Real.sqrt (Real.log x)) ^ 2) = x := by
    rw [Real.sq_sqrt hlog0, Real.exp_log hx0]
  simpa only [hex] using herr (Real.sqrt (Real.log x)) hq

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoRieszUnsmoothingFinite -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Set Complex
open scoped BigOperators


def taoVonMangoldtRampSum (N : Nat) (x : Real) : Real :=
  ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * max 0 (x - n)

theorem taoRiesz_scaled_real_term {x : Real} (hx : 0 < x) (n : Nat) :
    x * ((ArithmeticFunction.vonMangoldt n : Complex) * taoRieszCutoff (n / x)).re =
      ArithmeticFunction.vonMangoldt n * max 0 (x - n) := by
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hn : 0 < (n : Real) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnx0 : 0 < (n : Real) / x := div_pos hn hx
    by_cases hnx : (n : Real) ≤ x
    · have hnx1 : (n : Real) / x ≤ 1 := (div_le_one hx).2 hnx
      rw [taoRieszCutoff, Set.indicator_of_mem (show (n : Real) / x ∈ Ioc 0 1 from ⟨hnx0, hnx1⟩)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [max_eq_right (sub_nonneg.mpr hnx)]
      field_simp
      <;> ring
    · have hxn : x < (n : Real) := lt_of_not_ge hnx
      have hnx1 : 1 ≤ (n : Real) / x := (le_div_iff₀ hx).2 (by linarith)
      rw [taoRieszCutoff_eq_zero_of_one_le hnx1, mul_zero, Complex.zero_re, mul_zero,
        max_eq_left (sub_nonpos.mpr hxn.le), mul_zero]

theorem taoVonMangoldtRampSum_eq_scaled_Riesz
    {x : Real} (hx : 0 < x) {N : Nat} (hN : Nat.ceil x + 1 ≤ N) :
    taoVonMangoldtRampSum N x = x * (taoVonMangoldtRieszSum x).re := by
  have hcanonical : x * (taoVonMangoldtRieszSum x).re =
      taoVonMangoldtRampSum (Nat.ceil x + 1) x := by
    unfold taoVonMangoldtRieszSum taoVonMangoldtRampSum
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _hn
    exact taoRiesz_scaled_real_term hx n
  rw [hcanonical]
  unfold taoVonMangoldtRampSum
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro n _hn hnot
  have hceiln : Nat.ceil x + 1 ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hnot)
  have hxn : x ≤ (n : Real) := (Nat.le_ceil x).trans (by exact_mod_cast (show Nat.ceil x ≤ n by omega))
  rw [max_eq_left (sub_nonpos.mpr hxn), mul_zero]

theorem taoPsi_eq_finite_step_sum {x : Real} (hx : 0 ≤ x)
    {N : Nat} (hN : Nat.ceil x + 1 ≤ N) :
    Chebyshev.psi x = ∑ n ∈ Finset.range N,
      if (n : Real) ≤ x then ArithmeticFunction.vonMangoldt n else 0 := by
  classical
  rw [Chebyshev.psi_eq_sum_Icc, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext n
    simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hn
      have hnx : (n : Real) ≤ x := (Nat.le_floor_iff hx).1 hn
      have hnceil : n ≤ Nat.ceil x := by exact_mod_cast hnx.trans (Nat.le_ceil x)
      exact ⟨by omega, hnx⟩
    · intro hn
      exact (Nat.le_floor_iff hx).2 hn.2
  · intro n _hn
    rfl

theorem taoRamp_secant_sandwich (n : Real) {x y : Real} (hxy : x ≤ y) :
    (y - x) * (if n ≤ x then 1 else 0) ≤ max 0 (y - n) - max 0 (x - n) ∧
      max 0 (y - n) - max 0 (x - n) ≤ (y - x) * (if n ≤ y then 1 else 0) := by
  by_cases hnx : n ≤ x
  · rw [if_pos hnx, if_pos (hnx.trans hxy), max_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> linarith
  · rw [if_neg hnx, max_eq_left (show x - n ≤ 0 by linarith), sub_zero, mul_zero]
    by_cases hny : n ≤ y
    · rw [if_pos hny, max_eq_right (by linarith)]
      constructor <;> linarith
    · rw [if_neg hny, max_eq_left (show y - n ≤ 0 by linarith), mul_zero]
      exact ⟨le_rfl, le_rfl⟩

theorem taoVonMangoldtRampSum_secant_sandwich
    {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y)
    {N : Nat} (hNx : Nat.ceil x + 1 ≤ N) (hNy : Nat.ceil y + 1 ≤ N) :
    (y - x) * Chebyshev.psi x ≤ taoVonMangoldtRampSum N y - taoVonMangoldtRampSum N x ∧
      taoVonMangoldtRampSum N y - taoVonMangoldtRampSum N x ≤ (y - x) * Chebyshev.psi y := by
  classical
  rw [taoPsi_eq_finite_step_sum hx hNx, taoPsi_eq_finite_step_sum (hx.trans hxy) hNy]
  unfold taoVonMangoldtRampSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro n _hn
    have h := mul_le_mul_of_nonneg_left (taoRamp_secant_sandwich (n : Real) hxy).1
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    by_cases hn : (n : Real) ≤ x <;> simpa only [hn, if_true, if_false, mul_zero, mul_one,
      mul_sub, sub_mul, zero_mul, mul_comm, mul_left_comm, mul_assoc] using h
  · apply Finset.sum_le_sum
    intro n _hn
    have h := mul_le_mul_of_nonneg_left (taoRamp_secant_sandwich (n : Real) hxy).2
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    by_cases hn : (n : Real) ≤ y <;> simpa only [hn, if_true, if_false, mul_zero, mul_one,
      mul_sub, sub_mul, zero_mul, mul_comm, mul_left_comm, mul_assoc] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoRieszUnsmoothing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def taoVonMangoldtIntegrated (x : Real) : Real :=
  x * (taoVonMangoldtRieszSum x).re

theorem taoVonMangoldtIntegrated_error {x E : Real} (hx : 0 < x)
    (hE : ‖taoVonMangoldtRieszSum x - (x : Complex) / 2‖ ≤ E) :
    |taoVonMangoldtIntegrated x - x ^ 2 / 2| ≤ x * E := by
  have hre : (taoVonMangoldtRieszSum x - (x : Complex) / 2).re =
      (taoVonMangoldtRieszSum x).re - x / 2 := by simp
  have hreal := (Complex.abs_re_le_norm
    (taoVonMangoldtRieszSum x - (x : Complex) / 2)).trans hE
  rw [hre] at hreal
  have hid : taoVonMangoldtIntegrated x - x ^ 2 / 2 =
      x * ((taoVonMangoldtRieszSum x).re - x / 2) := by
    unfold taoVonMangoldtIntegrated
    ring
  rw [hid, abs_mul, abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left hreal hx.le

theorem taoVonMangoldtIntegrated_secant_sandwich
    {x y : Real} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) * Chebyshev.psi x ≤ taoVonMangoldtIntegrated y - taoVonMangoldtIntegrated x ∧
      taoVonMangoldtIntegrated y - taoVonMangoldtIntegrated x ≤ (y - x) * Chebyshev.psi y := by
  let N := max (Nat.ceil x + 1) (Nat.ceil y + 1)
  have hNx : Nat.ceil x + 1 ≤ N := le_max_left _ _
  have hNy : Nat.ceil y + 1 ≤ N := le_max_right _ _
  have h := taoVonMangoldtRampSum_secant_sandwich hx.le hxy hNx hNy
  rw [taoVonMangoldtRampSum_eq_scaled_Riesz (hx.trans_le hxy) hNy,
    taoVonMangoldtRampSum_eq_scaled_Riesz hx hNx] at h
  exact h

theorem taoPsi_error_of_three_integrated_errors
    {x h E : Real} (hh : 0 < h) (hxh : 0 < x - h)
    (hminus : |taoVonMangoldtIntegrated (x - h) - (x - h) ^ 2 / 2| ≤ E)
    (hcenter : |taoVonMangoldtIntegrated x - x ^ 2 / 2| ≤ E)
    (hplus : |taoVonMangoldtIntegrated (x + h) - (x + h) ^ 2 / 2| ≤ E) :
    |Chebyshev.psi x - x| ≤ (h ^ 2 / 2 + 2 * E) / h := by
  have hx : 0 < x := by linarith
  have hleft := (taoVonMangoldtIntegrated_secant_sandwich hxh
    (show x - h ≤ x by linarith)).2
  have hright := (taoVonMangoldtIntegrated_secant_sandwich hx
    (show x ≤ x + h by linarith)).1
  obtain ⟨hmlo, hmhi⟩ := abs_le.mp hminus
  obtain ⟨hclo, hchi⟩ := abs_le.mp hcenter
  obtain ⟨hplo, hphi⟩ := abs_le.mp hplus
  apply abs_le.mpr
  constructor
  · have hlow : x - Chebyshev.psi x ≤ (h ^ 2 / 2 + 2 * E) / h := by
      apply (le_div_iff₀ hh).mpr
      nlinarith only [hleft, hmhi, hclo]
    linarith
  · apply (le_div_iff₀ hh).mpr
    nlinarith only [hright, hchi, hplo, hclo, hphi]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoRieszNeighborhoodError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem tao_sqrt_log_neighborhood_lower {x y : Real}
    (hx : 4 ≤ x) (hxy : x / 2 ≤ y) :
    Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log y) := by
  have hx0 : 0 < x := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl4 : 2 * Real.log 2 ≤ Real.log x := by
    have ht := Real.log_le_log (by norm_num : (0 : Real) < 4) hx
    have heq : Real.log (4 : Real) = 2 * Real.log 2 := by
      rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rwa [heq] at ht
  have hlxy := Real.log_le_log (div_pos hx0 (by norm_num)) hxy
  rw [Real.log_div hx0.ne' (by norm_num : (2 : Real) ≠ 0)] at hlxy
  have hsx := Real.sq_sqrt hlx
  have hsy := Real.sq_sqrt hly
  have hpx := Real.sqrt_nonneg (Real.log x)
  have hpy := Real.sqrt_nonneg (Real.log y)
  nlinarith

theorem taoVonMangoldtIntegrated_neighborhood_error
    {a A X₀ x y : Real} (ha : 0 < a) (hA : 0 ≤ A) (hX : 1 ≤ X₀)
    (herr : ∀ z : Real, X₀ ≤ z →
      ‖taoVonMangoldtRieszSum z - (z : Complex) / 2‖ ≤
        A * z * Real.exp (-a * Real.sqrt (Real.log z)))
    (hx : 4 ≤ x) (hXx : 2 * X₀ ≤ x) (hylow : x / 2 ≤ y) (hyhigh : y ≤ 2 * x) :
    |taoVonMangoldtIntegrated y - y ^ 2 / 2| ≤
      4 * A * x ^ 2 * Real.exp (-(a / 2) * Real.sqrt (Real.log x)) := by
  have hyX : X₀ ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hs := tao_sqrt_log_neighborhood_lower hx hylow
  have hexp : Real.exp (-a * Real.sqrt (Real.log y)) ≤
      Real.exp (-(a / 2) * Real.sqrt (Real.log x)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hysq : y ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  calc
    _ ≤ y * (A * y * Real.exp (-a * Real.sqrt (Real.log y))) :=
      taoVonMangoldtIntegrated_error hy0 (herr y hyX)
    _ = A * y ^ 2 * Real.exp (-a * Real.sqrt (Real.log y)) := by ring
    _ ≤ A * (4 * x ^ 2) * Real.exp (-(a / 2) * Real.sqrt (Real.log x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hysq hA) hexp (by positivity) (by positivity)
    _ = _ := by ring

theorem tao_unsmoothing_step_decay {a x : Real} (ha : 0 < a)
    (hx : Real.exp ((4 * Real.log 2 / a) ^ 2) ≤ x) :
    Real.exp (-(a / 4) * Real.sqrt (Real.log x)) ≤ 1 / 2 := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have ht0 : 0 ≤ 4 * Real.log 2 / a := by
    have hlog := Real.log_nonneg (by norm_num : (1 : Real) ≤ 2)
    positivity
  have ht := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at ht
  have hs := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_sq ht0] at hs
  have hh : Real.log 2 ≤ (a / 4) * Real.sqrt (Real.log x) := by
    have hh' := mul_le_mul_of_nonneg_left hs (show 0 ≤ a / 4 by positivity)
    have heq : (a / 4) * (4 * Real.log 2 / a) = Real.log 2 := by field_simp
    rwa [heq] at hh'
  calc
    _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]; norm_num

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoPsiRootLogError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem exists_taoPsi_root_log_error :
    ∃ a A X₀ : Real, 0 < a ∧ 0 < A ∧ 1 ≤ X₀ ∧
      ∀ x : Real, X₀ ≤ x →
        |Chebyshev.psi x - x| ≤ A * x * Real.exp (-a * Real.sqrt (Real.log x)) := by
  obtain ⟨a, A, X₀, ha, hA, hX, herr⟩ := exists_taoVonMangoldtRieszSum_root_log_error
  let X₁ : Real := max (2 * X₀) (max 4 (Real.exp ((4 * Real.log 2 / a) ^ 2)))
  have hX₁ : 1 ≤ X₁ := by
    have ht := le_max_left (2 * X₀) (max 4 (Real.exp ((4 * Real.log 2 / a) ^ 2)))
    dsimp [X₁]
    linarith
  refine ⟨a / 4, 1 + 8 * A, X₁, by positivity, by positivity, hX₁, ?_⟩
  intro x hx
  have hXx : 2 * X₀ ≤ x := (le_max_left _ _).trans hx
  have hx4 : 4 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxexp : Real.exp ((4 * Real.log 2 / a) ^ 2) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := by linarith
  let e : Real := Real.exp (-(a / 4) * Real.sqrt (Real.log x))
  let h : Real := x * e
  let E : Real := 4 * A * x ^ 2 * Real.exp (-(a / 2) * Real.sqrt (Real.log x))
  have he0 : 0 < e := Real.exp_pos _
  have hehalf : e ≤ 1 / 2 := tao_unsmoothing_step_decay ha hxexp
  have hh0 : 0 < h := mul_pos hx0 he0
  have hhhalf : h ≤ x / 2 := by
    have ht := mul_le_mul_of_nonneg_left hehalf hx0.le
    dsimp [h]
    linarith
  have hminus : |taoVonMangoldtIntegrated (x - h) - (x - h) ^ 2 / 2| ≤ E := by
    apply taoVonMangoldtIntegrated_neighborhood_error ha hA.le hX herr hx4 hXx <;> linarith
  have hcenter : |taoVonMangoldtIntegrated x - x ^ 2 / 2| ≤ E := by
    apply taoVonMangoldtIntegrated_neighborhood_error ha hA.le hX herr hx4 hXx <;> linarith
  have hplus : |taoVonMangoldtIntegrated (x + h) - (x + h) ^ 2 / 2| ≤ E := by
    apply taoVonMangoldtIntegrated_neighborhood_error ha hA.le hX herr hx4 hXx <;> linarith
  have hpsi := taoPsi_error_of_three_integrated_errors hh0
    (show 0 < x - h by linarith) hminus hcenter hplus
  have heq : Real.exp (-(a / 2) * Real.sqrt (Real.log x)) = e ^ 2 := by
    dsimp [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hbudget : (h ^ 2 / 2 + 2 * E) / h ≤ (1 + 8 * A) * x * e := by
    apply (div_le_iff₀ hh0).mpr
    dsimp [E, h]
    rw [heq]
    nlinarith only [sq_nonneg (x * e)]
  exact hpsi.trans hbudget

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoThetaRootLogError -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem tao_prime_power_error_absorption {a x : Real} (ha : 0 < a)
    (hx : Real.exp ((4 * a) ^ 2) ≤ x) :
    2 * Real.sqrt x * Real.log x ≤
      8 * x * Real.exp (-a * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hl := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hl
  have hl0 : 0 ≤ Real.log x := (sq_nonneg (4 * a)).trans hl
  let q : Real := Real.sqrt (Real.log x)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqs : q ^ 2 = Real.log x := Real.sq_sqrt hl0
  have hq : 4 * a ≤ q := by
    have ht := Real.sqrt_le_sqrt hl
    simpa only [Real.sqrt_sq (show 0 ≤ 4 * a by positivity)] using ht
  have hgap : a * q ≤ q ^ 2 / 4 := by nlinarith
  have hpoly : 2 * q ^ 2 ≤ 8 * Real.exp (q ^ 2 / 4) := by
    have ht := Real.add_one_le_exp (q ^ 2 / 4)
    linarith
  have hex : Real.exp (q ^ 2) = x := by rw [hqs, Real.exp_log hx0]
  have hsqx : Real.sqrt x = Real.exp (q ^ 2 / 2) := by
    rw [Real.exp_half, hex]
  calc
    _ = (2 * q ^ 2) * Real.exp (q ^ 2 / 2) := by rw [← hqs, hsqx]; ring
    _ ≤ (8 * Real.exp (q ^ 2 / 4)) * Real.exp (q ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = 8 * Real.exp (q ^ 2 / 4 + q ^ 2 / 2) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ 8 * Real.exp (q ^ 2 - a * q) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by linarith)
    _ = 8 * x * Real.exp (-a * Real.sqrt (Real.log x)) := by
      rw [show q ^ 2 - a * q = q ^ 2 + -a * q by ring, Real.exp_add, hex]
      ring

theorem exists_taoTheta_root_log_error :
    ∃ a A X₀ : Real, 0 < a ∧ 0 < A ∧ 1 ≤ X₀ ∧
      ∀ x : Real, X₀ ≤ x →
        |Chebyshev.theta x - x| ≤ A * x * Real.exp (-a * Real.sqrt (Real.log x)) := by
  obtain ⟨a, A, X₀, ha, hA, hX, herr⟩ := exists_taoPsi_root_log_error
  let X₁ : Real := max X₀ (Real.exp ((4 * a) ^ 2))
  refine ⟨a, A + 8, X₁, ha, by positivity, hX.trans (le_max_left _ _), ?_⟩
  intro x hx
  have hxX : X₀ ≤ x := (le_max_left _ _).trans hx
  have hxexp : Real.exp ((4 * a) ^ 2) ≤ x := (le_max_right _ _).trans hx
  have hpsi := herr x hxX
  have hpp := (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (hX.trans hxX)).trans
    (tao_prime_power_error_absorption ha hxexp)
  have htri := abs_add_le (Chebyshev.psi x - x) (-(Chebyshev.psi x - Chebyshev.theta x))
  rw [abs_neg, show Chebyshev.psi x - x + -(Chebyshev.psi x - Chebyshev.theta x) =
    Chebyshev.theta x - x by ring] at htri
  calc
    _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := htri
    _ ≤ A * x * Real.exp (-a * Real.sqrt (Real.log x)) +
        8 * x * Real.exp (-a * Real.sqrt (Real.log x)) := add_le_add hpsi hpp
    _ = _ := by ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimeReciprocalInterval -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


def iwaniecPrimeReciprocalRemainder (N : Nat) : Real :=
  Erdos696.Mertens.primeReciprocalSum N -
    Real.log (Real.log N) - Erdos696.Mertens.meisselMertensConstant

theorem tendsto_iwaniecPrimeReciprocalRemainder_zero :
    Tendsto iwaniecPrimeReciprocalRemainder atTop (nhds 0) := by
  have h := Erdos696.Mertens.mertens_second_theorem.sub_const
    Erdos696.Mertens.meisselMertensConstant
  simpa [iwaniecPrimeReciprocalRemainder] using! h

def iwaniecPrimeReciprocalInterval (B A : Nat) : Real :=
  ∑ p ∈ (Nat.primesLE A).filter (fun p => B ≤ p), (p : Real)⁻¹

theorem primesLE_sdiff_eq_interval
    {B A : Nat} (hBA : B ≤ A) :
    Nat.primesLE A \ Nat.primesLE (B - 1) =
      (Nat.primesLE A).filter (fun p => B ≤ p) := by
  ext p
  simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hpA, hpPrime⟩, hnot⟩
    refine ⟨⟨hpA, hpPrime⟩, ?_⟩
    have hnotLe : ¬p ≤ B - 1 := by
      intro hp
      exact hnot ⟨hp, hpPrime⟩
    omega
  · rintro ⟨⟨hpA, hpPrime⟩, hpB⟩
    refine ⟨⟨hpA, hpPrime⟩, ?_⟩
    intro hsmall
    have hpSmall := hsmall.1
    have hpTwo := hpPrime.two_le
    omega

theorem primesLE_pred_subset
    {B A : Nat} (hBA : B ≤ A) :
    Nat.primesLE (B - 1) ⊆ Nat.primesLE A := by
  intro p hp
  have hdata := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨by omega, hdata.2⟩

theorem iwaniecPrimeReciprocalInterval_eq_sub
    {B A : Nat} (hBA : B ≤ A) :
    iwaniecPrimeReciprocalInterval B A =
      Erdos696.Mertens.primeReciprocalSum A -
        Erdos696.Mertens.primeReciprocalSum (B - 1) := by
  unfold iwaniecPrimeReciprocalInterval
  rw [← primesLE_sdiff_eq_interval hBA]
  have hsum := Finset.sum_sdiff
    (f := fun p : Nat => (p : Real)⁻¹) (primesLE_pred_subset hBA)
  calc
    ∑ p ∈ Nat.primesLE A \ Nat.primesLE (B - 1), (p : Real)⁻¹ =
        (∑ p ∈ Nat.primesLE A, (p : Real)⁻¹) -
          ∑ p ∈ Nat.primesLE (B - 1), (p : Real)⁻¹ := by linarith
    _ = Erdos696.Mertens.primeReciprocalSum A -
        Erdos696.Mertens.primeReciprocalSum (B - 1) := by
      simp only [Erdos696.Mertens.primeReciprocalSum,
        Nat.primesLE_eq_filter_range, one_div]

theorem iwaniecPrimeReciprocalInterval_error_eq
    {B A : Nat} (hB : 1 ≤ B) (hBA : B ≤ A) :
    iwaniecPrimeReciprocalInterval B A -
        (Real.log (Real.log A) - Real.log (Real.log (B - 1))) =
      iwaniecPrimeReciprocalRemainder A -
        iwaniecPrimeReciprocalRemainder (B - 1) := by
  rw [iwaniecPrimeReciprocalInterval_eq_sub hBA]
  unfold iwaniecPrimeReciprocalRemainder
  rw [Nat.cast_sub hB]
  norm_num
  ring

/-- Uniform tail form of the Mertens input in Iwaniec 1971, Lemma 13.
The later effective estimate must strengthen its right side, but the exact
finite-interval transport and quantifier order are already fixed here. -/
theorem eventually_iwaniecPrimeReciprocalInterval_error_lt
    {ε : Real} (hε : 0 < ε) :
    ∃ N₀ : Nat, ∀ B A : Nat,
      N₀ + 1 ≤ B → B ≤ A →
      |iwaniecPrimeReciprocalInterval B A -
        (Real.log (Real.log A) - Real.log (Real.log (B - 1)))| < 2 * ε := by
  rcases Metric.tendsto_atTop.mp tendsto_iwaniecPrimeReciprocalRemainder_zero
      ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  intro B A hB hBA
  rw [iwaniecPrimeReciprocalInterval_error_eq (by omega : 1 ≤ B) hBA]
  have hA0 : N₀ ≤ A := by omega
  have hB0 : N₀ ≤ B - 1 := by omega
  have hA := hN₀ A hA0
  have hB' := hN₀ (B - 1) hB0
  rw [dist_zero_right, Real.norm_eq_abs] at hA hB'
  calc
    |iwaniecPrimeReciprocalRemainder A -
        iwaniecPrimeReciprocalRemainder (B - 1)| ≤
      |iwaniecPrimeReciprocalRemainder A| +
        |iwaniecPrimeReciprocalRemainder (B - 1)| := abs_sub _ _
    _ < 2 * ε := by linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimeWeightedAbel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecPrimeReciprocalPoint (n : Nat) : Real :=
  if n.Prime then (n : Real)⁻¹ else 0

def iwaniecPrimeReciprocalWeightedInterval
    (b : Nat → Real) (B A : Nat) : Real :=
  ∑ p ∈ (Nat.primesLE A).filter (fun p => B ≤ p),
    (p : Real)⁻¹ * b p

def iwaniecDiscreteIntervalPartial
    (a : Nat → Real) (B A : Nat) : Real :=
  ∑ n ∈ Finset.Icc B A, a n

def iwaniecDiscreteWeightedInterval
    (a b : Nat → Real) (B A : Nat) : Real :=
  ∑ n ∈ Finset.Icc B A, a n * b n

theorem iwaniecDiscreteIntervalPartial_succ
    (a : Nat → Real) {B A : Nat} (hBA : B ≤ A + 1) :
    iwaniecDiscreteIntervalPartial a B (A + 1) =
      iwaniecDiscreteIntervalPartial a B A + a (A + 1) := by
  unfold iwaniecDiscreteIntervalPartial
  exact Finset.sum_Icc_succ_top hBA a

theorem iwaniecDiscreteWeightedInterval_succ
    (a b : Nat → Real) {B A : Nat} (hBA : B ≤ A + 1) :
    iwaniecDiscreteWeightedInterval a b B (A + 1) =
      iwaniecDiscreteWeightedInterval a b B A +
        a (A + 1) * b (A + 1) := by
  unfold iwaniecDiscreteWeightedInterval
  exact Finset.sum_Icc_succ_top hBA (fun n => a n * b n)

/-- Exact finite Abel summation, expressed with the interval partial sum.
This is the discrete identity used in Iwaniec 1971, Lemma 13. -/
theorem iwaniecDiscreteIntervalPartialSummation
    (a b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    iwaniecDiscreteWeightedInterval a b B A =
      iwaniecDiscreteIntervalPartial a B A * b A +
        ∑ n ∈ Finset.Ico B A,
          iwaniecDiscreteIntervalPartial a B n * (b n - b (n + 1)) := by
  induction A, hBA using Nat.le_induction with
  | base =>
      simp [iwaniecDiscreteWeightedInterval,
        iwaniecDiscreteIntervalPartial]
  | succ A hBA ih =>
      rw [iwaniecDiscreteWeightedInterval_succ a b (by omega),
        iwaniecDiscreteIntervalPartial_succ a (by omega),
        Finset.sum_Ico_succ_top hBA, ih]
      ring

theorem iwaniecPrimeReciprocalPoint_interval_eq
    {B A : Nat} (hBA : B ≤ A) :
    iwaniecDiscreteIntervalPartial iwaniecPrimeReciprocalPoint B A =
      iwaniecPrimeReciprocalInterval B A := by
  classical
  unfold iwaniecDiscreteIntervalPartial iwaniecPrimeReciprocalInterval
    iwaniecPrimeReciprocalPoint
  have hsets :
      (Finset.Icc B A).filter Nat.Prime =
        (Nat.primesLE A).filter (fun p => B ≤ p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    aesop
  rw [← hsets]
  simp only [Finset.sum_filter]

theorem iwaniecPrimeReciprocalWeightedInterval_eq_discrete
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    iwaniecPrimeReciprocalWeightedInterval b B A =
      iwaniecDiscreteWeightedInterval iwaniecPrimeReciprocalPoint b B A := by
  classical
  unfold iwaniecPrimeReciprocalWeightedInterval
    iwaniecDiscreteWeightedInterval iwaniecPrimeReciprocalPoint
  have hsets :
      (Nat.primesLE A).filter (fun p => B ≤ p) =
        (Finset.Icc B A).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    aesop
  rw [hsets]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split
  · rfl
  · simp

/-- Prime-specialized interval form of finite Abel summation. -/
theorem iwaniecPrimeReciprocalWeightedInterval_eq_intervalAbel
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    iwaniecPrimeReciprocalWeightedInterval b B A =
      iwaniecPrimeReciprocalInterval B A * b A +
        ∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalInterval B n * (b n - b (n + 1)) := by
  rw [iwaniecPrimeReciprocalWeightedInterval_eq_discrete b hBA,
    iwaniecDiscreteIntervalPartialSummation _ _ hBA,
    iwaniecPrimeReciprocalPoint_interval_eq hBA]
  apply congrArg (fun value : Real =>
    iwaniecPrimeReciprocalInterval B A * b A + value)
  apply Finset.sum_congr rfl
  intro n hn
  rw [iwaniecPrimeReciprocalPoint_interval_eq]
  exact (Finset.mem_Ico.mp hn).1

theorem sum_Ico_forwardDifference
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    ∑ n ∈ Finset.Ico B A, (b n - b (n + 1)) = b B - b A := by
  induction A, hBA using Nat.le_induction with
  | base => simp
  | succ A hBA ih =>
      rw [Finset.sum_Ico_succ_top hBA, ih]
      ring

/-- The literal `S(n)` Abel identity displayed in the proof of Iwaniec 1971,
Lemma 13, where `S(n)` is the prime reciprocal cumulative sum. -/
theorem iwaniecPrimeReciprocalWeightedInterval_eq_paperAbel
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    iwaniecPrimeReciprocalWeightedInterval b B A =
      (∑ n ∈ Finset.Ico B A,
        Erdos696.Mertens.primeReciprocalSum n * (b n - b (n + 1))) +
      Erdos696.Mertens.primeReciprocalSum A * b A -
      Erdos696.Mertens.primeReciprocalSum (B - 1) * b B := by
  rw [iwaniecPrimeReciprocalWeightedInterval_eq_intervalAbel b hBA]
  have hinter : ∀ n ∈ Finset.Ico B A,
      iwaniecPrimeReciprocalInterval B n =
        Erdos696.Mertens.primeReciprocalSum n -
          Erdos696.Mertens.primeReciprocalSum (B - 1) := by
    intro n hn
    exact iwaniecPrimeReciprocalInterval_eq_sub
      (Finset.mem_Ico.mp hn).1
  have hsum :
      (∑ n ∈ Finset.Ico B A,
        iwaniecPrimeReciprocalInterval B n * (b n - b (n + 1))) =
      ∑ n ∈ Finset.Ico B A,
        (Erdos696.Mertens.primeReciprocalSum n -
          Erdos696.Mertens.primeReciprocalSum (B - 1)) *
            (b n - b (n + 1)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hinter n hn]
  rw [hsum]
  rw [iwaniecPrimeReciprocalInterval_eq_sub hBA]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_Ico_forwardDifference b hBA]
  ring

def iwaniecPrimeReciprocalLogMain (n : Nat) : Real :=
  Real.log (Real.log n) + Erdos696.Mertens.meisselMertensConstant

theorem primeReciprocalSum_eq_logMain_add_remainder (n : Nat) :
    Erdos696.Mertens.primeReciprocalSum n =
      iwaniecPrimeReciprocalLogMain n +
        iwaniecPrimeReciprocalRemainder n := by
  unfold iwaniecPrimeReciprocalLogMain iwaniecPrimeReciprocalRemainder
  ring

def iwaniecPrimeReciprocalLogAbel
    (b : Nat → Real) (B A : Nat) : Real :=
  (∑ n ∈ Finset.Ico B A,
    iwaniecPrimeReciprocalLogMain n * (b n - b (n + 1))) +
  iwaniecPrimeReciprocalLogMain A * b A -
  iwaniecPrimeReciprocalLogMain (B - 1) * b B

def iwaniecPrimeReciprocalRemainderAbel
    (b : Nat → Real) (B A : Nat) : Real :=
  (∑ n ∈ Finset.Ico B A,
    iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1))) +
  iwaniecPrimeReciprocalRemainder A * b A -
  iwaniecPrimeReciprocalRemainder (B - 1) * b B

/-- Exact main/remainder split after the paper's finite Abel summation. -/
theorem iwaniecPrimeReciprocalWeightedInterval_eq_logAbel_add_remainderAbel
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    iwaniecPrimeReciprocalWeightedInterval b B A =
      iwaniecPrimeReciprocalLogAbel b B A +
        iwaniecPrimeReciprocalRemainderAbel b B A := by
  rw [iwaniecPrimeReciprocalWeightedInterval_eq_paperAbel b hBA]
  simp_rw [primeReciprocalSum_eq_logMain_add_remainder]
  unfold iwaniecPrimeReciprocalLogAbel
    iwaniecPrimeReciprocalRemainderAbel
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimeWeightedRemainder -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter


theorem sum_Ico_backwardDifference
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    ∑ n ∈ Finset.Ico B A, (b (n + 1) - b n) = b A - b B := by
  induction A, hBA using Nat.le_induction with
  | base => simp
  | succ A hBA ih =>
      rw [Finset.sum_Ico_succ_top hBA, ih]
      ring

theorem abs_iwaniecPrimeReciprocalRemainderAbel_le
    (b : Nat → Real) {B A : Nat} {epsilon : Real}
    (hBA : B ≤ A) (hepsilon : 0 ≤ epsilon)
    (hbNonneg : ∀ n ∈ Finset.Icc B A, 0 ≤ b n)
    (hbIncreasing : ∀ n ∈ Finset.Ico B A, b n ≤ b (n + 1))
    (hrem : ∀ n ∈ Finset.Icc (B - 1) A,
      |iwaniecPrimeReciprocalRemainder n| ≤ epsilon) :
    |iwaniecPrimeReciprocalRemainderAbel b B A| ≤
      2 * epsilon * b A := by
  have hbB : 0 ≤ b B := hbNonneg B (by simp [hBA])
  have hbA : 0 ≤ b A := hbNonneg A (by simp [hBA])
  have hremA : |iwaniecPrimeReciprocalRemainder A| ≤ epsilon := by
    apply hrem A
    simp
    omega
  have hremB : |iwaniecPrimeReciprocalRemainder (B - 1)| ≤ epsilon := by
    apply hrem (B - 1)
    simp
    omega
  have hinner :
      |(∑ n ∈ Finset.Ico B A,
        iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1)))| ≤
        epsilon * (b A - b B) := by
    calc
      |(∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1)))| ≤
          ∑ n ∈ Finset.Ico B A,
            |iwaniecPrimeReciprocalRemainder n *
              (b n - b (n + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico B A,
          epsilon * (b (n + 1) - b n) := by
        apply Finset.sum_le_sum
        intro n hn
        have hbn := hbIncreasing n hn
        have hremn : |iwaniecPrimeReciprocalRemainder n| ≤ epsilon := by
          apply hrem n
          have hnData := Finset.mem_Ico.mp hn
          simp only [Finset.mem_Icc]
          omega
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hbn)]
        convert mul_le_mul_of_nonneg_right hremn
          (sub_nonneg.mpr hbn) using 1 <;> ring
      _ = epsilon * (b A - b B) := by
        rw [← Finset.mul_sum, sum_Ico_backwardDifference b hBA]
  have htermA :
      |iwaniecPrimeReciprocalRemainder A * b A| ≤ epsilon * b A := by
    rw [abs_mul, abs_of_nonneg hbA]
    exact mul_le_mul_of_nonneg_right hremA hbA
  have htermB :
      |iwaniecPrimeReciprocalRemainder (B - 1) * b B| ≤
        epsilon * b B := by
    rw [abs_mul, abs_of_nonneg hbB]
    exact mul_le_mul_of_nonneg_right hremB hbB
  unfold iwaniecPrimeReciprocalRemainderAbel
  calc
    |(∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1))) +
        iwaniecPrimeReciprocalRemainder A * b A -
        iwaniecPrimeReciprocalRemainder (B - 1) * b B| ≤
      |(∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1))) +
        iwaniecPrimeReciprocalRemainder A * b A| +
        |iwaniecPrimeReciprocalRemainder (B - 1) * b B| :=
      abs_sub _ _
    _ ≤
      (|(∑ n ∈ Finset.Ico B A,
          iwaniecPrimeReciprocalRemainder n * (b n - b (n + 1)))| +
        |iwaniecPrimeReciprocalRemainder A * b A|) +
        |iwaniecPrimeReciprocalRemainder (B - 1) * b B| := by
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤
      (epsilon * (b A - b B) + epsilon * b A) +
        epsilon * b B := by
      exact add_le_add (add_le_add hinner htermA) htermB
    _ = 2 * epsilon * b A := by ring

/-- Effective Mertens remainder control implies the exact weighted prime-sum
error estimate used by Iwaniec's Lemma 13.  The analytic rate remains an
explicit producer hypothesis here; the Abel consumer itself is kernel-only. -/
theorem iwaniecPrimeReciprocalWeightedInterval_sub_logAbel_le
    (b : Nat → Real) {B A : Nat} {epsilon : Real}
    (hBA : B ≤ A) (hepsilon : 0 ≤ epsilon)
    (hbNonneg : ∀ n ∈ Finset.Icc B A, 0 ≤ b n)
    (hbIncreasing : ∀ n ∈ Finset.Ico B A, b n ≤ b (n + 1))
    (hrem : ∀ n ∈ Finset.Icc (B - 1) A,
      |iwaniecPrimeReciprocalRemainder n| ≤ epsilon) :
    |iwaniecPrimeReciprocalWeightedInterval b B A -
        iwaniecPrimeReciprocalLogAbel b B A| ≤
      2 * epsilon * b A := by
  rw [iwaniecPrimeReciprocalWeightedInterval_eq_logAbel_add_remainderAbel
    b hBA]
  ring_nf
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    (abs_iwaniecPrimeReciprocalRemainderAbel_le b hBA hepsilon
      hbNonneg hbIncreasing hrem)

/-- Uniform qualitative weighted form of the Mertens input.  This is the
exact quantifier order needed later: once the lower endpoint is large, every
upper endpoint and every nonnegative increasing weight are controlled. -/
theorem eventually_iwaniecPrimeReciprocalWeightedInterval_sub_logAbel_le
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    ∃ N₀ : Nat, ∀ B A : Nat, ∀ b : Nat → Real,
      N₀ + 1 ≤ B → B ≤ A →
      (∀ n ∈ Finset.Icc B A, 0 ≤ b n) →
      (∀ n ∈ Finset.Ico B A, b n ≤ b (n + 1)) →
      |iwaniecPrimeReciprocalWeightedInterval b B A -
          iwaniecPrimeReciprocalLogAbel b B A| ≤
        2 * epsilon * b A := by
  rcases Metric.tendsto_atTop.mp tendsto_iwaniecPrimeReciprocalRemainder_zero
      epsilon hepsilon with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_⟩
  intro B A b hB hBA hbNonneg hbIncreasing
  apply iwaniecPrimeReciprocalWeightedInterval_sub_logAbel_le b hBA
    hepsilon.le hbNonneg hbIncreasing
  intro n hn
  have hnLower : N₀ ≤ n := by
    have hnData := Finset.mem_Icc.mp hn
    omega
  have hdist := hN₀ n hnLower
  rw [dist_zero_right, Real.norm_eq_abs] at hdist
  exact hdist.le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimeWeightedLogMain -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecLogLogValue (n : Nat) : Real :=
  Real.log (Real.log n)

def iwaniecLogLogIncrementWeightedInterval
    (b : Nat → Real) (B A : Nat) : Real :=
  ∑ n ∈ Finset.Icc B A,
    b n * (iwaniecLogLogValue n - iwaniecLogLogValue (n - 1))

/-- The dual finite Abel identity, converting the paper's cumulative-sum
form into the weighted sum of consecutive logarithmic increments. -/
theorem iwaniecDiscreteDualPartialSummation
    (L b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    (∑ n ∈ Finset.Ico B A, L n * (b n - b (n + 1))) +
        L A * b A - L (B - 1) * b B =
      ∑ n ∈ Finset.Icc B A, b n * (L n - L (n - 1)) := by
  induction A, hBA using Nat.le_induction with
  | base =>
      simp
      ring
  | succ A hBA ih =>
      rw [Finset.sum_Ico_succ_top hBA,
        Finset.sum_Icc_succ_top (by omega)]
      have hpred : A + 1 - 1 = A := by omega
      rw [hpred]
      linear_combination ih

theorem iwaniecPrimeReciprocalLogMain_eq
    (n : Nat) :
    iwaniecPrimeReciprocalLogMain n =
      iwaniecLogLogValue n + Erdos696.Mertens.meisselMertensConstant := by
  rfl

theorem iwaniecPrimeReciprocalLogAbel_eq_logOnlyAbel
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    iwaniecPrimeReciprocalLogAbel b B A =
      (∑ n ∈ Finset.Ico B A,
        iwaniecLogLogValue n * (b n - b (n + 1))) +
      iwaniecLogLogValue A * b A -
      iwaniecLogLogValue (B - 1) * b B := by
  unfold iwaniecPrimeReciprocalLogAbel
  simp_rw [iwaniecPrimeReciprocalLogMain_eq, add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Ico_forwardDifference b hBA]
  ring

/-- Exact discrete main term after Abel summation.  This is the line on
page 18 of Iwaniec 1971 immediately before comparison with the integral. -/
theorem iwaniecPrimeReciprocalLogAbel_eq_logLogIncrementWeightedInterval
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    iwaniecPrimeReciprocalLogAbel b B A =
      iwaniecLogLogIncrementWeightedInterval b B A := by
  rw [iwaniecPrimeReciprocalLogAbel_eq_logOnlyAbel b hBA]
  unfold iwaniecLogLogIncrementWeightedInterval
  exact iwaniecDiscreteDualPartialSummation
    iwaniecLogLogValue b hBA

/-- Weighted prime sum = logarithmic-increment main term + the isolated
Mertens remainder. -/
theorem iwaniecPrimeReciprocalWeightedInterval_eq_logLogIncrement_add_remainder
    (b : Nat → Real) {B A : Nat} (hBA : B ≤ A) :
    iwaniecPrimeReciprocalWeightedInterval b B A =
      iwaniecLogLogIncrementWeightedInterval b B A +
        iwaniecPrimeReciprocalRemainderAbel b B A := by
  rw [iwaniecPrimeReciprocalWeightedInterval_eq_logAbel_add_remainderAbel
    b hBA,
    iwaniecPrimeReciprocalLogAbel_eq_logLogIncrementWeightedInterval b hBA]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPrimeWeightedIntegral -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory intervalIntegral


def iwaniecLogKernel (x : Real) : Real :=
  1 / (x * Real.log x)

theorem iwaniecLogKernel_pos
    {x : Real} (hx : 1 < x) :
    0 < iwaniecLogKernel x := by
  unfold iwaniecLogKernel
  exact one_div_pos.mpr
    (mul_pos (zero_lt_one.trans hx) (Real.log_pos hx))

theorem iwaniecLogKernel_continuousOn_Ioi_one :
    ContinuousOn iwaniecLogKernel (Set.Ioi (1 : Real)) := by
  intro x hx
  have hxOne : 1 < x := hx
  unfold iwaniecLogKernel
  exact (continuousAt_const.div
    (continuousAt_id.mul (Real.continuousAt_log
      (ne_of_gt (zero_lt_one.trans hxOne))))
    (mul_ne_zero (ne_of_gt (zero_lt_one.trans hxOne))
      (ne_of_gt (Real.log_pos hxOne)))).continuousWithinAt

theorem iwaniecLogKernel_antitoneOn_Ici_two :
    AntitoneOn iwaniecLogKernel (Set.Ici (2 : Real)) := by
  intro x hx y hy hxy
  change (2 : Real) ≤ x at hx
  change (2 : Real) ≤ y at hy
  have hxPos : 0 < x := by linarith [hx]
  have hyPos : 0 < y := by linarith [hy]
  have hxLogPos : 0 < Real.log x := Real.log_pos (by linarith [hx])
  have hyLogPos : 0 < Real.log y := Real.log_pos (by linarith [hy])
  have hlog : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn hxPos hyPos hxy
  have hden : x * Real.log x ≤ y * Real.log y :=
    mul_le_mul hxy hlog hxLogPos.le hyPos.le
  unfold iwaniecLogKernel
  exact one_div_le_one_div_of_le (mul_pos hxPos hxLogPos) hden

theorem iwaniecLogLogIncrement_eq_intervalIntegral
    {n : Nat} (hn : 3 ≤ n) :
    iwaniecLogLogValue n - iwaniecLogLogValue (n - 1) =
      ∫ x in ((n - 1 : Nat) : Real)..(n : Real), iwaniecLogKernel x := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
  rotate_right
  use fun x : Real => Real.log (Real.log x)
  · rfl
  · exact fun x hx => by
      have hxLower : 1 < x := by
        have hpred : (2 : Real) ≤ ((n - 1 : Nat) : Real) := by
          norm_cast
          omega
        have horder : ((n - 1 : Nat) : Real) ≤ (n : Real) := by
          norm_cast
          omega
        rw [Set.uIcc_of_le horder] at hx
        linarith [hx.1]
      unfold iwaniecLogKernel
      convert HasDerivAt.log
        (Real.hasDerivAt_log (ne_of_gt (zero_lt_one.trans hxLower)))
        (ne_of_gt (Real.log_pos hxLower)) using 1 <;> ring
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_of_forall_continuousAt fun x hx => by
      have hxLower : 1 < x := by
        have hpred : (2 : Real) ≤ ((n - 1 : Nat) : Real) := by
          norm_cast
          omega
        have horder : ((n - 1 : Nat) : Real) ≤ (n : Real) := by
          norm_cast
          omega
        rw [Set.uIcc_of_le horder] at hx
        linarith [hx.1]
      unfold iwaniecLogKernel
      exact continuousAt_const.div
        (continuousAt_id.mul (Real.continuousAt_log
          (ne_of_gt (zero_lt_one.trans hxLower))))
        (mul_ne_zero (ne_of_gt (zero_lt_one.trans hxLower))
          (ne_of_gt (Real.log_pos hxLower)))

/-- The exact logarithmic-increment main term as a sum of unit-interval
integrals.  This is the integral bridge used in Iwaniec 1971, Lemma 13,
before estimating the variation of the weight on each unit interval. -/
theorem iwaniecLogLogIncrementWeightedInterval_eq_sum_unitIntegrals
    (b : Nat → Real) {B A : Nat} (hB : 3 ≤ B) :
    iwaniecLogLogIncrementWeightedInterval b B A =
      ∑ n ∈ Finset.Icc B A,
        b n * (∫ x in ((n - 1 : Nat) : Real)..(n : Real),
          iwaniecLogKernel x) := by
  unfold iwaniecLogLogIncrementWeightedInterval
  apply Finset.sum_congr rfl
  intro n hn
  rw [iwaniecLogLogIncrement_eq_intervalIntegral]
  exact hB.trans (Finset.mem_Icc.mp hn).1

theorem iwaniecPrimeReciprocalWeightedInterval_eq_unitIntegrals_add_remainder
    (b : Nat → Real) {B A : Nat} (hB : 3 ≤ B) (hBA : B ≤ A) :
    iwaniecPrimeReciprocalWeightedInterval b B A =
      (∑ n ∈ Finset.Icc B A,
        b n * (∫ x in ((n - 1 : Nat) : Real)..(n : Real),
          iwaniecLogKernel x)) +
        iwaniecPrimeReciprocalRemainderAbel b B A := by
  rw [iwaniecPrimeReciprocalWeightedInterval_eq_logLogIncrement_add_remainder
    b hBA,
    iwaniecLogLogIncrementWeightedInterval_eq_sum_unitIntegrals b hB]

theorem iwaniecLogKernel_at_nat_le_logLogIncrement
    {n : Nat} (hn : 3 ≤ n) :
    iwaniecLogKernel (n : Real) ≤
      iwaniecLogLogValue n - iwaniecLogLogValue (n - 1) := by
  rw [iwaniecLogLogIncrement_eq_intervalIntegral hn]
  have horder : ((n - 1 : Nat) : Real) ≤ (n : Real) := by
    norm_cast
    omega
  have hkernelInt : IntervalIntegrable iwaniecLogKernel volume
      ((n - 1 : Nat) : Real) (n : Real) := by
    apply ContinuousOn.intervalIntegrable
    apply iwaniecLogKernel_continuousOn_Ioi_one.mono
    intro x hx
    rw [Set.uIcc_of_le horder] at hx
    have hpred : (2 : Real) ≤ ((n - 1 : Nat) : Real) := by
      norm_cast
      omega
    exact lt_of_lt_of_le one_lt_two (le_trans hpred hx.1)
  have hconstInt : IntervalIntegrable
      (fun _x : Real => iwaniecLogKernel (n : Real))
      volume ((n - 1 : Nat) : Real) (n : Real) :=
    intervalIntegrable_const
  have hmono :
      (∫ _x in ((n - 1 : Nat) : Real)..(n : Real),
          iwaniecLogKernel (n : Real)) ≤
        ∫ x in ((n - 1 : Nat) : Real)..(n : Real), iwaniecLogKernel x := by
    apply intervalIntegral.integral_mono_on horder hconstInt hkernelInt
    intro x hx
    apply iwaniecLogKernel_antitoneOn_Ici_two
    · have hpred : (2 : Real) ≤ ((n - 1 : Nat) : Real) := by
        norm_cast
        omega
      exact le_trans hpred hx.1
    · show (2 : Real) ≤ (n : Real)
      exact_mod_cast (show 2 ≤ n by omega)
    · exact hx.2
  have hwidth : (n : Real) - ((n - 1 : Nat) : Real) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  simpa [hwidth] using hmono

theorem logLogIncrement_le_iwaniecLogKernel_at_pred
    {n : Nat} (hn : 3 ≤ n) :
    iwaniecLogLogValue n - iwaniecLogLogValue (n - 1) ≤
      iwaniecLogKernel ((n - 1 : Nat) : Real) := by
  rw [iwaniecLogLogIncrement_eq_intervalIntegral hn]
  have horder : ((n - 1 : Nat) : Real) ≤ (n : Real) := by
    norm_cast
    omega
  have hkernelInt : IntervalIntegrable iwaniecLogKernel volume
      ((n - 1 : Nat) : Real) (n : Real) := by
    apply ContinuousOn.intervalIntegrable
    apply iwaniecLogKernel_continuousOn_Ioi_one.mono
    intro x hx
    rw [Set.uIcc_of_le horder] at hx
    have hpred : (2 : Real) ≤ ((n - 1 : Nat) : Real) := by
      norm_cast
      omega
    exact lt_of_lt_of_le one_lt_two (le_trans hpred hx.1)
  have hconstInt : IntervalIntegrable
      (fun _x : Real => iwaniecLogKernel ((n - 1 : Nat) : Real)) volume
      ((n - 1 : Nat) : Real) (n : Real) :=
    intervalIntegrable_const
  have hmono :
      (∫ x in ((n - 1 : Nat) : Real)..(n : Real), iwaniecLogKernel x) ≤
        ∫ _x in ((n - 1 : Nat) : Real)..(n : Real),
          iwaniecLogKernel ((n - 1 : Nat) : Real) := by
    apply intervalIntegral.integral_mono_on horder hkernelInt hconstInt
    intro x hx
    apply iwaniecLogKernel_antitoneOn_Ici_two
    · show (2 : Real) ≤ ((n - 1 : Nat) : Real)
      exact_mod_cast (show 2 ≤ n - 1 by omega)
    · have hpred : (2 : Real) ≤ ((n - 1 : Nat) : Real) := by
        norm_cast
        omega
      exact hpred.trans hx.1
    · exact hx.1
  have hwidth : (n : Real) - ((n - 1 : Nat) : Real) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  simpa [hwidth] using hmono

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecMertensThetaKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The positive negative-derivative kernel in RS 1962 (4.18),(4.20). -/
def iwaniecMertensThetaKernel (x : Real) : Real :=
  (1 + Real.log x) / (x ^ 2 * Real.log x ^ 2)

theorem iwaniecMertensThetaKernel_pos {x : Real} (hx : 1 < x) : 0 < iwaniecMertensThetaKernel x := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  unfold iwaniecMertensThetaKernel
  positivity

theorem iwaniecLogKernel_hasDerivAt {x : Real} (hx : 1 < x) :
    HasDerivAt iwaniecLogKernel (-iwaniecMertensThetaKernel x) x := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have h := (hasDerivAt_const x (1 : Real)).div ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne'))
    (mul_ne_zero hx0.ne' hlog.ne')
  apply h.congr_deriv
  simp only [Pi.mul_apply, id_eq]
  unfold iwaniecMertensThetaKernel
  field_simp [hx0.ne', hlog.ne']
  <;> ring

theorem iwaniecMertensThetaKernel_continuousOn :
    ContinuousOn iwaniecMertensThetaKernel (Set.Ioi (1 : Real)) := by
  intro x hx
  have hx0 : 0 < x := by linarith [hx.out]
  have hlog := Real.log_pos hx
  have hc : ContinuousAt Real.log x := Real.continuousAt_log hx0.ne'
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_const.add hc).div ((continuousAt_id.pow 2).mul (hc.pow 2))
    (mul_ne_zero (pow_ne_zero 2 hx0.ne') (pow_ne_zero 2 hlog.ne'))

def iwaniecThetaPrimeCoefficient (n : Nat) : Real := if n.Prime then Real.log n else 0

theorem iwaniecThetaPrimeCoefficient_sum (x : Real) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, iwaniecThetaPrimeCoefficient n) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

theorem iwaniecThetaPrimeCoefficient_zero : iwaniecThetaPrimeCoefficient 0 = 0 := by simp [iwaniecThetaPrimeCoefficient]

theorem iwaniecThetaPrimeCoefficient_one : iwaniecThetaPrimeCoefficient 1 = 0 := by simp [iwaniecThetaPrimeCoefficient]

def iwaniecPrimeReciprocalReal (x : Real) : Real := Erdos696.Mertens.primeReciprocalSum ⌊x⌋₊

theorem iwaniecPrimeReciprocalReal_nat (N : Nat) :
    iwaniecPrimeReciprocalReal N = Erdos696.Mertens.primeReciprocalSum N := by
  simp only [iwaniecPrimeReciprocalReal, Nat.floor_natCast]

theorem iwaniecPrimeReciprocalReal_weighted_theta (x : Real) :
    iwaniecPrimeReciprocalReal x = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, iwaniecLogKernel n * iwaniecThetaPrimeCoefficient n := by
  unfold iwaniecPrimeReciprocalReal Erdos696.Mertens.primeReciprocalSum
  rw [Nat.range_succ_eq_Icc_zero, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  unfold iwaniecThetaPrimeCoefficient
  by_cases hp : n.Prime
  · rw [if_pos hp, if_pos hp]
    have hn : (n : Real) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hl : Real.log (n : Real) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    unfold iwaniecLogKernel
    field_simp [hn, hl]
  · simp only [if_neg hp, mul_zero]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecRootLogDecay -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecRootLogDecay (a x : Real) : Real := Real.exp (-a * Real.sqrt (Real.log x))

def iwaniecRootLogDensity (a x : Real) : Real :=
  iwaniecRootLogDecay a x / (x * Real.sqrt (Real.log x))

theorem iwaniecRootLogDecay_pos (a x : Real) : 0 < iwaniecRootLogDecay a x := Real.exp_pos _

theorem iwaniecRootLogDensity_pos (a : Real) {x : Real} (hx : 1 < x) : 0 < iwaniecRootLogDensity a x := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  unfold iwaniecRootLogDensity
  exact div_pos (iwaniecRootLogDecay_pos a x) (mul_pos hx0 (Real.sqrt_pos.mpr hlog))

theorem iwaniecRootLogDensity_measurable (a : Real) : Measurable (iwaniecRootLogDensity a) := by
  unfold iwaniecRootLogDensity iwaniecRootLogDecay
  fun_prop

theorem tendsto_iwaniecRootLogDecay {a : Real} (ha : 0 < a) :
    Tendsto (iwaniecRootLogDecay a) atTop (nhds 0) := by
  have hs : Tendsto (fun x : Real => Real.sqrt (Real.log x)) atTop atTop := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop ha)
  apply h.congr'
  filter_upwards with x
  change Real.exp (-(a * Real.sqrt (Real.log x))) = Real.exp (-a * Real.sqrt (Real.log x))
  congr 1
  ring

theorem iwaniecRootLogDensity_hasPrimitive {a x : Real} (ha : 0 < a) (hx : 1 < x) :
    HasDerivAt (fun t : Real => (-2 / a) * iwaniecRootLogDecay a t) (iwaniecRootLogDensity a x) x := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have hs := Real.sqrt_pos.mpr hlog
  have h := (((((Real.hasDerivAt_log hx0.ne').sqrt hlog.ne').const_mul (-a)).exp).const_mul (-2 / a))
  apply h.congr_deriv
  simp only [iwaniecRootLogDecay, iwaniecRootLogDensity]
  field_simp [ha.ne', hx0.ne', hs.ne']
  <;> ring

theorem iwaniecRootLogDensity_integrable {a x : Real} (ha : 0 < a) (hx : 1 < x) :
    IntegrableOn (iwaniecRootLogDensity a) (Set.Ioi x) := by
  have hlim := (tendsto_iwaniecRootLogDecay ha).const_mul (-2 / a)
  simp only [mul_zero] at hlim
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => iwaniecRootLogDensity_hasPrimitive ha (hx.trans_le ht))
    (fun t ht => (iwaniecRootLogDensity_pos a (hx.trans ht)).le) hlim

/-- Exact exponential tail integral, keeping the exponent coefficient a. -/
theorem iwaniecRootLogDensity_integral {a x : Real} (ha : 0 < a) (hx : 1 < x) :
    (∫ t in Set.Ioi x, iwaniecRootLogDensity a t) = (2 / a) * iwaniecRootLogDecay a x := by
  have hlim := (tendsto_iwaniecRootLogDecay ha).const_mul (-2 / a)
  simp only [mul_zero] at hlim
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht => iwaniecRootLogDensity_hasPrimitive ha (hx.trans_le ht))
    (fun t ht => (iwaniecRootLogDensity_pos a (hx.trans ht)).le) hlim
  simpa only [zero_sub, neg_div, neg_mul, neg_neg] using h

end

end Erdos1212Kernel
end
