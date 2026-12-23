import Erdos1212Kernel.Part051
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.MonotoneConvergence

/- Erdos1212Kernel.DeBruijnVolterraPointContraction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnVolterra_upper_point_contraction {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {x γ : Real} (hx : 1 ≤ x)
    (hgap : γ * deBruijnVolterraOscillation f x ≤ deBruijnVolterraWindowMax f x - deBruijnVolterraWindowMean f x) :
    f x ≤ deBruijnVolterraWindowMax f x - (γ / x) * deBruijnVolterraOscillation f x := by
  have hD := deBruijnVolterraOscillation_nonneg hf hx
  by_cases hz : deBruijnVolterraOscillation f x = 0
  · rw [hz, mul_zero, sub_zero]
    exact (deBruijnVolterraWindow_bounds hf hx x ⟨by linarith, le_rfl⟩).2
  · have hp : 0 < deBruijnVolterraOscillation f x := lt_of_le_of_ne hD (Ne.symm hz)
    let q := (deBruijnVolterraWindowMax f x - deBruijnVolterraWindowMean f x) / deBruijnVolterraOscillation f x
    have hb := deBruijnVolterraWindowMean_bounds hf hx
    have hq : q ∈ Set.Icc (0 : Real) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hb.2) hD
      · dsimp [q]
        rw [div_le_iff₀ hp]
        unfold deBruijnVolterraOscillation
        linarith [hb.1]
    have hm : deBruijnVolterraWindowMean f x = q * deBruijnVolterraWindowMin f x +
        (1 - q) * deBruijnVolterraWindowMax f x := by
      dsimp [q]
      field_simp
      <;> unfold deBruijnVolterraOscillation
      <;> ring
    have hpoint := deBruijnVolterra_upper_threshold hf heq hx hq (deBruijnVolterraWindow_bounds hf hx) hm
    have hγq : γ ≤ q := (le_div_iff₀ hp).mpr hgap
    have hprefix : γ / x ≤ deBruijnRhoVolterraPrefix x q :=
      (div_le_div_of_nonneg_right hγq (by linarith : 0 ≤ x)).trans (deBruijnRhoVolterraPrefix_lower hx hq)
    have hmul := mul_le_mul_of_nonneg_right hprefix hD
    change f x ≤ deBruijnVolterraWindowMax f x - deBruijnVolterraOscillation f x * deBruijnRhoVolterraPrefix x q at hpoint
    nlinarith

theorem deBruijnVolterra_lower_point_contraction {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {x γ : Real} (hx : 1 ≤ x)
    (hgap : γ * deBruijnVolterraOscillation f x ≤ deBruijnVolterraWindowMean f x - deBruijnVolterraWindowMin f x) :
    deBruijnVolterraWindowMin f x + (γ / x) * deBruijnVolterraOscillation f x ≤ f x := by
  have hD := deBruijnVolterraOscillation_nonneg hf hx
  by_cases hz : deBruijnVolterraOscillation f x = 0
  · rw [hz, mul_zero, add_zero]
    exact (deBruijnVolterraWindow_bounds hf hx x ⟨by linarith, le_rfl⟩).1
  · have hp : 0 < deBruijnVolterraOscillation f x := lt_of_le_of_ne hD (Ne.symm hz)
    let q := (deBruijnVolterraWindowMean f x - deBruijnVolterraWindowMin f x) / deBruijnVolterraOscillation f x
    have hb := deBruijnVolterraWindowMean_bounds hf hx
    have hq : q ∈ Set.Icc (0 : Real) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hb.1) hD
      · dsimp [q]
        rw [div_le_iff₀ hp]
        unfold deBruijnVolterraOscillation
        linarith [hb.2]
    have hm : deBruijnVolterraWindowMean f x = (1 - q) * deBruijnVolterraWindowMin f x +
        q * deBruijnVolterraWindowMax f x := by
      dsimp [q]
      field_simp
      <;> unfold deBruijnVolterraOscillation
      <;> ring
    have hpoint := deBruijnVolterra_lower_threshold hf heq hx hq (deBruijnVolterraWindow_bounds hf hx) hm
    have hγq : γ ≤ q := (le_div_iff₀ hp).mpr hgap
    have hprefix : γ / x ≤ deBruijnRhoVolterraPrefix x q :=
      (div_le_div_of_nonneg_right hγq (by linarith : 0 ≤ x)).trans (deBruijnRhoVolterraPrefix_lower hx hq)
    have hmul := mul_le_mul_of_nonneg_right hprefix hD
    change deBruijnVolterraWindowMin f x + deBruijnVolterraOscillation f x * deBruijnRhoVolterraPrefix x q ≤ f x at hpoint
    nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraWindowContraction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnVolterraWindowMax_le_of_bound {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {y C : Real} (hy : 1 ≤ y)
    (hb : ∀ x ∈ Set.Icc (y - 1) y, f x ≤ C) : deBruijnVolterraWindowMax f y ≤ C := by
  letI : NeZero (volume.restrict (Set.Icc (y - 1) y)) := ⟨deBruijnVolterraWindow_measure_ne_zero y⟩
  apply essSup_le_of_ae_le C _ (deBruijnVolterraWindow_boundedBelow hf hy).isCoboundedUnder_le
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hb x hx

theorem deBruijnVolterraWindowMin_ge_of_bound {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) {y C : Real} (hy : 1 ≤ y)
    (hb : ∀ x ∈ Set.Icc (y - 1) y, C ≤ f x) : C ≤ deBruijnVolterraWindowMin f y := by
  letI : NeZero (volume.restrict (Set.Icc (y - 1) y)) := ⟨deBruijnVolterraWindow_measure_ne_zero y⟩
  apply le_essInf_of_ae_le C _ (deBruijnVolterraWindow_boundedAbove hf hy).isCoboundedUnder_ge
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hb x hx

theorem deBruijnVolterra_upper_good_window {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {n y γ : Real} (hn : 1 ≤ n) (hy : y ∈ Set.Icc (n + 1) (n + 2)) (hγ : γ ∈ Set.Ioo (0 : Real) (1 / 4))
    (hgood : ∀ x ∈ Set.Icc (y - 1) y,
      γ * deBruijnVolterraOscillation f x ≤ deBruijnVolterraWindowMax f x - deBruijnVolterraWindowMean f x) :
    deBruijnVolterraOscillation f (n + 2) ≤ (1 - γ / (n + 2)) * deBruijnVolterraOscillation f n := by
  let η := γ / (n + 2)
  have hη0 : 0 ≤ η := div_nonneg hγ.1.le (by linarith)
  have hη1 : η ≤ 1 := by
    dsimp [η]
    rw [div_le_iff₀ (show 0 < n + 2 by linarith)]
    linarith [hγ.2]
  have hy1 : 1 ≤ y := by linarith [hy.1]
  have hym1 : 1 ≤ y - 1 := by linarith [hy.1]
  have hpoint : ∀ x ∈ Set.Icc (y - 1) y,
      f x ≤ (1 - η) * deBruijnVolterraWindowMax f (y - 1) + η * deBruijnVolterraWindowMin f y := by
    intro x hx
    have hx1 : 1 ≤ x := hym1.trans hx.1
    have hηx : η ≤ γ / x := div_le_div_of_nonneg_left hγ.1.le (by linarith) (hx.2.trans hy.2)
    have hp := deBruijnVolterra_upper_point_contraction hf heq hx1 (hgood x hx)
    have hmul := mul_le_mul_of_nonneg_right hηx (deBruijnVolterraOscillation_nonneg hf hx1)
    have hMx := deBruijnVolterraWindowMax_antitoneOn hf heq hym1 hx1 hx.1
    have hmx := deBruijnVolterraWindowMin_monotoneOn hf heq hx1 hy1 hx.2
    have hscaledM := mul_le_mul_of_nonneg_left hMx (sub_nonneg.mpr hη1)
    have hscaledm := mul_le_mul_of_nonneg_left hmx hη0
    unfold deBruijnVolterraOscillation at hp hmul
    nlinarith
  have hMy := deBruijnVolterraWindowMax_le_of_bound hf hy1 hpoint
  have hM := deBruijnVolterraWindowMax_antitoneOn hf heq hn hym1 (by linarith [hy.1])
  have hm := deBruijnVolterraWindowMin_monotoneOn hf heq hn hy1 (by linarith [hy.1])
  have hMscaled := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hη1)
  have hmscaled := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hη1)
  have hD := deBruijnVolterraOscillation_antitoneOn hf heq hy1 (by linarith : 1 ≤ n + 2) hy.2
  change deBruijnVolterraOscillation f (n + 2) ≤ (1 - η) * deBruijnVolterraOscillation f n
  unfold deBruijnVolterraOscillation at hD ⊢
  nlinarith

theorem deBruijnVolterra_lower_good_window {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {n y γ : Real} (hn : 1 ≤ n) (hy : y ∈ Set.Icc (n + 1) (n + 2)) (hγ : γ ∈ Set.Ioo (0 : Real) (1 / 4))
    (hgood : ∀ x ∈ Set.Icc (y - 1) y,
      γ * deBruijnVolterraOscillation f x ≤ deBruijnVolterraWindowMean f x - deBruijnVolterraWindowMin f x) :
    deBruijnVolterraOscillation f (n + 2) ≤ (1 - γ / (n + 2)) * deBruijnVolterraOscillation f n := by
  let η := γ / (n + 2)
  have hη0 : 0 ≤ η := div_nonneg hγ.1.le (by linarith)
  have hη1 : η ≤ 1 := by
    dsimp [η]
    rw [div_le_iff₀ (show 0 < n + 2 by linarith)]
    linarith [hγ.2]
  have hy1 : 1 ≤ y := by linarith [hy.1]
  have hym1 : 1 ≤ y - 1 := by linarith [hy.1]
  have hpoint : ∀ x ∈ Set.Icc (y - 1) y,
      (1 - η) * deBruijnVolterraWindowMin f (y - 1) + η * deBruijnVolterraWindowMax f y ≤ f x := by
    intro x hx
    have hx1 : 1 ≤ x := hym1.trans hx.1
    have hηx : η ≤ γ / x := div_le_div_of_nonneg_left hγ.1.le (by linarith) (hx.2.trans hy.2)
    have hp := deBruijnVolterra_lower_point_contraction hf heq hx1 (hgood x hx)
    have hmul := mul_le_mul_of_nonneg_right hηx (deBruijnVolterraOscillation_nonneg hf hx1)
    have hmx := deBruijnVolterraWindowMin_monotoneOn hf heq hym1 hx1 hx.1
    have hMx := deBruijnVolterraWindowMax_antitoneOn hf heq hx1 hy1 hx.2
    have hscaledm := mul_le_mul_of_nonneg_left hmx (sub_nonneg.mpr hη1)
    have hscaledM := mul_le_mul_of_nonneg_left hMx hη0
    unfold deBruijnVolterraOscillation at hp hmul
    nlinarith
  have hmy := deBruijnVolterraWindowMin_ge_of_bound hf hy1 hpoint
  have hM := deBruijnVolterraWindowMax_antitoneOn hf heq hn hy1 (by linarith [hy.1])
  have hm := deBruijnVolterraWindowMin_monotoneOn hf heq hn hym1 (by linarith [hy.1])
  have hMscaled := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hη1)
  have hmscaled := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hη1)
  have hD := deBruijnVolterraOscillation_antitoneOn hf heq hy1 (by linarith : 1 ≤ n + 2) hy.2
  change deBruijnVolterraOscillation f (n + 2) ≤ (1 - η) * deBruijnVolterraOscillation f n
  unfold deBruijnVolterraOscillation at hD ⊢
  nlinarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraMeanDichotomy -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnVolterraWindowMean_deriv_bound {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {n x : Real} (hn : 1 ≤ n) (hx : x ∈ Set.Ioo n (n + 2)) :
    |deriv (deBruijnVolterraWindowMean f) x| ≤ deBruijnVolterraOscillation f n := by
  rw [(deBruijnVolterraWindowMean_hasDerivAt hf (by linarith [hx.1] : 1 < x)).deriv]
  have hb := deBruijnVolterraWindow_future_bounds hf heq hn x (by linarith [hx.1])
  have hb' := deBruijnVolterraWindow_future_bounds hf heq hn (x - 1) (by linarith [hx.1])
  apply abs_le.mpr
  unfold deBruijnVolterraOscillation
  constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2]

theorem deBruijnVolterraWindowMean_lipschitz {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {n x y : Real} (hn : 1 ≤ n) (hx : x ∈ Set.Icc n (n + 2)) (hy : y ∈ Set.Icc n (n + 2)) :
    |deBruijnVolterraWindowMean f x - deBruijnVolterraWindowMean f y| ≤ deBruijnVolterraOscillation f n * |x - y| := by
  have hc := deBruijnVolterraWindowMean_continuousOn_segment hf hn
  have hd : DifferentiableOn Real (deBruijnVolterraWindowMean f) (interior (Set.Icc n (n + 2))) := by
    intro z hz
    rw [interior_Icc] at hz
    exact (deBruijnVolterraWindowMean_hasDerivAt hf (by linarith [hz.1])).differentiableAt.differentiableWithinAt
  have hbound : ∀ z ∈ interior (Set.Icc n (n + 2)),
      |deriv (deBruijnVolterraWindowMean f) z| ≤ deBruijnVolterraOscillation f n := by
    intro z hz
    rw [interior_Icc] at hz
    exact deBruijnVolterraWindowMean_deriv_bound hf heq hn hz
  have ordered : ∀ x ∈ Set.Icc n (n + 2), ∀ y ∈ Set.Icc n (n + 2), x ≤ y →
      |deBruijnVolterraWindowMean f x - deBruijnVolterraWindowMean f y| ≤ deBruijnVolterraOscillation f n * (y - x) := by
    intro x hx y hy hxy
    have hup := (convex_Icc n (n + 2)).image_sub_le_mul_sub_of_deriv_le hc hd
      (fun z hz => (abs_le.mp (hbound z hz)).2) x hx y hy hxy
    have hlo := (convex_Icc n (n + 2)).mul_sub_le_image_sub_of_le_deriv hc hd
      (fun z hz => (abs_le.mp (hbound z hz)).1) x hx y hy hxy
    apply abs_le.mpr
    constructor <;> nlinarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    convert ordered x hx y hy hxy using 1 <;> ring
  · rw [abs_sub_comm (deBruijnVolterraWindowMean f x) (deBruijnVolterraWindowMean f y), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact ordered y hy x hx hyx

/-- The exact low-mean/high-mean unit-window dichotomy of 1950 Lemma 1.
The effective extrema and the source quarter-oscillation are unchanged. -/
theorem deBruijnVolterra_mean_dichotomy {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {n : Real} (hn : 1 ≤ n) :
    ∃ y ∈ Set.Icc (n + 1) (n + 2),
      (∀ x ∈ Set.Icc (y - 1) y, deBruijnVolterraWindowMean f x ≤
        deBruijnVolterraWindowMax f n - deBruijnVolterraOscillation f n / 4) ∨
      (∀ x ∈ Set.Icc (y - 1) y, deBruijnVolterraWindowMin f n +
        deBruijnVolterraOscillation f n / 4 ≤ deBruijnVolterraWindowMean f x) := by
  by_cases hlow : ∃ y ∈ Set.Icc (n + 1) (n + 2), ∀ x ∈ Set.Icc (y - 1) y,
      deBruijnVolterraWindowMean f x ≤ deBruijnVolterraWindowMax f n - deBruijnVolterraOscillation f n / 4
  · obtain ⟨y, hy, hmean⟩ := hlow
    exact ⟨y, hy, Or.inl hmean⟩
  · have hnot : ¬ ∀ x ∈ Set.Icc (n + 3 / 2 - 1) (n + 3 / 2),
        deBruijnVolterraWindowMean f x ≤ deBruijnVolterraWindowMax f n - deBruijnVolterraOscillation f n / 4 := by
      intro h
      exact hlow ⟨n + 3 / 2, ⟨by linarith, by linarith⟩, h⟩
    push_neg at hnot
    obtain ⟨x₀, hx₀, hmean₀⟩ := hnot
    have hx₀n : x₀ ∈ Set.Icc n (n + 2) := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    refine ⟨x₀ + 1 / 2, ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, Or.inr ?_⟩
    intro x hx
    have hxn : x ∈ Set.Icc n (n + 2) := ⟨by linarith [hx₀.1, hx.1], by linarith [hx₀.2, hx.2]⟩
    have hd : |x - x₀| ≤ (1 / 2 : Real) := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hLip := (deBruijnVolterraWindowMean_lipschitz hf heq hn hxn hx₀n).trans
      (mul_le_mul_of_nonneg_left hd (deBruijnVolterraOscillation_nonneg hf hn))
    have hb := (abs_le.mp hLip).1
    unfold deBruijnVolterraOscillation at hmean₀ hb ⊢
    linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraOscillationContraction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnVolterra_upper_bad_point {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {n x γ : Real} (hn : 1 ≤ n) (hx : x ∈ Set.Icc n (n + 2)) (hγ : γ ∈ Set.Ioo (0 : Real) (1 / 4))
    (hmean : deBruijnVolterraWindowMean f x ≤ deBruijnVolterraWindowMax f n - deBruijnVolterraOscillation f n / 4)
    (hbad : deBruijnVolterraWindowMax f x - deBruijnVolterraWindowMean f x < γ * deBruijnVolterraOscillation f x) :
    deBruijnVolterraOscillation f (n + 2) ≤ (3 / (4 * (1 - γ))) * deBruijnVolterraOscillation f n := by
  have hx1 : 1 ≤ x := hn.trans hx.1
  have hn2 : 1 ≤ n + 2 := by linarith
  have hpos : 0 < 1 - γ := by linarith [hγ.2]
  have hM := deBruijnVolterraWindowMax_antitoneOn hf heq hx1 hn2 hx.2
  have hm := deBruijnVolterraWindowMin_monotoneOn hf heq hn hx1 hx.1
  have hm2 := deBruijnVolterraWindowMin_monotoneOn hf heq hn hn2 (by linarith)
  have hMs := mul_le_mul_of_nonneg_left hM hpos.le
  have hms := mul_le_mul_of_nonneg_left hm hγ.1.le
  have hm2s := mul_le_mul_of_nonneg_left hm2 hpos.le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < 4 * (1 - γ) by positivity)).mpr
  unfold deBruijnVolterraOscillation at hmean hbad ⊢
  nlinarith

theorem deBruijnVolterra_lower_bad_point {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {n x γ : Real} (hn : 1 ≤ n) (hx : x ∈ Set.Icc n (n + 2)) (hγ : γ ∈ Set.Ioo (0 : Real) (1 / 4))
    (hmean : deBruijnVolterraWindowMin f n + deBruijnVolterraOscillation f n / 4 ≤ deBruijnVolterraWindowMean f x)
    (hbad : deBruijnVolterraWindowMean f x - deBruijnVolterraWindowMin f x < γ * deBruijnVolterraOscillation f x) :
    deBruijnVolterraOscillation f (n + 2) ≤ (3 / (4 * (1 - γ))) * deBruijnVolterraOscillation f n := by
  have hx1 : 1 ≤ x := hn.trans hx.1
  have hn2 : 1 ≤ n + 2 := by linarith
  have hpos : 0 < 1 - γ := by linarith [hγ.2]
  have hm := deBruijnVolterraWindowMin_monotoneOn hf heq hx1 hn2 hx.2
  have hM := deBruijnVolterraWindowMax_antitoneOn hf heq hn hx1 hx.1
  have hM2 := deBruijnVolterraWindowMax_antitoneOn hf heq hn hn2 (by linarith)
  have hms := mul_le_mul_of_nonneg_left hm hpos.le
  have hMs := mul_le_mul_of_nonneg_left hM hγ.1.le
  have hM2s := mul_le_mul_of_nonneg_left hM2 hpos.le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < 4 * (1 - γ) by positivity)).mpr
  unfold deBruijnVolterraOscillation at hmean hbad ⊢
  nlinarith

/-- The source's two-step oscillation estimate (2.12), with the literal
rho-kernel value eta=gamma/(n+2). Both alternatives are produced from the
equation, not supplied as a dichotomy or contraction premise. -/
theorem deBruijnVolterra_two_step_contraction {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f)
    {n γ : Real} (hn : 1 ≤ n) (hγ : γ ∈ Set.Ioo (0 : Real) (1 / 4)) :
    deBruijnVolterraOscillation f (n + 2) ≤
      max (3 / (4 * (1 - γ))) (1 - γ / (n + 2)) * deBruijnVolterraOscillation f n := by
  have hD := deBruijnVolterraOscillation_nonneg hf hn
  have hgoodCoef := mul_le_mul_of_nonneg_right
    (le_max_right (3 / (4 * (1 - γ))) (1 - γ / (n + 2))) hD
  have hbadCoef := mul_le_mul_of_nonneg_right
    (le_max_left (3 / (4 * (1 - γ))) (1 - γ / (n + 2))) hD
  obtain ⟨y, hy, hlow | hhigh⟩ := deBruijnVolterra_mean_dichotomy hf heq hn
  · by_cases hgood : ∀ x ∈ Set.Icc (y - 1) y,
        γ * deBruijnVolterraOscillation f x ≤ deBruijnVolterraWindowMax f x - deBruijnVolterraWindowMean f x
    · exact (deBruijnVolterra_upper_good_window hf heq hn hy hγ hgood).trans hgoodCoef
    · push_neg at hgood
      obtain ⟨x, hx, hbad⟩ := hgood
      have hxn : x ∈ Set.Icc n (n + 2) := ⟨by linarith [hy.1, hx.1], hx.2.trans hy.2⟩
      exact (deBruijnVolterra_upper_bad_point hf heq hn hxn hγ (hlow x hx) hbad).trans hbadCoef
  · by_cases hgood : ∀ x ∈ Set.Icc (y - 1) y,
        γ * deBruijnVolterraOscillation f x ≤ deBruijnVolterraWindowMean f x - deBruijnVolterraWindowMin f x
    · exact (deBruijnVolterra_lower_good_window hf heq hn hy hγ hgood).trans hgoodCoef
    · push_neg at hgood
      obtain ⟨x, hx, hbad⟩ := hgood
      have hxn : x ∈ Set.Icc n (n + 2) := ⟨by linarith [hy.1, hx.1], hx.2.trans hy.2⟩
      exact (deBruijnVolterra_lower_bad_point hf heq hn hxn hγ (hhigh x hx) hbad).trans hbadCoef

theorem deBruijnRhoSolutionRatio_two_step_contraction {F : Real → Real}
    (hc : ContinuousOn F (Set.Ici (0 : Real)))
    (heq : ∀ x : Real, 1 ≤ x → x * F x = ∫ t in (0 : Real)..1, F (x - t))
    {n γ : Real} (hn : 1 ≤ n) (hγ : γ ∈ Set.Ioo (0 : Real) (1 / 4)) :
    deBruijnVolterraOscillation (deBruijnRhoSolutionRatio F) (n + 2) ≤
      max (3 / (4 * (1 - γ))) (1 - γ / (n + 2)) * deBruijnVolterraOscillation (deBruijnRhoSolutionRatio F) n :=
  deBruijnVolterra_two_step_contraction (deBruijnRhoSolutionRatio_continuousOn hc)
    (deBruijnRhoSolutionRatio_equation heq) hn hγ

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraOscillationProduct -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnVolterraOddDefect (k : Nat) : Real := 1 / (8 * (2 * (k : Real) + 3))

def deBruijnVolterraOddProduct (n : Nat) : Real := ∏ k ∈ Finset.range n, (1 - deBruijnVolterraOddDefect k)

theorem deBruijnVolterraOddDefect_bounds (k : Nat) :
    0 ≤ deBruijnVolterraOddDefect k ∧ deBruijnVolterraOddDefect k ≤ 1 / 24 := by
  have hk : 0 ≤ (k : Real) := Nat.cast_nonneg k
  constructor
  · unfold deBruijnVolterraOddDefect
    positivity
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : Real) < 24) (by nlinarith)

theorem deBruijnVolterra_odd_step {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) (k : Nat) :
    deBruijnVolterraOscillation f (2 * (k : Real) + 3) ≤
      (1 - deBruijnVolterraOddDefect k) * deBruijnVolterraOscillation f (2 * (k : Real) + 1) := by
  have hk : 0 ≤ (k : Real) := Nat.cast_nonneg k
  have h := deBruijnVolterra_two_step_contraction hf heq (n := 2 * (k : Real) + 1) (γ := (1 / 8 : Real))
    (by linarith) (by norm_num)
  have hdiv : (1 / 8 : Real) / (2 * (k : Real) + 1 + 2) = deBruijnVolterraOddDefect k := by
    unfold deBruijnVolterraOddDefect
    field_simp
    <;> ring
  have hcoef : (3 : Real) / (4 * (1 - 1 / 8)) ≤ 1 - deBruijnVolterraOddDefect k := by
    have hb := (deBruijnVolterraOddDefect_bounds k).2
    norm_num at ⊢
    linarith
  rw [hdiv, max_eq_right hcoef] at h
  convert h using 1 <;> congr 1 <;> ring

theorem deBruijnVolterraOddProduct_nonneg (n : Nat) : 0 ≤ deBruijnVolterraOddProduct n := by
  apply Finset.prod_nonneg
  intro k _hk
  have h := (deBruijnVolterraOddDefect_bounds k).2
  linarith

theorem deBruijnVolterra_odd_product_bound {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) (n : Nat) :
    deBruijnVolterraOscillation f (2 * (n : Real) + 1) ≤
      deBruijnVolterraOddProduct n * deBruijnVolterraOscillation f 1 := by
  induction n with
  | zero => simpa only [Nat.cast_zero, mul_zero, zero_add, deBruijnVolterraOddProduct, Finset.range_zero,
      Finset.prod_empty, one_mul] using (le_refl (deBruijnVolterraOscillation f 1))
  | succ n ih =>
      have hp : deBruijnVolterraOddProduct (n + 1) = deBruijnVolterraOddProduct n * (1 - deBruijnVolterraOddDefect n) :=
        Finset.prod_range_succ _ _
      rw [Nat.cast_add, Nat.cast_one, show 2 * ((n : Real) + 1) + 1 = 2 * (n : Real) + 3 by ring, hp]
      have hn : 0 ≤ 1 - deBruijnVolterraOddDefect n := by
        have hb := (deBruijnVolterraOddDefect_bounds n).2
        linarith
      calc
        _ ≤ (1 - deBruijnVolterraOddDefect n) * deBruijnVolterraOscillation f (2 * (n : Real) + 1) :=
          deBruijnVolterra_odd_step hf heq n
        _ ≤ (1 - deBruijnVolterraOddDefect n) * (deBruijnVolterraOddProduct n * deBruijnVolterraOscillation f 1) :=
          mul_le_mul_of_nonneg_left ih hn
        _ = _ := by ring

theorem deBruijnVolterraOddProduct_exp_bound (n : Nat) :
    deBruijnVolterraOddProduct n ≤ Real.exp (-(∑ k ∈ Finset.range n, deBruijnVolterraOddDefect k)) := by
  calc
    _ ≤ ∏ k ∈ Finset.range n, Real.exp (-deBruijnVolterraOddDefect k) := by
      apply Finset.prod_le_prod₀
      · intro k _hk
        have h := (deBruijnVolterraOddDefect_bounds k).2
        linarith
      · intro k _hk
        have h := Real.add_one_le_exp (-deBruijnVolterraOddDefect k)
        linarith
    _ = Real.exp (∑ k ∈ Finset.range n, -deBruijnVolterraOddDefect k) := (Real.exp_sum _ _).symm
    _ = _ := by rw [Finset.sum_neg_distrib]

theorem deBruijnVolterraOddDefect_harmonic_lower (k : Nat) :
    (1 / 24 : Real) * (1 / ((k : Real) + 1)) ≤ deBruijnVolterraOddDefect k := by
  have hk : 0 ≤ (k : Real) := Nat.cast_nonneg k
  calc
    _ = 1 / (24 * ((k : Real) + 1)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < 8 * (2 * (k : Real) + 3)) (by nlinarith)

theorem tendsto_deBruijnVolterraOddDefect_sum :
    Tendsto (fun n : Nat => ∑ k ∈ Finset.range n, deBruijnVolterraOddDefect k) atTop atTop := by
  have hlow : ∀ n : Nat, (1 / 24 : Real) * (∑ k ∈ Finset.range n, (1 / ((k : Real) + 1))) ≤
      ∑ k ∈ Finset.range n, deBruijnVolterraOddDefect k := by
    intro n
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _hk => deBruijnVolterraOddDefect_harmonic_lower k)
  exact tendsto_atTop_mono hlow (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num))

theorem tendsto_deBruijnVolterraOddProduct : Tendsto deBruijnVolterraOddProduct atTop (nhds 0) := by
  exact squeeze_zero deBruijnVolterraOddProduct_nonneg deBruijnVolterraOddProduct_exp_bound
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_deBruijnVolterraOddDefect_sum)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraOscillationLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem tendsto_deBruijnVolterraOscillation_odd {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) :
    Tendsto (fun n : Nat => deBruijnVolterraOscillation f (2 * (n : Real) + 1)) atTop (nhds 0) := by
  have h := tendsto_deBruijnVolterraOddProduct.mul_const (deBruijnVolterraOscillation f 1)
  simp only [zero_mul] at h
  exact squeeze_zero (fun n => deBruijnVolterraOscillation_nonneg hf (by
    have hn : 0 ≤ (n : Real) := Nat.cast_nonneg n
    linarith : 1 ≤ 2 * (n : Real) + 1))
    (deBruijnVolterra_odd_product_bound hf heq) h

/-- The sampled product bound is transported back to every real window
using the proved monotonicity of the actual essential oscillation. -/
theorem tendsto_deBruijnVolterraOscillation {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) :
    Tendsto (deBruijnVolterraOscillation f) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_deBruijnVolterraOscillation_odd hf heq) ε hε
  have hN1 : 1 ≤ 2 * (N : Real) + 1 := by
    have hN0 : 0 ≤ (N : Real) := Nat.cast_nonneg N
    linarith
  refine ⟨2 * (N : Real) + 1, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := hN1.trans hx
  have hDx := deBruijnVolterraOscillation_nonneg hf hx1
  have hDN := deBruijnVolterraOscillation_nonneg hf hN1
  have hsmall : deBruijnVolterraOscillation f (2 * (N : Real) + 1) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hDN] using hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hDx]
  exact (deBruijnVolterraOscillation_antitoneOn hf heq hN1 hx1 hx).trans_lt hsmall

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnVolterraSolutionLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The source's convergence conclusion for the actual rho kernel.
The two effective window envelopes converge to the same fixedValue, and
their proved future bounds squeeze f on the full real axis. -/
theorem deBruijnRhoVolterra_solution_has_limit {f : Real → Real}
    (hf : ContinuousOn f (Set.Ici (0 : Real))) (heq : DeBruijnRhoVolterraEquation f) :
    ∃ C : Real, Tendsto f atTop (nhds C) := by
  let lower : Nat → Real := fun n => deBruijnVolterraWindowMin f (2 * (n : Real) + 1)
  let upper : Nat → Real := fun n => deBruijnVolterraWindowMax f (2 * (n : Real) + 1)
  have hidx (n : Nat) : 1 ≤ 2 * (n : Real) + 1 := by
    have hn : 0 ≤ (n : Real) := Nat.cast_nonneg n
    linarith
  have horder (n : Nat) : lower n ≤ upper n :=
    sub_nonneg.mp (deBruijnVolterraOscillation_nonneg hf (hidx n))
  have hlMono : Monotone lower := by
    intro i j hij
    apply deBruijnVolterraWindowMin_monotoneOn hf heq (hidx i) (hidx j)
    have hc : (i : Real) ≤ (j : Real) := by exact_mod_cast hij
    linarith
  have huAnti : Antitone upper := by
    intro i j hij
    apply deBruijnVolterraWindowMax_antitoneOn hf heq (hidx i) (hidx j)
    have hc : (i : Real) ≤ (j : Real) := by exact_mod_cast hij
    linarith
  have hlBdd : BddAbove (Set.range lower) := by
    refine ⟨upper 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (horder n).trans (huAnti (Nat.zero_le n))
  have huBdd : BddBelow (Set.range upper) := by
    refine ⟨lower 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hlMono (Nat.zero_le n)).trans (horder n)
  let C := iSup lower
  let D := iInf upper
  have hLower : Tendsto lower atTop (nhds C) := tendsto_atTop_ciSup hlMono hlBdd
  have hUpper : Tendsto upper atTop (nhds D) := tendsto_atTop_ciInf huAnti huBdd
  have hOsc : Tendsto (fun n : Nat => upper n - lower n) atTop (nhds 0) :=
    tendsto_deBruijnVolterraOscillation_odd hf heq
  have hDC : D = C := sub_eq_zero.mp (tendsto_nhds_unique (hUpper.sub hLower) hOsc)
  rw [hDC] at hUpper
  refine ⟨C, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Nl, hl⟩ := Metric.tendsto_atTop.mp hLower ε hε
  obtain ⟨Nu, hu⟩ := Metric.tendsto_atTop.mp hUpper ε hε
  let N := max Nl Nu
  have hNl : Nl ≤ N := le_max_left _ _
  have hNu : Nu ≤ N := le_max_right _ _
  have hlow : |lower N - C| < ε := by simpa only [Real.dist_eq] using hl N hNl
  have hupp : |upper N - C| < ε := by simpa only [Real.dist_eq] using hu N hNu
  refine ⟨2 * (N : Real) + 1, ?_⟩
  intro x hx
  have hb := deBruijnVolterraWindow_future_bounds hf heq (hidx N) x (by linarith)
  change lower N ≤ f x ∧ f x ≤ upper N at hb
  rw [Real.dist_eq, abs_lt]
  have hl' := (abs_lt.mp hlow).1
  have hu' := (abs_lt.mp hupp).2
  constructor <;> linarith [hb.1, hb.2]

/-- Qualitative comparison for the original convolution equation, after
the exact (4.3) transport. This does not assert the later O(u^(-1/2)) rate. -/
theorem deBruijnRhoSolutionRatio_has_limit {F : Real → Real}
    (hc : ContinuousOn F (Set.Ici (0 : Real)))
    (heq : ∀ x : Real, 1 ≤ x → x * F x = ∫ t in (0 : Real)..1, F (x - t)) :
    ∃ C : Real, Tendsto (fun x : Real => F x / deBruijnRho x) atTop (nhds C) :=
  deBruijnRhoVolterra_solution_has_limit (deBruijnRhoSolutionRatio_continuousOn hc)
    (deBruijnRhoSolutionRatio_equation heq)

end

end Erdos1212Kernel
end
