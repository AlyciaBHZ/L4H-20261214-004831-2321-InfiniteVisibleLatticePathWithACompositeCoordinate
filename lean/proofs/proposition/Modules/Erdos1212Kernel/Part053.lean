import Erdos1212Kernel.Part046
import Erdos1212Kernel.Part050
import Erdos1212Kernel.Part052

/- Erdos1212Kernel.DeBruijnF1Comparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnF1Primitive (u : Real) : Real := ∫ x in (0 : Real)..u, deBruijnF1 x

theorem deBruijnF1Primitive_hasDerivAt (u : Real) :
    HasDerivAt deBruijnF1Primitive (deBruijnF1 u) u :=
  intervalIntegral.integral_hasDerivAt_right (deBruijnF1_continuous.intervalIntegrable 0 u)
    deBruijnF1_continuous.stronglyMeasurable.stronglyMeasurableAtFilter deBruijnF1_continuous.continuousAt

theorem deBruijnF1Primitive_window (u : Real) :
    deBruijnF1Primitive u - deBruijnF1Primitive (u - 1) = ∫ x in (u - 1)..u, deBruijnF1 x :=
  intervalIntegral.integral_interval_sub_left (deBruijnF1_continuous.intervalIntegrable 0 u)
    (deBruijnF1_continuous.intervalIntegrable 0 (u - 1))

theorem deBruijnF1_window (u : Real) :
    u * deBruijnF1 u = ∫ x in (u - 1)..u, deBruijnF1 x := by
  have h := deBruijnF1_convolution u
  rw [intervalIntegral.integral_comp_sub_left, sub_zero] at h
  exact h

theorem deBruijnF1_delay_equation (u : Real) :
    u * deriv deBruijnF1 u = -deBruijnF1 (u - 1) := by
  have hF := deBruijnF1_hasDerivAt u
  have hleft := (hasDerivAt_id u).mul hF
  have hshift : HasDerivAt (fun x : Real => x - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have hraw := (deBruijnF1Primitive_hasDerivAt u).sub ((deBruijnF1Primitive_hasDerivAt (u - 1)).comp u hshift)
  simp only [mul_one] at hraw
  have hright : HasDerivAt (fun x : Real => x * deBruijnF1 x) (deBruijnF1 u - deBruijnF1 (u - 1)) u := by
    apply hraw.congr_of_eventuallyEq
    filter_upwards with x
    exact (deBruijnF1_window x).trans (deBruijnF1Primitive_window x).symm
  have h := hleft.unique hright
  simp only [id_eq, one_mul] at h
  rw [hF.deriv]
  linarith

/-- The actual constructed F1 now satisfies every premise of the proved
qualitative Volterra comparison. No convolution or convergence premise
is left in this endpoint. -/
theorem deBruijnF1_ratio_has_limit :
    ∃ C : Real, Tendsto (fun x : Real => deBruijnF1 x / deBruijnRho x) atTop (nhds C) :=
  deBruijnRhoSolutionRatio_has_limit deBruijnF1_continuous.continuousOn (fun x _hx => deBruijnF1_convolution x)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1PositiveComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem eventually_deBruijnF1_pos : ∀ᶠ u : Real in atTop, 0 < deBruijnF1 u := by
  have h := tendsto_deBruijnF1_saddle_ratio.eventually (Ioi_mem_nhds (show (0 : Real) < 1 by norm_num))
  filter_upwards [h] with u hu
  have hp := (lt_div_iff₀ (deBruijnF1SaddleMain_pos u)).mp hu
  simpa only [zero_mul] using hp

/-- Eventual positivity from the actual saddle estimate is propagated
through the original Volterra equation, excluding a zero comparison limit. -/
theorem deBruijnF1_ratio_has_positive_limit :
    ∃ C : Real, 0 < C ∧ Tendsto (fun x : Real => deBruijnF1 x / deBruijnRho x) atTop (nhds C) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp eventually_deBruijnF1_pos
  let a : Real := max A 1 + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [le_max_right A (1 : Real)]
  have hf : ContinuousOn (deBruijnRhoSolutionRatio deBruijnF1) (Set.Ici (0 : Real)) :=
    deBruijnRhoSolutionRatio_continuousOn deBruijnF1_continuous.continuousOn
  have heq : DeBruijnRhoVolterraEquation (deBruijnRhoSolutionRatio deBruijnF1) :=
    deBruijnRhoSolutionRatio_equation (fun x _hx => deBruijnF1_convolution x)
  have hc : ContinuousOn (deBruijnRhoSolutionRatio deBruijnF1) (Set.Icc (a - 1) a) :=
    hf.mono (fun x hx => by change 0 ≤ x; linarith [hx.1])
  have hpos : ∀ x ∈ Set.Icc (a - 1) a, (0 : Real) < deBruijnRhoSolutionRatio deBruijnF1 x := by
    intro x hx
    have hxA : A ≤ x := by dsimp [a] at hx; linarith [hx.1, le_max_left A (1 : Real)]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    unfold deBruijnRhoSolutionRatio
    rw [deBruijnRho_eq_dickman hx0]
    exact div_pos (hA x hxA) (iwaniecDickman_pos hx0)
  obtain ⟨m, hm, hmw⟩ := isCompact_Icc.exists_forall_le' hc hpos
  have hfuture := deBruijnRhoVolterra_lower_propagation hf heq ha hmw
  obtain ⟨C, hC⟩ := deBruijnF1_ratio_has_limit
  have hmC : m ≤ C := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hC
    filter_upwards [eventually_ge_atTop a] with x hx
    exact hfuture x hx
  exact ⟨C, hm.trans_le hmC, hC⟩

theorem deBruijnF1_rho_positive_comparison :
    ∃ C : Real, 0 < C ∧
      Tendsto (fun x : Real => deBruijnF1 x / deBruijnRho x) atTop (nhds C) ∧
      Tendsto (fun x : Real => deBruijnRho x / deBruijnF1 x) atTop (nhds (1 / C)) := by
  obtain ⟨C, hCpos, hC⟩ := deBruijnF1_ratio_has_positive_limit
  refine ⟨C, hCpos, hC, ?_⟩
  have h := hC.inv₀ hCpos.ne'
  simpa only [inv_div, one_div] using h

end

end Erdos1212Kernel
end
