import Erdos1212Kernel.Part061

/- Erdos1212Kernel.DeBruijnAdjointDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn1951AdjointNumerator_neg (u : Real) {z : Real} (hz : z ≠ 0) :
    deBruijn1951AdjointNumerator u (-z) = z * deBruijn1951BoundaryKernel (u + 1) z := by
  unfold deBruijn1951AdjointNumerator deBruijn1951BoundaryKernel deBruijn1951Phi
  rw [show (u + 1) * (-z) - deBruijn1951ExpIntegral (-z) =
      -(u + 1) * z + (-deBruijn1951ExpIntegral (-z)) by ring, Real.exp_add]
  field_simp

theorem deBruijn1951AdjointNumerator_reflected_tail_integrable {u : Real} (hu : -1 < u) :
    IntegrableOn (fun z : Real => deBruijn1951AdjointNumerator u (-z)) (Set.Ioi (1 : Real)) := by
  apply (deBruijn1951NegativeTail_integrable_derivative hu).1.congr_fun _ measurableSet_Ioi
  intro z hz
  exact (deBruijn1951AdjointNumerator_neg u (by linarith [hz.out])).symm

theorem deBruijn1951AdjointNumerator_reflected_integrable {u : Real} (hu : -1 < u) :
    IntegrableOn (fun z : Real => deBruijn1951AdjointNumerator u (-z)) (Set.Ioi (0 : Real)) := by
  have hnear : IntervalIntegrable (fun z : Real => deBruijn1951AdjointNumerator u (-z)) volume 0 1 :=
    ((deBruijn1951AdjointNumerator_continuous u).comp continuous_neg).intervalIntegrable 0 1
  have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : Real) ≤ 1)).mp hnear
  have hi := hIoc.union (deBruijn1951AdjointNumerator_reflected_tail_integrable hu)
  simpa only [Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : Real) ≤ 1)] using hi

theorem deBruijn1951AdjointNumerator_integrable_negative {u : Real} (hu : -1 < u) :
    IntegrableOn (deBruijn1951AdjointNumerator u) (Set.Iic (0 : Real)) := by
  apply ((Measure.measurePreserving_neg (volume : Measure Real)).integrableOn_comp_preimage
    (Homeomorph.neg Real).measurableEmbedding).mp
  have hpre : (fun x : Real => -x) ⁻¹' Set.Iic (0 : Real) = Set.Ici (0 : Real) := by ext x; simp
  rw [hpre]
  change IntegrableOn (fun x : Real => deBruijn1951AdjointNumerator u (-x)) (Set.Ici (0 : Real))
  exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (deBruijn1951AdjointNumerator_reflected_integrable hu)

theorem deBruijn1951AdjointNumerator_integrable_real {u : Real} (hu : -1 < u) :
    Integrable (deBruijn1951AdjointNumerator u) := by
  have h := (deBruijn1951AdjointNumerator_integrable_negative hu).union
    (deBruijn1951AdjointNumerator_integrable u)
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using h

def deBruijn1951AdjointMass (u : Real) : Real := ∫ z : Real, deBruijn1951AdjointNumerator u z

theorem deBruijn1951AdjointMass_decomposition {u : Real} (hu : -1 < u) :
    deBruijn1951AdjointMass u =
      (∫ z in (0 : Real)..1, deBruijn1951AdjointNumerator u z + deBruijn1951AdjointNumerator u (-z)) +
      (∫ z in Set.Ioi (1 : Real), deBruijn1951AdjointNumerator u z) +
      (∫ z in Set.Ioi (1 : Real), z * deBruijn1951BoundaryKernel (u + 1) z) := by
  have hp := deBruijn1951AdjointNumerator_integrable u
  have hn := deBruijn1951AdjointNumerator_reflected_integrable hu
  have hp1 := hp.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : Real) ≤ 1))
  have hn1 := deBruijn1951AdjointNumerator_reflected_tail_integrable hu
  have hsp := intervalIntegral.integral_interval_add_Ioi hp hp1
  have hsn := intervalIntegral.integral_interval_add_Ioi hn hn1
  have hnearP : IntervalIntegrable (deBruijn1951AdjointNumerator u) volume 0 1 :=
    (deBruijn1951AdjointNumerator_continuous u).intervalIntegrable 0 1
  have hnearN : IntervalIntegrable (fun z : Real => deBruijn1951AdjointNumerator u (-z)) volume 0 1 :=
    ((deBruijn1951AdjointNumerator_continuous u).comp continuous_neg).intervalIntegrable 0 1
  have hreflection := integral_comp_neg_Ioi (0 : Real) (deBruijn1951AdjointNumerator u)
  simp only [neg_zero] at hreflection
  have htail : (∫ z in Set.Ioi (1 : Real), deBruijn1951AdjointNumerator u (-z)) =
      ∫ z in Set.Ioi (1 : Real), z * deBruijn1951BoundaryKernel (u + 1) z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    exact deBruijn1951AdjointNumerator_neg u (by linarith [hz.out])
  unfold deBruijn1951AdjointMass
  rw [← integral_Iic_add_Ioi (deBruijn1951AdjointNumerator_integrable_negative hu) hp,
    ← hreflection, ← hsp, ← hsn, htail,
    intervalIntegral.integral_add hnearP hnearN]
  ring

/-- Differentiation of the actual source principal value on its full domain.
The parameter derivative has no pole and is absolutely integrable. -/
theorem deBruijn1951G1_hasDerivAt {u : Real} (hu : -1 < u) :
    HasDerivAt deBruijn1951G1 (deBruijn1951AdjointMass u) u := by
  have h := ((deBruijn1951NearIntegral_hasDerivAt u).add (deBruijn1951PositiveTail_hasDerivAt u)).sub
    (deBruijn1951NegativeTail_hasDerivAt hu)
  simp only [sub_neg_eq_add] at h
  rw [← deBruijn1951AdjointMass_decomposition hu] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact deBruijn1951G1_eq_regularized hv

theorem deBruijn1951G1_continuousOn : ContinuousOn deBruijn1951G1 (Set.Ioi (-1 : Real)) := by
  intro u hu
  exact (deBruijn1951G1_hasDerivAt hu).continuousAt.continuousWithinAt

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnAdjointRealAxis -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnExpQuot_continuousAt {z : Real} (hz : z ≠ 0) : ContinuousAt deBruijnExpQuot z :=
  (Real.continuous_exp.continuousAt.sub continuousAt_const).div continuousAt_id hz

theorem deBruijn1951ExpIntegral_hasDerivAt {z : Real} (hz : z ≠ 0) :
    HasDerivAt deBruijn1951ExpIntegral (deBruijnExpQuot z) z := by
  exact intervalIntegral.integral_hasDerivAt_right (deBruijnExpQuot_intervalIntegrable_zero z)
    deBruijnExpQuot_measurable.stronglyMeasurable.stronglyMeasurableAtFilter (deBruijnExpQuot_continuousAt hz)

theorem deBruijn1951AdjointNumerator_shift (u z : Real) :
    deBruijn1951AdjointNumerator u z = Real.exp z * deBruijn1951AdjointNumerator (u - 1) z := by
  unfold deBruijn1951AdjointNumerator
  rw [← Real.exp_add]
  congr 1
  ring

/-- The literal real-axis derivative used in the source's verification of
the adjoint equation; the parameter shift is retained exactly. -/
theorem deBruijn1951AdjointNumerator_hasDerivAt_real (u : Real) {z : Real} (hz : z ≠ 0) :
    HasDerivAt (deBruijn1951AdjointNumerator (u - 1))
      (u * deBruijn1951AdjointNumerator (u - 1) z - deBruijn1951AdjointDensity u z +
        deBruijn1951AdjointDensity (u - 1) z) z := by
  have h := (((hasDerivAt_id z).const_mul (u - 1 + 1)).sub (deBruijn1951ExpIntegral_hasDerivAt hz)).exp
  apply h.congr_deriv
  simp only [mul_one, sub_add_cancel, Pi.sub_apply, id_eq]
  have hA : Real.exp (u * z - deBruijn1951ExpIntegral z) = deBruijn1951AdjointNumerator (u - 1) z := by
    simp only [deBruijn1951AdjointNumerator, sub_add_cancel]
  rw [hA]
  unfold deBruijn1951AdjointDensity deBruijnExpQuot
  rw [deBruijn1951AdjointNumerator_shift u z]
  field_simp
  <;> ring

theorem tendsto_deBruijn1951AdjointNumerator_atTop (u : Real) :
    Tendsto (deBruijn1951AdjointNumerator u) atTop (nhds 0) := by
  have hs : Tendsto (fun z : Real => (1 / 8 : Real) * z ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : Nat) ≠ 0)).const_mul_atTop (by norm_num)
  have he : Tendsto (fun z : Real => Real.exp (-(1 / 8 : Real) * z ^ 2)) atTop (nhds 0) := by
    simpa only [neg_mul] using! Real.tendsto_exp_neg_atTop_nhds_zero.comp hs
  have hb := he.const_mul (Real.exp (2 * |u + 1| ^ 2))
  simp only [mul_zero] at hb
  apply squeeze_zero' _ _ hb
  · filter_upwards with z
    exact (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : Real)] with z hz
    exact deBruijn1951AdjointNumerator_gaussian_bound hz le_rfl

theorem tendsto_deBruijn1951_first_moment_exp {a : Real} (ha : 0 < a) :
    Tendsto (fun z : Real => z * Real.exp (-a * z)) atTop (nhds 0) := by
  have hs : Tendsto (fun z : Real => a * z) atTop atTop := tendsto_id.const_mul_atTop ha
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs).div_const a
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards with z
  dsimp
  rw [pow_one, neg_mul]
  field_simp

theorem tendsto_deBruijn1951AdjointNumerator_reflected {u : Real} (hu : -1 < u) :
    Tendsto (fun z : Real => deBruijn1951AdjointNumerator u (-z)) atTop (nhds 0) := by
  have h := (tendsto_deBruijn1951_first_moment_exp (show 0 < u + 1 by linarith)).mul tendsto_deBruijn1951Phi
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with z hz
  rw [deBruijn1951AdjointNumerator_neg u hz.ne']
  unfold deBruijn1951BoundaryKernel
  ring

theorem tendsto_deBruijn1951AdjointNumerator_atBot {u : Real} (hu : -1 < u) :
    Tendsto (deBruijn1951AdjointNumerator u) atBot (nhds 0) := by
  have h := (tendsto_deBruijn1951AdjointNumerator_reflected hu).comp tendsto_neg_atBot_atTop
  apply h.congr'
  filter_upwards with z
  simp only [Function.comp_apply, neg_neg]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnAdjointIntegrationByParts -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijn1951AdjointRealFlux (u z : Real) : Real :=
  u * deBruijn1951AdjointNumerator (u - 1) z - deBruijn1951AdjointDensity u z +
    deBruijn1951AdjointDensity (u - 1) z

theorem deBruijn1951AdjointRealFlux_integrable_positive {u δ : Real} (hu : 0 < u) (hδ : 0 < δ) :
    IntegrableOn (deBruijn1951AdjointRealFlux u) (Set.Ioi δ) := by
  have hA : IntegrableOn (deBruijn1951AdjointNumerator (u - 1)) (Set.Ioi δ) :=
    (deBruijn1951AdjointNumerator_integrable_real (by linarith : -1 < u - 1)).integrableOn
  exact ((hA.const_mul u).sub (deBruijn1951AdjointDensity_integrable_positive u hδ)).add
    (deBruijn1951AdjointDensity_integrable_positive (u - 1) hδ)

theorem deBruijn1951AdjointRealFlux_integrable_negative {u δ : Real} (hu : 0 < u) (hδ : 0 < δ) :
    IntegrableOn (deBruijn1951AdjointRealFlux u) (Set.Iic (-δ)) := by
  have hA : IntegrableOn (deBruijn1951AdjointNumerator (u - 1)) (Set.Iic (-δ)) :=
    (deBruijn1951AdjointNumerator_integrable_real (by linarith : -1 < u - 1)).integrableOn
  exact ((hA.const_mul u).sub (deBruijn1951AdjointDensity_integrable_negative (by linarith : -1 < u) hδ)).add
    (deBruijn1951AdjointDensity_integrable_negative (by linarith : -1 < u - 1) hδ)

theorem deBruijn1951AdjointRealFlux_integral_positive {u δ : Real} (hu : 0 < u) (hδ : 0 < δ) :
    (∫ z in Set.Ioi δ, deBruijn1951AdjointRealFlux u z) = -deBruijn1951AdjointNumerator (u - 1) δ := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (a := δ) (f := deBruijn1951AdjointNumerator (u - 1)) (f' := deBruijn1951AdjointRealFlux u)
    (deBruijn1951AdjointNumerator_continuous (u - 1)).continuousAt.continuousWithinAt
    (fun z hz => deBruijn1951AdjointNumerator_hasDerivAt_real u (by linarith [hz.out]))
    (deBruijn1951AdjointRealFlux_integrable_positive hu hδ) (tendsto_deBruijn1951AdjointNumerator_atTop (u - 1))
  simpa only [zero_sub] using h

theorem deBruijn1951AdjointRealFlux_integral_negative {u δ : Real} (hu : 0 < u) (hδ : 0 < δ) :
    (∫ z in Set.Iic (-δ), deBruijn1951AdjointRealFlux u z) = deBruijn1951AdjointNumerator (u - 1) (-δ) := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto
    (a := -δ) (f := deBruijn1951AdjointNumerator (u - 1)) (f' := deBruijn1951AdjointRealFlux u)
    (deBruijn1951AdjointNumerator_continuous (u - 1)).continuousAt.continuousWithinAt
    (fun z hz => deBruijn1951AdjointNumerator_hasDerivAt_real u (by linarith [hz.out]))
    (deBruijn1951AdjointRealFlux_integrable_negative hu hδ)
    (tendsto_deBruijn1951AdjointNumerator_atBot (by linarith : -1 < u - 1))
  simpa only [sub_zero] using h

def deBruijn1951AdjointMassCutoff (u δ : Real) : Real :=
  (∫ z in Set.Iic (-δ), deBruijn1951AdjointNumerator u z) +
    ∫ z in Set.Ioi δ, deBruijn1951AdjointNumerator u z

/-- Integration by parts on the actual source cutoff, before taking its
principal-value limit. Both finite boundary terms remain in the identity. -/
theorem deBruijn1951Adjoint_cutoff_balance {u δ : Real} (hu : 0 < u) (hδ : 0 < δ) :
    deBruijn1951PVCutoff u δ - deBruijn1951PVCutoff (u - 1) δ =
      u * deBruijn1951AdjointMassCutoff (u - 1) δ + deBruijn1951AdjointNumerator (u - 1) δ -
        deBruijn1951AdjointNumerator (u - 1) (-δ) := by
  have hAn : IntegrableOn (deBruijn1951AdjointNumerator (u - 1)) (Set.Iic (-δ)) :=
    (deBruijn1951AdjointNumerator_integrable_real (by linarith : -1 < u - 1)).integrableOn
  have hAp : IntegrableOn (deBruijn1951AdjointNumerator (u - 1)) (Set.Ioi δ) :=
    (deBruijn1951AdjointNumerator_integrable_real (by linarith : -1 < u - 1)).integrableOn
  have hDn := deBruijn1951AdjointDensity_integrable_negative (by linarith : -1 < u) hδ
  have hDp := deBruijn1951AdjointDensity_integrable_positive u hδ
  have hDn' := deBruijn1951AdjointDensity_integrable_negative (by linarith : -1 < u - 1) hδ
  have hDp' := deBruijn1951AdjointDensity_integrable_positive (u - 1) hδ
  have hn := deBruijn1951AdjointRealFlux_integral_negative hu hδ
  have hp := deBruijn1951AdjointRealFlux_integral_positive hu hδ
  have hFn : IntegrableOn (fun z : Real => u * deBruijn1951AdjointNumerator (u - 1) z -
      deBruijn1951AdjointDensity u z) (Set.Iic (-δ)) := (hAn.const_mul u).sub hDn
  have hFp : IntegrableOn (fun z : Real => u * deBruijn1951AdjointNumerator (u - 1) z -
      deBruijn1951AdjointDensity u z) (Set.Ioi δ) := (hAp.const_mul u).sub hDp
  unfold deBruijn1951AdjointRealFlux at hn hp
  rw [MeasureTheory.integral_add hFn hDn',
    MeasureTheory.integral_sub (hAn.const_mul u) hDn, MeasureTheory.integral_const_mul] at hn
  rw [MeasureTheory.integral_add hFp hDp',
    MeasureTheory.integral_sub (hAp.const_mul u) hDp, MeasureTheory.integral_const_mul] at hp
  rw [deBruijn1951PVCutoff_eq_density, deBruijn1951PVCutoff_eq_density]
  unfold deBruijn1951AdjointMassCutoff
  nlinarith [hn, hp]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnAdjointEquation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn1951AdjointMassCutoff_eq {u : Real} (hu : -1 < u) (δ : Real) :
    deBruijn1951AdjointMassCutoff u δ = deBruijn1951AdjointMass u -
      ∫ z in (-δ)..δ, deBruijn1951AdjointNumerator u z := by
  have hi := deBruijn1951AdjointNumerator_integrable_real hu
  have hleft : IntegrableOn (deBruijn1951AdjointNumerator u) (Set.Iic (-δ)) := hi.integrableOn
  have hright : IntegrableOn (deBruijn1951AdjointNumerator u) (Set.Ioi (-δ)) := hi.integrableOn
  have hright' : IntegrableOn (deBruijn1951AdjointNumerator u) (Set.Ioi δ) := hi.integrableOn
  have ht := integral_Iic_add_Ioi hleft hright
  have hs := intervalIntegral.integral_interval_add_Ioi hright hright'
  unfold deBruijn1951AdjointMassCutoff deBruijn1951AdjointMass
  linarith

theorem tendsto_deBruijn1951AdjointNumerator_small_interval (u : Real) :
    Tendsto (fun δ : Real => ∫ z in (-δ)..δ, deBruijn1951AdjointNumerator u z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc := deBruijn1951AdjointNumerator_continuous u
  have hP : Continuous (fun x : Real => ∫ z in (0 : Real)..x, deBruijn1951AdjointNumerator u z) :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have h0 := (hP.sub (hP.comp continuous_neg)).tendsto (0 : Real)
  simp only [Pi.sub_apply, Function.comp_apply, neg_zero, intervalIntegral.integral_same, sub_self] at h0
  apply (h0.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards with δ
  exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable 0 (-δ))

theorem tendsto_deBruijn1951AdjointMassCutoff {u : Real} (hu : -1 < u) :
    Tendsto (deBruijn1951AdjointMassCutoff u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deBruijn1951AdjointMass u)) := by
  have h := (tendsto_const_nhds (x := deBruijn1951AdjointMass u)).sub
    (tendsto_deBruijn1951AdjointNumerator_small_interval u)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards with δ
  exact (deBruijn1951AdjointMassCutoff_eq hu δ).symm

theorem deBruijn1951Adjoint_mass_balance {u : Real} (hu : 0 < u) :
    u * deBruijn1951AdjointMass (u - 1) = deBruijn1951G1 u - deBruijn1951G1 (u - 1) := by
  have hleft := (deBruijn1951_principalValue (by linarith : -1 < u)).sub
    (deBruijn1951_principalValue (by linarith : -1 < u - 1))
  have hc := deBruijn1951AdjointNumerator_continuous (u - 1)
  have hp : Tendsto (deBruijn1951AdjointNumerator (u - 1)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deBruijn1951AdjointNumerator (u - 1) 0)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hn : Tendsto (fun δ : Real => deBruijn1951AdjointNumerator (u - 1) (-δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (deBruijn1951AdjointNumerator (u - 1) 0)) := by
    have hcn : Continuous (fun δ : Real => deBruijn1951AdjointNumerator (u - 1) (-δ)) := hc.comp continuous_neg
    simpa only [neg_zero] using (hcn.tendsto (0 : Real)).mono_left
      (show nhdsWithin (0 : Real) (Set.Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
  have hright := (((tendsto_deBruijn1951AdjointMassCutoff (by linarith : -1 < u - 1)).const_mul u).add hp).sub hn
  simp only [add_sub_cancel_right] at hright
  have hr : Tendsto (fun δ : Real => deBruijn1951PVCutoff u δ - deBruijn1951PVCutoff (u - 1) δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (u * deBruijn1951AdjointMass (u - 1))) := by
    apply hright.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (deBruijn1951Adjoint_cutoff_balance hu hδ).symm
  exact tendsto_nhds_unique hr hleft

/-- De Bruijn 1951, equation (2.7), for the G1 defined by the literal
principal value (2.9), with no auxiliary solution assumed. -/
theorem deBruijn1951G1_adjoint_equation {u : Real} (hu : 0 < u) :
    u * deriv deBruijn1951G1 (u - 1) = deBruijn1951G1 u - deBruijn1951G1 (u - 1) := by
  rw [(deBruijn1951G1_hasDerivAt (by linarith : -1 < u - 1)).deriv]
  exact deBruijn1951Adjoint_mass_balance hu

end

end Erdos1212Kernel
end
