import Erdos1212Kernel.Part011
import Erdos1212Kernel.Part033
import Erdos1212Kernel.Part045
import Erdos1212Kernel.Part054
import Erdos1212Kernel.Part056
import Erdos1212Kernel.Part057

/- Erdos1212Kernel.DeBruijnDickmanPhaseTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnNegativeExpQuot_abs_le_one {t : Real} (ht : 0 < t) :
    |deBruijnNegativeExpQuot t| ≤ 1 := by
  unfold deBruijnNegativeExpQuot
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ ht]
    have h := Real.add_one_le_exp (-t)
    linarith
  · rw [div_le_iff₀ ht]
    have h := Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)
    linarith

theorem deBruijnNegativeExpQuot_measurable : Measurable deBruijnNegativeExpQuot :=
  ((Real.measurable_exp.comp measurable_id.neg).sub_const 1).div measurable_id

theorem deBruijnNegativeExpQuot_intervalIntegrable {x : Real} (hx : 0 < x) :
    IntervalIntegrable deBruijnNegativeExpQuot volume 0 x := by
  have hi : IntervalIntegrable (fun _t : Real => (1 : Real)) volume 0 x := _root_.intervalIntegrable_const
  apply hi.mono_fun' deBruijnNegativeExpQuot_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le hx.le] at ht
  simpa only [Real.norm_eq_abs] using deBruijnNegativeExpQuot_abs_le_one ht.1

/-- Exact integration-by-parts transport to the previously checked 1950
normalization kernel. No identification by matching asymptotics is used. -/
theorem deBruijnPhi_eq_negative_integral {x : Real} (hx : 0 < x) :
    deBruijnPhi x = ∫ t in (0 : Real)..x, deBruijnNegativeExpQuot t := by
  have hc : ContinuousOn deBruijnPhi (Set.Icc (0 : Real) x) := by
    intro t ht
    rcases ht.1.eq_or_lt with heq | hpos
    · subst t
      exact deBruijnPhi_continuousWithinAt_zero.mono (fun _ hu => hu.1)
    · exact (deBruijnPhi_hasDerivAt hpos).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hc
    (f' := deBruijnNegativeExpQuot) (fun t ht => deBruijnPhi_hasDerivAt ht.1)
    (deBruijnNegativeExpQuot_intervalIntegrable hx)
  have hz : deBruijnPhi 0 = 0 := by simp [deBruijnPhi]
  rw [hz, sub_zero] at h
  exact h.symm

theorem deBruijn1951ExpIntegral_neg {x : Real} (hx : 0 < x) :
    deBruijn1951ExpIntegral (-x) = deBruijnPhi x := by
  calc
    deBruijn1951ExpIntegral (-x) = -(∫ t in (-x)..(0 : Real), (Real.exp t - 1) / t) := by
      exact intervalIntegral.integral_symm (f := fun t : Real => (Real.exp t - 1) / t) (-x) 0
    _ = -(∫ t in (0 : Real)..x, (Real.exp (-t) - 1) / (-t)) := by
      have h := intervalIntegral.integral_comp_neg (fun t : Real => (Real.exp t - 1) / t) (a := 0) (b := x)
      simpa only [neg_zero] using congrArg (fun z : Real => -z) h.symm
    _ = ∫ t in (0 : Real)..x, deBruijnNegativeExpQuot t := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _ht
      simp only [deBruijnNegativeExpQuot, div_neg, neg_neg]
    _ = deBruijnPhi x := (deBruijnPhi_eq_negative_integral hx).symm

theorem deBruijn1951Phi_eq_inv_primitive {x : Real} (hx : 0 < x) :
    deBruijn1951Phi x = (deBruijnAdjointPrimitive x)⁻¹ := by
  rw [deBruijn1951Phi, deBruijn1951ExpIntegral_neg hx]
  simp only [deBruijnAdjointPrimitive, Real.exp_neg, mul_inv_rev, mul_comm]

/-- The exact normalization limit used immediately after (2.16). -/
theorem tendsto_deBruijn1951Phi : Tendsto deBruijn1951Phi atTop (nhds (Real.exp Real.eulerMascheroniConstant)) := by
  have h := tendsto_deBruijnAdjointPrimitive.inv₀ (Real.exp_pos (-Real.eulerMascheroniConstant)).ne'
  simp only [Real.exp_neg, inv_inv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
  exact (deBruijn1951Phi_eq_inv_primitive hx).symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnDickmanBoundaryKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn1951Phi_pos {x : Real} (hx : 0 < x) : 0 < deBruijn1951Phi x := by
  unfold deBruijn1951Phi
  exact mul_pos (inv_pos.mpr hx) (Real.exp_pos _)

theorem deBruijn1951Phi_hasDerivAt {x : Real} (hx : 0 < x) :
    HasDerivAt deBruijn1951Phi
      (-Real.exp (-x + deBruijnPhi x) / deBruijnAdjointPrimitive x ^ 2) x := by
  have hp : 0 < deBruijnAdjointPrimitive x := by
    unfold deBruijnAdjointPrimitive
    exact mul_pos hx (Real.exp_pos _)
  have h := (deBruijnAdjointPrimitive_hasDerivAt hx).inv hp.ne'
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact deBruijn1951Phi_eq_inv_primitive hy

theorem deBruijn1951Phi_continuousOn : ContinuousOn deBruijn1951Phi (Set.Ioi (0 : Real)) := by
  intro x hx
  exact (deBruijn1951Phi_hasDerivAt hx).continuousAt.continuousWithinAt

theorem deBruijn1951Phi_antitoneOn : AntitoneOn deBruijn1951Phi (Set.Ici (1 : Real)) := by
  intro x hx y hy hxy
  have hxPos : 0 < x := by linarith [hx.out]
  have hyPos : 0 < y := by linarith [hy.out]
  rw [deBruijn1951Phi_eq_inv_primitive hxPos, deBruijn1951Phi_eq_inv_primitive hyPos]
  have hprim := deBruijnAdjointPrimitive_monotoneOn hxPos.le hyPos.le hxy
  have hxPrim : 0 < deBruijnAdjointPrimitive x := by
    unfold deBruijnAdjointPrimitive
    exact mul_pos hxPos (Real.exp_pos _)
  exact inv_anti₀ hxPrim hprim

theorem deBruijn1951Phi_bounds {x : Real} (hx : 1 ≤ x) :
    Real.exp Real.eulerMascheroniConstant ≤ deBruijn1951Phi x ∧ deBruijn1951Phi x ≤ deBruijn1951Phi 1 := by
  constructor
  · apply le_of_tendsto tendsto_deBruijn1951Phi
    filter_upwards [eventually_ge_atTop x] with y hy
    exact deBruijn1951Phi_antitoneOn hx (hx.trans hy) hy
  · exact deBruijn1951Phi_antitoneOn (show (1 : Real) ∈ Set.Ici 1 by simp) hx hx

theorem deBruijn1951BoundaryKernel_continuousOn (a : Real) :
    ContinuousOn (deBruijn1951BoundaryKernel a) (Set.Ioi (0 : Real)) := by
  have hexp : Continuous (fun x : Real => Real.exp (-a * x)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact hexp.continuousOn.mul deBruijn1951Phi_continuousOn

theorem deBruijn1951BoundaryKernel_integrable {a : Real} (ha : 0 < a) :
    IntegrableOn (deBruijn1951BoundaryKernel a) (Set.Ioi (1 : Real)) := by
  have hbase := (exp_neg_integrableOn_Ioi (1 : Real) ha).const_mul (deBruijn1951Phi 1)
  apply hbase.mono'
  · apply ((deBruijn1951BoundaryKernel_continuousOn a).mono _).aestronglyMeasurable measurableSet_Ioi
    intro x hx
    change (0 : Real) < x
    linarith [hx.out]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxOne : 1 ≤ x := (show 1 < x from hx).le
    have hp := deBruijn1951Phi_pos (x := x) (by linarith)
    unfold deBruijn1951BoundaryKernel
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp.le)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (deBruijn1951Phi_bounds hxOne).2 (Real.exp_pos (-a * x)).le

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnAdjointCutoffTails -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn1951BoundaryKernel_integrable_cut {a δ : Real} (ha : 0 < a) (hδ : 0 < δ) :
    IntegrableOn (deBruijn1951BoundaryKernel a) (Set.Ioi δ) := by
  by_cases hOne : 1 ≤ δ
  · exact (deBruijn1951BoundaryKernel_integrable ha).mono_set (Set.Ioi_subset_Ioi hOne)
  · have hδOne : δ ≤ 1 := (lt_of_not_ge hOne).le
    have hc : ContinuousOn (deBruijn1951BoundaryKernel a) (Set.Icc δ 1) := by
      apply (deBruijn1951BoundaryKernel_continuousOn a).mono
      intro x hx
      exact hδ.trans_le hx.1
    have hfinite : IntervalIntegrable (deBruijn1951BoundaryKernel a) volume δ 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa only [Set.uIcc_of_le hδOne] using hc
    have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hδOne).mp hfinite
    have hUnion := hIoc.union (deBruijn1951BoundaryKernel_integrable ha)
    simpa only [Set.Ioc_union_Ioi_eq_Ioi hδOne] using hUnion

theorem deBruijn1951AdjointDensity_integrable_negative {u δ : Real} (hu : -1 < u) (hδ : 0 < δ) :
    IntegrableOn (deBruijn1951AdjointDensity u) (Set.Iic (-δ)) := by
  apply ((Measure.measurePreserving_neg (volume : Measure Real)).integrableOn_comp_preimage
    (Homeomorph.neg Real).measurableEmbedding).mp
  have hpre : (fun x : Real => -x) ⁻¹' Set.Iic (-δ) = Set.Ici δ := by ext x; simp
  rw [hpre]
  change IntegrableOn (fun x : Real => deBruijn1951AdjointDensity u (-x)) (Set.Ici δ)
  have hfun : (fun x : Real => deBruijn1951AdjointDensity u (-x)) =
      (fun x : Real => -deBruijn1951BoundaryKernel (u + 1) x) := by
    funext x
    exact deBruijn1951AdjointDensity_neg u x
  rw [hfun]
  exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (deBruijn1951BoundaryKernel_integrable_cut (by linarith : 0 < u + 1) hδ).neg

theorem deBruijn1951AdjointDensity_negative_integral (u δ : Real) :
    (∫ z in Set.Iic (-δ), deBruijn1951AdjointDensity u z) =
      -(∫ z in Set.Ioi δ, deBruijn1951BoundaryKernel (u + 1) z) := by
  rw [← integral_comp_neg_Ioi δ (deBruijn1951AdjointDensity u)]
  have hfun : (fun z : Real => deBruijn1951AdjointDensity u (-z)) =
      (fun z : Real => -deBruijn1951BoundaryKernel (u + 1) z) := by
    funext z
    exact deBruijn1951AdjointDensity_neg u z
  rw [hfun, MeasureTheory.integral_neg]

def deBruijn1951PVCutoff (u δ : Real) : Real :=
  (∫ z in Set.Iic (-δ), Real.exp (u * z - deBruijn1951ExpIntegral z) * (Real.exp z / z)) +
    ∫ z in Set.Ioi δ, Real.exp (u * z - deBruijn1951ExpIntegral z) * (Real.exp z / z)

theorem deBruijn1951PVCutoff_eq_density (u δ : Real) :
    deBruijn1951PVCutoff u δ =
      (∫ z in Set.Iic (-δ), deBruijn1951AdjointDensity u z) +
        ∫ z in Set.Ioi δ, deBruijn1951AdjointDensity u z := by
  simp only [deBruijn1951PVCutoff, deBruijn1951AdjointDensity_source]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnAdjointPrincipalValue -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijn1951PositiveTail (u : Real) : Real := ∫ z in Set.Ioi (1 : Real), deBruijn1951AdjointDensity u z

def deBruijn1951NegativeTail (u : Real) : Real := ∫ z in Set.Ioi (1 : Real), deBruijn1951BoundaryKernel (u + 1) z

/-- The explicit regularization used to prove existence of the source
principal value. It is not identified with G1 until that limit is proved. -/
def deBruijn1951RegularizedAdjoint (u : Real) : Real :=
  deBruijn1951NearIntegral u + deBruijn1951PositiveTail u - deBruijn1951NegativeTail u

theorem deBruijn1951PVCutoff_decomposition {u δ : Real} (hu : -1 < u) (hδ : 0 < δ) (hδOne : δ ≤ 1) :
    deBruijn1951PVCutoff u δ = (∫ z in δ..1, deBruijn1951SymmetricDensity u z) +
      deBruijn1951PositiveTail u - deBruijn1951NegativeTail u := by
  have hpδ := deBruijn1951AdjointDensity_integrable_positive u hδ
  have hp1 := deBruijn1951AdjointDensity_integrable_positive u (show (0 : Real) < 1 by norm_num)
  have hnδ := deBruijn1951BoundaryKernel_integrable_cut (show 0 < u + 1 by linarith) hδ
  have hn1 := deBruijn1951BoundaryKernel_integrable (show 0 < u + 1 by linarith)
  have hsp := intervalIntegral.integral_interval_add_Ioi hpδ hp1
  have hsn := intervalIntegral.integral_interval_add_Ioi hnδ hn1
  have hpInt : IntervalIntegrable (deBruijn1951AdjointDensity u) volume δ 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδOne).mpr (hpδ.mono_set Set.Ioc_subset_Ioi_self)
  have hnInt : IntervalIntegrable (deBruijn1951BoundaryKernel (u + 1)) volume δ 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδOne).mpr (hnδ.mono_set Set.Ioc_subset_Ioi_self)
  have hr : (∫ z in δ..1, deBruijn1951SymmetricDensity u z) =
      (∫ z in δ..1, deBruijn1951AdjointDensity u z) - ∫ z in δ..1, deBruijn1951BoundaryKernel (u + 1) z := by
    calc
      _ = ∫ z in δ..1, deBruijn1951AdjointDensity u z - deBruijn1951BoundaryKernel (u + 1) z := by
        apply intervalIntegral.integral_congr
        intro z _hz
        exact deBruijn1951SymmetricDensity_eq u z
      _ = _ := intervalIntegral.integral_sub hpInt hnInt
  rw [deBruijn1951PVCutoff_eq_density]
  unfold deBruijn1951PositiveTail deBruijn1951NegativeTail
  rw [deBruijn1951AdjointDensity_negative_integral, ← hsp, ← hsn, hr]
  ring

theorem tendsto_deBruijn1951SymmetricTruncation (u : Real) :
    Tendsto (fun δ : Real => ∫ z in δ..1, deBruijn1951SymmetricDensity u z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (deBruijn1951NearIntegral u)) := by
  have hp := intervalIntegral.continuousOn_primitive_interval'
    (deBruijn1951SymmetricDensity_intervalIntegrable u) (a := (1 : Real)) (by norm_num)
  have hc : ContinuousOn (fun δ : Real => ∫ z in δ..1, deBruijn1951SymmetricDensity u z)
      (Set.Icc (0 : Real) 1) := by
    have hn := hp.neg
    rw [Set.uIcc_of_le (show (0 : Real) ≤ 1 by norm_num)] at hn
    apply hn.congr
    intro δ _hδ
    exact intervalIntegral.integral_symm 1 δ
  have hw : ContinuousWithinAt (fun δ : Real => ∫ z in δ..1, deBruijn1951SymmetricDensity u z)
      (Set.Ioc (0 : Real) 1) 0 :=
    (hc 0 (by norm_num)).mono (fun _ hx => ⟨hx.1.le, hx.2⟩)
  have hsets : Set.Ioc (0 : Real) 1 =ᶠ[nhds 0] Set.Ioi 0 := by
    filter_upwards [Iic_mem_nhds (show (0 : Real) < 1 by norm_num)] with x hx
    apply propext
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, hx⟩
  exact (hw.congr_set hsets).tendsto

/-- De Bruijn 1951 (2.9), with the literal symmetric exclusion of zero.
Both improper cutoff integrals are separately integrable on this domain. -/
theorem deBruijn1951_principalValue_regularized {u : Real} (hu : -1 < u) :
    Tendsto (deBruijn1951PVCutoff u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deBruijn1951RegularizedAdjoint u)) := by
  have h := ((tendsto_deBruijn1951SymmetricTruncation u).add_const (deBruijn1951PositiveTail u)).sub_const
    (deBruijn1951NegativeTail u)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (show (0 : Real) < 1 by norm_num))] with δ hδ hδOne
  exact (deBruijn1951PVCutoff_decomposition hu hδ hδOne).symm

/-- The source's literal principal value. The next theorem supplies its
existence and exact value on `u>-1`. -/
def deBruijn1951G1 (u : Real) : Real := limUnder (nhdsWithin 0 (Set.Ioi 0)) (deBruijn1951PVCutoff u)

theorem deBruijn1951G1_eq_regularized {u : Real} (hu : -1 < u) :
    deBruijn1951G1 u = deBruijn1951RegularizedAdjoint u := by
  have h := deBruijn1951_principalValue_regularized hu
  have hl : Tendsto (deBruijn1951PVCutoff u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deBruijn1951G1 u)) :=
    tendsto_nhds_limUnder ⟨_, h⟩
  exact tendsto_nhds_unique hl h

theorem deBruijn1951_principalValue {u : Real} (hu : -1 < u) :
    Tendsto (deBruijn1951PVCutoff u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deBruijn1951G1 u)) := by
  rw [deBruijn1951G1_eq_regularized hu]
  exact deBruijn1951_principalValue_regularized hu

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1LaplaceDensity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

def deBruijnG1LaplaceDensity (u b x : Real) : Real :=
  Real.exp (-deBruijnRealSaddlePhase u x) * Real.exp (b * x) / x

/-- Exact transport of the two source cases b=1 and b=0, without changing
the saddle parameter u or losing the pole factor 1/x. -/
theorem deBruijnG1LaplaceDensity_source (u b x : Real) :
    deBruijn1951AdjointDensity (u - 1 + b) x = deBruijnG1LaplaceDensity u b x := by
  unfold deBruijn1951AdjointDensity deBruijn1951AdjointNumerator deBruijnG1LaplaceDensity deBruijnRealSaddlePhase
  rw [← Real.exp_add]
  congr 2
  ring

theorem deBruijnG1LaplaceDensity_pos (u b : Real) {x : Real} (hx : 0 < x) :
    0 < deBruijnG1LaplaceDensity u b x := by
  unfold deBruijnG1LaplaceDensity
  exact div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hx

theorem deBruijnG1LaplaceDensity_integrable (u b : Real) {a : Real} (ha : 0 < a) :
    IntegrableOn (deBruijnG1LaplaceDensity u b) (Set.Ioi a) := by
  have h := deBruijn1951AdjointDensity_integrable_positive (u - 1 + b) ha
  apply h.congr_fun _ measurableSet_Ioi
  intro x _hx
  exact deBruijnG1LaplaceDensity_source u b x

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1Normalization -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnG1Normalizer (u b : Real) : Real :=
  deBruijnSaddleHeight u * deBruijnSaddle u * Real.sqrt (deBruijnSaddleCurvature u) * Real.exp (-b * deBruijnSaddle u)

theorem deBruijnG1Normalizer_pos {u : Real} (hu : 1 < u) (b : Real) : 0 < deBruijnG1Normalizer u b := by
  have hH := deBruijnSaddleHeight_pos u
  have hξ := deBruijnSaddle_pos hu
  have hC := deBruijnSaddleCurvature_pos u
  unfold deBruijnG1Normalizer
  positivity

theorem deBruijnG1LaplaceDensity_normalized (u b x : Real) :
    (deBruijnSaddleHeight u * deBruijnSaddle u * Real.exp (-b * deBruijnSaddle u)) * deBruijnG1LaplaceDensity u b x =
      Real.exp (-(deBruijnRealSaddlePhase u x - deBruijnRealSaddlePhase u (deBruijnSaddle u))) *
        Real.exp (b * (x - deBruijnSaddle u)) * deBruijnSaddle u / x := by
  have he : deBruijnSaddleHeight u * Real.exp (-b * deBruijnSaddle u) * Real.exp (-deBruijnRealSaddlePhase u x) * Real.exp (b * x) =
      Real.exp (-(deBruijnRealSaddlePhase u x - deBruijnRealSaddlePhase u (deBruijnSaddle u))) * Real.exp (b * (x - deBruijnSaddle u)) := by
    rw [deBruijnSaddleHeight_eq_phase]
    simp only [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (deBruijnSaddleHeight u * Real.exp (-b * deBruijnSaddle u) * Real.exp (-deBruijnRealSaddlePhase u x) * Real.exp (b * x)) *
        deBruijnSaddle u / x := by unfold deBruijnG1LaplaceDensity; ring
    _ = _ := by rw [he]

theorem deBruijnG1Normalizer_upper {u b : Real} (hu : 1 < u) (hb : 0 ≤ b) :
    deBruijnG1Normalizer u b ≤ 2 * u ^ 2 * deBruijnSaddleHeight u := by
  have hH := deBruijnSaddleHeight_pos u
  have hξ := deBruijnSaddle_pos hu
  have hs := Real.sqrt_nonneg (deBruijnSaddleCurvature u)
  have he : Real.exp (-b * deBruijnSaddle u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hξ.le)
  have hprod : deBruijnSaddle u * Real.sqrt (deBruijnSaddleCurvature u) ≤ 2 * u ^ 2 := by
    have h := mul_le_mul (deBruijnSaddle_le_two_mul hu) (deBruijnSaddle_sqrt_le_parameter hu) hs (show 0 ≤ 2 * u by linarith)
    nlinarith
  calc
    _ = (deBruijnSaddleHeight u * (deBruijnSaddle u * Real.sqrt (deBruijnSaddleCurvature u))) * Real.exp (-b * deBruijnSaddle u) := by
      unfold deBruijnG1Normalizer
      ring
    _ ≤ deBruijnSaddleHeight u * (deBruijnSaddle u * Real.sqrt (deBruijnSaddleCurvature u)) :=
      mul_le_of_le_one_right (mul_nonneg hH.le (mul_nonneg hξ.le hs)) he
    _ ≤ deBruijnSaddleHeight u * (2 * u ^ 2) := mul_le_mul_of_nonneg_left hprod hH.le
    _ = _ := by ring

def deBruijnG1RegularPart (u b : Real) : Real :=
  deBruijn1951NearIntegral (u - 1 + b) - deBruijn1951NegativeTail (u - 1 + b)

theorem deBruijnG1_laplace_decomposition {u b : Real} (hu : 1 < u) (hb : 0 ≤ b) :
    deBruijn1951G1 (u - 1 + b) = (∫ x in Set.Ioi (1 : Real), deBruijnG1LaplaceDensity u b x) + deBruijnG1RegularPart u b := by
  rw [deBruijn1951G1_eq_regularized (by linarith : -1 < u - 1 + b)]
  have hi : deBruijn1951PositiveTail (u - 1 + b) = ∫ x in Set.Ioi (1 : Real), deBruijnG1LaplaceDensity u b x := by
    unfold deBruijn1951PositiveTail
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _hx
    exact deBruijnG1LaplaceDensity_source u b x
  unfold deBruijn1951RegularizedAdjoint deBruijnG1RegularPart
  rw [hi]
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnG1CentralTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijn_integral_translate_Ioi (f : Real → Real) (a c : Real) :
    (∫ x in Set.Ioi a, f (c + x)) = ∫ y in Set.Ioi (c + a), f y := by
  have hm : MeasurableEmbedding (fun x : Real => c + x) := (Homeomorph.addLeft c).isClosedEmbedding.measurableEmbedding
  have h := hm.setIntegral_map (μ := volume) f (Set.Ioi (c + a))
  rw [map_add_left_eq_self] at h
  have hp : (fun x : Real => c + x) ⁻¹' Set.Ioi (c + a) = Set.Ioi a := by ext x; simp
  rw [hp] at h
  exact h.symm

theorem deBruijn_integral_saddle_rescale (f : Real → Real) (ξ : Real) {s : Real} (hs : 0 < s) :
    (∫ v in Set.Ioi (-s), f (ξ + v / s)) = s * ∫ x in Set.Ioi (ξ - 1), f x := by
  have h := integral_comp_mul_left_Ioi (fun x : Real => f (ξ + x)) (-s) (inv_pos.mpr hs)
  have he : s⁻¹ * (-s) = (-1 : Real) := by field_simp
  rw [he, inv_inv, smul_eq_mul, deBruijn_integral_translate_Ioi] at h
  simpa only [div_eq_inv_mul, sub_eq_add_neg] using h

theorem deBruijnG1ScaledKernel_density_identity (u b v : Real) :
    deBruijnG1ScaledKernel u b v = (deBruijnSaddleHeight u * deBruijnSaddle u * Real.exp (-b * deBruijnSaddle u)) *
      deBruijnG1LaplaceDensity u b (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)) := by
  have h := deBruijnG1LaplaceDensity_normalized u b (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u))
  rw [show deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u) - deBruijnSaddle u =
    v / Real.sqrt (deBruijnSaddleCurvature u) by ring] at h
  exact h.symm

theorem deBruijnG1CentralDensity_integral_rescale (u b : Real) :
    (∫ v : Real, deBruijnG1CentralDensity u b v) = deBruijnG1Normalizer u b *
      ∫ x in Set.Ioi (deBruijnSaddle u - 1), deBruijnG1LaplaceDensity u b x := by
  unfold deBruijnG1CentralDensity
  rw [MeasureTheory.integral_indicator measurableSet_Ioi]
  calc
    _ = ∫ v in Set.Ioi (-Real.sqrt (deBruijnSaddleCurvature u)),
        (deBruijnSaddleHeight u * deBruijnSaddle u * Real.exp (-b * deBruijnSaddle u)) *
          deBruijnG1LaplaceDensity u b (deBruijnSaddle u + v / Real.sqrt (deBruijnSaddleCurvature u)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _hv
      exact deBruijnG1ScaledKernel_density_identity u b v
    _ = (deBruijnSaddleHeight u * deBruijnSaddle u * Real.exp (-b * deBruijnSaddle u)) *
        (Real.sqrt (deBruijnSaddleCurvature u) * ∫ x in Set.Ioi (deBruijnSaddle u - 1), deBruijnG1LaplaceDensity u b x) := by
      rw [MeasureTheory.integral_const_mul, deBruijn_integral_saddle_rescale _ _ (Real.sqrt_pos.mpr (deBruijnSaddleCurvature_pos u))]
    _ = _ := by unfold deBruijnG1Normalizer; ring

theorem tendsto_deBruijnG1_central_integral {b : Real} (hb : b ∈ Set.Icc (0 : Real) 1) :
    Tendsto (fun u : Real => deBruijnG1Normalizer u b *
      ∫ x in Set.Ioi (deBruijnSaddle u - 1), deBruijnG1LaplaceDensity u b x) atTop (nhds (Real.sqrt (2 * Real.pi))) := by
  apply (tendsto_deBruijnG1CentralDensity_integral hb).congr'
  filter_upwards with u
  exact deBruijnG1CentralDensity_integral_rescale u b

end

end Erdos1212Kernel
end
