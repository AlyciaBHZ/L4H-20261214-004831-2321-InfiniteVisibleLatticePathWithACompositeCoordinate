import Erdos1212Kernel.Part045
import Erdos1212Kernel.Part051
import Erdos1212Kernel.Part053
import Erdos1212Kernel.Part058
import Erdos1212Kernel.Part059
import Erdos1212Kernel.Part062

/- Erdos1212Kernel.DeBruijnF1AdjointPairing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnF1G1Integrand (u : Real) : Real := deBruijnF1 u * deBruijn1951G1 u

def deBruijnF1G1Primitive (u : Real) : Real := ∫ x in (0 : Real)..u, deBruijnF1G1Integrand x

def deBruijnF1G1Pairing (a : Real) : Real :=
  (∫ u in (a - 1)..a, deBruijnF1 u * deBruijn1951G1 u) - a * deBruijnF1 a * deBruijn1951G1 (a - 1)

theorem deBruijnF1G1Integrand_continuousOn : ContinuousOn deBruijnF1G1Integrand (Set.Ioi (-1 : Real)) :=
  deBruijnF1_continuous.continuousOn.mul deBruijn1951G1_continuousOn

theorem deBruijnF1G1Integrand_intervalIntegrable {a b : Real} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable deBruijnF1G1Integrand volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact deBruijnF1G1Integrand_continuousOn.mono (fun x hx => (lt_min ha hb).trans_le hx.1)

theorem deBruijnF1G1Primitive_hasDerivAt {u : Real} (hu : -1 < u) :
    HasDerivAt deBruijnF1G1Primitive (deBruijnF1G1Integrand u) u :=
  intervalIntegral.integral_hasDerivAt_right (deBruijnF1G1Integrand_intervalIntegrable (by norm_num) hu)
    (deBruijnF1G1Integrand_continuousOn.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (deBruijnF1G1Integrand_continuousOn.continuousAt (Ioi_mem_nhds hu))

theorem deBruijnF1G1Pairing_eq_primitive {a : Real} (ha : 0 < a) :
    deBruijnF1G1Pairing a = deBruijnF1G1Primitive a - deBruijnF1G1Primitive (a - 1) -
      a * deBruijnF1 a * deBruijn1951G1 (a - 1) := by
  have hw := intervalIntegral.integral_interval_sub_left
    (deBruijnF1G1Integrand_intervalIntegrable (a := (0 : Real)) (by norm_num) (by linarith : -1 < a))
    (deBruijnF1G1Integrand_intervalIntegrable (a := (0 : Real)) (by norm_num) (by linarith : -1 < a - 1))
  change deBruijnF1G1Primitive a - deBruijnF1G1Primitive (a - 1) =
    ∫ u in (a - 1)..a, deBruijnF1G1Integrand u at hw
  rw [hw]
  rfl

theorem deBruijnF1G1Pairing_hasDerivAt {a : Real} (ha : 0 < a) : HasDerivAt deBruijnF1G1Pairing 0 a := by
  have hshift : HasDerivAt (fun x : Real => x - 1) 1 a := (hasDerivAt_id a).sub_const 1
  have hp := deBruijnF1G1Primitive_hasDerivAt (by linarith : -1 < a)
  have hn := (deBruijnF1G1Primitive_hasDerivAt (by linarith : -1 < a - 1)).comp a hshift
  have hF := deBruijnF1_hasDerivAt a
  have hG := (deBruijn1951G1_hasDerivAt (by linarith : -1 < a - 1)).comp a hshift
  have hraw := (hp.sub hn).sub (((hasDerivAt_id a).mul hF).mul hG)
  have hmodel : HasDerivAt (fun x : Real => deBruijnF1G1Primitive x - deBruijnF1G1Primitive (x - 1) -
      x * deBruijnF1 x * deBruijn1951G1 (x - 1)) 0 a := by
    apply hraw.congr_deriv
    simp only [Function.comp_apply, Pi.mul_apply, id_eq, one_mul, mul_one]
    have hd := deBruijnF1_delay_equation a
    rw [hF.deriv] at hd
    rw [hd]
    unfold deBruijnF1G1Integrand
    have hb := congrArg (fun y : Real => deBruijnF1 a * y) (deBruijn1951Adjoint_mass_balance ha)

    nlinarith
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with x hx
  exact deBruijnF1G1Pairing_eq_primitive hx

/-- Constancy of the original pairing for the actual F1 and G1. Its
value is not yet identified with 1; that requires the source saddle estimates. -/
theorem deBruijnF1G1Pairing_constant {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    deBruijnF1G1Pairing a = deBruijnF1G1Pairing b := by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
  · intro x hx
    exact (deBruijnF1G1Pairing_hasDerivAt hx).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (deBruijnF1G1Pairing_hasDerivAt hx).deriv
  · exact ha
  · exact hb

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnUnitWindowLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

/-- A genuine unit-window integral limit, retaining the moving endpoints. -/
theorem deBruijn_unit_window_integral_limit {f : Real → Real} {L : Real}
    (hf : Tendsto f atTop (nhds L))
    (hi : ∀ᶠ a : Real in atTop, IntervalIntegrable f volume (a - 1) a) :
    Tendsto (fun a : Real => ∫ x in (a - 1)..a, f x) atTop (nhds L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp hf (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hi
  refine ⟨max (A + 1) B, fun a ha => ?_⟩
  have haA : A + 1 ≤ a := (le_max_left _ _).trans ha
  have haB : B ≤ a := (le_max_right _ _).trans ha
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := a - 1) (b := a) (C := ε / 2)
    (f := fun x : Real => f x - L) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith : a - 1 ≤ a)] at hx
      have hxA : A ≤ x := by linarith [hx.1]
      simpa only [Real.norm_eq_abs, Real.dist_eq] using (hA x hxA).le)
  rw [intervalIntegral.integral_sub (hB a haB) _root_.intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, show a - (a - 1) = 1 by ring, one_mul, abs_one, mul_one] at hn
  rw [Real.norm_eq_abs] at hn
  rw [Real.dist_eq]
  exact hn.trans_lt (by linarith)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1AdjointNormalization -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

theorem tendsto_deBruijnF1G1_window :
    Tendsto (fun a : Real => ∫ u in (a - 1)..a, deBruijnF1 u * deBruijn1951G1 u) atTop (nhds 1) := by
  apply deBruijn_unit_window_integral_limit tendsto_deBruijnF1G1_product
  filter_upwards [eventually_gt_atTop (0 : Real)] with a ha
  exact deBruijnF1G1Integrand_intervalIntegrable (by linarith : -1 < a - 1) (by linarith : -1 < a)

theorem tendsto_deBruijnF1G1Pairing : Tendsto deBruijnF1G1Pairing atTop (nhds 1) := by
  simpa only [sub_zero] using! tendsto_deBruijnF1G1_window.sub tendsto_deBruijnF1G1_shifted_product

/-- The source value (2.14) for the actual contour and principal-value
solutions, obtained from the proved saddle estimates and conserved pairing. -/
theorem deBruijnF1G1Pairing_normalization {a : Real} (ha : 0 < a) : deBruijnF1G1Pairing a = 1 := by
  have hconst : Tendsto deBruijnF1G1Pairing atTop (nhds (deBruijnF1G1Pairing a)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : Real)] with t ht
    exact (deBruijnF1G1Pairing_constant ht ha).symm
  exact tendsto_nhds_unique hconst tendsto_deBruijnF1G1Pairing

theorem deBruijn1951_F1_G1_pairing {a : Real} (ha : 0 < a) :
    (∫ u in (a - 1)..a, deBruijnF1 u * deBruijn1951G1 u) - a * deBruijnF1 a * deBruijn1951G1 (a - 1) = 1 :=
  deBruijnF1G1Pairing_normalization ha

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnRhoAdjointRegularity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnRho_hasDerivAt_except_one {s : Real} (hs : 0 < s) (hsOne : s ≠ 1) :
    HasDerivAt deBruijnRho (-deBruijnRho (s - 1) / s) s := by
  rcases lt_or_gt_of_ne hsOne with hlow | hhigh
  · rw [deBruijnRho_eq_zero (by linarith : s - 1 < 0), neg_zero, zero_div]
    apply (hasDerivAt_const s (1 : Real)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs hlow] with t ht
    exact deBruijnRho_initial ⟨ht.1.le, ht.2.le⟩
  · have h := iwaniecDickman_hasDerivAt hhigh
    rw [← deBruijnRho_eq_dickman (by linarith : 0 ≤ s - 1)] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact deBruijnRho_eq_dickman ht.le

def deBruijnRhoG1Integrand (s : Real) : Real := deBruijnRho s * deBruijn1951G1 s

theorem deBruijnRhoG1Integrand_intervalIntegrable {a b : Real} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable deBruijnRhoG1Integrand volume a b := by
  apply (deBruijnRho_intervalIntegrable a b).mul_continuousOn
  apply deBruijn1951G1_continuousOn.mono
  intro x hx
  exact (lt_min ha hb).trans_le hx.1

theorem deBruijnRhoG1Integrand_eq_zero {s : Real} (hs : s < 0) : deBruijnRhoG1Integrand s = 0 := by
  rw [deBruijnRhoG1Integrand, deBruijnRho_eq_zero hs, zero_mul]

theorem deBruijnRhoG1Integrand_continuousAt {s : Real} (hs : -1 < s) (hsZero : s ≠ 0) :
    ContinuousAt deBruijnRhoG1Integrand s := by
  rcases lt_or_gt_of_ne hsZero with hneg | hpos
  · apply (continuousAt_const (y := (0 : Real))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hneg] with t ht
    exact deBruijnRhoG1Integrand_eq_zero ht
  · exact (deBruijnRho_continuousOn_positive.continuousAt (Ioi_mem_nhds hpos)).mul
      (deBruijn1951G1_hasDerivAt hs).continuousAt

def deBruijnRhoG1Primitive (s : Real) : Real := ∫ x in (0 : Real)..s, deBruijnRhoG1Integrand x

/-- Local integrability, not continuity of the zero extension at zero,
provides the primitive's continuity across that endpoint. -/
theorem deBruijnRhoG1Primitive_continuousAt {s : Real} (hs : -1 < s) :
    ContinuousAt deBruijnRhoG1Primitive s := by
  let l : Real := (min 0 s - 1) / 2
  let r : Real := max 0 s + 1
  have hm : -1 < min (0 : Real) s := lt_min (by norm_num) hs
  have hl : -1 < l := by dsimp [l]; linarith
  have hlm : l < min (0 : Real) s := by dsimp [l]; linarith
  have hl0 : l < 0 := hlm.trans_le (min_le_left _ _)
  have hls : l < s := hlm.trans_le (min_le_right _ _)
  have hr0 : 0 < r := by dsimp [r]; linarith [le_max_left (0 : Real) s]
  have hsr : s < r := by dsimp [r]; linarith [le_max_right (0 : Real) s]
  have hlr : l ≤ r := le_of_lt (hl0.trans hr0)
  have h0mem : (0 : Real) ∈ Set.uIcc l r := by
    rw [Set.uIcc_of_le hlr]
    exact ⟨hl0.le, hr0.le⟩
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (deBruijnRhoG1Integrand_intervalIntegrable hl (by linarith : -1 < r)) h0mem
  rw [Set.uIcc_of_le hlr] at hc
  exact hc.continuousAt (Icc_mem_nhds hls hsr)

theorem deBruijnRhoG1Primitive_hasDerivAt {s : Real} (hs : -1 < s) (hsZero : s ≠ 0) :
    HasDerivAt deBruijnRhoG1Primitive (deBruijnRhoG1Integrand s) s := by
  have hc := deBruijnRhoG1Integrand_continuousAt hs hsZero
  have hopen : IsOpen (Set.Ioi (-1 : Real) \ {(0 : Real)}) := isOpen_Ioi.inter isClosed_singleton.isOpen_compl
  have hmeas : StronglyMeasurableAtFilter deBruijnRhoG1Integrand (nhds s) volume :=
    ContinuousAt.stronglyMeasurableAtFilter hopen
      (fun x hx => deBruijnRhoG1Integrand_continuousAt hx.1 (by simpa only [Set.mem_singleton_iff] using hx.2))
      s ⟨hs, by simpa only [Set.mem_singleton_iff] using hsZero⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (deBruijnRhoG1Integrand_intervalIntegrable (by norm_num) hs)
    hmeas hc

theorem deBruijnRhoG1Primitive_sub {a : Real} (ha : 0 < a) :
    deBruijnRhoG1Primitive a - deBruijnRhoG1Primitive (a - 1) =
      ∫ u in (a - 1)..a, deBruijnRhoG1Integrand u := by
  exact intervalIntegral.integral_interval_sub_left
    (deBruijnRhoG1Integrand_intervalIntegrable (by norm_num) (by linarith : -1 < a))
    (deBruijnRhoG1Integrand_intervalIntegrable (by norm_num) (by linarith : -1 < a - 1))

theorem deBruijnRhoG1Primitive_nonpositive {s : Real} (hs : s ≤ 0) : deBruijnRhoG1Primitive s = 0 := by
  unfold deBruijnRhoG1Primitive
  apply intervalIntegral.integral_zero_ae
  filter_upwards [volume.ae_ne (0 : Real)] with x hx hmem
  rw [Set.uIoc_of_ge hs] at hmem
  exact deBruijnRhoG1Integrand_eq_zero (lt_of_le_of_ne hmem.2 hx)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnRhoAdjointPairing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The displayed pairing (2.8) for the source zero-extended rho and the
actual principal-value G1. -/
def deBruijnRhoG1Pairing (a : Real) : Real :=
  (∫ u in (a - 1)..a, deBruijnRho u * deBruijn1951G1 u) - a * deBruijnRho a * deBruijn1951G1 (a - 1)

theorem deBruijnRhoG1Pairing_eq_primitive {a : Real} (ha : 0 < a) :
    deBruijnRhoG1Pairing a = deBruijnRhoG1Primitive a - deBruijnRhoG1Primitive (a - 1) -
      a * deBruijnRho a * deBruijn1951G1 (a - 1) := by
  rw [deBruijnRhoG1Primitive_sub ha]
  rfl

theorem deBruijnRhoG1Pairing_continuousAt {a : Real} (ha : 0 < a) :
    ContinuousAt deBruijnRhoG1Pairing a := by
  have hp := deBruijnRhoG1Primitive_continuousAt (by linarith : -1 < a)
  have hshift : ContinuousAt (fun x : Real => x - 1) a := continuousAt_id.sub continuousAt_const
  have hn : ContinuousAt (fun x : Real => deBruijnRhoG1Primitive (x - 1)) a :=
    (deBruijnRhoG1Primitive_continuousAt (by linarith : -1 < a - 1)).comp (f := fun x : Real => x - 1) (x := a) hshift
  have hr := deBruijnRho_continuousOn_positive.continuousAt (Ioi_mem_nhds ha)
  have hg : ContinuousAt (fun x : Real => deBruijn1951G1 (x - 1)) a :=
    (deBruijn1951G1_hasDerivAt (by linarith : -1 < a - 1)).continuousAt.comp (f := fun x : Real => x - 1) (x := a) hshift
  have hc := (hp.sub hn).sub ((continuousAt_id.mul hr).mul hg)
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with x hx
  exact deBruijnRhoG1Pairing_eq_primitive hx

theorem deBruijnRhoG1Pairing_hasDerivAt_except_one {a : Real} (ha : 0 < a) (haOne : a ≠ 1) :
    HasDerivAt deBruijnRhoG1Pairing 0 a := by
  have hshift : HasDerivAt (fun x : Real => x - 1) 1 a := (hasDerivAt_id a).sub_const 1
  have hp := deBruijnRhoG1Primitive_hasDerivAt (by linarith : -1 < a) ha.ne'
  have hn := (deBruijnRhoG1Primitive_hasDerivAt (by linarith : -1 < a - 1) (sub_ne_zero.mpr haOne)).comp a hshift
  have hr := deBruijnRho_hasDerivAt_except_one ha haOne
  have hg := (deBruijn1951G1_hasDerivAt (by linarith : -1 < a - 1)).comp a hshift
  have hraw := (hp.sub hn).sub (((hasDerivAt_id a).mul hr).mul hg)
  have hmodel : HasDerivAt (fun x : Real => deBruijnRhoG1Primitive x - deBruijnRhoG1Primitive (x - 1) -
      x * deBruijnRho x * deBruijn1951G1 (x - 1)) 0 a := by
    apply hraw.congr_deriv
    simp only [Function.comp_apply, Pi.mul_apply, id_eq, mul_one, one_mul]
    have hcancel : a * (-deBruijnRho (a - 1) / a) = -deBruijnRho (a - 1) := by field_simp
    rw [hcancel]
    unfold deBruijnRhoG1Integrand
    have hbalance := congrArg (fun y : Real => deBruijnRho a * y) (deBruijn1951Adjoint_mass_balance ha)

    nlinarith [hbalance]
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with x hx
  exact deBruijnRhoG1Pairing_eq_primitive hx

theorem deBruijnRhoG1Pairing_eq_low {a b : Real} (ha : a ∈ Set.Ioo (0 : Real) 1) (hb : b ∈ Set.Ioo (0 : Real) 1) :
    deBruijnRhoG1Pairing a = deBruijnRhoG1Pairing b := by
  apply isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
  · intro x hx
    exact (deBruijnRhoG1Pairing_hasDerivAt_except_one hx.1 hx.2.ne).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (deBruijnRhoG1Pairing_hasDerivAt_except_one hx.1 hx.2.ne).deriv
  · exact ha
  · exact hb

theorem deBruijnRhoG1Pairing_eq_high {a b : Real} (ha : 1 < a) (hb : 1 < b) :
    deBruijnRhoG1Pairing a = deBruijnRhoG1Pairing b := by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
  · intro x hx
    exact (deBruijnRhoG1Pairing_hasDerivAt_except_one (by linarith [hx.out]) hx.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    exact (deBruijnRhoG1Pairing_hasDerivAt_except_one (by linarith [hx.out]) hx.ne').deriv
  · exact ha
  · exact hb

/-- Constancy across the rho corner at one is proved by continuity;
rho is not incorrectly declared differentiable at that point. -/
theorem deBruijnRhoG1Pairing_eq_one {a : Real} (ha : 0 < a) :
    deBruijnRhoG1Pairing a = deBruijnRhoG1Pairing 1 := by
  have hc := deBruijnRhoG1Pairing_continuousAt (a := (1 : Real)) (by norm_num)
  rcases lt_trichotomy a 1 with hlow | rfl | hhigh
  · have hlim : Tendsto deBruijnRhoG1Pairing (nhdsWithin 1 (Set.Iio 1)) (nhds (deBruijnRhoG1Pairing 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hconst : Tendsto deBruijnRhoG1Pairing (nhdsWithin 1 (Set.Iio 1)) (nhds (deBruijnRhoG1Pairing a)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (show (0 : Real) < 1 by norm_num))] with t ht ht0
      exact (deBruijnRhoG1Pairing_eq_low ⟨ht0, ht⟩ ⟨ha, hlow⟩).symm
    exact tendsto_nhds_unique hconst hlim
  · rfl
  · have hlim : Tendsto deBruijnRhoG1Pairing (nhdsWithin 1 (Set.Ioi 1)) (nhds (deBruijnRhoG1Pairing 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have hconst : Tendsto deBruijnRhoG1Pairing (nhdsWithin 1 (Set.Ioi 1)) (nhds (deBruijnRhoG1Pairing a)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (deBruijnRhoG1Pairing_eq_high ht hhigh).symm
    exact tendsto_nhds_unique hconst hlim

theorem deBruijnRhoG1Pairing_constant {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    deBruijnRhoG1Pairing a = deBruijnRhoG1Pairing b :=
  (deBruijnRhoG1Pairing_eq_one ha).trans (deBruijnRhoG1Pairing_eq_one hb).symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnAdjointUniformBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijn1951GaussianMass : Real := ∫ z in Set.Ioi (1 : Real), Real.exp (-(1 / 8 : Real) * z ^ 2)

theorem deBruijn1951GaussianMass_nonneg : 0 ≤ deBruijn1951GaussianMass := by
  exact integral_nonneg (fun _z => (Real.exp_pos _).le)

theorem deBruijn1951PositiveTail_nonneg (u : Real) : 0 ≤ deBruijn1951PositiveTail u := by
  unfold deBruijn1951PositiveTail
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact div_nonneg (show 0 ≤ deBruijn1951AdjointNumerator u z from (Real.exp_pos _).le)
    (show 0 ≤ z by linarith [hz.out])

theorem deBruijn1951PositiveTail_bound {u M : Real} (hM : |u + 1| ≤ M) :
    deBruijn1951PositiveTail u ≤ Real.exp (2 * M ^ 2) * deBruijn1951GaussianMass := by
  have hgauss : IntegrableOn (fun z : Real => Real.exp (-(1 / 8 : Real) * z ^ 2)) (Set.Ioi (1 : Real)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : Real) < 1 / 8)).integrableOn
  have hmajor : IntegrableOn (fun z : Real => Real.exp (2 * M ^ 2) * Real.exp (-(1 / 8 : Real) * z ^ 2))
      (Set.Ioi (1 : Real)) := hgauss.const_mul _
  have hi := setIntegral_mono_on
    (deBruijn1951AdjointDensity_integrable_positive u (show (0 : Real) < 1 by norm_num)) hmajor measurableSet_Ioi
    (show ∀ z ∈ Set.Ioi (1 : Real), deBruijn1951AdjointDensity u z ≤
      Real.exp (2 * M ^ 2) * Real.exp (-(1 / 8 : Real) * z ^ 2) from by
      intro z hz
      have hzOne : 1 ≤ z := (show 1 < z from hz).le
      have hp : 0 ≤ deBruijn1951AdjointNumerator u z := (Real.exp_pos _).le
      exact (div_le_self hp hzOne).trans (deBruijn1951AdjointNumerator_gaussian_bound (by linarith) hM))
  rw [MeasureTheory.integral_const_mul] at hi
  exact hi

def deBruijn1951RegularPartBound : Real :=
  deBruijn1951NearBound 1 + Real.exp (2 * (1 : Real) ^ 2) * deBruijn1951GaussianMass

theorem deBruijn1951RegularPartBound_nonneg : 0 ≤ deBruijn1951RegularPartBound := by
  have hg := deBruijn1951GaussianMass_nonneg
  unfold deBruijn1951RegularPartBound deBruijn1951NearBound
  positivity

theorem deBruijn1951RegularPart_bound {a : Real} (ha : a ∈ Set.Ioc (0 : Real) 1) :
    |deBruijn1951NearIntegral (a - 1) + deBruijn1951PositiveTail (a - 1)| ≤ deBruijn1951RegularPartBound := by
  have hM : |a - 1 + 1| ≤ (1 : Real) := by rw [sub_add_cancel, abs_of_pos ha.1]; exact ha.2
  have hn := deBruijn1951NearIntegral_abs_le hM
  have hp := deBruijn1951PositiveTail_bound hM
  have hpAbs : |deBruijn1951PositiveTail (a - 1)| ≤
      Real.exp (2 * (1 : Real) ^ 2) * deBruijn1951GaussianMass := by
    rw [abs_of_nonneg (deBruijn1951PositiveTail_nonneg _)]
    exact hp
  exact (abs_add_le _ _).trans (add_le_add hn hpAbs)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnDickmanAbelianLimit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The limit of the exact right-hand side of de Bruijn 1951 (2.15).
The principal-value-to-tail reduction for G1 is a separate obligation. -/
theorem tendsto_deBruijn1951BoundaryAverage :
    Tendsto deBruijn1951BoundaryAverage (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp Real.eulerMascheroniConstant)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have hc : Continuous (fun a : Real => Real.exp Real.eulerMascheroniConstant * Real.exp (-a)) :=
      continuous_const.mul (Real.continuous_exp.comp continuous_neg)
    have h0 : ContinuousWithinAt (fun a : Real => Real.exp Real.eulerMascheroniConstant * Real.exp (-a))
        (Set.Ioi 0) 0 := hc.continuousAt.continuousWithinAt
    have hl : Tendsto (fun a : Real => Real.exp Real.eulerMascheroniConstant * Real.exp (-a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp Real.eulerMascheroniConstant)) := by simpa using h0.tendsto
    have he := hl.eventually (Ioi_mem_nhds hb)
    filter_upwards [self_mem_nhdsWithin, he] with a ha he
    have haPos : 0 < a := ha
    have he' : b < Real.exp Real.eulerMascheroniConstant * Real.exp (-a) := he
    exact he'.trans_le (deBruijn1951BoundaryAverage_lower haPos)
  · intro b hb
    have he := tendsto_deBruijn1951Phi.eventually (Iio_mem_nhds hb)
    obtain ⟨R, hR, hPhi⟩ := ((eventually_ge_atTop (1 : Real)).and he).exists
    have hPhi' : deBruijn1951Phi R < b := hPhi
    let upper := fun a : Real => a * (deBruijn1951Phi 1 * (R - 1)) + deBruijn1951Phi R * Real.exp (-a * R)
    have hc : Continuous upper :=
      (continuous_id.mul continuous_const).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)))
    have h0 : ContinuousWithinAt upper (Set.Ioi 0) 0 := hc.continuousAt.continuousWithinAt
    have hl : Tendsto upper (nhdsWithin 0 (Set.Ioi 0)) (nhds (deBruijn1951Phi R)) := by
      simpa only [upper, zero_mul, neg_zero, Real.exp_zero, mul_one, zero_add] using h0.tendsto
    have heU := hl.eventually (Iio_mem_nhds hPhi')
    filter_upwards [self_mem_nhdsWithin, heU] with a ha heU
    have haPos : 0 < a := ha
    have heU' : upper a < b := heU
    exact (deBruijn1951BoundaryAverage_upper haPos hR).trans_lt heU'

theorem deBruijn1951_abelian_normalization :
    Tendsto (fun a : Real => a * ∫ z in Set.Ioi (1 : Real),
      Real.exp (-a * z) * (z⁻¹ * Real.exp (-(∫ t in (0 : Real)..(-z), (Real.exp t - 1) / t))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp Real.eulerMascheroniConstant)) := by
  exact tendsto_deBruijn1951BoundaryAverage

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnAdjointBoundaryNormalization -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem tendsto_deBruijn1951_scaled_regular_part :
    Tendsto (fun a : Real => a * (deBruijn1951NearIntegral (a - 1) + deBruijn1951PositiveTail (a - 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  apply squeeze_zero_norm' (a := fun a : Real => a * deBruijn1951RegularPartBound)
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (show (0 : Real) < 1 by norm_num))] with a ha hOne
    have haPos : 0 < a := ha
    have h := deBruijn1951RegularPart_bound (a := a) ⟨haPos, hOne⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos haPos]
    exact mul_le_mul_of_nonneg_left h haPos.le
  · have h0 : Tendsto (fun a : Real => a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := continuousWithinAt_id.tendsto
    simpa only [zero_mul] using h0.mul_const deBruijn1951RegularPartBound

theorem deBruijn1951_G1_boundary_identity {a : Real} (ha : 0 < a) :
    -a * deBruijn1951G1 (a - 1) = deBruijn1951BoundaryAverage a -
      a * (deBruijn1951NearIntegral (a - 1) + deBruijn1951PositiveTail (a - 1)) := by
  rw [deBruijn1951G1_eq_regularized (by linarith : -1 < a - 1)]
  unfold deBruijn1951RegularizedAdjoint deBruijn1951NegativeTail deBruijn1951BoundaryAverage
  rw [sub_add_cancel]
  ring

/-- The complete boundary limit in (2.15), now for G1 defined by the
proved principal value rather than only for its negative tail. -/
theorem deBruijn1951_G1_boundary_normalization :
    Tendsto (fun a : Real => -a * deBruijn1951G1 (a - 1)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp Real.eulerMascheroniConstant)) := by
  have h := tendsto_deBruijn1951BoundaryAverage.sub tendsto_deBruijn1951_scaled_regular_part
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (deBruijn1951_G1_boundary_identity ha).symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnRhoAdjointNormalization -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnRhoG1Pairing_initial {a : Real} (ha : a ∈ Set.Ioc (0 : Real) 1) :
    deBruijnRhoG1Pairing a = deBruijnRhoG1Primitive a - a * deBruijn1951G1 (a - 1) := by
  rw [deBruijnRhoG1Pairing_eq_primitive ha.1,
    deBruijnRhoG1Primitive_nonpositive (by linarith [ha.2] : a - 1 ≤ 0),
    deBruijnRho_initial ⟨ha.1.le, ha.2⟩]
  ring

theorem tendsto_deBruijnRhoG1Pairing_boundary :
    Tendsto deBruijnRhoG1Pairing (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp Real.eulerMascheroniConstant)) := by
  have hP : Tendsto deBruijnRhoG1Primitive (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (deBruijnRhoG1Primitive_continuousAt (s := (0 : Real)) (by norm_num)).tendsto
    rw [deBruijnRhoG1Primitive_nonpositive (by norm_num : (0 : Real) ≤ 0)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h := hP.add deBruijn1951_G1_boundary_normalization
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (show (0 : Real) < 1 by norm_num))] with a ha hOne
  rw [deBruijnRhoG1Pairing_initial ⟨ha, hOne⟩]
  ring

/-- The source normalization `(rho,G1)=exp(gamma)` for every positive
pairing parameter, consuming both actual solution producers. -/
theorem deBruijnRhoG1Pairing_normalization {a : Real} (ha : 0 < a) :
    deBruijnRhoG1Pairing a = Real.exp Real.eulerMascheroniConstant := by
  have hconst : Tendsto deBruijnRhoG1Pairing (nhdsWithin 0 (Set.Ioi 0)) (nhds (deBruijnRhoG1Pairing a)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (deBruijnRhoG1Pairing_constant ht ha).symm
  exact tendsto_nhds_unique hconst tendsto_deBruijnRhoG1Pairing_boundary

theorem deBruijn1951_rho_G1_pairing {a : Real} (ha : 0 < a) :
    (∫ u in (a - 1)..a, deBruijnRho u * deBruijn1951G1 u) - a * deBruijnRho a * deBruijn1951G1 (a - 1) =
      Real.exp Real.eulerMascheroniConstant :=
  deBruijnRhoG1Pairing_normalization ha

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnComparisonErrorPairing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def deBruijnComparisonErrorPairing (C a : Real) : Real :=
  (∫ u in (a - 1)..a, deBruijnComparisonError C u * deBruijn1951G1 u) -
    a * deBruijnComparisonError C a * deBruijn1951G1 (a - 1)

theorem deBruijnComparisonErrorG1_identity (C : Real) :
    (fun u : Real => deBruijnComparisonError C u * deBruijn1951G1 u) =
      (fun u : Real => deBruijnF1G1Integrand u - C * deBruijnRhoG1Integrand u) := by
  funext u
  unfold deBruijnComparisonError deBruijnF1G1Integrand deBruijnRhoG1Integrand
  ring

theorem deBruijnComparisonErrorG1_intervalIntegrable (C : Real) {a b : Real} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun u : Real => deBruijnComparisonError C u * deBruijn1951G1 u) volume a b := by
  rw [deBruijnComparisonErrorG1_identity]
  exact (deBruijnF1G1Integrand_intervalIntegrable ha hb).sub ((deBruijnRhoG1Integrand_intervalIntegrable ha hb).const_mul C)

theorem deBruijnComparisonErrorPairing_linear (C : Real) {a : Real} (ha : 0 < a) :
    deBruijnComparisonErrorPairing C a = deBruijnF1G1Pairing a - C * deBruijnRhoG1Pairing a := by
  unfold deBruijnComparisonErrorPairing
  rw [deBruijnComparisonErrorG1_identity,
    intervalIntegral.integral_sub (deBruijnF1G1Integrand_intervalIntegrable (by linarith : -1 < a - 1) (by linarith : -1 < a))
      ((deBruijnRhoG1Integrand_intervalIntegrable (by linarith : -1 < a - 1) (by linarith : -1 < a)).const_mul C),
    intervalIntegral.integral_const_mul]
  unfold deBruijnComparisonError deBruijnF1G1Pairing deBruijnRhoG1Pairing deBruijnF1G1Integrand deBruijnRhoG1Integrand
  ring

theorem tendsto_deBruijnComparisonErrorPairing {C : Real} (hC : 0 < C)
    (hInv : Tendsto (fun u : Real => deBruijnRho u / deBruijnF1 u) atTop (nhds (1 / C))) :
    Tendsto (deBruijnComparisonErrorPairing C) atTop (nhds 0) := by
  have hi : ∀ᶠ a : Real in atTop,
      IntervalIntegrable (fun u : Real => deBruijnComparisonError C u * deBruijn1951G1 u) volume (a - 1) a := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with a ha
    exact deBruijnComparisonErrorG1_intervalIntegrable C (by linarith : -1 < a - 1) (by linarith : -1 < a)
  have hw := deBruijn_unit_window_integral_limit (deBruijnComparisonError_product_limit hC hInv) hi
  simpa only [sub_zero] using! hw.sub (deBruijnComparisonError_shifted_product_limit hC hInv)

theorem deBruijnComparisonErrorPairing_zero {C : Real} (hC : 0 < C)
    (hInv : Tendsto (fun u : Real => deBruijnRho u / deBruijnF1 u) atTop (nhds (1 / C))) {a : Real} (ha : 0 < a) :
    deBruijnComparisonErrorPairing C a = 0 := by
  have hconst : Tendsto (deBruijnComparisonErrorPairing C) atTop (nhds (deBruijnComparisonErrorPairing C a)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : Real)] with t ht
    rw [deBruijnComparisonErrorPairing_linear C ht, deBruijnComparisonErrorPairing_linear C ha,
      deBruijnF1G1Pairing_constant ht ha, deBruijnRhoG1Pairing_constant ht ha]
  exact tendsto_nhds_unique hconst (tendsto_deBruijnComparisonErrorPairing hC hInv)

theorem deBruijnComparisonConstant_eq {C : Real} (hC : 0 < C)
    (hInv : Tendsto (fun u : Real => deBruijnRho u / deBruijnF1 u) atTop (nhds (1 / C))) :
    C = Real.exp (-Real.eulerMascheroniConstant) := by
  have hzero := deBruijnComparisonErrorPairing_zero hC hInv (a := 1) (by norm_num)
  rw [deBruijnComparisonErrorPairing_linear C (by norm_num : (0 : Real) < 1),
    deBruijnF1G1Pairing_normalization (by norm_num : (0 : Real) < 1),
    deBruijnRhoG1Pairing_normalization (by norm_num : (0 : Real) < 1)] at hzero
  have hm : C * Real.exp Real.eulerMascheroniConstant = 1 := by linarith
  have hEq : C = 1 / Real.exp Real.eulerMascheroniConstant :=
    (eq_div_iff (Real.exp_pos _).ne').mpr hm
  simpa only [one_div, Real.exp_neg] using hEq

end

end Erdos1212Kernel
end
