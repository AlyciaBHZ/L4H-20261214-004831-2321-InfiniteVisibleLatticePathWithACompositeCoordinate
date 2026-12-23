import Erdos1212Kernel.Part047
import Erdos1212Kernel.Part048
import Erdos1212Kernel.Part049

/- Erdos1212Kernel.DeBruijnF1Entire -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral

def deBruijnF1ComplexDerivative (u : Complex) : Complex :=
  (1 / (2 * (Real.pi : Complex) * Complex.I)) *
    (-(∫ x in Set.Ioi (0 : Real), -((x : Complex) - (Real.pi : Complex) * Complex.I) *
        deBruijnF1Integrand u ((x : Complex) - (Real.pi : Complex) * Complex.I)) +
      (∫ t in (-Real.pi)..Real.pi,
        (-((t : Complex) * Complex.I) * deBruijnF1Integrand u ((t : Complex) * Complex.I)) * Complex.I) +
      (∫ x in Set.Ioi (0 : Real), -((x : Complex) + (Real.pi : Complex) * Complex.I) *
        deBruijnF1Integrand u ((x : Complex) + (Real.pi : Complex) * Complex.I)))

/-- The source F1 is complex differentiable at every complex parameter,
with differentiation under the three literal contour integrals justified. -/
theorem deBruijnF1Complex_hasDerivAt (u : Complex) :
    HasDerivAt deBruijnF1Complex (deBruijnF1ComplexDerivative u) u := by
  have h := (((deBruijnF1LowerIntegral_hasDerivAt u).neg.add (deBruijnF1VerticalIntegral_hasDerivAt u)).add
    (deBruijnF1UpperIntegral_hasDerivAt u)).const_mul (1 / (2 * (Real.pi : Complex) * Complex.I))
  exact h

theorem deBruijnF1Complex_differentiable : Differentiable Complex deBruijnF1Complex :=
  fun u => (deBruijnF1Complex_hasDerivAt u).differentiableAt

theorem deBruijnF1Complex_continuous : Continuous deBruijnF1Complex :=
  deBruijnF1Complex_differentiable.continuous

theorem deBruijnF1_hasDerivAt (u : Real) :
    HasDerivAt deBruijnF1 (deBruijnF1ComplexDerivative (u : Complex)).re u :=
  (deBruijnF1Complex_hasDerivAt (u : Complex)).real_of_complex

theorem deBruijnF1_continuous : Continuous deBruijnF1 :=
  continuous_iff_continuousAt.mpr (fun u => (deBruijnF1_hasDerivAt u).continuousAt)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.DeBruijnF1Convolution -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem deBruijnF1ContourIntegral_shift_average (u : Complex) :
    (∫ t in (0 : Real)..1, deBruijnF1ContourIntegral (u - (t : Complex))) =
      -(∫ x in Set.Ioi (0 : Real), deBruijnF1ShiftAverage u ((x : Complex) - (Real.pi : Complex) * Complex.I)) +
      (∫ x in (-Real.pi)..Real.pi, deBruijnF1ShiftAverage u ((x : Complex) * Complex.I) * Complex.I) +
      (∫ x in Set.Ioi (0 : Real), deBruijnF1ShiftAverage u ((x : Complex) + (Real.pi : Complex) * Complex.I)) := by
  have hcL : Continuous deBruijnF1LowerIntegral :=
    continuous_iff_continuousAt.mpr (fun v => (deBruijnF1LowerIntegral_hasDerivAt v).continuousAt)
  have hcV : Continuous deBruijnF1VerticalIntegral :=
    continuous_iff_continuousAt.mpr (fun v => (deBruijnF1VerticalIntegral_hasDerivAt v).continuousAt)
  have hcU : Continuous deBruijnF1UpperIntegral :=
    continuous_iff_continuousAt.mpr (fun v => (deBruijnF1UpperIntegral_hasDerivAt v).continuousAt)
  have hs : Continuous (fun t : Real => u - (t : Complex)) := continuous_const.sub Complex.continuous_ofReal
  have hL : IntervalIntegrable (fun t : Real => deBruijnF1LowerIntegral (u - (t : Complex))) volume 0 1 :=
    (hcL.comp hs).intervalIntegrable 0 1
  have hV : IntervalIntegrable (fun t : Real => deBruijnF1VerticalIntegral (u - (t : Complex))) volume 0 1 :=
    (hcV.comp hs).intervalIntegrable 0 1
  have hU : IntervalIntegrable (fun t : Real => deBruijnF1UpperIntegral (u - (t : Complex))) volume 0 1 :=
    (hcU.comp hs).intervalIntegrable 0 1
  have hnegL : IntervalIntegrable (fun t : Real => -deBruijnF1LowerIntegral (u - (t : Complex))) volume 0 1 := hL.neg
  have hLV : IntervalIntegrable (fun t : Real => -deBruijnF1LowerIntegral (u - (t : Complex)) +
      deBruijnF1VerticalIntegral (u - (t : Complex))) volume 0 1 := hnegL.add hV
  unfold deBruijnF1ContourIntegral
  rw [intervalIntegral.integral_add hLV hU, intervalIntegral.integral_add hnegL hV, intervalIntegral.integral_neg,
    deBruijnF1LowerIntegral_shift_average, deBruijnF1VerticalIntegral_shift_average, deBruijnF1UpperIntegral_shift_average]

theorem deBruijnF1ContourIntegral_convolution (u : Complex) :
    u * deBruijnF1ContourIntegral u = ∫ t in (0 : Real)..1, deBruijnF1ContourIntegral (u - (t : Complex)) :=
  (deBruijnF1ContourIntegral_balance u).trans (deBruijnF1ContourIntegral_shift_average u).symm

/-- The original convolution equation (2.2), now proved for the actual
contour formula (2.4), including its normalization. -/
theorem deBruijnF1Complex_convolution (u : Complex) :
    u * deBruijnF1Complex u = ∫ t in (0 : Real)..1, deBruijnF1Complex (u - (t : Complex)) := by
  calc
    _ = (1 / (2 * (Real.pi : Complex) * Complex.I)) * (u * deBruijnF1ContourIntegral u) := by
      unfold deBruijnF1Complex
      ring
    _ = (1 / (2 * (Real.pi : Complex) * Complex.I)) *
        (∫ t in (0 : Real)..1, deBruijnF1ContourIntegral (u - (t : Complex))) := by rw [deBruijnF1ContourIntegral_convolution]
    _ = ∫ t in (0 : Real)..1, (1 / (2 * (Real.pi : Complex) * Complex.I)) * deBruijnF1ContourIntegral (u - (t : Complex)) := by
      rw [intervalIntegral.integral_const_mul]
    _ = _ := rfl

/-- The real source equation consumes the proved real/complex contour
identity, rather than assuming the imaginary part disappears. -/
theorem deBruijnF1_convolution (u : Real) :
    u * deBruijnF1 u = ∫ t in (0 : Real)..1, deBruijnF1 (u - t) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, deBruijnF1_ofReal, ← intervalIntegral.integral_ofReal, deBruijnF1Complex_convolution]
  apply intervalIntegral.integral_congr
  intro t _ht
  dsimp only
  rw [← Complex.ofReal_sub, deBruijnF1_ofReal]

end

end Erdos1212Kernel
end
