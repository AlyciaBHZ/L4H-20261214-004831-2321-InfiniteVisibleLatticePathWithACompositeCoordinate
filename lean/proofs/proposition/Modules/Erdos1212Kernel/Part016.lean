import Erdos1212Kernel.Part015
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Order.Interval.Set.Infinite

/- Erdos1212Kernel.TaoZetaCanonicalAdjustment -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric ComplexConjugate


def taoShiftedCanonicalFactor (c : Complex) (R : Real) (ρ : Complex) :
    Complex → Complex :=
  fun z => Complex.canonicalFactor R (ρ - c) (z - c)

/-- The analytic numerator left after cancelling `(z-rho)` against the
pole of the shifted canonical factor. -/
def taoCanonicalAdjustment (c : Complex) (R : Real) (ρ : Complex) :
    Complex → Complex :=
  fun z => ((R : Complex) ^ 2 - conj (ρ - c) * (z - c)) / R

theorem sub_center_mem_ball_zero {c ρ : Complex} {R : Real}
    (hρ : ρ ∈ ball c R) : ρ - c ∈ ball 0 R := by
  rw [mem_ball, dist_zero_right]
  simpa only [Complex.dist_eq]
    using (show dist ρ c < R from mem_ball.mp hρ)

theorem sub_center_mem_closedBall_zero {c z : Complex} {R : Real}
    (hz : z ∈ closedBall c R) : z - c ∈ closedBall 0 R := by
  rw [mem_closedBall, dist_zero_right]
  simpa only [Complex.dist_eq]
    using (show dist z c ≤ R from mem_closedBall.mp hz)

theorem sub_center_mem_sphere_zero {c z : Complex} {R : Real}
    (hz : z ∈ sphere c R) : z - c ∈ sphere 0 R := by
  rw [mem_sphere, dist_zero_right]
  simpa only [Complex.dist_eq]
    using (show dist z c = R from mem_sphere.mp hz)

theorem taoCanonicalAdjustment_ne_zero {c ρ z : Complex} {R : Real}
    (hR : 0 < R) (hρ : ρ ∈ ball c R) (hz : z ∈ closedBall c R) :
    taoCanonicalAdjustment c R ρ z ≠ 0 := by
  let w := ρ - c
  let v := z - c
  have hw : ‖w‖ < R := by
    simpa only [w, mem_ball, dist_zero_right] using sub_center_mem_ball_zero hρ
  have hv : ‖v‖ ≤ R := by
    simpa only [v, mem_closedBall, dist_zero_right] using sub_center_mem_closedBall_zero hz
  have hprod : ‖conj w * v‖ < R * R := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg w)).trans_lt
      (mul_lt_mul_of_pos_right hw hR)
  have hnum : (R : Complex) ^ 2 - conj w * v ≠ 0 := by
    intro hzero
    have heq : (R : Complex) ^ 2 = conj w * v := sub_eq_zero.mp hzero
    have hnorm := congrArg norm heq
    have hRnorm : ‖(R : Complex) ^ 2‖ = R * R := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      ring
    rw [hRnorm] at hnorm
    linarith
  unfold taoCanonicalAdjustment
  dsimp only [w, v] at hnum
  exact div_ne_zero hnum (by exact_mod_cast hR.ne')

theorem taoCanonicalAdjustment_eq_mul_shiftedFactor {c ρ z : Complex} {R : Real}
    (hR : 0 < R) (hzρ : z ≠ ρ) :
    taoCanonicalAdjustment c R ρ z =
      (z - ρ) * taoShiftedCanonicalFactor c R ρ z := by
  unfold taoCanonicalAdjustment taoShiftedCanonicalFactor Complex.canonicalFactor
  have hdiff : (z - c) - (ρ - c) = z - ρ := by ring
  rw [hdiff]
  field_simp [hR.ne', sub_ne_zero.mpr hzρ]
  <;> ring

theorem norm_taoCanonicalAdjustment_on_sphere {c ρ z : Complex} {R : Real}
    (hR : 0 < R) (hρ : ρ ∈ ball c R) (hz : z ∈ sphere c R) :
    ‖taoCanonicalAdjustment c R ρ z‖ = ‖z - ρ‖ := by
  have hzρ : z ≠ ρ := by
    intro h
    subst z
    have := (mem_ball.mp hρ)
    have := (mem_sphere.mp hz)
    linarith
  rw [taoCanonicalAdjustment_eq_mul_shiftedFactor hR hzρ, norm_mul]
  unfold taoShiftedCanonicalFactor
  rw [
    Complex.norm_canonicalFactor_eval_circle_eq_one
      (sub_center_mem_ball_zero hρ) (sub_center_mem_sphere_zero hz), mul_one]

theorem taoCanonicalAdjustment_apply_center {c ρ : Complex} {R : Real}
    (hR : 0 < R) :
    taoCanonicalAdjustment c R ρ c = R := by
  unfold taoCanonicalAdjustment
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hR.ne']

theorem norm_taoCanonicalAdjustment_apply_center {c ρ : Complex} {R : Real}
    (hR : 0 < R) :
    ‖taoCanonicalAdjustment c R ρ c‖ = R := by
  rw [taoCanonicalAdjustment_apply_center hR, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaRadiusSelection -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


def taoZetaForbiddenRadii (c : Complex) (B : Real) : Finset Real :=
  (taoZetaZerosInClosedBall c B).image (fun ρ => dist ρ c)

/-- In every nonempty radius interval one can choose a circle containing
no canonical zeta zero. The proof excludes the finite image of the
actual compact zero set. -/
theorem exists_zetaZeroFreeSphereRadius (c : Complex) {A B : Real}
    (hAB : A < B) :
    ∃ R ∈ Set.Ioo A B,
      ∀ ρ : Complex, riemannZeta ρ = 0 → dist ρ c ≠ R := by
  obtain ⟨R, hRmem, hRforbid⟩ :=
    Set.Infinite.exists_notMem_finset (Set.Ioo_infinite hAB)
      (taoZetaForbiddenRadii c B)
  refine ⟨R, hRmem, fun ρ hρzero hdist => ?_⟩
  apply hRforbid
  unfold taoZetaForbiddenRadii
  rw [Finset.mem_image]
  refine ⟨ρ, ?_, hdist⟩
  rw [mem_taoZetaZerosInClosedBall]
  exact ⟨by rw [hdist]; exact hRmem.2.le, hρzero⟩

theorem zetaZero_closedBall_mem_ball_of_sphere_free
    {c ρ : Complex} {R : Real}
    (hSphere : ∀ z : Complex, riemannZeta z = 0 → dist z c ≠ R)
    (hρ : ρ ∈ taoZetaZerosInClosedBall c R) :
    ρ ∈ ball c R := by
  rw [mem_ball]
  have hz := mem_taoZetaZerosInClosedBall.mp hρ
  exact lt_of_le_of_ne hz.1 (hSphere ρ hz.2)

theorem taoZetaLocalDivisor_support_riemannZeta_eq_zero
    {c ρ : Complex} {R : Real}
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hρ : ρ ∈ (taoZetaLocalDivisor c R).support) :
    riemannZeta ρ = 0 := by
  have hρU := (taoZetaLocalDivisor c R).supportWithinDomain hρ
  by_contra hne
  have hDzero : taoZetaLocalDivisor c R ρ = 0 := by
    unfold taoZetaLocalDivisor
    rw [MeromorphicOn.divisor_apply
      (analyticOn_riemannZeta.mono hAvoid).meromorphicOn hρU,
      (analyticOn_riemannZeta ρ (hAvoid ρ hρU)).meromorphicOrderAt_eq,
      (analyticOn_riemannZeta ρ (hAvoid ρ hρU)).analyticOrderAt_eq_zero.mpr hne]
    simp
  exact hρ hDzero

theorem taoZetaZero_mem_localDivisor_support
    {c ρ : Complex} {R : Real}
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hρU : ρ ∈ closedBall c R) (hρzero : riemannZeta ρ = 0) :
    ρ ∈ (taoZetaLocalDivisor c R).support := by
  have hzetaAn : AnalyticOnNhd Complex riemannZeta (closedBall c R) :=
    analyticOn_riemannZeta.mono hAvoid
  have hzeroSet := hzetaAn.meromorphicNFOn.zero_set_eq_divisor_support
    (fun u => taoRiemannZeta_meromorphicOrderAt_ne_top (hAvoid u u.property))
  unfold taoZetaLocalDivisor
  have hmem : ρ ∈ Function.support
      (MeromorphicOn.divisor riemannZeta (closedBall c R)) := by
    rw [← hzeroSet]
    exact ⟨hρU, hρzero⟩
  exact hmem

theorem taoZetaLocalDivisor_support_mem_ball_of_sphere_free
    {c ρ : Complex} {R : Real}
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hSphere : ∀ z : Complex, riemannZeta z = 0 → dist z c ≠ R)
    (hρ : ρ ∈ (taoZetaLocalDivisor c R).support) :
    ρ ∈ ball c R := by
  have hρU := (taoZetaLocalDivisor c R).supportWithinDomain hρ
  have hρzero := taoZetaLocalDivisor_support_riemannZeta_eq_zero hAvoid hρ
  exact zetaZero_closedBall_mem_ball_of_sphere_free hSphere
    (mem_taoZetaZerosInClosedBall.mpr ⟨mem_closedBall.mp hρU, hρzero⟩)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaAdjustmentProduct -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


def taoZetaAdjustmentProduct (c : Complex) (R : Real) : Complex → Complex :=
  fun z => ∏ ρ ∈ (taoZetaLocalDivisor_support_finite c R).toFinset,
    (taoCanonicalAdjustment c R ρ z) ^ (taoZetaLocalDivisor c R ρ)

theorem taoZetaAdjustmentProduct_ne_zero
    {c z : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ w ∈ closedBall c R, w ≠ 1)
    (hSphere : ∀ w : Complex, riemannZeta w = 0 → dist w c ≠ R)
    (hz : z ∈ closedBall c R) :
    taoZetaAdjustmentProduct c R z ≠ 0 := by
  unfold taoZetaAdjustmentProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro ρ hρ
  have hρsupport : ρ ∈ (taoZetaLocalDivisor c R).support := by
    simpa only [Set.Finite.mem_toFinset] using hρ
  have hρball := taoZetaLocalDivisor_support_mem_ball_of_sphere_free hAvoid hSphere hρsupport
  exact zpow_ne_zero _ (taoCanonicalAdjustment_ne_zero hR hρball hz)

theorem taoZetaAdjustmentProduct_analyticOnNhd
    {c : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ w ∈ closedBall c R, w ≠ 1)
    (hSphere : ∀ w : Complex, riemannZeta w = 0 → dist w c ≠ R) :
    AnalyticOnNhd Complex (taoZetaAdjustmentProduct c R) (closedBall c R) := by
  intro z hz
  unfold taoZetaAdjustmentProduct
  apply Finset.analyticAt_fun_prod
  intro ρ hρ
  have hρsupport : ρ ∈ (taoZetaLocalDivisor c R).support := by
    simpa only [Set.Finite.mem_toFinset] using hρ
  have hρball := taoZetaLocalDivisor_support_mem_ball_of_sphere_free hAvoid hSphere hρsupport
  have hne := taoCanonicalAdjustment_ne_zero hR hρball hz
  have hadj : AnalyticAt Complex (taoCanonicalAdjustment c R ρ) z := by
    unfold taoCanonicalAdjustment
    fun_prop (disch := exact_mod_cast hR.ne')
  exact hadj.zpow hne

theorem norm_taoZetaAdjustmentProduct_on_sphere
    {c z : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ w ∈ closedBall c R, w ≠ 1)
    (hSphere : ∀ w : Complex, riemannZeta w = 0 → dist w c ≠ R)
    (hz : z ∈ sphere c R) :
    ‖taoZetaAdjustmentProduct c R z‖ =
      ‖taoZetaLocalFactorProduct c R z‖ := by
  let S := (taoZetaLocalDivisor_support_finite c R).toFinset
  have hfactor (ρ : Complex) (hρ : ρ ∈ S) :
      ‖(taoCanonicalAdjustment c R ρ z) ^ (taoZetaLocalDivisor c R ρ)‖ =
        ‖(z - ρ) ^ (taoZetaLocalDivisor c R ρ)‖ := by
    have hρsupport : ρ ∈ (taoZetaLocalDivisor c R).support := by
      simpa only [S, Set.Finite.mem_toFinset] using hρ
    have hρball := taoZetaLocalDivisor_support_mem_ball_of_sphere_free hAvoid hSphere hρsupport
    rw [Complex.norm_zpow, Complex.norm_zpow,
      norm_taoCanonicalAdjustment_on_sphere hR hρball hz]
  unfold taoZetaAdjustmentProduct
  rw [Complex.norm_prod]
  have hφeval := congrArg (fun f : Complex → Complex => f z)
    (taoZetaLocalFactorProduct_eq_finset_prod c R)
  simp only [Finset.prod_apply] at hφeval
  rw [hφeval, Complex.norm_prod]
  exact Finset.prod_congr rfl hfactor

theorem norm_taoZetaLocalFactorProduct_le_adjustmentProduct_center
    {c : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ w ∈ closedBall c R, w ≠ 1)
    (hSphere : ∀ w : Complex, riemannZeta w = 0 → dist w c ≠ R)
    (hcne : riemannZeta c ≠ 0) :
    ‖taoZetaLocalFactorProduct c R c‖ ≤ ‖taoZetaAdjustmentProduct c R c‖ := by
  let S := (taoZetaLocalDivisor_support_finite c R).toFinset
  have hDc := taoZetaLocalDivisor_center_eq_zero hR.le hAvoid hcne
  have hDnonneg := taoZetaLocalDivisor_nonneg hAvoid
  have hfactor (ρ : Complex) (hρ : ρ ∈ S) :
      ‖(c - ρ) ^ (taoZetaLocalDivisor c R ρ)‖ ≤
        ‖(taoCanonicalAdjustment c R ρ c) ^ (taoZetaLocalDivisor c R ρ)‖ := by
    have hρsupport : ρ ∈ (taoZetaLocalDivisor c R).support := by
      simpa only [S, Set.Finite.mem_toFinset] using hρ
    have hρball := taoZetaLocalDivisor_support_mem_ball_of_sphere_free hAvoid hSphere hρsupport
    have hρc : ρ ≠ c := by
      intro heq
      subst ρ
      exact hρsupport hDc
    have hbase : ‖c - ρ‖ ≤ R := by
      have := mem_ball.mp hρball
      rw [Complex.dist_eq] at this
      simpa only [norm_sub_rev] using this.le
    rw [Complex.norm_zpow, Complex.norm_zpow,
      norm_taoCanonicalAdjustment_apply_center hR]
    exact zpow_le_zpow_left₀ (hDnonneg ρ) (norm_nonneg _) hbase
  have hφeval := congrArg (fun f : Complex → Complex => f c)
    (taoZetaLocalFactorProduct_eq_finset_prod c R)
  simp only [Finset.prod_apply] at hφeval
  unfold taoZetaAdjustmentProduct
  rw [hφeval, Complex.norm_prod, Complex.norm_prod]
  exact Finset.prod_le_prod₀ (fun ρ hρ => norm_nonneg _)
    (fun ρ hρ => hfactor ρ hρ)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaAdjustmentLogDerivative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric
open ComplexConjugate


def taoZetaAdjustedKernel (c : Complex) (R : Real) (ρ : Complex) : Complex :=
  1 / (c - ρ) + conj (ρ - c) / (R : Complex) ^ 2

def taoZetaAdjustedReciprocalSum (c : Complex) (R : Real) : Complex :=
  ∑ ρ ∈ (taoZetaLocalDivisor_support_finite c R).toFinset,
    ((taoZetaLocalDivisor c R ρ : Int) : Complex) *
      taoZetaAdjustedKernel c R ρ

theorem logDeriv_taoCanonicalAdjustment_center
    {c ρ : Complex} {R : Real} (hR : 0 < R) :
    logDeriv (taoCanonicalAdjustment c R ρ) c =
      -conj (ρ - c) / (R : Complex) ^ 2 := by
  unfold logDeriv taoCanonicalAdjustment
  simp only [Pi.div_apply]
  rw [show ((R : Complex) ^ 2 - conj (ρ - c) * (c - c)) / R = R by
    simpa only [taoCanonicalAdjustment] using taoCanonicalAdjustment_apply_center
      (c := c) (ρ := ρ) hR]
  have hlin : HasDerivAt (fun z : Complex => conj (ρ - c) * (z - c))
      (conj (ρ - c)) c := by
    simpa using ((hasDerivAt_id c).sub_const c).const_mul (conj (ρ - c))
  have hnum := (hasDerivAt_const c ((R : Complex) ^ 2)).sub hlin
  have hdiv := hnum.div_const (R : Complex)
  have hderiv :
      deriv (fun z : Complex =>
        ((R : Complex) ^ 2 - conj (ρ - c) * (z - c)) / R) c =
        -conj (ρ - c) / R := by
    simpa using hdiv.deriv
  rw [hderiv]
  field_simp [hR.ne']

theorem logDeriv_taoZetaAdjustmentProduct_eq
    {c : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ w ∈ closedBall c R, w ≠ 1)
    (hSphere : ∀ w : Complex, riemannZeta w = 0 → dist w c ≠ R) :
    logDeriv (taoZetaAdjustmentProduct c R) c =
      ∑ ρ ∈ (taoZetaLocalDivisor_support_finite c R).toFinset,
        ((taoZetaLocalDivisor c R ρ : Int) : Complex) *
          (-conj (ρ - c) / (R : Complex) ^ 2) := by
  let D := taoZetaLocalDivisor c R
  let S := (taoZetaLocalDivisor_support_finite c R).toFinset
  have hcU : c ∈ closedBall c R := by simp [hR.le]
  have hfactor_ne (ρ : Complex) (hρ : ρ ∈ S) :
      (taoCanonicalAdjustment c R ρ c) ^ (D ρ) ≠ 0 := by
    have hρsupport : ρ ∈ (taoZetaLocalDivisor c R).support := by
      simpa only [S, Set.Finite.mem_toFinset] using hρ
    have hρball := taoZetaLocalDivisor_support_mem_ball_of_sphere_free
      hAvoid hSphere hρsupport
    exact zpow_ne_zero _ (taoCanonicalAdjustment_ne_zero hR hρball hcU)
  have hfactor_diff (ρ : Complex) (hρ : ρ ∈ S) :
      DifferentiableAt Complex
        (fun z => (taoCanonicalAdjustment c R ρ z) ^ (D ρ)) c := by
    have hρsupport : ρ ∈ (taoZetaLocalDivisor c R).support := by
      simpa only [S, Set.Finite.mem_toFinset] using hρ
    have hρball := taoZetaLocalDivisor_support_mem_ball_of_sphere_free
      hAvoid hSphere hρsupport
    have hne := taoCanonicalAdjustment_ne_zero hR hρball hcU
    have hadj : AnalyticAt Complex (taoCanonicalAdjustment c R ρ) c := by
      unfold taoCanonicalAdjustment
      fun_prop (disch := exact_mod_cast hR.ne')
    exact (hadj.zpow hne).differentiableAt
  unfold taoZetaAdjustmentProduct
  rw [show (fun z => ∏ ρ ∈ S, (taoCanonicalAdjustment c R ρ z) ^ (D ρ)) = (∏ ρ ∈ S, fun z : ℂ => (taoCanonicalAdjustment c R ρ z) ^ (D ρ)) by funext z; simp]
  rw [logDeriv_prod (s := S)
    (f := fun ρ z => (taoCanonicalAdjustment c R ρ z) ^ (D ρ))
    (fun ρ hρ => hfactor_ne ρ hρ) (fun ρ hρ => hfactor_diff ρ hρ)]
  change (∑ ρ ∈ S,
      logDeriv (fun z => (taoCanonicalAdjustment c R ρ z) ^ (D ρ)) c) = _
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [logDeriv_fun_zpow]
  · rw [logDeriv_taoCanonicalAdjustment_center hR]
  · unfold taoCanonicalAdjustment
    fun_prop (disch := exact_mod_cast hR.ne')

theorem taoZetaDivisorReciprocalSum_sub_adjustmentLogDeriv
    {c : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ w ∈ closedBall c R, w ≠ 1)
    (hSphere : ∀ w : Complex, riemannZeta w = 0 → dist w c ≠ R) :
    taoZetaDivisorReciprocalSum c R -
        logDeriv (taoZetaAdjustmentProduct c R) c =
      taoZetaAdjustedReciprocalSum c R := by
  rw [logDeriv_taoZetaAdjustmentProduct_eq hR hAvoid hSphere]
  unfold taoZetaDivisorReciprocalSum taoZetaAdjustedReciprocalSum
  unfold taoZetaAdjustedKernel
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ hρ
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaAdjustedResidual -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


theorem taoZetaLocalFactorProduct_analyticOnNhd
    {c : Complex} {R : Real}
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1) :
    AnalyticOnNhd Complex (taoZetaLocalFactorProduct c R) (closedBall c R) := by
  let D := taoZetaLocalDivisor c R
  let φ := taoZetaLocalFactorProduct c R
  have hzetaAn : AnalyticOnNhd Complex riemannZeta (closedBall c R) :=
    analyticOn_riemannZeta.mono hAvoid
  have hzetaNF := hzetaAn.meromorphicNFOn
  have hDnonneg : 0 ≤ D := by
    simpa only [D, taoZetaLocalDivisor] using
      hzetaNF.divisor_nonneg_iff_analyticOnNhd.mpr hzetaAn
  have hφNF : MeromorphicNFOn φ (closedBall c R) := by
    unfold φ taoZetaLocalFactorProduct
    exact Function.FactorizedRational.meromorphicNFOn D _
  apply hφNF.divisor_nonneg_iff_analyticOnNhd.mp
  rw [show MeromorphicOn.divisor φ (closedBall c R) = D by
    unfold φ taoZetaLocalFactorProduct
    exact Function.FactorizedRational.divisor
      (by simpa only [D] using taoZetaLocalDivisor_support_finite c R)]
  exact hDnonneg

/-- Canonically adjusted zero-free residual whose boundary norm is
exactly the boundary norm of zeta. -/
theorem exists_taoZetaAdjustedResidual
    {c : Complex} {R : Real} (hR : 0 < R)
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hSphere : ∀ z : Complex, riemannZeta z = 0 → dist z c ≠ R)
    (hcne : riemannZeta c ≠ 0) :
    ∃ G : Complex → Complex,
      AnalyticOnNhd Complex G (closedBall c R) ∧
      (∀ z ∈ closedBall c R, G z ≠ 0) ∧
      (∀ z ∈ sphere c R, ‖G z‖ = ‖riemannZeta z‖) ∧
      ‖riemannZeta c‖ ≤ ‖G c‖ ∧
      taoZetaLogDerivative c + taoZetaAdjustedReciprocalSum c R =
        -logDeriv G c := by
  obtain ⟨g, hg, hgn, hlocal, hdecomp⟩ :=
    exists_taoZetaLocalZeroFreeFactor_at_center hR hAvoid hcne
  let A := taoZetaAdjustmentProduct c R
  let φ := taoZetaLocalFactorProduct c R
  let G : Complex → Complex := fun z => g z * A z
  have hAAn := taoZetaAdjustmentProduct_analyticOnNhd hR hAvoid hSphere
  have hAnz : ∀ z ∈ closedBall c R, taoZetaAdjustmentProduct c R z ≠ 0 :=
    fun z hz => taoZetaAdjustmentProduct_ne_zero hR hAvoid hSphere hz
  have hφAn := taoZetaLocalFactorProduct_analyticOnNhd hAvoid
  have hprodAn : AnalyticOnNhd Complex (fun z => φ z * g z) (closedBall c R) :=
    hφAn.mul hg
  have hcU : c ∈ closedBall c R := by simp [hR.le]
  have hzetaAn := analyticOn_riemannZeta.mono hAvoid
  have hEqOn : Set.EqOn riemannZeta (fun z => φ z * g z) (closedBall c R) :=
    hzetaAn.eqOn_of_preconnected_of_eventuallyEq hprodAn
      (convex_closedBall c R).isPreconnected hcU
      (by simpa only [φ] using hlocal)
  refine ⟨G, hg.mul hAAn, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact mul_ne_zero (hgn ⟨z, hz⟩) (hAnz z hz)
  · intro z hz
    have hzclosed : z ∈ closedBall c R := sphere_subset_closedBall hz
    have hboundary := norm_taoZetaAdjustmentProduct_on_sphere hR hAvoid hSphere hz
    have hzeta := hEqOn hzclosed
    dsimp only [G, A]
    rw [norm_mul, hboundary, ← norm_mul]
    rw [mul_comm]
    change riemannZeta z = taoZetaLocalFactorProduct c R z * g z at hzeta
    exact (congrArg norm hzeta).symm
  · have hcenter := norm_taoZetaLocalFactorProduct_le_adjustmentProduct_center
      hR hAvoid hSphere hcne
    have hzeta := hEqOn hcU
    change riemannZeta c = taoZetaLocalFactorProduct c R c * g c at hzeta
    calc
      ‖riemannZeta c‖ = ‖taoZetaLocalFactorProduct c R c * g c‖ := congrArg norm hzeta
      _ = ‖taoZetaLocalFactorProduct c R c‖ * ‖g c‖ := norm_mul _ _
      _ ≤ ‖taoZetaAdjustmentProduct c R c‖ * ‖g c‖ :=
        mul_le_mul_of_nonneg_right hcenter (norm_nonneg _)
      _ = ‖g c * taoZetaAdjustmentProduct c R c‖ := by rw [norm_mul, mul_comm]
      _ = ‖G c‖ := rfl
  · have hgCne : g c ≠ 0 := hgn ⟨c, hcU⟩
    have hACne : A c ≠ 0 := by
      simpa only [A] using hAnz c hcU
    have hlogG : logDeriv G c = logDeriv g c + logDeriv A c := by
      dsimp only [G]
      exact logDeriv_mul c hgCne hACne (hg c hcU).differentiableAt
        (hAAn c hcU).differentiableAt
    have hφlog : logDeriv φ c = taoZetaDivisorReciprocalSum c R := by
      simpa only [φ] using
        logDeriv_taoZetaLocalFactorProduct_eq_divisorSum hR.le hAvoid hcne
    have hadjust : taoZetaDivisorReciprocalSum c R - logDeriv A c =
        taoZetaAdjustedReciprocalSum c R := by
      simpa only [A] using
        taoZetaDivisorReciprocalSum_sub_adjustmentLogDeriv hR hAvoid hSphere
    rw [← hadjust, hdecomp, hφlog, hlogG]
    ring

theorem exists_taoZetaAdjustedResidual_norm_le
    {c : Complex} {R C : Real} (hR : 0 < R)
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hSphere : ∀ z : Complex, riemannZeta z = 0 → dist z c ≠ R)
    (hcne : riemannZeta c ≠ 0)
    (hC : ∀ z ∈ sphere c R, ‖riemannZeta z‖ ≤ C) :
    ∃ G : Complex → Complex,
      AnalyticOnNhd Complex G (closedBall c R) ∧
      (∀ z ∈ closedBall c R, G z ≠ 0) ∧
      (∀ z ∈ closedBall c R, ‖G z‖ ≤ C) ∧
      ‖riemannZeta c‖ ≤ ‖G c‖ ∧
      taoZetaLogDerivative c + taoZetaAdjustedReciprocalSum c R =
        -logDeriv G c := by
  obtain ⟨G, hG, hGnz, hboundary, hcenter, hexact⟩ :=
    exists_taoZetaAdjustedResidual hR hAvoid hSphere hcne
  refine ⟨G, hG, hGnz, ?_, hcenter, hexact⟩
  intro z hz
  have hdiff : DiffContOnCl Complex G (ball c R) :=
    hG.differentiableOn.diffContOnCl_ball subset_rfl
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff
    (fun w hw => (hboundary w (frontier_ball_subset_sphere hw)).le.trans
      (hC w (frontier_ball_subset_sphere hw)))
  simpa only [closure_ball c hR.ne'] using hz

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaRightHalfPlaneLower -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open MeasureTheory
open scoped BigOperators


/-- Integral-test tail bound in the exact normalization used for zeta. -/
theorem taoRealPSeries_tail_bound {σ : Real} (hσ : 1 < σ) :
    (∑' n : Nat, ((n + 2 : Nat) : Real) ^ (-σ)) ≤ 1 / (σ - 1) := by
  apply Real.tsum_le_of_sum_range_le
  · intro n
    positivity
  · intro M
    have hanti : AntitoneOn (fun x : Real => x ^ (-σ))
        (Set.Icc 1 (1 + (M : Real))) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
    have hsum := hanti.sum_le_integral (x₀ := (1 : Real)) (a := M)
    have hzero : (0 : Real) ∉ Set.uIcc 1 (1 + (M : Real)) := by
      have hM : (0 : Real) ≤ (M : Real) := Nat.cast_nonneg M
      have hle : (1 : Real) ≤ 1 + (M : Real) := by linarith
      rw [Set.uIcc_of_le hle]
      intro h
      linarith [h.1]
    have hint : (∫ x in (1 : Real)..1 + (M : Real), x ^ (-σ)) =
        ((1 + (M : Real)) ^ (1 - σ) - 1) / (1 - σ) := by
      have h := integral_rpow (a := (1 : Real)) (b := 1 + (M : Real)) (r := -σ)
        (Or.inr ⟨(by linarith : -σ ≠ -1), hzero⟩)
      have hexp : -σ + 1 = 1 - σ := by ring
      rw [hexp] at h
      simpa using h
    calc
      (∑ n ∈ Finset.range M, ((n + 2 : Nat) : Real) ^ (-σ)) ≤
          ∫ x in (1 : Real)..1 + (M : Real), x ^ (-σ) := by
            have heq :
                (∑ n ∈ Finset.range M, ((n + 2 : Nat) : Real) ^ (-σ)) =
                  ∑ n ∈ Finset.range M, (1 + ((n + 1 : Nat) : Real)) ^ (-σ) := by
              apply Finset.sum_congr rfl
              intro n _hn
              congr 1
              push_cast
              ring
            rw [heq]
            exact hsum
      _ = ((1 + (M : Real)) ^ (1 - σ) - 1) / (1 - σ) := hint
      _ = (1 - (1 + (M : Real)) ^ (1 - σ)) / (σ - 1) := by
        apply (div_eq_div_iff (by linarith) (by linarith)).2
        ring
      _ ≤ 1 / (σ - 1) := by
        apply (div_le_div_iff_of_pos_right (by linarith)).2
        have hnonneg := Real.rpow_nonneg (by positivity : (0 : Real) ≤ 1 + (M : Real)) (1 - σ)
        linarith

/-- Elementary bound `zeta(sigma) <= 1 + 1/(sigma-1)`. -/
theorem taoRealPSeries_bound {σ : Real} (hσ : 1 < σ) :
    (∑' n : Nat, ((n + 1 : Nat) : Real) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : Nat => ((n + 1 : Nat) : Real) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (_root_.summable_nat_add_iff 1).2
        (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
  rw [hsum.tsum_eq_zero_add]
  simpa [Nat.cast_add, add_comm, add_left_comm, add_assoc] using
    add_le_add_left (taoRealPSeries_tail_bound hσ) 1

/-- Absolute convergence bounds zeta at `sigma+it` by the real p-series. -/
theorem norm_riemannZeta_le_realPSeries {σ t : Real} (hσ : 1 < σ) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      ∑' n : Nat, ((n + 1 : Nat) : Real) ^ (-σ) := by
  let s : Complex := (σ : Complex) + (t : Complex) * Complex.I
  have hsre : 1 < s.re := by simpa [s] using hσ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsre]
  have hsum : Summable (fun n : Nat => ‖1 / (n + 1 : Complex) ^ s‖) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((_root_.summable_nat_add_iff 1).2
        ((Complex.summable_one_div_nat_cpow).2 hsre)).norm
  calc
    ‖∑' n : Nat, 1 / (n + 1 : Complex) ^ s‖ ≤
        ∑' n : Nat, ‖1 / (n + 1 : Complex) ^ s‖ :=
      norm_tsum_le_tsum_norm hsum
    _ = ∑' n : Nat, ((n + 1 : Nat) : Real) ^ (-σ) := by
      congr 1
      funext n
      have hbase : (n : Complex) + 1 = ((n + 1 : Nat) : Complex) := by
        norm_cast
      rw [hbase]
      rw [one_div, ← Complex.cpow_neg]
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_nonneg (by positivity)
          (Complex.re_neg_ne_zero_of_one_lt_re hsre)]
      simp [s]

theorem norm_riemannZeta_le_one_add_inv_sub_one {σ t : Real} (hσ : 1 < σ) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      1 + 1 / (σ - 1) :=
  (norm_riemannZeta_le_realPSeries hσ).trans (taoRealPSeries_bound hσ)

/-- The de la Vallee Poussin `3-4-1` Euler-product inequality specialized
to the modulus-one character, hence to the Riemann zeta function. -/
theorem norm_riemannZeta_three_four_one_product_ge_one
    (σ t : Real) (hσ : 1 < σ) :
    1 ≤ ‖riemannZeta (σ : Complex) ^ 3 *
      riemannZeta ((σ : Complex) + (t : Complex) * Complex.I) ^ 4 *
      riemannZeta ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)‖ := by
  have hx : 0 < σ - 1 := by linarith
  have h := DirichletCharacter.norm_LSeries_product_ge_one
    (χ := (1 : DirichletCharacter Complex 1)) hx t
  simp only [one_pow, DirichletCharacter.LSeries_modOne_eq] at h
  have hs0eq : (1 : Complex) + ((σ - 1 : Real) : Complex) = (σ : Complex) := by
    push_cast
    ring
  have hs1eq : (σ : Complex) + Complex.I * (t : Complex) =
      (σ : Complex) + (t : Complex) * Complex.I := by
    ring
  have hs2eq : (σ : Complex) + 2 * Complex.I * (t : Complex) =
        (σ : Complex) + ((2 * t : Real) : Complex) * Complex.I := by
    push_cast
    ring
  rw [hs0eq, hs1eq, hs2eq] at h
  have hσc : 1 < ((σ : Real) : Complex).re := by simpa using hσ
  have hσtc : 1 < ((σ : Complex) + (t : Complex) * Complex.I).re := by simp [hσ]
  have hσ2tc : 1 < ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I).re := by
    simp [hσ]
  simpa only [LSeries_one_eq_riemannZeta hσc,
    LSeries_one_eq_riemannZeta hσtc,
    LSeries_one_eq_riemannZeta hσ2tc,
    mul_assoc] using h

/-- A fourth-root-free quantitative lower bound. This is deliberately
stated multiplicatively because taking logarithms is the next consumer. -/
theorem one_le_pseriesBound_pow_four_mul_norm_riemannZeta
    (σ t : Real) (hσ : 1 < σ) :
    1 ≤ (1 + 1 / (σ - 1)) ^ 4 *
      ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ := by
  let B : Real := 1 + 1 / (σ - 1)
  let a : Real := ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖
  have hden : 0 < σ - 1 := by linarith
  have hB1 : 1 ≤ B := by
    dsimp [B]
    have hinv : 0 ≤ 1 / (σ - 1) := by positivity
    linarith
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have ha0 : 0 ≤ a := norm_nonneg _
  have hzeroUpper : ‖riemannZeta (σ : Complex)‖ ≤ B := by
    dsimp only [B]
    convert norm_riemannZeta_le_one_add_inv_sub_one (σ := σ) (t := 0) hσ using 1 <;>
      norm_num
  have htwoUpper :
      ‖riemannZeta ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)‖ ≤ B := by
    simpa only [B] using
      (norm_riemannZeta_le_one_add_inv_sub_one (σ := σ) (t := 2 * t) hσ)
  have hprod := norm_riemannZeta_three_four_one_product_ge_one σ t hσ
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at hprod
  have hpow : 1 ≤ B ^ 4 * a ^ 4 := by
    calc
      1 ≤ ‖riemannZeta (σ : Complex)‖ ^ 3 * a ^ 4 *
          ‖riemannZeta ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)‖ :=
        hprod
      _ ≤ B ^ 3 * a ^ 4 * B := by
        gcongr
      _ = B ^ 4 * a ^ 4 := by ring
  by_cases ha : 1 ≤ a
  · have hmul := mul_le_mul (one_le_pow₀ hB1) ha
        (by norm_num : (0 : Real) ≤ 1) (pow_nonneg hB0 4)
    norm_num at hmul
    simpa only [B, a] using hmul
  · have ha1 : a ≤ 1 := le_of_not_ge ha
    have ha4 : a ^ 4 ≤ a := by
      calc
        a ^ 4 = a * a ^ 3 := by ring
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0 ha1) ha0
        _ = a := mul_one a
    have := hpow.trans (mul_le_mul_of_nonneg_left ha4 (pow_nonneg hB0 4))
    simpa only [B, a] using this

/-- Explicit lower bound in the normalized logarithmic form consumed by
the adjusted-residual Borel estimate. -/
theorem neg_four_mul_log_pseriesBound_le_log_norm_riemannZeta
    (σ t : Real) (hσ : 1 < σ) :
    -4 * Real.log (1 + 1 / (σ - 1)) ≤
      Real.log ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ := by
  let B : Real := 1 + 1 / (σ - 1)
  let a : Real := ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖
  have hBpos : 0 < B := by
    dsimp [B]
    have hden : 0 < σ - 1 := by linarith
    have hinv : 0 ≤ 1 / (σ - 1) := by positivity
    linarith
  have hsre : 1 < ((σ : Complex) + (t : Complex) * Complex.I).re := by simp [hσ]
  have hapos : 0 < a := by
    exact norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hsre)
  have hmul := one_le_pseriesBound_pow_four_mul_norm_riemannZeta σ t hσ
  change 1 ≤ B ^ 4 * a at hmul
  have hlog := Real.log_le_log (by positivity : (0 : Real) < 1) hmul
  rw [Real.log_one, Real.log_mul (pow_ne_zero 4 hBpos.ne') hapos.ne',
    Real.log_pow] at hlog
  change -4 * Real.log B ≤ Real.log a
  norm_num at hlog
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaAdjustedResidualQuantitative -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


/-- Quantitative Borel bound for the actual adjusted zero-free residual.
The center lower bound is supplied by the modulus-one `3-4-1` Euler
product, while `C` is any zeta bound on the selected boundary sphere. -/
theorem exists_taoZetaAdjustedResidual_logDeriv_bound
    (σ t R C : Real) (hσ : 1 < σ) (hR : 0 < R)
    (hAvoid : ∀ z ∈ closedBall ((σ : Complex) + (t : Complex) * Complex.I) R,
      z ≠ 1)
    (hSphere : ∀ z : Complex, riemannZeta z = 0 →
      dist z ((σ : Complex) + (t : Complex) * Complex.I) ≠ R)
    (hC : ∀ z ∈ sphere ((σ : Complex) + (t : Complex) * Complex.I) R,
      ‖riemannZeta z‖ ≤ C) :
    ∃ G : Complex → Complex,
      AnalyticOnNhd Complex G
        (closedBall ((σ : Complex) + (t : Complex) * Complex.I) R) ∧
      (∀ z ∈ closedBall ((σ : Complex) + (t : Complex) * Complex.I) R,
        G z ≠ 0) ∧
      (∀ z ∈ closedBall ((σ : Complex) + (t : Complex) * Complex.I) R,
        ‖G z‖ ≤ C) ∧
      ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
        ‖G ((σ : Complex) + (t : Complex) * Complex.I)‖ ∧
      taoZetaLogDerivative ((σ : Complex) + (t : Complex) * Complex.I) +
          taoZetaAdjustedReciprocalSum
            ((σ : Complex) + (t : Complex) * Complex.I) R =
        -logDeriv G ((σ : Complex) + (t : Complex) * Complex.I) ∧
      ‖logDeriv G ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
        4 * (1 + Real.log C + 4 * Real.log (1 + 1 / (σ - 1))) / R := by
  let c : Complex := (σ : Complex) + (t : Complex) * Complex.I
  let B : Real := 1 + 1 / (σ - 1)
  let M : Real := 1 + Real.log C + 4 * Real.log B
  have hcre : 1 < c.re := by simp [c, hσ]
  have hcne : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hcre
  obtain ⟨G, hG, hGnz, hGupper, hcenter, hexact⟩ :=
    exists_taoZetaAdjustedResidual_norm_le hR hAvoid hSphere hcne hC
  have hcenterMem : c ∈ closedBall c R := by simp [hR.le]
  have hzetaPos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr hcne
  have hGcenterPos : 0 < ‖G c‖ := by linarith
  have hCpos : 0 < C := hGcenterPos.trans_le (hGupper c hcenterMem)
  have hBpos : 0 < B := by
    dsimp [B]
    have hden : 0 < σ - 1 := by linarith
    have hinv : 0 ≤ 1 / (σ - 1) := by positivity
    linarith
  have hzetaLower : -4 * Real.log B ≤ Real.log ‖riemannZeta c‖ := by
    simpa only [B, c] using
      neg_four_mul_log_pseriesBound_le_log_norm_riemannZeta σ t hσ
  have hzetaLogLeG : Real.log ‖riemannZeta c‖ ≤ Real.log ‖G c‖ :=
    Real.log_le_log hzetaPos hcenter
  have hGLogLeC : Real.log ‖G c‖ ≤ Real.log C :=
    Real.log_le_log hGcenterPos (hGupper c hcenterMem)
  have hcore : 0 ≤ Real.log C + 4 * Real.log B := by linarith
  have hMpos : 0 < M := by
    dsimp [M]
    linarith
  have hlogNorm : ∀ z ∈ ball c R,
      Real.log ‖G z‖ - Real.log ‖G c‖ ≤ M := by
    intro z hz
    have hzClosed : z ∈ closedBall c R := ball_subset_closedBall hz
    have hGzPos : 0 < ‖G z‖ := norm_pos_iff.mpr (hGnz z hzClosed)
    have hGzLogLeC : Real.log ‖G z‖ ≤ Real.log C :=
      Real.log_le_log hGzPos (hGupper z hzClosed)
    dsimp [M]
    linarith
  have hlogDeriv := norm_logDeriv_le_four_mul_div_of_log_norm_sub_le
    hR hMpos (hG.differentiableOn.mono ball_subset_closedBall)
    (fun z hz => hGnz z (ball_subset_closedBall hz)) hlogNorm
  refine ⟨G, hG, hGnz, hGupper, hcenter, hexact, ?_⟩
  simpa only [M, B, c] using hlogDeriv

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaAdjustedReciprocalPositivity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric
open ComplexConjugate


theorem re_taoZetaAdjustedKernel_eq
    {c ρ : Complex} {R : Real} (hR : 0 < R) (hcρ : c ≠ ρ) :
    (taoZetaAdjustedKernel c R ρ).re =
      (c.re - ρ.re) * (R ^ 2 - Complex.normSq (c - ρ)) /
        (Complex.normSq (c - ρ) * R ^ 2) := by
  have hz : c - ρ ≠ 0 := sub_ne_zero.mpr hcρ
  have hq : Complex.normSq (c - ρ) ≠ 0 :=
    (Complex.normSq_pos.mpr hz).ne'
  have hRcast : (R : Complex) ^ 2 = ((R ^ 2 : Real) : Complex) := by
    norm_cast
  unfold taoZetaAdjustedKernel
  rw [Complex.add_re, one_div, Complex.inv_re, hRcast, Complex.div_re,
    Complex.normSq_ofReal]
  simp only [Complex.conj_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_div, add_zero]
  field_simp [hq, hR.ne']
  ring

theorem re_taoZetaAdjustedKernel_nonneg_of_zetaZero
    {c ρ : Complex} {R : Real} (hR : 0 < R) (hc : 1 < c.re)
    (hρzero : riemannZeta ρ = 0) (hρball : ρ ∈ closedBall c R) :
    0 ≤ (taoZetaAdjustedKernel c R ρ).re := by
  have hρre := taoZetaZero_re_lt_one hρzero
  have hx : 0 < c.re - ρ.re := by linarith
  have hcρ : c ≠ ρ := by
    intro heq
    subst ρ
    linarith
  have hnorm : ‖c - ρ‖ ≤ R := by
    have hdist := mem_closedBall.mp hρball
    rw [Complex.dist_eq] at hdist
    simpa only [norm_sub_rev] using hdist
  have hq : Complex.normSq (c - ρ) ≤ R ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [re_taoZetaAdjustedKernel_eq hR hcρ]
  have hqpos : 0 < Complex.normSq (c - ρ) := Complex.normSq_pos.mpr
    (sub_ne_zero.mpr hcρ)
  exact div_nonneg (mul_nonneg hx.le (sub_nonneg.mpr hq))
    (mul_nonneg hqpos.le (sq_nonneg R))

theorem re_taoZetaAdjustedReciprocalSum_nonneg
    {c : Complex} {R : Real} (hR : 0 < R) (hc : 1 < c.re)
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1) :
    0 ≤ (taoZetaAdjustedReciprocalSum c R).re := by
  let S := (taoZetaLocalDivisor_support_finite c R).toFinset
  have hDnonneg := taoZetaLocalDivisor_nonneg hAvoid
  unfold taoZetaAdjustedReciprocalSum
  rw [complex_re_finset_sum]
  apply Finset.sum_nonneg
  intro ρ hρ
  rw [Complex.mul_re]
  simp only [Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
  have hρsupport : ρ ∈ (taoZetaLocalDivisor c R).support := by
    simpa only [S, Set.Finite.mem_toFinset] using hρ
  have hρzero := taoZetaLocalDivisor_support_riemannZeta_eq_zero hAvoid hρsupport
  have hρU := (taoZetaLocalDivisor c R).supportWithinDomain hρsupport
  exact mul_nonneg (by exact_mod_cast hDnonneg ρ)
    (re_taoZetaAdjustedKernel_nonneg_of_zetaZero hR hc hρzero hρU)

theorem re_taoZetaAdjustedReciprocalSum_ge_kernel
    {c ρ : Complex} {R : Real} (hR : 0 < R) (hc : 1 < c.re)
    (hAvoid : ∀ z ∈ closedBall c R, z ≠ 1)
    (hρU : ρ ∈ closedBall c R) (hρzero : riemannZeta ρ = 0) :
    (taoZetaAdjustedKernel c R ρ).re ≤
      (taoZetaAdjustedReciprocalSum c R).re := by
  let D := taoZetaLocalDivisor c R
  let S := (taoZetaLocalDivisor_support_finite c R).toFinset
  have hρsupport : ρ ∈ (taoZetaLocalDivisor c R).support :=
    taoZetaZero_mem_localDivisor_support hAvoid hρU hρzero
  have hρS : ρ ∈ S := by simpa only [S, Set.Finite.mem_toFinset]
  have hDnonneg := taoZetaLocalDivisor_nonneg hAvoid
  have hDpos : (1 : Int) ≤ D ρ := by
    have hne : D ρ ≠ 0 := by simpa only [D] using! hρsupport
    have hD0 : (0 : Int) ≤ D ρ := by simpa only [D] using! hDnonneg ρ
    omega
  have hkernel := re_taoZetaAdjustedKernel_nonneg_of_zetaZero hR hc hρzero hρU
  have htermNonneg : ∀ u ∈ S,
      0 ≤ (((D u : Int) : Complex) * taoZetaAdjustedKernel c R u).re := by
    intro u hu
    rw [Complex.mul_re]
    simp only [Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    have husupport : u ∈ (taoZetaLocalDivisor c R).support := by
      simpa only [S, Set.Finite.mem_toFinset] using hu
    have huzero := taoZetaLocalDivisor_support_riemannZeta_eq_zero hAvoid husupport
    have huU := (taoZetaLocalDivisor c R).supportWithinDomain husupport
    exact mul_nonneg (by exact_mod_cast hDnonneg u)
      (re_taoZetaAdjustedKernel_nonneg_of_zetaZero hR hc huzero huU)
  have hsingle :
      (((D ρ : Int) : Complex) * taoZetaAdjustedKernel c R ρ).re ≤
        ∑ u ∈ S, (((D u : Int) : Complex) * taoZetaAdjustedKernel c R u).re := by
    exact Finset.single_le_sum (fun u hu => htermNonneg u hu) hρS
  have hcoeff : (taoZetaAdjustedKernel c R ρ).re ≤
      (((D ρ : Int) : Complex) * taoZetaAdjustedKernel c R ρ).re := by
    rw [Complex.mul_re]
    simp only [Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    have hDreal : (1 : Real) ≤ (D ρ : Int) := by exact_mod_cast hDpos
    nlinarith
  apply hcoeff.trans
  rw [taoZetaAdjustedReciprocalSum, complex_re_finset_sum]
  simpa only [D, S] using hsingle

theorem re_taoZetaAdjustedKernel_same_imaginary
    {σ β t R : Real} (hR : 0 < R) (hβσ : β < σ) :
    (taoZetaAdjustedKernel
      ((σ : Complex) + (t : Complex) * Complex.I) R
      ((β : Complex) + (t : Complex) * Complex.I)).re =
      1 / (σ - β) - (σ - β) / R ^ 2 := by
  let c : Complex := (σ : Complex) + (t : Complex) * Complex.I
  let ρ : Complex := (β : Complex) + (t : Complex) * Complex.I
  have hcρ : c ≠ ρ := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [c, ρ, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith
  have hx : c.re - ρ.re = σ - β := by simp [c, ρ]
  have hq : Complex.normSq (c - ρ) = (σ - β) ^ 2 := by
    rw [Complex.normSq_apply]
    simp [c, ρ]
    ring
  rw [re_taoZetaAdjustedKernel_eq hR hcρ, hx, hq]
  field_simp [hR.ne', sub_ne_zero.mpr (Ne.symm hβσ.ne)]

theorem three_div_four_mul_gap_le_re_taoZetaAdjustedKernel
    {σ β t R : Real} (hR : 0 < R) (hβσ : β < σ)
    (hhalf : 2 * (σ - β) ≤ R) :
    3 / (4 * (σ - β)) ≤
      (taoZetaAdjustedKernel
        ((σ : Complex) + (t : Complex) * Complex.I) R
        ((β : Complex) + (t : Complex) * Complex.I)).re := by
  have hd : 0 < σ - β := sub_pos.mpr hβσ
  have hsq : (2 * (σ - β)) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (by positivity) hhalf 2
  have hsmall : (σ - β) / R ^ 2 ≤ 1 / (4 * (σ - β)) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hR) (by positivity : 0 < 4 * (σ - β))).2
    nlinarith
  rw [re_taoZetaAdjustedKernel_same_imaginary hR hβσ]
  calc
    3 / (4 * (σ - β)) = 1 / (σ - β) - 1 / (4 * (σ - β)) := by
      field_simp [hd.ne']
      norm_num
    _ ≤ 1 / (σ - β) - (σ - β) / R ^ 2 := sub_le_sub_left hsmall _

theorem fifteen_div_sixteen_mul_gap_le_re_taoZetaAdjustedKernel
    {σ β t R : Real} (hR : 0 < R) (hβσ : β < σ)
    (hquarter : 4 * (σ - β) ≤ R) :
    15 / (16 * (σ - β)) ≤
      (taoZetaAdjustedKernel
        ((σ : Complex) + (t : Complex) * Complex.I) R
        ((β : Complex) + (t : Complex) * Complex.I)).re := by
  have hd : 0 < σ - β := sub_pos.mpr hβσ
  have hsq : (4 * (σ - β)) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (by positivity) hquarter 2
  have hsmall : (σ - β) / R ^ 2 ≤ 1 / (16 * (σ - β)) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hR) (by positivity : 0 < 16 * (σ - β))).2
    nlinarith
  rw [re_taoZetaAdjustedKernel_same_imaginary hR hβσ]
  calc
    15 / (16 * (σ - β)) = 1 / (σ - β) - 1 / (16 * (σ - β)) := by
      field_simp [hd.ne']
      norm_num
    _ ≤ 1 / (σ - β) - (σ - β) / R ^ 2 := sub_le_sub_left hsmall _

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaAdjustedZeroRepulsion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


theorem four_mul_le_residual_norm_combination_of_three_four_one
    {L0 L1 L2 S0 S1 S2 E0 E1 E2 : Complex} {k : Real}
    (hpos : 0 ≤ (3 * L0 + 4 * L1 + L2).re)
    (h0 : L0 + S0 = -E0) (h1 : L1 + S1 = -E1)
    (h2 : L2 + S2 = -E2)
    (hS0 : 0 ≤ S0.re) (hk : k ≤ S1.re) (hS2 : 0 ≤ S2.re) :
    4 * k ≤ 3 * ‖E0‖ + 4 * ‖E1‖ + ‖E2‖ := by
  have h0re := congrArg Complex.re h0
  have h1re := congrArg Complex.re h1
  have h2re := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.neg_re] at h0re h1re h2re
  norm_num [Complex.add_re, Complex.mul_re] at hpos
  have hE0 : -E0.re ≤ ‖E0‖ :=
    (neg_le_abs E0.re).trans (Complex.abs_re_le_norm E0)
  have hE1 : -E1.re ≤ ‖E1‖ :=
    (neg_le_abs E1.re).trans (Complex.abs_re_le_norm E1)
  have hE2 : -E2.re ≤ ‖E2‖ :=
    (neg_le_abs E2.re).trans (Complex.abs_re_le_norm E2)
  linarith

theorem three_div_gap_le_adjustedResidualNormCombination
    {σ β t R0 R1 R2 : Real} (hσ : 1 < σ)
    (hR0 : 0 < R0) (hR1 : 0 < R1) (hR2 : 0 < R2)
    (hAvoid0 : ∀ z ∈ closedBall (σ : Complex) R0, z ≠ 1)
    (hAvoid1 : ∀ z ∈ closedBall
      ((σ : Complex) + (t : Complex) * Complex.I) R1, z ≠ 1)
    (hAvoid2 : ∀ z ∈ closedBall
      ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) R2, z ≠ 1)
    (hβσ : β < σ)
    (hρzero : riemannZeta ((β : Complex) + (t : Complex) * Complex.I) = 0)
    (hρU : (β : Complex) + (t : Complex) * Complex.I ∈
      closedBall ((σ : Complex) + (t : Complex) * Complex.I) R1)
    (hhalf : 2 * (σ - β) ≤ R1)
    {E0 E1 E2 : Complex}
    (h0 : taoZetaLogDerivative (σ : Complex) +
        taoZetaAdjustedReciprocalSum (σ : Complex) R0 = -E0)
    (h1 : taoZetaLogDerivative
          ((σ : Complex) + (t : Complex) * Complex.I) +
        taoZetaAdjustedReciprocalSum
          ((σ : Complex) + (t : Complex) * Complex.I) R1 = -E1)
    (h2 : taoZetaLogDerivative
          ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) +
        taoZetaAdjustedReciprocalSum
          ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) R2 = -E2) :
    3 / (σ - β) ≤ 3 * ‖E0‖ + 4 * ‖E1‖ + ‖E2‖ := by
  have hcenter0 : 1 < ((σ : Real) : Complex).re := by simpa using hσ
  have hcenter1 : 1 < ((σ : Complex) + (t : Complex) * Complex.I).re := by simp [hσ]
  have hcenter2 :
      1 < ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I).re := by simp [hσ]
  have hS0 := re_taoZetaAdjustedReciprocalSum_nonneg hR0 hcenter0 hAvoid0
  have hS2 := re_taoZetaAdjustedReciprocalSum_nonneg hR2 hcenter2 hAvoid2
  have hkernelSum := re_taoZetaAdjustedReciprocalSum_ge_kernel hR1 hcenter1
    hAvoid1 hρU hρzero
  have hkernel := three_div_four_mul_gap_le_re_taoZetaAdjustedKernel
    (t := t) hR1 hβσ hhalf
  have htarget : 3 / (4 * (σ - β)) ≤
      (taoZetaAdjustedReciprocalSum
        ((σ : Complex) + (t : Complex) * Complex.I) R1).re :=
    hkernel.trans hkernelSum
  have hpos := taoZetaLogDerivative_three_four_one_nonneg σ t hσ
  have hcombo := four_mul_le_residual_norm_combination_of_three_four_one
    hpos h0 h1 h2 hS0 htarget hS2
  calc
    3 / (σ - β) = 4 * (3 / (4 * (σ - β))) := by
      field_simp [sub_ne_zero.mpr (Ne.symm hβσ.ne)]
    _ ≤ 3 * ‖E0‖ + 4 * ‖E1‖ + ‖E2‖ := hcombo

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaRealLogDerivativeBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators ArithmeticFunction


theorem taoRealWeightedPrefix_abel_identity
    (z w : Nat → Real) (m : Nat) :
    (∑ n ∈ Finset.range (m + 1), w n * z n) =
      w m * (∑ n ∈ Finset.range (m + 1), z n) +
        ∑ n ∈ Finset.range m,
          (w n - w (n + 1)) * (∑ j ∈ Finset.range (n + 1), z j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ (f := fun n => w n * z n) (n := m + 1)]
      rw [ih]
      rw [Finset.sum_range_succ (f := z) (n := m + 1)]
      rw [Finset.sum_range_succ
        (f := fun n => (w n - w (n + 1)) * (∑ j ∈ Finset.range (n + 1), z j))
        (n := m)]
      ring

theorem taoRealWeightedPrefix_linear_bound
    (z w : Nat → Real) (M : Nat) {C : Real}
    (hC : 0 ≤ C) (hz : ∀ n < M, 0 ≤ z n)
    (hw : ∀ n < M, 0 ≤ w n)
    (hmono : ∀ n, n + 1 < M → w (n + 1) ≤ w n)
    (hprefix : ∀ m ≤ M,
      (∑ n ∈ Finset.range m, z n) ≤ C * m) :
    (∑ n ∈ Finset.range M, w n * z n) ≤
      C * ∑ n ∈ Finset.range M, w n := by
  cases M with
  | zero => simp
  | succ m =>
      rw [taoRealWeightedPrefix_abel_identity]
      have hwm : 0 ≤ w m := hw m (by omega)
      have hterminal :
          w m * (∑ n ∈ Finset.range (m + 1), z n) ≤
            w m * (C * (m + 1)) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [Nat.cast_add, Nat.cast_one] using hprefix (m + 1) le_rfl) hwm
      have hdiff (n : Nat) (hn : n ∈ Finset.range m) :
          0 ≤ w n - w (n + 1) := by
        exact sub_nonneg.mpr (hmono n (by
          have := Finset.mem_range.mp hn
          omega))
      have hsum :
          (∑ n ∈ Finset.range m,
            (w n - w (n + 1)) * (∑ j ∈ Finset.range (n + 1), z j)) ≤
          ∑ n ∈ Finset.range m,
            (w n - w (n + 1)) * (C * (n + 1)) := by
        apply Finset.sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_left (by
          simpa only [Nat.cast_add, Nat.cast_one] using hprefix (n + 1) (by
            have := Finset.mem_range.mp hn
            omega)) (hdiff n hn)
      have hone := taoRealWeightedPrefix_abel_identity (fun _ => (1 : Real)) w m
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hone
      calc
        w m * (∑ n ∈ Finset.range (m + 1), z n) +
            ∑ n ∈ Finset.range m,
              (w n - w (n + 1)) * (∑ j ∈ Finset.range (n + 1), z j) ≤
            w m * (C * (m + 1)) +
              ∑ n ∈ Finset.range m,
                (w n - w (n + 1)) * (C * (n + 1)) :=
          add_le_add hterminal hsum
        _ = C * (w m * (m + 1) +
              ∑ n ∈ Finset.range m, (w n - w (n + 1)) * (n + 1)) := by
          have hsumfactor :
              (∑ n ∈ Finset.range m,
                (w n - w (n + 1)) * (C * (n + 1))) =
              C * ∑ n ∈ Finset.range m,
                (w n - w (n + 1)) * (n + 1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n _hn
            ring
          rw [hsumfactor]
          ring
        _ = C * ∑ n ∈ Finset.range (m + 1), w n := by
          have hone' :
              (∑ x ∈ Finset.range (m + 1), w x) =
                w m * ((m : Real) + 1) +
                  ∑ x ∈ Finset.range m, (w x - w (x + 1)) * ((x : Real) + 1) := by
            simpa only [Nat.cast_add, Nat.cast_one] using hone
          rw [hone']

theorem taoVonMangoldt_shifted_prefix_le (m : Nat) :
    (∑ n ∈ Finset.range m, ArithmeticFunction.vonMangoldt (n + 1)) ≤
      (Real.log 4 + 4) * m := by
  have hpsi := Chebyshev.psi_le_const_mul_self
    (show (0 : Real) ≤ m by positivity)
  have heq :
      (∑ n ∈ Finset.range m, ArithmeticFunction.vonMangoldt (n + 1)) =
        Chebyshev.psi m := by
    rw [Chebyshev.psi]
    norm_num
    rw [show Finset.Ioc 0 m = Finset.Ico 1 (m + 1) by ext n; simp; omega]
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n _hn
    congr 1
    omega
  rw [heq]
  simpa using hpsi

theorem taoVonMangoldt_dirichlet_tsum_le
    {σ : Real} (hσ : 1 < σ) :
    (∑' n : Nat, ArithmeticFunction.vonMangoldt (n + 1) *
      ((n + 1 : Nat) : Real) ^ (-σ)) ≤
      (Real.log 4 + 4) * (1 + 1 / (σ - 1)) := by
  apply Real.tsum_le_of_sum_range_le
  · intro n
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _)
  · intro M
    let z : Nat → Real := fun n => ArithmeticFunction.vonMangoldt (n + 1)
    let w : Nat → Real := fun n => ((n + 1 : Nat) : Real) ^ (-σ)
    have hC : 0 ≤ Real.log 4 + 4 := by
      have := Real.log_nonneg (by norm_num : (1 : Real) ≤ 4)
      linarith
    have hweighted := taoRealWeightedPrefix_linear_bound z w M hC
      (fun n _hn => ArithmeticFunction.vonMangoldt_nonneg)
      (fun n _hn => Real.rpow_nonneg (by positivity) _)
      (fun n _hn => Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (show n + 1 ≤ n + 2 by omega)) (by linarith))
      (fun m hm => by simpa only [z, Nat.cast_ofNat] using taoVonMangoldt_shifted_prefix_le m)
    have hweights :
        (∑ n ∈ Finset.range M, w n) ≤ 1 + 1 / (σ - 1) := by
      have hsum : Summable w := by
        simpa only [w, Nat.cast_add, Nat.cast_one] using
          (_root_.summable_nat_add_iff 1).2
            (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
      exact (hsum.sum_le_tsum (Finset.range M)
        (fun n _hn => Real.rpow_nonneg (by positivity) _)).trans
          (by simpa only [w] using taoRealPSeries_bound hσ)
    calc
      (∑ n ∈ Finset.range M, ArithmeticFunction.vonMangoldt (n + 1) *
          ((n + 1 : Nat) : Real) ^ (-σ)) =
          ∑ n ∈ Finset.range M, w n * z n := by
        apply Finset.sum_congr rfl
        intro n _hn
        ring
      _ ≤ (Real.log 4 + 4) * ∑ n ∈ Finset.range M, w n := hweighted
      _ ≤ (Real.log 4 + 4) * (1 + 1 / (σ - 1)) :=
        mul_le_mul_of_nonneg_left hweights hC

theorem norm_taoZetaLogDerivative_real_le
    {σ : Real} (hσ : 1 < σ) :
    ‖taoZetaLogDerivative (σ : Complex)‖ ≤
      (Real.log 4 + 4) * (1 + 1 / (σ - 1)) := by
  have hσc : 1 < ((σ : Real) : Complex).re := by simpa using hσ
  rw [taoZetaLogDerivative_eq_vonMangoldtLSeries hσc]
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hσc
  unfold LSeries
  have hnorm := norm_tsum_le_tsum_norm hsum.norm
  apply hnorm.trans
  have hshift := hsum.norm.tsum_eq_zero_add
  rw [hshift]
  simp only [LSeries.term_zero, norm_zero, zero_add]
  have heq :
      (∑' n : Nat,
        ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : Complex))
          (σ : Complex) (n + 1)‖) =
      ∑' n : Nat, ArithmeticFunction.vonMangoldt (n + 1) *
        ((n + 1 : Nat) : Real) ^ (-σ) := by
    apply tsum_congr
    intro n
    rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero n)]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    rfl
  rw [heq]
  exact taoVonMangoldt_dirichlet_tsum_le hσ

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaRealCenterRepulsion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


/-- The zero-repulsion inequality with the real-frequency term handled
directly by Chebyshev's linear psi bound. Only the two high-frequency
centers require adjusted residual disks. -/
theorem three_div_gap_le_realCenter_and_adjustedResidualNorm
    {σ β t R1 R2 : Real} (hσ : 1 < σ)
    (hR1 : 0 < R1) (hR2 : 0 < R2)
    (hAvoid1 : ∀ z ∈ closedBall
      ((σ : Complex) + (t : Complex) * Complex.I) R1, z ≠ 1)
    (hAvoid2 : ∀ z ∈ closedBall
      ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) R2, z ≠ 1)
    (hβσ : β < σ)
    (hρzero : riemannZeta ((β : Complex) + (t : Complex) * Complex.I) = 0)
    (hρU : (β : Complex) + (t : Complex) * Complex.I ∈
      closedBall ((σ : Complex) + (t : Complex) * Complex.I) R1)
    (hhalf : 2 * (σ - β) ≤ R1)
    {E1 E2 : Complex}
    (h1 : taoZetaLogDerivative
          ((σ : Complex) + (t : Complex) * Complex.I) +
        taoZetaAdjustedReciprocalSum
          ((σ : Complex) + (t : Complex) * Complex.I) R1 = -E1)
    (h2 : taoZetaLogDerivative
          ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) +
        taoZetaAdjustedReciprocalSum
          ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) R2 = -E2) :
    3 / (σ - β) ≤
      3 * ((Real.log 4 + 4) * (1 + 1 / (σ - 1))) +
        4 * ‖E1‖ + ‖E2‖ := by
  let L0 := taoZetaLogDerivative (σ : Complex)
  let L1 := taoZetaLogDerivative ((σ : Complex) + (t : Complex) * Complex.I)
  let L2 := taoZetaLogDerivative
    ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)
  let S1 := taoZetaAdjustedReciprocalSum
    ((σ : Complex) + (t : Complex) * Complex.I) R1
  let S2 := taoZetaAdjustedReciprocalSum
    ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) R2
  have hcenter1 : 1 < ((σ : Complex) + (t : Complex) * Complex.I).re := by simp [hσ]
  have hcenter2 :
      1 < ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I).re := by simp [hσ]
  have hS2 : 0 ≤ S2.re := by
    exact re_taoZetaAdjustedReciprocalSum_nonneg hR2 hcenter2 hAvoid2
  have hkernelSum :
      (taoZetaAdjustedKernel
        ((σ : Complex) + (t : Complex) * Complex.I) R1
        ((β : Complex) + (t : Complex) * Complex.I)).re ≤ S1.re := by
    exact re_taoZetaAdjustedReciprocalSum_ge_kernel hR1 hcenter1
      hAvoid1 hρU hρzero
  have hkernel := three_div_four_mul_gap_le_re_taoZetaAdjustedKernel
    (t := t) hR1 hβσ hhalf
  have htarget : 3 / (4 * (σ - β)) ≤ S1.re := hkernel.trans hkernelSum
  have hpos : 0 ≤ (3 * L0 + 4 * L1 + L2).re := by
    simpa only [L0, L1, L2] using taoZetaLogDerivative_three_four_one_nonneg σ t hσ
  have hcombo := four_mul_le_residual_norm_combination_of_three_four_one
    (L0 := L0) (L1 := L1) (L2 := L2)
    (S0 := 0) (S1 := S1) (S2 := S2)
    (E0 := -L0) (E1 := E1) (E2 := E2)
    hpos (by simp) (by simpa only [L1, S1] using h1)
    (by simpa only [L2, S2] using h2) (by simp) htarget hS2
  have hL0 : ‖L0‖ ≤ (Real.log 4 + 4) * (1 + 1 / (σ - 1)) := by
    simpa only [L0] using norm_taoZetaLogDerivative_real_le hσ
  have hbound :
      4 * (3 / (4 * (σ - β))) ≤
        3 * ((Real.log 4 + 4) * (1 + 1 / (σ - 1))) +
          4 * ‖E1‖ + ‖E2‖ := by
    calc
      _ ≤ 3 * ‖-L0‖ + 4 * ‖E1‖ + ‖E2‖ := hcombo
      _ ≤ 3 * ((Real.log 4 + 4) * (1 + 1 / (σ - 1))) +
          4 * ‖E1‖ + ‖E2‖ := by
        rw [norm_neg]
        gcongr
  calc
    3 / (σ - β) = 4 * (3 / (4 * (σ - β))) := by
      field_simp [sub_ne_zero.mpr (Ne.symm hβσ.ne)]
    _ ≤ _ := hbound

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaRightStripBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


theorem norm_taoZetaTerm_eq {σ t : Real} {n : Nat} (hn : 0 < n) :
    ‖taoZetaTerm σ t n‖ = (n : Real) ^ (-σ) := by
  unfold taoZetaTerm
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  change ‖(((n : Real) : Complex) ^
    (-((σ : Complex) + (t : Complex) * Complex.I)))‖ = (n : Real) ^ (-σ)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hnR]
  simp

theorem norm_taoZetaDirichletPrefix_le_one_add_log
    (σ t : Real) (hσ : 1 ≤ σ) (N : Nat) (hN : 2 ≤ N) :
    ‖∑ n ∈ Finset.Ico 1 N, taoZetaTerm σ t n‖ ≤
      1 + Real.log N := by
  have hterm (n : Nat) (hn : n ∈ Finset.Ico 1 N) :
      ‖taoZetaTerm σ t n‖ ≤ 1 / (n : Real) := by
    have hnpos : 0 < n := (Finset.mem_Ico.mp hn).1
    rw [norm_taoZetaTerm_eq hnpos]
    have hn1 : (1 : Real) ≤ n := by exact_mod_cast hnpos
    calc
      (n : Real) ^ (-σ) ≤ (n : Real) ^ (-1 : Real) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = 1 / (n : Real) := by rw [Real.rpow_neg_one, one_div]
  calc
    ‖∑ n ∈ Finset.Ico 1 N, taoZetaTerm σ t n‖ ≤
        ∑ n ∈ Finset.Ico 1 N, ‖taoZetaTerm σ t n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico 1 N, 1 / (n : Real) := by
      exact Finset.sum_le_sum hterm
    _ = (harmonic (N - 1) : Real) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      apply Finset.sum_congr rfl
      intro n _hn
      simp only [one_div, Nat.cast_add, Nat.cast_one, add_comm]
    _ ≤ 1 + Real.log ((N - 1 : Nat) : Real) := by
      exact harmonic_le_one_add_log (N - 1)
    _ ≤ 1 + Real.log N := by
      gcongr
      · exact_mod_cast (show 0 < N - 1 by omega)
      · exact_mod_cast (show N - 1 ≤ N by omega)

/-- A uniform elementary zeta bound immediately to the right of the
critical line, retaining the exact Euler correction and remainder. -/
theorem riemannZeta_norm_le_right_strip_harmonic
    (σ t : Real) (hσ : 1 ≤ σ) (ht : t ≠ 0)
    (N : Nat) (hN : 2 ≤ N) :
    ‖riemannZeta ((σ : Complex) + (t : Complex) * Complex.I)‖ ≤
      1 + Real.log N +
        (N : Real) ^ (1 - σ) /
          ‖((σ : Complex) + (t : Complex) * Complex.I) - 1‖ +
        ‖(σ : Complex) + (t : Complex) * Complex.I‖ *
          (N : Real) ^ (-σ) * (1 + 1 / σ) := by
  have hbase := riemannZeta_norm_le_partial_add_correction_add_error
    σ t (by linarith) ht N (by omega)
  exact hbase.trans (add_le_add (add_le_add
    (norm_taoZetaDirichletPrefix_le_one_add_log σ t hσ N hN) le_rfl) le_rfl)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaPoleRemoved -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Metric Topology


def taoZetaPoleRemoved : Complex → Complex :=
  Function.update (fun s => (s - 1) * riemannZeta s) 1 1

@[simp] theorem taoZetaPoleRemoved_one : taoZetaPoleRemoved 1 = 1 := by
  simp [taoZetaPoleRemoved]

theorem taoZetaPoleRemoved_of_ne_one {s : Complex} (hs : s ≠ 1) :
    taoZetaPoleRemoved s = (s - 1) * riemannZeta s := by
  simp [taoZetaPoleRemoved, hs]

theorem continuousAt_taoZetaPoleRemoved_one :
    ContinuousAt taoZetaPoleRemoved 1 := by
  apply continuousAt_update_same.mpr
  simpa only using riemannZeta_residue_one

theorem analyticAt_taoZetaPoleRemoved_one :
    AnalyticAt Complex taoZetaPoleRemoved 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hs
    have hEq : taoZetaPoleRemoved =ᶠ[nhds s]
        (fun z => (z - 1) * riemannZeta z) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
      exact taoZetaPoleRemoved_of_ne_one hz
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hs1)).congr_of_eventuallyEq hEq
  · exact continuousAt_taoZetaPoleRemoved_one

theorem taoZetaLogDerivative_eq_inv_sub_logDeriv_poleRemoved
    {s : Complex} (hsre : 1 < s.re) :
    taoZetaLogDerivative s = 1 / (s - 1) - logDeriv taoZetaPoleRemoved s := by
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hsre
  have hzeta : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hsre
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hEq : taoZetaPoleRemoved =ᶠ[nhds s]
      (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
    exact taoZetaPoleRemoved_of_ne_one hz
  have hval := hEq.self_of_nhds
  have hderiv := hEq.deriv_eq
  have hmul := logDeriv_mul s hsub hzeta
    (differentiableAt_id.sub_const 1) (differentiableAt_riemannZeta hs1)
  have hlinear : logDeriv (fun z : Complex => z - 1) s = 1 / (s - 1) := by
    unfold logDeriv
    simp only [Pi.div_apply]
    rw [deriv_sub_const, show deriv (fun z : Complex => z) s = 1 by
      simpa using (deriv_id (x := s))]
  have hmul' : logDeriv (fun z => (z - 1) * riemannZeta z) s =
      1 / (s - 1) + logDeriv riemannZeta s := by
    simpa only [id_eq, hlinear] using! hmul
  have hlogEq : logDeriv taoZetaPoleRemoved s =
      logDeriv (fun z => (z - 1) * riemannZeta z) s := by
    unfold logDeriv
    simp only [Pi.div_apply]
    rw [hderiv, hval]
  rw [hlogEq, hmul']
  unfold taoZetaLogDerivative logDeriv
  simp only [Pi.div_apply]
  ring

theorem continuousAt_logDeriv_taoZetaPoleRemoved_one :
    ContinuousAt (logDeriv taoZetaPoleRemoved) 1 := by
  have hAn := analyticAt_taoZetaPoleRemoved_one
  unfold logDeriv
  exact hAn.deriv.continuousAt.div hAn.continuousAt (by simp)

theorem exists_local_norm_logDeriv_taoZetaPoleRemoved_bound :
    ∃ δ B : Real, 0 < δ ∧ 0 ≤ B ∧
      ∀ s : Complex, dist s 1 < δ → ‖logDeriv taoZetaPoleRemoved s‖ ≤ B := by
  have hevent : ∀ᶠ s : Complex in nhds 1,
      dist (logDeriv taoZetaPoleRemoved s)
        (logDeriv taoZetaPoleRemoved 1) < 1 :=
    continuousAt_logDeriv_taoZetaPoleRemoved_one
      (ball_mem_nhds _ (by norm_num : (0 : Real) < 1))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let B : Real := ‖logDeriv taoZetaPoleRemoved 1‖ + 1
  refine ⟨δ, B, hδ, by unfold B; positivity, fun s hs => ?_⟩
  have hdist := hball hs
  unfold B
  have htri := norm_le_norm_add_norm_sub' (logDeriv taoZetaPoleRemoved s)
    (logDeriv taoZetaPoleRemoved 1)
  rw [dist_eq_norm] at hdist
  linarith

/-- Sharp pole coefficient: sufficiently close to one from the right,
the real logarithmic derivative is at most `9/8` times the pole term. -/
theorem exists_norm_taoZetaLogDerivative_real_le_nine_eighth :
    ∃ δ : Real, 0 < δ ∧ ∀ σ : Real, 1 < σ → σ - 1 < δ →
      ‖taoZetaLogDerivative (σ : Complex)‖ ≤ 9 / (8 * (σ - 1)) := by
  obtain ⟨δ₀, B, hδ₀, hB, hlocal⟩ :=
    exists_local_norm_logDeriv_taoZetaPoleRemoved_bound
  let δ : Real := min δ₀ (1 / (8 * (B + 1)))
  have hB1 : 0 < B + 1 := by linarith
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨δ, hδ, fun σ hσ hσδ => ?_⟩
  have hgap : 0 < σ - 1 := by linarith
  have hdist : dist ((σ : Complex)) 1 < δ₀ := by
    rw [Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hgap]
    exact hσδ.trans_le (min_le_left _ _)
  have hres := hlocal (σ : Complex) hdist
  have hδsmall : σ - 1 < 1 / (8 * (B + 1)) :=
    hσδ.trans_le (min_le_right _ _)
  have hBsmall : B * (σ - 1) ≤ 1 / 8 := by
    have hmul := mul_lt_mul_of_pos_right hδsmall hB1
    have hBfac : B ≤ B + 1 := by linarith
    have hgap0 := hgap.le
    have := mul_le_mul_of_nonneg_right hBfac hgap0
    have hcalc : (B + 1) * (1 / (8 * (B + 1))) = 1 / 8 := by
      field_simp [hB1.ne']
    rw [mul_comm (1 / (8 * (B + 1))) (B + 1), hcalc] at hmul
    linarith
  have hexact := taoZetaLogDerivative_eq_inv_sub_logDeriv_poleRemoved
    (s := (σ : Complex)) (by simpa using hσ)
  have hinvnorm : ‖(1 : Complex) / ((σ : Complex) - 1)‖ = 1 / (σ - 1) := by
    rw [Complex.norm_div, norm_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgap]
  have hnorm := norm_sub_le ((1 : Complex) / ((σ : Complex) - 1))
    (logDeriv taoZetaPoleRemoved (σ : Complex))
  rw [← hexact, hinvnorm] at hnorm
  have hupper : ‖taoZetaLogDerivative (σ : Complex)‖ ≤ 1 / (σ - 1) + B :=
    hnorm.trans (add_le_add_right hres _)
  have htarget : 1 / (σ - 1) + B ≤ 9 / (8 * (σ - 1)) := by
    apply (le_div_iff₀ (by positivity : 0 < 8 * (σ - 1))).2
    have hgapInv : (σ - 1) * (1 / (σ - 1)) = 1 := by field_simp
    nlinarith
  exact hupper.trans htarget

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaSharpRealCenterRepulsion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


theorem fifteen_div_four_gap_le_sharpRealCenter_and_adjustedResidualNorm
    {σ β t R1 R2 : Real} (hσ : 1 < σ)
    (hR1 : 0 < R1) (hR2 : 0 < R2)
    (hAvoid1 : ∀ z ∈ closedBall
      ((σ : Complex) + (t : Complex) * Complex.I) R1, z ≠ 1)
    (hAvoid2 : ∀ z ∈ closedBall
      ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) R2, z ≠ 1)
    (hβσ : β < σ)
    (hρzero : riemannZeta ((β : Complex) + (t : Complex) * Complex.I) = 0)
    (hρU : (β : Complex) + (t : Complex) * Complex.I ∈
      closedBall ((σ : Complex) + (t : Complex) * Complex.I) R1)
    (hquarter : 4 * (σ - β) ≤ R1)
    (hL0 : ‖taoZetaLogDerivative (σ : Complex)‖ ≤ 9 / (8 * (σ - 1)))
    {E1 E2 : Complex}
    (h1 : taoZetaLogDerivative
          ((σ : Complex) + (t : Complex) * Complex.I) +
        taoZetaAdjustedReciprocalSum
          ((σ : Complex) + (t : Complex) * Complex.I) R1 = -E1)
    (h2 : taoZetaLogDerivative
          ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) +
        taoZetaAdjustedReciprocalSum
          ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) R2 = -E2) :
    15 / (4 * (σ - β)) ≤
      27 / (8 * (σ - 1)) + 4 * ‖E1‖ + ‖E2‖ := by
  let L0 := taoZetaLogDerivative (σ : Complex)
  let L1 := taoZetaLogDerivative ((σ : Complex) + (t : Complex) * Complex.I)
  let L2 := taoZetaLogDerivative
    ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I)
  let S1 := taoZetaAdjustedReciprocalSum
    ((σ : Complex) + (t : Complex) * Complex.I) R1
  let S2 := taoZetaAdjustedReciprocalSum
    ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I) R2
  have hcenter1 : 1 < ((σ : Complex) + (t : Complex) * Complex.I).re := by simp [hσ]
  have hcenter2 :
      1 < ((σ : Complex) + ((2 * t : Real) : Complex) * Complex.I).re := by simp [hσ]
  have hS2 : 0 ≤ S2.re :=
    re_taoZetaAdjustedReciprocalSum_nonneg hR2 hcenter2 hAvoid2
  have hkernelSum :
      (taoZetaAdjustedKernel
        ((σ : Complex) + (t : Complex) * Complex.I) R1
        ((β : Complex) + (t : Complex) * Complex.I)).re ≤ S1.re :=
    re_taoZetaAdjustedReciprocalSum_ge_kernel hR1 hcenter1 hAvoid1 hρU hρzero
  have hkernel := fifteen_div_sixteen_mul_gap_le_re_taoZetaAdjustedKernel
    (t := t) hR1 hβσ hquarter
  have htarget : 15 / (16 * (σ - β)) ≤ S1.re := hkernel.trans hkernelSum
  have hpos : 0 ≤ (3 * L0 + 4 * L1 + L2).re := by
    simpa only [L0, L1, L2] using taoZetaLogDerivative_three_four_one_nonneg σ t hσ
  have hcombo := four_mul_le_residual_norm_combination_of_three_four_one
    (L0 := L0) (L1 := L1) (L2 := L2)
    (S0 := 0) (S1 := S1) (S2 := S2)
    (E0 := -L0) (E1 := E1) (E2 := E2)
    hpos (by simp) (by simpa only [L1, S1] using h1)
    (by simpa only [L2, S2] using h2) (by simp) htarget hS2
  have hL0' : ‖L0‖ ≤ 9 / (8 * (σ - 1)) := by simpa only [L0] using hL0
  have hbound :
      4 * (15 / (16 * (σ - β))) ≤
        27 / (8 * (σ - 1)) + 4 * ‖E1‖ + ‖E2‖ := by
    calc
      _ ≤ 3 * ‖-L0‖ + 4 * ‖E1‖ + ‖E2‖ := hcombo
      _ ≤ 3 * (9 / (8 * (σ - 1))) + 4 * ‖E1‖ + ‖E2‖ := by
        rw [norm_neg]
        gcongr
      _ = 27 / (8 * (σ - 1)) + 4 * ‖E1‖ + ‖E2‖ := by ring
  calc
    15 / (4 * (σ - β)) = 4 * (15 / (16 * (σ - β))) := by
      field_simp [sub_ne_zero.mpr (Ne.symm hβσ.ne)]
      norm_num
    _ ≤ _ := hbound

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaRightLogSq -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The elementary Euler truncation also gives a uniform log-squared
bound immediately to the right of one, with no singular loss as the
real part approaches one at nonzero height. -/
theorem riemannZeta_norm_le_right_log_sq
    (y α : Real) (hU4 : 4 ≤ taoLogFrequency y)
    (hlog1 : 1 ≤ Real.log (taoLogFrequency y))
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2) :
    ‖riemannZeta ((α : Complex) + (y : Complex) * Complex.I)‖ ≤
      (2 : Real) ^ 10 * (Real.log (taoLogFrequency y)) ^ 2 := by
  let U : Real := taoLogFrequency y
  let N : Nat := Nat.ceil (U ^ 2)
  have hUpos : 0 < U := by unfold U; exact taoLogFrequency_pos (by
    intro hy
    subst y
    norm_num [taoLogFrequency] at hU4)
  have hU2nonneg : 0 ≤ U ^ 2 := sq_nonneg U
  have hNlow : U ^ 2 ≤ (N : Real) := by
    unfold N
    exact Nat.le_ceil _
  have hN2 : 2 ≤ N := by
    have hfour : (4 : Real) ≤ U ^ 2 := by nlinarith
    have hN4 : 4 ≤ N := by exact_mod_cast hfour.trans hNlow
    omega
  have hNup : (N : Real) < U ^ 2 + 1 := by
    unfold N
    exact Nat.ceil_lt_add_one hU2nonneg
  have hyne : y ≠ 0 := by
    intro hy
    subst y
    norm_num [U, taoLogFrequency] at hU4
  have hbase := riemannZeta_norm_le_right_strip_harmonic α y hα1 hyne N hN2
  have hlogN : Real.log N ≤ 3 * Real.log U := by
    have hNU : (N : Real) ≤ 2 * U ^ 2 := by
      have hU1 : 1 ≤ U ^ 2 := by nlinarith
      linarith
    calc
      Real.log N ≤ Real.log (2 * U ^ 2) :=
        Real.log_le_log (by positivity : (0 : Real) < N) hNU
      _ = Real.log 2 + 2 * Real.log U := by
        rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) (pow_ne_zero 2 hUpos.ne'),
          Real.log_pow]
        norm_num
      _ ≤ 3 * Real.log U := by
        have hlog2 : Real.log 2 ≤ Real.log U :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith
  have hcorrectionPower : (N : Real) ^ (1 - α) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
  have himag : |y| = (2 * Real.pi) * U := by
    unfold U taoLogFrequency
    field_simp [Real.pi_ne_zero]
  have hden : (2 * Real.pi) * U ≤
      ‖((α : Complex) + (y : Complex) * Complex.I) - 1‖ := by
    have him : |y| ≤ ‖((α : Complex) + (y : Complex) * Complex.I) - 1‖ := by
      convert Complex.abs_im_le_norm
        (((α : Complex) + (y : Complex) * Complex.I) - 1) using 1 <;> simp
    simpa only [himag] using him
  have hden1 : 1 ≤
      ‖((α : Complex) + (y : Complex) * Complex.I) - 1‖ := by
    have hmul := mul_le_mul_of_nonneg_left hU4
      (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith [Real.pi_gt_three]
  have hcorrection :
      (N : Real) ^ (1 - α) /
        ‖((α : Complex) + (y : Complex) * Complex.I) - 1‖ ≤ 1 := by
    apply (div_le_one₀ (by positivity :
      0 < ‖((α : Complex) + (y : Complex) * Complex.I) - 1‖)).2
    exact hcorrectionPower.trans hden1
  have hsNorm : ‖(α : Complex) + (y : Complex) * Complex.I‖ ≤ 10 * U := by
    calc
      _ ≤ ‖(α : Complex)‖ + ‖(y : Complex) * Complex.I‖ := norm_add_le _ _
      _ = |α| + |y| := by simp
      _ ≤ 2 + |y| := by
        have hα0 : 0 ≤ α := by linarith
        rw [abs_of_nonneg hα0]
        linarith
      _ ≤ 10 * U := by
        rw [himag]
        have hpi := Real.pi_le_four
        nlinarith
  have hNinv : (N : Real) ^ (-α) ≤ 1 / U ^ 2 := by
    have hNpos : 0 < (N : Real) := by positivity
    have hpow1 : (N : Real) ^ (-α) ≤ (N : Real) ^ (-1 : Real) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
        (by linarith)
    calc
      _ ≤ (N : Real) ^ (-1 : Real) := hpow1
      _ = 1 / (N : Real) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / U ^ 2 := one_div_le_one_div_of_le (by positivity) hNlow
  have hreciprocal : 1 + 1 / α ≤ 2 := by
    have hinv : 1 / α ≤ 1 := (div_le_one (by linarith : 0 < α)).2 hα1
    linarith
  have herror :
      ‖(α : Complex) + (y : Complex) * Complex.I‖ *
        (N : Real) ^ (-α) * (1 + 1 / α) ≤ 5 := by
    have hUinv : 20 / U ≤ 5 := by
      apply (div_le_iff₀ hUpos).2
      nlinarith
    calc
      _ ≤ (10 * U) * (1 / U ^ 2) * 2 := by
        gcongr
      _ = 20 / U := by field_simp [hUpos.ne']; ring
      _ ≤ 5 := hUinv
  have hrough :
      ‖riemannZeta ((α : Complex) + (y : Complex) * Complex.I)‖ ≤
        7 + 3 * Real.log U := by
    calc
      _ ≤ 1 + Real.log N +
          (N : Real) ^ (1 - α) /
            ‖((α : Complex) + (y : Complex) * Complex.I) - 1‖ +
          ‖(α : Complex) + (y : Complex) * Complex.I‖ *
            (N : Real) ^ (-α) * (1 + 1 / α) := hbase
      _ ≤ 1 + (3 * Real.log U) + 1 + 5 := by linarith
      _ = 7 + 3 * Real.log U := by ring
  have hlogpos : 0 ≤ Real.log U := by linarith
  have hfinal : 7 + 3 * Real.log U ≤
      (2 : Real) ^ 10 * (Real.log U) ^ 2 := by
    have hlogSq : 1 ≤ (Real.log U) ^ 2 := one_le_pow₀ hlog1
    nlinarith
  simpa only [U] using hrough.trans hfinal

theorem riemannZeta_norm_le_two_sided_littlewood_log_sq
    (y α : Real)
    (hcond : TaoLittlewoodFinalFrequencyConditions (taoLogFrequency y))
    (hU4 : 4 ≤ taoLogFrequency y)
    (hlog1 : 1 ≤ Real.log (taoLogFrequency y))
    (hαlower : 1 - taoLittlewoodWidth (taoLogFrequency y)
      (taoLittlewoodR (taoLogFrequency y)) ≤ α)
    (hαupper : α ≤ 2) :
    ‖riemannZeta ((α : Complex) + (y : Complex) * Complex.I)‖ ≤
      (2 : Real) ^ 46 * (Real.log (taoLogFrequency y)) ^ 2 := by
  rcases le_total α 1 with hα1 | hα1
  · exact riemannZeta_norm_le_littlewood_log_sq y α
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 hαlower hα1
  · have hright := riemannZeta_norm_le_right_log_sq y α hU4 hlog1 hα1 hαupper
    exact hright.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (sq_nonneg (Real.log (taoLogFrequency y))))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaDiskBoundary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Metric


def taoZeroFreeBaseRadius (T : Real) : Real :=
  Real.log (Real.log T) / (100 * Real.log T)

theorem taoZeroFreeBaseRadius_pos {T : Real} (hL : 1 < Real.log T) :
    0 < taoZeroFreeBaseRadius T := by
  unfold taoZeroFreeBaseRadius
  exact div_pos (Real.log_pos hL) (mul_pos (by norm_num) (by linarith))

theorem taoZeroFreeBaseRadius_quarter_le_one_div_four_hundred
    {T : Real} (hL : 1 < Real.log T)
    (hll : 1 ≤ Real.log (Real.log T)) :
    taoZeroFreeBaseRadius T / 4 ≤ 1 / 400 := by
  let L := Real.log T
  let l := Real.log L
  have hLpos : 0 < L := by unfold L; linarith
  have hlpos : 0 < l := by unfold l; linarith
  have hlogLle : l ≤ L := by
    have h := Real.log_le_sub_one_of_pos hLpos
    dsimp only [l]
    linarith
  unfold taoZeroFreeBaseRadius
  change l / (100 * L) / 4 ≤ 1 / 400
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (100 * L) * 4)
    (by norm_num : (0 : Real) < 400)).2
  nlinarith

theorem taoZeroFreeBaseRadius_le_littlewoodWidth
    {T : Real} (hT : 1 < T) (hL : 1 < Real.log T)
    (hll : 1 ≤ Real.log (Real.log T)) :
    taoZeroFreeBaseRadius T ≤
      taoLittlewoodWidth T (taoLittlewoodR T) := by
  let L := Real.log T
  let l := Real.log L
  have hLp : 0 < L := by unfold L; linarith
  have hlp : 0 < l := by unfold l; linarith
  have hx0 : 0 ≤ 8 * L / l := by positivity
  have hRlt : (taoLittlewoodR T : Real) < 8 * L / l + 1 := by
    unfold taoLittlewoodR
    simpa only [L, l] using Nat.ceil_lt_add_one hx0
  have hRle : (taoLittlewoodR T : Real) ≤ 9 * L := by
    have hdiv : 8 * L / l ≤ 8 * L := by
      exact div_le_self (by positivity) hll
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)
    norm_num at h
    exact h
  have hden : (taoLittlewoodR T : Real) * Real.log 2 ≤ 100 * L := by
    have hmul := mul_le_mul hRle hlog2le (by positivity)
      (by positivity : (0 : Real) ≤ 9 * L)
    nlinarith
  have hRone := taoLittlewoodR_one hT hL
  have hdenpos : 0 < (taoLittlewoodR T : Real) * Real.log 2 :=
    mul_pos (by exact_mod_cast hRone) hlog2
  unfold taoZeroFreeBaseRadius taoLittlewoodWidth
  exact div_le_div_of_nonneg_left hlp.le hdenpos hden

theorem exists_taoZeroFreeRadius
    (c : Complex) {T : Real} (hL : 1 < Real.log T) :
    ∃ R ∈ Set.Ioo (taoZeroFreeBaseRadius T / 8)
        (taoZeroFreeBaseRadius T / 4),
      ∀ ρ : Complex, riemannZeta ρ = 0 → dist ρ c ≠ R := by
  have hq := taoZeroFreeBaseRadius_pos hL
  exact exists_zetaZeroFreeSphereRadius c (by linarith)

theorem closedBall_avoids_one_of_radius_lt_abs_imaginary
    {σ t R : Real} (hR : R < |t|) :
    ∀ z ∈ closedBall ((σ : Complex) + (t : Complex) * Complex.I) R,
      z ≠ 1 := by
  intro z hz hzone
  subst z
  have him := Complex.abs_im_le_norm
    ((1 : Complex) - ((σ : Complex) + (t : Complex) * Complex.I))
  have hdist := mem_closedBall.mp hz
  rw [Complex.dist_eq] at hdist
  have him' : |t| ≤
      ‖(1 : Complex) - ((σ : Complex) + (t : Complex) * Complex.I)‖ := by
    convert him using 1 <;> simp
  linarith

theorem abs_re_sub_le_dist (z c : Complex) :
    |z.re - c.re| ≤ dist z c := by
  rw [Complex.dist_eq]
  simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z - c)

theorem riemannZeta_norm_le_on_littlewood_disk_sphere
    {t σ R T : Real}
    (hTpos : 0 < T) (hlogT : 0 ≤ Real.log T)
    (hσlower : 1 ≤ σ) (hσupper : σ ≤ 3 / 2)
    (hRpos : 0 < R) (hRhalf : R ≤ 1 / 2)
    (hconditions : ∀ z ∈ sphere
      ((σ : Complex) + (t : Complex) * Complex.I) R,
      TaoLittlewoodFinalFrequencyConditions (taoLogFrequency z.im))
    (hfrequency4 : ∀ z ∈ sphere
      ((σ : Complex) + (t : Complex) * Complex.I) R,
      4 ≤ taoLogFrequency z.im)
    (hfrequencyLog : ∀ z ∈ sphere
      ((σ : Complex) + (t : Complex) * Complex.I) R,
      1 ≤ Real.log (taoLogFrequency z.im))
    (hwidth : ∀ z ∈ sphere
      ((σ : Complex) + (t : Complex) * Complex.I) R,
      R ≤ taoLittlewoodWidth (taoLogFrequency z.im)
        (taoLittlewoodR (taoLogFrequency z.im)))
    (hlogCompare : ∀ z ∈ sphere
      ((σ : Complex) + (t : Complex) * Complex.I) R,
      Real.log (taoLogFrequency z.im) ≤ 2 * Real.log T) :
    ∀ z ∈ sphere ((σ : Complex) + (t : Complex) * Complex.I) R,
      ‖riemannZeta z‖ ≤ (2 : Real) ^ 48 * (Real.log T) ^ 2 := by
  intro z hz
  let c : Complex := (σ : Complex) + (t : Complex) * Complex.I
  have hdist : dist z c = R := mem_sphere.mp hz
  have hre := abs_re_sub_le_dist z c
  rw [hdist] at hre
  have hcre : c.re = σ := by simp [c]
  have hzlower : 1 - R ≤ z.re := by
    rw [hcre] at hre
    have habs := (abs_le.mp hre).1
    linarith
  have hzupper : z.re ≤ 2 := by
    rw [hcre] at hre
    have habs := (abs_le.mp hre).2
    linarith
  have hlower : 1 - taoLittlewoodWidth (taoLogFrequency z.im)
      (taoLittlewoodR (taoLogFrequency z.im)) ≤ z.re := by
    linarith [hwidth z hz]
  have hpoint := riemannZeta_norm_le_two_sided_littlewood_log_sq
    z.im z.re (hconditions z hz) (hfrequency4 z hz) (hfrequencyLog z hz)
    hlower hzupper
  have hzrepr : ((z.re : Complex) + (z.im : Complex) * Complex.I) = z := by
    apply Complex.ext <;> simp
  rw [hzrepr] at hpoint
  have hlogsq : (Real.log (taoLogFrequency z.im)) ^ 2 ≤
      (2 * Real.log T) ^ 2 := by
    exact pow_le_pow_left₀ (Real.log_nonneg (by
      have := hfrequency4 z hz
      linarith)) (hlogCompare z hz) 2
  calc
    ‖riemannZeta z‖ ≤ (2 : Real) ^ 46 *
        (Real.log (taoLogFrequency z.im)) ^ 2 := hpoint
    _ ≤ (2 : Real) ^ 46 * (2 * Real.log T) ^ 2 :=
      mul_le_mul_of_nonneg_left hlogsq (by positivity)
    _ = (2 : Real) ^ 48 * (Real.log T) ^ 2 := by norm_num; ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.TaoZetaNearbyFrequency -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter Metric Topology


theorem abs_taoLogFrequency_sub_le_dist_imaginary_centers
    (z : Complex) (σ t : Real) :
    |taoLogFrequency z.im - taoLogFrequency t| ≤
      dist z ((σ : Complex) + (t : Complex) * Complex.I) := by
  have habs : |(|z.im| - |t|)| ≤ |z.im - t| := abs_abs_sub_abs_le_abs_sub _ _
  have htwoPi : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hdiv : |(|z.im| - |t|)| / (2 * Real.pi) ≤ |z.im - t| := by
    calc
      _ ≤ |z.im - t| / (2 * Real.pi) :=
        div_le_div_of_nonneg_right habs (by positivity)
      _ ≤ |z.im - t| := div_le_self (abs_nonneg _) htwoPi
  have him : |z.im - t| ≤
      ‖z - ((σ : Complex) + (t : Complex) * Complex.I)‖ := by
    have h := Complex.abs_im_le_norm
      (z - ((σ : Complex) + (t : Complex) * Complex.I))
    convert h using 1 <;> simp
  unfold taoLogFrequency
  rw [← sub_div]
  rw [abs_div]
  have hdenabs : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by positivity)
  rw [hdenabs]
  rw [Complex.dist_eq]
  exact hdiv.trans him

theorem taoZeroFreeBaseRadius_quarter_le_of_near
    {T U : Real} (hT4 : 4 ≤ T)
    (hUlow : T - 1 ≤ U) (hUhigh : U ≤ T + 1)
    (hlogT : 2 * Real.log 2 ≤ Real.log T)
    (hloglogT : 2 * Real.log 2 ≤ Real.log (Real.log T))
    (hloglogU : 1 ≤ Real.log (Real.log U)) :
    taoZeroFreeBaseRadius T / 4 ≤ taoZeroFreeBaseRadius U := by
  let L := Real.log T
  let M := Real.log U
  let l := Real.log L
  let m := Real.log M
  have hTpos : 0 < T := by linarith
  have hUpos : 0 < U := by linarith
  have hTtwo : T / 2 ≤ U := by linarith
  have hUtwo : U ≤ 2 * T := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := by unfold L; exact Real.log_pos (by linarith)
  have hMpos : 0 < M := by
    unfold M
    exact Real.log_pos (by linarith)
  have hlpos : 0 < l := by unfold l; linarith
  have hmpos : 0 < m := by unfold m; linarith
  have hMlower : L / 2 ≤ M := by
    have hlogDiv : Real.log (T / 2) = L - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hTpos) (by norm_num : (2 : Real) ≠ 0)]
    have hmono := Real.log_le_log (by positivity : 0 < T / 2) hTtwo
    rw [hlogDiv] at hmono
    dsimp only [L, M]
    linarith
  have hMupper : M ≤ 2 * L := by
    have hlogMul : Real.log (2 * T) = Real.log 2 + L := by
      rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) (ne_of_gt hTpos)]
    have hmono := Real.log_le_log hUpos hUtwo
    rw [hlogMul] at hmono
    dsimp only [L, M]
    linarith
  have hmlower : l / 2 ≤ m := by
    have hlogDiv : Real.log (L / 2) = l - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hLpos) (by norm_num : (2 : Real) ≠ 0)]
    have hmono := Real.log_le_log (by positivity : 0 < L / 2) hMlower
    rw [hlogDiv] at hmono
    dsimp only [l, m]
    linarith
  have hprod : l * M ≤ 4 * m * L := by
    calc
      l * M ≤ l * (2 * L) := mul_le_mul_of_nonneg_left hMupper hlpos.le
      _ ≤ (2 * m) * (2 * L) := by
        have hlm : l ≤ 2 * m := by linarith
        exact mul_le_mul hlm le_rfl (by positivity) (by positivity)
      _ = 4 * m * L := by ring
  unfold taoZeroFreeBaseRadius
  dsimp only [L, M, l, m] at *
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (100 * L) * 4)
    (by positivity : 0 < 100 * M)).2
  nlinarith

theorem eventually_taoNearbyFrequencyConditions :
    ∀ᶠ T : Real in atTop,
      ∀ U ∈ Set.Icc (T - 1) (T + 1),
        TaoLittlewoodFinalFrequencyConditions U ∧
        4 ≤ U ∧
        1 ≤ Real.log U ∧
        taoZeroFreeBaseRadius T / 4 ≤
          taoLittlewoodWidth U (taoLittlewoodR U) ∧
        Real.log U ≤ 2 * Real.log T := by
  obtain ⟨Tf, hTf⟩ := exists_taoLittlewood_final_frequency_threshold
  have hlog : ∀ᶠ T : Real in atTop, 2 * Real.log 2 ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2)
  have hloglog : ∀ᶠ T : Real in atTop,
      2 * Real.log 2 ≤ Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (2 * Real.log 2)
  have hshift : Tendsto (fun T : Real => T - 1) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b + 1)] with T hT
    linarith
  have hlogShift : ∀ᶠ T : Real in atTop, 1 ≤ Real.log (T - 1) :=
    (Real.tendsto_log_atTop.comp hshift).eventually_ge_atTop 1
  have hloglogShift : ∀ᶠ T : Real in atTop,
      1 ≤ Real.log (Real.log (T - 1)) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hshift)).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop (Tf + 1), eventually_ge_atTop 5,
    hlog, hloglog, hlogShift, hloglogShift] with T hTfT hT5 hLT hllT hLs hlls
  intro U hU
  have hUlow := hU.1
  have hUhigh := hU.2
  have hTfU : Tf ≤ U := by linarith
  have hU4 : 4 ≤ U := by linarith
  have hlogU : 1 ≤ Real.log U := by
    exact hLs.trans (Real.log_le_log (by linarith : 0 < T - 1) hUlow)
  have hloglogU : 1 ≤ Real.log (Real.log U) := by
    have hlogMono : Real.log (T - 1) ≤ Real.log U :=
      Real.log_le_log (by linarith : 0 < T - 1) hUlow
    exact hlls.trans (Real.log_le_log (by linarith) hlogMono)
  have hT1 : 1 < T := by linarith
  have hU1 : 1 < U := by linarith
  have hlogUstrict : 1 < Real.log U := by
    have hlogUpos : 0 < Real.log U := by linarith
    have hexp := Real.exp_le_exp.mpr hloglogU
    rw [Real.exp_log hlogUpos] at hexp
    have honeExp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    linarith
  have hbaseCompare := taoZeroFreeBaseRadius_quarter_le_of_near
    (by linarith : 4 ≤ T) hUlow hUhigh hLT hllT hloglogU
  have hwidthU := taoZeroFreeBaseRadius_le_littlewoodWidth hU1
    hlogUstrict hloglogU
  have hlogCompare : Real.log U ≤ 2 * Real.log T := by
    have hUtwo : U ≤ 2 * T := by linarith
    have hmono := Real.log_le_log (by linarith : 0 < U) hUtwo
    rw [Real.log_mul (by norm_num : (2 : Real) ≠ 0) (by linarith : T ≠ 0)] at hmono
    have hlog2le : Real.log 2 ≤ Real.log T := by linarith
    linarith
  exact ⟨hTf U hTfU, hU4, hlogU, hbaseCompare.trans hwidthU, hlogCompare⟩

theorem exists_taoNearbyFrequencyThreshold :
    ∃ T₀ : Real, ∀ T U, T₀ ≤ T → U ∈ Set.Icc (T - 1) (T + 1) →
      TaoLittlewoodFinalFrequencyConditions U ∧
      4 ≤ U ∧ 1 ≤ Real.log U ∧
      taoZeroFreeBaseRadius T / 4 ≤
        taoLittlewoodWidth U (taoLittlewoodR U) ∧
      Real.log U ≤ 2 * Real.log T := by
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 eventually_taoNearbyFrequencyConditions
  exact ⟨T₀, fun T U hT hU => hT₀ T hT U hU⟩

end

end Erdos1212Kernel
end
