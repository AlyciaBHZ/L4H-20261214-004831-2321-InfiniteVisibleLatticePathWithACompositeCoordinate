import Erdos1212Kernel.Part000
import Erdos1212Kernel.Part001
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Instances.NNReal.Lemmas

/- Erdos1212Kernel.RenewalKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter Topology

/-!
The abstract positive-renewal layer of the contour route.

This file deliberately does not postulate that the concrete Erdős 1212
contours satisfy these hypotheses.  That semantic binding is a separate open
obligation.  What is closed here is the analytic implication: once the
contour masses have the stated positive geometric domination and the escape
event is dominated by their tails, escape mass tends to zero.
-/

/-- Total repeat ratio from the finite and large-prime pieces. -/
def repeatRatio (smallRepeat largeRepeat : NNReal) : NNReal :=
  smallRepeat + largeRepeat

/-- The strict certificate margins combine to a genuinely subcritical ratio. -/
theorem repeatRatio_lt_one
    {smallRepeat largeRepeat : NNReal}
    (hsmall : smallRepeat < (933 : NNReal) / 1000)
    (hlarge : largeRepeat < (67 : NNReal) / 1000) :
    repeatRatio smallRepeat largeRepeat < 1 := by
  calc
    repeatRatio smallRepeat largeRepeat = smallRepeat + largeRepeat := rfl
    _ < (933 : NNReal) / 1000 + (67 : NNReal) / 1000 := add_lt_add hsmall hlarge
    _ = 1 := by norm_num

/-- Scalar majorant for `n` successive first-repeat renewals. -/
def renewalMajorant (freshBound ratio : NNReal) (n : Nat) : NNReal :=
  freshBound * ratio ^ n

theorem renewalMajorant_summable
    (freshBound ratio : NNReal) (hratio : ratio < 1) :
    Summable (renewalMajorant freshBound ratio) := by
  exact (NNReal.summable_geometric hratio).mul_left freshBound

/-- Mass outside the finite set of contour sizes `< M`. -/
noncomputable def tailMass (mass : Nat → NNReal) (M : Nat) : NNReal :=
  ∑' n : {n : Nat // n ∉ Finset.range M}, mass n

theorem tailMass_tendsto_zero (mass : Nat → NNReal) (_hmass : Summable mass) :
    Tendsto (tailMass mass) atTop (𝓝 0) := by
  exact
    (NNReal.tendsto_tsum_compl_atTop_zero mass).comp tendsto_finset_range

/-- All hypotheses supplied by the concrete contour/necklace encoding. -/
structure RenewalDomination where
  freshBound : NNReal
  smallRepeat : NNReal
  largeRepeat : NNReal
  renewalLayerMass : Nat → NNReal
  contourMass : Nat → NNReal
  smallRepeat_lt : smallRepeat < (933 : NNReal) / 1000
  largeRepeat_lt : largeRepeat < (67 : NNReal) / 1000
  renewalLayer_le : ∀ n,
    renewalLayerMass n ≤
      renewalMajorant freshBound (repeatRatio smallRepeat largeRepeat) n
  contour_partial_le : ∀ M,
    (∑ n ∈ Finset.range M, contourMass n) ≤ ∑' n, renewalLayerMass n

theorem RenewalDomination.repeat_lt_one (D : RenewalDomination) :
    repeatRatio D.smallRepeat D.largeRepeat < 1 :=
  repeatRatio_lt_one D.smallRepeat_lt D.largeRepeat_lt

theorem renewalLayerMass_summable (D : RenewalDomination) :
    Summable D.renewalLayerMass := by
  rw [← NNReal.summable_coe]
  apply Summable.of_nonneg_of_le
  · intro n
    exact (D.renewalLayerMass n).coe_nonneg
  · intro n
    exact_mod_cast D.renewalLayer_le n
  · exact NNReal.summable_coe.mpr <|
      renewalMajorant_summable D.freshBound
        (repeatRatio D.smallRepeat D.largeRepeat) D.repeat_lt_one

theorem contourMass_summable (D : RenewalDomination) :
    Summable D.contourMass :=
  NNReal.summable_of_sum_range_le D.contour_partial_le

/-- The exact tail-tightness conclusion needed by the no-escape route. -/
def NoEscape (escapeMass : Nat → NNReal) : Prop :=
  Tendsto escapeMass atTop (𝓝 0)

theorem noEscape_of_tail_domination
    (mass escapeMass : Nat → NNReal)
    (_hmass : Summable mass)
    (hdom : ∀ M, escapeMass M ≤ tailMass mass M) :
    NoEscape escapeMass := by
  change Tendsto escapeMass atTop (𝓝 0)
  have htail : Tendsto (tailMass mass) atTop (𝓝 0) :=
    tailMass_tendsto_zero mass _hmass
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact (not_lt_of_ge bot_le ha).elim
  · intro b hb
    have hev : ∀ᶠ M in atTop, tailMass mass M < b :=
      (tendsto_order.1 htail).2 b hb
    filter_upwards [hev] with M hM
    exact lt_of_le_of_lt (hdom M) hM

theorem noEscape_of_renewal
    (D : RenewalDomination)
    (escapeMass : Nat → NNReal)
    (hdom : ∀ M, escapeMass M ≤ tailMass D.contourMass M) :
    NoEscape escapeMass :=
  noEscape_of_tail_domination D.contourMass escapeMass
    (contourMass_summable D) hdom

end Erdos1212Kernel
end

/- Erdos1212Kernel.NoEscapeClosure -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter Topology

def AllSafeComponentsBounded : Prop :=
  forall start : LatticePoint, ¬ ArbitrarilyFarSafeReachable start

/-!
The exact last contradiction in the contour route.  `baselineDensity` is the
positive density retained from the infinite component of the full visible
lattice.  If every component after deleting prime--prime vertices were
bounded, every one of these roots would have to contribute to the escaping
contour tail.  A tail tending to zero is incompatible with that fixed
positive lower bound.
-/
structure ContourEscapeCriterion where
  baselineDensity : NNReal
  escapeMass : Nat -> NNReal
  baselinePositive : 0 < baselineDensity
  boundedComponentsForceEscape :
    AllSafeComponentsBounded -> forall cutoff,
      baselineDensity <= escapeMass cutoff

theorem fullClose_of_contour_noEscape (criterion : ContourEscapeCriterion)
    (hnoEscape : NoEscape criterion.escapeMass) :
    Erdos1212FullClose := by
  by_contra hfull
  have hbounded : AllSafeComponentsBounded := by
    intro start hreached
    exact hfull (fullClose_of_arbitrarily_far_safe_reachable start hreached)
  have heventually : ∀ᶠ cutoff in atTop,
      criterion.escapeMass cutoff < criterion.baselineDensity :=
    (tendsto_order.1 hnoEscape).2 _ criterion.baselinePositive
  obtain ⟨cutoff, hcutoff⟩ := heventually.exists
  exact (not_lt_of_ge
    (criterion.boundedComponentsForceEscape hbounded cutoff)) hcutoff

end Erdos1212Kernel
end

/- Erdos1212Kernel.RelativeBaselineClosure -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter Topology

/-!
An explicit sparse-baseline replacement for the Vardi-density endpoint.

The argument does not require a baseline of positive asymptotic density.
It is enough to exhibit, in each large box, a positive family of roots already
connected in the full visible lattice and to prove that the complete mass of
canonical bad separators is little-o of that family.  In the concrete route
the baseline consists of safe points below long prime columns and has order
`T^2 / log T`; retaining the root-prime condition makes the separator mass
of order at most `T^2 / log^2 T`.
-/

structure RelativeContourEscapeCriterion where
  baselineMass : Nat → NNReal
  escapeMass : Nat → NNReal
  baselinePositive :
    Filter.Eventually (fun T : Nat ↦ 0 < baselineMass T) atTop
  boundedComponentsForceEscape :
    AllSafeComponentsBounded → ∀ T, baselineMass T ≤ escapeMass T

def RelativeEscapeNegligible (criterion : RelativeContourEscapeCriterion) : Prop :=
  Tendsto
    (fun T ↦ criterion.escapeMass T / criterion.baselineMass T)
    atTop (nhds 0)

/--
If every safe component were bounded, the normalized escape mass would be at
least one on every sufficiently large box.  Relative negligibility forces it
below one, so an unbounded safe component exists and the finite-reachability
dictionary extracts the required infinite path.
-/
theorem fullClose_of_relativeContourEscape
    (criterion : RelativeContourEscapeCriterion)
    (hnegligible : RelativeEscapeNegligible criterion) :
    Erdos1212FullClose := by
  by_contra hfull
  have hbounded : AllSafeComponentsBounded := by
    intro start hreached
    exact hfull (fullClose_of_arbitrarily_far_safe_reachable start hreached)
  have hratioSmall :
      Filter.Eventually
        (fun T : Nat ↦
          criterion.escapeMass T / criterion.baselineMass T < 1)
        atTop :=
    (tendsto_order.1 hnegligible).2 1 zero_lt_one
  obtain ⟨T, hbase, hsmall⟩ :=
    (criterion.baselinePositive.and hratioSmall).exists
  have hratioLarge :
      1 ≤ criterion.escapeMass T / criterion.baselineMass T := by
    rw [le_div_iff₀ hbase]
    simpa using criterion.boundedComponentsForceEscape hbounded T
  exact (not_lt_of_ge hratioLarge) hsmall

end Erdos1212Kernel
end

/- Erdos1212Kernel.PrimeCorridorCriterion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter

/-!
The concrete relative-baseline criterion for the prime corridor.

The escape set at scale `N` is not an abstract mass.  It is exactly the finite
set of prime-corridor roots from which no safe path reaches arbitrarily far.
Thus, if every safe component is bounded, every corridor root belongs to this
set.  This file removes the freedom to choose a surrogate escape event at the
last analytic endpoint.
-/

noncomputable def boundedPrimeCorridorRoots (N : Nat) : Finset (Nat × Nat) := by
  classical
  exact (primeCorridorRoots N).filter fun r =>
    ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint r)

noncomputable def boundedPrimeCorridorRootMass (N : Nat) : NNReal :=
  (boundedPrimeCorridorRoots N).card

theorem boundedPrimeCorridorRoots_eq_of_all_bounded
    (hbounded : AllSafeComponentsBounded) (N : Nat) :
    boundedPrimeCorridorRoots N = primeCorridorRoots N := by
  classical
  apply Finset.filter_eq_self.mpr
  intro r _hr
  exact hbounded (primeCorridorPoint r)

noncomputable def primeCorridorEscapeCriterion :
    RelativeContourEscapeCriterion where
  baselineMass := primeCorridorBaselineScale
  escapeMass := boundedPrimeCorridorRootMass
  baselinePositive := primeCorridorBaselineScale_eventually_pos
  boundedComponentsForceEscape := by
    intro hbounded N
    rw [boundedPrimeCorridorRootMass, primeCorridorBaselineScale,
      boundedPrimeCorridorRoots_eq_of_all_bounded hbounded N]

@[simp] theorem primeCorridorEscapeCriterion_baselineMass (N : Nat) :
    primeCorridorEscapeCriterion.baselineMass N =
      primeCorridorBaselineScale N := rfl

@[simp] theorem primeCorridorEscapeCriterion_escapeMass (N : Nat) :
    primeCorridorEscapeCriterion.escapeMass N =
      boundedPrimeCorridorRootMass N := rfl

end Erdos1212Kernel
end

/- Erdos1212Kernel.PrimeCorridorHighBaseline -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter Topology

/-!
The high prime corridor used to keep the canonical separator away from the
height-one boundary.  Its height parameter satisfies
`ceil (N / 4) <= k <= floor (N / 2)`, so the lattice height `2 * k` is at
least `N / 2` while the family still has order `N^2 / log N`.
-/

def highCorridorHeights (N : Nat) : Finset Nat :=
  Finset.Icc (max 2 ((N + 3) / 4)) (N / 2)

def highPrimeCorridorRoots (N : Nat) : Finset (Nat × Nat) :=
  corridorPrimes N ×ˢ highCorridorHeights N

theorem highCorridorHeights_subset (N : Nat) :
    highCorridorHeights N ⊆ corridorHeights N := by
  intro k hk
  rw [highCorridorHeights, Finset.mem_Icc] at hk
  rw [corridorHeights, Finset.mem_Icc]
  exact ⟨le_trans (le_max_left _ _) hk.1, hk.2⟩

theorem highPrimeCorridorRoots_subset (N : Nat) :
    highPrimeCorridorRoots N ⊆ primeCorridorRoots N := by
  intro r hr
  rcases Finset.mem_product.mp hr with ⟨hp, hk⟩
  exact Finset.mem_product.mpr ⟨hp, highCorridorHeights_subset N hk⟩

theorem highPrimeCorridorPoint_safe {N : Nat} {r : Nat × Nat}
    (hr : r ∈ highPrimeCorridorRoots N) :
    SafePoint (primeCorridorPoint r) :=
  primeCorridorPoint_safe (highPrimeCorridorRoots_subset N hr)

theorem highCorridorHeights_card_eventually :
    ∀ᶠ N : Nat in atTop,
      (highCorridorHeights N).card =
        N / 2 + 1 - (N + 3) / 4 := by
  filter_upwards [eventually_ge_atTop 8] with N hN
  have hceil : 2 ≤ (N + 3) / 4 := by omega
  simp [highCorridorHeights, max_eq_right hceil]

theorem highCorridorHeights_eventually_lower :
    ∀ᶠ N : Nat in atTop,
      (N : Real) / 5 ≤ ((highCorridorHeights N).card : Real) := by
  filter_upwards [highCorridorHeights_card_eventually,
      eventually_ge_atTop 20] with N hcard hN
  have hnat : N / 5 + 1 ≤ (highCorridorHeights N).card := by
    rw [hcard]
    omega
  have hmod : N % 5 < 5 := Nat.mod_lt N (by omega)
  have hdecomp : N % 5 + 5 * (N / 5) = N := Nat.mod_add_div N 5
  have hmodReal : ((N % 5 : Nat) : Real) < 5 := by exact_mod_cast hmod
  have hdecompReal :
      ((N % 5 : Nat) : Real) + 5 * ((N / 5 : Nat) : Real) = (N : Real) := by
    exact_mod_cast hdecomp
  have hfloor : (N : Real) / 5 ≤ (N / 5 : Nat) + 1 := by
    nlinarith
  exact hfloor.trans (by exact_mod_cast hnat)

theorem highPrimeCorridorRoots_eventually_lower :
    ∀ᶠ N : Nat in atTop,
      (N : Real) ^ 2 / (60 * Real.log (N : Real)) ≤
        ((highPrimeCorridorRoots N).card : Real) := by
  filter_upwards [corridorPrimes_eventually_lower,
      highCorridorHeights_eventually_lower, eventually_ge_atTop 2000]
      with N hprime hheight hN
  have hNpos : 0 < (N : Real) := by positivity
  have hlogNpos : 0 < Real.log (N : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [show (highPrimeCorridorRoots N).card =
      (corridorPrimes N).card * (highCorridorHeights N).card by
        simp [highPrimeCorridorRoots]]
  push_cast
  calc
    (N : Real) ^ 2 / (60 * Real.log (N : Real))
        ≤ ((N : Real) / (10 * Real.log (N : Real))) * ((N : Real) / 5) := by
          field_simp [ne_of_gt hlogNpos]
          nlinarith [sq_nonneg (N : Real)]
    _ ≤ ((corridorPrimes N).card : Real) *
          ((highCorridorHeights N).card : Real) := by
        exact mul_le_mul hprime hheight (by positivity) (by positivity)

def highPrimeCorridorBaselineScale (N : Nat) : NNReal :=
  (highPrimeCorridorRoots N).card

theorem highPrimeCorridorBaselineScale_eventually_pos :
    ∀ᶠ N : Nat in atTop, 0 < highPrimeCorridorBaselineScale N := by
  filter_upwards [highPrimeCorridorRoots_eventually_lower,
      eventually_ge_atTop 2000] with N hlower hN
  have hlogNpos : 0 < Real.log (N : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlowerPos :
      0 < (N : Real) ^ 2 / (60 * Real.log (N : Real)) := by positivity
  have hcardReal : 0 < ((highPrimeCorridorRoots N).card : Real) :=
    hlowerPos.trans_le hlower
  simpa [highPrimeCorridorBaselineScale] using hcardReal

theorem primePair_over_highCorridor_tendsto_zero_real :
    Tendsto
      (fun N : Nat =>
        (Nat.primeCounting (4 * N) : Real) ^ 2 /
          ((highPrimeCorridorRoots N).card : Real))
      atTop (nhds 0) := by
  have hlog :
      Tendsto (fun N : Nat => Real.log (N : Real)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmajorant :
      Tendsto (fun N : Nat => (8640 : Real) / Real.log (N : Real))
        atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun _ : Nat => (0 : Real)) atTop (nhds 0) from
        tendsto_const_nhds)
      hmajorant
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · filter_upwards [highPrimeCorridorRoots_eventually_lower,
        primeCounting_four_eventually_upper, eventually_ge_atTop 2000]
      with N hbase hpi hN
    have hNpos : 0 < (N : Real) := by positivity
    have hlogNpos : 0 < Real.log (N : Real) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hbaseLowerPos :
        0 < (N : Real) ^ 2 / (60 * Real.log (N : Real)) := by positivity
    have hbasePos : 0 < ((highPrimeCorridorRoots N).card : Real) :=
      hbaseLowerPos.trans_le hbase
    have hpiNonneg : 0 ≤ (Nat.primeCounting (4 * N) : Real) := by positivity
    have hpiMajorantNonneg :
        0 ≤ 12 * (N : Real) / Real.log (N : Real) := by positivity
    have hpiSq :
        (Nat.primeCounting (4 * N) : Real) ^ 2 ≤
          (12 * (N : Real) / Real.log (N : Real)) ^ 2 := by
      nlinarith
    calc
      (Nat.primeCounting (4 * N) : Real) ^ 2 /
            ((highPrimeCorridorRoots N).card : Real)
          ≤ (12 * (N : Real) / Real.log (N : Real)) ^ 2 /
              ((highPrimeCorridorRoots N).card : Real) := by gcongr
      _ ≤ (12 * (N : Real) / Real.log (N : Real)) ^ 2 /
              ((N : Real) ^ 2 / (60 * Real.log (N : Real))) := by gcongr
      _ = (8640 : Real) / Real.log (N : Real) := by
            field_simp [ne_of_gt hNpos, ne_of_gt hlogNpos]
            ring

theorem primePair_over_highCorridor_tendsto_zero :
    Tendsto
      (fun N : Nat =>
        primeCorridorTwoPrimeScale N / highPrimeCorridorBaselineScale N)
      atTop (nhds 0) := by
  apply NNReal.tendsto_coe.mp
  simpa [primeCorridorTwoPrimeScale, highPrimeCorridorBaselineScale]
    using primePair_over_highCorridor_tendsto_zero_real

def highCorridorGeometricBoundaryMass
    (prefactor decay : NNReal) (N : Nat) : NNReal :=
  (N : NNReal) ^ 2 * prefactor * decay ^ N

theorem geometricBoundary_over_highCorridor_tendsto_zero
    (prefactor decay : NNReal) (hdecay : decay < 1) :
    Tendsto
      (fun N : Nat =>
        highCorridorGeometricBoundaryMass prefactor decay N /
          highPrimeCorridorBaselineScale N)
      atTop (nhds 0) := by
  apply NNReal.tendsto_coe.mp
  have hdecayReal : ‖(decay : Real)‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg decay.coe_nonneg] using hdecay
  have hsum :
      Summable (fun N : Nat => (N : Real) * (decay : Real) ^ N) := by
    simpa using
      (summable_pow_mul_geometric_of_norm_lt_one (R := Real) 1 hdecayReal)
  have hmajorant :
      Tendsto
        (fun N : Nat =>
          (60 * (prefactor : Real)) *
            ((N : Real) * (decay : Real) ^ N))
        atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.const_mul (60 * (prefactor : Real))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun _ : Nat => (0 : Real)) atTop (nhds 0) from
        tendsto_const_nhds)
      hmajorant
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · filter_upwards [highPrimeCorridorRoots_eventually_lower,
        eventually_ge_atTop 2000] with N hbase hN
    have hNpos : 0 < (N : Real) := by positivity
    have hlogNpos : 0 < Real.log (N : Real) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hbaseLowerPos :
        0 < (N : Real) ^ 2 / (60 * Real.log (N : Real)) := by positivity
    have hbasePos : 0 < ((highPrimeCorridorRoots N).card : Real) :=
      hbaseLowerPos.trans_le hbase
    have hlogLeN : Real.log (N : Real) ≤ (N : Real) := by
      have hlog := Real.log_le_sub_one_of_pos hNpos
      linarith
    change
      (N : Real) ^ 2 * (prefactor : Real) * (decay : Real) ^ N /
          ((highPrimeCorridorRoots N).card : Real) ≤
        (60 * (prefactor : Real)) *
          ((N : Real) * (decay : Real) ^ N)
    calc
      (N : Real) ^ 2 * (prefactor : Real) * (decay : Real) ^ N /
            ((highPrimeCorridorRoots N).card : Real)
          ≤ (N : Real) ^ 2 * (prefactor : Real) * (decay : Real) ^ N /
              ((N : Real) ^ 2 / (60 * Real.log (N : Real))) := by
                gcongr
      _ = 60 * (prefactor : Real) *
            (Real.log (N : Real) * (decay : Real) ^ N) := by
          field_simp [ne_of_gt hNpos, ne_of_gt hlogNpos]
      _ ≤ (60 * (prefactor : Real)) *
            ((N : Real) * (decay : Real) ^ N) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlogLeN (by positivity)) (by positivity)

noncomputable def boundedHighPrimeCorridorRoots (N : Nat) :
    Finset (Nat × Nat) := by
  letI := Classical.propDecidable
  exact (highPrimeCorridorRoots N).filter fun r =>
    ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint r)

noncomputable def boundedHighPrimeCorridorRootMass (N : Nat) : NNReal :=
  (boundedHighPrimeCorridorRoots N).card

theorem boundedHighPrimeCorridorRoots_eq_of_all_bounded
    (hbounded : AllSafeComponentsBounded) (N : Nat) :
    boundedHighPrimeCorridorRoots N = highPrimeCorridorRoots N := by
  letI := Classical.propDecidable
  unfold boundedHighPrimeCorridorRoots
  apply Finset.filter_eq_self.mpr
  intro r _hr
  exact hbounded (primeCorridorPoint r)

noncomputable def highPrimeCorridorEscapeCriterion :
    RelativeContourEscapeCriterion where
  baselineMass := highPrimeCorridorBaselineScale
  escapeMass := boundedHighPrimeCorridorRootMass
  baselinePositive := highPrimeCorridorBaselineScale_eventually_pos
  boundedComponentsForceEscape := by
    intro hbounded N
    rw [boundedHighPrimeCorridorRootMass, highPrimeCorridorBaselineScale,
      boundedHighPrimeCorridorRoots_eq_of_all_bounded hbounded N]

@[simp] theorem highPrimeCorridorEscapeCriterion_baselineMass (N : Nat) :
    highPrimeCorridorEscapeCriterion.baselineMass N =
      highPrimeCorridorBaselineScale N := rfl

@[simp] theorem highPrimeCorridorEscapeCriterion_escapeMass (N : Nat) :
    highPrimeCorridorEscapeCriterion.escapeMass N =
      boundedHighPrimeCorridorRootMass N := rfl

end Erdos1212Kernel
end

/- Erdos1212Kernel.RankTailKernel -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter Topology

/-!
The terminal positive rank argument used by the canonical-contour route.

The rank coefficient is indexed first by the translation scale and then by
its exact number of nonpermanent labels.  This file isolates the two analytic
facts needed at the endpoint: a summable coefficientwise majorant gives a
uniformly tight rank tail, and fixed-rank vanishing then forces the complete
positive coefficient to vanish.  No contour geometry is assumed here.
-/

/-- The mass above the exact-rank cutoff `K`. -/
noncomputable def rankTail
    (rankMass : Nat → Nat → NNReal) (T K : Nat) : NNReal :=
  tailMass (rankMass T) (K + 1)

/--
The exact order-of-limits form used in the manuscript: after choosing a rank
cutoff, the tail is eventually small in the translation scale.
-/
def AsymptoticRankTight (rankMass : Nat → Nat → NNReal) : Prop :=
  ∀ ε > 0, ∃ K,
    Filter.Eventually (fun T : Nat ↦ rankTail rankMass T K < ε) atTop

/-- The total exact-rank coefficient at translation scale `T`. -/
noncomputable def totalRankMass
    (rankMass : Nat → Nat → NNReal) (T : Nat) : NNReal :=
  ∑' K, rankMass T K

/-- The coefficient carried by exact ranks at most `K`. -/
def finiteRankMass
    (rankMass : Nat → Nat → NNReal) (K T : Nat) : NNReal :=
  ∑ k ∈ Finset.range (K + 1), rankMass T k

theorem finiteRankMass_tendsto_zero
    (rankMass : Nat → Nat → NNReal)
    (hfixed : ∀ K, Tendsto (fun T ↦ rankMass T K) atTop (nhds 0))
    (K : Nat) :
    Tendsto (finiteRankMass rankMass K) atTop (nhds 0) := by
  simpa only [finiteRankMass, Finset.sum_const_zero] using!
    (tendsto_finsetSum (Finset.range (K + 1)) (fun k _ ↦ hfixed k))

theorem totalRankMass_eq_finiteRankMass_add_rankTail
    (rankMass : Nat → Nat → NNReal)
    (hsummable : ∀ T, Summable (rankMass T))
    (T K : Nat) :
    totalRankMass rankMass T =
      finiteRankMass rankMass K T + rankTail rankMass T K := by
  apply NNReal.eq
  change
    ((∑' k, rankMass T k : NNReal) : Real) =
      ((∑ k ∈ Finset.range (K + 1), rankMass T k : NNReal) : Real) +
        ((∑' n : {n : Nat // n ∉ Finset.range (K + 1)}, rankMass T n : NNReal) : Real)
  simp_rw [NNReal.coe_tsum]
  push_cast
  exact
    ((NNReal.summable_coe.mpr (hsummable T)).sum_add_tsum_compl
      (s := Finset.range (K + 1))).symm

private theorem nnreal_add_lt_of_lt_half
    {a b ε : NNReal} (ha : a < ε / 2) (hb : b < ε / 2) :
    a + b < ε :=
  (add_lt_add ha hb).trans_eq (add_halves ε)

/-
The paper's endpoint implication with its stated order of limits.  At every
finite translation scale the exact-rank coefficient is summable (in the
concrete application it has finite support); fixed ranks vanish, while the
escaping-rank tail is asymptotically tight.  Positivity then forces the full
coefficient to vanish.
-/
theorem totalRankMass_tendsto_zero_of_asymptotic_rank_tight
    (rankMass : Nat → Nat → NNReal)
    (hsummable : ∀ T, Summable (rankMass T))
    (hfixed : ∀ K, Tendsto (fun T ↦ rankMass T K) atTop (nhds 0))
    (htight : AsymptoticRankTight rankMass) :
    Tendsto (totalRankMass rankMass) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact (not_lt_of_ge bot_le ha).elim
  · intro ε hε
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨K, htail⟩ := htight (ε / 2) hhalf
    have hfinite : Tendsto (finiteRankMass rankMass K) atTop (nhds 0) :=
      finiteRankMass_tendsto_zero rankMass hfixed K
    have hfiniteEventually :
        Filter.Eventually
          (fun T : Nat ↦ finiteRankMass rankMass K T < ε / 2)
          atTop :=
      (tendsto_order.1 hfinite).2 (ε / 2) hhalf
    refine (htail.and hfiniteEventually).mono ?_
    intro T hT
    rcases hT with ⟨htailT, hfiniteT⟩
    have hsum : finiteRankMass rankMass K T + rankTail rankMass T K < ε :=
      nnreal_add_lt_of_lt_half hfiniteT htailT
    exact (totalRankMass_eq_finiteRankMass_add_rankTail rankMass hsummable T K).symm ▸ hsum

end Erdos1212Kernel
end

/- Erdos1212Kernel.ConcreteCorridorRankClosure -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter Topology

noncomputable section

/-!
# Exact rank stratification of the original bounded-root event

This file removes the semantic field formerly sitting between the canonical
rank coefficient and the original graph.  For an actually bounded safe
component we take its actual finite exterior vertex boundary, assign to every
boundary site the least common-prime divisor of its coordinates, discard the
permanent labels at most eleven, and count the distinct remaining labels.

The high-corridor rank mass is then the literal cardinality of original
bounded corridor roots of each exact rank, divided by the literal corridor
baseline.  Its total mass is proved equal to the original bounded-root ratio.
Consequently fixed-rank vanishing plus rank tightness now closes Erdős 1212
without a contour-domination assumption, a Vardi-density input, or a moved
prime cut.
-/

def commonPrimeLabel (p : LatticePoint) : Nat :=
  (Nat.gcd p.x p.y).minFac

theorem commonPrimeLabel_spec_of_not_visible
    {p : LatticePoint} (hnotVisible : ¬ Visible p) :
    Nat.Prime (commonPrimeLabel p) ∧
      commonPrimeLabel p ∣ p.x ∧ commonPrimeLabel p ∣ p.y := by
  have hgcdNeOne : Nat.gcd p.x p.y ≠ 1 := hnotVisible
  have hlabelDvd : commonPrimeLabel p ∣ Nat.gcd p.x p.y :=
    Nat.minFac_dvd (Nat.gcd p.x p.y)
  exact ⟨Nat.minFac_prime hgcdNeOne,
    hlabelDvd.trans (Nat.gcd_dvd_left p.x p.y),
    hlabelDvd.trans (Nat.gcd_dvd_right p.x p.y)⟩

noncomputable def exactNonpermanentBoundaryLabels
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) : Finset Nat :=
  ((finiteSafeComponentFrontier start hbounded).image commonPrimeLabel).filter
    fun prime ↦ 11 < prime

noncomputable def exactBoundaryLabelRank (start : LatticePoint) : Nat := by
  classical
  exact if hbounded : ¬ ArbitrarilyFarSafeReachable start then
    (exactNonpermanentBoundaryLabels start hbounded).card
  else
    0

def boundedHighCorridorRootsOfRank (N K : Nat) : Finset (Nat × Nat) := by
  classical
  exact (boundedHighPrimeCorridorRoots N).filter fun root ↦
    exactBoundaryLabelRank (primeCorridorPoint root) = K

def highCorridorRankSupport (N : Nat) : Finset Nat :=
  (boundedHighPrimeCorridorRoots N).image fun root ↦
    exactBoundaryLabelRank (primeCorridorPoint root)

def highCorridorRawRankMass (N K : Nat) : NNReal :=
  (boundedHighCorridorRootsOfRank N K).card

def highCorridorRankMass (N K : Nat) : NNReal :=
  highCorridorRawRankMass N K / highPrimeCorridorBaselineScale N

theorem highCorridorRawRankMass_eq_zero_of_not_mem_support
    {N K : Nat} (hK : K ∉ highCorridorRankSupport N) :
    highCorridorRawRankMass N K = 0 := by
  have hempty : boundedHighCorridorRootsOfRank N K = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro root hroot
    have hfiltered := Finset.mem_filter.mp hroot
    apply hK
    rw [highCorridorRankSupport, Finset.mem_image]
    exact ⟨root, hfiltered.1, hfiltered.2⟩
  simp [highCorridorRawRankMass, hempty]

theorem highCorridorRawRankMass_summable (N : Nat) :
    Summable (highCorridorRawRankMass N) := by
  apply summable_of_hasFiniteSupport
  exact (highCorridorRankSupport N).finite_toSet.subset <| by
    intro K hK
    by_contra hnotSupport
    exact hK (highCorridorRawRankMass_eq_zero_of_not_mem_support hnotSupport)

theorem highCorridorRankMass_summable (N : Nat) :
    Summable (highCorridorRankMass N) := by
  apply summable_of_hasFiniteSupport
  exact (highCorridorRankSupport N).finite_toSet.subset <| by
    intro K hK
    by_contra hnotSupport
    apply hK
    rw [highCorridorRankMass,
      highCorridorRawRankMass_eq_zero_of_not_mem_support hnotSupport]
    simp

theorem highCorridorRawRankMass_tsum (N : Nat) :
    ∑' K, highCorridorRawRankMass N K =
      (boundedHighPrimeCorridorRoots N).card := by
  rw [tsum_eq_sum (fun K hK ↦
    highCorridorRawRankMass_eq_zero_of_not_mem_support hK)]
  change
    (∑ K ∈ highCorridorRankSupport N,
      ((boundedHighCorridorRootsOfRank N K).card : NNReal)) =
        ((boundedHighPrimeCorridorRoots N).card : NNReal)
  exact_mod_cast
    (Finset.card_eq_sum_card_image
      (fun root ↦ exactBoundaryLabelRank (primeCorridorPoint root))
      (boundedHighPrimeCorridorRoots N)).symm

theorem totalHighCorridorRankMass_eq_boundedRootRatio (N : Nat) :
    totalRankMass highCorridorRankMass N =
      boundedHighPrimeCorridorRootMass N /
        highPrimeCorridorBaselineScale N := by
  rw [totalRankMass]
  change
    (∑' K, highCorridorRawRankMass N K /
      highPrimeCorridorBaselineScale N) = _
  rw [tsum_div_const, highCorridorRawRankMass_tsum]
  rfl

/--
The direct concrete close.  Both hypotheses refer to the exact rank of the
actual finite safe component boundary above; no user-supplied criterion,
coefficient, domination map, or semantic structure remains.
-/
theorem fullClose_of_concreteHighCorridorRankEstimates
    (hfixed : ∀ K,
      Tendsto (fun N ↦ highCorridorRankMass N K) atTop (nhds 0))
    (htight : AsymptoticRankTight highCorridorRankMass) :
    Erdos1212FullClose := by
  have htotal :
      Tendsto (totalRankMass highCorridorRankMass) atTop (nhds 0) :=
    totalRankMass_tendsto_zero_of_asymptotic_rank_tight
      highCorridorRankMass highCorridorRankMass_summable hfixed htight
  have hnegligible :
      RelativeEscapeNegligible highPrimeCorridorEscapeCriterion := by
    apply htotal.congr'
    filter_upwards with N
    rw [totalHighCorridorRankMass_eq_boundedRootRatio]
    rfl
  exact fullClose_of_relativeContourEscape
    highPrimeCorridorEscapeCriterion hnegligible

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.ExactBoundaryActiveLabels -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# The finite active label set of an actual bounded component

The exact rank records boundary labels above eleven.  For geometric
confinement it is convenient to adjoin the five permanent prime labels at
most eleven.  The resulting set still has cardinality at most `rank + 5`, and
every label in it is prime.  No information about the numerical sizes of the
nonpermanent labels is used.
-/

noncomputable def finiteSafeComponentActiveLabels
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) : Finset Nat :=
  exactNonpermanentBoundaryLabels start hbounded ∪ Nat.primesLE 11

theorem primesLE_eleven_card : (Nat.primesLE 11).card = 5 := by
  decide

theorem exactNonpermanentBoundaryLabel_prime
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {q : Nat}
    (hq : q ∈ exactNonpermanentBoundaryLabels start hbounded) :
    Nat.Prime q := by
  obtain ⟨hqImage, hqLarge⟩ := Finset.mem_filter.mp hq
  obtain ⟨site, _hsite, hsiteLabel⟩ := Finset.mem_image.mp hqImage
  have hgcdNeOne : Nat.gcd site.x site.y ≠ 1 := by
    intro hgcdOne
    have hlabelOne : commonPrimeLabel site = 1 := by
      simp [commonPrimeLabel, hgcdOne]
    omega
  rw [← hsiteLabel]
  exact Nat.minFac_prime hgcdNeOne

theorem finiteSafeComponentActiveLabel_prime
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {q : Nat}
    (hq : q ∈ finiteSafeComponentActiveLabels start hbounded) :
    Nat.Prime q := by
  rcases Finset.mem_union.mp hq with hqExact | hqSmall
  · exact exactNonpermanentBoundaryLabel_prime hqExact
  · exact (Nat.mem_primesLE.mp hqSmall).2

theorem finiteSafeComponentActiveLabels_card_le
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    (finiteSafeComponentActiveLabels start hbounded).card ≤
      (exactNonpermanentBoundaryLabels start hbounded).card + 5 := by
  calc
    (finiteSafeComponentActiveLabels start hbounded).card
        ≤ (exactNonpermanentBoundaryLabels start hbounded).card +
            (Nat.primesLE 11).card := by
      simpa [finiteSafeComponentActiveLabels] using
        (Finset.card_union_le
          (exactNonpermanentBoundaryLabels start hbounded)
          (Nat.primesLE 11))
    _ = (exactNonpermanentBoundaryLabels start hbounded).card + 5 := by
      rw [primesLE_eleven_card]

theorem exactBoundaryLabelRank_eq_card
    {start : LatticePoint}
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    exactBoundaryLabelRank start =
      (exactNonpermanentBoundaryLabels start hbounded).card := by
  simp [exactBoundaryLabelRank, hbounded]

theorem finiteSafeComponentActiveLabels_card_le_rank_add_five
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    (finiteSafeComponentActiveLabels start hbounded).card ≤
      exactBoundaryLabelRank start + 5 := by
  rw [exactBoundaryLabelRank_eq_card hbounded]
  exact finiteSafeComponentActiveLabels_card_le start hbounded

theorem commonPrimeLabel_mem_activeLabels_of_frontier
    {start site : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (hfrontier : site ∈ safeComponentFrontier start)
    (hnotVisible : ¬ Visible site) :
    commonPrimeLabel site ∈ finiteSafeComponentActiveLabels start hbounded := by
  have hprime : Nat.Prime (commonPrimeLabel site) :=
    (commonPrimeLabel_spec_of_not_visible hnotVisible).1
  by_cases hlarge : 11 < commonPrimeLabel site
  · apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨?_, hlarge⟩
    apply Finset.mem_image.mpr
    exact ⟨site, mem_finiteSafeComponentFrontier.mpr hfrontier, rfl⟩
  · apply Finset.mem_union_right
    apply Nat.mem_primesLE.mpr
    exact ⟨by omega, hprime⟩

end Erdos1212Kernel
end

/- Erdos1212Kernel.UniformCompositeBarriers -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Composite barrier lines for an actual bounded safe component

Let `Q` be the active boundary-label set of a bounded component.  A composite
coordinate divisible by no prime in `Q` cannot occur on the component
frontier: such a frontier point would be nonvisible, and its least common
prime divisor would belong to `Q` while dividing that coordinate.

If the component touched a whole horizontal or vertical line with this
property, it would propagate forever along the line.  Boundedness therefore
forces the component to avoid every such line.
-/

def horizontalLinePoint (x height : Nat) : LatticePoint :=
  ⟨x, height⟩

def verticalLinePoint (width y : Nat) : LatticePoint :=
  ⟨width, y⟩

theorem composite_one_lt {n : Nat} (hn : Composite n) : 1 < n := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hn
  nlinarith

theorem horizontalLinePoint_not_frontier
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {height x : Nat}
    (hheight : Composite height)
    (hx : 1 < x)
    (havoids : ∀ q ∈ finiteSafeComponentActiveLabels start hbounded,
      ¬ q ∣ height) :
    horizontalLinePoint x height ∉ safeComponentFrontier start := by
  intro hfrontier
  have hnotSafe := safeComponentFrontier_not_safe hfrontier
  have hnotPrimePair : ¬ PrimePair (horizontalLinePoint x height) := by
    rintro ⟨_hxPrime, hheightPrime⟩
    exact (composite_iff_not_prime_of_one_lt (composite_one_lt hheight)).mp
      hheight hheightPrime
  have hnotVisible : ¬ Visible (horizontalLinePoint x height) := by
    intro hvisible
    apply hnotSafe
    apply (safePoint_iff_interiorVisible_not_primePair _).mpr
    exact ⟨⟨hx, composite_one_lt hheight, hvisible⟩, hnotPrimePair⟩
  have hlabelSpec := commonPrimeLabel_spec_of_not_visible hnotVisible
  have hlabelMem :
      commonPrimeLabel (horizontalLinePoint x height) ∈
        finiteSafeComponentActiveLabels start hbounded :=
    commonPrimeLabel_mem_activeLabels_of_frontier hfrontier
      hnotVisible
  exact havoids _ hlabelMem (by simpa [horizontalLinePoint] using hlabelSpec.2.2)

theorem verticalLinePoint_not_frontier
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {width y : Nat}
    (hwidth : Composite width)
    (hy : 1 < y)
    (havoids : ∀ q ∈ finiteSafeComponentActiveLabels start hbounded,
      ¬ q ∣ width) :
    verticalLinePoint width y ∉ safeComponentFrontier start := by
  intro hfrontier
  have hnotSafe := safeComponentFrontier_not_safe hfrontier
  have hnotPrimePair : ¬ PrimePair (verticalLinePoint width y) := by
    rintro ⟨hwidthPrime, _hyPrime⟩
    exact (composite_iff_not_prime_of_one_lt (composite_one_lt hwidth)).mp
      hwidth hwidthPrime
  have hnotVisible : ¬ Visible (verticalLinePoint width y) := by
    intro hvisible
    apply hnotSafe
    apply (safePoint_iff_interiorVisible_not_primePair _).mpr
    exact ⟨⟨composite_one_lt hwidth, hy, hvisible⟩, hnotPrimePair⟩
  have hlabelSpec := commonPrimeLabel_spec_of_not_visible hnotVisible
  have hlabelMem :
      commonPrimeLabel (verticalLinePoint width y) ∈
        finiteSafeComponentActiveLabels start hbounded :=
    commonPrimeLabel_mem_activeLabels_of_frontier hfrontier
      hnotVisible
  exact havoids _ hlabelMem (by simpa [verticalLinePoint] using hlabelSpec.2.1)

theorem horizontalCompositeBarrier_disjoint_component
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {height : Nat}
    (hheight : Composite height)
    (havoids : ∀ q ∈ finiteSafeComponentActiveLabels start hbounded,
      ¬ q ∣ height) :
    ∀ x, horizontalLinePoint x height ∉ safeComponent start := by
  intro x hxComponent
  apply hbounded
  intro bound
  let point : Nat → LatticePoint := fun n ↦ horizontalLinePoint (x + n) height
  have hpointComponent : ∀ n, point n ∈ safeComponent start := by
    intro n
    induction n with
    | zero => simpa [point, horizontalLinePoint] using hxComponent
    | succ n ih =>
        have hsafe := safePoint_of_mem_safeComponent ih
        have hadjacent : Adjacent (point n) (point (n + 1)) := by
          left
          simp only [point, horizontalLinePoint]
          exact ⟨by omega, trivial⟩
        by_contra hnext
        have hfrontier : point (n + 1) ∈ safeComponentFrontier start :=
          ⟨hnext, point n, ih, hadjacent⟩
        exact horizontalLinePoint_not_frontier hheight
          (x := x + (n + 1)) (by
            have : 1 < (point n).x := hsafe.1
            simp [point, horizontalLinePoint] at this ⊢
            omega)
          havoids hfrontier
  refine ⟨point bound, Or.inl ?_, ?_⟩
  · simp [point, horizontalLinePoint]
  · exact hpointComponent bound

theorem verticalCompositeBarrier_disjoint_component
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {width : Nat}
    (hwidth : Composite width)
    (havoids : ∀ q ∈ finiteSafeComponentActiveLabels start hbounded,
      ¬ q ∣ width) :
    ∀ y, verticalLinePoint width y ∉ safeComponent start := by
  intro y hyComponent
  apply hbounded
  intro bound
  let point : Nat → LatticePoint := fun n ↦ verticalLinePoint width (y + n)
  have hpointComponent : ∀ n, point n ∈ safeComponent start := by
    intro n
    induction n with
    | zero => simpa [point, verticalLinePoint] using hyComponent
    | succ n ih =>
        have hsafe := safePoint_of_mem_safeComponent ih
        have hadjacent : Adjacent (point n) (point (n + 1)) := by
          right
          right
          left
          simp only [point, verticalLinePoint]
          exact ⟨by omega, trivial⟩
        by_contra hnext
        have hfrontier : point (n + 1) ∈ safeComponentFrontier start :=
          ⟨hnext, point n, ih, hadjacent⟩
        exact verticalLinePoint_not_frontier hwidth
          (y := y + (n + 1)) (by
            have : 1 < (point n).y := hsafe.2.1
            simp [point, verticalLinePoint] at this ⊢
            omega)
          havoids hfrontier
  refine ⟨point bound, Or.inr ?_, ?_⟩
  · simp [point, verticalLinePoint]
  · exact hpointComponent bound

end Erdos1212Kernel
end

/- Erdos1212Kernel.ComponentPathCrossing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Coordinate crossing inside a safe component

A nearest-neighbour walk cannot cross a horizontal or vertical coordinate
without visiting it.  Applying this discrete intermediate-value fact to the
safe witness walk shows that every coordinate crossed between the root and a
component vertex is itself represented by a vertex of the same component.
-/

theorem adjacent_x_le_succ {p q : LatticePoint} (hpq : Adjacent p q) :
    q.x ≤ p.x + 1 := by
  rcases hpq with h | h | h | h <;> omega

theorem adjacent_y_le_succ {p q : LatticePoint} (hpq : Adjacent p q) :
    q.y ≤ p.y + 1 := by
  rcases hpq with h | h | h | h <;> omega

theorem walk_hits_x_of_crosses_above
    {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish)
    {width : Nat}
    (hstart : start.x < width)
    (hfinish : width ≤ finish.x) :
    ∃ index ≤ walk.length, (walk.getVert index).x = width := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ width ≤ (walk.getVert index).x := by
    exact ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  have hfirstPositive : 0 < first := by
    by_contra hnot
    have hzero : first = 0 := by omega
    have hle : width ≤ start.x := by
      simpa [first, hzero] using hfirst.2
    omega
  have hpreviousNot : ¬ width ≤ (walk.getVert (first - 1)).x := by
    intro hprevious
    exact (Nat.find_min hexists (by simpa [first] using hfirstPositive))
      ⟨(by omega : first - 1 ≤ walk.length), hprevious⟩
  have hadjacent :
      Adjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    simpa [hsucc] using! hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : width ≤ (walk.getVert first).x := by
    simpa [first] using hfirst.2
  have hstep := adjacent_x_le_succ hadjacent
  omega

theorem walk_hits_x_of_crosses_below
    {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish)
    {width : Nat}
    (hstart : width < start.x)
    (hfinish : finish.x ≤ width) :
    ∃ index ≤ walk.length, (walk.getVert index).x = width := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ (walk.getVert index).x ≤ width := by
    exact ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  have hfirstPositive : 0 < first := by
    by_contra hnot
    have hzero : first = 0 := by omega
    have hle : start.x ≤ width := by
      simpa [first, hzero] using hfirst.2
    omega
  have hpreviousNot : ¬ (walk.getVert (first - 1)).x ≤ width := by
    intro hprevious
    exact (Nat.find_min hexists (by simpa [first] using hfirstPositive))
      ⟨(by omega : first - 1 ≤ walk.length), hprevious⟩
  have hadjacent :
      Adjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    simpa [hsucc] using! hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : (walk.getVert first).x ≤ width := by
    simpa [first] using hfirst.2
  have hstep := adjacent_x_le_succ (adjacent_symm hadjacent)
  omega

theorem walk_hits_y_of_crosses_above
    {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish)
    {height : Nat}
    (hstart : start.y < height)
    (hfinish : height ≤ finish.y) :
    ∃ index ≤ walk.length, (walk.getVert index).y = height := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ height ≤ (walk.getVert index).y := by
    exact ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  have hfirstPositive : 0 < first := by
    by_contra hnot
    have hzero : first = 0 := by omega
    have hle : height ≤ start.y := by
      simpa [first, hzero] using hfirst.2
    omega
  have hpreviousNot : ¬ height ≤ (walk.getVert (first - 1)).y := by
    intro hprevious
    exact (Nat.find_min hexists (by simpa [first] using hfirstPositive))
      ⟨(by omega : first - 1 ≤ walk.length), hprevious⟩
  have hadjacent :
      Adjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    simpa [hsucc] using! hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : height ≤ (walk.getVert first).y := by
    simpa [first] using hfirst.2
  have hstep := adjacent_y_le_succ hadjacent
  omega

theorem walk_hits_y_of_crosses_below
    {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish)
    {height : Nat}
    (hstart : height < start.y)
    (hfinish : finish.y ≤ height) :
    ∃ index ≤ walk.length, (walk.getVert index).y = height := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ (walk.getVert index).y ≤ height := by
    exact ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  have hfirstPositive : 0 < first := by
    by_contra hnot
    have hzero : first = 0 := by omega
    have hle : start.y ≤ height := by
      simpa [first, hzero] using hfirst.2
    omega
  have hpreviousNot : ¬ (walk.getVert (first - 1)).y ≤ height := by
    intro hprevious
    exact (Nat.find_min hexists (by simpa [first] using hfirstPositive))
      ⟨(by omega : first - 1 ≤ walk.length), hprevious⟩
  have hadjacent :
      Adjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    simpa [hsucc] using! hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : (walk.getVert first).y ≤ height := by
    simpa [first] using hfirst.2
  have hstep := adjacent_y_le_succ (adjacent_symm hadjacent)
  omega

theorem safeComponent_hits_vertical_of_crosses_above
    {start finish : LatticePoint}
    (hfinishComponent : finish ∈ safeComponent start)
    {width : Nat}
    (hstart : start.x < width)
    (hfinish : width ≤ finish.x) :
    ∃ y, verticalLinePoint width y ∈ safeComponent start := by
  obtain ⟨walk, hwalkSafe⟩ := hfinishComponent
  obtain ⟨index, _hindex, hcoordinate⟩ :=
    walk_hits_x_of_crosses_above walk hstart hfinish
  let point := walk.getVert index
  have hpointSupport : point ∈ walk.support := walk.getVert_mem_support index
  have hpointComponent : point ∈ safeComponent start :=
    ⟨walk.takeUntil point hpointSupport,
      fun q hq ↦ hwalkSafe q (walk.support_takeUntil_subset hpointSupport hq)⟩
  refine ⟨point.y, ?_⟩
  have hpointEq : verticalLinePoint width point.y = point := by
    apply LatticePoint.ext
    · simpa [point, verticalLinePoint] using hcoordinate.symm
    · rfl
  rw [hpointEq]
  exact hpointComponent

theorem safeComponent_hits_vertical_of_crosses_below
    {start finish : LatticePoint}
    (hfinishComponent : finish ∈ safeComponent start)
    {width : Nat}
    (hstart : width < start.x)
    (hfinish : finish.x ≤ width) :
    ∃ y, verticalLinePoint width y ∈ safeComponent start := by
  obtain ⟨walk, hwalkSafe⟩ := hfinishComponent
  obtain ⟨index, _hindex, hcoordinate⟩ :=
    walk_hits_x_of_crosses_below walk hstart hfinish
  let point := walk.getVert index
  have hpointSupport : point ∈ walk.support := walk.getVert_mem_support index
  have hpointComponent : point ∈ safeComponent start :=
    ⟨walk.takeUntil point hpointSupport,
      fun q hq ↦ hwalkSafe q (walk.support_takeUntil_subset hpointSupport hq)⟩
  refine ⟨point.y, ?_⟩
  have hpointEq : verticalLinePoint width point.y = point := by
    apply LatticePoint.ext
    · simpa [point, verticalLinePoint] using hcoordinate.symm
    · rfl
  rw [hpointEq]
  exact hpointComponent

theorem safeComponent_hits_horizontal_of_crosses_above
    {start finish : LatticePoint}
    (hfinishComponent : finish ∈ safeComponent start)
    {height : Nat}
    (hstart : start.y < height)
    (hfinish : height ≤ finish.y) :
    ∃ x, horizontalLinePoint x height ∈ safeComponent start := by
  obtain ⟨walk, hwalkSafe⟩ := hfinishComponent
  obtain ⟨index, _hindex, hcoordinate⟩ :=
    walk_hits_y_of_crosses_above walk hstart hfinish
  let point := walk.getVert index
  have hpointSupport : point ∈ walk.support := walk.getVert_mem_support index
  have hpointComponent : point ∈ safeComponent start :=
    ⟨walk.takeUntil point hpointSupport,
      fun q hq ↦ hwalkSafe q (walk.support_takeUntil_subset hpointSupport hq)⟩
  refine ⟨point.x, ?_⟩
  have hpointEq : horizontalLinePoint point.x height = point := by
    apply LatticePoint.ext
    · rfl
    · simpa [point, horizontalLinePoint] using hcoordinate.symm
  rw [hpointEq]
  exact hpointComponent

theorem safeComponent_hits_horizontal_of_crosses_below
    {start finish : LatticePoint}
    (hfinishComponent : finish ∈ safeComponent start)
    {height : Nat}
    (hstart : height < start.y)
    (hfinish : finish.y ≤ height) :
    ∃ x, horizontalLinePoint x height ∈ safeComponent start := by
  obtain ⟨walk, hwalkSafe⟩ := hfinishComponent
  obtain ⟨index, _hindex, hcoordinate⟩ :=
    walk_hits_y_of_crosses_below walk hstart hfinish
  let point := walk.getVert index
  have hpointSupport : point ∈ walk.support := walk.getVert_mem_support index
  have hpointComponent : point ∈ safeComponent start :=
    ⟨walk.takeUntil point hpointSupport,
      fun q hq ↦ hwalkSafe q (walk.support_takeUntil_subset hpointSupport hq)⟩
  refine ⟨point.x, ?_⟩
  have hpointEq : horizontalLinePoint point.x height = point := by
    apply LatticePoint.ext
    · rfl
    · simpa [point, horizontalLinePoint] using hcoordinate.symm
  rw [hpointEq]
  exact hpointComponent

end Erdos1212Kernel
end

/- Erdos1212Kernel.ComponentRankConfinement -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Uniform geometry at fixed exact boundary rank

For exact rank `K`, the active boundary-label set has at most `K + 5`
elements.  The uniform composite-survivor theorem supplies one horizontal and
one vertical barrier on each side of the root, at a distance depending only
on `K`.  Coordinate crossing and barrier disjointness then confine the entire
actual safe component to a fixed box around its root.
-/

noncomputable def componentRankGap (K : Nat) : Nat :=
  uniformCompositeSurvivorGap (K + 5)

noncomputable def componentRankThreshold (K : Nat) : Nat :=
  Nat.nth Nat.Prime (K + 5) + componentRankGap K + 1

theorem safeComponent_confined_of_exact_rank
    {start finish : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {K : Nat}
    (hrank : exactBoundaryLabelRank start = K)
    (hxLarge : componentRankThreshold K ≤ start.x)
    (hyLarge : componentRankThreshold K ≤ start.y)
    (hfinish : finish ∈ safeComponent start) :
    finish.x ≤ start.x + componentRankGap K ∧
      start.x ≤ finish.x + componentRankGap K ∧
      finish.y ≤ start.y + componentRankGap K ∧
      start.y ≤ finish.y + componentRankGap K := by
  let H := K + 5
  let gap := componentRankGap K
  let Q := finiteSafeComponentActiveLabels start hbounded
  have hcard : Q.card ≤ H := by
    dsimp [Q, H]
    simpa [hrank] using
      finiteSafeComponentActiveLabels_card_le_rank_add_five start hbounded
  have hprime : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    exact finiteSafeComponentActiveLabel_prime hq
  have hnthX : Nat.nth Nat.Prime H ≤ start.x := by
    dsimp [componentRankThreshold, H, gap] at hxLarge ⊢
    omega
  have hnthY : Nat.nth Nat.Prime H ≤ start.y := by
    dsimp [componentRankThreshold, H, gap] at hyLarge ⊢
    omega

  obtain ⟨xUpper, hxUpperGt, hxUpperLe, hxUpperComposite,
      hxUpperAvoids⟩ :=
    exists_uniformCompositeSurvivor
      (H := H) (lower := start.x) (Q := Q) hcard hprime hnthX
  have hxUpperDisjoint :
      ∀ y, verticalLinePoint xUpper y ∉ safeComponent start :=
    verticalCompositeBarrier_disjoint_component hxUpperComposite hxUpperAvoids
  have hfinishXBelow : finish.x < xUpper := by
    by_contra hnotBelow
    have hcross : xUpper ≤ finish.x := Nat.le_of_not_gt hnotBelow
    obtain ⟨y, hy⟩ :=
      safeComponent_hits_vertical_of_crosses_above hfinish hxUpperGt hcross
    exact hxUpperDisjoint y hy
  have hfinishXUpper : finish.x ≤ start.x + gap := by
    change finish.x ≤ start.x + componentRankGap K
    change xUpper ≤ start.x + componentRankGap K at hxUpperLe
    omega

  let xLowerBase := start.x - gap - 1
  have hnthXLower : Nat.nth Nat.Prime H ≤ xLowerBase := by
    dsimp [xLowerBase, componentRankThreshold, H, gap] at hxLarge ⊢
    omega
  obtain ⟨xLower, hxLowerGt, hxLowerLe, hxLowerComposite,
      hxLowerAvoids⟩ :=
    exists_uniformCompositeSurvivor
      (H := H) (lower := xLowerBase) (Q := Q) hcard hprime hnthXLower
  have hxLowerLtStart : xLower < start.x := by
    change xLower ≤ xLowerBase + componentRankGap K at hxLowerLe
    dsimp [xLowerBase, componentRankThreshold, gap] at hxLarge ⊢
    omega
  have hxLowerDisjoint :
      ∀ y, verticalLinePoint xLower y ∉ safeComponent start :=
    verticalCompositeBarrier_disjoint_component hxLowerComposite hxLowerAvoids
  have hfinishXAbove : xLower < finish.x := by
    by_contra hnotAbove
    have hcross : finish.x ≤ xLower := Nat.le_of_not_gt hnotAbove
    obtain ⟨y, hy⟩ :=
      safeComponent_hits_vertical_of_crosses_below hfinish hxLowerLtStart hcross
    exact hxLowerDisjoint y hy
  have hfinishXLower : start.x ≤ finish.x + gap := by
    dsimp [xLowerBase, componentRankThreshold, gap] at hxLarge hxLowerGt ⊢
    omega

  obtain ⟨yUpper, hyUpperGt, hyUpperLe, hyUpperComposite,
      hyUpperAvoids⟩ :=
    exists_uniformCompositeSurvivor
      (H := H) (lower := start.y) (Q := Q) hcard hprime hnthY
  have hyUpperDisjoint :
      ∀ x, horizontalLinePoint x yUpper ∉ safeComponent start :=
    horizontalCompositeBarrier_disjoint_component hyUpperComposite hyUpperAvoids
  have hfinishYBelow : finish.y < yUpper := by
    by_contra hnotBelow
    have hcross : yUpper ≤ finish.y := Nat.le_of_not_gt hnotBelow
    obtain ⟨x, hx⟩ :=
      safeComponent_hits_horizontal_of_crosses_above hfinish hyUpperGt hcross
    exact hyUpperDisjoint x hx
  have hfinishYUpper : finish.y ≤ start.y + gap := by
    change finish.y ≤ start.y + componentRankGap K
    change yUpper ≤ start.y + componentRankGap K at hyUpperLe
    omega

  let yLowerBase := start.y - gap - 1
  have hnthYLower : Nat.nth Nat.Prime H ≤ yLowerBase := by
    dsimp [yLowerBase, componentRankThreshold, H, gap] at hyLarge ⊢
    omega
  obtain ⟨yLower, hyLowerGt, hyLowerLe, hyLowerComposite,
      hyLowerAvoids⟩ :=
    exists_uniformCompositeSurvivor
      (H := H) (lower := yLowerBase) (Q := Q) hcard hprime hnthYLower
  have hyLowerLtStart : yLower < start.y := by
    change yLower ≤ yLowerBase + componentRankGap K at hyLowerLe
    dsimp [yLowerBase, componentRankThreshold, gap] at hyLarge ⊢
    omega
  have hyLowerDisjoint :
      ∀ x, horizontalLinePoint x yLower ∉ safeComponent start :=
    horizontalCompositeBarrier_disjoint_component hyLowerComposite hyLowerAvoids
  have hfinishYAbove : yLower < finish.y := by
    by_contra hnotAbove
    have hcross : finish.y ≤ yLower := Nat.le_of_not_gt hnotAbove
    obtain ⟨x, hx⟩ :=
      safeComponent_hits_horizontal_of_crosses_below hfinish hyLowerLtStart hcross
    exact hyLowerDisjoint x hx
  have hfinishYLower : start.y ≤ finish.y + gap := by
    dsimp [yLowerBase, componentRankThreshold, gap] at hyLarge hyLowerGt ⊢
    omega

  exact ⟨hfinishXUpper, hfinishXLower, hfinishYUpper, hfinishYLower⟩

end Erdos1212Kernel
end

/- Erdos1212Kernel.PrimeRankGeometryBounds -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Explicit exponential geometry for exact boundary rank

The fixed-rank confinement argument needs a quantitative bound which can be
combined with a growing rank cutoff.  The original implementation used a
factorial modulus.  After replacing it by the primorial, Bertrand's postulate
and `primorial_le_four_pow` give a completely explicit exponential bound.

No asymptotic prime estimate is used here.
-/

theorem nthPrime_le_two_pow_succ (n : Nat) :
    Nat.nth Nat.Prime n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero =>
      simp [Nat.nth_prime_zero_eq_two]
  | succ n ih =>
      let current := Nat.nth Nat.Prime n
      have hcurrentPrime : Nat.Prime current := Nat.prime_nth_prime n
      obtain ⟨next, hnextPrime, hcurrentNext, hnextUpper⟩ :=
        Nat.exists_prime_lt_and_le_two_mul current hcurrentPrime.ne_zero
      have hcountCurrent :
          Nat.count Nat.Prime (current + 1) = n + 1 := by
        simpa [current] using
          Nat.count_nth_succ_of_infinite Nat.infinite_setOf_prime n
      have hcurrentSuccLeNext : current + 1 ≤ next := by omega
      have hcountNext :
          n + 1 ≤ Nat.count Nat.Prime next := by
        rw [← hcountCurrent]
        exact Nat.count_monotone Nat.Prime hcurrentSuccLeNext
      have hcountNextSucc :
          n + 2 ≤ Nat.count Nat.Prime (next + 1) := by
        rw [Nat.count_succ, if_pos hnextPrime]
        omega
      have hnthLt :
          Nat.nth Nat.Prime (n + 1) < next + 1 :=
        Nat.nth_lt_of_lt_count (by omega)
      have hnthLeNext :
          Nat.nth Nat.Prime (n + 1) ≤ next := by omega
      calc
        Nat.nth Nat.Prime (n + 1) ≤ next := hnthLeNext
        _ ≤ 2 * current := hnextUpper
        _ ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1 + 1) := by rw [pow_succ]; ring

theorem add_two_le_two_pow_succ (n : Nat) :
    n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hone : 1 ≤ 2 ^ (n + 1) := by
        simpa using Nat.one_le_pow' (n + 1) 1
      rw [show n + 1 + 1 = n + 2 by omega, pow_succ]
      omega

theorem uniformCompositeSurvivorGap_le_sixteen_pow (H : Nat) :
    uniformCompositeSurvivorGap H ≤ 16 ^ (H + 1) := by
  calc
    uniformCompositeSurvivorGap H =
        Nat.nth Nat.Prime H * (H + 2) * uniformCoprimeModulus H := rfl
    _ ≤ 2 ^ (H + 1) * 2 ^ (H + 1) * 4 ^ (H + 1) := by
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (nthPrime_le_two_pow_succ H)
          (add_two_le_two_pow_succ H))
        (uniformCoprimeModulus_le_four_pow H)
    _ = 16 ^ (H + 1) := by
      rw [← mul_pow, ← mul_pow]
      norm_num

theorem componentRankGap_le_sixteen_pow (K : Nat) :
    componentRankGap K ≤ 16 ^ (K + 6) := by
  simpa [componentRankGap] using
    uniformCompositeSurvivorGap_le_sixteen_pow (K + 5)

end Erdos1212Kernel
end

/- Erdos1212Kernel.PrimeCorridorBoundaryAnchor -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# An actual prime--prime boundary anchor for every corridor root

The prime-corridor root `(p, 2 * k)` lies on a prime column with
`2 * k < p`.  Bertrand's postulate supplies a prime height below `2 * k`.
Descend the column and stop at the first prime height.  Every earlier height
is composite, hence every earlier column point is safe; the stopped point is
prime--prime and is therefore outside the safe component.  It is consequently
an actual exterior-boundary vertex of that component.

This argument is finite and pointwise.  In particular it does not use a
positive-density full-visible component, a contour surrogate, or a moved
prime cut.
-/

def primeColumnDownPoint (p height step : Nat) : LatticePoint :=
  ⟨p, height - step⟩

theorem adjacent_primeColumnDownPoint_succ
    {p height step : Nat} (hstep : step < height) :
    Adjacent (primeColumnDownPoint p height step)
      (primeColumnDownPoint p height (step + 1)) := by
  right
  right
  right
  simp only [primeColumnDownPoint]
  constructor
  · omega
  · trivial

theorem safeReachableFrom_primeColumnDownPoint
    {p height steps : Nat} (hsteps : steps ≤ height)
    (hsafe : ∀ step ≤ steps,
      SafePoint (primeColumnDownPoint p height step)) :
    SafeReachableFrom (primeColumnDownPoint p height 0)
      (primeColumnDownPoint p height steps) := by
  induction steps with
  | zero =>
      refine ⟨SimpleGraph.Walk.nil, ?_⟩
      intro point hpoint
      have hpointEq : point = primeColumnDownPoint p height 0 := by
        simpa using hpoint
      rw [hpointEq]
      exact hsafe 0 (Nat.zero_le 0)
  | succ steps ih =>
      have hstepsPrevious : steps ≤ height := by omega
      obtain ⟨walk, hwalkSafe⟩ := ih hstepsPrevious (fun step hstep ↦
        hsafe step (by omega))
      have hadjacent :
          Adjacent (primeColumnDownPoint p height steps)
            (primeColumnDownPoint p height (steps + 1)) :=
        adjacent_primeColumnDownPoint_succ (by omega)
      refine ⟨walk.concat hadjacent, ?_⟩
      intro point hpoint
      erw [SimpleGraph.Walk.support_concat] at hpoint
      rcases List.mem_append.mp hpoint with hpoint | hpoint
      · exact hwalkSafe point hpoint
      · have hpointLast :
            point = primeColumnDownPoint p height (steps + 1) := by
          simpa using hpoint
        rw [hpointLast]
        exact hsafe (steps + 1) (Nat.le_refl _)

theorem exists_primeHeightBelow_double {k : Nat} (hk : 2 ≤ k) :
    ∃ q, Nat.Prime q ∧ k < q ∧ q < 2 * k := by
  obtain ⟨q, hqPrime, hkq, hqUpper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul k (by omega)
  refine ⟨q, hqPrime, hkq, ?_⟩
  by_contra hnot
  have hqEq : q = 2 * k := by omega
  rw [hqEq] at hqPrime
  exact (Nat.not_prime_mul (by norm_num : 2 ≠ 1) (by omega : k ≠ 1)) hqPrime

abbrev PrimeColumnDescentWitness (k step : Nat) : Prop :=
  0 < step ∧ step < 2 * k ∧ Nat.Prime (2 * k - step)

theorem primeColumnDescentWitness_exists {k : Nat} (hk : 2 ≤ k) :
    ∃ step, PrimeColumnDescentWitness k step := by
  obtain ⟨q, hqPrime, _hkq, hqUpper⟩ :=
    exists_primeHeightBelow_double hk
  have hsub : 2 * k - (2 * k - q) = q := by omega
  exact ⟨2 * k - q, by omega, by omega, hsub.symm ▸ hqPrime⟩

noncomputable def firstPrimeColumnDescent (k : Nat) : Nat :=
  by
    exact if hk : 2 ≤ k then Nat.find (primeColumnDescentWitness_exists hk) else 0

theorem firstPrimeColumnDescent_spec {k : Nat} (hk : 2 ≤ k) :
    0 < firstPrimeColumnDescent k ∧
    firstPrimeColumnDescent k < 2 * k ∧
    Nat.Prime (2 * k - firstPrimeColumnDescent k) := by
  rw [firstPrimeColumnDescent, dif_pos hk]
  exact Nat.find_spec (primeColumnDescentWitness_exists hk)

theorem not_prime_before_firstPrimeColumnDescent
    {k step : Nat} (hk : 2 ≤ k)
    (hstep : step < firstPrimeColumnDescent k) :
    ¬ Nat.Prime (2 * k - step) := by
  intro hprime
  by_cases hstepZero : step = 0
  · subst step
    have htwoNeOne : (2 : Nat) ≠ 1 := by decide
    have hkNeOne : k ≠ 1 := by
      intro hkOne
      omega
    exact (Nat.not_prime_mul htwoNeOne hkNeOne) (by simpa using hprime)
  · rw [firstPrimeColumnDescent, dif_pos hk] at hstep
    exact (Nat.find_min (primeColumnDescentWitness_exists hk) hstep)
      ⟨Nat.pos_of_ne_zero hstepZero,
        hstep.trans (Nat.find_spec (primeColumnDescentWitness_exists hk)).2.1,
        hprime⟩

theorem primeColumnDownPoint_safe_before_firstPrime
    {p k step : Nat} (hp : Nat.Prime p) (hk : 2 ≤ k)
    (hkp : 2 * k < p)
    (hstep : step < firstPrimeColumnDescent k) :
    SafePoint (primeColumnDownPoint p (2 * k) step) := by
  have hheightLower : 2 ≤ 2 * k - step := by
    have hfirstPrime := (firstPrimeColumnDescent_spec hk).2.2.two_le
    have hfirstHeightLe :
        2 * k - firstPrimeColumnDescent k ≤ 2 * k - step := by omega
    exact hfirstPrime.trans hfirstHeightLe
  have hheightUpper : 2 * k - step < p := by omega
  by_contra hbad
  have hprime := primeColumn_bad_height_is_prime hp hheightLower hheightUpper hbad
  exact not_prime_before_firstPrimeColumnDescent hk hstep hprime

noncomputable def primeCorridorBoundaryAnchor (root : Nat × Nat) :
    LatticePoint :=
  primeColumnDownPoint root.1 (2 * root.2)
    (firstPrimeColumnDescent root.2)

theorem primeCorridorBoundaryAnchor_spec
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ primeCorridorRoots N) :
    primeCorridorBoundaryAnchor root ∈
        safeComponentFrontier (primeCorridorPoint root) ∧
      PrimePair (primeCorridorBoundaryAnchor root) := by
  rcases root with ⟨p, k⟩
  rcases Finset.mem_product.mp hroot with ⟨hpMem, hkMem⟩
  have hpData := Finset.mem_filter.mp hpMem
  have hp : Nat.Prime p := (Nat.mem_primesLE.mp hpData.1).2
  have hpLower : N < p := hpData.2
  have hk : 2 ≤ k := (Finset.mem_Icc.mp hkMem).1
  have hkUpper : k ≤ N / 2 := (Finset.mem_Icc.mp hkMem).2
  have hkp : 2 * k < p := by omega
  let first := firstPrimeColumnDescent k
  let predecessor := primeColumnDownPoint p (2 * k) (first - 1)
  let anchor := primeCorridorBoundaryAnchor (p, k)
  have hfirst := firstPrimeColumnDescent_spec hk
  have hpredecessorStep : first - 1 < first := by omega
  have hpredecessorReachable :
      predecessor ∈ safeComponent (primeCorridorPoint (p, k)) := by
    change SafeReachableFrom (primeCorridorPoint (p, k)) predecessor
    have hstartEq :
        primeCorridorPoint (p, k) = primeColumnDownPoint p (2 * k) 0 := by
      rfl
    rw [hstartEq]
    apply safeReachableFrom_primeColumnDownPoint (by omega)
    intro step hstep
    exact primeColumnDownPoint_safe_before_firstPrime hp hk hkp
      (hstep.trans_lt hpredecessorStep)
  have hadjacent : Adjacent predecessor anchor := by
    change Adjacent
      (primeColumnDownPoint p (2 * k) (first - 1))
      (primeColumnDownPoint p (2 * k) first)
    have hfirstEq : first - 1 + 1 = first := by omega
    simpa [hfirstEq] using
      (adjacent_primeColumnDownPoint_succ
        (p := p) (height := 2 * k) (step := first - 1) (by omega))
  have hanchorPrime : Nat.Prime anchor.y := by
    simpa [anchor, primeCorridorBoundaryAnchor, first,
      primeColumnDownPoint] using hfirst.2.2
  have hanchorPair : PrimePair anchor := by
    exact ⟨by simpa [anchor, primeCorridorBoundaryAnchor,
      primeColumnDownPoint] using hp, hanchorPrime⟩
  refine ⟨⟨?_, predecessor, hpredecessorReachable, hadjacent⟩,
    hanchorPair⟩
  exact primePair_not_mem_safeComponent hanchorPair

theorem exists_primePair_on_primeCorridorFrontier
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ primeCorridorRoots N) :
    ∃ anchor,
      anchor ∈ safeComponentFrontier (primeCorridorPoint root) ∧
      PrimePair anchor :=
  ⟨primeCorridorBoundaryAnchor root,
    (primeCorridorBoundaryAnchor_spec hroot).1,
    (primeCorridorBoundaryAnchor_spec hroot).2⟩

theorem exists_primePair_on_highPrimeCorridorFrontier
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ highPrimeCorridorRoots N) :
    ∃ anchor,
      anchor ∈ safeComponentFrontier (primeCorridorPoint root) ∧
      PrimePair anchor :=
  exists_primePair_on_primeCorridorFrontier
    (highPrimeCorridorRoots_subset N hroot)

end Erdos1212Kernel
end

/- Erdos1212Kernel.FixedRankRootCounting -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel


/-!
# Counting bounded corridor roots at fixed exact rank

The deterministic prime--prime boundary anchor of a corridor root lies one
edge outside its safe component.  Fixed-rank confinement therefore places
the root in a fixed box around that anchor.  The anchor map consequently has
uniformly bounded fibres, while its image lies in the set of prime pairs in a
linear-size box.  This gives the decisive extra logarithm.
-/

noncomputable def componentRankAnchorRadius (K : Nat) : Nat :=
  componentRankGap K + 1

noncomputable def fixedRankCorridorThreshold (K : Nat) : Nat :=
  4 * componentRankThreshold K + componentRankAnchorRadius K

theorem primeCorridorBoundaryAnchor_localized
    {N K : Nat} {root : Nat × Nat}
    (hN : fixedRankCorridorThreshold K ≤ N)
    (hroot : root ∈ boundedHighCorridorRootsOfRank N K) :
    let start := primeCorridorPoint root
    let anchor := primeCorridorBoundaryAnchor root
    PrimePair anchor ∧
      anchor.x ≤ start.x + componentRankAnchorRadius K ∧
      start.x ≤ anchor.x + componentRankAnchorRadius K ∧
      anchor.y ≤ start.y + componentRankAnchorRadius K ∧
      start.y ≤ anchor.y + componentRankAnchorRadius K := by
  classical
  have hrootRank :
      root ∈ boundedHighPrimeCorridorRoots N ∧
        exactBoundaryLabelRank (primeCorridorPoint root) = K := by
    simpa [boundedHighCorridorRootsOfRank] using hroot
  have hrootBounded :
      root ∈ highPrimeCorridorRoots N ∧
        ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root) := by
    simpa [boundedHighPrimeCorridorRoots] using hrootRank.1
  have hrootHigh := hrootBounded.1
  have hbounded := hrootBounded.2
  have hrank := hrootRank.2
  have hrootPrime := highPrimeCorridorRoots_subset N hrootHigh
  have hanchorSpec := primeCorridorBoundaryAnchor_spec hrootPrime
  let start := primeCorridorPoint root
  let anchor := primeCorridorBoundaryAnchor root
  obtain ⟨hanchorOutside, predecessor, hpredecessor, hadjacent⟩ :=
    hanchorSpec.1
  have hthresholdN : 4 * componentRankThreshold K ≤ N := by
    dsimp [fixedRankCorridorThreshold] at hN
    omega
  have hstartXLarge : componentRankThreshold K ≤ start.x := by
    rcases root with ⟨p, k⟩
    have hpData := Finset.mem_filter.mp
      (Finset.mem_product.mp hrootHigh).1
    dsimp [start, primeCorridorPoint]
    omega
  have hstartYLarge : componentRankThreshold K ≤ start.y := by
    rcases root with ⟨p, k⟩
    have hkData := Finset.mem_Icc.mp
      (Finset.mem_product.mp hrootHigh).2
    dsimp [start, primeCorridorPoint, highCorridorHeights] at hkData ⊢
    omega
  have hpredecessorBounds :=
    safeComponent_confined_of_exact_rank
      (hbounded := hbounded) hrank hstartXLarge hstartYLarge hpredecessor
  have hanchorXStep := adjacent_x_le_succ hadjacent
  have hpredecessorXStep := adjacent_x_le_succ (adjacent_symm hadjacent)
  have hanchorYStep := adjacent_y_le_succ hadjacent
  have hpredecessorYStep := adjacent_y_le_succ (adjacent_symm hadjacent)
  dsimp [componentRankAnchorRadius]
  exact ⟨hanchorSpec.2, by omega, by omega, by omega, by omega⟩

def coordinateWindow (center radius : Nat) : Finset Nat :=
  Finset.Icc (center - radius) (center + radius)

def pairToLatticePoint (coordinates : Nat × Nat) : LatticePoint :=
  ⟨coordinates.1, coordinates.2⟩

theorem pairToLatticePoint_injective : Function.Injective pairToLatticePoint := by
  intro left right heq
  have hx := congrArg LatticePoint.x heq
  have hy := congrArg LatticePoint.y heq
  exact Prod.ext hx hy

def latticeWindow (center : LatticePoint) (radius : Nat) : Finset LatticePoint :=
  ((coordinateWindow center.x radius) ×ˢ
      (coordinateWindow center.y radius)).image pairToLatticePoint

@[simp] theorem mem_latticeWindow
    {center point : LatticePoint} {radius : Nat} :
    point ∈ latticeWindow center radius ↔
      center.x ≤ point.x + radius ∧
      point.x ≤ center.x + radius ∧
      center.y ≤ point.y + radius ∧
      point.y ≤ center.y + radius := by
  constructor
  · intro hpoint
    obtain ⟨coordinates, hcoordinates, hcoordinatesEq⟩ :=
      Finset.mem_image.mp hpoint
    have hpair := Finset.mem_product.mp hcoordinates
    have hx := Finset.mem_Icc.mp hpair.1
    have hy := Finset.mem_Icc.mp hpair.2
    have hxeq : coordinates.1 = point.x :=
      congrArg LatticePoint.x hcoordinatesEq
    have hyeq : coordinates.2 = point.y :=
      congrArg LatticePoint.y hcoordinatesEq
    omega
  · rintro ⟨hxLower, hxUpper, hyLower, hyUpper⟩
    apply Finset.mem_image.mpr
    refine ⟨(point.x, point.y), ?_, rfl⟩
    apply Finset.mem_product.mpr
    constructor <;> apply Finset.mem_Icc.mpr <;> omega

theorem coordinateWindow_card_le (center radius : Nat) :
    (coordinateWindow center radius).card ≤ 2 * radius + 1 := by
  simp [coordinateWindow]
  omega

theorem latticeWindow_card_le (center : LatticePoint) (radius : Nat) :
    (latticeWindow center radius).card ≤ (2 * radius + 1) ^ 2 := by
  rw [latticeWindow, Finset.card_image_of_injective _ pairToLatticePoint_injective]
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul
    (coordinateWindow_card_le center.x radius)
    (coordinateWindow_card_le center.y radius)

def primePairBox (bound : Nat) : Finset LatticePoint :=
  ((Nat.primesLE bound) ×ˢ (Nat.primesLE bound)).image pairToLatticePoint

@[simp] theorem mem_primePairBox {bound : Nat} {point : LatticePoint} :
    point ∈ primePairBox bound ↔
      PrimePair point ∧ point.x ≤ bound ∧ point.y ≤ bound := by
  constructor
  · intro hpoint
    obtain ⟨coordinates, hcoordinates, hcoordinatesEq⟩ :=
      Finset.mem_image.mp hpoint
    have hpair := Finset.mem_product.mp hcoordinates
    have hx := Nat.mem_primesLE.mp hpair.1
    have hy := Nat.mem_primesLE.mp hpair.2
    have hxeq : coordinates.1 = point.x :=
      congrArg LatticePoint.x hcoordinatesEq
    have hyeq : coordinates.2 = point.y :=
      congrArg LatticePoint.y hcoordinatesEq
    have hxPrime : Nat.Prime point.x := by
      rw [← hxeq]
      exact hx.2
    have hyPrime : Nat.Prime point.y := by
      rw [← hyeq]
      exact hy.2
    have hxBound : point.x ≤ bound := by
      rw [← hxeq]
      exact hx.1
    have hyBound : point.y ≤ bound := by
      rw [← hyeq]
      exact hy.1
    exact ⟨⟨hxPrime, hyPrime⟩, hxBound, hyBound⟩
  · rintro ⟨⟨hxPrime, hyPrime⟩, hxBound, hyBound⟩
    apply Finset.mem_image.mpr
    refine ⟨(point.x, point.y), ?_, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hxBound, hxPrime⟩,
        Nat.mem_primesLE.mpr ⟨hyBound, hyPrime⟩⟩

theorem primePairBox_card (bound : Nat) :
    (primePairBox bound).card = (Nat.primeCounting bound) ^ 2 := by
  rw [primePairBox, Finset.card_image_of_injective _ pairToLatticePoint_injective]
  simp [pow_two]

noncomputable def fixedRankAnchorImage (N K : Nat) : Finset LatticePoint :=
  (boundedHighCorridorRootsOfRank N K).image primeCorridorBoundaryAnchor

noncomputable def fixedRankAnchorFiber (N K : Nat) (anchor : LatticePoint) :
    Finset (Nat × Nat) :=
  (boundedHighCorridorRootsOfRank N K).filter fun root ↦
    primeCorridorBoundaryAnchor root = anchor

theorem fixedRankAnchorFiber_card_le
    {N K : Nat} (hN : fixedRankCorridorThreshold K ≤ N)
    (anchor : LatticePoint) :
    (fixedRankAnchorFiber N K anchor).card ≤
      (2 * componentRankAnchorRadius K + 1) ^ 2 := by
  rw [← Finset.card_image_of_injective _ primeCorridorPoint_injective]
  calc
    ((fixedRankAnchorFiber N K anchor).image primeCorridorPoint).card
        ≤ (latticeWindow anchor (componentRankAnchorRadius K)).card := by
      apply Finset.card_le_card
      intro start hstart
      obtain ⟨root, hrootFiber, hrootPoint⟩ := Finset.mem_image.mp hstart
      have hrootData :
          root ∈ boundedHighCorridorRootsOfRank N K ∧
            primeCorridorBoundaryAnchor root = anchor := by
        simpa [fixedRankAnchorFiber] using hrootFiber
      have hlocalized := primeCorridorBoundaryAnchor_localized hN hrootData.1
      have hanchorEq := hrootData.2
      rw [← hrootPoint]
      apply mem_latticeWindow.mpr
      dsimp only at hlocalized
      rw [hanchorEq] at hlocalized
      exact ⟨hlocalized.2.1, hlocalized.2.2.1,
        hlocalized.2.2.2.1, hlocalized.2.2.2.2⟩
    _ ≤ (2 * componentRankAnchorRadius K + 1) ^ 2 :=
      latticeWindow_card_le anchor (componentRankAnchorRadius K)

theorem fixedRankAnchorImage_subset_primePairBox
    {N K : Nat} (hN : fixedRankCorridorThreshold K ≤ N) :
    fixedRankAnchorImage N K ⊆ primePairBox (8 * N) := by
  classical
  intro anchor hanchor
  obtain ⟨root, hroot, hrootAnchor⟩ := Finset.mem_image.mp hanchor
  have hrootRank :
      root ∈ boundedHighPrimeCorridorRoots N ∧
        exactBoundaryLabelRank (primeCorridorPoint root) = K := by
    simpa [boundedHighCorridorRootsOfRank] using hroot
  have hrootBounded :
      root ∈ highPrimeCorridorRoots N ∧
        ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root) := by
    simpa [boundedHighPrimeCorridorRoots] using hrootRank.1
  have hrootHigh := hrootBounded.1
  have hlocalized := primeCorridorBoundaryAnchor_localized hN hroot
  have hNRadius : componentRankAnchorRadius K ≤ N := by
    dsimp [fixedRankCorridorThreshold] at hN
    omega
  rcases root with ⟨p, k⟩
  have hpData := Finset.mem_filter.mp (Finset.mem_product.mp hrootHigh).1
  have hkData := Finset.mem_Icc.mp (Finset.mem_product.mp hrootHigh).2
  have hpBound : p ≤ 4 * N :=
    (Nat.mem_primesLE.mp hpData.1).1
  have hkUpper : k ≤ N / 2 := hkData.2
  rw [← hrootAnchor]
  apply mem_primePairBox.mpr
  dsimp only at hlocalized
  dsimp [primeCorridorPoint] at hlocalized
  exact ⟨hlocalized.1, by omega, by omega⟩

theorem boundedHighCorridorRootsOfRank_card_le
    {N K : Nat} (hN : fixedRankCorridorThreshold K ≤ N) :
    (boundedHighCorridorRootsOfRank N K).card ≤
      (Nat.primeCounting (8 * N)) ^ 2 *
        (2 * componentRankAnchorRadius K + 1) ^ 2 := by
  classical
  let roots := boundedHighCorridorRootsOfRank N K
  let anchors := fixedRankAnchorImage N K
  let fibreBound := (2 * componentRankAnchorRadius K + 1) ^ 2
  have himageCard : anchors.card ≤ (primePairBox (8 * N)).card :=
    Finset.card_le_card (fixedRankAnchorImage_subset_primePairBox hN)
  calc
    roots.card =
        ∑ anchor ∈ anchors,
          (fixedRankAnchorFiber N K anchor).card := by
      dsimp [roots, anchors, fixedRankAnchorFiber, fixedRankAnchorImage]
      simpa using
        (Finset.card_eq_sum_card_image
          primeCorridorBoundaryAnchor (boundedHighCorridorRootsOfRank N K))
    _ ≤ ∑ _anchor ∈ anchors, fibreBound := by
      apply Finset.sum_le_sum
      intro anchor _hanchor
      exact fixedRankAnchorFiber_card_le hN anchor
    _ = anchors.card * fibreBound := by simp
    _ ≤ (primePairBox (8 * N)).card * fibreBound :=
      Nat.mul_le_mul_right fibreBound himageCard
    _ = (Nat.primeCounting (8 * N)) ^ 2 *
        (2 * componentRankAnchorRadius K + 1) ^ 2 := by
      rw [primePairBox_card]

end Erdos1212Kernel
end

/- Erdos1212Kernel.ExplicitFixedRankRootCounting -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Explicit fixed-rank root envelope

This is the quantitative form needed by a growing-cutoff close.  The
prime--prime anchor still supplies the extra prime-counting factor, while the
entire fibre is now bounded by a fixed exponential in the exact boundary
rank.
-/

theorem componentRankAnchorDiameter_le (K : Nat) :
    2 * componentRankAnchorRadius K + 1 ≤
      5 * 16 ^ (K + 6) := by
  have hgap := componentRankGap_le_sixteen_pow K
  have hone : 1 ≤ 16 ^ (K + 6) := by
    exact Nat.one_le_pow' (K + 6) 15
  dsimp [componentRankAnchorRadius]
  omega

/-- The geometric threshold at which the prime--prime anchor count is
available is itself only exponential in the exact boundary rank.  This
explicit form is what permits a growing-rank split without hiding a
rank-dependent eventuality. -/
theorem fixedRankCorridorThreshold_le_exponential (K : Nat) :
    fixedRankCorridorThreshold K ≤ 14 * 16 ^ (K + 6) := by
  have hbase : 2 ^ (K + 6) ≤ 16 ^ (K + 6) :=
    Nat.pow_le_pow_left (by omega) _
  have hnthTwo : Nat.nth Nat.Prime (K + 5) ≤ 2 ^ (K + 6) := by
    simpa only [show K + 5 + 1 = K + 6 by omega] using
      nthPrime_le_two_pow_succ (K + 5)
  have hnth := hnthTwo.trans hbase
  have hgap := componentRankGap_le_sixteen_pow K
  have hone : 1 ≤ 16 ^ (K + 6) :=
    Nat.one_le_pow' (K + 6) 15
  dsimp [fixedRankCorridorThreshold, componentRankThreshold,
    componentRankAnchorRadius]
  omega

theorem boundedHighCorridorRootsOfRank_card_le_exponential
    {N K : Nat} (hN : fixedRankCorridorThreshold K ≤ N) :
    (boundedHighCorridorRootsOfRank N K).card ≤
      (Nat.primeCounting (8 * N)) ^ 2 *
        (5 * 16 ^ (K + 6)) ^ 2 := by
  refine (boundedHighCorridorRootsOfRank_card_le hN).trans ?_
  exact Nat.mul_le_mul_left _ <| by
    rw [pow_two, pow_two]
    exact Nat.mul_le_mul
      (componentRankAnchorDiameter_le K)
      (componentRankAnchorDiameter_le K)

end Erdos1212Kernel
end
