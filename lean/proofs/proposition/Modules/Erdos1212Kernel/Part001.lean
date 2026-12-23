import Erdos1212Kernel.Part000
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.NumberTheory.Chebyshev

/- Erdos1212Kernel.StateJacobsthalCompositeSurvivor -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Exact every-interval Jacobsthal contract for one literal finite prime
state.  `J` is an interval length, not an asymptotic surrogate. -/
def PrimeStateCoprimeGapBound (Q : Finset Nat) (J : Nat) : Prop :=
  0 < J ∧ ∀ lower, ∃ candidate,
    lower < candidate ∧ candidate ≤ lower + J ∧
      ∀ q ∈ Q, ¬ q ∣ candidate

theorem primeStateProduct_pos
    {Q : Finset Nat} (hprime : ∀ q ∈ Q, Nat.Prime q) :
    0 < ∏ q ∈ Q, q := by
  apply Finset.prod_pos
  intro q hq
  exact (hprime q hq).pos

/-- The elementary product-period bound supplies the nonempty exact contract.
The later Vaughan--Iwaniec producer improves only its size. -/
theorem exists_primeStateCoprimeGapBound_product
    {Q : Finset Nat} (hprime : ∀ q ∈ Q, Nat.Prime q) :
    PrimeStateCoprimeGapBound Q ((∏ q ∈ Q, q) + 1) := by
  let M := ∏ q ∈ Q, q
  have hM : 0 < M := primeStateProduct_pos hprime
  refine ⟨by positivity, fun lower => ?_⟩
  let candidate := (lower / M + 1) * M + 1
  have hdecompose : lower % M + M * (lower / M) = lower :=
    Nat.mod_add_div lower M
  have hmod : lower % M < M := Nat.mod_lt lower hM
  have hlower : lower < candidate := by
    dsimp [candidate]
    rw [Nat.add_mul, Nat.mul_comm (lower / M) M]
    omega
  have hupper : candidate ≤ lower + (M + 1) := by
    dsimp [candidate]
    rw [Nat.add_mul, Nat.mul_comm (lower / M) M]
    omega
  refine ⟨candidate, hlower, hupper, ?_⟩
  intro q hq hqCandidate
  have hqM : q ∣ M := by
    dsimp [M]
    exact Finset.dvd_prod_of_mem id hq
  have hqProduct : q ∣ (lower / M + 1) * M :=
    dvd_mul_of_dvd_right hqM _
  have hqOne : q ∣ 1 := by
    exact (Nat.dvd_add_iff_right hqProduct).mpr (by
      simpa [candidate] using hqCandidate)
  exact (hprime q hq).not_dvd_one hqOne

/-- Paper-faithful missing-prime multiplication.  A coprime candidate `t`
becomes the composite coordinate `r*t`, where `r` is a bounded prime absent
from the actual state. -/
theorem exists_primeStateCompositeSurvivor_of_coprimeGap
    {K J lower : Nat} {Q : Finset Nat}
    (hcard : Q.card ≤ K)
    (hprime : ∀ q ∈ Q, Nat.Prime q)
    (hgap : PrimeStateCoprimeGapBound Q J)
    (hlower : Nat.nth Nat.Prime K ≤ lower) :
    ∃ survivor,
      lower < survivor ∧
      survivor ≤ lower + Nat.nth Nat.Prime K * J ∧
      Composite survivor ∧
      ∀ q ∈ Q, ¬ q ∣ survivor := by
  obtain ⟨r, hrPrime, hrMissing, hrBound⟩ :=
    exists_missing_bounded_prime hcard
  have hrPos : 0 < r := hrPrime.pos
  have hrLeLower : r ≤ lower := hrBound.trans hlower
  have hlowerDiv : 1 ≤ lower / r :=
    (Nat.one_le_div_iff hrPos).2 hrLeLower
  obtain ⟨t, htLower, htUpper, htAvoids⟩ := hgap.2 (lower / r)
  have htOne : 1 < t := hlowerDiv.trans_lt htLower
  have hlowerProduct : lower < r * t := by
    have hquotient : lower < r * (lower / r + 1) := by
      have hmod : lower % r < r := Nat.mod_lt lower hrPos
      have hdecompose : lower % r + r * (lower / r) = lower :=
        Nat.mod_add_div lower r
      rw [Nat.mul_add]
      omega
    exact hquotient.trans_le (Nat.mul_le_mul_left r (by omega))
  have hupperProduct : r * t ≤
      lower + Nat.nth Nat.Prime K * J := by
    have hmul := Nat.mul_le_mul_left r htUpper
    have hfloor : r * (lower / r) ≤ lower := Nat.mul_div_le lower r
    have hgapMul : r * J ≤ Nat.nth Nat.Prime K * J :=
      Nat.mul_le_mul_right J hrBound
    calc
      r * t ≤ r * (lower / r + J) := hmul
      _ = r * (lower / r) + r * J := by rw [Nat.mul_add]
      _ ≤ lower + Nat.nth Nat.Prime K * J :=
        Nat.add_le_add hfloor hgapMul
  refine ⟨r * t, hlowerProduct, hupperProduct,
    ⟨r, t, hrPrime.one_lt, htOne, rfl⟩, ?_⟩
  intro q hq hqProduct
  have hqPrime := hprime q hq
  rcases hqPrime.dvd_mul.mp hqProduct with hqr | hqt
  · have hqEq : q = r :=
      (Nat.prime_dvd_prime_iff_eq hqPrime hrPrime).mp hqr
    exact hrMissing (hqEq ▸ hq)
  · exact htAvoids q hq hqt

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.FixedCompositeProgressionSurvivor -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def fixedProgressionBase (step residue lower : Nat) : Nat :=
  ((lower + (step - residue)) / step) * step + residue

def fixedProgressionCandidate
    (step residue lower index : Nat) : Nat :=
  fixedProgressionBase step residue lower + index * step

theorem fixedProgressionCandidate_eq
    (step residue lower index : Nat) :
    fixedProgressionCandidate step residue lower index =
      step * (((lower + (step - residue)) / step) + index) + residue := by
  unfold fixedProgressionCandidate fixedProgressionBase
  ring

theorem not_dvd_fixedProgressionCandidate
    {step residue lower index q : Nat}
    (hqStep : q ∣ step) (hqResidue : ¬ q ∣ residue) :
    ¬ q ∣ fixedProgressionCandidate step residue lower index := by
  intro hcandidate
  rw [fixedProgressionCandidate_eq] at hcandidate
  have hproduct :
      q ∣ step * (((lower + (step - residue)) / step) + index) :=
    dvd_mul_of_dvd_left hqStep _
  exact hqResidue ((Nat.dvd_add_iff_right hproduct).mpr hcandidate)

theorem fixedProgressionBase_gt
    {step residue lower : Nat}
    (hstep : 0 < step) (hresidueStep : residue < step) :
    lower < fixedProgressionBase step residue lower := by
  have hmod : (lower + (step - residue)) % step < step :=
    Nat.mod_lt _ hstep
  have hdecompose :
      (lower + (step - residue)) % step +
          step * ((lower + (step - residue)) / step) =
        lower + (step - residue) := Nat.mod_add_div _ _
  unfold fixedProgressionBase
  rw [Nat.mul_comm ((lower + (step - residue)) / step) step]
  omega

theorem fixedProgressionBase_le
    {step residue lower : Nat}
    (hresidueStep : residue ≤ step) :
    fixedProgressionBase step residue lower ≤ lower + step := by
  have hfloor :
      ((lower + (step - residue)) / step) * step ≤
        lower + (step - residue) := Nat.div_mul_le_self _ _
  unfold fixedProgressionBase
  omega

theorem fixedProgressionCandidate_gt
    {step residue lower index : Nat}
    (hstep : 0 < step) (hresidueStep : residue < step) :
    lower < fixedProgressionCandidate step residue lower index :=
  (fixedProgressionBase_gt hstep hresidueStep).trans_le
    (Nat.le_add_right _ _)

theorem fixedProgressionCandidate_le
    {step residue lower K index : Nat}
    (hresidueStep : residue ≤ step) (hindex : index ≤ K) :
    fixedProgressionCandidate step residue lower index ≤
      lower + step * (K + 1) := by
  unfold fixedProgressionCandidate
  have hbase := fixedProgressionBase_le
    (lower := lower) hresidueStep
  have hmul := Nat.mul_le_mul_right step hindex
  calc
    fixedProgressionBase step residue lower + index * step ≤
        (lower + step) + index * step := Nat.add_le_add_right hbase _
    _ ≤ (lower + step) + K * step := Nat.add_le_add_left hmul _
    _ = lower + step * (K + 1) := by ring

def fixedProgressionKilledIndices
    (step residue lower K q : Nat) : Finset Nat :=
  (Finset.range (K + 1)).filter fun index =>
    q ∣ fixedProgressionCandidate step residue lower index

theorem fixedProgressionKilledIndices_card_le_one
    {step residue lower K q : Nat}
    (hqPrime : Nat.Prime q) (hKq : K < q)
    (hqStep : ¬ q ∣ step) :
    (fixedProgressionKilledIndices step residue lower K q).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro left right hleft hright
  have hleftData := Finset.mem_filter.mp hleft
  have hrightData := Finset.mem_filter.mp hright
  have hleftBound : left ≤ K := by
    have := Finset.mem_range.mp hleftData.1
    omega
  have hrightBound : right ≤ K := by
    have := Finset.mem_range.mp hrightData.1
    omega
  rcases le_total left right with hle | hle
  · have hqDifference :
        q ∣ fixedProgressionCandidate step residue lower right -
          fixedProgressionCandidate step residue lower left :=
      Nat.dvd_sub hrightData.2 hleftData.2
    have hdifferenceEq :
        fixedProgressionCandidate step residue lower right -
            fixedProgressionCandidate step residue lower left =
          (right - left) * step := by
      unfold fixedProgressionCandidate
      rw [Nat.add_sub_add_left, Nat.sub_mul]
    rw [hdifferenceEq] at hqDifference
    rcases hqPrime.dvd_mul.mp hqDifference with hqIndex | hqStep'
    · by_contra hne
      have hpositive : 0 < right - left :=
        Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
      have hqLe : q ≤ right - left := Nat.le_of_dvd hpositive hqIndex
      omega
    · exact False.elim (hqStep hqStep')
  · have hqDifference :
        q ∣ fixedProgressionCandidate step residue lower left -
          fixedProgressionCandidate step residue lower right :=
      Nat.dvd_sub hleftData.2 hrightData.2
    have hdifferenceEq :
        fixedProgressionCandidate step residue lower left -
            fixedProgressionCandidate step residue lower right =
          (left - right) * step := by
      unfold fixedProgressionCandidate
      rw [Nat.add_sub_add_left, Nat.sub_mul]
    rw [hdifferenceEq] at hqDifference
    rcases hqPrime.dvd_mul.mp hqDifference with hqIndex | hqStep'
    · by_contra hne
      have hpositive : 0 < left - right :=
        Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
      have hqLe : q ≤ left - right := Nat.le_of_dvd hpositive hqIndex
      omega
    · exact False.elim (hqStep hqStep')

def fixedProgressionKilledIndicesRange
    (step residue lower length q : Nat) : Finset Nat :=
  (Finset.range length).filter fun index =>
    q ∣ fixedProgressionCandidate step residue lower index

/-- In a progression whose step is invertible modulo `q`, each quotient block
of `q` consecutive indices contains at most one killed index. -/
theorem fixedProgressionKilledIndicesRange_card_le
    {step residue lower length q : Nat}
    (hqPrime : Nat.Prime q) (hqStep : ¬ q ∣ step) :
    (fixedProgressionKilledIndicesRange
        step residue lower length q).card ≤ length / q + 1 := by
  let killed := fixedProgressionKilledIndicesRange
    step residue lower length q
  calc
    killed.card ≤ (Finset.range (length / q + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun index => index / q)
      · intro index hindex
        have hi : index < length :=
          Finset.mem_range.mp (Finset.mem_filter.mp hindex).1
        apply Finset.mem_range.mpr
        have hdiv := Nat.div_le_div_right (c := q) (Nat.le_of_lt hi)
        exact Nat.lt_succ_of_le hdiv
      · intro first hfirst second hsecond hquotient
        change first / q = second / q at hquotient
        have hfirstData := Finset.mem_filter.mp hfirst
        have hsecondData := Finset.mem_filter.mp hsecond
        have hfirstDecompose :
            first % q + q * (first / q) = first := Nat.mod_add_div first q
        have hsecondDecompose :
            second % q + q * (second / q) = second := Nat.mod_add_div second q
        have hfirstMod : first % q < q := Nat.mod_lt _ hqPrime.pos
        have hsecondMod : second % q < q := Nat.mod_lt _ hqPrime.pos
        have hqpart : q * (first / q) = q * (second / q) := by
          rw [hquotient]
        rcases le_total first second with hle | hle
        · have hqDifference :
              q ∣ fixedProgressionCandidate step residue lower second -
                fixedProgressionCandidate step residue lower first :=
            Nat.dvd_sub hsecondData.2 hfirstData.2
          have hdifferenceEq :
              fixedProgressionCandidate step residue lower second -
                  fixedProgressionCandidate step residue lower first =
                (second - first) * step := by
            unfold fixedProgressionCandidate
            rw [Nat.add_sub_add_left, Nat.sub_mul]
          rw [hdifferenceEq] at hqDifference
          have hqIndex : q ∣ second - first := by
            rcases hqPrime.dvd_mul.mp hqDifference with hindex | hstep
            · exact hindex
            · exact False.elim (hqStep hstep)
          have hdifferenceLt : second - first < q := by
            omega
          have hzero : second - first = 0 :=
            Nat.eq_zero_of_dvd_of_lt hqIndex hdifferenceLt
          omega
        · have hqDifference :
              q ∣ fixedProgressionCandidate step residue lower first -
                fixedProgressionCandidate step residue lower second :=
            Nat.dvd_sub hfirstData.2 hsecondData.2
          have hdifferenceEq :
              fixedProgressionCandidate step residue lower first -
                  fixedProgressionCandidate step residue lower second =
                (first - second) * step := by
            unfold fixedProgressionCandidate
            rw [Nat.add_sub_add_left, Nat.sub_mul]
          rw [hdifferenceEq] at hqDifference
          have hqIndex : q ∣ first - second := by
            rcases hqPrime.dvd_mul.mp hqDifference with hindex | hstep
            · exact hindex
            · exact False.elim (hqStep hstep)
          have hdifferenceLt : first - second < q := by
            omega
          have hzero : first - second = 0 :=
            Nat.eq_zero_of_dvd_of_lt hqIndex hdifferenceLt
          omega
    _ = length / q + 1 := by simp
def fixedProgressionBadIndices
    (step residue lower K : Nat) (R : Finset Nat) : Finset Nat :=
  (Finset.range (K + 1)).filter fun index =>
    ∃ q ∈ R, q ∣ fixedProgressionCandidate step residue lower index

theorem fixedProgressionBadIndices_eq_biUnion
    (step residue lower K : Nat) (R : Finset Nat) :
    fixedProgressionBadIndices step residue lower K R =
      R.biUnion (fixedProgressionKilledIndices step residue lower K) := by
  ext index
  constructor
  · intro hindex
    obtain ⟨hindexRange, q, hq, hqDvd⟩ :=
      Finset.mem_filter.mp hindex
    exact Finset.mem_biUnion.mpr
      ⟨q, hq, Finset.mem_filter.mpr ⟨hindexRange, hqDvd⟩⟩
  · intro hindex
    obtain ⟨q, hq, hindexKilled⟩ := Finset.mem_biUnion.mp hindex
    obtain ⟨hindexRange, hqDvd⟩ := Finset.mem_filter.mp hindexKilled
    exact Finset.mem_filter.mpr ⟨hindexRange, q, hq, hqDvd⟩

theorem fixedProgressionBadIndices_card_le
    {step residue lower K : Nat} {R : Finset Nat}
    (hprime : ∀ q ∈ R, Nat.Prime q)
    (hKq : ∀ q ∈ R, K < q)
    (hstep : ∀ q ∈ R, ¬ q ∣ step) :
    (fixedProgressionBadIndices step residue lower K R).card ≤ R.card := by
  rw [fixedProgressionBadIndices_eq_biUnion]
  calc
    (R.biUnion (fixedProgressionKilledIndices step residue lower K)).card ≤
        ∑ q ∈ R,
          (fixedProgressionKilledIndices step residue lower K q).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ R, 1 := by
      exact Finset.sum_le_sum fun q hq =>
        fixedProgressionKilledIndices_card_le_one
          (hprime q hq) (hKq q hq) (hstep q hq)
    _ = R.card := by simp

/-- Generic `K+1`-candidate survivor for a fixed arithmetic progression.
Composite and permanent-prime properties are supplied separately by the
chosen progression. -/
theorem exists_fixedProgressionPaidSurvivor
    {step residue lower K : Nat} {R : Finset Nat}
    (hstepPos : 0 < step) (hresidueStep : residue < step)
    (hcard : R.card ≤ K)
    (hprime : ∀ q ∈ R, Nat.Prime q)
    (hKq : ∀ q ∈ R, K < q)
    (hstepAvoid : ∀ q ∈ R, ¬ q ∣ step) :
    ∃ index,
      index ≤ K ∧
      lower < fixedProgressionCandidate step residue lower index ∧
      fixedProgressionCandidate step residue lower index ≤
        lower + step * (K + 1) ∧
      ∀ q ∈ R,
        ¬ q ∣ fixedProgressionCandidate step residue lower index := by
  have hbadCard :
      (fixedProgressionBadIndices step residue lower K R).card ≤ K :=
    (fixedProgressionBadIndices_card_le hprime hKq hstepAvoid).trans hcard
  have hbadLt :
      (fixedProgressionBadIndices step residue lower K R).card <
        (Finset.range (K + 1)).card := by
    simpa using Nat.lt_of_le_of_lt hbadCard (Nat.lt_succ_self K)
  obtain ⟨index, hindexRange, hindexGood⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hbadLt
  have hindex : index ≤ K := by
    have := Finset.mem_range.mp hindexRange
    omega
  refine ⟨index, hindex,
    fixedProgressionCandidate_gt hstepPos hresidueStep,
    fixedProgressionCandidate_le (Nat.le_of_lt hresidueStep) hindex, ?_⟩
  intro q hq hqDvd
  apply hindexGood
  rw [fixedProgressionBadIndices, Finset.mem_filter]
  exact ⟨hindexRange, q, hq, hqDvd⟩

end


end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanJacobsthalLargePrimeComparison -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def primeStateAvoidingIndices
    (Q : Finset Nat) (lower length : Nat) : Finset Nat :=
  (Finset.range length).filter fun index =>
    ∀ q ∈ Q, ¬ q ∣ lower + 1 + index

def primeStateSmallPart (Q : Finset Nat) (cutoff : Nat) : Finset Nat :=
  Q.filter fun q => q ≤ cutoff

def primeStateLargePart (Q : Finset Nat) (cutoff : Nat) : Finset Nat :=
  Q.filter fun q => cutoff < q

def primeStateLargeKilledIndices
    (Q : Finset Nat) (cutoff lower length : Nat) : Finset Nat :=
  (primeStateLargePart Q cutoff).biUnion fun q =>
    fixedProgressionKilledIndicesRange 1 0 lower length q

theorem fixedProgressionCandidate_one_zero
    (lower index : Nat) :
    fixedProgressionCandidate 1 0 lower index = lower + 1 + index := by
  simp [fixedProgressionCandidate, fixedProgressionBase]

theorem primeStateAvoidingSmall_subset_full_union_largeKilled
    (Q : Finset Nat) (cutoff lower length : Nat) :
    primeStateAvoidingIndices (primeStateSmallPart Q cutoff) lower length ⊆
      primeStateAvoidingIndices Q lower length ∪
        primeStateLargeKilledIndices Q cutoff lower length := by
  classical
  intro index hindex
  have hindexData := Finset.mem_filter.mp hindex
  by_cases hfull : ∀ q ∈ Q, ¬ q ∣ lower + 1 + index
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨hindexData.1, hfull⟩)
  · apply Finset.mem_union_right
    rw [primeStateLargeKilledIndices, Finset.mem_biUnion]
    push Not at hfull
    obtain ⟨q, hq, hqDvd⟩ := hfull
    have hqLarge : cutoff < q := by
      by_contra hnotLarge
      have hqSmall : q ∈ primeStateSmallPart Q cutoff :=
        Finset.mem_filter.mpr ⟨hq, by omega⟩
      exact hindexData.2 q hqSmall hqDvd
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, hqLarge⟩, ?_⟩
    apply Finset.mem_filter.mpr
    rw [fixedProgressionCandidate_one_zero]
    exact ⟨hindexData.1, hqDvd⟩

theorem primeStateLargeKilledIndices_card_le_sum
    {Q : Finset Nat} {cutoff lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (primeStateLargeKilledIndices Q cutoff lower length).card ≤
      ∑ q ∈ primeStateLargePart Q cutoff, (length / q + 1) := by
  unfold primeStateLargeKilledIndices
  calc
    ((primeStateLargePart Q cutoff).biUnion fun q =>
        fixedProgressionKilledIndicesRange 1 0 lower length q).card ≤
      ∑ q ∈ primeStateLargePart Q cutoff,
        (fixedProgressionKilledIndicesRange 1 0 lower length q).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ q ∈ primeStateLargePart Q cutoff, (length / q + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqData := Finset.mem_filter.mp hq
      exact fixedProgressionKilledIndicesRange_card_le
        (hprime q hqData.1) (hprime q hqData.1).not_dvd_one

theorem nat_div_anti_right
    {numerator left right : Nat} (hleft : 0 < left) (hle : left ≤ right) :
    numerator / right ≤ numerator / left := by
  apply (Nat.le_div_iff_mul_le hleft).2
  calc
    numerator / right * left ≤ numerator / right * right :=
      Nat.mul_le_mul_left _ hle
    _ ≤ numerator := Nat.div_mul_le_self numerator right

theorem primeStateLargeKilledIndices_card_le
    {Q : Finset Nat} {cutoff lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hcutoff : 0 < cutoff) :
    (primeStateLargeKilledIndices Q cutoff lower length).card ≤
      Q.card * (length / cutoff + 1) := by
  have hsum := primeStateLargeKilledIndices_card_le_sum
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length) hprime
  calc
    (primeStateLargeKilledIndices Q cutoff lower length).card ≤
        ∑ q ∈ primeStateLargePart Q cutoff, (length / q + 1) := hsum
    _ ≤ ∑ _q ∈ primeStateLargePart Q cutoff,
        (length / cutoff + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqLarge := (Finset.mem_filter.mp hq).2
      exact Nat.add_le_add_right
        (nat_div_anti_right hcutoff (by omega)) 1
    _ = (primeStateLargePart Q cutoff).card *
        (length / cutoff + 1) := by simp
    _ ≤ Q.card * (length / cutoff + 1) := by
      exact Nat.mul_le_mul_right _
        (Finset.card_le_card (Finset.filter_subset _ _))

/-- Vaughan's exact large-prime comparison, before the Rosser lower sieve.
The loss is charged only to actual state primes above `cutoff`. -/
theorem primeStateAvoiding_full_card_lower
    {Q : Finset Nat} {cutoff lower length : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hcutoff : 0 < cutoff) :
    (primeStateAvoidingIndices (primeStateSmallPart Q cutoff)
        lower length).card - Q.card * (length / cutoff + 1) ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have hsubset := primeStateAvoidingSmall_subset_full_union_largeKilled
    Q cutoff lower length
  have hcardSubset := Finset.card_le_card hsubset
  have hunion := Finset.card_union_le
    (primeStateAvoidingIndices Q lower length)
    (primeStateLargeKilledIndices Q cutoff lower length)
  have hbad := primeStateLargeKilledIndices_card_le
    (Q := Q) (cutoff := cutoff) (lower := lower) (length := length)
    hprime hcutoff
  omega

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.VaughanIntervalLowerSieve -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped ArithmeticFunction BigOperators
open Finset Nat


theorem primeFinsetProduct_squarefree
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    Squarefree (∏ q ∈ Q, q) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp
  by_contra hsq
  by_cases hpQ : p ∈ Q
  · rw [← Finset.mul_prod_erase (a := p) (h := hpQ),
      mul_dvd_mul_iff_left hp.ne_zero] at hsq
    obtain ⟨q, hqMem, hpDvdQ⟩ :=
      Prime.exists_mem_finset_dvd hp.prime hsq
    rw [Finset.mem_erase] at hqMem
    exact hqMem.1 ((Nat.prime_dvd_prime_iff_eq hp
      (hprime q hqMem.2)).mp hpDvdQ).symm
  · have hpDvdProduct : p ∣ ∏ q ∈ Q, q :=
      (dvd_mul_right p p).trans hsq
    obtain ⟨q, hqMem, hpDvdQ⟩ :=
      Prime.exists_mem_finset_dvd hp.prime hpDvdProduct
    have hpEqQ := (Nat.prime_dvd_prime_iff_eq hp
      (hprime q hqMem)).mp hpDvdQ
    exact hpQ (hpEqQ ▸ hqMem)

def vaughanIntervalNu : ArithmeticFunction Real :=
  (ArithmeticFunction.zeta : ArithmeticFunction Real).pdiv
    ArithmeticFunction.id

theorem vaughanIntervalNu_apply_of_ne_zero {n : Nat} (hn : n ≠ 0) :
    vaughanIntervalNu n = (n : Real)⁻¹ := by
  simp [vaughanIntervalNu, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    ArithmeticFunction.id_apply, hn]

/-- The exact consecutive interval used in Vaughan's small-state sieve. -/
def vaughanIntervalSieve
    (Q : Finset Nat) (lower length : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) : BoundingSieve where
  support := Finset.Ioc lower (lower + length)
  prodPrimes := ∏ q ∈ Q, q
  prodPrimes_squarefree := primeFinsetProduct_squarefree Q hprime
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := length
  nu := vaughanIntervalNu
  nu_mult := by
    unfold vaughanIntervalNu
    arith_mult
  nu_pos_of_prime := by
    intro p hp _hpDvd
    rw [vaughanIntervalNu_apply_of_ne_zero hp.ne_zero]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _hpDvd
    rw [vaughanIntervalNu_apply_of_ne_zero hp.ne_zero]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem card_Ioc_filter_dvd_eq_div_sub
    (d lower upper : Nat) (hlower : lower ≤ upper) :
    ((Finset.Ioc lower upper).filter fun value => d ∣ value).card =
      upper / d - lower / d := by
  have hsets :
      ((Finset.Ioc lower upper).filter fun value => d ∣ value) =
        ((Finset.Ioc 0 upper).filter fun value => d ∣ value) \
          ((Finset.Ioc 0 lower).filter fun value => d ∣ value) := by
    ext value
    simp
    omega
  have hsubset :
      ((Finset.Ioc 0 lower).filter fun value => d ∣ value) ⊆
        ((Finset.Ioc 0 upper).filter fun value => d ∣ value) := by
    intro value hvalue
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hvalue ⊢
    exact ⟨⟨hvalue.1.1, hvalue.1.2.trans hlower⟩, hvalue.2⟩
  rw [hsets, Finset.card_sdiff_of_subset hsubset,
    Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]

theorem vaughanIntervalSieve_multSum_eq
    (Q : Finset Nat) (lower length d : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (vaughanIntervalSieve Q lower length hprime).multSum d =
      (((Finset.Ioc lower (lower + length)).filter fun value =>
        d ∣ value).card : Real) := by
  change (∑ value ∈ Finset.Ioc lower (lower + length),
    if d ∣ value then (1 : Real) else 0) = _
  rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  norm_cast

theorem vaughanIntervalSieve_rem_eq
    (Q : Finset Nat) (lower length d : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hd : d ≠ 0) :
    (vaughanIntervalSieve Q lower length hprime).rem d =
      (((lower + length) / d - lower / d : Nat) : Real) -
        (d : Real)⁻¹ * length := by
  rw [BoundingSieve.rem, vaughanIntervalSieve_multSum_eq,
    card_Ioc_filter_dvd_eq_div_sub d lower (lower + length) (by omega)]
  simp [vaughanIntervalSieve, vaughanIntervalNu_apply_of_ne_zero hd]

theorem vaughanIntervalSieve_abs_rem_le_one
    (Q : Finset Nat) (lower length d : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hd : d ≠ 0) :
    |(vaughanIntervalSieve Q lower length hprime).rem d| ≤ 1 := by
  rw [vaughanIntervalSieve_rem_eq Q lower length d hprime hd]
  have hquot : lower / d ≤ (lower + length) / d :=
    Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hquot]
  have hlowerFloor :
      ((lower / d : Nat) : Real) ≤ (lower : Real) / d :=
    Nat.cast_div_le
  have hlowerCeil :
      (lower : Real) / d < ((lower / d : Nat) : Real) + 1 := by
    have h := Nat.lt_floor_add_one ((lower : Real) / d)
    rw [Nat.floor_div_eq_div] at h
    exact h
  have hupperFloor :
      ((((lower + length) / d : Nat) : Real)) ≤
        ((lower + length : Nat) : Real) / d :=
    Nat.cast_div_le
  have hupperCeil :
      ((lower + length : Nat) : Real) / d <
        (((lower + length) / d : Nat) : Real) + 1 := by
    have h := Nat.lt_floor_add_one (((lower + length : Nat) : Real) / d)
    rw [Nat.floor_div_eq_div] at h
    exact h
  have hsplit :
      ((lower + length : Nat) : Real) / d =
        (lower : Real) / d + (length : Real) / d := by
    push_cast
    ring
  have hinvLength :
      (d : Real)⁻¹ * length = (length : Real) / d := by
    ring
  rw [hinvLength]
  rw [abs_le]
  constructor <;> rw [hsplit] at hupperFloor hupperCeil <;>
    norm_num at * <;> linarith

theorem coprime_primeFinsetProduct_iff
    {Q : Finset Nat} {value : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    Nat.Coprime (∏ q ∈ Q, q) value ↔
      ∀ q ∈ Q, ¬q ∣ value := by
  rw [Nat.coprime_prod_left_iff]
  apply forall_congr'
  intro q
  apply imp_congr_right
  intro hq
  exact (hprime q hq).coprime_iff_not_dvd

theorem vaughanIntervalSieve_siftedSum_eq_avoidingNumbers
    (Q : Finset Nat) (lower length : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (vaughanIntervalSieve Q lower length hprime).siftedSum =
      (((Finset.Ioc lower (lower + length)).filter fun value =>
        ∀ q ∈ Q, ¬q ∣ value).card : Real) := by
  unfold BoundingSieve.siftedSum
  change (∑ value ∈ Finset.Ioc lower (lower + length),
    if Nat.Coprime (∏ q ∈ Q, q) value then (1 : Real) else 0) = _
  rw [← Finset.sum_filter]
  calc
    (∑ _value ∈
        (Finset.Ioc lower (lower + length)).filter fun value =>
          Nat.Coprime (∏ q ∈ Q, q) value, (1 : Real)) =
        (((Finset.Ioc lower (lower + length)).filter fun value =>
          Nat.Coprime (∏ q ∈ Q, q) value).card : Real) := by simp
    _ = _ := by
      have hsets :
          (Finset.Ioc lower (lower + length)).filter (fun value =>
            Nat.Coprime (∏ q ∈ Q, q) value) =
          (Finset.Ioc lower (lower + length)).filter (fun value =>
            ∀ q ∈ Q, ¬q ∣ value) := by
        ext value
        simp [coprime_primeFinsetProduct_iff hprime]
      rw [hsets]

theorem primeStateAvoidingIndices_card_eq_avoidingNumbers
    (Q : Finset Nat) (lower length : Nat) :
    (primeStateAvoidingIndices Q lower length).card =
      ((Finset.Ioc lower (lower + length)).filter fun value =>
        ∀ q ∈ Q, ¬q ∣ value).card := by
  let candidate := fun index : Nat => lower + 1 + index
  have hinjective : Function.Injective candidate := by
    intro left right heq
    dsimp [candidate] at heq
    omega
  have himage :
      (primeStateAvoidingIndices Q lower length).image candidate =
        (Finset.Ioc lower (lower + length)).filter fun value =>
          ∀ q ∈ Q, ¬q ∣ value := by
    ext value
    constructor
    · intro hvalue
      obtain ⟨index, hindex, rfl⟩ := Finset.mem_image.mp hvalue
      have hindexData := Finset.mem_filter.mp hindex
      have hindexLt : index < length :=
        Finset.mem_range.mp hindexData.1
      apply Finset.mem_filter.mpr
      exact ⟨by
        rw [Finset.mem_Ioc]
        dsimp [candidate]
        omega, hindexData.2⟩
    · intro hvalue
      have hvalueData := Finset.mem_filter.mp hvalue
      have hlowerValue : lower + 1 ≤ value := by
        rw [Finset.mem_Ioc] at hvalueData
        omega
      let index := value - (lower + 1)
      have hcandidate : candidate index = value := by
        dsimp [candidate, index]
        omega
      apply Finset.mem_image.mpr
      refine ⟨index, ?_, hcandidate⟩
      apply Finset.mem_filter.mpr
      constructor
      · rw [Finset.mem_range]
        rw [Finset.mem_Ioc] at hvalueData
        dsimp [index]
        omega
      · intro q hq hdvd
        apply hvalueData.2 q hq
        have hcandEq : lower + 1 + index = value := by
          simpa [candidate] using hcandidate
        rwa [← hcandEq]
  calc
    (primeStateAvoidingIndices Q lower length).card =
        ((primeStateAvoidingIndices Q lower length).image candidate).card :=
      (Finset.card_image_of_injective _ hinjective).symm
    _ = _ := congrArg Finset.card himage

theorem vaughanIntervalSieve_siftedSum_eq_primeStateAvoiding_card
    (Q : Finset Nat) (lower length : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (vaughanIntervalSieve Q lower length hprime).siftedSum =
      (primeStateAvoidingIndices Q lower length).card := by
  rw [vaughanIntervalSieve_siftedSum_eq_avoidingNumbers,
    primeStateAvoidingIndices_card_eq_avoidingNumbers]

theorem BoundingSieve.iwaniecCubic_errSum_le_divisors_card
    (Q : Finset Nat) (lower length r y : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (vaughanIntervalSieve Q lower length hprime).errSum
        (iwaniecCubicLowerMoebius r y) ≤
      ((∏ q ∈ Q, q).divisors.card : Real) := by
  unfold BoundingSieve.errSum
  calc
    (∑ d ∈ (∏ q ∈ Q, q).divisors,
        |iwaniecCubicLowerMoebius r y d| *
          |(vaughanIntervalSieve Q lower length hprime).rem d|) ≤
      ∑ _d ∈ (∏ q ∈ Q, q).divisors, (1 : Real) := by
        apply Finset.sum_le_sum
        intro d hdDiv
        have hd : d ≠ 0 := by
          have hproduct : (∏ q ∈ Q, q) ≠ 0 :=
            (primeFinsetProduct_squarefree Q hprime).ne_zero
          intro hd0
          subst d
          apply hproduct
          simpa using (Nat.mem_divisors.mp hdDiv).1
        exact mul_le_one₀
          (abs_iwaniecCubicLowerMoebius_le_one r y d)
          (abs_nonneg _)
          (vaughanIntervalSieve_abs_rem_le_one Q lower length d hprime hd)
    _ = _ := by simp

theorem primeFactor_lt_of_dvd_primeFinsetProduct
    {Q : Finset Nat} {d y : Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hQlt : ∀ q ∈ Q, q < y)
    (hd : d ∣ ∏ q ∈ Q, q) :
    ∀ p ∈ d.primeFactors, p < y := by
  intro p hpFactor
  have hp := Nat.prime_of_mem_primeFactors hpFactor
  have hpDvdProduct := (Nat.dvd_of_mem_primeFactors hpFactor).trans hd
  obtain ⟨q, hqMem, hpDvdQ⟩ :=
    Prime.exists_mem_finset_dvd hp.prime hpDvdProduct
  have hpEqQ := (Nat.prime_dvd_prime_iff_eq hp
    (hprime q hqMem)).mp hpDvdQ
  simpa [hpEqQ] using hQlt q hqMem

/-- Iwaniec's cubic support cuts the interval-sieve remainder sum down from
all divisors of the state product to fewer than `y` possible moduli. -/
theorem BoundingSieve.iwaniecCubic_errSum_le_level
    (Q : Finset Nat) (lower length r y : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hy : 1 < y)
    (hQlt : ∀ q ∈ Q, q < y) :
    (vaughanIntervalSieve Q lower length hprime).errSum
        (iwaniecCubicLowerMoebius r y) ≤ y := by
  unfold BoundingSieve.errSum
  calc
    (∑ d ∈ (∏ q ∈ Q, q).divisors,
        |iwaniecCubicLowerMoebius r y d| *
          |(vaughanIntervalSieve Q lower length hprime).rem d|) ≤
      ∑ d ∈ (∏ q ∈ Q, q).divisors,
        if d < y then (1 : Real) else 0 := by
          apply Finset.sum_le_sum
          intro d hdDiv
          have hdProduct := (Nat.mem_divisors.mp hdDiv).1
          have hd : d ≠ 0 := by
            have hproduct : (∏ q ∈ Q, q) ≠ 0 :=
              (primeFinsetProduct_squarefree Q hprime).ne_zero
            intro hd0
            subst d
            apply hproduct
            simpa using hdProduct
          by_cases hcoeff : iwaniecCubicLowerMoebius r y d = 0
          · simp [hcoeff]
            split <;> norm_num
          · have hdLt : d < y :=
              iwaniecCubicLowerMoebius_ne_zero_imp_lt hy
                (primeFactor_lt_of_dvd_primeFinsetProduct
                  hprime hQlt hdProduct) hcoeff
            rw [if_pos hdLt]
            exact mul_le_one₀
              (abs_iwaniecCubicLowerMoebius_le_one r y d)
              (abs_nonneg _)
              (vaughanIntervalSieve_abs_rem_le_one
                Q lower length d hprime hd)
    _ = (((∏ q ∈ Q, q).divisors.filter fun d => d < y).card : Real) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ y := by
      have hcard := Finset.card_le_card (by
        intro d hd
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2 :
          ((∏ q ∈ Q, q).divisors.filter fun d => d < y) ⊆ Finset.range y)
      have hcard' :
          ((∏ q ∈ Q, q).divisors.filter fun d => d < y).card ≤ y := by
        simpa using hcard
      exact_mod_cast hcard'

/-- First unconditional quantitative consumer of the literal Iwaniec
coefficients on Vaughan's actual finite prime state. -/
theorem iwaniecCubic_main_sub_divisors_le_primeStateAvoiding_card
    (Q : Finset Nat) (lower length r y : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hr : 0 < r) :
    (length : Real) *
          (vaughanIntervalSieve Q lower length hprime).mainSum
            (iwaniecCubicLowerMoebius r y) -
        ((∏ q ∈ Q, q).divisors.card : Real) ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have hlower := BoundingSieve.lowerMoebius_main_sub_error_le_siftedSum
    (s := vaughanIntervalSieve Q lower length hprime)
    (iwaniecCubicLowerMoebius r y)
    (iwaniecCubicLowerMoebius_isLower r y hr)
  have herr := BoundingSieve.iwaniecCubic_errSum_le_divisors_card
    Q lower length r y hprime
  rw [vaughanIntervalSieve_siftedSum_eq_primeStateAvoiding_card] at hlower
  dsimp [vaughanIntervalSieve] at hlower
  calc
    (length : Real) *
          (vaughanIntervalSieve Q lower length hprime).mainSum
            (iwaniecCubicLowerMoebius r y) -
        ((∏ q ∈ Q, q).divisors.card : Real) ≤
      (length : Real) *
          (vaughanIntervalSieve Q lower length hprime).mainSum
            (iwaniecCubicLowerMoebius r y) -
        (vaughanIntervalSieve Q lower length hprime).errSum
          (iwaniecCubicLowerMoebius r y) := sub_le_sub_left herr _
    _ ≤ _ := hlower

/-- Vaughan-scale form: the entire interval remainder is charged by `y`,
not by the exponentially large number of divisors of the state product. -/
theorem iwaniecCubic_main_sub_level_le_primeStateAvoiding_card
    (Q : Finset Nat) (lower length r y : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) (hr : 0 < r)
    (hy : 1 < y) (hQlt : ∀ q ∈ Q, q < y) :
    (length : Real) *
          (vaughanIntervalSieve Q lower length hprime).mainSum
            (iwaniecCubicLowerMoebius r y) - y ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have hlower := BoundingSieve.lowerMoebius_main_sub_error_le_siftedSum
    (s := vaughanIntervalSieve Q lower length hprime)
    (iwaniecCubicLowerMoebius r y)
    (iwaniecCubicLowerMoebius_isLower r y hr)
  have herr := BoundingSieve.iwaniecCubic_errSum_le_level
    Q lower length r y hprime hy hQlt
  rw [vaughanIntervalSieve_siftedSum_eq_primeStateAvoiding_card] at hlower
  dsimp [vaughanIntervalSieve] at hlower
  calc
    (length : Real) *
          (vaughanIntervalSieve Q lower length hprime).mainSum
            (iwaniecCubicLowerMoebius r y) - y ≤
      (length : Real) *
          (vaughanIntervalSieve Q lower length hprime).mainSum
            (iwaniecCubicLowerMoebius r y) -
        (vaughanIntervalSieve Q lower length hprime).errSum
          (iwaniecCubicLowerMoebius r y) := sub_le_sub_left herr _
    _ ≤ _ := hlower

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBonferroni -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators

def evenTruncatedAlternatingChoose (m r : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (min (2 * r + 1) (m + 1)),
    (-1 : ℤ) ^ k * m.choose k

/-- The complementary even Bonferroni truncation is an upper bound for the
zero-prime-factor indicator. -/
theorem indicator_le_evenTruncatedAlternatingChoose (m r : ℕ) :
    (if m = 0 then 1 else 0) ≤ evenTruncatedAlternatingChoose m r := by
  by_cases hm : m < 2 * r + 1
  · have hmin : min (2 * r + 1) (m + 1) = m + 1 := min_eq_right (by omega)
    rw [evenTruncatedAlternatingChoose, hmin,
      Int.alternating_sum_range_choose]
  · have hmLower : 2 * r + 1 ≤ m := by omega
    have hmPos : 0 < m := by omega
    let t := 2 * r
    have htSucc : t + 1 = 2 * r + 1 := by rfl
    have htEven : Even t := by
      refine ⟨r, ?_⟩
      dsimp [t]
      omega
    have hmEq : m = (m - 1) + 1 := by omega
    have hmin : min (2 * r + 1) (m + 1) = 2 * r + 1 :=
      min_eq_left (by omega)
    rw [evenTruncatedAlternatingChoose, hmin, ← htSucc, hmEq,
      Int.alternating_sum_range_choose_eq_choose, htEven.neg_one_pow]
    simp

theorem sum_choose_mul_evenTruncated_eq (m r : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
      m.choose k •
        (if k < 2 * r + 1 then (-1 : ℤ) ^ k else 0)) =
      evenTruncatedAlternatingChoose m r := by
  simp only [nsmul_eq_mul', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset :
      (Finset.range (m + 1)).filter (fun k => k < 2 * r + 1) =
        Finset.range (min (2 * r + 1) (m + 1)) := by
    ext k
    simp [and_comm]
  rw [hset]
  unfold evenTruncatedAlternatingChoose
  apply Finset.sum_congr rfl
  intro k hk
  ring

def corridorEvenTruncatedSubsets
    {α : Type*} [DecidableEq α] (factors : Finset α) (r : ℕ) :
    Finset (Finset α) :=
  factors.powerset.filter fun subset => subset.card < 2 * r + 1

theorem corridorEvenTruncated_alternatingSum_eq
    {α : Type*} [DecidableEq α] (factors : Finset α) (r : ℕ) :
    (∑ subset ∈ corridorEvenTruncatedSubsets factors r,
      (-1 : ℤ) ^ subset.card) =
      evenTruncatedAlternatingChoose factors.card r := by
  unfold corridorEvenTruncatedSubsets
  rw [Finset.sum_filter]
  calc
    (∑ subset ∈ factors.powerset,
        if subset.card < 2 * r + 1 then (-1 : ℤ) ^ subset.card else 0) =
      ∑ k ∈ Finset.range (factors.card + 1),
        factors.card.choose k •
          (if k < 2 * r + 1 then (-1 : ℤ) ^ k else 0) := by
      exact Finset.sum_powerset_apply_card
        (fun k => if k < 2 * r + 1 then (-1 : ℤ) ^ k else 0)
    _ = _ := sum_choose_mul_evenTruncated_eq _ _

def corridorAvoidsPrimeState (Q : Finset ℕ) (n : ℕ) : Prop :=
  ∀ q ∈ Q, ¬q ∣ n

noncomputable def corridorActivePrimeFactors (Q : Finset ℕ) (n : ℕ) : Finset ℕ :=
  Q.filter (fun q => q ∣ n)

def corridorLowerBonferroniWeight (Q : Finset ℕ) (r n : ℕ) : ℤ :=
  oddTruncatedAlternatingChoose (corridorActivePrimeFactors Q n).card r

def corridorUpperBonferroniWeight (Q : Finset ℕ) (r n : ℕ) : ℤ :=
  evenTruncatedAlternatingChoose (corridorActivePrimeFactors Q n).card r

noncomputable def corridorAvoidsIndicator (Q : Finset ℕ) (n : ℕ) : ℤ := by
  classical
  exact if corridorAvoidsPrimeState Q n then 1 else 0

theorem corridorActivePrimeFactors_card_eq_zero_iff
    (Q : Finset ℕ) (n : ℕ) :
    (corridorActivePrimeFactors Q n).card = 0 ↔ corridorAvoidsPrimeState Q n := by
  classical
  rw [Finset.card_eq_zero]
  simp [corridorActivePrimeFactors, corridorAvoidsPrimeState]

theorem corridorLowerBonferroniWeight_le_indicator
    (Q : Finset ℕ) (r n : ℕ) :
    corridorLowerBonferroniWeight Q r n ≤
      corridorAvoidsIndicator Q n := by
  classical
  unfold corridorAvoidsIndicator
  unfold corridorLowerBonferroniWeight
  rw [← corridorActivePrimeFactors_card_eq_zero_iff]
  have hbase := oddTruncatedAlternatingChoose_le_indicator
    (corridorActivePrimeFactors Q n).card r
  by_cases hzero : (corridorActivePrimeFactors Q n).card = 0
  · simpa [hzero] using hbase
  · simpa [hzero] using hbase

theorem corridor_indicator_le_UpperBonferroniWeight
    (Q : Finset ℕ) (r n : ℕ) :
    corridorAvoidsIndicator Q n ≤
      corridorUpperBonferroniWeight Q r n := by
  classical
  unfold corridorAvoidsIndicator
  unfold corridorUpperBonferroniWeight
  rw [← corridorActivePrimeFactors_card_eq_zero_iff]
  have hbase := indicator_le_evenTruncatedAlternatingChoose
    (corridorActivePrimeFactors Q n).card r
  by_cases hzero : (corridorActivePrimeFactors Q n).card = 0
  · simpa [hzero] using hbase
  · simpa [hzero] using hbase

noncomputable def corridorInterval (lower T : ℕ) : Finset ℕ :=
  (Finset.range T).image (fun i => lower + i)

noncomputable def corridorPrimeStateAvoidingInterval
    (Q : Finset ℕ) (lower T : ℕ) : Finset ℕ := by
  classical
  exact (corridorInterval lower T).filter (corridorAvoidsPrimeState Q)

theorem corridor_lowerBonferroni_sum_le_avoiding_card
    (Q : Finset ℕ) (r lower T : ℕ) :
    (∑ n ∈ corridorInterval lower T,
      corridorLowerBonferroniWeight Q r n) ≤
      (corridorPrimeStateAvoidingInterval Q lower T).card := by
  classical
  rw [corridorPrimeStateAvoidingInterval, Finset.card_filter,
    Nat.cast_sum]
  apply Finset.sum_le_sum
  intro n hn
  simpa [corridorAvoidsIndicator] using
    corridorLowerBonferroniWeight_le_indicator Q r n

theorem corridor_avoiding_card_le_upperBonferroni_sum
    (Q : Finset ℕ) (r lower T : ℕ) :
    ((corridorPrimeStateAvoidingInterval Q lower T).card : ℤ) ≤
      ∑ n ∈ corridorInterval lower T,
        corridorUpperBonferroniWeight Q r n := by
  classical
  rw [corridorPrimeStateAvoidingInterval, Finset.card_filter,
    Nat.cast_sum]
  apply Finset.sum_le_sum
  intro n hn
  simpa [corridorAvoidsIndicator] using
    corridor_indicator_le_UpperBonferroniWeight Q r n

def corridorSubsetDivides (subset : Finset ℕ) (n : ℕ) : Prop :=
  ∀ q ∈ subset, q ∣ n

noncomputable def corridorDividingTruncatedSubsets
    (Q : Finset ℕ) (r n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (rosserTruncatedSubsets Q r).filter (fun subset =>
    corridorSubsetDivides subset n)

noncomputable def corridorDividingEvenTruncatedSubsets
    (Q : Finset ℕ) (r n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (corridorEvenTruncatedSubsets Q r).filter (fun subset =>
    corridorSubsetDivides subset n)

theorem corridorDividingTruncatedSubsets_eq
    (Q : Finset ℕ) (r n : ℕ) :
    corridorDividingTruncatedSubsets Q r n =
      rosserTruncatedSubsets (corridorActivePrimeFactors Q n) r := by
  classical
  ext subset
  unfold corridorDividingTruncatedSubsets
  erw [Finset.mem_filter]
  simp only [ Finset.mem_filter,
    rosserTruncatedSubsets, Finset.mem_powerset,
    corridorActivePrimeFactors, corridorSubsetDivides]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hdiv⟩
    refine ⟨?_, hcard⟩
    intro q hq
    exact Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩
  · rintro ⟨hsub, hcard⟩
    refine ⟨⟨?_, hcard⟩, ?_⟩
    · intro q hq
      exact (Finset.mem_filter.mp (hsub hq)).1
    · intro q hq
      exact (Finset.mem_filter.mp (hsub hq)).2

theorem corridorDividingEvenTruncatedSubsets_eq
    (Q : Finset ℕ) (r n : ℕ) :
    corridorDividingEvenTruncatedSubsets Q r n =
      corridorEvenTruncatedSubsets (corridorActivePrimeFactors Q n) r := by
  classical
  ext subset
  unfold corridorDividingEvenTruncatedSubsets
  erw [Finset.mem_filter]
  simp only [ Finset.mem_filter,
    corridorEvenTruncatedSubsets, Finset.mem_powerset,
    corridorActivePrimeFactors, corridorSubsetDivides]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hdiv⟩
    refine ⟨?_, hcard⟩
    intro q hq
    exact Finset.mem_filter.mpr ⟨hsub hq, hdiv q hq⟩
  · rintro ⟨hsub, hcard⟩
    refine ⟨⟨?_, hcard⟩, ?_⟩
    · intro q hq
      exact (Finset.mem_filter.mp (hsub hq)).1
    · intro q hq
      exact (Finset.mem_filter.mp (hsub hq)).2

theorem corridorLowerBonferroniWeight_eq_subset_sum
    (Q : Finset ℕ) (r n : ℕ) :
    corridorLowerBonferroniWeight Q r n =
      ∑ subset ∈ corridorDividingTruncatedSubsets Q r n,
        (-1 : ℤ) ^ subset.card := by
  unfold corridorLowerBonferroniWeight
  rw [corridorDividingTruncatedSubsets_eq,
    rosserTruncated_alternatingSum_eq_oddTruncated]

theorem corridorUpperBonferroniWeight_eq_subset_sum
    (Q : Finset ℕ) (r n : ℕ) :
    corridorUpperBonferroniWeight Q r n =
      ∑ subset ∈ corridorDividingEvenTruncatedSubsets Q r n,
        (-1 : ℤ) ^ subset.card := by
  unfold corridorUpperBonferroniWeight
  rw [corridorDividingEvenTruncatedSubsets_eq,
    corridorEvenTruncated_alternatingSum_eq]

noncomputable def corridorSubsetMultipleCount
    (subset : Finset ℕ) (lower T : ℕ) : ℕ := by
  classical
  exact ((corridorInterval lower T).filter (corridorSubsetDivides subset)).card

theorem corridor_lowerBonferroni_sum_eq_subset_multiple_sum
    (Q : Finset ℕ) (r lower T : ℕ) :
    (∑ n ∈ corridorInterval lower T,
      corridorLowerBonferroniWeight Q r n) =
      ∑ subset ∈ rosserTruncatedSubsets Q r,
        (-1 : ℤ) ^ subset.card * corridorSubsetMultipleCount subset lower T := by
  classical
  simp_rw [corridorLowerBonferroniWeight_eq_subset_sum,
    corridorDividingTruncatedSubsets, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro subset hsubset
  unfold corridorSubsetMultipleCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hdiv : corridorSubsetDivides subset n
  · simp [hdiv]
  · simp [hdiv]

theorem corridor_upperBonferroni_sum_eq_subset_multiple_sum
    (Q : Finset ℕ) (r lower T : ℕ) :
    (∑ n ∈ corridorInterval lower T,
      corridorUpperBonferroniWeight Q r n) =
      ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        (-1 : ℤ) ^ subset.card * corridorSubsetMultipleCount subset lower T := by
  classical
  simp_rw [corridorUpperBonferroniWeight_eq_subset_sum,
    corridorDividingEvenTruncatedSubsets, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro subset hsubset
  unfold corridorSubsetMultipleCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hdiv : corridorSubsetDivides subset n
  · simp [hdiv]
  · simp [hdiv]

theorem corridorSubsetDivides_iff_prod_dvd
    {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hprime : ∀ q ∈ Q, q.Prime) (n : ℕ) :
    corridorSubsetDivides subset n ↔ (∏ q ∈ subset, q) ∣ n := by
  classical
  constructor
  · intro hdiv
    induction subset using Finset.induction_on with
    | empty => simp
    | @insert p subset hpnot ih =>
        rw [Finset.prod_insert hpnot]
        have hpQ : p ∈ Q := hsubset (Finset.mem_insert_self p subset)
        have hsQ : subset ⊆ Q := fun q hq => hsubset (Finset.mem_insert_of_mem hq)
        have hpPrime := hprime p hpQ
        have hcop : Nat.Coprime p (∏ q ∈ subset, q) := by
          rw [Nat.coprime_prod_right_iff]
          intro q hq
          have hqPrime := hprime q (hsQ hq)
          apply (Nat.coprime_primes hpPrime hqPrime).2
          intro hpq
          apply hpnot
          simpa [hpq] using hq
        apply hcop.mul_dvd_of_dvd_of_dvd
        · exact hdiv p (Finset.mem_insert_self _ _)
        · apply ih hsQ
          intro q hq
          exact hdiv q (Finset.mem_insert_of_mem hq)
  · intro hprod q hq
    exact (Finset.dvd_prod_of_mem (fun x => x) hq).trans hprod

theorem corridorInterval_eq_Ico (lower T : ℕ) :
    corridorInterval lower T = Finset.Ico lower (lower + T) := by
  classical
  ext n
  simp only [corridorInterval, Finset.mem_image, Finset.mem_range,
    Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  · rintro ⟨hnLower, hnUpper⟩
    exact ⟨n - lower, by omega, by omega⟩

theorem corridorSubsetMultipleCount_eq_dvd
    {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hprime : ∀ q ∈ Q, q.Prime) (lower T : ℕ) :
    corridorSubsetMultipleCount subset lower T =
      ((Finset.Ico lower (lower + T)).filter
        (fun n => (∏ q ∈ subset, q) ∣ n)).card := by
  classical
  unfold corridorSubsetMultipleCount
  rw [corridorInterval_eq_Ico]
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => corridorSubsetDivides_iff_prod_dvd hsubset hprime n)

theorem corridorSubsetMultipleCount_error
    {Q subset : Finset ℕ} (hsubset : subset ⊆ Q)
    (hprime : ∀ q ∈ Q, q.Prime) {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    |(corridorSubsetMultipleCount subset lower T : ℝ) -
        (T : ℝ) / ((∏ q ∈ subset, q) : ℕ)| ≤ 1 := by
  classical
  let d : ℕ := ∏ q ∈ subset, q
  let lowerBase := lower - 1
  have hdPos : 0 < d := by
    dsimp [d]
    exact Finset.prod_pos fun q hq => (hprime q (hsubset hq)).pos
  have hd : d ≠ 0 := hdPos.ne'
  have hinterval : Finset.Ico lower (lower + T) =
      Finset.Ioc lowerBase (lowerBase + T) := by
    ext n
    dsimp [lowerBase]
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [corridorSubsetMultipleCount_eq_dvd hsubset hprime, hinterval,
    card_Ioc_filter_dvd_eq_div_sub d lowerBase (lowerBase + T) (by omega)]
  have hrem := vaughanIntervalSieve_abs_rem_le_one
    Q lowerBase T d hprime hd
  rw [vaughanIntervalSieve_rem_eq Q lowerBase T d hprime hd] at hrem
  dsimp [d] at hrem ⊢
  convert hrem using 1 <;> field_simp [hd] <;> ring

noncomputable def corridorTruncatedEulerMain
    (Q : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ subset ∈ rosserTruncatedSubsets Q r,
    (-1 : ℝ) ^ subset.card / (((∏ q ∈ subset, q) : ℕ) : ℝ)

noncomputable def corridorEvenTruncatedEulerMain
    (Q : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
    (-1 : ℝ) ^ subset.card / (((∏ q ∈ subset, q) : ℕ) : ℝ)

noncomputable def corridorEulerProduct (Q : Finset ℕ) : ℝ :=
  ∏ q ∈ Q, (1 - (q : ℝ)⁻¹)

theorem corridorEulerProduct_eq_powerset_sum (Q : Finset ℕ) :
    corridorEulerProduct Q =
      ∑ subset ∈ Q.powerset,
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ) := by
  classical
  unfold corridorEulerProduct
  rw [show (∏ q ∈ Q, (1 - (q : ℝ)⁻¹)) =
      ∏ q ∈ Q, (1 + (-(q : ℝ)⁻¹)) by
        apply Finset.prod_congr rfl
        intro q hq
        ring]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro subset hsubset
  rw [Finset.prod_neg]
  simp only [Finset.prod_inv_distrib, Nat.cast_prod]
  ring

noncomputable def corridorPowersetTail
    (Q : Finset ℕ) (K : ℕ) : Finset (Finset ℕ) := by
  classical
  exact Q.powerset.filter (fun subset => K ≤ subset.card)

noncomputable def corridorPowersetTailMass
    (Q : Finset ℕ) (K : ℕ) : ℝ :=
  ∑ subset ∈ corridorPowersetTail Q K,
    (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ)

theorem corridorEulerProduct_eq_truncated_add_tail
    (Q : Finset ℕ) (r : ℕ) :
    corridorEulerProduct Q = corridorTruncatedEulerMain Q r +
      ∑ subset ∈ corridorPowersetTail Q (2 * r),
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ) := by
  classical
  rw [corridorEulerProduct_eq_powerset_sum]
  unfold corridorTruncatedEulerMain corridorPowersetTail rosserTruncatedSubsets
  have hsplit := Finset.sum_filter_add_sum_filter_not Q.powerset
    (fun subset : Finset ℕ => subset.card < 2 * r)
    (fun subset => (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ))
  simpa only [not_lt] using hsplit.symm

theorem corridorEulerProduct_eq_evenTruncated_add_tail
    (Q : Finset ℕ) (r : ℕ) :
    corridorEulerProduct Q = corridorEvenTruncatedEulerMain Q r +
      ∑ subset ∈ corridorPowersetTail Q (2 * r + 1),
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ) := by
  classical
  rw [corridorEulerProduct_eq_powerset_sum]
  unfold corridorEvenTruncatedEulerMain corridorPowersetTail
    corridorEvenTruncatedSubsets
  have hsplit := Finset.sum_filter_add_sum_filter_not Q.powerset
    (fun subset : Finset ℕ => subset.card < 2 * r + 1)
    (fun subset => (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ))
  simpa only [not_lt] using hsplit.symm

theorem corridor_truncatedEulerMain_error_le_tailMass
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime) (r : ℕ) :
    |corridorEulerProduct Q - corridorTruncatedEulerMain Q r| ≤
      corridorPowersetTailMass Q (2 * r) := by
  rw [corridorEulerProduct_eq_truncated_add_tail, add_sub_cancel_left]
  unfold corridorPowersetTailMass
  calc
    |∑ subset ∈ corridorPowersetTail Q (2 * r),
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ)| ≤
      ∑ subset ∈ corridorPowersetTail Q (2 * r),
        |(-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ subset ∈ corridorPowersetTail Q (2 * r),
        (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro subset hsubset
      have hsubQ : subset ⊆ Q := by
        exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
      have hprodPos : (0 : ℝ) < ((∏ q ∈ subset, q) : ℕ) := by
        exact_mod_cast Finset.prod_pos (fun q hq => (hprime q (hsubQ hq)).pos)
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hprodPos]

theorem corridor_evenTruncatedEulerMain_error_le_tailMass
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime) (r : ℕ) :
    |corridorEulerProduct Q - corridorEvenTruncatedEulerMain Q r| ≤
      corridorPowersetTailMass Q (2 * r + 1) := by
  rw [corridorEulerProduct_eq_evenTruncated_add_tail, add_sub_cancel_left]
  unfold corridorPowersetTailMass
  calc
    |∑ subset ∈ corridorPowersetTail Q (2 * r + 1),
        (-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ)| ≤
      ∑ subset ∈ corridorPowersetTail Q (2 * r + 1),
        |(-1 : ℝ) ^ subset.card / ((∏ q ∈ subset, q) : ℕ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ subset ∈ corridorPowersetTail Q (2 * r + 1),
        (1 : ℝ) / (((∏ q ∈ subset, q) : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro subset hsubset
      have hsubQ : subset ⊆ Q := by
        exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
      have hprodPos : (0 : ℝ) < ((∏ q ∈ subset, q) : ℕ) := by
        exact_mod_cast Finset.prod_pos (fun q hq => (hprime q (hsubQ hq)).pos)
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hprodPos]

theorem corridor_lowerBonferroni_main_sub_card_le
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (r : ℕ) {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    (T : ℝ) * corridorTruncatedEulerMain Q r -
        (rosserTruncatedSubsets Q r).card ≤
      ((∑ n ∈ corridorInterval lower T,
        corridorLowerBonferroniWeight Q r n : ℤ) : ℝ) := by
  classical
  have hsum := corridor_lowerBonferroni_sum_eq_subset_multiple_sum Q r lower T
  have hsumR := congrArg (fun z : ℤ => (z : ℝ)) hsum
  push_cast at hsumR
  have hcast : ((∑ n ∈ corridorInterval lower T,
      corridorLowerBonferroniWeight Q r n : ℤ) : ℝ) =
      ∑ n ∈ corridorInterval lower T,
        (corridorLowerBonferroniWeight Q r n : ℝ) := by push_cast; rfl
  rw [hcast, hsumR]
  have hterm : ∀ subset ∈ rosserTruncatedSubsets Q r,
      (-1 : ℝ) ^ subset.card *
          ((T : ℝ) / ((∏ q ∈ subset, q) : ℕ)) - 1 ≤
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCount subset lower T := by
    intro subset hsubset
    have hsubQ : subset ⊆ Q := by
      exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
    have herr := corridorSubsetMultipleCount_error hsubQ hprime hlower T
    rw [abs_le] at herr
    rcases Nat.even_or_odd subset.card with heven | hodd
    · rw [heven.neg_one_pow]
      norm_num at herr ⊢
      linarith
    · rw [hodd.neg_one_pow]
      norm_num at herr ⊢
      linarith
  calc
    (T : ℝ) * corridorTruncatedEulerMain Q r -
        (rosserTruncatedSubsets Q r).card =
      ∑ subset ∈ rosserTruncatedSubsets Q r,
        ((-1 : ℝ) ^ subset.card *
          ((T : ℝ) / ((∏ q ∈ subset, q) : ℕ)) - 1) := by
      unfold corridorTruncatedEulerMain
      rw [Finset.mul_sum]
      have hones : ((rosserTruncatedSubsets Q r).card : ℝ) =
          ∑ _subset ∈ rosserTruncatedSubsets Q r, (1 : ℝ) := by simp
      rw [hones, ← Finset.sum_sub_distrib]
      push_cast
      apply Finset.sum_congr rfl
      intro subset hsubset
      ring
    _ ≤ ∑ subset ∈ rosserTruncatedSubsets Q r,
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCount subset lower T := by
      apply Finset.sum_le_sum
      intro subset hsubset
      exact hterm subset hsubset

theorem corridor_upperBonferroni_le_main_add_card
    (Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (r : ℕ) {lower : ℕ} (hlower : 0 < lower) (T : ℕ) :
    ((∑ n ∈ corridorInterval lower T,
        corridorUpperBonferroniWeight Q r n : ℤ) : ℝ) ≤
      (T : ℝ) * corridorEvenTruncatedEulerMain Q r +
        (corridorEvenTruncatedSubsets Q r).card := by
  classical
  have hsum := corridor_upperBonferroni_sum_eq_subset_multiple_sum Q r lower T
  have hsumR := congrArg (fun z : ℤ => (z : ℝ)) hsum
  push_cast at hsumR
  have hcast : ((∑ n ∈ corridorInterval lower T,
      corridorUpperBonferroniWeight Q r n : ℤ) : ℝ) =
      ∑ n ∈ corridorInterval lower T,
        (corridorUpperBonferroniWeight Q r n : ℝ) := by push_cast; rfl
  rw [hcast, hsumR]
  have hterm : ∀ subset ∈ corridorEvenTruncatedSubsets Q r,
      (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCount subset lower T ≤
        (-1 : ℝ) ^ subset.card *
          ((T : ℝ) / ((∏ q ∈ subset, q) : ℕ)) + 1 := by
    intro subset hsubset
    have hsubQ : subset ⊆ Q := by
      exact (Finset.mem_filter.mp hsubset).1 |> Finset.mem_powerset.mp
    have herr := corridorSubsetMultipleCount_error hsubQ hprime hlower T
    rw [abs_le] at herr
    rcases Nat.even_or_odd subset.card with heven | hodd
    · rw [heven.neg_one_pow]
      norm_num at herr ⊢
      linarith
    · rw [hodd.neg_one_pow]
      norm_num at herr ⊢
      linarith
  calc
    (∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        (-1 : ℝ) ^ subset.card *
          corridorSubsetMultipleCount subset lower T) ≤
      ∑ subset ∈ corridorEvenTruncatedSubsets Q r,
        ((-1 : ℝ) ^ subset.card *
          ((T : ℝ) / ((∏ q ∈ subset, q) : ℕ)) + 1) := by
      apply Finset.sum_le_sum
      intro subset hsubset
      exact hterm subset hsubset
    _ = (T : ℝ) * corridorEvenTruncatedEulerMain Q r +
        (corridorEvenTruncatedSubsets Q r).card := by
      unfold corridorEvenTruncatedEulerMain
      rw [Finset.mul_sum]
      have hones : ((corridorEvenTruncatedSubsets Q r).card : ℝ) =
          ∑ _subset ∈ corridorEvenTruncatedSubsets Q r, (1 : ℝ) := by simp
      rw [hones, ← Finset.sum_add_distrib]
      push_cast
      apply Finset.sum_congr rfl
      intro subset hsubset
      ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.ConcreteSafeGraph -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# The concrete deleted-visible graph

This file removes the first semantic abstraction at the boundary of the
Erdos 1212 statement.  Above the two coordinate axes, a visible lattice point
fails to be safe exactly when both coordinates are prime.  Consequently, if
an unbounded full-visible walk leaves a bounded safe component, an actual
prime--prime vertex occurs on that same walk.  No contour relaxation or
periodic surrogate is used.
-/

def InteriorVisible (p : LatticePoint) : Prop :=
  1 < p.x ∧ 1 < p.y ∧ Visible p

def PrimePair (p : LatticePoint) : Prop :=
  Nat.Prime p.x ∧ Nat.Prime p.y

theorem composite_iff_not_prime_of_one_lt {n : Nat} (hn : 1 < n) :
    Composite n ↔ ¬ Nat.Prime n := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact Nat.not_prime_mul (by omega) (by omega)
  · intro hnprime
    obtain ⟨a, b, ha, hb, hab⟩ :=
      (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hnprime
    refine ⟨a, b, ?_, ?_, hab.symm⟩ <;> nlinarith

theorem safePoint_iff_interiorVisible_not_primePair (p : LatticePoint) :
    SafePoint p ↔ InteriorVisible p ∧ ¬ PrimePair p := by
  constructor
  · rintro ⟨hx, hy, hvis, hcomposite⟩
    refine ⟨⟨hx, hy, hvis⟩, ?_⟩
    rintro ⟨hpx, hpy⟩
    rcases hcomposite with hxcomp | hycomp
    · exact (composite_iff_not_prime_of_one_lt hx).mp hxcomp hpx
    · exact (composite_iff_not_prime_of_one_lt hy).mp hycomp hpy
  · rintro ⟨⟨hx, hy, hvis⟩, hnprimePair⟩
    refine ⟨hx, hy, hvis, ?_⟩
    by_cases hpx : Nat.Prime p.x
    · right
      apply (composite_iff_not_prime_of_one_lt hy).mpr
      intro hpy
      exact hnprimePair ⟨hpx, hpy⟩
    · left
      exact (composite_iff_not_prime_of_one_lt hx).mpr hpx

def ArbitrarilyFarInteriorVisibleReachable (start : LatticePoint) : Prop :=
  ∀ bound, ∃ finish : LatticePoint,
    (bound ≤ finish.x ∨ bound ≤ finish.y) ∧
    ∃ walk : latticeGraph.Walk start finish,
      ∀ p, p ∈ walk.support → InteriorVisible p

/--
The exact graph boundary forced by deleting prime--prime vertices.

If the starting point reaches arbitrarily far points through the full visible
graph but does not do so through the safe graph, then one of those very same
finite visible walks contains a prime--prime vertex.  This is the direct
component boundary statement needed before any quantitative rank estimate is
applied.
-/
theorem exists_primePair_on_fullVisible_escape
    (start : LatticePoint)
    (hvisible : ArbitrarilyFarInteriorVisibleReachable start)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    ∃ bound finish,
      (bound ≤ finish.x ∨ bound ≤ finish.y) ∧
      ∃ walk : latticeGraph.Walk start finish,
        walk.IsPath ∧
        (∀ p, p ∈ walk.support → InteriorVisible p) ∧
        ∃ p, p ∈ walk.support ∧ PrimePair p := by
  classical
  rw [ArbitrarilyFarSafeReachable] at hbounded
  push Not at hbounded
  obtain ⟨bound, hbound⟩ := hbounded
  obtain ⟨finish, hfar, rawWalk, hrawVisible⟩ := hvisible bound
  let walk : latticeGraph.Walk start finish := rawWalk.toPath
  have hwalkPath : walk.IsPath := rawWalk.toPath.property
  have hwalkSupport : walk.support ⊆ rawWalk.support :=
    rawWalk.support_toPath_subset
  have hwalkVisible : ∀ p, p ∈ walk.support → InteriorVisible p := by
    intro p hp
    exact hrawVisible p (hwalkSupport hp)
  refine ⟨bound, finish, hfar, walk, hwalkPath, hwalkVisible, ?_⟩
  obtain ⟨p, hp, hpUnsafe⟩ := hbound finish hfar walk
  refine ⟨p, hp, ?_⟩
  by_contra hpNotPrimePair
  exact hpUnsafe <|
    (safePoint_iff_interiorVisible_not_primePair p).mpr
      ⟨hwalkVisible p hp, hpNotPrimePair⟩

/--
The prime--prime cut can be taken at the first actual deleted vertex of the
same full-visible walk.  Every earlier vertex is safe, so this is a literal
first-anchor cut rather than a marginal counting surrogate.
-/
theorem exists_first_primePair_on_fullVisible_escape
    (start : LatticePoint)
    (hvisible : ArbitrarilyFarInteriorVisibleReachable start)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    ∃ bound finish,
      (bound ≤ finish.x ∨ bound ≤ finish.y) ∧
      ∃ walk : latticeGraph.Walk start finish,
        walk.IsPath ∧
        ∃ first,
          first ≤ walk.length ∧
          PrimePair (walk.getVert first) ∧
          ∀ s < first, SafePoint (walk.getVert s) := by
  classical
  obtain ⟨bound, finish, hfar, walk, hwalkPath,
      hwalkVisible, p, hp, hpPrimePair⟩ :=
    exists_primePair_on_fullVisible_escape start hvisible hbounded
  have hpUnsafe : ¬ SafePoint p := by
    intro hpSafe
    exact (safePoint_iff_interiorVisible_not_primePair p).mp hpSafe |>.2 hpPrimePair
  obtain ⟨index, hindexPoint, hindexLength⟩ :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hp
  have hexists :
      ∃ index, index ≤ walk.length ∧ ¬ SafePoint (walk.getVert index) :=
    ⟨index, hindexLength, hindexPoint.symm ▸ hpUnsafe⟩
  let first := Nat.find hexists
  have hfirst := Nat.find_spec hexists
  refine ⟨bound, finish, hfar, walk, hwalkPath, first, hfirst.1, ?_, ?_⟩
  · have hfirstVisible : InteriorVisible (walk.getVert first) := by
      exact hwalkVisible _ (walk.getVert_mem_support first)
    by_contra hnotPrimePair
    exact hfirst.2 <|
      (safePoint_iff_interiorVisible_not_primePair _).mpr
        ⟨hfirstVisible, hnotPrimePair⟩
  · intro s hs
    by_contra hsUnsafe
    have hsLength : s ≤ walk.length := hs.le.trans hfirst.1
    exact Nat.find_min hexists hs ⟨hsLength, hsUnsafe⟩

end Erdos1212Kernel
end

/- Erdos1212Kernel.ConcreteComponentBoundary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# The actual finite safe component and its deleted-vertex boundary

The canonical-rank argument is attached here to the original graph, before
any contour encoding.  A vertex belongs to `safeComponent start` exactly when
one finite walk from `start` to it stays in the original safe set.  Failure of
arbitrarily-far safe reachability makes this component a genuinely finite
set.  Its exterior vertex boundary consists only of excluded vertices.

In particular, the first prime--prime point on an escaping full-visible
walk is an actual boundary vertex of this same component.  Thus the later
promoted-component mass is rooted at a literal deleted vertex; no periodic
surrogate, marginal prime density, or moved cut occurs at the graph boundary.
-/

def SafeReachableFrom (start finish : LatticePoint) : Prop :=
  ∃ walk : latticeGraph.Walk start finish,
    ∀ p, p ∈ walk.support → SafePoint p

def safeComponent (start : LatticePoint) : Set LatticePoint :=
  {finish | SafeReachableFrom start finish}

def safeComponentFrontier (start : LatticePoint) : Set LatticePoint :=
  {q | q ∉ safeComponent start ∧
    ∃ p ∈ safeComponent start, Adjacent p q}

def latticeBox (bound : Nat) : Finset LatticePoint :=
  ((Finset.range bound) ×ˢ (Finset.range bound)).image
    (fun coordinates ↦
      ({ x := coordinates.1, y := coordinates.2 } : LatticePoint))

@[simp] theorem mem_latticeBox {bound : Nat} {p : LatticePoint} :
    p ∈ latticeBox bound ↔ p.x < bound ∧ p.y < bound := by
  constructor
  · intro hp
    simp only [latticeBox, Finset.mem_image, Finset.mem_product,
      Finset.mem_range] at hp
    obtain ⟨coordinates, ⟨hx, hy⟩, hcoordinates⟩ := hp
    have hpairs : (coordinates.1, coordinates.2) = (p.x, p.y) := by
      exact congrArg (fun q : LatticePoint ↦ (q.x, q.y)) hcoordinates
    have hxEq : coordinates.1 = p.x := congrArg Prod.fst hpairs
    have hyEq : coordinates.2 = p.y := congrArg Prod.snd hpairs
    exact ⟨hxEq ▸ hx, hyEq ▸ hy⟩
  · rintro ⟨hx, hy⟩
    simp only [latticeBox, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(p.x, p.y), ⟨hx, hy⟩, rfl⟩

theorem safeComponent_finite_of_not_arbitrarilyFar
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    (safeComponent start).Finite := by
  classical
  rw [ArbitrarilyFarSafeReachable] at hbounded
  push Not at hbounded
  obtain ⟨bound, hbound⟩ := hbounded
  refine (latticeBox bound).finite_toSet.subset ?_
  intro finish hfinish
  obtain ⟨walk, hwalkSafe⟩ := hfinish
  have hnotFar : ¬ (bound ≤ finish.x ∨ bound ≤ finish.y) := by
    intro hfar
    obtain ⟨p, hp, hpUnsafe⟩ := hbound finish hfar walk
    exact hpUnsafe (hwalkSafe p hp)
  have hx : finish.x < bound := by
    exact Nat.lt_of_not_ge (fun hx ↦ hnotFar (Or.inl hx))
  have hy : finish.y < bound := by
    exact Nat.lt_of_not_ge (fun hy ↦ hnotFar (Or.inr hy))
  simpa using And.intro hx hy

theorem safePoint_of_mem_safeComponent
    {start finish : LatticePoint} (hfinish : finish ∈ safeComponent start) :
    SafePoint finish := by
  obtain ⟨walk, hwalkSafe⟩ := hfinish
  have hfinishSupport : finish ∈ walk.support := by
    simpa using walk.getVert_mem_support walk.length
  exact hwalkSafe finish hfinishSupport

noncomputable def finiteSafeComponent
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) : Finset LatticePoint :=
  (safeComponent_finite_of_not_arbitrarilyFar start hbounded).toFinset

@[simp] theorem mem_finiteSafeComponent
    {start finish : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start} :
    finish ∈ finiteSafeComponent start hbounded ↔
      finish ∈ safeComponent start := by
  simp [finiteSafeComponent]

def gridNeighbours (p : LatticePoint) : Finset LatticePoint :=
  Finset.univ.image (gridStep p)

noncomputable def finiteSafeComponentFrontier
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) : Finset LatticePoint :=
  let component := finiteSafeComponent start hbounded
  (component.biUnion gridNeighbours).filter fun q ↦ q ∉ component

@[simp] theorem mem_gridNeighbours_of_safe {p q : LatticePoint}
    (hp : SafePoint p) :
    q ∈ gridNeighbours p ↔ Adjacent p q := by
  constructor
  · intro hq
    simp only [gridNeighbours, Finset.mem_image, Finset.mem_univ, true_and] at hq
    obtain ⟨direction, hdirection⟩ := hq
    rw [← hdirection]
    exact adjacent_gridStep p direction hp
  · intro hpq
    obtain ⟨direction, hdirection⟩ := exists_gridDirection_of_adjacent hpq
    simp only [gridNeighbours, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨direction, hdirection⟩

@[simp] theorem mem_finiteSafeComponentFrontier
    {start q : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start} :
    q ∈ finiteSafeComponentFrontier start hbounded ↔
      q ∈ safeComponentFrontier start := by
  classical
  simp only [finiteSafeComponentFrontier, Finset.mem_filter,
    Finset.mem_biUnion, mem_finiteSafeComponent]
  constructor
  · rintro ⟨⟨p, hpComponent, hqNeighbour⟩, hqOutside⟩
    exact ⟨hqOutside, p, hpComponent,
      (mem_gridNeighbours_of_safe (safePoint_of_mem_safeComponent hpComponent)).mp
        hqNeighbour⟩
  · rintro ⟨hqOutside, p, hpComponent, hpq⟩
    exact ⟨⟨p, hpComponent,
      (mem_gridNeighbours_of_safe (safePoint_of_mem_safeComponent hpComponent)).mpr
        hpq⟩, hqOutside⟩

theorem safeComponentFrontier_not_safe
    {start q : LatticePoint} (hq : q ∈ safeComponentFrontier start) :
    ¬ SafePoint q := by
  rintro hqSafe
  rcases hq with ⟨hqOutside, p, hpComponent, hpq⟩
  obtain ⟨walk, hwalkSafe⟩ := hpComponent
  apply hqOutside
  refine ⟨walk.concat hpq, ?_⟩
  intro r hr
  erw [SimpleGraph.Walk.support_concat] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hwalkSafe r hr
  · have hrq : r = q := by simpa using hr
    simpa [hrq] using hqSafe

theorem primePair_of_mem_safeComponentFrontier_of_interiorVisible
    {start q : LatticePoint}
    (hq : q ∈ safeComponentFrontier start)
    (hvisible : InteriorVisible q) :
    PrimePair q := by
  by_contra hnotPrimePair
  exact safeComponentFrontier_not_safe hq <|
    (safePoint_iff_interiorVisible_not_primePair q).mpr
      ⟨hvisible, hnotPrimePair⟩

theorem primePair_not_mem_safeComponent
    {start q : LatticePoint} (hq : PrimePair q) :
    q ∉ safeComponent start := by
  rintro ⟨walk, hwalkSafe⟩
  have hqSupport : q ∈ walk.support := by
    simpa using walk.getVert_mem_support walk.length
  have hqSafe := hwalkSafe q hqSupport
  exact (safePoint_iff_interiorVisible_not_primePair q).mp hqSafe |>.2 hq

/--
The first deleted point of the escaping full-visible path is a vertex of the
actual outer vertex boundary of the bounded safe component.  The predecessor
is reached by the literal safe prefix of that same walk.
-/
theorem exists_primePair_on_safeComponentFrontier
    (start : LatticePoint)
    (hstart : SafePoint start)
    (hvisible : ArbitrarilyFarInteriorVisibleReachable start)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    ∃ q, q ∈ safeComponentFrontier start ∧ PrimePair q := by
  classical
  obtain ⟨_bound, _finish, _hfar, walk, _hwalkPath, first,
      hfirstLength, hfirstPrime, hbeforeSafe⟩ :=
    exists_first_primePair_on_fullVisible_escape start hvisible hbounded
  have hfirstPositive : 0 < first := by
    by_contra hnotPositive
    have hfirstZero : first = 0 := by omega
    have hstartPrime : PrimePair start := by
      simpa [hfirstZero] using hfirstPrime
    exact (safePoint_iff_interiorVisible_not_primePair start).mp hstart |>.2
      hstartPrime
  let predecessor := walk.getVert (first - 1)
  let q := walk.getVert first
  have hpredecessorReachable : predecessor ∈ safeComponent start := by
    let initialWalk : latticeGraph.Walk start predecessor :=
      walk.take (first - 1)
    have hinitialSafe : ∀ p, p ∈ initialWalk.support → SafePoint p := by
      intro p hp
      obtain ⟨index, hindexPoint, hindexLength⟩ :=
        SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hp
      have hinitialLength : initialWalk.length = first - 1 := by
        simpa [initialWalk, SimpleGraph.Walk.take_length,
          Nat.min_eq_left (by omega : first - 1 ≤ walk.length)]
      have hindexBefore : index < first := by
        rw [hinitialLength] at hindexLength
        omega
      have hindexLe : index ≤ first - 1 := by omega
      have hindexPointOriginal : walk.getVert index = p := by
        rw [← hindexPoint]
        simp [initialWalk, SimpleGraph.Walk.take_getVert,
          Nat.min_eq_right hindexLe]
      rw [← hindexPointOriginal]
      exact hbeforeSafe index hindexBefore
    exact ⟨initialWalk, hinitialSafe⟩
  have hadjacent : Adjacent predecessor q := by
    have hindex : first - 1 < walk.length := by omega
    have hadj := walk.adj_getVert_succ hindex
    have hstep : first - 1 + 1 = first := by omega
    simpa [predecessor, q, hstep] using! hadj
  refine ⟨q, ⟨?_, predecessor, hpredecessorReachable, hadjacent⟩, ?_⟩
  · exact primePair_not_mem_safeComponent hfirstPrime
  · exact hfirstPrime

end Erdos1212Kernel
end

/- Erdos1212Kernel.PrimeCorridorBaseline -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open scoped Nat.Prime

/-!
The sparse baseline used by the relative close route.

For a scale `N`, a root is encoded by a prime `p` in `(N, 4 * N]` and an
integer `k` in `[2, N / 2]`; its lattice point is `(p, 2 * k)`.  Thus the
second coordinate is composite and lies strictly below the prime column.
The entire construction is finite and its cardinality is an exact product.
-/

def corridorPrimes (N : Nat) : Finset Nat :=
  (Nat.primesLE (4 * N)).filter fun p => N < p

def corridorHeights (N : Nat) : Finset Nat :=
  Finset.Icc 2 (N / 2)

def primeCorridorRoots (N : Nat) : Finset (Nat × Nat) :=
  corridorPrimes N ×ˢ corridorHeights N

def primeCorridorPoint (r : Nat × Nat) : LatticePoint :=
  ⟨r.1, 2 * r.2⟩

def primeColumnPoint (p j : Nat) : LatticePoint :=
  ⟨p, j⟩

theorem composite_iff_not_prime {n : Nat} (hn : 2 ≤ n) :
    Composite n ↔ ¬ Nat.Prime n := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩ hp
    apply ((Nat.not_prime_iff_exists_mul_eq hn).2 ?_) hp
    refine ⟨a, b, ?_, ?_, hab.symm⟩
    · nlinarith
    · nlinarith
  · intro hnPrime
    obtain ⟨a, b, ha, hb, hab⟩ :=
      (Nat.not_prime_iff_exists_mul_eq hn).1 hnPrime
    have ha0 : a ≠ 0 := by
      intro h
      simp [h] at hab
      omega
    have hb0 : b ≠ 0 := by
      intro h
      simp [h] at hab
      omega
    have ha1 : a ≠ 1 := by
      intro h
      simp [h] at hab
      omega
    have hb1 : b ≠ 1 := by
      intro h
      simp [h] at hab
      omega
    exact ⟨a, b, (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨ha0, ha1⟩),
      (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hb0, hb1⟩), hab.symm⟩

theorem primeColumnPoint_visible {p j : Nat} (hp : Nat.Prime p)
    (hj0 : j ≠ 0) (hjp : j < p) :
    Visible (primeColumnPoint p j) := by
  exact Nat.coprime_of_lt_prime hj0 hjp hp

theorem primeColumn_bad_height_is_prime {p j : Nat} (hp : Nat.Prime p)
    (hj : 2 ≤ j) (hjp : j < p)
    (hbad : ¬ SafePoint (primeColumnPoint p j)) :
    Nat.Prime j := by
  by_contra hjPrime
  apply hbad
  change 1 < p ∧ 1 < j ∧ Nat.gcd p j = 1 ∧
    (Composite p ∨ Composite j)
  refine ⟨hp.one_lt, by omega,
    primeColumnPoint_visible hp (by omega) hjp, ?_⟩
  exact Or.inr ((composite_iff_not_prime hj).2 hjPrime)

theorem corridorPrimes_eq_sdiff (N : Nat) :
    corridorPrimes N = Nat.primesLE (4 * N) \ Nat.primesLE N := by
  ext p
  by_cases hp : Nat.Prime p
  · simp [corridorPrimes, Nat.mem_primesLE, hp]
  · simp [corridorPrimes, Nat.mem_primesLE, hp]

theorem corridorPrimes_card (N : Nat) :
    (corridorPrimes N).card =
      Nat.primeCounting (4 * N) - Nat.primeCounting N := by
  rw [corridorPrimes_eq_sdiff]
  have hsub : Nat.primesLE N ⊆ Nat.primesLE (4 * N) :=
    Nat.primesLE_mono (by omega)
  rw [Finset.card_sdiff]
  rw [Finset.inter_eq_left.mpr hsub]
  simp only [Nat.primesLE_card_eq_primeCounting]

theorem corridorHeights_card (N : Nat) :
    (corridorHeights N).card = N / 2 - 1 := by
  simp [corridorHeights]

theorem primeCorridorRoots_card (N : Nat) :
    (primeCorridorRoots N).card =
      (Nat.primeCounting (4 * N) - Nat.primeCounting N) * (N / 2 - 1) := by
  simp [primeCorridorRoots, corridorPrimes_card, corridorHeights_card]

theorem primeCorridorPoint_injective : Function.Injective primeCorridorPoint := by
  rintro ⟨p, k⟩ ⟨p', k'⟩ h
  have hx := congrArg LatticePoint.x h
  have hy := congrArg LatticePoint.y h
  simp only [primeCorridorPoint] at hx hy
  congr
  omega

theorem primeCorridorPoint_safe {N p k : Nat}
    (hroot : (p, k) ∈ primeCorridorRoots N) :
    SafePoint (primeCorridorPoint (p, k)) := by
  rcases Finset.mem_product.mp hroot with ⟨hpMem, hkMem⟩
  have hpData := Finset.mem_filter.mp hpMem
  have hp : Nat.Prime p := (Nat.mem_primesLE.mp hpData.1).2
  have hpLower : N < p := hpData.2
  have hk : 2 ≤ k := (Finset.mem_Icc.mp hkMem).1
  have hkUpper : k ≤ N / 2 := (Finset.mem_Icc.mp hkMem).2
  have hkp : 2 * k < p := by omega
  have hcoprime : Nat.Coprime p (2 * k) :=
    Nat.coprime_of_lt_prime (by omega) hkp hp
  change 1 < p ∧ 1 < 2 * k ∧ Nat.gcd p (2 * k) = 1 ∧
    (Composite p ∨ Composite (2 * k))
  refine ⟨hp.one_lt, by omega, ?_, ?_⟩
  · exact hcoprime
  · exact Or.inr ⟨2, k, by omega, hk, rfl⟩

end Erdos1212Kernel
end

/- Erdos1212Kernel.PrimeCountingScales -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter Topology
open scoped Nat.Prime

theorem primeCounting_div_self_tendsto_zero :
    Tendsto
      (fun N : Nat ↦ (Nat.primeCounting N : Real) / (N : Real))
      atTop (nhds 0) := by
  have hchebReal :=
    Chebyshev.eventually_primeCounting_le (ε := (1 : Real)) (by norm_num)
  have hchebNat :
      ∀ᶠ N : Nat in atTop,
        (Nat.primeCounting N : Real) ≤
          (Real.log 4 + 1) * (N : Real) / Real.log (N : Real) := by
    have hcomp := (tendsto_natCast_atTop_atTop.eventually hchebReal)
    simpa using hcomp
  have hlog :
      Tendsto (fun N : Nat ↦ Real.log (N : Real)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmajorant :
      Tendsto (fun N : Nat ↦ (Real.log 4 + 1) / Real.log (N : Real))
        atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun _ : Nat ↦ (0 : Real)) atTop (nhds 0) from
        tendsto_const_nhds)
      hmajorant
  · exact Filter.Eventually.of_forall fun _ ↦ by positivity
  · filter_upwards [hchebNat, eventually_gt_atTop (0 : Nat)] with N hpi hN
    have hNReal : 0 < (N : Real) := by positivity
    have hlogNonneg : 0 ≤ Real.log (N : Real) :=
      Real.log_nonneg (by exact_mod_cast hN)
    calc
      (Nat.primeCounting N : Real) / (N : Real)
          ≤ ((Real.log 4 + 1) * (N : Real) / Real.log (N : Real)) /
              (N : Real) := by gcongr
      _ = (Real.log 4 + 1) / Real.log (N : Real) := by field_simp

theorem corridorPrimes_eventually_lower :
    ∀ᶠ N : Nat in atTop,
      (N : Real) / (10 * Real.log (N : Real)) ≤
        ((corridorPrimes N).card : Real) := by
  have hchebUpperReal :=
    Chebyshev.eventually_primeCounting_le
      (ε := (1 / 100 : Real)) (by norm_num)
  have hchebUpperNat :
      ∀ᶠ N : Nat in atTop,
        (Nat.primeCounting N : Real) ≤
          (Real.log 4 + 1 / 100) * (N : Real) / Real.log (N : Real) := by
    have hcomp := (tendsto_natCast_atTop_atTop.eventually hchebUpperReal)
    simpa using hcomp
  filter_upwards [hchebUpperNat, eventually_ge_atTop 2000] with N hupper hN
  have hNpos : 0 < (N : Real) := by positivity
  have hNReal : (2000 : Real) ≤ (N : Real) := by exact_mod_cast hN
  have hNone : 1 < (N : Real) := by exact_mod_cast (show 1 < N by omega)
  have hlogNpos : 0 < Real.log (N : Real) := Real.log_pos hNone
  have hsqrtNonneg : 0 ≤ Real.sqrt (4 * (N : Real) + 1) := Real.sqrt_nonneg _
  have hsqrtSq :
      (Real.sqrt (4 * (N : Real) + 1)) ^ 2 = 4 * (N : Real) + 1 := by
    rw [Real.sq_sqrt]
    positivity
  have hsqrtBound :
      Real.sqrt (4 * (N : Real) + 1) ≤ (N : Real) / 20 := by
    nlinarith
  have hlogError :
      Real.log (4 * (N : Real) + 1) ≤ (N : Real) / 10 := by
    have hsqrtPos : 0 < Real.sqrt (4 * (N : Real) + 1) := by positivity
    have hlogSqrt := Real.log_le_sub_one_of_pos hsqrtPos
    have hlogEq := Real.log_sqrt (show 0 ≤ 4 * (N : Real) + 1 by positivity)
    nlinarith
  have hlogFourN :
      Real.log (4 * (N : Real)) ≤ (3 / 2 : Real) * Real.log (N : Real) := by
    have h16N : (16 : Real) ≤ (N : Real) := by exact_mod_cast (show 16 ≤ N by omega)
    have hlog16N := Real.log_le_log (by norm_num) h16N
    have hlog16 : Real.log (16 : Real) = 2 * Real.log 4 := by
      rw [show (16 : Real) = 4 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlogMul :
        Real.log (4 * (N : Real)) = Real.log 4 + Real.log (N : Real) := by
      rw [Real.log_mul (by norm_num : (4 : Real) ≠ 0) (ne_of_gt hNpos)]
    rw [hlog16] at hlog16N
    rw [hlogMul]
    linarith
  have hlogFourNpos : 0 < Real.log (4 * (N : Real)) := by
    apply Real.log_pos
    nlinarith
  have hlower := Chebyshev.pi_ge (4 * N)
  have hlowerReal :
      ((4 * (N : Real)) * Real.log 2 -
          Real.log (4 * (N : Real) + 1)) /
          Real.log (4 * (N : Real)) ≤
        (Nat.primeCounting (4 * N) : Real) := by
    simpa [Nat.cast_mul, Nat.cast_add] using hlower
  have hpiFourLower :
      (8 / 5 : Real) * (N : Real) / Real.log (N : Real) ≤
        (Nat.primeCounting (4 * N) : Real) := by
    have hlogTwoLower : (69 / 100 : Real) < Real.log 2 := by
      exact (by norm_num : (69 / 100 : Real) < 0.6931471803).trans
        Real.log_two_gt_d9
    rw [div_le_iff₀ hlogFourNpos] at hlowerReal
    rw [div_le_iff₀ hlogNpos]
    nlinarith
  have hlogFourUpper : Real.log 4 < (7 / 5 : Real) := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.log_pow]
    nlinarith [Real.log_two_lt_d9]
  have hpiUpper :
      (Nat.primeCounting N : Real) ≤
        (3 / 2 : Real) * (N : Real) / Real.log (N : Real) := by
    calc
      (Nat.primeCounting N : Real)
          ≤ (Real.log 4 + 1 / 100) * (N : Real) /
              Real.log (N : Real) := hupper
      _ ≤ (3 / 2 : Real) * (N : Real) /
              Real.log (N : Real) := by
            gcongr
            linarith
  have hcountMono :
      Nat.primeCounting N ≤ Nat.primeCounting (4 * N) :=
    Nat.monotone_primeCounting (by omega)
  rw [corridorPrimes_card]
  rw [Nat.cast_sub hcountMono]
  calc
    (N : Real) / (10 * Real.log (N : Real)) =
        (8 / 5 : Real) * (N : Real) / Real.log (N : Real) -
          (3 / 2 : Real) * (N : Real) / Real.log (N : Real) := by
            field_simp
            ring
    _ ≤ (Nat.primeCounting (4 * N) : Real) -
          (Nat.primeCounting N : Real) := sub_le_sub hpiFourLower hpiUpper

theorem primeCorridorRoots_eventually_lower :
    ∀ᶠ N : Nat in atTop,
      (N : Real) ^ 2 / (40 * Real.log (N : Real)) ≤
        ((primeCorridorRoots N).card : Real) := by
  filter_upwards [corridorPrimes_eventually_lower, eventually_ge_atTop 2000]
      with N hprime hN
  have hNpos : 0 < (N : Real) := by positivity
  have hNReal : (2000 : Real) ≤ (N : Real) := by exact_mod_cast hN
  have hlogNpos : 0 < Real.log (N : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hheight :
      (N : Real) / 3 ≤ ((corridorHeights N).card : Real) := by
    rw [corridorHeights_card]
    have hdivOne : 1 ≤ N / 2 := by omega
    rw [Nat.cast_sub hdivOne]
    push_cast
    have hmod : N % 2 < 2 := Nat.mod_lt N (by omega)
    have hdecomp : N % 2 + 2 * (N / 2) = N := Nat.mod_add_div N 2
    have hmodReal : ((N % 2 : Nat) : Real) < 2 := by exact_mod_cast hmod
    have hdecompReal :
        ((N % 2 : Nat) : Real) + 2 * ((N / 2 : Nat) : Real) = (N : Real) := by
      exact_mod_cast hdecomp
    nlinarith
  rw [show (primeCorridorRoots N).card =
      (corridorPrimes N).card * (corridorHeights N).card by
        simp [primeCorridorRoots]]
  push_cast
  calc
    (N : Real) ^ 2 / (40 * Real.log (N : Real)) ≤
        ((N : Real) / (10 * Real.log (N : Real))) * ((N : Real) / 3) := by
          field_simp [ne_of_gt hlogNpos]
          nlinarith [sq_nonneg (N : Real)]
    _ ≤ ((corridorPrimes N).card : Real) *
          ((corridorHeights N).card : Real) := by
          exact mul_le_mul hprime hheight (by positivity) (by positivity)

theorem primeCounting_four_eventually_upper :
    ∀ᶠ N : Nat in atTop,
      (Nat.primeCounting (4 * N) : Real) ≤
        12 * (N : Real) / Real.log (N : Real) := by
  have hchebReal :=
    Chebyshev.eventually_primeCounting_le (ε := (1 : Real)) (by norm_num)
  have hchebNat :
      ∀ᶠ n : Nat in atTop,
        (Nat.primeCounting n : Real) ≤
          (Real.log 4 + 1) * (n : Real) / Real.log (n : Real) := by
    have hcomp := (tendsto_natCast_atTop_atTop.eventually hchebReal)
    simpa using hcomp
  have hfour : Tendsto (fun N : Nat ↦ 4 * N) atTop atTop := by
    simpa [nsmul_eq_mul, mul_comm] using
      (tendsto_id.atTop_nsmul_const (r := (4 : Nat)) (by omega))
  have hchebFour := hfour.eventually hchebNat
  filter_upwards [hchebFour, eventually_ge_atTop 2] with N hupper hN
  have hNone : 1 < (N : Real) := by exact_mod_cast hN
  have hlogNpos : 0 < Real.log (N : Real) := Real.log_pos hNone
  have hlogMono : Real.log (N : Real) ≤ Real.log (4 * (N : Real)) := by
    apply Real.log_le_log (by positivity)
    nlinarith
  have hlogFourUpper : Real.log 4 < (7 / 5 : Real) := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.log_pow]
    nlinarith [Real.log_two_lt_d9]
  calc
    (Nat.primeCounting (4 * N) : Real)
        ≤ (Real.log 4 + 1) * (4 * (N : Real)) /
            Real.log (4 * (N : Real)) := by
          simpa [Nat.cast_mul] using hupper
    _ ≤ (Real.log 4 + 1) * (4 * (N : Real)) /
            Real.log (N : Real) := by
          exact div_le_div_of_nonneg_left (by positivity) hlogNpos hlogMono
    _ ≤ 12 * (N : Real) / Real.log (N : Real) := by
          field_simp [ne_of_gt hlogNpos]
          nlinarith

theorem primePair_over_corridor_tendsto_zero_real :
    Tendsto
      (fun N : Nat ↦
        (Nat.primeCounting (4 * N) : Real) ^ 2 /
          ((primeCorridorRoots N).card : Real))
      atTop (nhds 0) := by
  have hlog :
      Tendsto (fun N : Nat ↦ Real.log (N : Real)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmajorant :
      Tendsto (fun N : Nat ↦ (5760 : Real) / Real.log (N : Real))
        atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun _ : Nat ↦ (0 : Real)) atTop (nhds 0) from
        tendsto_const_nhds)
      hmajorant
  · exact Filter.Eventually.of_forall fun _ ↦ by positivity
  · filter_upwards [primeCorridorRoots_eventually_lower,
        primeCounting_four_eventually_upper, eventually_ge_atTop 2000]
      with N hbase hpi hN
    have hNpos : 0 < (N : Real) := by positivity
    have hlogNpos : 0 < Real.log (N : Real) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hbaseLowerPos :
        0 < (N : Real) ^ 2 / (40 * Real.log (N : Real)) := by positivity
    have hbasePos : 0 < ((primeCorridorRoots N).card : Real) :=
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
            ((primeCorridorRoots N).card : Real)
          ≤ (12 * (N : Real) / Real.log (N : Real)) ^ 2 /
              ((primeCorridorRoots N).card : Real) := by
                gcongr
      _ ≤ (12 * (N : Real) / Real.log (N : Real)) ^ 2 /
              ((N : Real) ^ 2 / (40 * Real.log (N : Real))) := by
                gcongr
      _ = (5760 : Real) / Real.log (N : Real) := by
            field_simp [ne_of_gt hNpos, ne_of_gt hlogNpos]
            ring

def primeCorridorBaselineScale (N : Nat) : NNReal :=
  (primeCorridorRoots N).card

def primeCorridorTwoPrimeScale (N : Nat) : NNReal :=
  (Nat.primeCounting (4 * N)) ^ 2

theorem primeCorridorBaselineScale_eventually_pos :
    ∀ᶠ N : Nat in atTop, 0 < primeCorridorBaselineScale N := by
  filter_upwards [primeCorridorRoots_eventually_lower,
      eventually_ge_atTop 2000] with N hlower hN
  have hNpos : 0 < (N : Real) := by positivity
  have hlogNpos : 0 < Real.log (N : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlowerPos :
      0 < (N : Real) ^ 2 / (40 * Real.log (N : Real)) := by positivity
  have hcardReal : 0 < ((primeCorridorRoots N).card : Real) :=
    hlowerPos.trans_le hlower
  simpa [primeCorridorBaselineScale] using hcardReal

theorem primePair_over_corridor_tendsto_zero :
    Tendsto
      (fun N : Nat ↦
        primeCorridorTwoPrimeScale N / primeCorridorBaselineScale N)
      atTop (nhds 0) := by
  apply NNReal.tendsto_coe.mp
  simpa [primeCorridorTwoPrimeScale, primeCorridorBaselineScale]
    using primePair_over_corridor_tendsto_zero_real

end Erdos1212Kernel
end
