import Erdos1212Kernel.Part005
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Erdos1212Kernel.IwaniecShiftedIntervalLowerSieve -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def iwaniecShiftedActiveReference
    (Q : Finset Nat) (value : Nat) : Finset Nat :=
  (iwaniecReferencePrimePool Q.card).filter fun p =>
    iwaniecActualPrimeForReference Q p ∣ value

def iwaniecCubicShiftedIndicatorSum
    (r y : Nat) (Q : Finset Nat) (value : Nat) : Real :=
  ∑ S ∈ (iwaniecReferencePrimePool Q.card).powerset,
    if ∀ p ∈ S, iwaniecActualPrimeForReference Q p ∣ value then
      iwaniecCubicShiftedSubsetCoefficient r y S
    else
      0

theorem iwaniecCubicShiftedIndicatorSum_eq_cumulative
    (r y : Nat) (Q : Finset Nat) (value : Nat) :
    iwaniecCubicShiftedIndicatorSum r y Q value =
      iwaniecShiftedSubsetCumulative
        (iwaniecCubicShiftedSubsetCoefficient r y)
        (iwaniecShiftedActiveReference Q value) := by
  unfold iwaniecCubicShiftedIndicatorSum
    iwaniecShiftedSubsetCumulative
  rw [← Finset.sum_filter]
  have hsets :
      (iwaniecReferencePrimePool Q.card).powerset.filter
          (fun S => ∀ p ∈ S, iwaniecActualPrimeForReference Q p ∣ value) =
        (iwaniecShiftedActiveReference Q value).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hdata p hp
      exact Finset.mem_filter.mpr ⟨hdata.1 hp, hdata.2 p hp⟩
    · intro hsubset
      constructor
      · intro p hp
        exact (Finset.mem_filter.mp (hsubset hp)).1
      · intro p hp
        exact (Finset.mem_filter.mp (hsubset hp)).2
  rw [hsets]

theorem iwaniecShiftedActiveReference_eq_empty_iff
    (Q : Finset Nat) (value : Nat) :
    iwaniecShiftedActiveReference Q value = ∅ ↔
      ∀ q ∈ Q, ¬q ∣ value := by
  constructor
  · intro hempty q hq hqDvd
    have hqImage : q ∈
        (iwaniecReferencePrimePool Q.card).image
          (iwaniecActualPrimeForReference Q) := by
      rw [iwaniecActualPrimeForReference_image]
      exact hq
    obtain ⟨p, hp, hpEq⟩ := Finset.mem_image.mp hqImage
    have hpActive : p ∈ iwaniecShiftedActiveReference Q value := by
      apply Finset.mem_filter.mpr
      exact ⟨hp, hpEq ▸ hqDvd⟩
    rw [hempty] at hpActive
    simpa using hpActive
  · intro havoids
    ext p
    constructor
    · intro hp
      have hdata := Finset.mem_filter.mp hp
      exact (havoids _
        (iwaniecActualPrimeForReference_mem Q hdata.1) hdata.2).elim
    · intro hp
      simpa using hp

/-- Pointwise lower-sieve inequality on the literal actual prime state.  The
coefficient is carried on the first-`card Q` reference primes and transported
by the canonical ordered pairing; no large actual prime is discarded. -/
theorem iwaniecCubicShiftedIndicatorSum_le_avoiding
    {r y : Nat} (hr : 0 < r)
    (Q : Finset Nat) (value : Nat) :
    iwaniecCubicShiftedIndicatorSum r y Q value ≤
      if ∀ q ∈ Q, ¬q ∣ value then 1 else 0 := by
  rw [iwaniecCubicShiftedIndicatorSum_eq_cumulative]
  by_cases hactive : iwaniecShiftedActiveReference Q value = ∅
  · have havoids :=
      (iwaniecShiftedActiveReference_eq_empty_iff Q value).mp hactive
    rw [if_pos havoids, hactive]
    simp [iwaniecShiftedSubsetCumulative,
      iwaniecCubicShiftedSubsetCoefficient_empty]
  · have hnonempty : (iwaniecShiftedActiveReference Q value).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hactive
    have hmem : iwaniecShiftedActiveReference Q value ∈
        (iwaniecReferencePrimePool Q.card).powerset := by
      apply Finset.mem_powerset.mpr
      exact Finset.filter_subset _ _
    have hlower := iwaniecCubicShiftedSubsetCumulative_nonpos
      (y := y) hr (iwaniecReferencePrimePool_prime Q.card) hmem hnonempty
    have hnotAvoids : ¬∀ q ∈ Q, ¬q ∣ value := by
      intro havoids
      exact hactive
        ((iwaniecShiftedActiveReference_eq_empty_iff Q value).mpr havoids)
    rw [if_neg hnotAvoids]
    exact hlower

def iwaniecCubicShiftedIntervalRawSum
    (r y : Nat) (Q : Finset Nat) (lower length : Nat) : Real :=
  ∑ value ∈ Finset.Ioc lower (lower + length),
    iwaniecCubicShiftedIndicatorSum r y Q value

theorem iwaniecCubicShiftedIntervalRawSum_le_actualState
    {r y : Nat} (hr : 0 < r)
    (Q : Finset Nat) (lower length : Nat) :
    iwaniecCubicShiftedIntervalRawSum r y Q lower length ≤
      (primeStateAvoidingIndices Q lower length).card := by
  unfold iwaniecCubicShiftedIntervalRawSum
  calc
    (∑ value ∈ Finset.Ioc lower (lower + length),
        iwaniecCubicShiftedIndicatorSum r y Q value) ≤
      ∑ value ∈ Finset.Ioc lower (lower + length),
        if ∀ q ∈ Q, ¬q ∣ value then (1 : Real) else 0 := by
      apply Finset.sum_le_sum
      intro value _hvalue
      exact iwaniecCubicShiftedIndicatorSum_le_avoiding hr Q value
    _ = (((Finset.Ioc lower (lower + length)).filter fun value =>
          ∀ q ∈ Q, ¬q ∣ value).card : Real) := by
      simp
    _ = (primeStateAvoidingIndices Q lower length).card := by
      rw [primeStateAvoidingIndices_card_eq_avoidingNumbers]

def iwaniecShiftedSubsetProduct
    (Q : Finset Nat) (S : Finset Nat) : Nat :=
  ∏ p ∈ S, iwaniecActualPrimeForReference Q p

def iwaniecShiftedSubsetMultCount
    (Q : Finset Nat) (lower length : Nat) (S : Finset Nat) : Nat :=
  ((Finset.Ioc lower (lower + length)).filter fun value =>
    iwaniecShiftedSubsetProduct Q S ∣ value).card

theorem iwaniecShiftedSubsetProduct_dvd_iff
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q)
    {S : Finset Nat}
    (hS : S ∈ (iwaniecReferencePrimePool Q.card).powerset)
    (value : Nat) :
    iwaniecShiftedSubsetProduct Q S ∣ value ↔
      ∀ p ∈ S, iwaniecActualPrimeForReference Q p ∣ value := by
  unfold iwaniecShiftedSubsetProduct
  exact iwaniecActualPrimeForReference_prod_dvd_iff
    Q hprime (Finset.mem_powerset.mp hS) value

theorem iwaniecCubicShiftedIntervalRawSum_eq_subsetCounts
    (r y : Nat) (Q : Finset Nat) (lower length : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    iwaniecCubicShiftedIntervalRawSum r y Q lower length =
      ∑ S ∈ (iwaniecReferencePrimePool Q.card).powerset,
        iwaniecCubicShiftedSubsetCoefficient r y S *
          iwaniecShiftedSubsetMultCount Q lower length S := by
  unfold iwaniecCubicShiftedIntervalRawSum
    iwaniecCubicShiftedIndicatorSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  have hproduct (value : Nat) :
      (∀ p ∈ S, iwaniecActualPrimeForReference Q p ∣ value) ↔
        iwaniecShiftedSubsetProduct Q S ∣ value :=
    (iwaniecShiftedSubsetProduct_dvd_iff Q hprime hS value).symm
  calc
    (∑ value ∈ Finset.Ioc lower (lower + length),
        if ∀ p ∈ S, iwaniecActualPrimeForReference Q p ∣ value then
          iwaniecCubicShiftedSubsetCoefficient r y S
        else 0) =
      ∑ value ∈ Finset.Ioc lower (lower + length),
        if iwaniecShiftedSubsetProduct Q S ∣ value then
          iwaniecCubicShiftedSubsetCoefficient r y S
        else 0 := by
      apply Finset.sum_congr rfl
      intro value _hvalue
      simp only [hproduct value]
    _ = iwaniecCubicShiftedSubsetCoefficient r y S *
        iwaniecShiftedSubsetMultCount Q lower length S := by
      unfold iwaniecShiftedSubsetMultCount
      rw [← Finset.sum_filter]
      simp [mul_comm]

theorem iwaniecShiftedSubsetMultCount_eq
    (Q : Finset Nat) (lower length : Nat) (S : Finset Nat) :
    iwaniecShiftedSubsetMultCount Q lower length S =
      (lower + length) / iwaniecShiftedSubsetProduct Q S -
        lower / iwaniecShiftedSubsetProduct Q S := by
  unfold iwaniecShiftedSubsetMultCount
  exact card_Ioc_filter_dvd_eq_div_sub
    (iwaniecShiftedSubsetProduct Q S) lower (lower + length) (by omega)

def iwaniecShiftedSubsetRem
    (Q : Finset Nat) (lower length : Nat) (S : Finset Nat) : Real :=
  (iwaniecShiftedSubsetMultCount Q lower length S : Real) -
    (iwaniecShiftedSubsetProduct Q S : Real)⁻¹ * length

theorem iwaniecShiftedSubsetProduct_pos
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q)
    {S : Finset Nat}
    (hS : S ∈ (iwaniecReferencePrimePool Q.card).powerset) :
    0 < iwaniecShiftedSubsetProduct Q S := by
  unfold iwaniecShiftedSubsetProduct
  apply Finset.prod_pos
  intro p hp
  exact (iwaniecActualPrimeForReference_prime Q hprime
    (Finset.mem_powerset.mp hS hp)).pos

theorem abs_iwaniecShiftedSubsetRem_le_one
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q)
    (lower length : Nat) {S : Finset Nat}
    (hS : S ∈ (iwaniecReferencePrimePool Q.card).powerset) :
    |iwaniecShiftedSubsetRem Q lower length S| ≤ 1 := by
  let product := iwaniecShiftedSubsetProduct Q S
  have hproduct : product ≠ 0 :=
    ne_of_gt (iwaniecShiftedSubsetProduct_pos Q hprime hS)
  have hbound := vaughanIntervalSieve_abs_rem_le_one
    (∅ : Finset Nat) lower length product (by simp) hproduct
  rw [vaughanIntervalSieve_rem_eq
    (∅ : Finset Nat) lower length product (by simp) hproduct] at hbound
  unfold iwaniecShiftedSubsetRem
  rw [iwaniecShiftedSubsetMultCount_eq]
  simpa [product] using hbound

theorem iwaniecShiftedSubset_reciprocalProduct
    (Q : Finset Nat) (S : Finset Nat) :
    (∏ p ∈ S, ((iwaniecActualPrimeForReference Q p : Nat) : Real)⁻¹) =
      (iwaniecShiftedSubsetProduct Q S : Real)⁻¹ := by
  unfold iwaniecShiftedSubsetProduct
  push_cast
  exact Finset.prod_inv_distrib _

def iwaniecCubicShiftedErrorMass
    (r y : Nat) (Q : Finset Nat) : Real :=
  ∑ S ∈ (iwaniecReferencePrimePool Q.card).powerset,
    |iwaniecCubicShiftedSubsetCoefficient r y S|

theorem iwaniecCubicShiftedIntervalRawSum_eq_main_add_error
    (r y : Nat) (Q : Finset Nat) (lower length : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    iwaniecCubicShiftedIntervalRawSum r y Q lower length =
      (length : Real) *
          iwaniecCubicShiftedMain r y
            (iwaniecReferencePrimePool Q.card)
            (iwaniecActualPrimeForReference Q) +
        ∑ S ∈ (iwaniecReferencePrimePool Q.card).powerset,
          iwaniecCubicShiftedSubsetCoefficient r y S *
            iwaniecShiftedSubsetRem Q lower length S := by
  rw [iwaniecCubicShiftedIntervalRawSum_eq_subsetCounts
    r y Q lower length hprime]
  unfold iwaniecCubicShiftedMain iwaniecShiftedSubsetMain
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _hS
  rw [iwaniecShiftedSubset_reciprocalProduct]
  unfold iwaniecShiftedSubsetRem
  ring

/-- Exact shifted-sieve interval consumer.  The only remaining error object
is Iwaniec's reference coefficient support mass, the left side of his 1978
Lemma 2(5). -/
theorem iwaniecCubicShifted_main_sub_errorMass_le_actualState
    {r y : Nat} (hr : 0 < r)
    (Q : Finset Nat) (lower length : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (length : Real) *
          iwaniecCubicShiftedMain r y
            (iwaniecReferencePrimePool Q.card)
            (iwaniecActualPrimeForReference Q) -
        iwaniecCubicShiftedErrorMass r y Q ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have hraw := iwaniecCubicShiftedIntervalRawSum_le_actualState
    (y := y) hr Q lower length
  rw [iwaniecCubicShiftedIntervalRawSum_eq_main_add_error
    r y Q lower length hprime] at hraw
  have herror :
      -(iwaniecCubicShiftedErrorMass r y Q) ≤
        ∑ S ∈ (iwaniecReferencePrimePool Q.card).powerset,
          iwaniecCubicShiftedSubsetCoefficient r y S *
            iwaniecShiftedSubsetRem Q lower length S := by
    unfold iwaniecCubicShiftedErrorMass
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro S hS
    calc
      -|iwaniecCubicShiftedSubsetCoefficient r y S| ≤
          -|iwaniecCubicShiftedSubsetCoefficient r y S| *
            |iwaniecShiftedSubsetRem Q lower length S| := by
        have hrem := abs_iwaniecShiftedSubsetRem_le_one
          Q hprime lower length hS
        have hcoeff := abs_nonneg
          (iwaniecCubicShiftedSubsetCoefficient r y S)
        nlinarith
      _ ≤ iwaniecCubicShiftedSubsetCoefficient r y S *
            iwaniecShiftedSubsetRem Q lower length S :=
        by
          calc
            -|iwaniecCubicShiftedSubsetCoefficient r y S| *
                |iwaniecShiftedSubsetRem Q lower length S| =
              -|iwaniecCubicShiftedSubsetCoefficient r y S *
                iwaniecShiftedSubsetRem Q lower length S| := by
                  rw [abs_mul]
                  ring
            _ ≤ _ := neg_abs_le _
  linarith

def iwaniecReferencePrimePoolEuler (K : Nat) : Real :=
  iwaniecShiftedSubsetEuler (iwaniecReferencePrimePool K)
    (fun p => (p : Real))

def iwaniecActualPrimeStateEuler (Q : Finset Nat) : Real :=
  iwaniecShiftedSubsetEuler (iwaniecReferencePrimePool Q.card)
    (fun p => (iwaniecActualPrimeForReference Q p : Real))

theorem iwaniecReferencePrimePoolEuler_pos (K : Nat) :
    0 < iwaniecReferencePrimePoolEuler K := by
  unfold iwaniecReferencePrimePoolEuler
  apply iwaniecShiftedSubsetEuler_pos
  intro p hp
  exact_mod_cast (iwaniecReferencePrimePool_prime K p hp).one_lt

theorem iwaniecActualPrimeStateEuler_pos
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    0 < iwaniecActualPrimeStateEuler Q := by
  unfold iwaniecActualPrimeStateEuler
  apply iwaniecShiftedSubsetEuler_pos
  intro p hp
  exact_mod_cast
    (iwaniecActualPrimeForReference_prime Q hprime hp).one_lt

theorem iwaniecActualPrimeStateEuler_eq_actualProduct (Q : Finset Nat) :
    iwaniecActualPrimeStateEuler Q =
      ∏ q ∈ Q, (1 - (q : Real)⁻¹) := by
  unfold iwaniecActualPrimeStateEuler iwaniecShiftedSubsetEuler
  calc
    (∏ p ∈ iwaniecReferencePrimePool Q.card,
        (1 - (iwaniecActualPrimeForReference Q p : Real)⁻¹)) =
      ∏ q ∈ (iwaniecReferencePrimePool Q.card).image
          (iwaniecActualPrimeForReference Q),
        (1 - (q : Real)⁻¹) :=
      by
        symm
        exact Finset.prod_image
          (iwaniecActualPrimeForReference_injOn Q)
    _ = _ := by rw [iwaniecActualPrimeForReference_image]

theorem iwaniecReferencePrimePoolEuler_le_actualPrimeStateEuler
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    iwaniecReferencePrimePoolEuler Q.card ≤
      iwaniecActualPrimeStateEuler Q := by
  unfold iwaniecReferencePrimePoolEuler iwaniecActualPrimeStateEuler
    iwaniecShiftedSubsetEuler
  apply Finset.prod_le_prod₀
  · intro p hp
    have hpOne : (1 : Real) < p := by
      exact_mod_cast (iwaniecReferencePrimePool_prime Q.card p hp).one_lt
    exact le_of_lt (sub_pos.mpr (inv_lt_one_of_one_lt₀ hpOne))
  · intro p hp
    have hpPos : (0 : Real) < p := by
      exact_mod_cast (iwaniecReferencePrimePool_prime Q.card p hp).pos
    have hactualPos : (0 : Real) < iwaniecActualPrimeForReference Q p := by
      exact_mod_cast (iwaniecActualPrimeForReference_prime Q hprime hp).pos
    have horder : (p : Real) ≤ iwaniecActualPrimeForReference Q p := by
      exact_mod_cast
        iwaniecReferencePrime_le_actualPrimeForReference Q hprime hp
    have hinv :
        ((iwaniecActualPrimeForReference Q p : Nat) : Real)⁻¹ ≤
          (p : Real)⁻¹ :=
      (inv_le_inv₀ hactualPos hpPos).2 horder
    linarith

theorem one_le_iwaniecActual_referenceEulerRatio
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    1 ≤ iwaniecActualPrimeStateEuler Q /
      iwaniecReferencePrimePoolEuler Q.card := by
  exact (le_div_iff₀ (iwaniecReferencePrimePoolEuler_pos Q.card)).2
    (by simpa using
      iwaniecReferencePrimePoolEuler_le_actualPrimeStateEuler Q hprime)

/-- Normalized main-term form of Iwaniec's shifted-sieve Lemma 1, now with
the reference expression identified with the literal cubic weighted tree. -/
theorem iwaniecCubic_referenceRatio_mul_weightedExpansion_le_shiftedMain
    {r y : Nat} (hr : 0 < r)
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (iwaniecActualPrimeStateEuler Q /
          iwaniecReferencePrimePoolEuler Q.card) *
        iwaniecCubicWeightedMainExpansion r y
          (iwaniecReferencePrimePool Q.card) ≤
      iwaniecCubicShiftedMain r y
        (iwaniecReferencePrimePool Q.card)
        (iwaniecActualPrimeForReference Q) := by
  have hmono := iwaniecCubic_arbitraryPrimeState_shifted_main
    (y := y) hr Q hprime
  rw [iwaniecCubicShiftedMain_id_eq_weightedExpansion
    r y (iwaniecReferencePrimePool Q.card)
    (iwaniecReferencePrimePool_prime Q.card)] at hmono
  change iwaniecActualPrimeStateEuler Q *
      iwaniecCubicWeightedMainExpansion r y
        (iwaniecReferencePrimePool Q.card) ≤
    iwaniecReferencePrimePoolEuler Q.card *
      iwaniecCubicShiftedMain r y
        (iwaniecReferencePrimePool Q.card)
        (iwaniecActualPrimeForReference Q) at hmono
  have href := iwaniecReferencePrimePoolEuler_pos Q.card
  have hdiv :
      (iwaniecActualPrimeStateEuler Q *
          iwaniecCubicWeightedMainExpansion r y
            (iwaniecReferencePrimePool Q.card)) /
          iwaniecReferencePrimePoolEuler Q.card ≤
        iwaniecCubicShiftedMain r y
          (iwaniecReferencePrimePool Q.card)
          (iwaniecActualPrimeForReference Q) := by
    apply (div_le_iff₀ href).2
    simpa [mul_comm] using hmono
  calc
    (iwaniecActualPrimeStateEuler Q /
          iwaniecReferencePrimePoolEuler Q.card) *
        iwaniecCubicWeightedMainExpansion r y
          (iwaniecReferencePrimePool Q.card) =
      (iwaniecActualPrimeStateEuler Q *
          iwaniecCubicWeightedMainExpansion r y
            (iwaniecReferencePrimePool Q.card)) /
        iwaniecReferencePrimePoolEuler Q.card := by ring
    _ ≤ _ := hdiv

/-- Final paper-faithful shifted interval reduction.  Both remaining
quantitative terms live on the first `card Q` primes, exactly as in Iwaniec
1978 Lemma 2(5)-(6). -/
theorem iwaniecCubic_reference_main_sub_errorMass_le_actualState
    {r y : Nat} (hr : 0 < r)
    (Q : Finset Nat) (lower length : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (length : Real) *
          ((iwaniecActualPrimeStateEuler Q /
              iwaniecReferencePrimePoolEuler Q.card) *
            iwaniecCubicWeightedMainExpansion r y
              (iwaniecReferencePrimePool Q.card)) -
        iwaniecCubicShiftedErrorMass r y Q ≤
      (primeStateAvoidingIndices Q lower length).card := by
  have hmain :=
    iwaniecCubic_referenceRatio_mul_weightedExpansion_le_shiftedMain
      (y := y) hr Q hprime
  have hscaled := mul_le_mul_of_nonneg_left hmain (by positivity :
    (0 : Real) ≤ length)
  have hinterval := iwaniecCubicShifted_main_sub_errorMass_le_actualState
    (y := y) hr Q lower length hprime
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecShiftedErrorSupport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def iwaniecCubicShiftedErrorSupport
    (r y : Nat) (Q : Finset Nat) : Finset (Finset Nat) :=
  (iwaniecReferencePrimePool Q.card).powerset.filter fun S =>
    iwaniecCubicShiftedSubsetCoefficient r y S ≠ 0

theorem abs_iwaniecCubicLowerMoebius_eq_one_of_ne_zero
    {r y n : Nat} (hcoeff : iwaniecCubicLowerMoebius r y n ≠ 0) :
    |iwaniecCubicLowerMoebius r y n| = 1 := by
  have hcoeffInt : iwaniecCubicLowerMoebiusInt r y n ≠ 0 := by
    intro hzero
    exact hcoeff (by simp [iwaniecCubicLowerMoebius, hzero])
  have habsIntLe := abs_iwaniecCubicLowerMoebiusInt_le_one r y n
  have habsIntNe : |iwaniecCubicLowerMoebiusInt r y n| ≠ 0 := by
    exact abs_ne_zero.mpr hcoeffInt
  have habsIntNonneg :
      (0 : Int) ≤ |iwaniecCubicLowerMoebiusInt r y n| := abs_nonneg _
  have habsInt : |iwaniecCubicLowerMoebiusInt r y n| = 1 := by omega
  unfold iwaniecCubicLowerMoebius
  exact_mod_cast habsInt

theorem iwaniecCubicShiftedErrorMass_eq_supportCard
    (r y : Nat) (Q : Finset Nat) :
    iwaniecCubicShiftedErrorMass r y Q =
      (iwaniecCubicShiftedErrorSupport r y Q).card := by
  have hfilter :
      iwaniecCubicShiftedErrorMass r y Q =
        ∑ S ∈ iwaniecCubicShiftedErrorSupport r y Q,
          |iwaniecCubicShiftedSubsetCoefficient r y S| := by
    unfold iwaniecCubicShiftedErrorMass
      iwaniecCubicShiftedErrorSupport
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro S hS hnot
    have hzero : iwaniecCubicShiftedSubsetCoefficient r y S = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hS, hne⟩)
    simp [hzero]
  rw [hfilter]
  calc
    (∑ S ∈ iwaniecCubicShiftedErrorSupport r y Q,
        |iwaniecCubicShiftedSubsetCoefficient r y S|) =
      ∑ _S ∈ iwaniecCubicShiftedErrorSupport r y Q, (1 : Real) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hne := (Finset.mem_filter.mp hS).2
      unfold iwaniecCubicShiftedSubsetCoefficient at hne ⊢
      exact abs_iwaniecCubicLowerMoebius_eq_one_of_ne_zero hne
    _ = (iwaniecCubicShiftedErrorSupport r y Q).card := by simp

theorem iwaniecCubicShiftedErrorSupport_card_lt
    {r y : Nat} (hr : 0 < r) (Q : Finset Nat)
    {S : Finset Nat}
    (hS : S ∈ iwaniecCubicShiftedErrorSupport r y Q) :
    S.card < 2 * r := by
  have hdata := Finset.mem_filter.mp hS
  let reference := iwaniecReferencePrimePool Q.card
  let product := ∏ p ∈ reference, p
  have hprime := iwaniecReferencePrimePool_prime Q.card
  have hfactors :
      (UniqueFactorizationMonoid.normalizedFactors product).toFinset =
        reference := by
    simpa [product, reference] using
      product_normalizedFactors_toFinset reference hprime
  have hcoefficient := iwaniecCubicLowerMoebiusInt_subset_prod
    (n := product) (r := r) (y := y) S (by
      rw [hfactors]
      exact hdata.1)
  rw [Finset.prod_val] at hcoefficient
  have hcoeffIntProduct :
      iwaniecCubicLowerMoebiusInt r y (∏ p ∈ S, p) ≠ 0 := by
    intro hzero
    apply hdata.2
    simp [iwaniecCubicShiftedSubsetCoefficient,
      iwaniecCubicLowerMoebius, hzero]
  have hcoeffInt : iwaniecCubicLowerMoebiusInt r y (S.prod id) ≠ 0 := by
    simpa only [id_eq] using hcoeffIntProduct
  have hterm :
      iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
        (iwaniecDescendingFactors S) ≠ 0 := by
    intro hzero
    apply hcoeffInt
    rw [hcoefficient, hzero]
  have hlength := iwaniecLowerContinuationTerm_ne_zero_length_lt
    (selected := ([] : List Nat)) (extension := iwaniecDescendingFactors S)
    (by simp [hr]) hterm
  simpa [iwaniecDescendingFactors] using hlength

def iwaniecCubicShiftedErrorSupportLayer
    (r y : Nat) (Q : Finset Nat) (k : Nat) : Finset (Finset Nat) :=
  (iwaniecCubicShiftedErrorSupport r y Q).filter fun S => S.card = k

theorem iwaniecCubicShiftedErrorSupport_card_eq_sum_layers
    {r y : Nat} (hr : 0 < r) (Q : Finset Nat) :
    (iwaniecCubicShiftedErrorSupport r y Q).card =
      ∑ k ∈ Finset.range (2 * r),
        (iwaniecCubicShiftedErrorSupportLayer r y Q k).card := by
  have hmap :
      (iwaniecCubicShiftedErrorSupport r y Q : Set (Finset Nat)).MapsTo
        (fun S : Finset Nat => S.card) (Finset.range (2 * r)) := by
    intro S hS
    exact Finset.mem_range.mpr
      (iwaniecCubicShiftedErrorSupport_card_lt hr Q hS)
  simpa [iwaniecCubicShiftedErrorSupportLayer] using
    (Finset.card_eq_sum_card_fiberwise hmap)

theorem iwaniecCubicShiftedSubsetCoefficient_ne_zero_iff_continuation
    {r y : Nat} {reference S : Finset Nat}
    (hprime : ∀ p ∈ reference, Nat.Prime p)
    (hS : S ∈ reference.powerset) :
    iwaniecCubicShiftedSubsetCoefficient r y S ≠ 0 ↔
      iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
        (iwaniecDescendingFactors S) ≠ 0 := by
  let product := ∏ p ∈ reference, p
  have hfactors :
      (UniqueFactorizationMonoid.normalizedFactors product).toFinset =
        reference := by
    simpa [product] using
      product_normalizedFactors_toFinset reference hprime
  have hcoefficient := iwaniecCubicLowerMoebiusInt_subset_prod
    (n := product) (r := r) (y := y) S (by
      rw [hfactors]
      exact hS)
  rw [Finset.prod_val] at hcoefficient
  unfold iwaniecCubicShiftedSubsetCoefficient
    iwaniecCubicLowerMoebius
  rw [hcoefficient]
  exact Int.cast_ne_zero

def iwaniecCubicOrderedErrorSupportLayer
    (r y : Nat) (Q : Finset Nat) (k : Nat) : Finset (List Nat) :=
  (iwaniecOrderedFactorSublists
      (iwaniecReferencePrimePool Q.card)).filter fun ordered =>
    ordered.length = k ∧
      iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
        ordered ≠ 0

theorem iwaniecCubicOrderedErrorSupportLayer_eq_image
    (r y : Nat) (Q : Finset Nat) (k : Nat) :
    iwaniecCubicOrderedErrorSupportLayer r y Q k =
      (iwaniecCubicShiftedErrorSupportLayer r y Q k).image
        iwaniecDescendingFactors := by
  let reference := iwaniecReferencePrimePool Q.card
  have hprime := iwaniecReferencePrimePool_prime Q.card
  ext ordered
  constructor
  · intro hordered
    have hdata := Finset.mem_filter.mp hordered
    have hsublist := mem_iwaniecOrderedFactorSublists.mp hdata.1
    let S := ordered.toFinset
    have hSPowerset : S ∈ reference.powerset := by
      apply Finset.mem_powerset.mpr
      intro p hp
      have hpOrdered : p ∈ ordered := by simpa [S] using hp
      have hpReference : p ∈ iwaniecDescendingFactors reference :=
        hsublist.subset hpOrdered
      simpa [iwaniecDescendingFactors] using hpReference
    have hdescending : iwaniecDescendingFactors S = ordered :=
      iwaniecDescendingFactors_toFinset_of_orderedSublist hsublist
    have hcoefficient :
        iwaniecCubicShiftedSubsetCoefficient r y S ≠ 0 :=
      (iwaniecCubicShiftedSubsetCoefficient_ne_zero_iff_continuation
        hprime hSPowerset).mpr (by simpa [hdescending] using hdata.2.2)
    have hnodup : ordered.Nodup :=
      (Finset.sort_nodup reference
        (fun left right : Nat => right ≤ left)).sublist hsublist
    have hcard : S.card = k := by
      simpa [S, List.toFinset_card_of_nodup hnodup] using hdata.2.1
    apply Finset.mem_image.mpr
    refine ⟨S, ?_, hdescending⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨hSPowerset, hcoefficient⟩, hcard⟩
  · intro himage
    obtain ⟨S, hSLayer, rfl⟩ := Finset.mem_image.mp himage
    have hSData := Finset.mem_filter.mp hSLayer
    have hSupportData := Finset.mem_filter.mp hSData.1
    apply Finset.mem_filter.mpr
    constructor
    · rw [iwaniecOrderedFactorSublists_eq_image]
      exact Finset.mem_image.mpr
        ⟨S, hSupportData.1, rfl⟩
    · constructor
      · simpa [iwaniecDescendingFactors] using hSData.2
      · exact
          (iwaniecCubicShiftedSubsetCoefficient_ne_zero_iff_continuation
            hprime hSupportData.1).mp hSupportData.2

theorem iwaniecCubicOrderedErrorSupportLayer_card
    (r y : Nat) (Q : Finset Nat) (k : Nat) :
    (iwaniecCubicOrderedErrorSupportLayer r y Q k).card =
      (iwaniecCubicShiftedErrorSupportLayer r y Q k).card := by
  rw [iwaniecCubicOrderedErrorSupportLayer_eq_image]
  exact Finset.card_image_of_injective _
    iwaniecDescendingFactors_injective

theorem iwaniecCubicShiftedErrorMass_le_supportCard
    (r y : Nat) (Q : Finset Nat) :
    iwaniecCubicShiftedErrorMass r y Q ≤
      (iwaniecCubicShiftedErrorSupport r y Q).card := by
  exact (iwaniecCubicShiftedErrorMass_eq_supportCard r y Q).le

theorem iwaniecCubicShiftedErrorSupport_prod_injOn
    (r y : Nat) (Q : Finset Nat) :
    Set.InjOn (fun S : Finset Nat => S.prod id)
      (iwaniecCubicShiftedErrorSupport r y Q : Set (Finset Nat)) := by
  intro left hleft right hright heq
  have hleftSubset : left ⊆ iwaniecReferencePrimePool Q.card := by
    have hdata := Finset.mem_filter.mp hleft
    exact Finset.mem_powerset.mp hdata.1
  have hrightSubset : right ⊆ iwaniecReferencePrimePool Q.card := by
    have hdata := Finset.mem_filter.mp hright
    exact Finset.mem_powerset.mp hdata.1
  have hleftPrime : ∀ p ∈ left, Nat.Prime p := by
    intro p hp
    exact iwaniecReferencePrimePool_prime Q.card p (hleftSubset hp)
  have hrightPrime : ∀ p ∈ right, Nat.Prime p := by
    intro p hp
    exact iwaniecReferencePrimePool_prime Q.card p (hrightSubset hp)
  calc
    left = (left.prod id).primeFactors :=
      by
        have h := (Nat.primeFactors_prod hleftPrime).symm
        simpa using h
    _ = (right.prod id).primeFactors := congrArg Nat.primeFactors heq
    _ = right := by simpa using Nat.primeFactors_prod hrightPrime

/-- Exact reference-support injection.  This is the elementary carrier part
of Iwaniec 1978 Lemma 2(5); the paper's remaining analytic gain replaces the
right side `y` by `y / log^2 y`. -/
theorem iwaniecCubicShiftedErrorSupport_card_le_level
    {r y : Nat} (Q : Finset Nat) (hy : 1 < y)
    (hreferenceLt : ∀ p ∈ iwaniecReferencePrimePool Q.card, p < y) :
    (iwaniecCubicShiftedErrorSupport r y Q).card ≤ y := by
  let support := iwaniecCubicShiftedErrorSupport r y Q
  let productMap := fun S : Finset Nat => S.prod id
  have himageSubset : support.image productMap ⊆ Finset.range y := by
    intro product hproduct
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hproduct
    have hdata := Finset.mem_filter.mp hS
    have hSSubset := Finset.mem_powerset.mp hdata.1
    have hSPrime : ∀ p ∈ S, Nat.Prime p := by
      intro p hp
      exact iwaniecReferencePrimePool_prime Q.card p (hSSubset hp)
    have hfactorLt : ∀ p ∈ (S.prod id).primeFactors, p < y := by
      intro p hp
      have hpS : p ∈ S := by
        have hpf : (S.prod id).primeFactors = S := by
          simpa using Nat.primeFactors_prod hSPrime
        rw [hpf] at hp
        exact hp
      exact hreferenceLt p (hSSubset hpS)
    have hcoeff : iwaniecCubicLowerMoebius r y (S.prod id) ≠ 0 := by
      simpa [iwaniecCubicShiftedSubsetCoefficient] using hdata.2
    exact Finset.mem_range.mpr
      (iwaniecCubicLowerMoebius_ne_zero_imp_lt hy hfactorLt hcoeff)
  have hcardImage := Finset.card_le_card himageSubset
  have hinj : Set.InjOn productMap (support : Set (Finset Nat)) := by
    simpa [support, productMap] using
      iwaniecCubicShiftedErrorSupport_prod_injOn r y Q
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcardImage
  exact hcardImage

theorem iwaniecCubicShiftedErrorMass_le_level
    {r y : Nat} (Q : Finset Nat) (hy : 1 < y)
    (hreferenceLt : ∀ p ∈ iwaniecReferencePrimePool Q.card, p < y) :
    iwaniecCubicShiftedErrorMass r y Q ≤ y := by
  exact (iwaniecCubicShiftedErrorMass_le_supportCard r y Q).trans
    (by exact_mod_cast
      iwaniecCubicShiftedErrorSupport_card_le_level Q hy hreferenceLt)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicAdmissibleSupport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Literal admissibility predicate for one already-selected prefix followed
by one ordered extension.  This is equation (2.6)'s depth and even-position
cubic condition, with the original quantifier order retained. -/
def iwaniecAdmissibleExtension
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool) :
    List α → List α → Prop
  | _selected, [] => True
  | selected, factor :: tail =>
      selected.length + 1 < 2 * r ∧
        (Even selected.length ∨ evenRestriction selected factor) ∧
        iwaniecAdmissibleExtension r evenRestriction
          (selected ++ [factor]) tail

def iwaniecSelectionAllowedBool
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected : List α) (factor : α) : Bool :=
  decide (selected.length + 1 < 2 * r ∧
    (Even selected.length ∨ evenRestriction selected factor))

def iwaniecAdmissibleExtensionBool
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool) :
    List α → List α → Bool
  | _selected, [] => true
  | selected, factor :: tail =>
      iwaniecSelectionAllowedBool r evenRestriction selected factor &&
        iwaniecAdmissibleExtensionBool r evenRestriction
          (selected ++ [factor]) tail

theorem iwaniecAdmissibleExtensionBool_eq_true_iff
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected extension : List α) :
    iwaniecAdmissibleExtensionBool r evenRestriction selected extension = true ↔
      iwaniecAdmissibleExtension r evenRestriction selected extension := by
  induction extension generalizing selected with
  | nil => simp [iwaniecAdmissibleExtensionBool, iwaniecAdmissibleExtension]
  | cons factor tail ih =>
      rw [iwaniecAdmissibleExtensionBool, iwaniecAdmissibleExtension]
      simp only [Bool.and_eq_true]
      rw [show iwaniecSelectionAllowedBool r evenRestriction selected factor = true ↔
          selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected factor) by
        simp [iwaniecSelectionAllowedBool]]
      rw [ih]
      aesop

theorem iwaniecLowerContinuationTerm_ne_zero_iff_admissible
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected extension : List α) :
    iwaniecLowerContinuationTerm r evenRestriction selected extension ≠ 0 ↔
      iwaniecAdmissibleExtension r evenRestriction selected extension := by
  induction extension generalizing selected with
  | nil => simp [iwaniecLowerContinuationTerm, iwaniecAdmissibleExtension]
  | cons factor tail ih =>
      rw [iwaniecLowerContinuationTerm, iwaniecAdmissibleExtension]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [if_pos hselect]
        simp only [neg_ne_zero]
        rw [ih]
        constructor
        · intro htail
          exact ⟨hselect.1, hselect.2, htail⟩
        · intro hadmissible
          exact hadmissible.2.2
      · rw [if_neg hselect]
        simp only [ne_eq, not_true_eq_false]
        constructor
        · intro hfalse
          exact hfalse.elim
        · intro hadmissible
          exact (hselect ⟨hadmissible.1, hadmissible.2.1⟩).elim

theorem iwaniecLowerContinuationTerm_eq_negOnePow_of_admissible
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected extension : List α)
    (hadmissible : iwaniecAdmissibleExtension r evenRestriction
      selected extension) :
    iwaniecLowerContinuationTerm r evenRestriction selected extension =
      (-1 : Int) ^ extension.length := by
  induction extension generalizing selected with
  | nil => simp [iwaniecLowerContinuationTerm]
  | cons factor tail ih =>
      rw [iwaniecAdmissibleExtension] at hadmissible
      rw [iwaniecLowerContinuationTerm, if_pos ⟨hadmissible.1,
        hadmissible.2.1⟩, ih (selected ++ [factor]) hadmissible.2.2]
      simp [pow_succ]

theorem iwaniecAdmissibleExtension_length_lt
    {α : Type*} {r : Nat} {evenRestriction : List α → α → Bool}
    {selected extension : List α}
    (hselected : selected.length < 2 * r)
    (hadmissible : iwaniecAdmissibleExtension r evenRestriction
      selected extension) :
    selected.length + extension.length < 2 * r := by
  have hterm : iwaniecLowerContinuationTerm r evenRestriction
      selected extension ≠ 0 := by
    rw [iwaniecLowerContinuationTerm_eq_negOnePow_of_admissible
      r evenRestriction selected extension hadmissible]
    simp
  exact iwaniecLowerContinuationTerm_ne_zero_length_lt hselected hterm

def iwaniecCubicAdmissibleOrdered
    (r y : Nat) (ordered : List Nat) : Prop :=
  iwaniecAdmissibleExtension r (iwaniecCubicEvenRestriction y) [] ordered

theorem iwaniecCubicAdmissibleOrdered_iff_continuation
    (r y : Nat) (ordered : List Nat) :
    iwaniecCubicAdmissibleOrdered r y ordered ↔
      iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
        ordered ≠ 0 := by
  exact (iwaniecLowerContinuationTerm_ne_zero_iff_admissible
    r (iwaniecCubicEvenRestriction y) [] ordered).symm

noncomputable def iwaniecCubicPaperSupportLayer
    (r y : Nat) (Q : Finset Nat) (k : Nat) : Finset (List Nat) :=
  by
    classical
    exact (iwaniecOrderedFactorSublists
        (iwaniecReferencePrimePool Q.card)).filter fun ordered =>
      ordered.length = k ∧ iwaniecCubicAdmissibleOrdered r y ordered

theorem iwaniecCubicPaperSupportLayer_eq_orderedErrorLayer
    (r y : Nat) (Q : Finset Nat) (k : Nat) :
    iwaniecCubicPaperSupportLayer r y Q k =
      iwaniecCubicOrderedErrorSupportLayer r y Q k := by
  classical
  ext ordered
  simp only [iwaniecCubicPaperSupportLayer,
    iwaniecCubicOrderedErrorSupportLayer, Finset.mem_filter]
  rw [iwaniecCubicAdmissibleOrdered_iff_continuation]

theorem iwaniecCubicPaperSupportLayer_card
    (r y : Nat) (Q : Finset Nat) (k : Nat) :
    (iwaniecCubicPaperSupportLayer r y Q k).card =
      (iwaniecCubicShiftedErrorSupportLayer r y Q k).card := by
  rw [iwaniecCubicPaperSupportLayer_eq_orderedErrorLayer]
  exact iwaniecCubicOrderedErrorSupportLayer_card r y Q k

theorem iwaniecCubicShiftedErrorMass_eq_sum_paperSupportLayers
    {r y : Nat} (hr : 0 < r) (Q : Finset Nat) :
    iwaniecCubicShiftedErrorMass r y Q =
      ∑ k ∈ Finset.range (2 * r),
        (iwaniecCubicPaperSupportLayer r y Q k).card := by
  rw [iwaniecCubicShiftedErrorMass_eq_supportCard,
    iwaniecCubicShiftedErrorSupport_card_eq_sum_layers hr]
  norm_cast
  apply Finset.sum_congr rfl
  intro k _hk
  exact (iwaniecCubicPaperSupportLayer_card r y Q k).symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicPaperCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


noncomputable def iwaniecAdmissibleExtensionCount
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected tail : List α) (k : Nat) : Nat :=
  by
    classical
    exact ((tail.sublistsLen k).filter fun extension =>
      iwaniecAdmissibleExtensionBool r evenRestriction
        selected extension).length

@[simp]
theorem iwaniecAdmissibleExtensionCount_zero
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected tail : List α) :
    iwaniecAdmissibleExtensionCount r evenRestriction selected tail 0 = 1 := by
  classical
  simp [iwaniecAdmissibleExtensionCount, iwaniecAdmissibleExtensionBool, List.filter_cons]

theorem length_filter_map_cons_admissible
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected : List α) (factor : α) (values : List (List α)) :
    ((values.map (List.cons factor)).filter fun extension =>
        iwaniecAdmissibleExtensionBool r evenRestriction
          selected extension).length =
      if selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        (values.filter fun extension =>
          iwaniecAdmissibleExtensionBool r evenRestriction
            (selected ++ [factor]) extension).length
      else 0 := by
  classical
  induction values with
  | nil => simp
  | cons extension values ih =>
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · have hbool : iwaniecSelectionAllowedBool r evenRestriction
            selected factor = true := by
            simp [iwaniecSelectionAllowedBool, hselect]
        rw [List.map, List.filter, iwaniecAdmissibleExtensionBool, hbool,
          Bool.true_and, List.filter]
        rw [if_pos hselect] at ih ⊢
        cases hchild : iwaniecAdmissibleExtensionBool r evenRestriction
            (selected ++ [factor]) extension <;> simp [hchild, ih]
      · have hbool : iwaniecSelectionAllowedBool r evenRestriction
            selected factor = false := by
            simp [iwaniecSelectionAllowedBool, hselect]
        simp [iwaniecAdmissibleExtensionBool, hbool, hselect, ih]

/-- Exact skip/select recursion for the discrete support count.  This is the
finite combinatorial recursion underneath Iwaniec 1971 Theorem 5. -/
theorem iwaniecAdmissibleExtensionCount_succ_cons
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected : List α) (factor : α) (tail : List α) (k : Nat) :
    iwaniecAdmissibleExtensionCount r evenRestriction selected
        (factor :: tail) (k + 1) =
      iwaniecAdmissibleExtensionCount r evenRestriction selected tail (k + 1) +
        if selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected factor) then
          iwaniecAdmissibleExtensionCount r evenRestriction
            (selected ++ [factor]) tail k
        else 0 := by
  classical
  unfold iwaniecAdmissibleExtensionCount
  rw [List.sublistsLen_succ_cons, List.filter_append, List.length_append,
    length_filter_map_cons_admissible]

noncomputable def iwaniecAdmissibleExtensionLayer
    {α : Type*} [DecidableEq α]
    (r : Nat) (evenRestriction : List α → α → Bool)
    (selected tail : List α) (k : Nat) : Finset (List α) :=
  by
    classical
    exact (tail.sublistsLen k).toFinset.filter fun extension =>
      iwaniecAdmissibleExtension r evenRestriction selected extension

theorem iwaniecAdmissibleExtensionLayer_card
    {α : Type*} [DecidableEq α]
    (r : Nat) (evenRestriction : List α → α → Bool)
    (selected tail : List α) (k : Nat) (htail : tail.Nodup) :
    (iwaniecAdmissibleExtensionLayer r evenRestriction
      selected tail k).card =
      iwaniecAdmissibleExtensionCount r evenRestriction selected tail k := by
  classical
  unfold iwaniecAdmissibleExtensionLayer iwaniecAdmissibleExtensionCount
  have hsets :
      ((tail.sublistsLen k).toFinset.filter fun extension =>
          iwaniecAdmissibleExtension r evenRestriction selected extension) =
        ((tail.sublistsLen k).filter fun extension =>
          iwaniecAdmissibleExtensionBool r evenRestriction
            selected extension).toFinset := by
    ext extension
    simp [iwaniecAdmissibleExtensionBool_eq_true_iff]
  rw [hsets]
  exact List.toFinset_card_of_nodup
    ((List.nodup_sublistsLen k htail).filter _)

theorem iwaniecCubicPaperSupportLayer_eq_admissibleLayer
    (r y : Nat) (Q : Finset Nat) (k : Nat) :
    iwaniecCubicPaperSupportLayer r y Q k =
      iwaniecAdmissibleExtensionLayer r (iwaniecCubicEvenRestriction y) []
        (iwaniecDescendingFactors (iwaniecReferencePrimePool Q.card)) k := by
  classical
  ext ordered
  unfold iwaniecCubicPaperSupportLayer
  erw [Finset.mem_filter]
  simp only [
    iwaniecAdmissibleExtensionLayer, Finset.mem_filter,
    mem_iwaniecOrderedFactorSublists, List.mem_toFinset, List.mem_sublistsLen,
    iwaniecCubicAdmissibleOrdered]
  aesop

theorem iwaniecCubicPaperSupportLayer_card_eq_count
    (r y : Nat) (Q : Finset Nat) (k : Nat) :
    (iwaniecCubicPaperSupportLayer r y Q k).card =
      iwaniecAdmissibleExtensionCount r (iwaniecCubicEvenRestriction y) []
        (iwaniecDescendingFactors (iwaniecReferencePrimePool Q.card)) k := by
  rw [iwaniecCubicPaperSupportLayer_eq_admissibleLayer]
  apply iwaniecAdmissibleExtensionLayer_card
  exact Finset.sort_nodup _ _

theorem iwaniecCubicShiftedErrorMass_eq_sum_recursiveCounts
    {r y : Nat} (hr : 0 < r) (Q : Finset Nat) :
    iwaniecCubicShiftedErrorMass r y Q =
      ∑ k ∈ Finset.range (2 * r),
        iwaniecAdmissibleExtensionCount r (iwaniecCubicEvenRestriction y) []
          (iwaniecDescendingFactors (iwaniecReferencePrimePool Q.card)) k := by
  rw [iwaniecCubicShiftedErrorMass_eq_sum_paperSupportLayers hr]
  norm_cast
  apply Finset.sum_congr rfl
  intro k _hk
  exact iwaniecCubicPaperSupportLayer_card_eq_count r y Q k

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicPaperMass -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecWeightedContinuationTerm_eq_sign_prod_of_admissible
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected extension : List α)
    (hadmissible : iwaniecAdmissibleExtension r evenRestriction
      selected extension) :
    iwaniecWeightedContinuationTerm r evenRestriction factorWeight
        selected extension =
      (((-1 : Int) ^ extension.length : Int) : Real) *
        (extension.map factorWeight).prod := by
  induction extension generalizing selected with
  | nil => simp [iwaniecWeightedContinuationTerm]
  | cons factor tail ih =>
      rw [iwaniecAdmissibleExtension] at hadmissible
      rw [iwaniecWeightedContinuationTerm,
        if_pos ⟨hadmissible.1, hadmissible.2.1⟩,
        ih (selected ++ [factor]) hadmissible.2.2]
      simp only [List.length_cons, pow_succ, Int.cast_mul, Int.cast_neg,
        Int.cast_one, List.map_cons, List.prod_cons]
      ring

theorem iwaniecWeightedContinuationTerm_eq_zero_of_not_admissible
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected extension : List α)
    (hnot : ¬iwaniecAdmissibleExtension r evenRestriction selected extension) :
    iwaniecWeightedContinuationTerm r evenRestriction factorWeight
      selected extension = 0 := by
  induction extension generalizing selected with
  | nil => exact (hnot (by trivial)).elim
  | cons factor tail ih =>
      rw [iwaniecWeightedContinuationTerm]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [if_pos hselect]
        have htail : ¬iwaniecAdmissibleExtension r evenRestriction
            (selected ++ [factor]) tail := by
          intro hadmissible
          exact hnot ⟨hselect.1, hselect.2, hadmissible⟩
        rw [ih (selected ++ [factor]) htail]
        ring
      · rw [if_neg hselect]

theorem iwaniecWeightedContinuationTerm_eq_admissibleIte
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected extension : List α) :
    iwaniecWeightedContinuationTerm r evenRestriction factorWeight
        selected extension =
      if iwaniecAdmissibleExtensionBool r evenRestriction selected extension then
        (((-1 : Int) ^ extension.length : Int) : Real) *
          (extension.map factorWeight).prod
      else 0 := by
  by_cases hadmissible : iwaniecAdmissibleExtension r evenRestriction
      selected extension
  · have hbool := (iwaniecAdmissibleExtensionBool_eq_true_iff
      r evenRestriction selected extension).mpr hadmissible
    rw [if_pos hbool]
    exact iwaniecWeightedContinuationTerm_eq_sign_prod_of_admissible
      r evenRestriction factorWeight selected extension hadmissible
  · have hbool : iwaniecAdmissibleExtensionBool r evenRestriction
        selected extension = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      exact hadmissible ((iwaniecAdmissibleExtensionBool_eq_true_iff
        r evenRestriction selected extension).mp htrue)
    rw [if_neg (by simpa using hbool)]
    exact iwaniecWeightedContinuationTerm_eq_zero_of_not_admissible
      r evenRestriction factorWeight selected extension hadmissible

noncomputable def iwaniecAdmissibleExtensionMass
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) (k : Nat) : Real :=
  by
    classical
    exact ((tail.sublistsLen k).map fun extension =>
      if iwaniecAdmissibleExtensionBool r evenRestriction selected extension then
        (extension.map factorWeight).prod
      else 0).sum

@[simp]
theorem iwaniecAdmissibleExtensionMass_zero
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
      selected tail 0 = 1 := by
  classical
  simp [iwaniecAdmissibleExtensionMass,
    iwaniecAdmissibleExtensionBool]

theorem sum_map_cons_admissibleMass
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected : List α) (factor : α)
    (values : List (List α)) :
    ((values.map (List.cons factor)).map fun extension =>
        if iwaniecAdmissibleExtensionBool r evenRestriction selected extension then
          (extension.map factorWeight).prod
        else 0).sum =
      if selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        factorWeight factor *
          ((values.map fun extension =>
            if iwaniecAdmissibleExtensionBool r evenRestriction
                (selected ++ [factor]) extension then
              (extension.map factorWeight).prod
            else 0).sum)
      else 0 := by
  classical
  induction values with
  | nil => simp
  | cons extension values ih =>
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · have hbool : iwaniecSelectionAllowedBool r evenRestriction
            selected factor = true := by
          simp [iwaniecSelectionAllowedBool, hselect]
        rw [if_pos hselect] at ih
        rw [List.map_map] at ih
        rw [List.map, List.map, iwaniecAdmissibleExtensionBool, hbool,
          Bool.true_and]
        rw [if_pos hselect]
        cases hchild : iwaniecAdmissibleExtensionBool r evenRestriction
            (selected ++ [factor]) extension
        · simp only [hchild, Bool.false_eq_true, if_false,
            List.map_cons, List.prod_cons, List.sum_cons, zero_add]
          rw [List.map_map]
          exact ih
        · simp only [hchild, if_true, List.map_cons, List.prod_cons,
            List.sum_cons]
          rw [List.map_map]
          rw [ih]
          ring
      · have hbool : iwaniecSelectionAllowedBool r evenRestriction
            selected factor = false := by
          simp [iwaniecSelectionAllowedBool, hselect]
        rw [if_neg hselect] at ih
        rw [List.map_map] at ih
        simpa [iwaniecAdmissibleExtensionBool, hbool, hselect] using ih

/-- Exact reciprocal-mass skip/select recursion. -/
theorem iwaniecAdmissibleExtensionMass_succ_cons
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected : List α) (factor : α)
    (tail : List α) (k : Nat) :
    iwaniecAdmissibleExtensionMass r evenRestriction factorWeight selected
        (factor :: tail) (k + 1) =
      iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
          selected tail (k + 1) +
        if selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected factor) then
          factorWeight factor *
            iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
              (selected ++ [factor]) tail k
        else 0 := by
  classical
  unfold iwaniecAdmissibleExtensionMass
  rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append,
    sum_map_cons_admissibleMass]

theorem iwaniecAdmissibleExtensionMass_nonneg
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real)
    (hweight : ∀ factor, 0 ≤ factorWeight factor)
    (selected tail : List α) (k : Nat) :
    0 ≤ iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
      selected tail k := by
  classical
  unfold iwaniecAdmissibleExtensionMass
  apply List.sum_nonneg
  intro value hvalue
  simp only [List.mem_map] at hvalue
  obtain ⟨extension, _hextension, rfl⟩ := hvalue
  split
  · apply List.prod_nonneg
    intro weight hweightMem
    obtain ⟨factor, _hfactor, rfl⟩ := List.mem_map.mp hweightMem
    exact hweight factor
  · exact le_rfl

theorem iwaniecAdmissibleExtensionMass_eq_zero_of_depth
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) (k : Nat)
    (hselected : selected.length < 2 * r)
    (hdepth : 2 * r ≤ selected.length + k) :
    iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
      selected tail k = 0 := by
  classical
  unfold iwaniecAdmissibleExtensionMass
  apply List.sum_eq_zero
  intro value hvalue
  obtain ⟨extension, hExtension, rfl⟩ := List.mem_map.mp hvalue
  have hlength := List.length_of_sublistsLen hExtension
  have hnot : iwaniecAdmissibleExtensionBool r evenRestriction
      selected extension = false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    have hadmissible := (iwaniecAdmissibleExtensionBool_eq_true_iff
      r evenRestriction selected extension).mp htrue
    have hlt := iwaniecAdmissibleExtension_length_lt
      hselected hadmissible
    omega
  rw [if_neg (by simpa using hnot)]

theorem List.sum_map_flatMap_eq_sum_map_sum
    {α β γ : Type*} [AddCommMonoid γ]
    (outer : List α) (inner : α → List β) (weight : β → γ) :
    ((outer.flatMap inner).map weight).sum =
      (outer.map fun value => ((inner value).map weight).sum).sum := by
  induction outer with
  | nil => simp
  | cons value outer ih =>
      simp [List.flatMap, List.map_append, List.sum_append, ih,
        Function.comp_def]

theorem List.sum_map_mul_left_real
    {α : Type*} (values : List α) (fixedValue : Real)
    (weight : α → Real) :
    (values.map fun value => fixedValue * weight value).sum =
      fixedValue * (values.map weight).sum := by
  induction values with
  | nil => simp
  | cons value values ih => simp [ih, mul_add]

theorem List.range_map_sum_eq_finset_sum
    (n : Nat) (weight : Nat → Real) :
    ((List.range n).map weight).sum =
      ∑ k ∈ Finset.range n, weight k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      simp

theorem iwaniecWeightedContinuationLayer_eq_sign_mul_mass
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) (k : Nat) :
    ((tail.sublistsLen k).map fun extension =>
        iwaniecWeightedContinuationTerm r evenRestriction factorWeight
          selected extension).sum =
      (((-1 : Int) ^ k : Int) : Real) *
        iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
          selected tail k := by
  classical
  unfold iwaniecAdmissibleExtensionMass
  rw [← List.sum_map_mul_left_real]
  apply congrArg List.sum
  apply List.map_congr_left
  intro extension hExtension
  have hlength := List.length_of_sublistsLen hExtension
  rw [iwaniecWeightedContinuationTerm_eq_admissibleIte]
  split
  · rw [hlength]
  · ring

/-- The full weighted Iwaniec expansion is the alternating sum of the exact
paper masses at each tuple depth. -/
theorem iwaniecWeightedExpansionSum_eq_alternatingPaperMass
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    iwaniecWeightedExpansionSum r evenRestriction factorWeight selected tail =
      ∑ k ∈ Finset.range (tail.length + 1),
        (((-1 : Int) ^ k : Int) : Real) *
          iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
            selected tail k := by
  unfold iwaniecWeightedExpansionSum
  let weight := fun extension : List α =>
    iwaniecWeightedContinuationTerm r evenRestriction factorWeight
      selected extension
  calc
    (tail.sublists.map weight).sum =
        (tail.sublists'.map weight).sum :=
      (List.sublists_perm_sublists' tail).map weight |>.sum_eq
    _ = (((List.range (tail.length + 1)).flatMap fun k =>
          tail.sublistsLen k).map weight).sum :=
      ((List.range_bind_sublistsLen_perm tail).map weight).sum_eq.symm
    _ = ((List.range (tail.length + 1)).map fun k =>
          ((tail.sublistsLen k).map weight).sum).sum :=
      List.sum_map_flatMap_eq_sum_map_sum _ _ _
    _ = ((List.range (tail.length + 1)).map fun k =>
          (((-1 : Int) ^ k : Int) : Real) *
            iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
              selected tail k).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro k _hk
      exact iwaniecWeightedContinuationLayer_eq_sign_mul_mass
        r evenRestriction factorWeight selected tail k
    _ = _ := List.range_map_sum_eq_finset_sum _ _

theorem iwaniecCubicWeightedMainExpansion_eq_alternatingPaperMass
    (r y : Nat) (factors : Finset Nat) :
    iwaniecCubicWeightedMainExpansion r y factors =
      ∑ k ∈ Finset.range (factors.card + 1),
        (((-1 : Int) ^ k : Int) : Real) *
          iwaniecAdmissibleExtensionMass r (iwaniecCubicEvenRestriction y)
            iwaniecReciprocalFactorWeight []
            (iwaniecDescendingFactors factors) k := by
  unfold iwaniecCubicWeightedMainExpansion
  rw [iwaniecWeightedExpansionSum_eq_alternatingPaperMass]
  simp [iwaniecDescendingFactors]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicFirstPrimeRecursion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Disintegrate a nonempty admissible tuple by its first selected factor.
No factor, multiplicity, or remaining suffix is discarded. -/
theorem iwaniecAdmissibleExtensionCount_eq_sum_firstFactor
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected tail : List α) (k : Nat) :
    iwaniecAdmissibleExtensionCount r evenRestriction selected tail (k + 1) =
      ∑ i : Fin tail.length,
        if selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected tail[i]) then
          iwaniecAdmissibleExtensionCount r evenRestriction
            (selected ++ [tail[i]]) (tail.drop (i.val + 1)) k
        else 0 := by
  induction tail with
  | nil => simp [iwaniecAdmissibleExtensionCount]
  | cons factor tail ih =>
      rw [iwaniecAdmissibleExtensionCount_succ_cons, ih]
      simp only [List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, List.getElem_cons_zero, zero_add,
        List.drop_succ_cons, List.drop_zero, Fin.val_succ,
        List.getElem_cons_succ]
      exact Nat.add_comm _ _

/-- Reciprocal-mass version of the same first-prime recursion.  This is the
finite head-prime summation structure used in Iwaniec's Lemma 15. -/
theorem iwaniecAdmissibleExtensionMass_eq_sum_firstFactor
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) (k : Nat) :
    iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
      selected tail (k + 1) =
      ∑ i : Fin tail.length,
        if selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected tail[i]) then
          factorWeight tail[i] *
            iwaniecAdmissibleExtensionMass r evenRestriction factorWeight
              (selected ++ [tail[i]]) (tail.drop (i.val + 1)) k
        else 0 := by
  induction tail with
  | nil => simp [iwaniecAdmissibleExtensionMass]
  | cons factor tail ih =>
      rw [iwaniecAdmissibleExtensionMass_succ_cons, ih]
      simp only [List.length_cons, Fin.sum_univ_succ,
        Fin.val_zero, List.getElem_cons_zero, zero_add,
        List.drop_succ_cons, List.drop_zero, Fin.val_succ,
        List.getElem_cons_succ]
      exact add_comm _ _

/-- The cubic support layer, literally summed over its first reference prime.
The old selected prefix is retained in each child. -/
theorem iwaniecCubicPaperSupportLayer_card_eq_firstPrimeCount
    {r : Nat} (hr : 0 < r) (y : Nat) (Q : Finset Nat) (k : Nat) :
    let factors := iwaniecDescendingFactors (iwaniecReferencePrimePool Q.card)
    (iwaniecCubicPaperSupportLayer r y Q (k + 1)).card =
      ∑ i : Fin factors.length,
        iwaniecAdmissibleExtensionCount r (iwaniecCubicEvenRestriction y)
          [factors[i]] (factors.drop (i.val + 1)) k := by
  dsimp
  rw [iwaniecCubicPaperSupportLayer_card_eq_count,
    iwaniecAdmissibleExtensionCount_eq_sum_firstFactor]
  have hdepth : 1 < 2 * r := by omega
  simp [hdepth]

theorem iwaniecCubicPaperMass_eq_firstPrimeMass
    {r : Nat} (hr : 0 < r) (y : Nat) (factors : List Nat) (k : Nat) :
    iwaniecAdmissibleExtensionMass r (iwaniecCubicEvenRestriction y)
      iwaniecReciprocalFactorWeight [] factors (k + 1) =
      ∑ i : Fin factors.length,
        (factors[i] : Real)⁻¹ *
          iwaniecAdmissibleExtensionMass r (iwaniecCubicEvenRestriction y)
            iwaniecReciprocalFactorWeight [factors[i]]
              (factors.drop (i.val + 1)) k := by
  rw [iwaniecAdmissibleExtensionMass_eq_sum_firstFactor]
  have hdepth : 1 < 2 * r := by omega
  simp [hdepth, iwaniecReciprocalFactorWeight]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicRealLevelTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Literal real-valued level recursion `y_(i+1)=y_i/p_(i+1)` from page 6.
The offset records whether the next cubic constraint is active. -/
def iwaniecCubicRealAdmissible : Nat → Real → List Nat → Prop
  | _offset, _level, [] => True
  | offset, level, p :: tail =>
      (Even offset ∨ (p : Real) ^ 3 < level) ∧
        iwaniecCubicRealAdmissible (offset + 1) (level / p) tail

theorem iwaniecCubicRestriction_iff_realLevel
    (y p : Nat) (selected : List Nat) (hprod : 0 < selected.prod) :
    iwaniecCubicEvenRestriction y selected p = true ↔
      (p : Real) ^ 3 < (y : Real) / selected.prod := by
  simp only [iwaniecCubicEvenRestriction, decide_eq_true_eq]
  rw [lt_div_iff₀ (by exact_mod_cast hprod : (0 : Real) < selected.prod)]
  norm_cast

theorem iwaniecCubicRealLevel_append_singleton
    (y : Real) (selected : List Nat) (p : Nat) :
    (y / (selected.prod : Real)) / (p : Real) =
      y / ((selected ++ [p]).prod : Real) := by
  simp [List.prod_append, Nat.cast_mul, div_div]

/-- Exact transport from the existing natural polynomial carrier to the
paper's real levels.  The rank bound is exposed, not absorbed into the
analytic predicate; all selected factors must be positive. -/
theorem iwaniecAdmissibleExtension_iff_realLevel
    (r y : Nat) (selected extension : List Nat)
    (hselected : selected.length < 2 * r)
    (hprod : 0 < selected.prod)
    (hpositive : ∀ p ∈ extension, 0 < p) :
    iwaniecAdmissibleExtension r (iwaniecCubicEvenRestriction y)
        selected extension ↔
      selected.length + extension.length < 2 * r ∧
        iwaniecCubicRealAdmissible selected.length
          ((y : Real) / selected.prod) extension := by
  induction extension generalizing selected with
  | nil => simp [iwaniecAdmissibleExtension, iwaniecCubicRealAdmissible, hselected]
  | cons p tail ih =>
      have hp : 0 < p := hpositive p (by simp)
      have htail : ∀ q ∈ tail, 0 < q := fun q hq => hpositive q (by simp [hq])
      have hchildProd : 0 < (selected ++ [p]).prod := by
        simpa using Nat.mul_pos hprod hp
      have hlength : (selected ++ [p]).length = selected.length + 1 := by simp
      have hscale := iwaniecCubicRealLevel_append_singleton (y : Real) selected p
      have hcondition :
          (Even selected.length ∨ iwaniecCubicEvenRestriction y selected p) ↔
          (Even selected.length ∨ (p : Real) ^ 3 < (y : Real) / selected.prod) := by
        rw [iwaniecCubicRestriction_iff_realLevel y p selected hprod]
      constructor
      · intro h
        obtain ⟨hdepth, hallow, hchild⟩ := h
        obtain ⟨hfull, hreal⟩ := (ih (selected ++ [p])
          (by simpa only [hlength] using hdepth) hchildProd htail).1 hchild
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons, hlength] at hfull ⊢
          omega
        · refine ⟨hcondition.1 hallow, ?_⟩
          rw [hscale]
          simpa only [hlength] using hreal
      · rintro ⟨hfull, hreal⟩
        have hdepth : (selected ++ [p]).length < 2 * r := by
          simp only [List.length_cons] at hfull
          rw [hlength]
          omega
        refine ⟨by simpa only [hlength] using hdepth, hcondition.2 hreal.1, ?_⟩
        apply (ih (selected ++ [p]) hdepth hchildProd htail).2
        constructor
        · simp only [List.length_cons] at hfull
          rw [hlength]
          omega
        · rw [hlength, ← hscale]
          exact hreal.2

theorem iwaniecCubicAdmissibleOrdered_iff_realLevel
    {r : Nat} (hr : 0 < r) (y : Nat) (ordered : List Nat)
    (hpositive : ∀ p ∈ ordered, 0 < p) :
    iwaniecCubicAdmissibleOrdered r y ordered ↔
      ordered.length < 2 * r ∧ iwaniecCubicRealAdmissible 0 y ordered := by
  simpa [iwaniecCubicAdmissibleOrdered] using
    iwaniecAdmissibleExtension_iff_realLevel r y [] ordered
      (by simp; omega) (by simp) hpositive

/-- Removing the first reference prime changes the level to the exact real
quotient and flips the constrained parity.  There is no rounded quotient. -/
theorem iwaniecCubicAdmissibleOrdered_cons_iff_realLevel
    {r : Nat} (hr : 0 < r) (y p : Nat) (tail : List Nat)
    (hp : 0 < p) (hpositive : ∀ q ∈ tail, 0 < q) :
    iwaniecCubicAdmissibleOrdered r y (p :: tail) ↔
      tail.length + 1 < 2 * r ∧
        iwaniecCubicRealAdmissible 1 ((y : Real) / p) tail := by
  rw [iwaniecCubicAdmissibleOrdered_iff_realLevel hr y (p :: tail)]
  · simp [iwaniecCubicRealAdmissible]
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hpositive q hq

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicRealCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


open scoped Classical

def iwaniecCubicRealCount (offset : Nat) (level : Real)
    (factors : List Nat) (k : Nat) : Nat := by
  classical
  exact ((factors.sublistsLen k).filter fun extension =>
    decide (iwaniecCubicRealAdmissible offset level extension)).length

@[simp]
theorem iwaniecCubicRealCount_zero (offset : Nat) (level : Real)
    (factors : List Nat) :
    iwaniecCubicRealCount offset level factors 0 = 1 := by
  have h : iwaniecCubicRealAdmissible offset level [] := by trivial
  simp only [iwaniecCubicRealCount, List.sublistsLen_zero, List.filter_cons, decide_eq_true h,
    ite_true, List.filter_nil, List.length_cons, List.length_nil]

theorem iwaniecAdmissibleExtensionCount_eq_realCount
    (r y : Nat) (selected factors : List Nat) (k : Nat)
    (hdepth : selected.length + k < 2 * r)
    (hprod : 0 < selected.prod)
    (hpositive : ∀ p ∈ factors, 0 < p) :
    iwaniecAdmissibleExtensionCount r (iwaniecCubicEvenRestriction y)
        selected factors k =
      iwaniecCubicRealCount selected.length ((y : Real) / selected.prod) factors k := by
  classical
  unfold iwaniecAdmissibleExtensionCount iwaniecCubicRealCount
  apply congrArg List.length
  apply List.filter_congr
  intro extension hextension
  have hdata := List.mem_sublistsLen.mp hextension
  have hpos : ∀ p ∈ extension, 0 < p := fun p hp =>
    hpositive p (hdata.1.subset hp)
  apply Bool.eq_iff_iff.mpr
  rw [iwaniecAdmissibleExtensionBool_eq_true_iff, decide_eq_true_eq,
    iwaniecAdmissibleExtension_iff_realLevel r y selected extension
      (by omega) hprod hpos]
  simp only [hdata.2, hdepth, true_and]

theorem iwaniecCubicRealCount_cons_map
    (offset : Nat) (level : Real) (p : Nat) (values : List (List Nat)) :
    ((values.map (List.cons p)).filter fun extension =>
        decide (iwaniecCubicRealAdmissible offset level extension)).length =
      if Even offset ∨ (p : Real) ^ 3 < level then
        (values.filter fun extension =>
          decide (iwaniecCubicRealAdmissible (offset + 1) (level / p) extension)).length
      else 0 := by
  classical
  induction values with
  | nil => simp
  | cons extension values ih =>
      by_cases hallow : Even offset ∨ (p : Real) ^ 3 < level
      · cases hchild : decide (iwaniecCubicRealAdmissible
          (offset + 1) (level / p) extension) <;>
          simp [List.filter_cons, iwaniecCubicRealAdmissible, hallow, hchild] at ih ⊢ <;>
          omega
      · simp [iwaniecCubicRealAdmissible, hallow, ih]

theorem iwaniecCubicRealCount_succ_cons
    (offset : Nat) (level : Real) (p : Nat) (factors : List Nat) (k : Nat) :
    iwaniecCubicRealCount offset level (p :: factors) (k + 1) =
      iwaniecCubicRealCount offset level factors (k + 1) +
        if Even offset ∨ (p : Real) ^ 3 < level then
          iwaniecCubicRealCount (offset + 1) (level / p) factors k
        else 0 := by
  classical
  unfold iwaniecCubicRealCount
  rw [List.sublistsLen_succ_cons, List.filter_append, List.length_append,
    iwaniecCubicRealCount_cons_map]

/-- The finite, exact `y/p` recursion; unlike a scale adapter, it is an
identity between the actual filtered sublist counts. -/
theorem iwaniecCubicRealCount_eq_sum_firstPrime
    (offset : Nat) (level : Real) (factors : List Nat) (k : Nat) :
    iwaniecCubicRealCount offset level factors (k + 1) =
      ∑ i : Fin factors.length,
        if Even offset ∨ (factors[i] : Real) ^ 3 < level then
          iwaniecCubicRealCount (offset + 1) (level / factors[i])
            (factors.drop (i.val + 1)) k
        else 0 := by
  classical
  induction factors with
  | nil => simp [iwaniecCubicRealCount]
  | cons p factors ih =>
      rw [iwaniecCubicRealCount_succ_cons, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
        List.drop_succ_cons, List.drop_zero, Fin.val_succ]
      exact add_comm _ _

theorem iwaniecCubicRealAdmissible_add_two
    (offset : Nat) (level : Real) (ordered : List Nat) :
    iwaniecCubicRealAdmissible (offset + 2) level ordered ↔
      iwaniecCubicRealAdmissible offset level ordered := by
  induction ordered generalizing offset level with
  | nil => simp [iwaniecCubicRealAdmissible]
  | cons p tail ih =>
      have heven : Even (offset + 2) ↔ Even offset := by
        simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
        omega
      simp only [iwaniecCubicRealAdmissible, heven]
      have hoff : offset + 2 + 1 = (offset + 1) + 2 := by omega
      rw [hoff, ih]

theorem iwaniecCubicRealCount_add_two
    (offset : Nat) (level : Real) (factors : List Nat) (k : Nat) :
    iwaniecCubicRealCount (offset + 2) level factors k =
      iwaniecCubicRealCount offset level factors k := by
  classical
  simp only [iwaniecCubicRealCount, iwaniecCubicRealAdmissible_add_two]

/-- Consume the exact real-level transport into the original support mass.
The positive factors and the rank bound are discharged here, not supplied
as new hypotheses to the final sieve. -/
theorem iwaniecCubicShiftedErrorMass_eq_realCounts
    {r y : Nat} (hr : 0 < r) (Q : Finset Nat) :
    iwaniecCubicShiftedErrorMass r y Q =
      ∑ k ∈ Finset.range (2 * r),
        (iwaniecCubicRealCount 0 y
          (iwaniecDescendingFactors (iwaniecReferencePrimePool Q.card)) k : Real) := by
  rw [iwaniecCubicShiftedErrorMass_eq_sum_recursiveCounts hr]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  have hdepth : ([] : List Nat).length + k < 2 * r := by
    simpa using Finset.mem_range.mp hk
  have hpositive : ∀ p ∈ iwaniecDescendingFactors
      (iwaniecReferencePrimePool Q.card), 0 < p := by
    intro p hp
    apply (iwaniecReferencePrimePool_prime Q.card p ?_).pos
    simpa [iwaniecDescendingFactors] using hp
  have hcount := iwaniecAdmissibleExtensionCount_eq_realCount r y []
    (iwaniecDescendingFactors (iwaniecReferencePrimePool Q.card)) k
    hdepth (by simp) hpositive
  simpa using congrArg (fun n : Nat => (n : Real)) hcount

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicRealTotalCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecCubicRealTotalCount (offset : Nat) (level : Real)
    (factors : List Nat) (depth : Nat) : Nat :=
  ∑ k ∈ Finset.range (depth + 1), iwaniecCubicRealCount offset level factors k

@[simp]
theorem iwaniecCubicRealTotalCount_zero
    (offset : Nat) (level : Real) (factors : List Nat) :
    iwaniecCubicRealTotalCount offset level factors 0 = 1 := by
  simp [iwaniecCubicRealTotalCount]

theorem iwaniecCubicRealTotalCount_add_two
    (offset : Nat) (level : Real) (factors : List Nat) (depth : Nat) :
    iwaniecCubicRealTotalCount (offset + 2) level factors depth =
      iwaniecCubicRealTotalCount offset level factors depth := by
  simp only [iwaniecCubicRealTotalCount, iwaniecCubicRealCount_add_two]

/-- Exact finite support recursion.  The `1` is the empty tuple and remains
present in both parity cases. -/
theorem iwaniecCubicRealTotalCount_succ
    (offset : Nat) (level : Real) (factors : List Nat) (depth : Nat) :
    iwaniecCubicRealTotalCount offset level factors (depth + 1) =
      1 + ∑ i : Fin factors.length,
        if Even offset ∨ (factors[i] : Real) ^ 3 < level then
          iwaniecCubicRealTotalCount (offset + 1) (level / factors[i])
            (factors.drop (i.val + 1)) depth
        else 0 := by
  classical
  unfold iwaniecCubicRealTotalCount
  rw [Finset.sum_range_succ', iwaniecCubicRealCount_zero]
  simp_rw [iwaniecCubicRealCount_eq_sum_firstPrime]
  rw [Finset.sum_comm, add_comm]
  apply congrArg (fun n : Nat => 1 + n)
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hallow : Even offset ∨ (factors[i] : Real) ^ 3 < level
  · simp only [if_pos hallow]
  · simp only [if_neg hallow, Finset.sum_const_zero]

theorem iwaniecCubicRealTotalCount_unrestricted_first
    (level : Real) (factors : List Nat) (depth : Nat) :
    iwaniecCubicRealTotalCount 0 level factors (depth + 1) =
      1 + ∑ i : Fin factors.length,
        iwaniecCubicRealTotalCount 1 (level / factors[i])
          (factors.drop (i.val + 1)) depth := by
  rw [iwaniecCubicRealTotalCount_succ]
  simp

theorem iwaniecCubicRealTotalCount_constrained_first
    (level : Real) (factors : List Nat) (depth : Nat) :
    iwaniecCubicRealTotalCount 1 level factors (depth + 1) =
      1 + ∑ i : Fin factors.length,
        if (factors[i] : Real) ^ 3 < level then
          iwaniecCubicRealTotalCount 0 (level / factors[i])
            (factors.drop (i.val + 1)) depth
        else 0 := by
  rw [iwaniecCubicRealTotalCount_succ]
  have hoff : 1 + 1 = 0 + 2 := rfl
  simp only [hoff, iwaniecCubicRealTotalCount_add_two]
  simp

@[simp]
theorem iwaniecCubicRealTotalCount_nil
    (offset : Nat) (level : Real) (depth : Nat) :
    iwaniecCubicRealTotalCount offset level [] depth = 1 := by
  cases depth with
  | zero => simp
  | succ depth => rw [iwaniecCubicRealTotalCount_succ]; simp

/-- The original error mass is now a single finite total-count object, and
not merely related by a majorant. -/
theorem iwaniecCubicShiftedErrorMass_eq_realTotalCount
    {r y : Nat} (hr : 0 < r) (Q : Finset Nat) :
    iwaniecCubicShiftedErrorMass r y Q =
      (iwaniecCubicRealTotalCount 0 y
        (iwaniecDescendingFactors (iwaniecReferencePrimePool Q.card))
        (2 * r - 1) : Real) := by
  rw [iwaniecCubicShiftedErrorMass_eq_realCounts hr]
  unfold iwaniecCubicRealTotalCount
  have hdepth : 2 * r - 1 + 1 = 2 * r := by omega
  rw [hdepth]
  simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicRealProductBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Product cutoff in the two real-level phases.  The unrestricted phase
needs the literal initial cutoff `p < y`; the cubic-first phase supplies its
own slack.  This discharges the `d < y` condition in the paper's counts. -/
theorem iwaniecCubicRealAdmissible_product_bounds
    (ordered : List Nat) (hpositive : ∀ p ∈ ordered, 0 < p)
    (hordered : ordered.Pairwise fun p q => q ≤ p)
    (level : Real) (hlevel : 1 < level) :
    (iwaniecCubicRealAdmissible 0 level ordered →
      (∀ p ∈ ordered, (p : Real) < level) → (ordered.prod : Real) < level) ∧
    (iwaniecCubicRealAdmissible 1 level ordered → (ordered.prod : Real) < level) := by
  induction ordered generalizing level with
  | nil => simp [hlevel]
  | cons p tail ih =>
      have hp : 0 < p := hpositive p (by simp)
      have hpReal : (0 : Real) < p := by exact_mod_cast hp
      have hpOne : (1 : Real) ≤ p := by exact_mod_cast hp
      have htailPos : ∀ q ∈ tail, 0 < q := fun q hq => hpositive q (by simp [hq])
      have htailOrdered := (List.pairwise_cons.mp hordered).2
      have htailBound := (List.pairwise_cons.mp hordered).1
      constructor
      · intro hreal hbound
        have hpLt : (p : Real) < level := hbound p (by simp)
        have hchildLevel : 1 < level / p := by
          rw [lt_div_iff₀ hpReal, one_mul]
          exact hpLt
        have hchild : iwaniecCubicRealAdmissible 1 (level / p) tail := hreal.2
        have hprod := (ih htailPos htailOrdered (level / p) hchildLevel).2 hchild
        have hmul := (lt_div_iff₀ hpReal).1 hprod
        simpa [List.prod_cons, Nat.cast_mul, mul_comm] using hmul
      · intro hreal
        have hcubic : (p : Real) ^ 3 < level := by
          simpa [iwaniecCubicRealAdmissible] using hreal.1
        have hpSquare : (p : Real) ^ 2 ≤ (p : Real) ^ 3 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hpOne) (sq_nonneg (p : Real))]
        have hpSqLower : (p : Real) ≤ (p : Real) ^ 2 := by nlinarith
        have hpLt : (p : Real) < level := hpSqLower.trans_lt (hpSquare.trans_lt hcubic)
        have hchildLevel : 1 < level / p := by
          rw [lt_div_iff₀ hpReal, one_mul]
          exact hpLt
        have hpChild : (p : Real) < level / p := by
          rw [lt_div_iff₀ hpReal]
          nlinarith [hpSquare.trans_lt hcubic]
        have hchild : iwaniecCubicRealAdmissible 0 (level / p) tail := by
          exact (iwaniecCubicRealAdmissible_add_two 0 (level / p) tail).1 hreal.2
        have hprod := (ih htailPos htailOrdered (level / p) hchildLevel).1 hchild
          (fun q hq => (show (q : Real) ≤ p by
            exact_mod_cast htailBound q hq).trans_lt hpChild)
        have hmul := (lt_div_iff₀ hpReal).1 hprod
        simpa [List.prod_cons, Nat.cast_mul, mul_comm] using hmul

def iwaniecCubicRealProductCount (offset : Nat) (level : Real)
    (factors : List Nat) (k : Nat) : Nat := by
  classical
  exact ((factors.sublistsLen k).filter fun extension =>
    decide (iwaniecCubicRealAdmissible offset level extension ∧
      (extension.prod : Real) < level)).length

theorem iwaniecCubicRealProductCount_eq_of_cutoff
    (level : Real) (factors : List Nat) (k : Nat) (hlevel : 1 < level)
    (hpositive : ∀ p ∈ factors, 0 < p)
    (hordered : factors.Pairwise fun p q => q ≤ p)
    (hcutoff : ∀ p ∈ factors, (p : Real) < level) :
    iwaniecCubicRealProductCount 0 level factors k =
      iwaniecCubicRealCount 0 level factors k := by
  classical
  unfold iwaniecCubicRealProductCount iwaniecCubicRealCount
  apply congrArg List.length
  apply List.filter_congr
  intro extension hext
  have hsub := (List.mem_sublistsLen.mp hext).1
  have hpos := fun p hp => hpositive p (hsub.subset hp)
  have hord := hordered.sublist hsub
  have hbound := fun p hp => hcutoff p (hsub.subset hp)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨And.left, fun h => ⟨h,
    (iwaniecCubicRealAdmissible_product_bounds extension hpos hord level hlevel).1 h hbound⟩⟩

theorem iwaniecCubicRealProductCount_eq_cubicFirst
    (level : Real) (factors : List Nat) (k : Nat) (hlevel : 1 < level)
    (hpositive : ∀ p ∈ factors, 0 < p)
    (hordered : factors.Pairwise fun p q => q ≤ p) :
    iwaniecCubicRealProductCount 1 level factors k =
      iwaniecCubicRealCount 1 level factors k := by
  classical
  unfold iwaniecCubicRealProductCount iwaniecCubicRealCount
  apply congrArg List.length
  apply List.filter_congr
  intro extension hext
  have hsub := (List.mem_sublistsLen.mp hext).1
  have hpos := fun p hp => hpositive p (hsub.subset hp)
  have hord := hordered.sublist hsub
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨And.left, fun h => ⟨h,
    (iwaniecCubicRealAdmissible_product_bounds extension hpos hord level hlevel).2 h⟩⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperSupportCount -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Strict real prime cutoff from the paper.  The ceiling is only an
enumeration bound; the predicate retains the original strict endpoint. -/
def iwaniecStrictPrimePool (z : Real) : Finset Nat :=
  (Nat.primesLE ⌈z⌉₊).filter (fun p => (p : Real) < z)

@[simp]
theorem mem_iwaniecStrictPrimePool {p : Nat} {z : Real} :
    p ∈ iwaniecStrictPrimePool z ↔ p.Prime ∧ (p : Real) < z := by
  simp only [iwaniecStrictPrimePool, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpBound, hpPrime⟩, hpLt⟩
    exact ⟨hpPrime, hpLt⟩
  · rintro ⟨hpPrime, hpLt⟩
    exact ⟨⟨by exact_mod_cast hpLt.le.trans (Nat.le_ceil z), hpPrime⟩, hpLt⟩

theorem iwaniecStrictPrimePool_eq_empty {z : Real} (hz : z ≤ 2) :
    iwaniecStrictPrimePool z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hprime, hlt⟩ := mem_iwaniecStrictPrimePool.mp hp
  have hpTwo : (2 : Real) ≤ p := by exact_mod_cast hprime.two_le
  linarith

theorem iwaniecStrictPrimePool_nat_add_one (N : Nat) :
    iwaniecStrictPrimePool ((N : Real) + 1) = Nat.primesLE N := by
  ext p
  rw [mem_iwaniecStrictPrimePool, Nat.mem_primesLE]
  have hbound : (p : Real) < (N : Real) + 1 ↔ p ≤ N := by
    rw [← Nat.lt_succ_iff]
    norm_cast
  rw [hbound, and_comm]

/-- The tuple form of the paper's `A_(r,y)`, before substituting `z=y^(1/s)`.
It includes the empty tuple, the strict prime cutoff, and `d < y`. -/
def iwaniecPaperSupportCount (rank : Nat) (level z : Real) : Nat :=
  ∑ k ∈ Finset.range (rank + 1),
    iwaniecCubicRealProductCount (if Even rank then 1 else 0) level
      (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) k

def iwaniecPaperA (rank : Nat) (level s : Real) : Nat :=
  iwaniecPaperSupportCount rank level (Real.exp (Real.log level / s))

theorem iwaniecPaperSupportCount_eq_realTotalCount
    (rank : Nat) {level z : Real} (hlevel : 1 < level) (hz : z ≤ level) :
    iwaniecPaperSupportCount rank level z =
      iwaniecCubicRealTotalCount (if Even rank then 1 else 0) level
        (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) rank := by
  have hpositive : ∀ p ∈ iwaniecDescendingFactors (iwaniecStrictPrimePool z), 0 < p := by
    apply iwaniecDescendingFactors_positive
    intro p hp
    exact (mem_iwaniecStrictPrimePool.mp hp).1
  have hordered : (iwaniecDescendingFactors (iwaniecStrictPrimePool z)).Pairwise
      (fun p q => q ≤ p) := Finset.pairwise_sort _ _
  unfold iwaniecPaperSupportCount iwaniecCubicRealTotalCount
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hrank : Even rank
  · simp only [if_pos hrank]
    exact iwaniecCubicRealProductCount_eq_cubicFirst _ _ k hlevel hpositive hordered
  · simp only [if_neg hrank]
    apply iwaniecCubicRealProductCount_eq_of_cutoff _ _ k hlevel hpositive hordered
    intro p hp
    have hpool : p ∈ iwaniecStrictPrimePool z := by
      simpa [iwaniecDescendingFactors] using hp
    exact (mem_iwaniecStrictPrimePool.mp hpool).2.trans_le hz

theorem iwaniecCubicRealProductCount_nil_zero
    (offset : Nat) {level : Real} (hlevel : 1 < level) :
    iwaniecCubicRealProductCount offset level [] 0 = 1 := by
  simp [iwaniecCubicRealProductCount, iwaniecCubicRealAdmissible, hlevel]

theorem iwaniecCubicRealProductCount_nil_succ
    (offset : Nat) (level : Real) (k : Nat) :
    iwaniecCubicRealProductCount offset level [] (k + 1) = 0 := by
  simp [iwaniecCubicRealProductCount]

theorem iwaniecPaperSupportCount_eq_one_of_no_primes
    (rank : Nat) {level z : Real} (hlevel : 1 < level)
    (hpool : iwaniecStrictPrimePool z = ∅) :
    iwaniecPaperSupportCount rank level z = 1 := by
  unfold iwaniecPaperSupportCount
  rw [hpool]
  simp only [iwaniecDescendingFactors, Finset.sort_empty]
  rw [Finset.sum_range_succ']
  simp [iwaniecCubicRealProductCount_nil_succ,
    iwaniecCubicRealProductCount_nil_zero _ hlevel]

theorem iwaniecStrictPrimePool_cuberoot_two :
    iwaniecStrictPrimePool (Real.exp (Real.log 2 / 3)) = ∅ := by
  apply iwaniecStrictPrimePool_eq_empty
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.exp (Real.log 2 / 3) < Real.exp (Real.log 2) := by
    apply Real.exp_lt_exp.mpr
    linarith
  rw [Real.exp_log (by norm_num : (0 : Real) < 2)] at hlt
  exact hlt.le

/-- Empty-tuple audit of the second display in Lemma 17.  With `y=2,s=3`,
the prime sum is empty but `A_(2,y)` is one.  Hence a recurrence omitting
the empty-tuple term cannot be consumed literally. -/
theorem iwaniecPaperA_two_two_three_ne_head_sum_without_unit :
    iwaniecPaperA 2 2 3 ≠
      ∑ p ∈ iwaniecStrictPrimePool (Real.exp (Real.log 2 / 3)),
        iwaniecPaperSupportCount 1 (2 / (p : Real)) p := by
  have hA : iwaniecPaperA 2 2 3 = 1 :=
    iwaniecPaperSupportCount_eq_one_of_no_primes 2 (by norm_num)
      iwaniecStrictPrimePool_cuberoot_two
  rw [hA, iwaniecStrictPrimePool_cuberoot_two]
  simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecWeightedTreeDefect -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Euler-product deficit of the finite Iwaniec weighted tree. -/
def iwaniecWeightedTreeDefect
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) : Real :=
  iwaniecListEulerProduct factorWeight tail -
    iwaniecWeightedLowerTreeSum r evenRestriction factorWeight selected tail

@[simp]
theorem iwaniecWeightedTreeDefect_nil
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected : List α) :
    iwaniecWeightedTreeDefect r evenRestriction factorWeight selected [] = 0 := by
  simp [iwaniecWeightedTreeDefect, iwaniecListEulerProduct,
    iwaniecWeightedLowerTreeSum]

theorem iwaniecListEulerProduct_cons
    {α : Type*} (factorWeight : α → Real) (factor : α)
    (tail : List α) :
    iwaniecListEulerProduct factorWeight (factor :: tail) =
      (1 - factorWeight factor) *
        iwaniecListEulerProduct factorWeight tail := by
  simp [iwaniecListEulerProduct]

/-- Allowed selections transport the deficit with the same alternating
recursion as Iwaniec's `S/T` identities. -/
theorem iwaniecWeightedTreeDefect_cons_of_select
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected : List α) (factor : α)
    (tail : List α)
    (hselect : selected.length + 1 < 2 * r ∧
      (Even selected.length ∨ evenRestriction selected factor)) :
    iwaniecWeightedTreeDefect r evenRestriction factorWeight selected
        (factor :: tail) =
      iwaniecWeightedTreeDefect r evenRestriction factorWeight selected tail -
        factorWeight factor *
          iwaniecWeightedTreeDefect r evenRestriction factorWeight
            (selected ++ [factor]) tail := by
  rw [iwaniecWeightedTreeDefect, iwaniecListEulerProduct_cons,
    iwaniecWeightedLowerTreeSum, if_pos hselect]
  unfold iwaniecWeightedTreeDefect
  ring

/-- A stopped selection contributes its full omitted Euler branch.  This one
identity simultaneously records cubic stops and the terminal `2r` cut. -/
theorem iwaniecWeightedTreeDefect_cons_of_not_select
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected : List α) (factor : α)
    (tail : List α)
    (hselect : ¬(selected.length + 1 < 2 * r ∧
      (Even selected.length ∨ evenRestriction selected factor))) :
    iwaniecWeightedTreeDefect r evenRestriction factorWeight selected
        (factor :: tail) =
      iwaniecWeightedTreeDefect r evenRestriction factorWeight selected tail -
        factorWeight factor * iwaniecListEulerProduct factorWeight tail := by
  rw [iwaniecWeightedTreeDefect, iwaniecListEulerProduct_cons,
    iwaniecWeightedLowerTreeSum, if_neg hselect]
  unfold iwaniecWeightedTreeDefect
  ring

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecWeightedStoppedMass -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Positive majorant for every stopped or terminal branch of the weighted
Iwaniec tree.  Allowed branches recurse with absolute factor weight; a stopped
branch pays the full omitted Euler tail. -/
def iwaniecWeightedStoppedMass
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) : List α → List α → Real
  | _selected, [] => 0
  | selected, factor :: tail =>
      let skipped := iwaniecWeightedStoppedMass r evenRestriction
        factorWeight selected tail
      if selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        skipped + |factorWeight factor| *
          iwaniecWeightedStoppedMass r evenRestriction factorWeight
            (selected ++ [factor]) tail
      else
        skipped + |factorWeight factor| *
          |iwaniecListEulerProduct factorWeight tail|

theorem iwaniecWeightedStoppedMass_nonneg
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    0 ≤ iwaniecWeightedStoppedMass r evenRestriction factorWeight
      selected tail := by
  induction tail generalizing selected with
  | nil => simp [iwaniecWeightedStoppedMass]
  | cons factor tail ih =>
      rw [iwaniecWeightedStoppedMass]
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [if_pos hselect]
        exact add_nonneg (ih selected)
          (mul_nonneg (abs_nonneg _) (ih (selected ++ [factor])))
      · rw [if_neg hselect]
        exact add_nonneg (ih selected)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The exact stopped-tree deficit is bounded by the positive stopped mass. -/
theorem abs_iwaniecWeightedTreeDefect_le_stoppedMass
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    |iwaniecWeightedTreeDefect r evenRestriction factorWeight selected tail| ≤
      iwaniecWeightedStoppedMass r evenRestriction factorWeight selected tail := by
  induction tail generalizing selected with
  | nil =>
      simp [iwaniecWeightedTreeDefect, iwaniecWeightedStoppedMass,
        iwaniecListEulerProduct, iwaniecWeightedLowerTreeSum]
  | cons factor tail ih =>
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [iwaniecWeightedTreeDefect_cons_of_select
          r evenRestriction factorWeight selected factor tail hselect,
        iwaniecWeightedStoppedMass, if_pos hselect]
        calc
          |iwaniecWeightedTreeDefect r evenRestriction factorWeight selected tail -
              factorWeight factor *
                iwaniecWeightedTreeDefect r evenRestriction factorWeight
                  (selected ++ [factor]) tail| ≤
            |iwaniecWeightedTreeDefect r evenRestriction factorWeight
                selected tail| +
              |factorWeight factor *
                iwaniecWeightedTreeDefect r evenRestriction factorWeight
                  (selected ++ [factor]) tail| := abs_sub _ _
          _ = |iwaniecWeightedTreeDefect r evenRestriction factorWeight
                selected tail| +
              |factorWeight factor| *
                |iwaniecWeightedTreeDefect r evenRestriction factorWeight
                  (selected ++ [factor]) tail| := by rw [abs_mul]
          _ ≤ iwaniecWeightedStoppedMass r evenRestriction factorWeight
                selected tail +
              |factorWeight factor| *
                iwaniecWeightedStoppedMass r evenRestriction factorWeight
                  (selected ++ [factor]) tail := by
            gcongr
            · exact ih selected
            · exact ih (selected ++ [factor])
          _ = _ := rfl
      · rw [iwaniecWeightedTreeDefect_cons_of_not_select
          r evenRestriction factorWeight selected factor tail hselect,
        iwaniecWeightedStoppedMass, if_neg hselect]
        calc
          |iwaniecWeightedTreeDefect r evenRestriction factorWeight selected tail -
              factorWeight factor *
                iwaniecListEulerProduct factorWeight tail| ≤
            |iwaniecWeightedTreeDefect r evenRestriction factorWeight
                selected tail| +
              |factorWeight factor *
                iwaniecListEulerProduct factorWeight tail| := abs_sub _ _
          _ = |iwaniecWeightedTreeDefect r evenRestriction factorWeight
                selected tail| +
              |factorWeight factor| *
                |iwaniecListEulerProduct factorWeight tail| := by rw [abs_mul]
          _ ≤ iwaniecWeightedStoppedMass r evenRestriction factorWeight
                selected tail +
              |factorWeight factor| *
                |iwaniecListEulerProduct factorWeight tail| := by
            gcongr
            exact ih selected
          _ = _ := rfl

/-- Main-tree lower bound reduced to the positive stopped mass. -/
theorem euler_sub_stoppedMass_le_iwaniecWeightedTree
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    iwaniecListEulerProduct factorWeight tail -
        iwaniecWeightedStoppedMass r evenRestriction factorWeight selected tail ≤
      iwaniecWeightedLowerTreeSum r evenRestriction factorWeight selected tail := by
  have habs := abs_iwaniecWeightedTreeDefect_le_stoppedMass
    r evenRestriction factorWeight selected tail
  have hself := le_abs_self
    (iwaniecWeightedTreeDefect r evenRestriction factorWeight selected tail)
  unfold iwaniecWeightedTreeDefect at habs hself
  linarith

end

end Erdos1212Kernel
end
