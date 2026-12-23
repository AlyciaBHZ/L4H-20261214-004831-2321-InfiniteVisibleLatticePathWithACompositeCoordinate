import Erdos1212Kernel.Part000
import Erdos1212Kernel.Part001
import Erdos1212Kernel.Part004
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp

/- Erdos1212Kernel.TranslationPhaseCharge -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Exact CRT charge on one unchanged translation fibre

A paid history may use a fresh prime phase only when all histories being
compared live in the same translation fibre.  This file supplies the literal
finite counting statement behind that phrase.  For a fixed relative record,
distinct prime labels impose one residue in each translation coordinate.
Their conjunction is one residue modulo the product, so on a torus whose
period is divisible by that product the fibre has density at most the inverse
square of the product.

This is a set-theoretic count.  It contains no independence assumption and
does not condition a translation coordinate to be prime.
-/

/-- One coordinate of a fixed relative phase record inside `[0, period)`. -/
def translationCoordinatePhaseCell
    (period : Nat) (labels : Finset Nat) (residue : Nat → Nat) : Finset Nat :=
  (Finset.range period).filter fun x =>
    ∀ q ∈ labels, x ≡ residue q [MOD q]

/-- The two-coordinate translation cell of one fixed relative record. -/
def translationPhaseCell
    (period : Nat) (labels : Finset Nat)
    (residueX residueY : Nat → Nat) : Finset (Nat × Nat) :=
  translationCoordinatePhaseCell period labels residueX ×ˢ
    translationCoordinatePhaseCell period labels residueY

/-- Distinct prime moduli combine into the product modulus. -/
theorem modEq_prod_of_prime_constraints
    (labels : Finset Nat)
    (hprime : ∀ q ∈ labels, Nat.Prime q)
    {x y : Nat}
    (hxy : ∀ q ∈ labels, x ≡ y [MOD q]) :
    x ≡ y [MOD ∏ q ∈ labels, q] := by
  classical
  induction labels using Finset.induction_on with
  | empty =>
      change x % 1 = y % 1
      simp only [Nat.mod_one]
  | @insert q labels hq ih =>
      rw [Finset.prod_insert hq]
      have hqPrime : Nat.Prime q := hprime q (Finset.mem_insert_self q labels)
      have hrestPrime : ∀ r ∈ labels, Nat.Prime r := by
        intro r hr
        exact hprime r (Finset.mem_insert_of_mem hr)
      have hcoprime : Nat.Coprime q (∏ r ∈ labels, r) := by
        rw [Nat.coprime_prod_right_iff]
        intro r hr
        have hne : q ≠ r := by
          intro hqr
          apply hq
          simpa [hqr] using hr
        exact (Nat.coprime_primes hqPrime (hrestPrime r hr)).mpr
          hne
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcoprime).mp
        ⟨hxy q (Finset.mem_insert_self q labels),
          ih hrestPrime (fun r hr => hxy r (Finset.mem_insert_of_mem hr))⟩

/-- A fixed one-coordinate phase record occupies at most one point per
quotient block. -/
theorem translationCoordinatePhaseCell_card_le
    (period : Nat) (labels : Finset Nat) (residue : Nat → Nat)
    (hprime : ∀ q ∈ labels, Nat.Prime q) :
    (translationCoordinatePhaseCell period labels residue).card ≤
      period / (∏ q ∈ labels, q) + 1 := by
  classical
  let modulus := ∏ q ∈ labels, q
  let cell := translationCoordinatePhaseCell period labels residue
  change cell.card ≤ period / modulus + 1
  calc
    cell.card ≤ (Finset.range (period / modulus + 1)).card := by
      refine Finset.card_le_card_of_injOn
        (fun x => x / modulus) ?_ ?_
      · intro x hx
        have hxData := Finset.mem_filter.mp hx
        have hxPeriod := Finset.mem_range.mp hxData.1
        apply Finset.mem_range.mpr
        have hdiv : x / modulus ≤ period / modulus :=
          Nat.div_le_div_right (Nat.le_of_lt hxPeriod)
        simpa using Nat.lt_succ_of_le hdiv
      · intro x hx y hy hquotient
        change x / modulus = y / modulus at hquotient
        have hxData := Finset.mem_filter.mp hx
        have hyData := Finset.mem_filter.mp hy
        have hxyEach : ∀ q ∈ labels, x ≡ y [MOD q] := by
          intro q hq
          exact (hxData.2 q hq).trans (hyData.2 q hq).symm
        have hxyProduct :=
          modEq_prod_of_prime_constraints labels hprime hxyEach
        have hremainder : x % modulus = y % modulus := hxyProduct
        calc
          x = modulus * (x / modulus) + x % modulus :=
            (Nat.div_add_mod x modulus).symm
          _ = modulus * (y / modulus) + y % modulus := by
            rw [hquotient, hremainder]
          _ = y := Nat.div_add_mod y modulus
    _ = period / modulus + 1 := Finset.card_range _

/-- The literal two-coordinate count in an arbitrary finite box.  Unlike the
torus form below, this keeps both quotient-boundary contributions and hence
does not assume that the growing prime product divides the box side. -/
theorem translationPhaseCell_card_le
    (period : Nat) (labels : Finset Nat)
    (residueX residueY : Nat → Nat)
    (hprime : ∀ q ∈ labels, Nat.Prime q) :
    (translationPhaseCell period labels residueX residueY).card ≤
      (period / (∏ q ∈ labels, q) + 1) ^ 2 := by
  rw [translationPhaseCell, Finset.card_product, pow_two]
  exact Nat.mul_le_mul
    (translationCoordinatePhaseCell_card_le
      period labels residueX hprime)
    (translationCoordinatePhaseCell_card_le
      period labels residueY hprime)

private theorem natCast_natDiv_le_nnrealDiv
    (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : NNReal) ≤ (a : NNReal) / (b : NNReal) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Nat.div_mul_le_self a b

private theorem nnreal_div_add_one_normalized_sq
    (period modulus : NNReal) (hperiod : period ≠ 0) :
    ((period / modulus + 1) ^ 2) / period ^ 2 =
      (modulus⁻¹ + period⁻¹) ^ 2 := by
  have hcancel : (period / modulus) / period = modulus⁻¹ := by
    simp only [div_eq_mul_inv]
    calc
      (period * modulus⁻¹) * period⁻¹ =
          modulus⁻¹ * (period * period⁻¹) := by ac_rfl
      _ = modulus⁻¹ := by simp [hperiod]
  have hnormalize :
      (period / modulus + 1) / period = modulus⁻¹ + period⁻¹ := by
    rw [add_div, hcancel]
    simp only [one_div]
  rw [← hnormalize, div_pow]

/-- Normalized arbitrary-box form of the exact count.  The right side is the
square of the CRT density plus its honest finite-box atom.  In particular,
the final `period⁻¹` term is visible and cannot be discarded when the product
modulus is allowed to grow with the box. -/
theorem translationPhaseCell_density_le_inverse_prod_add_boundary_sq
    (period : Nat) (labels : Finset Nat)
    (residueX residueY : Nat → Nat)
    (hperiodPos : 0 < period)
    (hprime : ∀ q ∈ labels, Nat.Prime q) :
    ((translationPhaseCell period labels residueX residueY).card : NNReal) /
        (period : NNReal) ^ 2 ≤
      ((∏ q ∈ labels, (q : NNReal))⁻¹ + (period : NNReal)⁻¹) ^ 2 := by
  let modulus : Nat := ∏ q ∈ labels, q
  have hmodulusPos : 0 < modulus := by
    dsimp [modulus]
    apply Finset.prod_pos
    intro q hq
    exact (hprime q hq).pos
  have hcount :=
    translationPhaseCell_card_le period labels residueX residueY hprime
  have hquotient :
      ((period / modulus : Nat) : NNReal) ≤
        (period : NNReal) / (modulus : NNReal) := by
    exact natCast_natDiv_le_nnrealDiv period modulus hmodulusPos
  have hcountNN :
      ((translationPhaseCell period labels residueX residueY).card : NNReal) ≤
        (((period / modulus : Nat) : NNReal) + 1) ^ 2 := by
    have hcast :
        ((translationPhaseCell period labels residueX residueY).card : NNReal) ≤
          ((((period / modulus + 1) ^ 2 : Nat)) : NNReal) :=
      Nat.cast_le.mpr hcount
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hcast
  have hperiodNe : (period : NNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hperiodPos)
  calc
    ((translationPhaseCell period labels residueX residueY).card : NNReal) /
          (period : NNReal) ^ 2
        ≤ ((((period / modulus : Nat) : NNReal) + 1) ^ 2) /
            (period : NNReal) ^ 2 := by
          exact div_le_div_of_nonneg_right hcountNN (by positivity)
    _ ≤ (((period : NNReal) / (modulus : NNReal) + 1) ^ 2) /
            (period : NNReal) ^ 2 := by
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left' (add_le_add hquotient le_rfl) 2)
            (by positivity)
    _ = ((modulus : NNReal)⁻¹ + (period : NNReal)⁻¹) ^ 2 := by
      exact nnreal_div_add_one_normalized_sq _ _ hperiodNe
    _ = ((∏ q ∈ labels, (q : NNReal))⁻¹ +
          (period : NNReal)⁻¹) ^ 2 := by
      simp only [modulus, Nat.cast_prod]

/-- Arbitrary finite-box half-rank charge with the single-atom boundary kept
explicitly.  This is the finite-box inequality needed before the sourcewise
word shell can absorb the large-modulus branch. -/
theorem translationPhaseCell_density_le_halfRankFactorial_add_boundary_sq
    (period K : Nat) (labels : Finset Nat)
    (residueX residueY : Nat → Nat)
    (hperiodPos : 0 < period)
    (hprime : ∀ q ∈ labels, Nat.Prime q)
    (hlarge : ∀ q ∈ labels, 11 < q)
    (hhalf : K ≤ 2 * labels.card) :
    ((translationPhaseCell period labels residueX residueY).card : NNReal) /
        (period : NNReal) ^ 2 ≤
      (((((K + 1) / 2).factorial : NNReal))⁻¹ +
        (period : NNReal)⁻¹) ^ 2 := by
  have hphase :=
    translationPhaseCell_density_le_inverse_prod_add_boundary_sq
      period labels residueX residueY hperiodPos hprime
  have hproduct := inverse_prod_le_inverse_factorial_card labels hlarge
  have hcard : (K + 1) / 2 ≤ labels.card := by omega
  have hfactorial :
      ((((K + 1) / 2).factorial : NNReal)) ≤
        (labels.card.factorial : NNReal) := by
    exact Nat.cast_le.mpr (Nat.factorial_le hcard)
  have hinverse :
      (∏ q ∈ labels, (q : NNReal))⁻¹ ≤
        ((((K + 1) / 2).factorial : NNReal))⁻¹ :=
    hproduct.trans (inv_anti₀ (by positivity) hfactorial)
  exact hphase.trans (pow_le_pow_left' (add_le_add hinverse le_rfl) 2)

/-- If the torus period contains the complete phase modulus, the harmless
boundary `+1` disappears and the coordinate cell has the exact `period/Q`
upper bound. -/
theorem translationCoordinatePhaseCell_card_le_of_prod_dvd
    (period : Nat) (labels : Finset Nat) (residue : Nat → Nat)
    (hprime : ∀ q ∈ labels, Nat.Prime q)
    (hperiod : (∏ q ∈ labels, q) ∣ period) :
    (translationCoordinatePhaseCell period labels residue).card ≤
      period / (∏ q ∈ labels, q) := by
  classical
  let modulus := ∏ q ∈ labels, q
  let cell := translationCoordinatePhaseCell period labels residue
  have hmodulusPos : 0 < modulus := by
    dsimp [modulus]
    apply Finset.prod_pos
    intro q hq
    exact (hprime q hq).pos
  change cell.card ≤ period / modulus
  calc
    cell.card ≤ (Finset.range (period / modulus)).card := by
      refine Finset.card_le_card_of_injOn
        (fun x => x / modulus) ?_ ?_
      · intro x hx
        have hxData := Finset.mem_filter.mp hx
        have hxPeriod := Finset.mem_range.mp hxData.1
        apply Finset.mem_range.mpr
        rw [Nat.div_lt_iff_lt_mul hmodulusPos]
        rw [Nat.div_mul_cancel hperiod]
        exact hxPeriod
      · intro x hx y hy hquotient
        change x / modulus = y / modulus at hquotient
        have hxData := Finset.mem_filter.mp hx
        have hyData := Finset.mem_filter.mp hy
        have hxyEach : ∀ q ∈ labels, x ≡ y [MOD q] := by
          intro q hq
          exact (hxData.2 q hq).trans (hyData.2 q hq).symm
        have hxyProduct :=
          modEq_prod_of_prime_constraints labels hprime hxyEach
        have hremainder : x % modulus = y % modulus := hxyProduct
        calc
          x = modulus * (x / modulus) + x % modulus :=
            (Nat.div_add_mod x modulus).symm
          _ = modulus * (y / modulus) + y % modulus := by
            rw [hquotient, hremainder]
          _ = y := Nat.div_add_mod y modulus
    _ = period / modulus := Finset.card_range _

/-- The paid two-coordinate charge: a fixed relative record has at most
`(period / Q)^2` translations in the unchanged torus. -/
theorem translationPhaseCell_card_le_of_prod_dvd
    (period : Nat) (labels : Finset Nat)
    (residueX residueY : Nat → Nat)
    (hprime : ∀ q ∈ labels, Nat.Prime q)
    (hperiod : (∏ q ∈ labels, q) ∣ period) :
    (translationPhaseCell period labels residueX residueY).card ≤
      (period / (∏ q ∈ labels, q)) ^ 2 := by
  rw [translationPhaseCell, Finset.card_product, pow_two]
  exact Nat.mul_le_mul
    (translationCoordinatePhaseCell_card_le_of_prod_dvd
      period labels residueX hprime hperiod)
    (translationCoordinatePhaseCell_card_le_of_prod_dvd
      period labels residueY hprime hperiod)

/-- In normalized form the preceding count is the literal product
`∏ q⁻²`. -/
theorem translationPhaseCell_density_le_inverse_prod_sq
    (period : Nat) (labels : Finset Nat)
    (residueX residueY : Nat → Nat)
    (hperiodPos : 0 < period)
    (hprime : ∀ q ∈ labels, Nat.Prime q)
    (hperiod : (∏ q ∈ labels, q) ∣ period) :
    ((translationPhaseCell period labels residueX residueY).card : NNReal) /
        (period : NNReal) ^ 2 ≤
      ((∏ q ∈ labels, (q : NNReal))⁻¹) ^ 2 := by
  let modulus : Nat := ∏ q ∈ labels, q
  have hmodulusPos : 0 < modulus := by
    dsimp [modulus]
    apply Finset.prod_pos
    intro q hq
    exact (hprime q hq).pos
  have hcount :=
    translationPhaseCell_card_le_of_prod_dvd
      period labels residueX residueY hprime hperiod
  have hquotientIdentity :
      ((period / modulus : Nat) : NNReal) =
        (period : NNReal) / (modulus : NNReal) := by
    apply NNReal.eq
    change ((period / modulus : Nat) : Real) =
      (period : Real) / (modulus : Real)
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hmodulusPos)]
    exact_mod_cast Nat.div_mul_cancel hperiod
  have hcountNN :
      ((translationPhaseCell period labels residueX residueY).card : NNReal) ≤
        ((period / modulus : Nat) : NNReal) ^ 2 := by
    exact_mod_cast hcount
  calc
    ((translationPhaseCell period labels residueX residueY).card : NNReal) /
          (period : NNReal) ^ 2
        ≤ (((period / modulus : Nat) : NNReal) ^ 2) /
            (period : NNReal) ^ 2 := by gcongr
    _ = ((modulus : NNReal)⁻¹) ^ 2 := by
      rw [hquotientIdentity]
      field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hperiodPos),
        Nat.cast_ne_zero.mpr (ne_of_gt hmodulusPos)]
    _ = ((∏ q ∈ labels, (q : NNReal))⁻¹) ^ 2 := by
      simp only [modulus, Nat.cast_prod]

/-- Distinct nonpermanent prime identities turn the literal CRT product
charge into a factorial charge in the number of identities. -/
theorem translationPhaseCell_density_le_inverse_factorial_sq
    (period : Nat) (labels : Finset Nat)
    (residueX residueY : Nat → Nat)
    (hperiodPos : 0 < period)
    (hprime : ∀ q ∈ labels, Nat.Prime q)
    (hlarge : ∀ q ∈ labels, 11 < q)
    (hperiod : (∏ q ∈ labels, q) ∣ period) :
    ((translationPhaseCell period labels residueX residueY).card : NNReal) /
        (period : NNReal) ^ 2 ≤
      (((labels.card.factorial : NNReal))⁻¹) ^ 2 := by
  have hphase := translationPhaseCell_density_le_inverse_prod_sq
    period labels residueX residueY hperiodPos hprime hperiod
  have hinverse := inverse_prod_le_inverse_factorial_card labels hlarge
  exact hphase.trans (pow_le_pow_left' hinverse 2)

/-- If these paid identities carry at least half of an exact rank `K`, the
same unchanged translation fibre pays the half-rank factorial required by
the terminal split. -/
theorem translationPhaseCell_density_le_halfRankFactorial_sq
    (period K : Nat) (labels : Finset Nat)
    (residueX residueY : Nat → Nat)
    (hperiodPos : 0 < period)
    (hprime : ∀ q ∈ labels, Nat.Prime q)
    (hlarge : ∀ q ∈ labels, 11 < q)
    (hhalf : K ≤ 2 * labels.card)
    (hperiod : (∏ q ∈ labels, q) ∣ period) :
    ((translationPhaseCell period labels residueX residueY).card : NNReal) /
        (period : NNReal) ^ 2 ≤
      (((((K + 1) / 2).factorial : NNReal))⁻¹) ^ 2 := by
  have hphase := translationPhaseCell_density_le_inverse_factorial_sq
    period labels residueX residueY hperiodPos hprime hlarge hperiod
  have hcard : (K + 1) / 2 ≤ labels.card := by omega
  have hfactorial :
      ((((K + 1) / 2).factorial : NNReal)) ≤
        (labels.card.factorial : NNReal) := by
    exact Nat.cast_le.mpr (Nat.factorial_le hcard)
  have hinverse :
      ((labels.card.factorial : NNReal))⁻¹ ≤
        ((((K + 1) / 2).factorial : NNReal))⁻¹ :=
    inv_anti₀ (by positivity) hfactorial
  exact hphase.trans (pow_le_pow_left' hinverse 2)

/-- Complementary exact-rank labels are genuine prime identities, not only
large natural labels. -/
theorem ExactRankTerminalHistory.residual_prime
    {N K : Nat} {root : Nat × Nat}
    (H : ExactRankTerminalHistory N K root) :
    ∀ q ∈ H.residualLabels, Nat.Prime q := by
  intro q hq
  have hqExact :
      q ∈ exactNonpermanentBoundaryLabels
        (primeCorridorPoint root) H.hbounded := by
    rw [← H.rank_partition]
    exact Finset.mem_union_right H.labels.toFinset hq
  have hqData := Finset.mem_filter.mp hqExact
  obtain ⟨point, hpoint, hpointLabel⟩ := Finset.mem_image.mp hqData.1
  have hnotVisible : ¬ Visible point := by
    intro hvisible
    change Nat.gcd point.x point.y = 1 at hvisible
    have hlabelOne : commonPrimeLabel point = 1 := by
      simp [commonPrimeLabel, hvisible]
    rw [hlabelOne] at hpointLabel
    omega
  rw [← hpointLabel]
  exact (commonPrimeLabel_spec_of_not_visible hnotVisible).1

/-- On the recruited half of an actual exact-rank terminal history, every
fixed relative residue record receives the literal paid half-rank CRT
charge. -/
theorem ExactRankTerminalHistory.recruited_phase_density_le
    {N K : Nat} {root : Nat × Nat}
    (H : ExactRankTerminalHistory N K root)
    (period : Nat) (residueX residueY : Nat → Nat)
    (hperiodPos : 0 < period)
    (hrecruited : K ≤ 2 * H.labels.length)
    (hperiod : (∏ q ∈ H.labels.toFinset, q) ∣ period) :
    ((translationPhaseCell period H.labels.toFinset
          residueX residueY).card : NNReal) /
        (period : NNReal) ^ 2 ≤
      (((((K + 1) / 2).factorial : NNReal))⁻¹) ^ 2 := by
  have hprime : ∀ q ∈ H.labels.toFinset, Nat.Prime q := by
    intro q hq
    exact H.history.labels_prime q (List.mem_toFinset.mp hq)
  have hcard : H.labels.toFinset.card = H.labels.length :=
    List.toFinset_card_of_nodup H.labels_nodup
  apply translationPhaseCell_density_le_halfRankFactorial_sq
    period K H.labels.toFinset residueX residueY
    hperiodPos hprime H.recruited_large
  · simpa [hcard] using hrecruited
  · exact hperiod

/-- The complementary half of the same exact-rank partition carries the
identical paid CRT reserve once its fixed relative record is retained. -/
theorem ExactRankTerminalHistory.residual_phase_density_le
    {N K : Nat} {root : Nat × Nat}
    (H : ExactRankTerminalHistory N K root)
    (period : Nat) (residueX residueY : Nat → Nat)
    (hperiodPos : 0 < period)
    (hresidual : K ≤ 2 * H.residualLabels.card)
    (hperiod : (∏ q ∈ H.residualLabels, q) ∣ period) :
    ((translationPhaseCell period H.residualLabels
          residueX residueY).card : NNReal) /
        (period : NNReal) ^ 2 ≤
      (((((K + 1) / 2).factorial : NNReal))⁻¹) ^ 2 := by
  exact translationPhaseCell_density_le_halfRankFactorial_sq
    period K H.residualLabels residueX residueY
    hperiodPos H.residual_prime H.residual_large hresidual hperiod

end Erdos1212Kernel
end

/- Erdos1212Kernel.ReciprocalSquareTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel


/-! A prime-free majorant for the entire repeat-prime tail. -/

theorem reciprocal_square_le_telescope (n : Nat) (hn : 2 <= n) :
    (1 : Rat) / (n : Rat) ^ 2 <=
      1 / ((n : Rat) - 1) - 1 / (n : Rat) := by
  have hnpos : (0 : Rat) < n := by exact_mod_cast (by omega : 0 < n)
  have hnone : (1 : Rat) < n := by exact_mod_cast (by omega : (1 : Nat) < n)
  have hnminus : (0 : Rat) < (n : Rat) - 1 := by
    linarith
  have hdiff : (n : Rat) - ((n - 1 : Nat) : Rat) = 1 := by
    rw [Nat.cast_sub (by omega : 1 <= n)]
    norm_num
  field_simp [ne_of_gt hnpos, ne_of_gt hnminus]
  nlinarith

theorem integer_reciprocal_square_partial_tail (start count : Nat)
    (hstart : 2 <= start) :
    (Finset.range count).sum (fun offset =>
        (1 : Rat) / (start + offset : Nat) ^ 2) <=
      1 / ((start : Rat) - 1) -
        1 / ((start + count : Nat) - 1 : Rat) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [Finset.sum_range_succ]
      calc
        (Finset.range count).sum (fun offset =>
              (1 : Rat) / (start + offset : Nat) ^ 2) +
            (1 : Rat) / (start + count : Nat) ^ 2 <=
            (1 / ((start : Rat) - 1) -
                1 / ((start + count : Nat) - 1 : Rat)) +
              (1 : Rat) / (start + count : Nat) ^ 2 :=
          add_le_add ih le_rfl
        _ <= (1 / ((start : Rat) - 1) -
                1 / ((start + count : Nat) - 1 : Rat)) +
              (1 / ((start + count : Nat) - 1 : Rat) -
                1 / (start + count : Nat)) := by
          exact add_le_add le_rfl
            (reciprocal_square_le_telescope (start + count) (by omega))
        _ = 1 / ((start : Rat) - 1) -
              1 / ((start + (count + 1) : Nat) - 1 : Rat) := by
          push_cast
          ring

theorem integer_reciprocal_square_tail_from_61 (count : Nat) :
    (Finset.range count).sum (fun offset =>
        (1 : Rat) / (61 + offset : Nat) ^ 2) <= 1 / 60 := by
  calc
    (Finset.range count).sum (fun offset =>
        (1 : Rat) / (61 + offset : Nat) ^ 2) <=
      1 / ((61 : Rat) - 1) -
        1 / ((61 + count : Nat) - 1 : Rat) :=
      integer_reciprocal_square_partial_tail 61 count (by omega)
    _ <= 1 / 60 := by
      have hden : (0 : Rat) <=
          1 / ((61 + count : Nat) - 1 : Rat) := by
        have hpositive : (0 : Rat) < (61 + count : Nat) - 1 := by
          have hcount : (0 : Rat) <= count := by positivity
          push_cast
          linarith
        exact div_nonneg (by norm_num) (le_of_lt hpositive)
      norm_num
      linarith

/-- An arbitrary finite set of distinct integers above `start` is dominated
by the complete reciprocal-square tail beginning at `start`.  The proof
fills the gaps up to the largest member of the set and then invokes the
finite telescoping estimate; no infinite-series principle is needed. -/
theorem finite_integer_reciprocal_square_tail
    {pool : Finset Nat} {start : Nat}
    (hstart : 2 <= start)
    (hpool : ∀ n ∈ pool, start ≤ n) :
    (∑ n ∈ pool, (1 : Rat) / (n : Rat) ^ 2) ≤
      1 / ((start : Rat) - 1) := by
  classical
  let stop := pool.sup (fun n : Nat => n) + 1
  have hsubset : pool ⊆ Finset.Ico start stop := by
    intro n hn
    apply Finset.mem_Ico.mpr
    refine ⟨hpool n hn, ?_⟩
    have hnSup : n ≤ pool.sup (fun other : Nat => other) :=
      Finset.le_sup (f := fun other : Nat => other) hn
    exact hnSup.trans_lt (Nat.lt_succ_self _)
  calc
    (∑ n ∈ pool, (1 : Rat) / (n : Rat) ^ 2) ≤
        ∑ n ∈ Finset.Ico start stop,
          (1 : Rat) / (n : Rat) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun n _ _ => by positivity)
    _ = ∑ offset ∈ Finset.range (stop - start),
          (1 : Rat) / (start + offset : Nat) ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]
    _ <= 1 / ((start : Rat) - 1) -
          1 / ((start + (stop - start) : Nat) - 1 : Rat) :=
      integer_reciprocal_square_partial_tail start (stop - start) hstart
    _ <= 1 / ((start : Rat) - 1) := by
      have hdenominator :
          (0 : Rat) < ((start + (stop - start) : Nat) : Rat) - 1 := by
        apply sub_pos.mpr
        exact_mod_cast (by omega : 1 < start + (stop - start))
      have hnonnegative :
          (0 : Rat) <=
            1 / ((start + (stop - start) : Nat) - 1 : Rat) :=
        one_div_nonneg.mpr hdenominator.le
      linarith

end Erdos1212Kernel
end

/- Erdos1212Kernel.JointFiniteBoxPhaseLift -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open scoped BigOperators
open Filter Topology

/-!
# Joint finite-box phase lift

The finite-box boundary atom may not be multiplied conditionally along one
incoming row.  Here a fixed finite source pool is summed first.  The complete
joint density is then bounded by its elementary-symmetric Euler term plus one
boundary error proportional to `box⁻²`.  Consequently the boundary disappears
only after the source pool and the stopped rank have been fixed.
-/

section DistinctNNActivity

variable {α : Type*} [DecidableEq α]

/-- The unordered, without-replacement `marked`-identity activity in `NNReal`.
This is the Haar--CRT main term after a fixed source pool has been summed. -/
def finiteDistinctNNActivity (weight : α → NNReal) (pool : Finset α)
    (marked : Nat) : NNReal :=
  ∑ labels ∈ pool.powersetCard marked, ∏ label ∈ labels, weight label

theorem finiteDistinctNNActivity_zero (weight : α → NNReal)
    (pool : Finset α) :
    finiteDistinctNNActivity weight pool 0 = 1 := by
  simp [finiteDistinctNNActivity]

theorem finiteDistinctNNActivity_insert_succ
    (weight : α → NNReal) {label : α} {pool : Finset α}
    (hfresh : label ∉ pool) (marked : Nat) :
    finiteDistinctNNActivity weight (insert label pool) (marked + 1) =
      finiteDistinctNNActivity weight pool (marked + 1) +
        weight label * finiteDistinctNNActivity weight pool marked := by
  classical
  let old := pool.powersetCard (marked + 1)
  let new := (pool.powersetCard marked).image (insert label)
  have hdecomposition :
      (insert label pool).powersetCard (marked + 1) = old ∪ new := by
    simpa [old, new, Nat.succ_eq_add_one] using
      (Finset.powersetCard_succ_insert hfresh marked)
  have hdisjoint : Disjoint old new := by
    refine Finset.disjoint_left.mpr ?_
    intro labels hOld hNew
    obtain ⟨tail, hTail, rfl⟩ := Finset.mem_image.mp hNew
    have hsubset : insert label tail ⊆ pool :=
      (Finset.mem_powersetCard.mp hOld).1
    exact hfresh (hsubset (Finset.mem_insert_self label tail))
  have hinjective : Set.InjOn (insert label)
      (↑(pool.powersetCard marked) : Set (Finset α)) := by
    intro left hLeft right hRight heq
    have hleftFresh : label ∉ left := by
      intro hmem
      exact hfresh ((Finset.mem_powersetCard.mp hLeft).1 hmem)
    have hrightFresh : label ∉ right := by
      intro hmem
      exact hfresh ((Finset.mem_powersetCard.mp hRight).1 hmem)
    have herase := congrArg (fun labels : Finset α => labels.erase label) heq
    simpa [Finset.erase_insert hleftFresh,
      Finset.erase_insert hrightFresh] using herase
  rw [finiteDistinctNNActivity, hdecomposition,
    Finset.sum_union hdisjoint]
  change (∑ labels ∈ old, ∏ prime ∈ labels, weight prime) +
      (∑ labels ∈ new, ∏ prime ∈ labels, weight prime) = _
  have hnew :
      (∑ labels ∈ new, ∏ prime ∈ labels, weight prime) =
        weight label *
          ∑ tail ∈ pool.powersetCard marked,
            ∏ prime ∈ tail, weight prime := by
    dsimp [new]
    rw [Finset.sum_image hinjective]
    calc
      (∑ tail ∈ pool.powersetCard marked,
          ∏ prime ∈ insert label tail, weight prime) =
          ∑ tail ∈ pool.powersetCard marked,
            weight label * ∏ prime ∈ tail, weight prime := by
        apply Finset.sum_congr rfl
        intro tail hTail
        rw [Finset.prod_insert]
        intro hmem
        exact hfresh ((Finset.mem_powersetCard.mp hTail).1 hmem)
      _ = weight label *
          ∑ tail ∈ pool.powersetCard marked,
            ∏ prime ∈ tail, weight prime := by
        rw [Finset.mul_sum]
  rw [hnew]
  rfl

/-- The unordered distinct-identity sum is bounded by the ordered sum. -/
theorem finiteDistinctNNActivity_le_pow_sum
    (weight : α → NNReal) :
    ∀ pool marked,
      finiteDistinctNNActivity weight pool marked ≤
        (∑ label ∈ pool, weight label) ^ marked := by
  intro pool
  induction pool using Finset.induction_on with
  | empty =>
      intro marked
      cases marked with
      | zero => simp [finiteDistinctNNActivity]
      | succ marked =>
          have hempty :
              (∅ : Finset α).powersetCard (marked + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          rw [finiteDistinctNNActivity, hempty]
          simp
  | @insert label pool hfresh ih =>
      intro marked
      cases marked with
      | zero => simp [finiteDistinctNNActivity]
      | succ marked =>
          let total : NNReal := ∑ other ∈ pool, weight other
          have htotal : 0 ≤ total := bot_le
          have hsame := ih (marked + 1)
          have hprevious := ih marked
          have hscaled :
              weight label * finiteDistinctNNActivity weight pool marked ≤
                weight label * total ^ marked :=
            mul_le_mul_right hprevious (weight label)
          have hlinear :
              total ^ (marked + 1) + weight label * total ^ marked ≤
                total ^ (marked + 1) +
                  (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                    weight label := by
            have hterm :
                weight label * total ^ marked ≤
                  ((marked + 1 : Nat) : NNReal) * total ^ marked *
                    weight label := by
              calc
              weight label * total ^ marked =
                  1 * (total ^ marked * weight label) := by ring
              _ ≤ ((marked + 1 : Nat) : NNReal) *
                    (total ^ marked * weight label) := by
                apply mul_le_mul_of_nonneg_right
                · exact_mod_cast (Nat.succ_le_succ (Nat.zero_le marked))
                · exact bot_le
              _ = ((marked + 1 : Nat) : NNReal) *
                    total ^ marked * weight label := by ring
            simpa [add_comm] using
              add_le_add_left hterm (total ^ (marked + 1))
          have hbernoulli :
              total ^ (marked + 1) +
                  (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                    weight label ≤
                (total + weight label) ^ (marked + 1) := by
            simpa using pow_add_mul_le_add_pow htotal
              (by positivity : 0 ≤ 2 * total + weight label) (marked + 1)
          calc
            finiteDistinctNNActivity weight (insert label pool)
                (marked + 1) =
              finiteDistinctNNActivity weight pool (marked + 1) +
                weight label *
                  finiteDistinctNNActivity weight pool marked := by
              rw [finiteDistinctNNActivity_insert_succ weight hfresh marked]
            _ ≤ total ^ (marked + 1) +
                weight label * total ^ marked := add_le_add hsame hscaled
            _ ≤ total ^ (marked + 1) +
                (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                  weight label := hlinear
            _ ≤ (total + weight label) ^ (marked + 1) := hbernoulli
            _ = (∑ other ∈ insert label pool, weight other) ^
                (marked + 1) := by
              rw [Finset.sum_insert hfresh]
              dsimp [total]
              rw [add_comm]

/-- Sharp elementary-symmetric inequality in `NNReal`:
`m! * e_m <= (sum weight)^m`. -/
theorem factorial_mul_finiteDistinctNNActivity_le_pow_sum
    (weight : α → NNReal) :
    ∀ pool marked,
      (marked.factorial : NNReal) *
          finiteDistinctNNActivity weight pool marked ≤
        (∑ label ∈ pool, weight label) ^ marked := by
  intro pool
  induction pool using Finset.induction_on with
  | empty =>
      intro marked
      cases marked with
      | zero => simp [finiteDistinctNNActivity]
      | succ marked =>
          have hempty :
              (∅ : Finset α).powersetCard (marked + 1) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by simp)
          rw [finiteDistinctNNActivity, hempty]
          simp
  | @insert label pool hfresh inductionHypothesis =>
      intro marked
      cases marked with
      | zero => simp [finiteDistinctNNActivity]
      | succ marked =>
          let total : NNReal := ∑ other ∈ pool, weight other
          have hsame := inductionHypothesis (marked + 1)
          have hprevious := inductionHypothesis marked
          have hscaled :
              (((marked + 1 : Nat) : NNReal) * weight label) *
                    ((marked.factorial : NNReal) *
                      finiteDistinctNNActivity weight pool marked) ≤
                (((marked + 1 : Nat) : NNReal) * weight label) *
                    total ^ marked :=
            mul_le_mul_right hprevious _
          have hbernoulli :
              total ^ (marked + 1) +
                  (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                    weight label ≤
                (total + weight label) ^ (marked + 1) := by
            simpa using pow_add_mul_le_add_pow (show 0 ≤ total from bot_le)
              (show 0 ≤ 2 * total + weight label from bot_le) (marked + 1)
          calc
            (((marked + 1).factorial : Nat) : NNReal) *
                finiteDistinctNNActivity weight (insert label pool)
                  (marked + 1) =
              (((marked + 1).factorial : Nat) : NNReal) *
                (finiteDistinctNNActivity weight pool (marked + 1) +
                  weight label *
                    finiteDistinctNNActivity weight pool marked) := by
              rw [finiteDistinctNNActivity_insert_succ weight hfresh marked]
            _ = (((marked + 1).factorial : Nat) : NNReal) *
                    finiteDistinctNNActivity weight pool (marked + 1) +
                (((marked + 1 : Nat) : NNReal) * weight label) *
                  ((marked.factorial : NNReal) *
                    finiteDistinctNNActivity weight pool marked) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
                Nat.cast_one]
              ring
            _ ≤ total ^ (marked + 1) +
                (((marked + 1 : Nat) : NNReal) * weight label) *
                  total ^ marked := add_le_add hsame hscaled
            _ = total ^ (marked + 1) +
                (((marked + 1 : Nat) : NNReal) * total ^ marked) *
                  weight label := by ring
            _ ≤ (total + weight label) ^ (marked + 1) := hbernoulli
            _ = (∑ other ∈ insert label pool, weight other) ^
                (marked + 1) := by
              rw [Finset.sum_insert hfresh]
              dsimp [total]
              rw [add_comm]

theorem finiteDistinctNNActivity_le_pow_div_factorial
    (weight : α → NNReal) (pool : Finset α) (marked : Nat) :
    finiteDistinctNNActivity weight pool marked ≤
      (∑ label ∈ pool, weight label) ^ marked /
        (marked.factorial : NNReal) := by
  apply (le_div_iff₀ (by positivity : (0 : NNReal) < marked.factorial)).2
  simpa [mul_comm] using
    factorial_mul_finiteDistinctNNActivity_le_pow_sum
      weight pool marked

end DistinctNNActivity

/-- The two-coordinate activity of one prime identity. -/
noncomputable def squarePrimeActivityNN (prime : Nat) : NNReal :=
  ((prime : NNReal) ^ 2)⁻¹

/-- Joint density of all `marked`-element phase sets in one fixed finite
source pool.  Residues may depend on the complete identity set, but the pool
itself is fixed before the box limit. -/
noncomputable def jointTranslationPhaseDensity
    (box marked : Nat) (pool : Finset Nat)
    (residueX residueY : Finset Nat → Nat → Nat) : NNReal :=
  ∑ labels ∈ pool.powersetCard marked,
    ((translationPhaseCell box labels
      (residueX labels) (residueY labels)).card : NNReal) /
        (box : NNReal) ^ 2

/-- After the fixed pool is summed, the honest finite-box density is the
Euler main term plus one vanishing boundary error. -/
theorem jointTranslationPhaseDensity_le_euler_add_boundary
    (box marked : Nat) (pool : Finset Nat)
    (residueX residueY : Finset Nat → Nat → Nat)
    (hbox : 0 < box) (hprime : ∀ q ∈ pool, Nat.Prime q) :
    jointTranslationPhaseDensity box marked pool residueX residueY ≤
      2 * finiteDistinctNNActivity squarePrimeActivityNN pool marked +
        2 * (pool.powersetCard marked).card *
          ((box : NNReal)⁻¹) ^ 2 := by
  classical
  unfold jointTranslationPhaseDensity
  calc
    (∑ labels ∈ pool.powersetCard marked,
        ((translationPhaseCell box labels
          (residueX labels) (residueY labels)).card : NNReal) /
            (box : NNReal) ^ 2) ≤
      ∑ labels ∈ pool.powersetCard marked,
        ((((∏ q ∈ labels, q : Nat) : NNReal)⁻¹ +
          (box : NNReal)⁻¹) ^ 2) := by
      apply Finset.sum_le_sum
      intro labels hlabels
      simpa [Nat.cast_prod] using
        translationPhaseCell_density_le_inverse_prod_add_boundary_sq
          box labels (residueX labels) (residueY labels) hbox
          (fun q hq =>
            hprime q ((Finset.mem_powersetCard.mp hlabels).1 hq))
    _ ≤ ∑ labels ∈ pool.powersetCard marked,
        (2 * ∏ q ∈ labels, squarePrimeActivityNN q +
          2 * ((box : NNReal)⁻¹) ^ 2) := by
      apply Finset.sum_le_sum
      intro labels _hlabels
      have hsquare (a b : NNReal) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
        apply NNReal.coe_le_coe.mp
        push_cast
        nlinarith [sq_nonneg ((a : Real) - (b : Real))]
      simpa [squarePrimeActivityNN, Finset.prod_inv_distrib,
        ← Finset.prod_pow] using
        hsquare (((∏ q ∈ labels, q : Nat) : NNReal)⁻¹)
          ((box : NNReal)⁻¹)
    _ = 2 * finiteDistinctNNActivity squarePrimeActivityNN pool marked +
        2 * (pool.powersetCard marked).card *
          ((box : NNReal)⁻¹) ^ 2 := by
      rw [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      unfold finiteDistinctNNActivity
      ring

/-- With the stopped rank and source pool fixed, the total finite-box boundary
atom vanishes.  This limit is taken after the joint source sum, not per row. -/
theorem jointTranslationPhaseBoundary_tendsto_zero
    (pool : Finset Nat) (marked : Nat) :
    Tendsto
      (fun box : Nat =>
        2 * (pool.powersetCard marked).card *
          ((box : NNReal)⁻¹) ^ 2)
      atTop (nhds 0) := by
  have hbox : Tendsto (fun box : Nat => (box : NNReal)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun box : Nat => ((box : NNReal)⁻¹))
      atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hbox
  simpa using
    (tendsto_const_nhds.mul (hinv.pow 2) :
      Tendsto
        (fun box : Nat =>
          (2 * (pool.powersetCard marked).card : NNReal) *
            ((box : NNReal)⁻¹) ^ 2)
        atTop (nhds (2 * (pool.powersetCard marked).card * 0 ^ 2)))

/-- The exact fixed-pool order of limits: after the complete joint phase sum,
the finite-box density is eventually within `δ` of twice its Euler term. -/
theorem jointTranslationPhaseDensity_eventually_lt_euler_add
    (marked : Nat) (pool : Finset Nat)
    (residueX residueY : Finset Nat → Nat → Nat)
    (hprime : ∀ q ∈ pool, Nat.Prime q)
    (δ : NNReal) (hδ : 0 < δ) :
    ∀ᶠ box : Nat in atTop,
      jointTranslationPhaseDensity box marked pool residueX residueY <
        2 * finiteDistinctNNActivity squarePrimeActivityNN pool marked + δ := by
  have hboundary := jointTranslationPhaseBoundary_tendsto_zero pool marked
  have hboundaryEventually :
      ∀ᶠ box : Nat in atTop,
        2 * (pool.powersetCard marked).card *
            ((box : NNReal)⁻¹) ^ 2 < δ :=
    (tendsto_order.1 hboundary).2 δ hδ
  filter_upwards [hboundaryEventually, eventually_ge_atTop 1]
      with box hsmall hbox
  calc
    jointTranslationPhaseDensity box marked pool residueX residueY ≤
        2 * finiteDistinctNNActivity squarePrimeActivityNN pool marked +
          2 * (pool.powersetCard marked).card *
            ((box : NNReal)⁻¹) ^ 2 :=
      jointTranslationPhaseDensity_le_euler_add_boundary
        box marked pool residueX residueY hbox hprime
    _ < 2 * finiteDistinctNNActivity squarePrimeActivityNN pool marked + δ :=
      by
        simpa [add_comm] using
          add_lt_add_left hsmall
            (2 * finiteDistinctNNActivity squarePrimeActivityNN pool marked)

/-- The joint Euler term is controlled by the complete reciprocal-square
mass of the fixed pool; no identity is recharged. -/
theorem finiteDistinctSquarePrimeActivity_le_tail_pow
    (pool : Finset Nat) (marked : Nat) :
    finiteDistinctNNActivity squarePrimeActivityNN pool marked ≤
      (∑ q ∈ pool, squarePrimeActivityNN q) ^ marked :=
  finiteDistinctNNActivity_le_pow_sum squarePrimeActivityNN pool marked

/-- A fixed finite pool above `start` is uniformly bounded by the complete
integer reciprocal-square tail. -/
theorem sum_squarePrimeActivityNN_le_integer_tail
    {pool : Finset Nat} {start : Nat}
    (hstart : 2 ≤ start) (hpool : ∀ q ∈ pool, start ≤ q) :
    (∑ q ∈ pool, squarePrimeActivityNN q) ≤
      (((start : NNReal) - 1)⁻¹) := by
  have hrat := finite_integer_reciprocal_square_tail hstart hpool
  have hsub : (start : Rat) - 1 = ((start - 1 : Nat) : Rat) := by
    rw [Nat.cast_sub (by omega : 1 ≤ start)]
    norm_num
  rw [hsub] at hrat
  simp only [one_div, ← Nat.cast_pow] at hrat
  have hstartNN : (1 : NNReal) ≤ (start : NNReal) := by
    exact_mod_cast (show 1 ≤ start by omega)
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_sum, NNReal.coe_inv, NNReal.coe_sub hstartNN]
  simp_rw [squarePrimeActivityNN, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast]
  norm_num
  rw [show (start : Real) - 1 = ((start - 1 : Nat) : Real) by
    rw [Nat.cast_sub (by omega : 1 ≤ start)]
    norm_num]
  have hreal :
      ((((∑ x ∈ pool, (((x ^ 2 : Nat) : Rat))⁻¹) : Rat)) : Real) ≤
        (((((start - 1 : Nat) : Rat))⁻¹ : Rat) : Real) :=
    (Rat.cast_le).2 hrat
  push_cast at hreal
  simpa [Nat.cast_pow] using hreal

/-- The complete joint Euler contribution of `marked` distinct identities
above `start` is bounded independently of the finite truncation pool. -/
theorem finiteDistinctSquarePrimeActivity_le_integer_tail_pow
    {pool : Finset Nat} {start marked : Nat}
    (hstart : 2 ≤ start) (hpool : ∀ q ∈ pool, start ≤ q) :
    finiteDistinctNNActivity squarePrimeActivityNN pool marked ≤
      (((start : NNReal) - 1)⁻¹) ^ marked := by
  calc
    finiteDistinctNNActivity squarePrimeActivityNN pool marked ≤
        (∑ q ∈ pool, squarePrimeActivityNN q) ^ marked :=
      finiteDistinctSquarePrimeActivity_le_tail_pow pool marked
    _ ≤ (((start : NNReal) - 1)⁻¹) ^ marked := by
      gcongr
      exact sum_squarePrimeActivityNN_le_integer_tail hstart hpool

theorem finiteDistinctSquarePrimeActivity_le_integer_tail_pow_div_factorial
    {pool : Finset Nat} {start marked : Nat}
    (hstart : 2 ≤ start) (hpool : ∀ q ∈ pool, start ≤ q) :
    finiteDistinctNNActivity squarePrimeActivityNN pool marked ≤
      (((start : NNReal) - 1)⁻¹) ^ marked /
        (marked.factorial : NNReal) := by
  calc
    finiteDistinctNNActivity squarePrimeActivityNN pool marked ≤
        (∑ q ∈ pool, squarePrimeActivityNN q) ^ marked /
          (marked.factorial : NNReal) :=
      finiteDistinctNNActivity_le_pow_div_factorial
        squarePrimeActivityNN pool marked
    _ ≤ (((start : NNReal) - 1)⁻¹) ^ marked /
          (marked.factorial : NNReal) := by
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left'
          (sum_squarePrimeActivityNN_le_integer_tail hstart hpool) marked)
        (by positivity)

theorem jointTranslationPhaseDensity_le_integer_tail_factorial_add_boundary
    (box marked : Nat) (pool : Finset Nat)
    (residueX residueY : Finset Nat → Nat → Nat)
    {start : Nat} (hbox : 0 < box) (hstart : 2 ≤ start)
    (hpool : ∀ q ∈ pool, start ≤ q)
    (hprime : ∀ q ∈ pool, Nat.Prime q) :
    jointTranslationPhaseDensity box marked pool residueX residueY ≤
      2 * ((((start : NNReal) - 1)⁻¹) ^ marked /
        (marked.factorial : NNReal)) +
      2 * (pool.powersetCard marked).card *
        ((box : NNReal)⁻¹) ^ 2 := by
  calc
    jointTranslationPhaseDensity box marked pool residueX residueY ≤
        2 * finiteDistinctNNActivity squarePrimeActivityNN pool marked +
          2 * (pool.powersetCard marked).card *
            ((box : NNReal)⁻¹) ^ 2 :=
      jointTranslationPhaseDensity_le_euler_add_boundary
        box marked pool residueX residueY hbox hprime
    _ ≤ 2 * ((((start : NNReal) - 1)⁻¹) ^ marked /
          (marked.factorial : NNReal)) +
        2 * (pool.powersetCard marked).card *
          ((box : NNReal)⁻¹) ^ 2 := by
      gcongr
      exact finiteDistinctSquarePrimeActivity_le_integer_tail_pow_div_factorial
        hstart hpool

/-- Fixed stopped-prefix phase lift with a truncation-independent Euler tail.
The source pool is finite while the box tends to infinity, but the right-hand
side depends only on the common lower cutoff `start`. -/
theorem jointTranslationPhaseDensity_eventually_lt_integer_tail
    (marked : Nat) (pool : Finset Nat)
    (residueX residueY : Finset Nat → Nat → Nat)
    {start : Nat} (hstart : 2 ≤ start)
    (hpool : ∀ q ∈ pool, start ≤ q)
    (hprime : ∀ q ∈ pool, Nat.Prime q)
    (δ : NNReal) (hδ : 0 < δ) :
    ∀ᶠ box : Nat in atTop,
      jointTranslationPhaseDensity box marked pool residueX residueY <
        2 * (((start : NNReal) - 1)⁻¹) ^ marked + δ := by
  filter_upwards [jointTranslationPhaseDensity_eventually_lt_euler_add
      marked pool residueX residueY hprime δ hδ]
      with box hdensity
  exact hdensity.trans_le <| by
    gcongr
    exact finiteDistinctSquarePrimeActivity_le_integer_tail_pow
      hstart hpool

section StoppedSourceSum

variable {σ : Type*} [DecidableEq σ]

/-- The complete positive density after all fixed stopped source records have
been summed.  The phase sum is never conditioned on one incoming row. -/
noncomputable def jointStoppedSourceDensity
    (box marked : Nat) (sources : Finset σ)
    (sourceWeight : σ → NNReal) (pool : σ → Finset Nat)
    (residueX residueY : σ → Finset Nat → Nat → Nat) : NNReal :=
  ∑ source ∈ sources,
    sourceWeight source *
      jointTranslationPhaseDensity box marked (pool source)
        (residueX source) (residueY source)

/-- The summed boundary term of the fixed stopped source family. -/
noncomputable def jointStoppedSourceBoundary
    (box marked : Nat) (sources : Finset σ)
    (sourceWeight : σ → NNReal) (pool : σ → Finset Nat) : NNReal :=
  ∑ source ∈ sources,
    sourceWeight source *
      (2 * ((pool source).powersetCard marked).card *
        ((box : NNReal)⁻¹) ^ 2)

/-- Coefficient-level finite-box bound after every stopped source has already
been summed. -/
theorem jointStoppedSourceDensity_le_integer_tail_add_boundary
    (box marked : Nat) (sources : Finset σ)
    (sourceWeight : σ → NNReal) (pool : σ → Finset Nat)
    (residueX residueY : σ → Finset Nat → Nat → Nat)
    {start : Nat} (hbox : 0 < box) (hstart : 2 ≤ start)
    (hpool : ∀ source ∈ sources, ∀ q ∈ pool source, start ≤ q)
    (hprime : ∀ source ∈ sources, ∀ q ∈ pool source, Nat.Prime q) :
    jointStoppedSourceDensity box marked sources sourceWeight pool
        residueX residueY ≤
      2 * (∑ source ∈ sources, sourceWeight source) *
          (((start : NNReal) - 1)⁻¹) ^ marked +
        jointStoppedSourceBoundary box marked sources sourceWeight pool := by
  classical
  unfold jointStoppedSourceDensity jointStoppedSourceBoundary
  calc
    (∑ source ∈ sources,
        sourceWeight source *
          jointTranslationPhaseDensity box marked (pool source)
            (residueX source) (residueY source)) ≤
      ∑ source ∈ sources,
        sourceWeight source *
          (2 * (((start : NNReal) - 1)⁻¹) ^ marked +
            2 * ((pool source).powersetCard marked).card *
              ((box : NNReal)⁻¹) ^ 2) := by
      apply Finset.sum_le_sum
      intro source hsource
      apply mul_le_mul_right
      calc
        jointTranslationPhaseDensity box marked (pool source)
            (residueX source) (residueY source) ≤
          2 * finiteDistinctNNActivity squarePrimeActivityNN
                (pool source) marked +
            2 * ((pool source).powersetCard marked).card *
              ((box : NNReal)⁻¹) ^ 2 :=
          jointTranslationPhaseDensity_le_euler_add_boundary
            box marked (pool source) (residueX source) (residueY source)
            hbox (hprime source hsource)
        _ ≤ 2 * (((start : NNReal) - 1)⁻¹) ^ marked +
            2 * ((pool source).powersetCard marked).card *
              ((box : NNReal)⁻¹) ^ 2 := by
          gcongr
          exact finiteDistinctSquarePrimeActivity_le_integer_tail_pow
            hstart (hpool source hsource)
    _ = 2 * (∑ source ∈ sources, sourceWeight source) *
          (((start : NNReal) - 1)⁻¹) ^ marked +
        ∑ source ∈ sources,
          sourceWeight source *
            (2 * ((pool source).powersetCard marked).card *
              ((box : NNReal)⁻¹) ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_mul]
      ring

theorem jointStoppedSourceDensity_le_integer_tail_factorial_add_boundary
    (box marked : Nat) (sources : Finset σ)
    (sourceWeight : σ → NNReal) (pool : σ → Finset Nat)
    (residueX residueY : σ → Finset Nat → Nat → Nat)
    {start : Nat} (hbox : 0 < box) (hstart : 2 ≤ start)
    (hpool : ∀ source ∈ sources, ∀ q ∈ pool source, start ≤ q)
    (hprime : ∀ source ∈ sources, ∀ q ∈ pool source, Nat.Prime q) :
    jointStoppedSourceDensity box marked sources sourceWeight pool
        residueX residueY ≤
      2 * (∑ source ∈ sources, sourceWeight source) *
          ((((start : NNReal) - 1)⁻¹) ^ marked /
            (marked.factorial : NNReal)) +
        jointStoppedSourceBoundary box marked sources sourceWeight pool := by
  classical
  unfold jointStoppedSourceDensity jointStoppedSourceBoundary
  calc
    (∑ source ∈ sources,
        sourceWeight source *
          jointTranslationPhaseDensity box marked (pool source)
            (residueX source) (residueY source)) ≤
      ∑ source ∈ sources,
        sourceWeight source *
          (2 * ((((start : NNReal) - 1)⁻¹) ^ marked /
              (marked.factorial : NNReal)) +
            2 * ((pool source).powersetCard marked).card *
              ((box : NNReal)⁻¹) ^ 2) := by
      apply Finset.sum_le_sum
      intro source hsource
      apply mul_le_mul_right
      exact jointTranslationPhaseDensity_le_integer_tail_factorial_add_boundary
        box marked (pool source) (residueX source) (residueY source)
        hbox hstart (hpool source hsource) (hprime source hsource)
    _ = 2 * (∑ source ∈ sources, sourceWeight source) *
          ((((start : NNReal) - 1)⁻¹) ^ marked /
            (marked.factorial : NNReal)) +
        ∑ source ∈ sources,
          sourceWeight source *
            (2 * ((pool source).powersetCard marked).card *
              ((box : NNReal)⁻¹) ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_mul]
      ring

/-- After the finite stopped source family has been fixed and summed, its
complete boundary error tends to zero. -/
theorem jointStoppedSourceBoundary_tendsto_zero
    (marked : Nat) (sources : Finset σ)
    (sourceWeight : σ → NNReal) (pool : σ → Finset Nat) :
    Tendsto
      (fun box : Nat =>
        jointStoppedSourceBoundary box marked sources sourceWeight pool)
      atTop (nhds 0) := by
  unfold jointStoppedSourceBoundary
  simpa only [mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum sources (fun source _ =>
      (tendsto_const_nhds :
        Tendsto (fun _ : Nat => sourceWeight source) atTop
          (nhds (sourceWeight source))).mul
        (jointTranslationPhaseBoundary_tendsto_zero
          (pool source) marked))

/-- The fixed stopped-prefix lift in its final coefficient form.  Its source
mass is the sum of the positive source weights and is independent of the box. -/
theorem jointStoppedSourceDensity_eventually_lt_integer_tail
    (marked : Nat) (sources : Finset σ)
    (sourceWeight : σ → NNReal) (pool : σ → Finset Nat)
    (residueX residueY : σ → Finset Nat → Nat → Nat)
    {start : Nat} (hstart : 2 ≤ start)
    (hpool : ∀ source ∈ sources, ∀ q ∈ pool source, start ≤ q)
    (hprime : ∀ source ∈ sources, ∀ q ∈ pool source, Nat.Prime q)
    (δ : NNReal) (hδ : 0 < δ) :
    ∀ᶠ box : Nat in atTop,
      jointStoppedSourceDensity box marked sources sourceWeight pool
          residueX residueY <
        2 * (∑ source ∈ sources, sourceWeight source) *
            (((start : NNReal) - 1)⁻¹) ^ marked + δ := by
  have hboundary := jointStoppedSourceBoundary_tendsto_zero
    marked sources sourceWeight pool
  have hboundaryEventually :
      ∀ᶠ box : Nat in atTop,
        jointStoppedSourceBoundary box marked sources sourceWeight pool < δ :=
    (tendsto_order.1 hboundary).2 δ hδ
  filter_upwards [hboundaryEventually, eventually_ge_atTop 1]
      with box hsmall hbox
  exact (jointStoppedSourceDensity_le_integer_tail_add_boundary
    box marked sources sourceWeight pool residueX residueY hbox hstart
      hpool hprime).trans_lt <| by
        simpa [add_comm] using
          add_lt_add_left hsmall
            (2 * (∑ source ∈ sources, sourceWeight source) *
              (((start : NNReal) - 1)⁻¹) ^ marked)

end StoppedSourceSum

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecShiftedSubsetTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-!
# Iwaniec's shifted-sieve divisor-lattice transport

This is the finite subset form of the normalization used in Iwaniec (1978),
Lemma 1.  The same lower coefficient is evaluated at two coordinatewise
ordered denominator systems.  Its normalized main sum improves when the
denominators increase.
-/

def iwaniecShiftedSubsetMain
    {α : Type*} [DecidableEq α] (U : Finset α)
    (denominator : α → Real) (coefficient : Finset α → Real) : Real :=
  ∑ S ∈ U.powerset,
    coefficient S * ∏ i ∈ S, (denominator i)⁻¹

def iwaniecShiftedSubsetCumulative
    {α : Type*} [DecidableEq α]
    (coefficient : Finset α → Real) (T : Finset α) : Real :=
  ∑ S ∈ T.powerset, coefficient S

def iwaniecShiftedSubsetEuler
    {α : Type*} [DecidableEq α] (U : Finset α)
    (denominator : α → Real) : Real :=
  ∏ i ∈ U, (1 - (denominator i)⁻¹)

def iwaniecShiftedSubsetOdds
    {α : Type*} [DecidableEq α] (T : Finset α)
    (denominator : α → Real) : Real :=
  ∏ i ∈ T, (denominator i - 1)⁻¹

theorem iwaniecShiftedSubsetMain_insert
    {α : Type*} [DecidableEq α]
    {a : α} {U : Finset α} (ha : a ∉ U)
    (denominator : α → Real) (coefficient : Finset α → Real) :
    iwaniecShiftedSubsetMain (insert a U) denominator coefficient =
      iwaniecShiftedSubsetMain U denominator coefficient +
        (denominator a)⁻¹ *
          iwaniecShiftedSubsetMain U denominator
            (fun S => coefficient (insert a S)) := by
  classical
  unfold iwaniecShiftedSubsetMain
  rw [Finset.sum_powerset_insert ha]
  congr 1
  calc
    (∑ S ∈ U.powerset,
        coefficient (insert a S) *
          ∏ i ∈ insert a S, (denominator i)⁻¹) =
      ∑ S ∈ U.powerset,
        coefficient (insert a S) *
          ((denominator a)⁻¹ * ∏ i ∈ S, (denominator i)⁻¹) := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [Finset.prod_insert]
            exact fun hmem => ha (Finset.mem_powerset.mp hS hmem)
    _ = (denominator a)⁻¹ *
        ∑ S ∈ U.powerset,
          coefficient (insert a S) *
            ∏ i ∈ S, (denominator i)⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _hS
          ring

theorem iwaniecShiftedSubsetCumulative_insert
    {α : Type*} [DecidableEq α]
    {a : α} {U : Finset α} (ha : a ∉ U)
    (coefficient : Finset α → Real) :
    iwaniecShiftedSubsetCumulative coefficient (insert a U) =
      iwaniecShiftedSubsetCumulative coefficient U +
        iwaniecShiftedSubsetCumulative
          (fun S => coefficient (insert a S)) U := by
  classical
  unfold iwaniecShiftedSubsetCumulative
  exact Finset.sum_powerset_insert ha coefficient

theorem iwaniecShiftedSubsetEuler_insert
    {α : Type*} [DecidableEq α]
    {a : α} {U : Finset α} (ha : a ∉ U)
    (denominator : α → Real) :
    iwaniecShiftedSubsetEuler (insert a U) denominator =
      (1 - (denominator a)⁻¹) *
        iwaniecShiftedSubsetEuler U denominator := by
  simp [iwaniecShiftedSubsetEuler, Finset.prod_insert ha]

theorem iwaniecShiftedSubsetOdds_insert
    {α : Type*} [DecidableEq α]
    {a : α} {U : Finset α} (ha : a ∉ U)
    (denominator : α → Real) :
    iwaniecShiftedSubsetOdds (insert a U) denominator =
      (denominator a - 1)⁻¹ *
        iwaniecShiftedSubsetOdds U denominator := by
  simp [iwaniecShiftedSubsetOdds, Finset.prod_insert ha]

/-- Exact divisor-lattice normalization identity behind the shifted sieve. -/
theorem iwaniecShiftedSubsetMain_eq_euler_mul_cumulative
    {α : Type*} [DecidableEq α]
    (U : Finset α) (denominator : α → Real)
    (coefficient : Finset α → Real)
    (hzero : ∀ i ∈ U, denominator i ≠ 0)
    (hone : ∀ i ∈ U, denominator i ≠ 1) :
    iwaniecShiftedSubsetMain U denominator coefficient =
      iwaniecShiftedSubsetEuler U denominator *
        ∑ T ∈ U.powerset,
          iwaniecShiftedSubsetCumulative coefficient T *
            iwaniecShiftedSubsetOdds T denominator := by
  classical
  induction U using Finset.induction_on generalizing coefficient with
  | empty =>
      simp [iwaniecShiftedSubsetMain, iwaniecShiftedSubsetEuler,
        iwaniecShiftedSubsetCumulative, iwaniecShiftedSubsetOdds]
  | @insert a U ha ih =>
      have haZero : denominator a ≠ 0 := hzero a (by simp)
      have haOne : denominator a ≠ 1 := hone a (by simp)
      have hUZero : ∀ i ∈ U, denominator i ≠ 0 := by
        intro i hi
        exact hzero i (by simp [hi])
      have hUOne : ∀ i ∈ U, denominator i ≠ 1 := by
        intro i hi
        exact hone i (by simp [hi])
      rw [iwaniecShiftedSubsetMain_insert ha,
        ih coefficient hUZero hUOne,
        ih (fun S => coefficient (insert a S)) hUZero hUOne,
        iwaniecShiftedSubsetEuler_insert ha,
        Finset.sum_powerset_insert ha]
      have hcumulative (T : Finset α) (hT : T ∈ U.powerset) :
          iwaniecShiftedSubsetCumulative coefficient (insert a T) =
            iwaniecShiftedSubsetCumulative coefficient T +
              iwaniecShiftedSubsetCumulative
                (fun S => coefficient (insert a S)) T := by
        apply iwaniecShiftedSubsetCumulative_insert
        exact fun hmem => ha (Finset.mem_powerset.mp hT hmem)
      have hodds (T : Finset α) (hT : T ∈ U.powerset) :
          iwaniecShiftedSubsetOdds (insert a T) denominator =
            (denominator a - 1)⁻¹ *
              iwaniecShiftedSubsetOdds T denominator := by
        apply iwaniecShiftedSubsetOdds_insert
        exact fun hmem => ha (Finset.mem_powerset.mp hT hmem)
      have hsumInsert :
          (∑ T ∈ U.powerset,
              iwaniecShiftedSubsetCumulative coefficient (insert a T) *
                iwaniecShiftedSubsetOdds (insert a T) denominator) =
            (denominator a - 1)⁻¹ *
              ((∑ T ∈ U.powerset,
                  iwaniecShiftedSubsetCumulative coefficient T *
                    iwaniecShiftedSubsetOdds T denominator) +
                ∑ T ∈ U.powerset,
                  iwaniecShiftedSubsetCumulative
                      (fun S => coefficient (insert a S)) T *
                    iwaniecShiftedSubsetOdds T denominator) := by
        calc
          (∑ T ∈ U.powerset,
              iwaniecShiftedSubsetCumulative coefficient (insert a T) *
                iwaniecShiftedSubsetOdds (insert a T) denominator) =
              ∑ T ∈ U.powerset,
                ((denominator a - 1)⁻¹ *
                    (iwaniecShiftedSubsetCumulative coefficient T *
                      iwaniecShiftedSubsetOdds T denominator) +
                  (denominator a - 1)⁻¹ *
                    (iwaniecShiftedSubsetCumulative
                        (fun S => coefficient (insert a S)) T *
                      iwaniecShiftedSubsetOdds T denominator)) := by
            apply Finset.sum_congr rfl
            intro T hT
            rw [hcumulative T hT, hodds T hT]
            ring
          _ = (denominator a - 1)⁻¹ *
                (∑ T ∈ U.powerset,
                  iwaniecShiftedSubsetCumulative coefficient T *
                    iwaniecShiftedSubsetOdds T denominator) +
              (denominator a - 1)⁻¹ *
                ∑ T ∈ U.powerset,
                  iwaniecShiftedSubsetCumulative
                      (fun S => coefficient (insert a S)) T *
                    iwaniecShiftedSubsetOdds T denominator := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ = _ := by ring
      rw [hsumInsert]
      field_simp [haZero, haOne]
      ring

theorem iwaniecShiftedSubsetEuler_pos
    {α : Type*} [DecidableEq α]
    (U : Finset α) (denominator : α → Real)
    (hone : ∀ i ∈ U, 1 < denominator i) :
    0 < iwaniecShiftedSubsetEuler U denominator := by
  unfold iwaniecShiftedSubsetEuler
  apply Finset.prod_pos
  intro i hi
  have h := hone i hi
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

theorem iwaniecShiftedSubsetOdds_nonneg
    {α : Type*} [DecidableEq α]
    (T : Finset α) (denominator : α → Real)
    (hone : ∀ i ∈ T, 1 < denominator i) :
    0 ≤ iwaniecShiftedSubsetOdds T denominator := by
  unfold iwaniecShiftedSubsetOdds
  apply Finset.prod_nonneg
  intro i hi
  exact le_of_lt (inv_pos.mpr (sub_pos.mpr (hone i hi)))

theorem iwaniecShiftedSubsetOdds_mono
    {α : Type*} [DecidableEq α]
    (T : Finset α) (small large : α → Real)
    (hsmall : ∀ i ∈ T, 1 < small i)
    (hlarge : ∀ i ∈ T, small i ≤ large i) :
    iwaniecShiftedSubsetOdds T large ≤
      iwaniecShiftedSubsetOdds T small := by
  unfold iwaniecShiftedSubsetOdds
  apply Finset.prod_le_prod₀
  · intro i hi
    have hsmallPos : 0 < small i - 1 := sub_pos.mpr (hsmall i hi)
    have hlargePos : 0 < large i - 1 :=
      hsmallPos.trans_le (sub_le_sub_right (hlarge i hi) 1)
    exact le_of_lt (inv_pos.mpr hlargePos)
  · intro i hi
    have hsmallPos : 0 < small i - 1 := sub_pos.mpr (hsmall i hi)
    have hden : small i - 1 ≤ large i - 1 := sub_le_sub_right (hlarge i hi) 1
    have hlargePos : 0 < large i - 1 := hsmallPos.trans_le hden
    exact (inv_le_inv₀ hlargePos hsmallPos).2 hden

/-- Iwaniec's shifted normalized lower main sum is monotone under a
coordinatewise increase of the paired prime denominators. -/
theorem iwaniec_shifted_normalized_main_mono
    {α : Type*} [DecidableEq α]
    (U : Finset α) (reference actual : α → Real)
    (coefficient : Finset α → Real)
    (href : ∀ i ∈ U, 1 < reference i)
    (hordered : ∀ i ∈ U, reference i ≤ actual i)
    (hempty : coefficient ∅ = 1)
    (hlower : ∀ T ∈ U.powerset, T.Nonempty →
      iwaniecShiftedSubsetCumulative coefficient T ≤ 0) :
    iwaniecShiftedSubsetEuler U actual *
        iwaniecShiftedSubsetMain U reference coefficient ≤
      iwaniecShiftedSubsetEuler U reference *
        iwaniecShiftedSubsetMain U actual coefficient := by
  have hactual : ∀ i ∈ U, 1 < actual i := by
    intro i hi
    exact (href i hi).trans_le (hordered i hi)
  have hrefZero : ∀ i ∈ U, reference i ≠ 0 := by
    intro i hi
    exact ne_of_gt (zero_lt_one.trans (href i hi))
  have hrefOne : ∀ i ∈ U, reference i ≠ 1 := by
    intro i hi
    exact ne_of_gt (href i hi)
  have hactualZero : ∀ i ∈ U, actual i ≠ 0 := by
    intro i hi
    exact ne_of_gt (zero_lt_one.trans (hactual i hi))
  have hactualOne : ∀ i ∈ U, actual i ≠ 1 := by
    intro i hi
    exact ne_of_gt (hactual i hi)
  rw [iwaniecShiftedSubsetMain_eq_euler_mul_cumulative
      U reference coefficient hrefZero hrefOne,
    iwaniecShiftedSubsetMain_eq_euler_mul_cumulative
      U actual coefficient hactualZero hactualOne]
  have hnormalized :
      (∑ T ∈ U.powerset,
          iwaniecShiftedSubsetCumulative coefficient T *
            iwaniecShiftedSubsetOdds T reference) ≤
        ∑ T ∈ U.powerset,
          iwaniecShiftedSubsetCumulative coefficient T *
            iwaniecShiftedSubsetOdds T actual := by
    apply Finset.sum_le_sum
    intro T hT
    by_cases hTEmpty : T = ∅
    · subst T
      simp [iwaniecShiftedSubsetCumulative,
        iwaniecShiftedSubsetOdds, hempty]
    · have hTSubset := Finset.mem_powerset.mp hT
      have hcum := hlower T hT (Finset.nonempty_iff_ne_empty.mpr hTEmpty)
      have hodds := iwaniecShiftedSubsetOdds_mono T reference actual
        (fun i hi => href i (hTSubset hi))
        (fun i hi => hordered i (hTSubset hi))
      exact mul_le_mul_of_nonpos_left hodds hcum
  have hrefEuler := iwaniecShiftedSubsetEuler_pos U reference href
  have hactualEuler := iwaniecShiftedSubsetEuler_pos U actual hactual
  nlinarith [mul_le_mul_of_nonneg_left hnormalized
    (le_of_lt (mul_pos hactualEuler hrefEuler))]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecWeightedLowerTree -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- One ordered sublist contribution with an arbitrary multiplicative factor
weight.  The Iwaniec main term later takes `factorWeight p = 1 / p`. -/
def iwaniecWeightedContinuationTerm
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) : List α → List α → Real
  | _selected, [] => 1
  | selected, factor :: tail =>
      if selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        -(factorWeight factor *
          iwaniecWeightedContinuationTerm r evenRestriction factorWeight
            (selected ++ [factor]) tail)
      else
        0

def iwaniecWeightedExpansionSum
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) : Real :=
  (tail.sublists.map fun extension =>
    iwaniecWeightedContinuationTerm r evenRestriction factorWeight
      selected extension).sum

/-- Weighted form of Iwaniec's scanning recursion. -/
def iwaniecWeightedLowerTreeSum
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) : List α → List α → Real
  | _selected, [] => 1
  | selected, factor :: tail =>
      let skipped := iwaniecWeightedLowerTreeSum r evenRestriction
        factorWeight selected tail
      if selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        skipped - factorWeight factor *
          iwaniecWeightedLowerTreeSum r evenRestriction factorWeight
            (selected ++ [factor]) tail
      else
        skipped

theorem List.sum_map_neg_mul
    {α : Type*} (values : List α) (fixedValue : Real)
    (weight : α → Real) :
    (values.map fun value => -(fixedValue * weight value)).sum =
      -fixedValue * (values.map weight).sum := by
  induction values with
  | nil => simp
  | cons value values ih => simp [ih, mul_add]

/-- The explicit weighted sublist sum and the paper's recursive main-term
tree are identical. -/
theorem iwaniecWeightedExpansionSum_eq_tree
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (factorWeight : α → Real) (selected tail : List α) :
    iwaniecWeightedExpansionSum r evenRestriction factorWeight selected tail =
      iwaniecWeightedLowerTreeSum r evenRestriction factorWeight selected tail := by
  induction tail generalizing selected with
  | nil =>
      simp [iwaniecWeightedExpansionSum, iwaniecWeightedContinuationTerm,
        iwaniecWeightedLowerTreeSum]
  | cons factor tail ih =>
      rw [iwaniecWeightedExpansionSum, List.sublists_cons]
      change
        ((tail.sublists.flatMap fun extension =>
            [extension, factor :: extension]).map
          (fun extension =>
            iwaniecWeightedContinuationTerm r evenRestriction factorWeight
              selected extension)).sum = _
      rw [List.sum_map_flatMap_pair]
      change iwaniecWeightedExpansionSum r evenRestriction factorWeight
          selected tail +
        (tail.sublists.map fun extension =>
          iwaniecWeightedContinuationTerm r evenRestriction factorWeight
            selected (factor :: extension)).sum = _
      rw [ih, iwaniecWeightedLowerTreeSum]
      by_cases hselect :
          selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected factor)
      · rw [if_pos hselect]
        simp_rw [iwaniecWeightedContinuationTerm, if_pos hselect]
        rw [List.sum_map_neg_mul]
        change iwaniecWeightedLowerTreeSum r evenRestriction factorWeight
            selected tail + (-factorWeight factor) *
            iwaniecWeightedExpansionSum r evenRestriction factorWeight
              (selected ++ [factor]) tail = _
        rw [ih]
        ring
      · rw [if_neg hselect]
        simp_rw [iwaniecWeightedContinuationTerm, if_neg hselect]
        simp

def iwaniecListEulerProduct
    {α : Type*} (factorWeight : α → Real) (factors : List α) : Real :=
  (factors.map fun factor => 1 - factorWeight factor).prod

/-- With no cubic deletion and no depth truncation, the weighted tree is the
literal finite Euler product. -/
theorem iwaniecWeightedLowerTreeSum_eq_euler_of_depth
    {α : Type*} (r : Nat) (factorWeight : α → Real)
    (selected tail : List α)
    (hdepth : selected.length + tail.length < 2 * r) :
    iwaniecWeightedLowerTreeSum r (fun _selected _factor => true)
        factorWeight selected tail =
      iwaniecListEulerProduct factorWeight tail := by
  induction tail generalizing selected with
  | nil =>
      simp [iwaniecWeightedLowerTreeSum, iwaniecListEulerProduct]
  | cons factor tail ih =>
      simp only [List.length_cons] at hdepth
      rw [iwaniecWeightedLowerTreeSum]
      have hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ (true : Bool)) := by
        constructor
        · omega
        · simp
      rw [if_pos hselect]
      rw [ih selected (by omega)]
      rw [ih (selected ++ [factor]) (by
        simp only [List.length_append, List.length_singleton]
        omega)]
      simp [iwaniecListEulerProduct]
      ring

theorem iwaniecWeightedLowerTreeSum_root_eq_euler
    {α : Type*} (factorWeight : α → Real) (factors : List α) :
    iwaniecWeightedLowerTreeSum (factors.length + 1)
        (fun _selected _factor => true) factorWeight [] factors =
      iwaniecListEulerProduct factorWeight factors := by
  apply iwaniecWeightedLowerTreeSum_eq_euler_of_depth
  simp only [List.length_nil, zero_add]
  omega

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicMainExpansion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators
open Finset Nat UniqueFactorizationMonoid


def iwaniecReciprocalFactorWeight (factor : Nat) : Real :=
  (factor : Real)⁻¹

theorem iwaniecWeightedContinuationTerm_reciprocal_eq
    (r y : Nat) (selected extension : List Nat)
    (hnonzero : ∀ factor ∈ extension, factor ≠ 0) :
    iwaniecWeightedContinuationTerm r (iwaniecCubicEvenRestriction y)
        iwaniecReciprocalFactorWeight selected extension =
      (iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y)
          selected extension : Int) * (extension.prod : Real)⁻¹ := by
  induction extension generalizing selected with
  | nil =>
      simp [iwaniecWeightedContinuationTerm,
        iwaniecLowerContinuationTerm]
  | cons factor extension ih =>
      have hfactor := hnonzero factor (by simp)
      have htail : ∀ next ∈ extension, next ≠ 0 := by
        intro next hnext
        exact hnonzero next (by simp [hnext])
      rw [iwaniecWeightedContinuationTerm,
        iwaniecLowerContinuationTerm]
      by_cases hselect :
          selected.length + 1 < 2 * r ∧
            (Even selected.length ∨
              iwaniecCubicEvenRestriction y selected factor)
      · rw [if_pos hselect, if_pos hselect, ih _ htail]
        simp only [Int.cast_neg, Int.cast_mul, List.prod_cons,
          Nat.cast_mul, iwaniecReciprocalFactorWeight]
        rw [mul_inv_rev]
        ring
      · rw [if_neg hselect, if_neg hselect]
        simp

def iwaniecCubicWeightedMainExpansion
    (r y : Nat) (factors : Finset Nat) : Real :=
  iwaniecWeightedExpansionSum r (iwaniecCubicEvenRestriction y)
    iwaniecReciprocalFactorWeight [] (iwaniecDescendingFactors factors)

theorem sum_iwaniecOrderedFactorSublists_eq_weightedExpansion
    (r y : Nat) (factors : Finset Nat) :
    (∑ ordered ∈ iwaniecOrderedFactorSublists factors,
        iwaniecWeightedContinuationTerm r
          (iwaniecCubicEvenRestriction y)
          iwaniecReciprocalFactorWeight [] ordered) =
      iwaniecCubicWeightedMainExpansion r y factors := by
  rfl

theorem product_normalizedFactors_toFinset
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (normalizedFactors (∏ q ∈ Q, q)).toFinset = Q := by
  rw [Nat.factors_eq]
  exact Nat.primeFactors_prod hprime

theorem vaughanIntervalSieve_iwaniecCubic_mainSum_eq_expansion
    (Q : Finset Nat) (lower length r y : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (vaughanIntervalSieve Q lower length hprime).mainSum
        (iwaniecCubicLowerMoebius r y) =
      iwaniecCubicWeightedMainExpansion r y Q := by
  let product := ∏ q ∈ Q, q
  let factors := (normalizedFactors product).toFinset
  have hsquare := primeFinsetProduct_squarefree Q hprime
  have hproduct : product ≠ 0 := hsquare.ne_zero
  have hfactors : factors = Q := by
    simpa [factors, product] using
      product_normalizedFactors_toFinset Q hprime
  have hfilter :
      (∑ d ∈ product.divisors,
          iwaniecCubicLowerMoebius r y d * vaughanIntervalNu d) =
        ∑ d ∈ product.divisors with Squarefree d,
          iwaniecCubicLowerMoebius r y d * vaughanIntervalNu d := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hdDvd := (Nat.mem_divisors.mp hd).1
    exact (hnot (Finset.mem_filter.mpr
      ⟨hd, Squarefree.squarefree_of_dvd hdDvd hsquare⟩)).elim
  unfold BoundingSieve.mainSum
  change (∑ d ∈ product.divisors,
      iwaniecCubicLowerMoebius r y d * vaughanIntervalNu d) = _
  rw [hfilter, Nat.sum_divisors_filter_squarefree hproduct]
  change (∑ subset ∈ factors.powerset,
      iwaniecCubicLowerMoebius r y subset.val.prod *
        vaughanIntervalNu subset.val.prod) = _
  calc
    _ = ∑ subset ∈ factors.powerset,
        iwaniecWeightedContinuationTerm r
          (iwaniecCubicEvenRestriction y)
          iwaniecReciprocalFactorWeight []
          (iwaniecDescendingFactors subset) := by
      apply Finset.sum_congr rfl
      intro subset hsubset
      have hsubsetQ : subset ⊆ Q := by
        have := Finset.mem_powerset.mp hsubset
        simpa [hfactors] using this
      have hsubsetPrime : ∀ p ∈ subset, Nat.Prime p := by
        intro p hp
        exact hprime p (hsubsetQ hp)
      have hsubsetSquare := primeFinsetProduct_squarefree subset hsubsetPrime
      have hsubsetProduct : subset.val.prod ≠ 0 := by
        rw [Finset.prod_val]
        exact hsubsetSquare.ne_zero
      have hcoefficient := iwaniecCubicLowerMoebiusInt_subset_prod
        (n := product) (r := r) (y := y) subset
        (by simpa [factors, product] using hsubset)
      have hweighted := iwaniecWeightedContinuationTerm_reciprocal_eq
        r y [] (iwaniecDescendingFactors subset) (by
          intro p hp
          have hpMem : p ∈ subset := by
            simpa [iwaniecDescendingFactors] using hp
          exact (hsubsetPrime p hpMem).ne_zero)
      unfold iwaniecCubicLowerMoebius
      rw [hcoefficient,
        vaughanIntervalNu_apply_of_ne_zero hsubsetProduct]
      rw [hweighted]
      rw [iwaniecDescendingFactors_prod]
      rw [Finset.prod_val]
      congr 3
    _ = ∑ ordered ∈ iwaniecOrderedFactorSublists factors,
        iwaniecWeightedContinuationTerm r
          (iwaniecCubicEvenRestriction y)
          iwaniecReciprocalFactorWeight [] ordered :=
      sum_powerset_iwaniecDescendingFactors factors _
    _ = _ := by
      rw [hfactors]
      exact sum_iwaniecOrderedFactorSublists_eq_weightedExpansion r y Q

theorem vaughanIntervalSieve_iwaniecCubic_mainSum_eq_tree
    (Q : Finset Nat) (lower length r y : Nat)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (vaughanIntervalSieve Q lower length hprime).mainSum
        (iwaniecCubicLowerMoebius r y) =
      iwaniecWeightedLowerTreeSum r (iwaniecCubicEvenRestriction y)
        iwaniecReciprocalFactorWeight []
        (iwaniecDescendingFactors Q) := by
  rw [vaughanIntervalSieve_iwaniecCubic_mainSum_eq_expansion]
  exact iwaniecWeightedExpansionSum_eq_tree _ _ _ _ _

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicShiftedTransport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


def iwaniecCubicShiftedSubsetCoefficient
    (r y : Nat) (S : Finset Nat) : Real :=
  iwaniecCubicLowerMoebius r y (S.prod id)

def iwaniecCubicShiftedMain
    (r y : Nat) (reference : Finset Nat)
    (actualDenominator : Nat → Nat) : Real :=
  iwaniecShiftedSubsetMain reference
    (fun p => (actualDenominator p : Real))
    (iwaniecCubicShiftedSubsetCoefficient r y)

theorem iwaniecCubicShiftedSubsetCoefficient_empty
    (r y : Nat) :
    iwaniecCubicShiftedSubsetCoefficient r y ∅ = 1 := by
  simp [iwaniecCubicShiftedSubsetCoefficient,
    iwaniecCubicLowerMoebius, iwaniecCubicLowerMoebiusInt,
    iwaniecLowerContinuationTerm, iwaniecDescendingFactors]

theorem iwaniecCubicShiftedSubsetCumulative_eq_divisorSum
    {r y : Nat} {T : Finset Nat}
    (hprime : ∀ p ∈ T, Nat.Prime p) :
    iwaniecShiftedSubsetCumulative
        (iwaniecCubicShiftedSubsetCoefficient r y) T =
      ∑ d ∈ (T.prod id).divisors,
        iwaniecCubicLowerMoebius r y d := by
  have hsquare : Squarefree (T.prod id) := by
    simpa using primeFinsetProduct_squarefree T hprime
  have hproduct : T.prod id ≠ 0 := hsquare.ne_zero
  have hfactors :
      (UniqueFactorizationMonoid.normalizedFactors
        (T.prod id)).toFinset = T := by
    simpa using product_normalizedFactors_toFinset T hprime
  unfold iwaniecShiftedSubsetCumulative
    iwaniecCubicShiftedSubsetCoefficient
  calc
    (∑ S ∈ T.powerset,
        iwaniecCubicLowerMoebius r y (S.prod id)) =
        ∑ S ∈
            (UniqueFactorizationMonoid.normalizedFactors
              (T.prod id)).toFinset.powerset,
          iwaniecCubicLowerMoebius r y S.val.prod := by
      rw [hfactors]
      apply Finset.sum_congr rfl
      intro S _hS
      rw [Finset.prod_val]
    _ = ∑ d ∈ (T.prod id).divisors with Squarefree d,
          iwaniecCubicLowerMoebius r y d :=
      (Nat.sum_divisors_filter_squarefree hproduct).symm
    _ = ∑ d ∈ (T.prod id).divisors,
          iwaniecCubicLowerMoebius r y d := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hnot
      have hdDvd := (Nat.mem_divisors.mp hd).1
      exact (hnot (Finset.mem_filter.mpr
        ⟨hd, Squarefree.squarefree_of_dvd hdDvd hsquare⟩)).elim

theorem iwaniecCubicShiftedSubsetCumulative_nonpos
    {r y : Nat} (hr : 0 < r) {U T : Finset Nat}
    (hprime : ∀ p ∈ U, Nat.Prime p)
    (hT : T ∈ U.powerset) (hTNonempty : T.Nonempty) :
    iwaniecShiftedSubsetCumulative
        (iwaniecCubicShiftedSubsetCoefficient r y) T ≤ 0 := by
  have hTSubset := Finset.mem_powerset.mp hT
  have hprimeT : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    exact hprime p (hTSubset hp)
  rw [iwaniecCubicShiftedSubsetCumulative_eq_divisorSum hprimeT]
  have hprodNeOne : T.prod id ≠ 1 := by
    intro hprod
    obtain ⟨p, hp⟩ := hTNonempty
    have hpDvd : p ∣ T.prod id := Finset.dvd_prod_of_mem id hp
    rw [hprod] at hpDvd
    exact (hprimeT p hp).not_dvd_one hpDvd
  have hlower := iwaniecCubicLowerMoebius_isLower
    r y hr (T.prod id)
  rw [if_neg hprodNeOne] at hlower
  exact hlower

/-- Cubic specialization of Iwaniec's 1978 shifted-sieve Lemma 1.  The
coefficient and every subset occurrence stay on the reference prime carrier;
only its paired divisor denominator is transported. -/
theorem iwaniecCubic_shifted_normalized_main_mono
    {r y : Nat} (hr : 0 < r) (reference : Finset Nat)
    (actualDenominator : Nat → Nat)
    (hprime : ∀ p ∈ reference, Nat.Prime p)
    (hordered : ∀ p ∈ reference, p ≤ actualDenominator p) :
    iwaniecShiftedSubsetEuler reference
          (fun p => (actualDenominator p : Real)) *
        iwaniecCubicShiftedMain r y reference id ≤
      iwaniecShiftedSubsetEuler reference (fun p => (p : Real)) *
        iwaniecCubicShiftedMain r y reference actualDenominator := by
  unfold iwaniecCubicShiftedMain
  apply iwaniec_shifted_normalized_main_mono
  · intro p hp
    exact_mod_cast (hprime p hp).one_lt
  · intro p hp
    exact_mod_cast hordered p hp
  · exact iwaniecCubicShiftedSubsetCoefficient_empty r y
  · intro T hT hTNonempty
    exact iwaniecCubicShiftedSubsetCumulative_nonpos
      hr hprime hT hTNonempty

theorem finsetNat_reciprocalProduct (S : Finset Nat) :
    (∏ p ∈ S, (p : Real)⁻¹) =
      ((S.prod (fun p : Nat => p) : Nat) : Real)⁻¹ := by
  push_cast
  exact Finset.prod_inv_distrib _

/-- The unshifted reference main is exactly the already formalized literal
cubic weighted tree expansion. -/
theorem iwaniecCubicShiftedMain_id_eq_weightedExpansion
    (r y : Nat) (reference : Finset Nat)
    (hprime : ∀ p ∈ reference, Nat.Prime p) :
    iwaniecCubicShiftedMain r y reference id =
      iwaniecCubicWeightedMainExpansion r y reference := by
  let product := ∏ p ∈ reference, p
  have hfactors :
      (UniqueFactorizationMonoid.normalizedFactors product).toFinset =
        reference := by
    simpa [product] using
      product_normalizedFactors_toFinset reference hprime
  unfold iwaniecCubicShiftedMain iwaniecShiftedSubsetMain
    iwaniecCubicShiftedSubsetCoefficient
  calc
    (∑ S ∈ reference.powerset,
        iwaniecCubicLowerMoebius r y (S.prod id) *
          ∏ p ∈ S, ((id p : Nat) : Real)⁻¹) =
      ∑ S ∈ reference.powerset,
        iwaniecWeightedContinuationTerm r
          (iwaniecCubicEvenRestriction y)
          iwaniecReciprocalFactorWeight []
          (iwaniecDescendingFactors S) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hSSubset := Finset.mem_powerset.mp hS
      have hSPrime : ∀ p ∈ S, Nat.Prime p := by
        intro p hp
        exact hprime p (hSSubset hp)
      have hcoefficient := iwaniecCubicLowerMoebiusInt_subset_prod
        (n := product) (r := r) (y := y) S (by
          rw [hfactors]
          exact hS)
      rw [Finset.prod_val] at hcoefficient
      have hweighted := iwaniecWeightedContinuationTerm_reciprocal_eq
        r y [] (iwaniecDescendingFactors S) (by
          intro p hp
          have hpMem : p ∈ S := by
            simpa [iwaniecDescendingFactors] using hp
          exact (hSPrime p hpMem).ne_zero)
      unfold iwaniecCubicLowerMoebius
      rw [hcoefficient]
      simp only [id_eq]
      rw [finsetNat_reciprocalProduct]
      rw [hweighted, iwaniecDescendingFactors_prod]
    _ = ∑ ordered ∈ iwaniecOrderedFactorSublists reference,
        iwaniecWeightedContinuationTerm r
          (iwaniecCubicEvenRestriction y)
          iwaniecReciprocalFactorWeight [] ordered :=
      sum_powerset_iwaniecDescendingFactors reference _
    _ = _ :=
      sum_iwaniecOrderedFactorSublists_eq_weightedExpansion r y reference

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecShiftedPrimePairing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


/-- The `i`-th member of any increasing finite prime set is no smaller than
the `i`-th prime.  This is the ordered prime pairing used in Iwaniec (1978). -/
theorem nthPrime_le_primeFinset_orderEmbOfFin
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q)
    (i : Fin Q.card) :
    Nat.nth Nat.Prime i ≤ Q.orderEmbOfFin rfl i := by
  let embedding := (Q.orderEmbOfFin rfl).toEmbedding
  let initialImage : Finset Nat := (Finset.Iic i).map embedding
  have hsubset : initialImage ⊆
      (Finset.range (Q.orderEmbOfFin rfl i + 1)).filter Nat.Prime := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hq
    change Q.orderEmbOfFin rfl j ∈
      (Finset.range (Q.orderEmbOfFin rfl i + 1)).filter Nat.Prime
    have hjLe : j ≤ i := Finset.mem_Iic.mp hj
    have hvalueLe : Q.orderEmbOfFin rfl j ≤ Q.orderEmbOfFin rfl i :=
      (Q.orderEmbOfFin rfl).monotone hjLe
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),
      hprime _ (Q.orderEmbOfFin_mem rfl j)⟩
  have hcard := Finset.card_le_card hsubset
  have hinitialCard : initialImage.card = i + 1 := by
    simp [initialImage, embedding]
  rw [hinitialCard, ← Nat.count_eq_card_filter_range] at hcard
  have hiCount : (i : Nat) <
      Nat.count Nat.Prime (Q.orderEmbOfFin rfl i + 1) := by
    omega
  have hnthLt := Nat.nth_lt_of_lt_count hiCount
  omega

noncomputable def iwaniecNthPrimeOrderEmbedding (K : Nat) :
    Fin K ↪o Nat :=
  OrderEmbedding.ofStrictMono (fun i : Fin K => Nat.nth Nat.Prime i) (by
    intro i j hij
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (by exact_mod_cast hij))

def iwaniecReferencePrimePool (K : Nat) : Finset Nat :=
  Finset.univ.map (iwaniecNthPrimeOrderEmbedding K).toEmbedding

@[simp]
theorem iwaniecReferencePrimePool_card (K : Nat) :
    (iwaniecReferencePrimePool K).card = K := by
  simp [iwaniecReferencePrimePool]

theorem iwaniecReferencePrimePool_prime (K : Nat) :
    ∀ p ∈ iwaniecReferencePrimePool K, Nat.Prime p := by
  intro p hp
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_map.mp hp
  exact Nat.prime_nth_prime i

theorem iwaniecReferencePrimePool_orderEmb_eq (K : Nat) :
    (iwaniecReferencePrimePool K).orderEmbOfFin
        (iwaniecReferencePrimePool_card K) =
      iwaniecNthPrimeOrderEmbedding K := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  apply Finset.mem_map.mpr
  exact ⟨i, Finset.mem_univ i, rfl⟩

noncomputable def iwaniecActualPrimeForReference
    (Q : Finset Nat) (p : Nat) : Nat :=
  if hp : p ∈ iwaniecReferencePrimePool Q.card then
    Q.orderEmbOfFin rfl
      (((iwaniecReferencePrimePool Q.card).orderIsoOfFin
        (iwaniecReferencePrimePool_card Q.card)).symm ⟨p, hp⟩)
  else
    p

theorem iwaniecActualPrimeForReference_mem
    (Q : Finset Nat) {p : Nat}
    (hp : p ∈ iwaniecReferencePrimePool Q.card) :
    iwaniecActualPrimeForReference Q p ∈ Q := by
  unfold iwaniecActualPrimeForReference
  rw [dif_pos hp]
  exact Q.orderEmbOfFin_mem rfl _

theorem iwaniecActualPrimeForReference_prime
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q)
    {p : Nat} (hp : p ∈ iwaniecReferencePrimePool Q.card) :
    Nat.Prime (iwaniecActualPrimeForReference Q p) :=
  hprime _ (iwaniecActualPrimeForReference_mem Q hp)

theorem iwaniecActualPrimeForReference_injOn (Q : Finset Nat) :
    Set.InjOn (iwaniecActualPrimeForReference Q)
      (iwaniecReferencePrimePool Q.card : Set Nat) := by
  intro left hleft right hright heq
  have hleft' : left ∈ iwaniecReferencePrimePool Q.card := by
    simpa using hleft
  have hright' : right ∈ iwaniecReferencePrimePool Q.card := by
    simpa using hright
  unfold iwaniecActualPrimeForReference at heq
  rw [dif_pos hleft', dif_pos hright'] at heq
  have hrank := (Q.orderEmbOfFin rfl).injective heq
  have hsubtype :=
    ((iwaniecReferencePrimePool Q.card).orderIsoOfFin
      (iwaniecReferencePrimePool_card Q.card)).symm.injective hrank
  exact congrArg Subtype.val hsubtype

theorem iwaniecActualPrimeForReference_image (Q : Finset Nat) :
    (iwaniecReferencePrimePool Q.card).image
        (iwaniecActualPrimeForReference Q) = Q := by
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact iwaniecActualPrimeForReference_mem Q hp
  · rw [Finset.card_image_of_injOn
      (iwaniecActualPrimeForReference_injOn Q),
    iwaniecReferencePrimePool_card]

theorem iwaniecActualPrimeForReference_pairwise_coprime
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    Set.Pairwise (iwaniecReferencePrimePool Q.card : Set Nat)
      (fun left right => Nat.Coprime
        (iwaniecActualPrimeForReference Q left)
        (iwaniecActualPrimeForReference Q right)) := by
  intro left hleft right hright hne
  have hleftPrime := iwaniecActualPrimeForReference_prime Q hprime hleft
  have hrightPrime := iwaniecActualPrimeForReference_prime Q hprime hright
  apply (Nat.coprime_primes hleftPrime hrightPrime).mpr
  intro heq
  exact hne (iwaniecActualPrimeForReference_injOn Q hleft hright heq)

theorem iwaniecActualPrimeForReference_prod_dvd_iff
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q)
    {S : Finset Nat}
    (hS : S ⊆ iwaniecReferencePrimePool Q.card)
    (value : Nat) :
    (∏ p ∈ S, iwaniecActualPrimeForReference Q p) ∣ value ↔
      ∀ p ∈ S, iwaniecActualPrimeForReference Q p ∣ value := by
  constructor
  · intro hproduct p hp
    exact (Finset.dvd_prod_of_mem
      (fun next => iwaniecActualPrimeForReference Q next) hp).trans hproduct
  · intro hall
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
        rw [Finset.prod_insert hpS]
        have hpMem : p ∈ iwaniecReferencePrimePool Q.card :=
          hS (Finset.mem_insert_self p S)
        have hSSubset : S ⊆ iwaniecReferencePrimePool Q.card :=
          fun q hq => hS (Finset.mem_insert_of_mem hq)
        have hcoprime : Nat.Coprime
            (iwaniecActualPrimeForReference Q p)
            (∏ q ∈ S, iwaniecActualPrimeForReference Q q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          exact iwaniecActualPrimeForReference_pairwise_coprime Q hprime
            hpMem (hSSubset hq) (by
              intro hpq
              subst q
              exact hpS hq)
        apply hcoprime.mul_dvd_of_dvd_of_dvd
        · exact hall p (Finset.mem_insert_self p S)
        · apply ih hSSubset
          intro q hq
          exact hall q (Finset.mem_insert_of_mem hq)

theorem iwaniecReferencePrime_le_actualPrimeForReference
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q)
    {p : Nat} (hp : p ∈ iwaniecReferencePrimePool Q.card) :
    p ≤ iwaniecActualPrimeForReference Q p := by
  let referencePool := iwaniecReferencePrimePool Q.card
  let i : Fin Q.card :=
    (referencePool.orderIsoOfFin
      (iwaniecReferencePrimePool_card Q.card)).symm ⟨p, hp⟩
  have hforward :
      referencePool.orderEmbOfFin
          (iwaniecReferencePrimePool_card Q.card) i = p := by
    have happly := (referencePool.orderIsoOfFin
      (iwaniecReferencePrimePool_card Q.card)).apply_symm_apply ⟨p, hp⟩
    exact congrArg Subtype.val happly
  have hembedding :
      referencePool.orderEmbOfFin
          (iwaniecReferencePrimePool_card Q.card) i =
        iwaniecNthPrimeOrderEmbedding Q.card i := by
    simpa [referencePool] using congrArg
      (fun embedding : Fin Q.card ↪o Nat => embedding i)
      (iwaniecReferencePrimePool_orderEmb_eq Q.card)
  have hpEq : p = Nat.nth Nat.Prime i := by
    rw [← hforward, hembedding]
    rfl
  have horder := nthPrime_le_primeFinset_orderEmbOfFin Q hprime i
  unfold iwaniecActualPrimeForReference
  rw [dif_pos hp]
  change p ≤ Q.orderEmbOfFin rfl i
  rw [hpEq]
  exact horder

theorem iwaniecCubic_arbitraryPrimeState_shifted_main
    {r y : Nat} (hr : 0 < r)
    (Q : Finset Nat) (hprime : ∀ q ∈ Q, Nat.Prime q) :
    iwaniecShiftedSubsetEuler (iwaniecReferencePrimePool Q.card)
          (fun p => (iwaniecActualPrimeForReference Q p : Real)) *
        iwaniecCubicShiftedMain r y
          (iwaniecReferencePrimePool Q.card) id ≤
      iwaniecShiftedSubsetEuler (iwaniecReferencePrimePool Q.card)
          (fun p => (p : Real)) *
        iwaniecCubicShiftedMain r y
          (iwaniecReferencePrimePool Q.card)
          (iwaniecActualPrimeForReference Q) := by
  apply iwaniecCubic_shifted_normalized_main_mono hr
  · exact iwaniecReferencePrimePool_prime Q.card
  · intro p hp
    exact iwaniecReferencePrime_le_actualPrimeForReference Q hprime hp

end

end Erdos1212Kernel
end
