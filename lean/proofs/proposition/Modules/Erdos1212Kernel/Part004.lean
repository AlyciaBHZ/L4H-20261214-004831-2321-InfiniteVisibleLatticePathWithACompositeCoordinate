import Erdos1212Kernel.Part002
import Erdos1212Kernel.Part003
import Mathlib.Data.Fintype.Pigeonhole

/- Erdos1212Kernel.ActualPromotedComponentConfinement -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Confinement of actual promoted components

Fix a finite paid set `R` of prime labels.  A promoted excluded site is either
an actual prime--prime site or an actual nonvisible site whose least common
prime label already belongs to `R`.  This is the promoted set that occurs in
the terminal without-replacement exploration; prime--prime sites are not
replaced by a periodic unit surrogate.

The decisive geometric fact is that a composite coordinate avoiding every
label in `R` supports no promoted site at all.  Uniform composite survivors
therefore give four empty coordinate lines around any promoted component.
Even for star adjacency, a path cannot cross one of these lines without
visiting it.  Hence the entire actual promoted component is contained in one
explicit finite lattice window depending only on `R.card`, not on the
identities or sizes of its primes.

This is the honest exponential version of the terminal one-hull reduction.
It makes no periodic promotion of prime pairs and uses no unproved
Jacobsthal or sieve estimate.
-/

/-- Actual excluded sites already absorbed by the paid label state. -/
def ActualPromotedUnsafe (R : Finset Nat) (point : LatticePoint) : Prop :=
  PrimePair point ∨
    (¬ Visible point ∧ commonPrimeLabel point ∈ R)

/-- Chebyshev-neighbour adjacency used by an exterior lattice contour. -/
def StarAdjacent (left right : LatticePoint) : Prop :=
  left ≠ right ∧
  left.x ≤ right.x + 1 ∧ right.x ≤ left.x + 1 ∧
  left.y ≤ right.y + 1 ∧ right.y ≤ left.y + 1

theorem starAdjacent_symm {left right : LatticePoint} :
    StarAdjacent left right → StarAdjacent right left := by
  rintro ⟨hne, hxl, hxr, hyl, hyr⟩
  exact ⟨hne.symm, hxr, hxl, hyr, hyl⟩

theorem starAdjacent_irrefl (point : LatticePoint) :
    ¬ StarAdjacent point point := by
  intro h
  exact h.1 rfl

def starLatticeGraph : SimpleGraph LatticePoint where
  Adj := StarAdjacent
  symm := ⟨fun _ _ ↦ starAdjacent_symm⟩
  loopless := ⟨starAdjacent_irrefl⟩

theorem starAdjacent_x_le_succ {left right : LatticePoint}
    (hadjacent : StarAdjacent left right) :
    right.x ≤ left.x + 1 :=
  hadjacent.2.2.1

theorem starAdjacent_y_le_succ {left right : LatticePoint}
    (hadjacent : StarAdjacent left right) :
    right.y ≤ left.y + 1 :=
  hadjacent.2.2.2.2

/-- Reachability inside the actual promoted set, with diagonal contour steps
allowed. -/
def ActualPromotedStarReachable
    (R : Finset Nat) (start finish : LatticePoint) : Prop :=
  ∃ walk : starLatticeGraph.Walk start finish,
    ∀ point, point ∈ walk.support → ActualPromotedUnsafe R point

theorem composite_not_prime {n : Nat} (hcomposite : Composite n) :
    ¬ Nat.Prime n := by
  exact (composite_iff_not_prime_of_one_lt
    (composite_one_lt hcomposite)).mp hcomposite

/-- A composite vertical line avoiding the paid labels contains no promoted
site, including no prime--prime site. -/
theorem actualPromotedUnsafe_not_on_vertical
    {R : Finset Nat} {width y : Nat}
    (hwidth : Composite width)
    (havoids : ∀ q ∈ R, ¬ q ∣ width) :
    ¬ ActualPromotedUnsafe R (verticalLinePoint width y) := by
  rintro (hprimePair | ⟨hnotVisible, hlabel⟩)
  · exact composite_not_prime hwidth hprimePair.1
  · have hspec := commonPrimeLabel_spec_of_not_visible hnotVisible
    exact havoids _ hlabel (by
      simpa [verticalLinePoint] using hspec.2.1)

/-- Horizontal counterpart of `actualPromotedUnsafe_not_on_vertical`. -/
theorem actualPromotedUnsafe_not_on_horizontal
    {R : Finset Nat} {x height : Nat}
    (hheight : Composite height)
    (havoids : ∀ q ∈ R, ¬ q ∣ height) :
    ¬ ActualPromotedUnsafe R (horizontalLinePoint x height) := by
  rintro (hprimePair | ⟨hnotVisible, hlabel⟩)
  · exact composite_not_prime hheight hprimePair.2
  · have hspec := commonPrimeLabel_spec_of_not_visible hnotVisible
    exact havoids _ hlabel (by
      simpa [horizontalLinePoint] using hspec.2.2)

theorem starWalk_hits_x_of_crosses_above
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {width : Nat}
    (hstart : start.x < width)
    (hfinish : width ≤ finish.x) :
    ∃ index ≤ walk.length, (walk.getVert index).x = width := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ width ≤ (walk.getVert index).x :=
    ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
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
      ⟨by omega, hprevious⟩
  have hadjacent :
      StarAdjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    simpa [hsucc] using! hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : width ≤ (walk.getVert first).x := by
    simpa [first] using hfirst.2
  have hstep := starAdjacent_x_le_succ hadjacent
  omega

theorem starWalk_hits_x_of_crosses_below
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {width : Nat}
    (hstart : width < start.x)
    (hfinish : finish.x ≤ width) :
    ∃ index ≤ walk.length, (walk.getVert index).x = width := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ (walk.getVert index).x ≤ width :=
    ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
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
      ⟨by omega, hprevious⟩
  have hadjacent :
      StarAdjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    simpa [hsucc] using! hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : (walk.getVert first).x ≤ width := by
    simpa [first] using hfirst.2
  have hstep := starAdjacent_x_le_succ (starAdjacent_symm hadjacent)
  omega

theorem starWalk_hits_y_of_crosses_above
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {height : Nat}
    (hstart : start.y < height)
    (hfinish : height ≤ finish.y) :
    ∃ index ≤ walk.length, (walk.getVert index).y = height := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ height ≤ (walk.getVert index).y :=
    ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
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
      ⟨by omega, hprevious⟩
  have hadjacent :
      StarAdjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    simpa [hsucc] using! hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : height ≤ (walk.getVert first).y := by
    simpa [first] using hfirst.2
  have hstep := starAdjacent_y_le_succ hadjacent
  omega

theorem starWalk_hits_y_of_crosses_below
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {height : Nat}
    (hstart : height < start.y)
    (hfinish : finish.y ≤ height) :
    ∃ index ≤ walk.length, (walk.getVert index).y = height := by
  have hexists :
      ∃ index, index ≤ walk.length ∧ (walk.getVert index).y ≤ height :=
    ⟨walk.length, Nat.le_refl _, by simpa using hfinish⟩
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
      ⟨by omega, hprevious⟩
  have hadjacent :
      StarAdjacent (walk.getVert (first - 1)) (walk.getVert first) := by
    have hindex : first - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : first - 1 + 1 = first := by omega
    simpa [hsucc] using! hstep
  refine ⟨first, hfirst.1, ?_⟩
  have hcurrent : (walk.getVert first).y ≤ height := by
    simpa [first] using hfirst.2
  have hstep := starAdjacent_y_le_succ (starAdjacent_symm hadjacent)
  omega

/-- Four actual empty composite lines confine the whole promoted star
component.  The returned inequalities also retain their distance from the
anchor for the finite-window corollary. -/
theorem exists_actualPromotedStarComponent_barrier_box
    {R : Finset Nat} {anchor : LatticePoint} {H : Nat}
    (hcard : R.card ≤ H)
    (hprime : ∀ q ∈ R, Nat.Prime q)
    (hxLarge :
      Nat.nth Nat.Prime H + uniformCompositeSurvivorGap H + 1 ≤ anchor.x)
    (hyLarge :
      Nat.nth Nat.Prime H + uniformCompositeSurvivorGap H + 1 ≤ anchor.y) :
    ∃ west east south north,
      west < anchor.x ∧ anchor.x < east ∧
      south < anchor.y ∧ anchor.y < north ∧
      anchor.x ≤ west + uniformCompositeSurvivorGap H ∧
      east ≤ anchor.x + uniformCompositeSurvivorGap H ∧
      anchor.y ≤ south + uniformCompositeSurvivorGap H ∧
      north ≤ anchor.y + uniformCompositeSurvivorGap H ∧
      (∀ finish, ActualPromotedStarReachable R anchor finish →
        west < finish.x ∧ finish.x < east ∧
        south < finish.y ∧ finish.y < north) := by
  let gap := uniformCompositeSurvivorGap H
  let lowerX := anchor.x - gap - 1
  let lowerY := anchor.y - gap - 1
  have hnthX : Nat.nth Nat.Prime H ≤ lowerX := by
    dsimp [lowerX, gap] at hxLarge ⊢
    omega
  have hnthY : Nat.nth Nat.Prime H ≤ lowerY := by
    dsimp [lowerY, gap] at hyLarge ⊢
    omega
  have hnthAnchorX : Nat.nth Nat.Prime H ≤ anchor.x := by omega
  have hnthAnchorY : Nat.nth Nat.Prime H ≤ anchor.y := by omega
  obtain ⟨east, heastGt, heastLe, heastComposite, heastAvoids⟩ :=
    exists_uniformCompositeSurvivor
      (H := H) (lower := anchor.x) (Q := R) hcard hprime
      hnthAnchorX
  obtain ⟨west, hwestGt, hwestLe, hwestComposite, hwestAvoids⟩ :=
    exists_uniformCompositeSurvivor
      (H := H) (lower := lowerX) (Q := R) hcard hprime hnthX
  obtain ⟨north, hnorthGt, hnorthLe, hnorthComposite, hnorthAvoids⟩ :=
    exists_uniformCompositeSurvivor
      (H := H) (lower := anchor.y) (Q := R) hcard hprime
      hnthAnchorY
  obtain ⟨south, hsouthGt, hsouthLe, hsouthComposite, hsouthAvoids⟩ :=
    exists_uniformCompositeSurvivor
      (H := H) (lower := lowerY) (Q := R) hcard hprime hnthY
  have hwestLt : west < anchor.x := by
    change west ≤ lowerX + gap at hwestLe
    dsimp [lowerX, gap] at hwestLe hxLarge
    omega
  have hsouthLt : south < anchor.y := by
    change south ≤ lowerY + gap at hsouthLe
    dsimp [lowerY, gap] at hsouthLe hyLarge
    omega
  have hwestNear : anchor.x ≤ west + gap := by
    dsimp [lowerX, gap] at hwestGt hxLarge ⊢
    omega
  have hsouthNear : anchor.y ≤ south + gap := by
    dsimp [lowerY, gap] at hsouthGt hyLarge ⊢
    omega
  refine ⟨west, east, south, north,
    hwestLt, heastGt, hsouthLt, hnorthGt,
    hwestNear, heastLe, hsouthNear, hnorthLe, ?_⟩
  intro finish hreachable
  obtain ⟨walk, hwalkPromoted⟩ := hreachable
  have hfinishWest : west < finish.x := by
    by_contra hnot
    have hfinish : finish.x ≤ west := by omega
    obtain ⟨index, hindex, hhit⟩ :=
      starWalk_hits_x_of_crosses_below walk hwestLt hfinish
    have hpromoted := hwalkPromoted _ (walk.getVert_mem_support index)
    have heq : walk.getVert index =
        verticalLinePoint west (walk.getVert index).y :=
      LatticePoint.ext hhit rfl
    rw [heq] at hpromoted
    exact actualPromotedUnsafe_not_on_vertical hwestComposite hwestAvoids
      hpromoted
  have hfinishEast : finish.x < east := by
    by_contra hnot
    have hfinish : east ≤ finish.x := by omega
    obtain ⟨index, hindex, hhit⟩ :=
      starWalk_hits_x_of_crosses_above walk heastGt hfinish
    have hpromoted := hwalkPromoted _ (walk.getVert_mem_support index)
    have heq : walk.getVert index =
        verticalLinePoint east (walk.getVert index).y :=
      LatticePoint.ext hhit rfl
    rw [heq] at hpromoted
    exact actualPromotedUnsafe_not_on_vertical heastComposite heastAvoids
      hpromoted
  have hfinishSouth : south < finish.y := by
    by_contra hnot
    have hfinish : finish.y ≤ south := by omega
    obtain ⟨index, hindex, hhit⟩ :=
      starWalk_hits_y_of_crosses_below walk hsouthLt hfinish
    have hpromoted := hwalkPromoted _ (walk.getVert_mem_support index)
    have heq : walk.getVert index =
        horizontalLinePoint (walk.getVert index).x south :=
      LatticePoint.ext rfl hhit
    rw [heq] at hpromoted
    exact actualPromotedUnsafe_not_on_horizontal hsouthComposite hsouthAvoids
      hpromoted
  have hfinishNorth : finish.y < north := by
    by_contra hnot
    have hfinish : north ≤ finish.y := by omega
    obtain ⟨index, hindex, hhit⟩ :=
      starWalk_hits_y_of_crosses_above walk hnorthGt hfinish
    have hpromoted := hwalkPromoted _ (walk.getVert_mem_support index)
    have heq : walk.getVert index =
        horizontalLinePoint (walk.getVert index).x north :=
      LatticePoint.ext rfl hhit
    rw [heq] at hpromoted
    exact actualPromotedUnsafe_not_on_horizontal hnorthComposite hnorthAvoids
      hpromoted
  exact ⟨hfinishWest, hfinishEast, hfinishSouth, hfinishNorth⟩

/-- The complete actual promoted star component lies in one explicit finite
window.  In particular, all actual prime--prime sites already joined to the
paid divisor component are absorbed without a periodic surrogate. -/
theorem actualPromotedStarReachable_mem_latticeWindow
    {R : Finset Nat} {anchor finish : LatticePoint} {H : Nat}
    (hcard : R.card ≤ H)
    (hprime : ∀ q ∈ R, Nat.Prime q)
    (hxLarge :
      Nat.nth Nat.Prime H + uniformCompositeSurvivorGap H + 1 ≤ anchor.x)
    (hyLarge :
      Nat.nth Nat.Prime H + uniformCompositeSurvivorGap H + 1 ≤ anchor.y)
    (hreachable : ActualPromotedStarReachable R anchor finish) :
    finish ∈ latticeWindow anchor (uniformCompositeSurvivorGap H) := by
  obtain ⟨west, east, south, north,
      hwest, heast, hsouth, hnorth,
      hwestNear, heastNear, hsouthNear, hnorthNear, hbox⟩ :=
    exists_actualPromotedStarComponent_barrier_box
      hcard hprime hxLarge hyLarge
  have hfinish := hbox finish hreachable
  apply mem_latticeWindow.mpr
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Cardinal form of the one-final-hull geometry. -/
theorem actualPromotedStarComponent_window_card_le
    (anchor : LatticePoint) (H : Nat) :
    (latticeWindow anchor (uniformCompositeSurvivorGap H)).card ≤
      (2 * uniformCompositeSurvivorGap H + 1) ^ 2 :=
  latticeWindow_card_le anchor (uniformCompositeSurvivorGap H)

/-! ## Binding to the exact prime-corridor rank -/

/-- The canonical descending prime anchor lies strictly above the corridor
height parameter.  This quantitative form keeps the promoted-component box
away from the lower coordinate strip. -/
theorem root_second_lt_primeCorridorBoundaryAnchor_y
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ primeCorridorRoots N) :
    root.2 < (primeCorridorBoundaryAnchor root).y := by
  rcases root with ⟨p, k⟩
  have hk : 2 ≤ k :=
    (Finset.mem_Icc.mp (Finset.mem_product.mp hroot).2).1
  obtain ⟨q, hqPrime, hkq, hqUpper⟩ :=
    exists_primeHeightBelow_double hk
  have hcandidatePositive : 0 < 2 * k - q := by omega
  have hcandidateBelow : 2 * k - q < 2 * k := by
    have hqPositive := hqPrime.pos
    omega
  have hcandidateHeight : 2 * k - (2 * k - q) = q := by omega
  have hcandidate : PrimeColumnDescentWitness k (2 * k - q) := by
    exact ⟨hcandidatePositive, hcandidateBelow,
      hcandidateHeight.symm ▸ hqPrime⟩
  have hfirstLe : firstPrimeColumnDescent k ≤ 2 * k - q := by
    rw [firstPrimeColumnDescent, dif_pos hk]
    exact Nat.find_min' (primeColumnDescentWitness_exists hk) hcandidate
  change k < 2 * k - firstPrimeColumnDescent k
  omega

/--
For an actual bounded corridor root of exact rank `K`, the whole promoted
star component of its canonical prime--pair anchor, using every actual active
boundary label, lies in the same explicit exponential rank window.  No
prime-pair surrogate and no moved cut occur in this statement.
-/
theorem exactRank_actualPromotedAnchorComponent_mem_latticeWindow
    {N K : Nat} {root : Nat × Nat} {finish : LatticePoint}
    (hbounded : ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root))
    (hN : 4 * componentRankThreshold K ≤ N)
    (hroot : root ∈ boundedHighCorridorRootsOfRank N K)
    (hreachable :
      ActualPromotedStarReachable
        (finiteSafeComponentActiveLabels (primeCorridorPoint root)
          hbounded)
        (primeCorridorBoundaryAnchor root) finish) :
    finish ∈ latticeWindow (primeCorridorBoundaryAnchor root)
      (componentRankGap K) := by
  classical
  have hrootData :
      root ∈ boundedHighPrimeCorridorRoots N ∧
        exactBoundaryLabelRank (primeCorridorPoint root) = K := by
    simpa [boundedHighCorridorRootsOfRank] using hroot
  have hrootBounded :
      root ∈ highPrimeCorridorRoots N ∧
        ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root) := by
    simpa [boundedHighPrimeCorridorRoots] using hrootData.1
  let start := primeCorridorPoint root
  let R := finiteSafeComponentActiveLabels start hbounded
  have hcard : R.card ≤ K + 5 := by
    dsimp [R, start]
    simpa [hrootData.2] using
      finiteSafeComponentActiveLabels_card_le_rank_add_five
        (primeCorridorPoint root) hbounded
  have hprime : ∀ q ∈ R, Nat.Prime q := by
    intro q hq
    exact finiteSafeComponentActiveLabel_prime hq
  have hrootHigh := hrootBounded.1
  have hrootCorridor : root ∈ primeCorridorRoots N :=
    highPrimeCorridorRoots_subset N hrootHigh
  have hanchorX :
      componentRankThreshold K ≤ (primeCorridorBoundaryAnchor root).x := by
    rcases root with ⟨p, k⟩
    have hpLower :=
      (Finset.mem_filter.mp
        (Finset.mem_product.mp hrootCorridor).1).2
    change componentRankThreshold K ≤ p
    omega
  have hanchorY :
      componentRankThreshold K ≤ (primeCorridorBoundaryAnchor root).y := by
    have hkMem := (Finset.mem_product.mp hrootHigh).2
    rw [highCorridorHeights] at hkMem
    have hkLower := (Finset.mem_Icc.mp hkMem).1
    have hanchorAbove :=
      root_second_lt_primeCorridorBoundaryAnchor_y hrootCorridor
    omega
  have hwindow :=
    actualPromotedStarReachable_mem_latticeWindow
      (R := R) (H := K + 5) hcard hprime
      (by simpa [componentRankThreshold, componentRankGap] using hanchorX)
      (by simpa [componentRankThreshold, componentRankGap] using hanchorY)
      (by simpa [R, start] using hreachable)
  simpa [componentRankGap] using hwindow

/-- The exact-rank promoted anchor component has one finite final-window
cardinality bound. -/
theorem exactRank_actualPromotedAnchorComponent_window_card_le
    (root : Nat × Nat) (K : Nat) :
    (latticeWindow (primeCorridorBoundaryAnchor root)
      (componentRankGap K)).card ≤
      (2 * componentRankGap K + 1) ^ 2 :=
  latticeWindow_card_le _ _

end Erdos1212Kernel
end

/- Erdos1212Kernel.FiniteComponentBoundaryTrace -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Canonical wall following on the actual finite safe component

The exterior vertex frontier need not be star-connected when the component
has holes.  We therefore work with oriented boundary darts of the finite
polyomino formed by the actual safe component.  A dart consists of an inside
cell and one outward grid direction whose neighbouring cell is outside.

The successor below is the usual left-hand wall follower.  At the terminal
corner of a side it first takes a concave turn when the forward diagonal cell
is occupied, otherwise continues straight when the forward side cell is
occupied, and otherwise takes the convex turn around the current cell.  This
uses the actual finite component and introduces no contour surrogate.
-/

def gridDirectionCCW : GridDirection → GridDirection
  | .east => .north
  | .north => .west
  | .west => .south
  | .south => .east

def gridDirectionCW : GridDirection → GridDirection
  | .east => .south
  | .south => .west
  | .west => .north
  | .north => .east

def gridDirectionOpposite : GridDirection → GridDirection
  | .east => .west
  | .west => .east
  | .north => .south
  | .south => .north

@[simp] theorem gridDirectionCW_ccw (direction : GridDirection) :
    gridDirectionCW (gridDirectionCCW direction) = direction := by
  cases direction <;> rfl

@[simp] theorem gridDirectionCCW_cw (direction : GridDirection) :
    gridDirectionCCW (gridDirectionCW direction) = direction := by
  cases direction <;> rfl

@[simp] theorem gridDirectionOpposite_ccw (direction : GridDirection) :
    gridDirectionOpposite (gridDirectionCCW direction) =
      gridDirectionCW direction := by
  cases direction <;> rfl

/-- The literal boundary darts of the finite safe component. -/
noncomputable def finiteSafeBoundaryDarts
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    Finset (LatticePoint × GridDirection) :=
  ((finiteSafeComponent start hbounded) ×ˢ
      (Finset.univ : Finset GridDirection)).filter fun dart ↦
    gridStep dart.1 dart.2 ∉ finiteSafeComponent start hbounded

@[simp] theorem mem_finiteSafeBoundaryDarts
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection} :
    dart ∈ finiteSafeBoundaryDarts start hbounded ↔
      dart.1 ∈ safeComponent start ∧
      gridStep dart.1 dart.2 ∉ safeComponent start := by
  classical
  simp [finiteSafeBoundaryDarts]

/-- Forward side cell at the terminal corner of a dart. -/
def boundaryForwardSide (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep dart.1 (gridDirectionCCW dart.2)

/-- Forward diagonal cell at the terminal corner of a dart. -/
def boundaryForwardDiagonal (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep (gridStep dart.1 dart.2) (gridDirectionCCW dart.2)

/-- Raw left-hand wall-follower transition relative to a finite cell set. -/
def boundaryDartSuccessorRaw
    (component : Finset LatticePoint)
    (dart : LatticePoint × GridDirection) :
    LatticePoint × GridDirection :=
  if boundaryForwardDiagonal dart ∈ component then
    (boundaryForwardDiagonal dart, gridDirectionCW dart.2)
  else if boundaryForwardSide dart ∈ component then
    (boundaryForwardSide dart, dart.2)
  else
    (dart.1, gridDirectionCCW dart.2)

/-- Backward side cell at the initial corner of a dart. -/
def boundaryBackwardSide (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep dart.1 (gridDirectionCW dart.2)

/-- Backward diagonal cell at the initial corner of a dart. -/
def boundaryBackwardDiagonal (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep (gridStep dart.1 dart.2) (gridDirectionCW dart.2)

/-- Reverse wall-follower transition. -/
def boundaryDartPredecessorRaw
    (component : Finset LatticePoint)
    (dart : LatticePoint × GridDirection) :
    LatticePoint × GridDirection :=
  if boundaryBackwardDiagonal dart ∈ component then
    (boundaryBackwardDiagonal dart, gridDirectionCCW dart.2)
  else if boundaryBackwardSide dart ∈ component then
    (boundaryBackwardSide dart, dart.2)
  else
    (dart.1, gridDirectionCW dart.2)

theorem boundaryForwardDiagonal_step_cw
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    gridStep
        (boundaryForwardDiagonal (cell, direction))
        (gridDirectionCW direction) =
      gridStep cell direction := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryForwardDiagonal, gridDirectionCCW,
      gridDirectionCW, gridStep] <;> omega

theorem boundaryForwardSide_step_outward
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    gridStep (boundaryForwardSide (cell, direction)) direction =
      boundaryForwardDiagonal (cell, direction) := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryForwardSide, boundaryForwardDiagonal,
      gridDirectionCCW, gridStep] <;> omega

theorem backwardDiagonal_after_concaveSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardDiagonal
        (boundaryForwardDiagonal (cell, direction),
          gridDirectionCW direction) = cell := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardDiagonal, boundaryForwardDiagonal,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega

theorem backwardDiagonal_after_straightSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardDiagonal
        (boundaryForwardSide (cell, direction), direction) =
      gridStep cell direction := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardDiagonal, boundaryForwardSide,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega

theorem backwardSide_after_straightSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardSide
        (boundaryForwardSide (cell, direction), direction) = cell := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardSide, boundaryForwardSide,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega

theorem backwardDiagonal_after_convexSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardDiagonal (cell, gridDirectionCCW direction) =
      boundaryForwardDiagonal (cell, direction) := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardDiagonal, boundaryForwardDiagonal,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega

theorem backwardSide_after_convexSuccessor
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    boundaryBackwardSide (cell, gridDirectionCCW direction) =
      gridStep cell direction := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    apply LatticePoint.ext <;>
    simp [boundaryBackwardSide, boundaryForwardSide,
      gridDirectionCCW, gridDirectionCW, gridStep] <;> omega

/-- The wall follower preserves the finite set of literal boundary darts. -/
theorem boundaryDartSuccessorRaw_mem
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection}
    (hdart : dart ∈ finiteSafeBoundaryDarts start hbounded) :
    boundaryDartSuccessorRaw (finiteSafeComponent start hbounded) dart ∈
      finiteSafeBoundaryDarts start hbounded := by
  classical
  have hdata := mem_finiteSafeBoundaryDarts.mp hdart
  have hsafe := safePoint_of_mem_safeComponent hdata.1
  by_cases hdiagonal :
      boundaryForwardDiagonal dart ∈ finiteSafeComponent start hbounded
  · have hdiagonalComponent :
        boundaryForwardDiagonal dart ∈ safeComponent start :=
      mem_finiteSafeComponent.mp hdiagonal
    apply mem_finiteSafeBoundaryDarts.mpr
    refine ⟨?_, ?_⟩
    · simpa [boundaryDartSuccessorRaw, hdiagonal] using
        hdiagonalComponent
    · simpa [boundaryDartSuccessorRaw, hdiagonal,
        boundaryForwardDiagonal_step_cw hsafe] using hdata.2
  · by_cases hside :
        boundaryForwardSide dart ∈ finiteSafeComponent start hbounded
    · have hsideComponent :
          boundaryForwardSide dart ∈ safeComponent start :=
        mem_finiteSafeComponent.mp hside
      apply mem_finiteSafeBoundaryDarts.mpr
      refine ⟨?_, ?_⟩
      · simpa [boundaryDartSuccessorRaw, hdiagonal, hside] using
          hsideComponent
      · have hdiagonalOutside :
            boundaryForwardDiagonal dart ∉ safeComponent start := by
          simpa using hdiagonal
        simpa [boundaryDartSuccessorRaw, hdiagonal, hside,
          boundaryForwardSide_step_outward hsafe] using
            hdiagonalOutside
    · have hsideOutside :
          boundaryForwardSide dart ∉ safeComponent start := by
        simpa using hside
      have hsuccessor :
          boundaryDartSuccessorRaw
              (finiteSafeComponent start hbounded) dart =
            (dart.1, gridDirectionCCW dart.2) := by
        simp [boundaryDartSuccessorRaw, hdiagonal, hside]
      rw [hsuccessor]
      apply mem_finiteSafeBoundaryDarts.mpr
      refine ⟨?_, ?_⟩
      · exact hdata.1
      · simpa [boundaryForwardSide] using hsideOutside

/-- The reverse local rule is a left inverse of the forward wall follower on
actual boundary darts. -/
theorem boundaryDartPredecessorRaw_successorRaw
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection}
    (hdart : dart ∈ finiteSafeBoundaryDarts start hbounded) :
    boundaryDartPredecessorRaw (finiteSafeComponent start hbounded)
        (boundaryDartSuccessorRaw
          (finiteSafeComponent start hbounded) dart) = dart := by
  classical
  rcases dart with ⟨cell, direction⟩
  have hdata := mem_finiteSafeBoundaryDarts.mp hdart
  have hcell : cell ∈ finiteSafeComponent start hbounded :=
    mem_finiteSafeComponent.mpr hdata.1
  have houtside :
      gridStep cell direction ∉ finiteSafeComponent start hbounded := by
    simpa using hdata.2
  have hsafe := safePoint_of_mem_safeComponent hdata.1
  by_cases hdiagonal :
      boundaryForwardDiagonal (cell, direction) ∈
        finiteSafeComponent start hbounded
  · have hback := backwardDiagonal_after_concaveSuccessor
      (cell := cell) (direction := direction) hsafe
    simp [boundaryDartSuccessorRaw, hdiagonal,
      boundaryDartPredecessorRaw, hback, hcell]
  · by_cases hside :
        boundaryForwardSide (cell, direction) ∈
          finiteSafeComponent start hbounded
    · have hbackDiagonal :=
        backwardDiagonal_after_straightSuccessor
          (cell := cell) (direction := direction) hsafe
      have hbackSide := backwardSide_after_straightSuccessor
        (cell := cell) (direction := direction) hsafe
      simp [boundaryDartSuccessorRaw, hdiagonal, hside,
        boundaryDartPredecessorRaw, hbackDiagonal, hbackSide,
        houtside, hcell]
    · have hbackDiagonal :=
        backwardDiagonal_after_convexSuccessor
          (cell := cell) (direction := direction) hsafe
      have hbackSide := backwardSide_after_convexSuccessor
        (cell := cell) (direction := direction) hsafe
      simp [boundaryDartSuccessorRaw, hdiagonal, hside,
        boundaryDartPredecessorRaw, hbackDiagonal, hbackSide,
        houtside]

/-- The finite-type wall follower on actual boundary darts. -/
noncomputable def finiteSafeBoundaryDartSuccessor
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    {dart // dart ∈ finiteSafeBoundaryDarts start hbounded} →
      {dart // dart ∈ finiteSafeBoundaryDarts start hbounded} :=
  fun dart ↦
    ⟨boundaryDartSuccessorRaw
        (finiteSafeComponent start hbounded) dart.1,
      boundaryDartSuccessorRaw_mem dart.2⟩

theorem finiteSafeBoundaryDartSuccessor_injective
    (start : LatticePoint)
    (hbounded : ¬ ArbitrarilyFarSafeReachable start) :
    Function.Injective (finiteSafeBoundaryDartSuccessor start hbounded) := by
  intro left right heq
  apply Subtype.ext
  have hvalues := congrArg Subtype.val heq
  have hpred := congrArg
    (boundaryDartPredecessorRaw (finiteSafeComponent start hbounded))
    hvalues
  simpa [finiteSafeBoundaryDartSuccessor,
    boundaryDartPredecessorRaw_successorRaw left.2,
    boundaryDartPredecessorRaw_successorRaw right.2] using hpred

/-- Exterior lattice site carried by a boundary dart. -/
def boundaryDartOutside (dart : LatticePoint × GridDirection) :
    LatticePoint :=
  gridStep dart.1 dart.2

theorem boundaryDartOutside_mem_safeComponentFrontier
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection}
    (hdart : dart ∈ finiteSafeBoundaryDarts start hbounded) :
    boundaryDartOutside dart ∈ safeComponentFrontier start := by
  have hdata := mem_finiteSafeBoundaryDarts.mp hdart
  have hsafe := safePoint_of_mem_safeComponent hdata.1
  exact ⟨hdata.2, dart.1, hdata.1,
    by simpa [boundaryDartOutside] using
      adjacent_gridStep dart.1 dart.2 hsafe⟩

/-- Reflexive closure of star adjacency, used because two consecutive
polyomino sides at a concave corner can carry the same exterior lattice
site. -/
def StarAdjacentOrEq (left right : LatticePoint) : Prop :=
  left = right ∨ StarAdjacent left right

theorem boundaryOutside_starAdjacent_forwardDiagonal
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    StarAdjacent (gridStep cell direction)
      (boundaryForwardDiagonal (cell, direction)) := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    simp [StarAdjacent, boundaryForwardDiagonal,
      gridDirectionCCW, gridStep] <;> omega

theorem boundaryOutside_starAdjacent_forwardSide
    {cell : LatticePoint} {direction : GridDirection}
    (hsafe : SafePoint cell) :
    StarAdjacent (gridStep cell direction)
      (boundaryForwardSide (cell, direction)) := by
  rcases hsafe with ⟨hx, hy, _⟩
  cases direction <;>
    simp [StarAdjacent, boundaryForwardSide,
      gridDirectionCCW, gridStep] <;> omega

/-- Consecutive wall-follower darts carry equal or star-adjacent exterior
frontier sites. -/
theorem boundaryDartOutside_successor_starAdjacentOrEq
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {dart : LatticePoint × GridDirection}
    (hdart : dart ∈ finiteSafeBoundaryDarts start hbounded) :
    StarAdjacentOrEq (boundaryDartOutside dart)
      (boundaryDartOutside
        (boundaryDartSuccessorRaw
          (finiteSafeComponent start hbounded) dart)) := by
  classical
  have hdata := mem_finiteSafeBoundaryDarts.mp hdart
  have hsafe := safePoint_of_mem_safeComponent hdata.1
  by_cases hdiagonal :
      boundaryForwardDiagonal dart ∈ finiteSafeComponent start hbounded
  · left
    simpa [boundaryDartOutside, boundaryDartSuccessorRaw, hdiagonal]
      using (boundaryForwardDiagonal_step_cw hsafe).symm
  · by_cases hside :
        boundaryForwardSide dart ∈ finiteSafeComponent start hbounded
    · right
      simpa [boundaryDartOutside, boundaryDartSuccessorRaw,
        hdiagonal, hside,
        boundaryForwardSide_step_outward hsafe] using
          boundaryOutside_starAdjacent_forwardDiagonal hsafe
    · right
      simpa [boundaryDartOutside, boundaryDartSuccessorRaw,
        hdiagonal, hside] using!
          boundaryOutside_starAdjacent_forwardSide hsafe

noncomputable def finiteSafeBoundaryDartOutside
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (dart : {value // value ∈ finiteSafeBoundaryDarts start hbounded}) :
    LatticePoint :=
  boundaryDartOutside dart.1

theorem finiteSafeBoundaryDartOutside_successor_starAdjacentOrEq
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (dart : {value // value ∈ finiteSafeBoundaryDarts start hbounded}) :
    StarAdjacentOrEq (finiteSafeBoundaryDartOutside dart)
      (finiteSafeBoundaryDartOutside
        (finiteSafeBoundaryDartSuccessor start hbounded dart)) := by
  simpa [finiteSafeBoundaryDartOutside,
    finiteSafeBoundaryDartSuccessor] using
      boundaryDartOutside_successor_starAdjacentOrEq dart.2

/-- The exterior sites carried by any finite wall-follower orbit form one
star walk after consecutive duplicate sites at concave corners are suppressed.
Every orbit site remains in the support of the resulting walk. -/
theorem exists_finiteSafeBoundaryOutsideOrbitWalk_with_length
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (dart : {value // value ∈ finiteSafeBoundaryDarts start hbounded})
    (steps : Nat) :
    ∃ walk : starLatticeGraph.Walk
        (finiteSafeBoundaryDartOutside dart)
        (finiteSafeBoundaryDartOutside
          ((finiteSafeBoundaryDartSuccessor start hbounded)^[steps] dart)),
      walk.length ≤ steps ∧
      (∀ index, index ≤ steps →
        finiteSafeBoundaryDartOutside
            ((finiteSafeBoundaryDartSuccessor start hbounded)^[index] dart) ∈
          walk.support) ∧
      (∀ point ∈ walk.support,
        ∃ index ≤ steps,
          point = finiteSafeBoundaryDartOutside
            ((finiteSafeBoundaryDartSuccessor start hbounded)^[index] dart)) := by
  let successor := finiteSafeBoundaryDartSuccessor start hbounded
  induction steps with
  | zero =>
      refine ⟨SimpleGraph.Walk.nil, by simp, ?_, ?_⟩
      · intro index hindex
        have hzero : index = 0 := by omega
        subst index
        simp
      · intro point hpoint
        have hpointEq :
            point = finiteSafeBoundaryDartOutside dart := by
          simpa using hpoint
        exact ⟨0, le_refl _, by simpa using hpointEq⟩
  | succ steps ih =>
      obtain ⟨walk, hlength, hcover, horbit⟩ := ih
      let current := successor^[steps] dart
      let next := successor current
      have hiterate : successor^[steps + 1] dart = next := by
        simpa [current, next] using
          (Function.iterate_succ_apply' successor steps dart)
      rw [hiterate]
      have hnear : StarAdjacentOrEq
          (finiteSafeBoundaryDartOutside current)
          (finiteSafeBoundaryDartOutside next) := by
        simpa [successor, next] using
          finiteSafeBoundaryDartOutside_successor_starAdjacentOrEq current
      rcases hnear with hequal | hadjacent
      · let copied : starLatticeGraph.Walk
            (finiteSafeBoundaryDartOutside dart)
            (finiteSafeBoundaryDartOutside next) :=
          walk.copy rfl hequal
        refine ⟨copied, ?_, ?_, ?_⟩
        · simpa [copied] using hlength.trans (Nat.le_succ steps)
        · intro index hindex
          by_cases hprevious : index ≤ steps
          · simpa [copied] using hcover index hprevious
          · have hlast : index = steps + 1 := by omega
            subst index
            have hcurrentMem :
                finiteSafeBoundaryDartOutside current ∈ walk.support := by
              change finiteSafeBoundaryDartOutside
                (successor^[steps] dart) ∈ walk.support
              exact hcover steps (le_refl _)
            change finiteSafeBoundaryDartOutside
                (successor^[steps + 1] dart) ∈ copied.support
            rw [hiterate]
            rw [SimpleGraph.Walk.support_copy]
            rw [← hequal]
            exact hcurrentMem
        · intro point hpoint
          have hpointWalk : point ∈ walk.support := by
            simpa [copied] using hpoint
          obtain ⟨index, hindex, hpointEq⟩ := horbit point hpointWalk
          exact ⟨index, hindex.trans (Nat.le_succ _), hpointEq⟩
      · change starLatticeGraph.Adj (finiteSafeBoundaryDartOutside current) (finiteSafeBoundaryDartOutside next) at hadjacent
        let extended : starLatticeGraph.Walk
            (finiteSafeBoundaryDartOutside dart)
            (finiteSafeBoundaryDartOutside next) :=
          walk.concat hadjacent
        refine ⟨extended, ?_, ?_, ?_⟩
        · simp only [extended, SimpleGraph.Walk.length_concat]
          omega
        · intro index hindex
          by_cases hprevious : index ≤ steps
          · apply walk.support_subset_support_concat hadjacent
            simpa [current] using hcover index hprevious
          · have hlast : index = steps + 1 := by omega
            subst index
            change finiteSafeBoundaryDartOutside
                (successor^[steps + 1] dart) ∈ extended.support
            rw [hiterate]
            simpa [extended] using
              extended.getVert_mem_support extended.length
        · intro point hpoint
          rw [show extended.support =
              walk.support ++ [finiteSafeBoundaryDartOutside next] by
            simp [extended]] at hpoint
          rcases List.mem_append.mp hpoint with hpointWalk | hpointLast
          · obtain ⟨index, hindex, hpointEq⟩ := horbit point hpointWalk
            exact ⟨index, hindex.trans (Nat.le_succ _), hpointEq⟩
          · have hpointEq : point = finiteSafeBoundaryDartOutside next := by
              simpa using hpointLast
            refine ⟨steps + 1, le_refl _, ?_⟩
            rw [hiterate]
            exact hpointEq

/-- Compatibility projection of the length-controlled construction. -/
theorem exists_finiteSafeBoundaryOutsideOrbitWalk
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    (dart : {value // value ∈ finiteSafeBoundaryDarts start hbounded})
    (steps : Nat) :
    ∃ walk : starLatticeGraph.Walk
        (finiteSafeBoundaryDartOutside dart)
        (finiteSafeBoundaryDartOutside
          ((finiteSafeBoundaryDartSuccessor start hbounded)^[steps] dart)),
      (∀ index, index ≤ steps →
        finiteSafeBoundaryDartOutside
            ((finiteSafeBoundaryDartSuccessor start hbounded)^[index] dart) ∈
          walk.support) ∧
      (∀ point ∈ walk.support,
        ∃ index ≤ steps,
          point = finiteSafeBoundaryDartOutside
            ((finiteSafeBoundaryDartSuccessor start hbounded)^[index] dart)) := by
  obtain ⟨walk, _hlength, hcover, horbit⟩ :=
    exists_finiteSafeBoundaryOutsideOrbitWalk_with_length dart steps
  exact ⟨walk, hcover, horbit⟩

/-- Every point of an injective self-map of a finite type is periodic, with
a positive return time bounded by the cardinality of the type. -/
theorem exists_positive_iterate_eq_self_of_fintype_injective
    {α : Type*} [Fintype α]
    (f : α → α) (hinjective : Function.Injective f) (x : α) :
    ∃ period,
      0 < period ∧ period ≤ Fintype.card α ∧ f^[period] x = x := by
  let orbit : Fin (Fintype.card α + 1) → α :=
    fun index ↦ f^[index.val] x
  have hcard :
      Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    simp
  obtain ⟨left, right, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt orbit hcard
  have hvalNe : left.val ≠ right.val := by
    intro hval
    exact hne (Fin.ext hval)
  rcases lt_or_gt_of_ne hvalNe with hleft | hright
  · let period := right.val - left.val
    have hperiodPositive : 0 < period := by
      dsimp [period]
      omega
    have hperiodBound : period ≤ Fintype.card α := by
      have hrightBound := right.isLt
      dsimp [period]
      omega
    have hreturn : f^[period] x = x := by
      apply Function.iterate_cancel hinjective
      dsimp [orbit] at heq
      exact heq.symm
    exact ⟨period, hperiodPositive, hperiodBound, hreturn⟩
  · let period := left.val - right.val
    have hperiodPositive : 0 < period := by
      dsimp [period]
      omega
    have hperiodBound : period ≤ Fintype.card α := by
      have hleftBound := left.isLt
      dsimp [period]
      omega
    have hreturn : f^[period] x = x := by
      apply Function.iterate_cancel hinjective
      dsimp [orbit] at heq
      exact heq
    exact ⟨period, hperiodPositive, hperiodBound, hreturn⟩

/-- The south side immediately above the certified lower exterior anchor is
the canonical initial boundary dart. -/
theorem primeCorridorOuterBoundaryAnchor_southDart_mem
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ primeCorridorRoots N)
    (hbounded : ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root)) :
    (verticalLinePoint root.1
        ((primeCorridorOuterBoundaryAnchor hroot hbounded).y + 1),
      GridDirection.south) ∈
      finiteSafeBoundaryDarts (primeCorridorPoint root) hbounded := by
  classical
  let anchor := primeCorridorOuterBoundaryAnchor hroot hbounded
  have hspec := primeCorridorOuterBoundaryAnchor_spec hroot hbounded
  apply mem_finiteSafeBoundaryDarts.mpr
  constructor
  · simpa [anchor] using hspec.2.2.2.1
  · have hstep :
        gridStep (verticalLinePoint root.1 (anchor.y + 1))
            GridDirection.south = anchor := by
      apply LatticePoint.ext
      · simpa [anchor, verticalLinePoint, gridStep] using hspec.1.symm
      · simp [verticalLinePoint, gridStep]
    rw [hstep]
    exact hspec.2.2.2.2.1.1

/-- The canonical initial dart as an element of the finite dart type. -/
noncomputable def primeCorridorOuterBoundaryAnchorDart
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ primeCorridorRoots N)
    (hbounded : ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root)) :
    {dart // dart ∈
      finiteSafeBoundaryDarts (primeCorridorPoint root) hbounded} :=
  ⟨(verticalLinePoint root.1
      ((primeCorridorOuterBoundaryAnchor hroot hbounded).y + 1),
      GridDirection.south),
    primeCorridorOuterBoundaryAnchor_southDart_mem hroot hbounded⟩

/-- The wall follower returns to the certified outer-anchor dart.  Injectivity
removes the transient part that an arbitrary finite functional graph could
have, so the returned orbit is rooted at the actual lower exterior anchor. -/
theorem exists_primeCorridorOuterBoundaryDart_period
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ primeCorridorRoots N)
    (hbounded : ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root)) :
    ∃ period,
      0 < period ∧
      period ≤ (finiteSafeBoundaryDarts
        (primeCorridorPoint root) hbounded).card ∧
      (finiteSafeBoundaryDartSuccessor
          (primeCorridorPoint root) hbounded)^[period]
        (primeCorridorOuterBoundaryAnchorDart hroot hbounded) =
          primeCorridorOuterBoundaryAnchorDart hroot hbounded := by
  simpa using
    exists_positive_iterate_eq_self_of_fintype_injective
      (finiteSafeBoundaryDartSuccessor
        (primeCorridorPoint root) hbounded)
      (finiteSafeBoundaryDartSuccessor_injective
        (primeCorridorPoint root) hbounded)
      (primeCorridorOuterBoundaryAnchorDart hroot hbounded)

theorem primeCorridorOuterBoundaryAnchorDart_outside
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ primeCorridorRoots N)
    (hbounded : ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root)) :
    finiteSafeBoundaryDartOutside
        (primeCorridorOuterBoundaryAnchorDart hroot hbounded) =
      primeCorridorOuterBoundaryAnchor hroot hbounded := by
  have hspec := primeCorridorOuterBoundaryAnchor_spec hroot hbounded
  apply LatticePoint.ext
  · simpa [finiteSafeBoundaryDartOutside, boundaryDartOutside,
      primeCorridorOuterBoundaryAnchorDart, verticalLinePoint,
      gridStep] using hspec.1.symm
  · simp [finiteSafeBoundaryDartOutside, boundaryDartOutside,
      primeCorridorOuterBoundaryAnchorDart, verticalLinePoint,
      gridStep]

/-- A closed, actual exterior-frontier star walk rooted at the certified
prime--prime outer anchor.  Every walk vertex is a literal exterior vertex of
the original finite safe component. -/
theorem exists_primeCorridorCanonicalOuterBoundaryWalk
    {N : Nat} {root : Nat × Nat}
    (hroot : root ∈ primeCorridorRoots N)
    (hbounded : ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root)) :
    ∃ period,
      0 < period ∧
      period ≤ (finiteSafeBoundaryDarts
        (primeCorridorPoint root) hbounded).card ∧
      ∃ walk : starLatticeGraph.Walk
          (primeCorridorOuterBoundaryAnchor hroot hbounded)
          (primeCorridorOuterBoundaryAnchor hroot hbounded),
        ∀ point ∈ walk.support,
          point ∈ safeComponentFrontier (primeCorridorPoint root) := by
  classical
  let start := primeCorridorPoint root
  let dart := primeCorridorOuterBoundaryAnchorDart hroot hbounded
  let successor := finiteSafeBoundaryDartSuccessor start hbounded
  obtain ⟨period, hperiodPositive, hperiodBound, hreturn⟩ :=
    exists_primeCorridorOuterBoundaryDart_period hroot hbounded
  obtain ⟨rawWalk, _hcover, horbit⟩ :=
    exists_finiteSafeBoundaryOutsideOrbitWalk dart period
  have hstartOutside :
      finiteSafeBoundaryDartOutside dart =
        primeCorridorOuterBoundaryAnchor hroot hbounded := by
    simpa [dart] using
      primeCorridorOuterBoundaryAnchorDart_outside hroot hbounded
  have hendOutside :
      finiteSafeBoundaryDartOutside (successor^[period] dart) =
        primeCorridorOuterBoundaryAnchor hroot hbounded := by
    have hreturn' : successor^[period] dart = dart := by
      simpa [successor, start, dart] using hreturn
    rw [hreturn', hstartOutside]
  let walk : starLatticeGraph.Walk
      (primeCorridorOuterBoundaryAnchor hroot hbounded)
      (primeCorridorOuterBoundaryAnchor hroot hbounded) :=
    rawWalk.copy hstartOutside hendOutside
  refine ⟨period, hperiodPositive, hperiodBound, walk, ?_⟩
  intro point hpoint
  have hpointRaw : point ∈ rawWalk.support := by
    simpa [walk] using hpoint
  obtain ⟨index, hindex, hpointEq⟩ := horbit point hpointRaw
  have hdartMem :=
    boundaryDartOutside_mem_safeComponentFrontier
      ((successor^[index] dart).2)
  rw [hpointEq]
  simpa [finiteSafeBoundaryDartOutside, successor, start] using hdartMem

end Erdos1212Kernel
end

/- Erdos1212Kernel.ActualPromotedExitHistory -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Without-replacement first-exit histories on an actual trace

This file formalizes the monotone promoted-component exhaustion used by the
terminal route.  A trace vertex is either an actual prime--prime site, an
already paid divisor site, or the first site carrying one new least common
prime label.  In the last case that label is inserted once and the unchanged
trace is resumed.  The resulting label word is squarefree as a word: no
phase can be recruited twice.

After the final insertion every vertex of the original trace belongs to one
actual promoted star component.  Consequently the complete trace receives
one final component window, rather than a product of intermediate component
marks.
-/

/-- The exact first-exit scan of a vertex list.  `oldLabel` retains an
already paid phase; `freshLabel` inserts the least common prime at its first
occurrence and continues with the enlarged state. -/
inductive ActualPromotedExitHistory :
    Finset Nat → List LatticePoint → List Nat → Prop
  | nil (R : Finset Nat) : ActualPromotedExitHistory R [] []
  | primePair
      {R : Finset Nat} {point : LatticePoint}
      {points : List LatticePoint} {labels : List Nat}
      (hpoint : PrimePair point)
      (htail : ActualPromotedExitHistory R points labels) :
      ActualPromotedExitHistory R (point :: points) labels
  | oldLabel
      {R : Finset Nat} {point : LatticePoint}
      {points : List LatticePoint} {labels : List Nat}
      (hpoint : ¬ Visible point)
      (hnotAnchor : ¬ PrimePair point)
      (hpaid : commonPrimeLabel point ∈ R)
      (htail : ActualPromotedExitHistory R points labels) :
      ActualPromotedExitHistory R (point :: points) labels
  | freshLabel
      {R : Finset Nat} {point : LatticePoint}
      {points : List LatticePoint} {labels : List Nat}
      (hpoint : ¬ Visible point)
      (hnotAnchor : ¬ PrimePair point)
      (hfresh : commonPrimeLabel point ∉ R)
      (htail : ActualPromotedExitHistory
        (insert (commonPrimeLabel point) R) points labels) :
      ActualPromotedExitHistory R (point :: points)
        (commonPrimeLabel point :: labels)

/-- Every finite list of actual deleted vertices admits the exact first-exit
scan from an arbitrary initial paid state. -/
theorem exists_actualPromotedExitHistory
    (R : Finset Nat) (points : List LatticePoint)
    (hdeleted : ∀ point ∈ points,
      PrimePair point ∨ ¬ Visible point) :
    ∃ labels, ActualPromotedExitHistory R points labels := by
  classical
  induction points generalizing R with
  | nil =>
      exact ⟨[], ActualPromotedExitHistory.nil R⟩
  | cons point points ih =>
      have hhead : PrimePair point ∨ ¬ Visible point :=
        hdeleted point (by simp)
      have htailDeleted : ∀ other ∈ points,
          PrimePair other ∨ ¬ Visible other := by
        intro other hother
        exact hdeleted other (by simp [hother])
      by_cases hprimePair : PrimePair point
      · obtain ⟨labels, hhistory⟩ := ih R htailDeleted
        exact ⟨labels,
          ActualPromotedExitHistory.primePair hprimePair hhistory⟩
      · have hnotVisible : ¬ Visible point := hhead.resolve_left hprimePair
        by_cases hpaid : commonPrimeLabel point ∈ R
        · obtain ⟨labels, hhistory⟩ := ih R htailDeleted
          exact ⟨labels,
            ActualPromotedExitHistory.oldLabel
              hnotVisible hprimePair hpaid hhistory⟩
        · obtain ⟨labels, hhistory⟩ :=
            ih (insert (commonPrimeLabel point) R) htailDeleted
          exact ⟨commonPrimeLabel point :: labels,
            ActualPromotedExitHistory.freshLabel
              hnotVisible hprimePair hpaid hhistory⟩

theorem ActualPromotedExitHistory.labels_fresh_from_initial
    {R : Finset Nat} {points : List LatticePoint} {labels : List Nat}
    (hhistory : ActualPromotedExitHistory R points labels) :
    ∀ q ∈ labels, q ∉ R := by
  induction hhistory with
  | nil => simp
  | primePair _ _ ih => exact ih
  | oldLabel _ _ _ _ ih => exact ih
  | freshLabel hpoint hnotAnchor hfresh htail ih =>
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hfresh
      · exact fun hqR ↦ ih q hq (Finset.mem_insert_of_mem hqR)

theorem ActualPromotedExitHistory.labels_prime
    {R : Finset Nat} {points : List LatticePoint} {labels : List Nat}
    (hhistory : ActualPromotedExitHistory R points labels) :
    ∀ q ∈ labels, Nat.Prime q := by
  induction hhistory with
  | nil => simp
  | primePair _ _ ih => exact ih
  | oldLabel _ _ _ _ ih => exact ih
  | freshLabel hpoint _ _ _ ih =>
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact (commonPrimeLabel_spec_of_not_visible hpoint).1
      · exact ih q hq

/-- Every recruited label is tied to the literal trace vertex at which its
least common prime was first exposed. -/
theorem ActualPromotedExitHistory.labels_witnessed
    {R : Finset Nat} {points : List LatticePoint} {labels : List Nat}
    (hhistory : ActualPromotedExitHistory R points labels) :
    ∀ q ∈ labels,
      ∃ point ∈ points,
        ¬ PrimePair point ∧ ¬ Visible point ∧
          q = commonPrimeLabel point := by
  induction hhistory with
  | nil => simp
  | @primePair R point points labels hpoint htail ih =>
      intro q hq
      obtain ⟨witness, hwitness, hnotAnchor, hnotVisible, hlabel⟩ := ih q hq
      exact ⟨witness, by simp [hwitness], hnotAnchor, hnotVisible, hlabel⟩
  | @oldLabel R point points labels hpoint hnotAnchor hpaid htail ih =>
      intro q hq
      obtain ⟨witness, hwitness, hnotAnchor, hnotVisible, hlabel⟩ := ih q hq
      exact ⟨witness, by simp [hwitness], hnotAnchor, hnotVisible, hlabel⟩
  | @freshLabel R point points labels hpoint hnotAnchor hfresh htail ih =>
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨point, by simp, hnotAnchor, hpoint, rfl⟩
      · obtain ⟨witness, hwitness, hnotAnchor', hnotVisible, hlabel⟩ := ih q hq
        exact ⟨witness, by simp [hwitness], hnotAnchor', hnotVisible, hlabel⟩

/-- Every non-anchor divisor vertex on the unchanged trace carries either an
initially paid label or one of the labels recruited by the canonical scan. -/
theorem ActualPromotedExitHistory.divisor_label_paid_or_recruited
    {R : Finset Nat} {points : List LatticePoint} {labels : List Nat}
    (hhistory : ActualPromotedExitHistory R points labels) :
    ∀ point ∈ points,
      ¬ PrimePair point → ¬ Visible point →
        commonPrimeLabel point ∈ R ∨
          commonPrimeLabel point ∈ labels := by
  induction hhistory with
  | nil => simp
  | @primePair R point points labels hpoint htail ih =>
      intro other hother hnotAnchor hnotVisible
      simp only [List.mem_cons] at hother
      rcases hother with rfl | hother
      · exact (hnotAnchor hpoint).elim
      · exact ih other hother hnotAnchor hnotVisible
  | @oldLabel R point points labels hpoint hnotAnchor hpaid htail ih =>
      intro other hother hotherNotAnchor hotherNotVisible
      simp only [List.mem_cons] at hother
      rcases hother with rfl | hother
      · exact Or.inl hpaid
      · exact ih other hother hotherNotAnchor hotherNotVisible
  | @freshLabel R point points labels hpoint hnotAnchor hfresh htail ih =>
      intro other hother hotherNotAnchor hotherNotVisible
      simp only [List.mem_cons] at hother
      rcases hother with rfl | hother
      · exact Or.inr (by simp)
      · rcases ih other hother hotherNotAnchor hotherNotVisible with
          hpaid | hrecruited
        · rcases Finset.mem_insert.mp hpaid with hsame | hpaid
          · exact Or.inr (by simp [hsame])
          · exact Or.inl hpaid
        · exact Or.inr (by simp [hrecruited])

/-- Exact no-recharge accounting: the recruited word is precisely the set of
least common-prime labels occurring at non-anchor divisor vertices and not
already present in the incoming paid state. -/
theorem ActualPromotedExitHistory.label_mem_iff
    {R : Finset Nat} {points : List LatticePoint} {labels : List Nat}
    (hhistory : ActualPromotedExitHistory R points labels) (q : Nat) :
    q ∈ labels ↔
      q ∉ R ∧
        ∃ point ∈ points,
          ¬ PrimePair point ∧ ¬ Visible point ∧
            q = commonPrimeLabel point := by
  constructor
  · intro hq
    exact ⟨hhistory.labels_fresh_from_initial q hq,
      hhistory.labels_witnessed q hq⟩
  · rintro ⟨hqFresh, point, hpoint, hnotAnchor, hnotVisible, hlabel⟩
    have hpaid := hhistory.divisor_label_paid_or_recruited
      point hpoint hnotAnchor hnotVisible
    rw [← hlabel] at hpaid
    exact hpaid.resolve_left hqFresh

theorem ActualPromotedExitHistory.label_nodup
    {R : Finset Nat} {points : List LatticePoint} {labels : List Nat}
    (hhistory : ActualPromotedExitHistory R points labels) :
    labels.Nodup := by
  induction hhistory with
  | nil => simp
  | primePair _ _ ih => exact ih
  | oldLabel _ _ _ _ ih => exact ih
  | @freshLabel R point points labels hpoint hnotAnchor hfresh htail ih =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hhead
      have htailFresh :=
        htail.labels_fresh_from_initial
          (commonPrimeLabel point) hhead
      exact htailFresh (Finset.mem_insert_self _ _)

/-- The final paid state attached to an exit history. -/
def promotedExitFinalLabels (R : Finset Nat) (labels : List Nat) :
    Finset Nat :=
  R ∪ labels.toFinset

/-- Every scanned vertex is genuinely present in the one final promoted
state. -/
theorem ActualPromotedExitHistory.promoted_of_mem
    {R : Finset Nat} {points : List LatticePoint} {labels : List Nat}
    (hhistory : ActualPromotedExitHistory R points labels) :
    ∀ point ∈ points,
      ActualPromotedUnsafe (promotedExitFinalLabels R labels) point := by
  induction hhistory with
  | nil => simp
  | @primePair R point points labels hpoint htail ih =>
      intro other hother
      simp only [List.mem_cons] at hother
      rcases hother with rfl | hother
      · exact Or.inl hpoint
      · exact ih other hother
  | @oldLabel R point points labels hpoint hnotAnchor hpaid htail ih =>
      intro other hother
      simp only [List.mem_cons] at hother
      rcases hother with rfl | hother
      · exact Or.inr ⟨hpoint, Finset.mem_union_left _ hpaid⟩
      · exact ih other hother
  | @freshLabel R point points labels hpoint hnotAnchor hfresh htail ih =>
      let q := commonPrimeLabel point
      have hstate :
          promotedExitFinalLabels (insert q R) labels =
            promotedExitFinalLabels R (q :: labels) := by
        ext x
        simp only [promotedExitFinalLabels, Finset.mem_union,
          Finset.mem_insert, List.toFinset_cons, List.mem_toFinset]
        aesop
      intro other hother
      simp only [List.mem_cons] at hother
      rcases hother with rfl | hother
      · exact Or.inr ⟨hpoint, by
          simp [promotedExitFinalLabels, q]⟩
      · rw [← hstate]
        exact ih other hother

/-- Every point of a promoted walk is reachable from its first point by the
corresponding prefix of the unchanged walk. -/
theorem actualPromotedStarReachable_of_mem_support
    {R : Finset Nat} {anchor finish point : LatticePoint}
    (walk : starLatticeGraph.Walk anchor finish)
    (hpromoted : ∀ other ∈ walk.support,
      ActualPromotedUnsafe R other)
    (hpoint : point ∈ walk.support) :
    ActualPromotedStarReachable R anchor point := by
  refine ⟨walk.takeUntil point hpoint, ?_⟩
  intro other hother
  exact hpromoted other (walk.support_takeUntil_subset hpoint hother)

/-- An actual deleted star trace has a canonical without-replacement label
history, and the complete unchanged trace lies in its one final promoted
component. -/
theorem exists_withoutReplacement_actualPromotedTraceHistory
    {R : Finset Nat} {anchor finish : LatticePoint}
    (walk : starLatticeGraph.Walk anchor finish)
    (hdeleted : ∀ point ∈ walk.support,
      PrimePair point ∨ ¬ Visible point) :
    ∃ labels,
      ActualPromotedExitHistory R walk.support labels ∧
      labels.Nodup ∧
      (∀ q ∈ labels, Nat.Prime q) ∧
      (∀ point ∈ walk.support,
        ActualPromotedStarReachable
          (promotedExitFinalLabels R labels) anchor point) := by
  obtain ⟨labels, hhistory⟩ :=
    exists_actualPromotedExitHistory R walk.support hdeleted
  have hpromoted := hhistory.promoted_of_mem
  refine ⟨labels, hhistory, hhistory.label_nodup,
    hhistory.labels_prime, ?_⟩
  intro point hpoint
  exact actualPromotedStarReachable_of_mem_support
    walk hpromoted hpoint

/-- The one-final-window consequence.  Its radius depends on the initial
paid-state size plus the number of genuinely new first exits, with no product
of intermediate component marks. -/
theorem ActualPromotedExitHistory.trace_mem_one_final_window
    {R : Finset Nat} {anchor finish : LatticePoint}
    {walk : starLatticeGraph.Walk anchor finish}
    {labels : List Nat}
    (hhistory : ActualPromotedExitHistory R walk.support labels)
    (hRPrime : ∀ q ∈ R, Nat.Prime q)
    (hxLarge :
      Nat.nth Nat.Prime (R.card + labels.length) +
          uniformCompositeSurvivorGap (R.card + labels.length) + 1 ≤
        anchor.x)
    (hyLarge :
      Nat.nth Nat.Prime (R.card + labels.length) +
          uniformCompositeSurvivorGap (R.card + labels.length) + 1 ≤
        anchor.y) :
    ∀ point ∈ walk.support,
      point ∈ latticeWindow anchor
        (uniformCompositeSurvivorGap (R.card + labels.length)) := by
  let finalR := promotedExitFinalLabels R labels
  have hcard : finalR.card ≤ R.card + labels.length := by
    dsimp [finalR, promotedExitFinalLabels]
    exact (Finset.card_union_le R labels.toFinset).trans
      (Nat.add_le_add_left (List.toFinset_card_le labels) R.card)
  have hfinalPrime : ∀ q ∈ finalR, Nat.Prime q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqR | hqLabels
    · exact hRPrime q hqR
    · exact hhistory.labels_prime q (List.mem_toFinset.mp hqLabels)
  have hpromoted : ∀ point ∈ walk.support,
      ActualPromotedUnsafe finalR point := by
    simpa [finalR] using hhistory.promoted_of_mem
  intro point hpoint
  have hreachable : ActualPromotedStarReachable finalR anchor point :=
    actualPromotedStarReachable_of_mem_support walk hpromoted hpoint
  exact actualPromotedStarReachable_mem_latticeWindow
    hcard hfinalPrime hxLarge hyLarge hreachable

end Erdos1212Kernel
end

/- Erdos1212Kernel.ExactRankOuterBoundaryHistory -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Exact-rank outer contour and its paid first-exit history

For a high corridor root of exact boundary-label rank `K`, the fixed-rank
barriers keep the actual component, and hence its exterior frontier, away
from the coordinate boundary strips.  The canonical wall-follower contour is
therefore made entirely of genuine deleted interior sites: each site is
either prime--prime or nonvisible.

Scanning this unchanged closed contour by the first-exit rule gives one
without-replacement list of actual common-prime labels.  Every recruited
label is a member of the exact nonpermanent boundary-label set, so the number
of new exits is at most the exact rank `K`.  This is the concrete geometric
binding between the canonical outer contour and the terminal promoted
history.
-/

theorem safeComponentFrontier_coordinates_interior_of_exact_rank
    {start point : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {K : Nat}
    (hrank : exactBoundaryLabelRank start = K)
    (hxLarge : componentRankThreshold K ≤ start.x)
    (hyLarge : componentRankThreshold K ≤ start.y)
    (hfrontier : point ∈ safeComponentFrontier start) :
    1 < point.x ∧ 1 < point.y := by
  obtain ⟨_hpointOutside, inside, hinside, hadjacent⟩ := hfrontier
  have hinsideBounds :=
    safeComponent_confined_of_exact_rank
      (hbounded := hbounded) hrank hxLarge hyLarge hinside
  have hnthTwo : 2 ≤ Nat.nth Nat.Prime (K + 5) :=
    (Nat.prime_nth_prime (K + 5)).two_le
  have hinsideX : 2 < inside.x := by
    dsimp [componentRankThreshold] at hxLarge
    omega
  have hinsideY : 2 < inside.y := by
    dsimp [componentRankThreshold] at hyLarge
    omega
  have hxStep := adjacent_x_le_succ (adjacent_symm hadjacent)
  have hyStep := adjacent_y_le_succ (adjacent_symm hadjacent)
  omega

theorem safeComponentFrontier_primePair_or_not_visible_of_exact_rank
    {start point : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {K : Nat}
    (hrank : exactBoundaryLabelRank start = K)
    (hxLarge : componentRankThreshold K ≤ start.x)
    (hyLarge : componentRankThreshold K ≤ start.y)
    (hfrontier : point ∈ safeComponentFrontier start) :
    PrimePair point ∨ ¬ Visible point := by
  by_cases hvisible : Visible point
  · left
    have hcoordinates :=
      safeComponentFrontier_coordinates_interior_of_exact_rank
        (hbounded := hbounded) hrank hxLarge hyLarge hfrontier
    exact primePair_of_mem_safeComponentFrontier_of_interiorVisible
      hfrontier ⟨hcoordinates.1, hcoordinates.2, hvisible⟩
  · exact Or.inr hvisible

/-- The canonical closed outer contour of an exact-rank high corridor root
is exhausted by one without-replacement first-exit history.  Its new-label
count is bounded by the literal exact boundary rank. -/
theorem exists_exactRankCanonicalOuterBoundaryHistory
    {N K : Nat} {root : Nat × Nat}
    (hN : 4 * componentRankThreshold K ≤ N)
    (hroot : root ∈ boundedHighCorridorRootsOfRank N K) :
    ∃ (hbounded :
        ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root))
      (hrootCorridor : root ∈ primeCorridorRoots N)
      (period : Nat)
      (anchor : LatticePoint)
      (walk : starLatticeGraph.Walk anchor anchor)
      (labels : List Nat)
      (residualLabels : Finset Nat),
      anchor = primeCorridorOuterBoundaryAnchor hrootCorridor hbounded ∧
      0 < period ∧
      ActualPromotedExitHistory (Nat.primesLE 11) walk.support labels ∧
      labels.Nodup ∧
      labels.length ≤ K ∧
      labels.toFinset ∪ residualLabels =
        exactNonpermanentBoundaryLabels
          (primeCorridorPoint root) hbounded ∧
      Disjoint labels.toFinset residualLabels ∧
      labels.length + residualLabels.card = K ∧
      (K ≤ 2 * labels.length ∨ K ≤ 2 * residualLabels.card) ∧
      (∀ point ∈ walk.support,
        point ∈ safeComponentFrontier (primeCorridorPoint root)) ∧
      (∀ point ∈ walk.support,
        point ∈ latticeWindow (primeCorridorPoint root)
          (componentRankGap K + 1)) ∧
      (∀ point ∈ walk.support,
        ActualPromotedStarReachable
          (promotedExitFinalLabels (Nat.primesLE 11) labels)
          anchor
          point) := by
  classical
  have hrootData :
      root ∈ boundedHighPrimeCorridorRoots N ∧
        exactBoundaryLabelRank (primeCorridorPoint root) = K := by
    simpa [boundedHighCorridorRootsOfRank] using hroot
  have hrootBounded :
      root ∈ highPrimeCorridorRoots N ∧
        ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root) := by
    simpa [boundedHighPrimeCorridorRoots] using hrootData.1
  let hrootHigh := hrootBounded.1
  let hbounded := hrootBounded.2
  let hrootCorridor : root ∈ primeCorridorRoots N :=
    highPrimeCorridorRoots_subset N hrootHigh
  let start := primeCorridorPoint root
  have hstartXLarge : componentRankThreshold K ≤ start.x := by
    rcases root with ⟨p, k⟩
    have hpLower :=
      (Finset.mem_filter.mp
        (Finset.mem_product.mp hrootCorridor).1).2
    dsimp [start, primeCorridorPoint]
    omega
  have hstartYLarge : componentRankThreshold K ≤ start.y := by
    rcases root with ⟨p, k⟩
    have hkMem := (Finset.mem_product.mp hrootHigh).2
    rw [highCorridorHeights] at hkMem
    have hkLower := (Finset.mem_Icc.mp hkMem).1
    dsimp [start, primeCorridorPoint]
    omega
  obtain ⟨period, hperiodPositive, _hperiodBound, walk, hfrontier⟩ :=
    exists_primeCorridorCanonicalOuterBoundaryWalk
      hrootCorridor hbounded
  have hdeleted : ∀ point ∈ walk.support,
      PrimePair point ∨ ¬ Visible point := by
    intro point hpoint
    exact safeComponentFrontier_primePair_or_not_visible_of_exact_rank
      (hbounded := hbounded) hrootData.2 hstartXLarge hstartYLarge
      (hfrontier point hpoint)
  obtain ⟨labels, hhistory, hnodup, hlabelsPrime, hreachable⟩ :=
    exists_withoutReplacement_actualPromotedTraceHistory
      (R := Nat.primesLE 11) walk hdeleted
  have hlabelsSubset : labels.toFinset ⊆
      exactNonpermanentBoundaryLabels start hbounded := by
    intro q hq
    have hqList : q ∈ labels := List.mem_toFinset.mp hq
    obtain ⟨point, hpoint, _hnotAnchor, hnotVisible, hlabel⟩ :=
      hhistory.labels_witnessed q hqList
    have hpointFrontier := hfrontier point hpoint
    have hpointFinite :
        point ∈ finiteSafeComponentFrontier start hbounded :=
      mem_finiteSafeComponentFrontier.mpr (by
        simpa [start] using hpointFrontier)
    have hqPrime : Nat.Prime q := hlabelsPrime q hqList
    have hqFresh : q ∉ Nat.primesLE 11 :=
      hhistory.labels_fresh_from_initial q hqList
    have hqLarge : 11 < q := by
      by_contra hnotLarge
      exact hqFresh (Nat.mem_primesLE.mpr ⟨by omega, hqPrime⟩)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr
      ⟨point, hpointFinite, hlabel.symm⟩, hqLarge⟩
  have hrankCard :
      (exactNonpermanentBoundaryLabels start hbounded).card = K := by
    simpa [start, exactBoundaryLabelRank, hbounded] using hrootData.2
  have hlabelCard : labels.toFinset.card ≤ K := by
    rw [← hrankCard]
    exact Finset.card_le_card hlabelsSubset
  have hlengthEq : labels.toFinset.card = labels.length := by
    rw [List.card_toFinset, List.dedup_eq_self.mpr hnodup]
  have hlength : labels.length ≤ K := by omega
  let residualLabels :=
    exactNonpermanentBoundaryLabels start hbounded \ labels.toFinset
  have hlabelUnion : labels.toFinset ∪ residualLabels =
      exactNonpermanentBoundaryLabels
        (primeCorridorPoint root) hbounded := by
    simpa [residualLabels, start] using
      (Finset.union_sdiff_of_subset hlabelsSubset)
  have hlabelDisjoint : Disjoint labels.toFinset residualLabels := by
    exact Finset.disjoint_sdiff
  have hresidualCard : labels.length + residualLabels.card = K := by
    have hcard := Finset.card_sdiff_add_card_eq_card hlabelsSubset
    change residualLabels.card + labels.toFinset.card =
      (exactNonpermanentBoundaryLabels start hbounded).card at hcard
    rw [List.toFinset_card_of_nodup hnodup, hrankCard] at hcard
    omega
  have hrankDichotomy :
      K ≤ 2 * labels.length ∨ K ≤ 2 * residualLabels.card := by
    omega
  have hcomponentConfined :
      SafeComponentConfinedWithin start (componentRankGap K) := by
    intro finish hfinish
    exact safeComponent_confined_of_exact_rank
      (hbounded := hbounded) hrootData.2 hstartXLarge hstartYLarge hfinish
  have hwindow : ∀ point ∈ walk.support,
      point ∈ latticeWindow (primeCorridorPoint root)
        (componentRankGap K + 1) := by
    intro point hpoint
    have hpointWindow := frontier_mem_latticeWindow_of_component_confined
      hcomponentConfined (hfrontier point hpoint)
    simpa [start] using hpointWindow
  exact ⟨hbounded, hrootCorridor, period,
    primeCorridorOuterBoundaryAnchor hrootCorridor hbounded,
    walk, labels, residualLabels, rfl, hperiodPositive,
    hhistory, hnodup, hlength, hlabelUnion, hlabelDisjoint,
    hresidualCard, hrankDichotomy, hfrontier, hwindow, hreachable⟩

end Erdos1212Kernel
end

/- Erdos1212Kernel.TerminalRankReserve -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# The complementary exact-rank reserve

The canonical outer-boundary history splits the exact nonpermanent label rank
into the labels recruited by the unchanged trace and the complementary labels
which were not recruited there.  This file records the arithmetic content of
the complementary branch.  A finite set of distinct labels all exceeding the
permanent cutoff `11` cannot be numerically cheap: after ordering them, its
`j`-th member is at least `12 + j`.  Consequently its Euler denominator has
factorial (indeed shifted-factorial) growth in the complementary rank.

This is the exact finite reserve used by the terminal rank split.  It does not
introduce a probabilistic independence hypothesis or move the contour cut.
-/

/-- The least possible product of `r` distinct natural labels greater than
eleven. -/
def complementaryRankReserve (r : Nat) : Nat :=
  ∏ j ∈ Finset.range r, (12 + j)

/-- Distinct labels above eleven have at least the shifted-factorial product.
The proof removes the largest label.  Cardinality inside the integer interval
`[12, qmax]` forces that label to pay the final factor. -/
theorem complementaryRankReserve_le_prod
    (labels : Finset Nat)
    (hlarge : ∀ q ∈ labels, 11 < q) :
    complementaryRankReserve labels.card ≤ ∏ q ∈ labels, q := by
  classical
  induction labels using Finset.strongInductionOn with
  | _ labels ih =>
      by_cases hnonempty : labels.Nonempty
      · let qmax := labels.max' hnonempty
        have hqmaxMem : qmax ∈ labels := Finset.max'_mem labels hnonempty
        have heraseStrict : labels.erase qmax ⊂ labels :=
          Finset.erase_ssubset hqmaxMem
        have heraseLarge : ∀ q ∈ labels.erase qmax, 11 < q := by
          intro q hq
          exact hlarge q (Finset.mem_of_mem_erase hq)
        have hinduction :
            complementaryRankReserve (labels.erase qmax).card ≤
              ∏ q ∈ labels.erase qmax, q :=
          ih (labels.erase qmax) heraseStrict heraseLarge
        have hsubset : labels ⊆ Finset.Icc 12 qmax := by
          intro q hq
          have hqLarge := hlarge q hq
          exact Finset.mem_Icc.mpr
            ⟨by omega, Finset.le_max' labels q hq⟩
        have hcardInterval :
            labels.card ≤ (Finset.Icc 12 qmax).card :=
          Finset.card_le_card hsubset
        have hqmaxLower : 12 + (labels.erase qmax).card ≤ qmax := by
          rw [Nat.card_Icc] at hcardInterval
          have heraseCard := Finset.card_erase_add_one hqmaxMem
          omega
        have heraseCard := Finset.card_erase_add_one hqmaxMem
        rw [← heraseCard, complementaryRankReserve, Finset.prod_range_succ]
        calc
          complementaryRankReserve (labels.erase qmax).card *
                (12 + (labels.erase qmax).card)
              ≤ (∏ q ∈ labels.erase qmax, q) * qmax :=
            Nat.mul_le_mul hinduction hqmaxLower
          _ = ∏ q ∈ labels, q :=
            Finset.prod_erase_mul labels id hqmaxMem
      · have hempty : labels = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hnonempty
        simp [hempty, complementaryRankReserve]

/-- The shifted reserve dominates the ordinary factorial. -/
theorem factorial_le_complementaryRankReserve (r : Nat) :
    r.factorial ≤ complementaryRankReserve r := by
  rw [Nat.factorial_eq_prod_range_add_one, complementaryRankReserve]
  apply Finset.prod_le_prod₀
  · intro j _hj
    omega
  · intro j _hj
    omega

/-- In particular, the product of `r` distinct labels above eleven has
factorial growth in `r`. -/
theorem factorial_card_le_prod
    (labels : Finset Nat)
    (hlarge : ∀ q ∈ labels, 11 < q) :
    labels.card.factorial ≤ ∏ q ∈ labels, q :=
  (factorial_le_complementaryRankReserve labels.card).trans
    (complementaryRankReserve_le_prod labels hlarge)

/-- The reciprocal Euler weight of a complementary label set is bounded by
the inverse factorial of its cardinality. -/
theorem inverse_prod_le_inverse_factorial_card
    (labels : Finset Nat)
    (hlarge : ∀ q ∈ labels, 11 < q) :
    (∏ q ∈ labels, (q : NNReal))⁻¹ ≤
      ((labels.card.factorial : NNReal))⁻¹ := by
  have hnat := factorial_card_le_prod labels hlarge
  have hcast :
      (labels.card.factorial : NNReal) ≤
        ∏ q ∈ labels, (q : NNReal) := by
    have hcastNat :
        (labels.card.factorial : NNReal) ≤
          ((∏ q ∈ labels, q : Nat) : NNReal) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_prod] using hcastNat
  exact inv_anti₀ (by positivity) hcast

/-- Arbitrary exponential bookkeeping is summable against the complementary
factorial reserve. -/
theorem complementaryFactorialMajorant_summable (growth : NNReal) :
    Summable
      (fun r : Nat ↦
        growth ^ r * ((r.factorial : NNReal))⁻¹) := by
  rw [← NNReal.summable_coe]
  simpa [div_eq_mul_inv] using
    (Real.summable_pow_div_factorial (growth : Real))

/-- Even after the exact rank is only known to be at most twice the charged
cardinality, arbitrary exponential bookkeeping remains summable. -/
theorem halfRankFactorialMajorant_summable (growth : NNReal) :
    Summable
      (fun K : Nat ↦
        growth ^ K * ((((K + 1) / 2).factorial : NNReal))⁻¹) := by
  let f : Nat → NNReal := fun K ↦
    growth ^ K * ((((K + 1) / 2).factorial : NNReal))⁻¹
  apply (Equiv.natSumNatEquivNat.summable_iff).mp
  apply Summable.sum
  · change Summable (fun r : Nat ↦ f (2 * r))
    convert complementaryFactorialMajorant_summable (growth ^ 2) using 1
    funext r
    have hhalf : (2 * r + 1) / 2 = r := by omega
    dsimp [f]
    rw [hhalf, pow_mul]
  · change Summable (fun r : Nat ↦ f (2 * r + 1))
    have hmajorant :
        Summable
          (fun r : Nat ↦
            growth *
              ((growth ^ 2) ^ r * ((r.factorial : NNReal))⁻¹)) :=
      (complementaryFactorialMajorant_summable (growth ^ 2)).mul_left growth
    apply NNReal.summable_of_le _ hmajorant
    intro r
    have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    have hfactorial :
        (r.factorial : NNReal) ≤ ((r + 1).factorial : NNReal) := by
      exact Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ r))
    have hinverse :
        (((r + 1).factorial : NNReal))⁻¹ ≤
          ((r.factorial : NNReal))⁻¹ :=
      inv_anti₀ (by positivity) hfactorial
    dsimp [f]
    rw [hhalf, pow_succ, pow_mul]
    calc
      (growth ^ 2) ^ r * growth *
            (((r + 1).factorial : NNReal))⁻¹
          = growth *
              ((growth ^ 2) ^ r *
                (((r + 1).factorial : NNReal))⁻¹) := by
            ac_rfl
      _ ≤ growth *
            ((growth ^ 2) ^ r * ((r.factorial : NNReal))⁻¹) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinverse (by positivity)) (by positivity)

/-- A quarter-rank factorial still absorbs arbitrary exponential records. -/
theorem quarterRankFactorialMajorant_summable (growth : NNReal) :
    Summable
      (fun K : Nat ↦
        growth ^ K * (((K / 4).factorial : NNReal))⁻¹) := by
  let f : Nat → NNReal := fun K ↦
    growth ^ K * (((K / 4).factorial : NNReal))⁻¹
  have hresidue : ∀ c : Nat, c < 4 →
      Summable (fun s : Nat ↦ f (4 * s + c)) := by
    intro c hc
    convert
      (complementaryFactorialMajorant_summable (growth ^ 4)).mul_left
        (growth ^ c) using 1
    funext s
    have hdiv : (4 * s + c) / 4 = s := by omega
    dsimp [f]
    rw [hdiv, pow_add, pow_mul]
    ac_rfl
  let e : Equiv (Fin 4 × Nat) Nat :=
    (Equiv.prodComm (Fin 4) Nat).trans (Nat.divModEquiv 4).symm
  rw [← NNReal.summable_coe]
  apply e.summable_iff.mp
  apply (summable_prod_of_nonneg
    (fun p ↦ (f (e p)).coe_nonneg)).2
  constructor
  · intro c
    have hc := hresidue c.val c.isLt
    rw [← NNReal.summable_coe] at hc
    convert hc using 1
    funext s
    simp [e, f, Nat.divModEquiv_symm_apply, mul_comm]
  · exact Summable.of_finite

/-- Squaring a quarter-rank factorial never exceeds the half-rank
factorial. -/
theorem quarterRank_factorial_sq_le_halfRank_factorial (K : Nat) :
    (K / 4).factorial ^ 2 ≤ ((K + 1) / 2).factorial := by
  have hfactorialPow :
      (K / 4).factorial ≤ (K / 4) ^ (K / 4) :=
    Nat.factorial_le_pow (K / 4)
  have hdouble : K / 4 ≤ 2 * (K / 4) := by omega
  have hfactorialDouble :=
    Nat.factorial_mul_pow_sub_le_factorial hdouble
  have hsquare :
      (K / 4).factorial ^ 2 ≤ (2 * (K / 4)).factorial := by
    calc
      (K / 4).factorial ^ 2 =
          (K / 4).factorial * (K / 4).factorial := by
            rw [pow_two]
      _ ≤ (K / 4).factorial * (K / 4) ^ (K / 4) :=
        Nat.mul_le_mul_left _ hfactorialPow
      _ ≤ (2 * (K / 4)).factorial := by
        have hsub : 2 * (K / 4) - K / 4 = K / 4 := by omega
        simpa only [hsub] using hfactorialDouble
  have hquarterHalf : 2 * (K / 4) ≤ (K + 1) / 2 := by
    omega
  exact hsquare.trans (Nat.factorial_le hquarterHalf)

/-- The source-independent terminal majorant after the half-rank factorial
charge, including one global prefactor and arbitrary exponential records. -/
noncomputable def terminalRankMajorant
    (prefactor growth : NNReal) (K : Nat) : NNReal :=
  prefactor *
    (growth ^ K * ((((K + 1) / 2).factorial : NNReal))⁻¹)

theorem terminalRankMajorant_summable
    (prefactor growth : NNReal) :
    Summable (terminalRankMajorant prefactor growth) := by
  simpa [terminalRankMajorant] using!
    (halfRankFactorialMajorant_summable growth).mul_left prefactor

/-- A concrete terminal charging inequality against the factorial majorant
implies the exact order-of-limits rank tightness needed by the original
high-corridor coefficient. -/
theorem asymptoticRankTight_of_terminalRankMajorant
    (prefactor growth : NNReal)
    (hcharge : ∀ N K,
      highCorridorRankMass N K ≤
        terminalRankMajorant prefactor growth K) :
    AsymptoticRankTight highCorridorRankMass := by
  intro ε hε
  let majorant := terminalRankMajorant prefactor growth
  have hsummable : Summable majorant :=
    terminalRankMajorant_summable prefactor growth
  have htendsto :
      Filter.Tendsto (tailMass majorant) Filter.atTop (nhds 0) :=
    tailMass_tendsto_zero majorant hsummable
  have heventually :
      ∀ᶠ M : Nat in Filter.atTop, tailMass majorant M < ε :=
    (tendsto_order.1 htendsto).2 ε hε
  rw [Filter.eventually_atTop] at heventually
  obtain ⟨K, hK⟩ := heventually
  refine ⟨K, Filter.Eventually.of_forall ?_⟩
  intro N
  have htailLe :
      rankTail highCorridorRankMass N K ≤
        tailMass majorant (K + 1) := by
    unfold rankTail tailMass
    apply Summable.tsum_le_tsum
    · intro n
      exact hcharge N n
    · exact NNReal.summable_comp_injective
        (highCorridorRankMass_summable N) Subtype.val_injective
    · exact NNReal.summable_comp_injective
        hsummable Subtype.val_injective
  exact htailLe.trans_lt (hK (K + 1) (by omega))

/-- Every complementary member in an exact-rank partition remains an actual
nonpermanent boundary label and therefore exceeds the permanent cutoff. -/
theorem residualLabels_large_of_exactRank_partition
    {start : LatticePoint}
    {hbounded : ¬ ArbitrarilyFarSafeReachable start}
    {labels : List Nat}
    {residualLabels : Finset Nat}
    (hpartition :
      labels.toFinset ∪ residualLabels =
        exactNonpermanentBoundaryLabels start hbounded) :
    ∀ q ∈ residualLabels, 11 < q := by
  intro q hq
  have hqExact :
      q ∈ exactNonpermanentBoundaryLabels start hbounded := by
    rw [← hpartition]
    exact Finset.mem_union_right labels.toFinset hq
  exact (Finset.mem_filter.mp hqExact).2

/-- The actual unchanged outer trace together with the exact terminal rank
partition and its complementary factorial reserve. -/
structure ExactRankTerminalHistory
    (N K : Nat) (root : Nat × Nat) where
  hbounded :
    ¬ ArbitrarilyFarSafeReachable (primeCorridorPoint root)
  hrootCorridor : root ∈ primeCorridorRoots N
  period : Nat
  anchor : LatticePoint
  walk : starLatticeGraph.Walk anchor anchor
  labels : List Nat
  residualLabels : Finset Nat
  anchor_eq :
    anchor = primeCorridorOuterBoundaryAnchor hrootCorridor hbounded
  period_pos : 0 < period
  history :
    ActualPromotedExitHistory (Nat.primesLE 11) walk.support labels
  labels_nodup : labels.Nodup
  labels_length_le : labels.length ≤ K
  rank_partition :
    labels.toFinset ∪ residualLabels =
      exactNonpermanentBoundaryLabels
        (primeCorridorPoint root) hbounded
  rank_disjoint : Disjoint labels.toFinset residualLabels
  rank_eq : labels.length + residualLabels.card = K
  rank_dichotomy :
    K ≤ 2 * labels.length ∨ K ≤ 2 * residualLabels.card
  residual_large : ∀ q ∈ residualLabels, 11 < q
  residual_reserve :
    complementaryRankReserve residualLabels.card ≤
      ∏ q ∈ residualLabels, q
  frontier :
    ∀ point ∈ walk.support,
      point ∈ safeComponentFrontier (primeCorridorPoint root)
  one_final_window :
    ∀ point ∈ walk.support,
      point ∈ latticeWindow (primeCorridorPoint root)
        (componentRankGap K + 1)
  reachable_in_final_state :
    ∀ point ∈ walk.support,
      ActualPromotedStarReachable
        (promotedExitFinalLabels (Nat.primesLE 11) labels)
        anchor
        point

/-- Every bounded high-corridor root of exact rank has one literal terminal
history object with the complementary Euler reserve already attached. -/
theorem exists_exactRankTerminalHistory
    {N K : Nat} {root : Nat × Nat}
    (hN : 4 * componentRankThreshold K ≤ N)
    (hroot : root ∈ boundedHighCorridorRootsOfRank N K) :
    Nonempty (ExactRankTerminalHistory N K root) := by
  obtain ⟨hbounded, hrootCorridor, period, anchor, walk, labels,
    residualLabels, hanchor, hperiod, hhistory, hnodup, hlength,
    hpartition, hdisjoint, hrank, hdichotomy, hfrontier, hwindow,
    hreachable⟩ :=
    exists_exactRankCanonicalOuterBoundaryHistory hN hroot
  have hlarge : ∀ q ∈ residualLabels, 11 < q :=
    residualLabels_large_of_exactRank_partition hpartition
  have hreserve :
      complementaryRankReserve residualLabels.card ≤
        ∏ q ∈ residualLabels, q :=
    complementaryRankReserve_le_prod residualLabels hlarge
  exact ⟨⟨hbounded, hrootCorridor, period, anchor, walk, labels,
    residualLabels, hanchor, hperiod, hhistory, hnodup, hlength,
    hpartition, hdisjoint, hrank, hdichotomy, hlarge, hreserve,
    hfrontier, hwindow, hreachable⟩⟩

/-- On the complementary half of the exact-rank dichotomy, the actual
residual product pays a factorial at half the full rank. -/
theorem ExactRankTerminalHistory.halfRank_factorial_le_residual_prod
    {N K : Nat} {root : Nat × Nat}
    (H : ExactRankTerminalHistory N K root)
    (hresidual : K ≤ 2 * H.residualLabels.card) :
    ((K + 1) / 2).factorial ≤
      ∏ q ∈ H.residualLabels, q := by
  have hhalf : (K + 1) / 2 ≤ H.residualLabels.card := by
    omega
  exact (Nat.factorial_le hhalf).trans
    (factorial_card_le_prod H.residualLabels H.residual_large)

/-- Every label actually recruited by the terminal scan is also above the
permanent cutoff. -/
theorem ExactRankTerminalHistory.recruited_large
    {N K : Nat} {root : Nat × Nat}
    (H : ExactRankTerminalHistory N K root) :
    ∀ q ∈ H.labels.toFinset, 11 < q := by
  intro q hq
  have hqList : q ∈ H.labels := List.mem_toFinset.mp hq
  have hqPrime : Nat.Prime q := H.history.labels_prime q hqList
  have hqFresh : q ∉ Nat.primesLE 11 :=
    H.history.labels_fresh_from_initial q hqList
  by_contra hnotLarge
  exact hqFresh (Nat.mem_primesLE.mpr ⟨by omega, hqPrime⟩)

/-- On the recruited half of the exact-rank dichotomy, the without-
replacement scan itself pays a factorial at half the full rank. -/
theorem ExactRankTerminalHistory.halfRank_factorial_le_recruited_prod
    {N K : Nat} {root : Nat × Nat}
    (H : ExactRankTerminalHistory N K root)
    (hrecruited : K ≤ 2 * H.labels.length) :
    ((K + 1) / 2).factorial ≤
      ∏ q ∈ H.labels.toFinset, q := by
  have hhalf : (K + 1) / 2 ≤ H.labels.length := by
    omega
  have hcard : H.labels.toFinset.card = H.labels.length :=
    List.toFinset_card_of_nodup H.labels_nodup
  have hfactorial :
      H.labels.length.factorial ≤
        ∏ q ∈ H.labels.toFinset, q := by
    rw [← hcard]
    exact factorial_card_le_prod H.labels.toFinset H.recruited_large
  exact (Nat.factorial_le hhalf).trans hfactorial

/-- The exact terminal split always exposes a genuine half-rank factorial
Euler denominator, on the recruited side or on the complementary side. -/
theorem ExactRankTerminalHistory.halfRank_factorial_dichotomy
    {N K : Nat} {root : Nat × Nat}
    (H : ExactRankTerminalHistory N K root) :
    (K ≤ 2 * H.labels.length ∧
        ((K + 1) / 2).factorial ≤
          ∏ q ∈ H.labels.toFinset, q) ∨
      (K ≤ 2 * H.residualLabels.card ∧
        ((K + 1) / 2).factorial ≤
          ∏ q ∈ H.residualLabels, q) := by
  rcases H.rank_dichotomy with hrecruited | hresidual
  · exact Or.inl
      ⟨hrecruited, H.halfRank_factorial_le_recruited_prod hrecruited⟩
  · exact Or.inr
      ⟨hresidual, H.halfRank_factorial_le_residual_prod hresidual⟩

end Erdos1212Kernel
end
