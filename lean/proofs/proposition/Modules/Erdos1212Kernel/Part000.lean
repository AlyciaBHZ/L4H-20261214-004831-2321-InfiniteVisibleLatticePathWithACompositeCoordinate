import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

/- Erdos1212Kernel.Target -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/
namespace Erdos1212Kernel

/-!
The unchanged target for Erdős Problem 1212.

This is intentionally stated independently of the legacy connector route.
Every point lies strictly above the boundary strips, is visible, and has at
least one composite coordinate.  Consecutive points are unit grid neighbours,
and the path leaves every finite coordinate box.
-/

structure LatticePoint where
  x : Nat
  y : Nat
deriving DecidableEq, Repr

def Composite (n : Nat) : Prop :=
  ∃ a b : Nat, 1 < a ∧ 1 < b ∧ n = a * b

def Visible (p : LatticePoint) : Prop :=
  Nat.gcd p.x p.y = 1

def SafePoint (p : LatticePoint) : Prop :=
  1 < p.x ∧ 1 < p.y ∧ Visible p ∧ (Composite p.x ∨ Composite p.y)

def Adjacent (p q : LatticePoint) : Prop :=
  (q.x = p.x + 1 ∧ q.y = p.y) ∨
  (p.x = q.x + 1 ∧ q.y = p.y) ∨
  (q.y = p.y + 1 ∧ q.x = p.x) ∨
  (p.y = q.y + 1 ∧ q.x = p.x)

def GoesToInfinity (P : Nat → LatticePoint) : Prop :=
  ∀ B : Nat, ∃ t : Nat, B ≤ (P t).x ∨ B ≤ (P t).y

def SafeInfinitePath (P : Nat → LatticePoint) : Prop :=
  (∀ t : Nat, SafePoint (P t)) ∧
  (∀ t : Nat, Adjacent (P t) (P (t + 1))) ∧
  GoesToInfinity P

def Erdos1212FullClose : Prop :=
  ∃ P : Nat → LatticePoint, SafeInfinitePath P

end Erdos1212Kernel
end

/- Erdos1212Kernel.PathExtraction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

@[ext]
theorem LatticePoint.ext {p q : LatticePoint}
    (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  simp_all

/-!
Kőnig extraction at the original theorem boundary.

An element of `Prefix n` represents a simple safe walk with `n` steps from
one fixed root.  The projection maps forget the final steps.  If such a
prefix exists at every depth and every one-step projection fibre is finite,
Kőnig's lemma selects compatible prefixes.  Their diagonal points form an
actual infinite path.  Simplicity forces that path to leave every finite
lattice box.
-/
theorem fullClose_of_finite_simple_prefix_system
    {Prefix : Nat -> Type*}
    [Finite (Prefix 0)] [forall n, Nonempty (Prefix n)]
    (project : {i j : Nat} -> i <= j -> Prefix j -> Prefix i)
    (project_refl : forall {i} (pfx : Prefix i),
      project (Nat.le_refl i) pfx = pfx)
    (project_trans : forall {i j k} (hij : i <= j) (hjk : j <= k)
      (pfx : Prefix k),
      project hij (project hjk pfx) = project (hij.trans hjk) pfx)
    (finite_fibres : forall i (pfx : Prefix i),
      Set.Finite {longer : Prefix (i + 1) |
        project (Nat.le_add_right i 1) longer = pfx})
    (point : forall n, Prefix n -> Nat -> LatticePoint)
    (point_project : forall {i j} (hij : i <= j) (pfx : Prefix j)
      (t : Nat), t <= i ->
      point i (project hij pfx) t = point j pfx t)
    (safe : forall n (pfx : Prefix n) (t : Nat), t <= n ->
      SafePoint (point n pfx t))
    (adjacent : forall n (pfx : Prefix n) (t : Nat), t < n ->
      Adjacent (point n pfx t) (point n pfx (t + 1)))
    (simple : forall n (pfx : Prefix n) (s t : Nat),
      s <= n -> t <= n -> s ≠ t ->
      point n pfx s ≠ point n pfx t) :
    Erdos1212FullClose := by
  let projection : {i j : Nat} -> i <= j -> Prefix j -> Prefix i :=
    fun hij pfx => project hij pfx
  have projection_refl : forall {i} (pfx : Prefix i),
      projection (by rfl) pfx = pfx := by
    intro i pfx
    simpa [projection] using project_refl pfx
  have projection_trans : forall {i j k} (hij : i <= j) (hjk : j <= k)
      (pfx : Prefix k),
      projection hij (projection hjk pfx) =
        projection (hij.trans hjk) pfx := by
    intro i j k hij hjk pfx
    simpa [projection] using project_trans hij hjk pfx
  have projection_finite : forall i (pfx : Prefix i),
      Set.Finite {longer : Prefix (i + 1) |
        projection (Nat.le_add_right i 1) longer = pfx} := by
    intro i pfx
    simpa [projection] using finite_fibres i pfx
  have hsections : exists chosen : (i : Nat) -> Prefix i,
      forall {i j} (hij : i <= j),
        projection hij (chosen j) = chosen i := by
    apply exists_seq_forall_proj_of_forall_finite projection
    · intro i pfx
      exact projection_refl pfx
    · intro i j k hij hjk pfx
      exact projection_trans hij hjk pfx
    · intro i pfx
      exact projection_finite i pfx
  obtain ⟨chosen, coherent⟩ := hsections
  let path : Nat -> LatticePoint := fun t => point t (chosen t) t
  have path_eq_later (i j : Nat) (hij : i <= j) :
      path i = point j (chosen j) i := by
    have hpoint := point_project hij (chosen j) i (Nat.le_refl i)
    have hcoherent : project hij (chosen j) = chosen i := by
      simpa [projection] using coherent hij
    rw [hcoherent] at hpoint
    simpa [path] using hpoint
  have path_safe : forall t, SafePoint (path t) := by
    intro t
    exact safe t (chosen t) t (Nat.le_refl t)
  have path_adjacent : forall t, Adjacent (path t) (path (t + 1)) := by
    intro t
    have hstep := adjacent (t + 1) (chosen (t + 1)) t (by omega)
    rw [path_eq_later t (t + 1) (by omega)]
    simpa [path] using hstep
  have path_injective : Function.Injective path := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdistinct := simple j (chosen j) i j
        (Nat.le_of_lt hlt) (Nat.le_refl j) hne
      exact hdistinct <| by
        rw [← path_eq_later i j (Nat.le_of_lt hlt)]
        simpa [path] using hij
    · have hji : j ≠ i := fun h => hne h.symm
      have hdistinct := simple i (chosen i) j i
        (Nat.le_of_lt hgt) (Nat.le_refl i) hji
      exact hdistinct <| by
        rw [← path_eq_later j i (Nat.le_of_lt hgt)]
        simpa [path] using hij.symm
  have path_escape : GoesToInfinity path := by
    intro bound
    by_contra hbounded
    push Not at hbounded
    let intoBox : Fin (bound * bound + 1) -> Fin bound × Fin bound :=
      fun t =>
        (⟨(path t.val).x, (hbounded t.val).1⟩,
          ⟨(path t.val).y, (hbounded t.val).2⟩)
    have intoBox_injective : Function.Injective intoBox := by
      intro left right heq
      apply Fin.ext
      apply path_injective
      exact LatticePoint.ext
        (congr_arg (fun value => value.1.val) heq)
        (congr_arg (fun value => value.2.val) heq)
    have hcard := Fintype.card_le_of_injective intoBox intoBox_injective
    simp only [Fintype.card_fin, Fintype.card_prod] at hcard
    omega
  exact ⟨path, path_safe, path_adjacent, path_escape⟩

end Erdos1212Kernel
end

/- Erdos1212Kernel.FinitePrefixCertificate -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

inductive GridDirection where
  | east
  | west
  | north
  | south
deriving DecidableEq

instance : Fintype GridDirection where
  elems := {.east, .west, .north, .south}
  complete := by intro d; cases d <;> simp

def gridStep (p : LatticePoint) : GridDirection -> LatticePoint
  | .east => ⟨p.x + 1, p.y⟩
  | .west => ⟨p.x - 1, p.y⟩
  | .north => ⟨p.x, p.y + 1⟩
  | .south => ⟨p.x, p.y - 1⟩

theorem adjacent_gridStep (p : LatticePoint) (direction : GridDirection)
    (hp : SafePoint p) : Adjacent p (gridStep p direction) := by
  rcases hp with ⟨hx, hy, _⟩
  cases direction <;> simp [gridStep, Adjacent] <;> omega

def codedPoint (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) : Nat -> LatticePoint
  | 0 => start
  | t + 1 =>
      if h : t < n then
        gridStep (codedPoint start code t) (code ⟨t, h⟩)
      else
        codedPoint start code t

theorem codedPoint_succ (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) {t : Nat} (ht : t < n) :
    codedPoint start code (t + 1) =
      gridStep (codedPoint start code t) (code ⟨t, ht⟩) := by
  simp [codedPoint, ht]

def restrictCode {i j : Nat} (hij : i <= j)
    (code : Fin j -> GridDirection) : Fin i -> GridDirection :=
  fun t => code ⟨t.val, lt_of_lt_of_le t.isLt hij⟩

theorem codedPoint_restrict (start : LatticePoint) {i j : Nat}
    (hij : i <= j) (code : Fin j -> GridDirection) (t : Nat)
    (ht : t <= i) :
    codedPoint start (restrictCode hij code) t = codedPoint start code t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hti : t < i := by omega
      have htj : t < j := lt_of_lt_of_le hti hij
      rw [codedPoint_succ _ _ hti, codedPoint_succ _ _ htj, ih (by omega)]
      rfl

theorem codedPoint_x_le (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) (t : Nat) :
    (codedPoint start code t).x <= start.x + t := by
  induction t with
  | zero => simp [codedPoint]
  | succ t ih =>
      by_cases ht : t < n
      · rw [codedPoint_succ start code ht]
        cases code ⟨t, ht⟩ <;> simp [gridStep] <;> omega
      · simp [codedPoint, ht]
        omega

theorem codedPoint_y_le (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) (t : Nat) :
    (codedPoint start code t).y <= start.y + t := by
  induction t with
  | zero => simp [codedPoint]
  | succ t ih =>
      by_cases ht : t < n
      · rw [codedPoint_succ start code ht]
        cases code ⟨t, ht⟩ <;> simp [gridStep] <;> omega
      · simp [codedPoint, ht]
        omega

def SimpleSafeCode (start : LatticePoint) {n : Nat}
    (code : Fin n -> GridDirection) : Prop :=
  (forall t, t <= n -> SafePoint (codedPoint start code t)) /\
  (forall s t, s <= n -> t <= n -> s ≠ t ->
    codedPoint start code s ≠ codedPoint start code t)

theorem simpleSafeCode_restrict (start : LatticePoint) {i j : Nat}
    (hij : i <= j) (code : Fin j -> GridDirection)
    (hcode : SimpleSafeCode start code) :
    SimpleSafeCode start (restrictCode hij code) := by
  constructor
  · intro t ht
    rw [codedPoint_restrict start hij code t ht]
    exact hcode.1 t (le_trans ht hij)
  · intro s t hs ht hst heq
    apply hcode.2 s t (le_trans hs hij) (le_trans ht hij) hst
    rw [← codedPoint_restrict start hij code s hs,
      ← codedPoint_restrict start hij code t ht]
    exact heq

def SimpleSafePrefix (start : LatticePoint) (n : Nat) :=
  {code : Fin n -> GridDirection // SimpleSafeCode start code}

def simpleSafePrefixProject (start : LatticePoint) {i j : Nat}
    (hij : i <= j) (pfx : SimpleSafePrefix start j) :
    SimpleSafePrefix start i :=
  ⟨restrictCode hij pfx.val,
    simpleSafeCode_restrict start hij pfx.val pfx.property⟩

theorem simpleSafePrefixProject_refl (start : LatticePoint) {i : Nat}
    (pfx : SimpleSafePrefix start i) :
    simpleSafePrefixProject start (Nat.le_refl i) pfx = pfx := by
  apply Subtype.ext
  funext t
  rfl

theorem simpleSafePrefixProject_trans (start : LatticePoint)
    {i j k : Nat} (hij : i <= j) (hjk : j <= k)
    (pfx : SimpleSafePrefix start k) :
    simpleSafePrefixProject start hij
        (simpleSafePrefixProject start hjk pfx) =
      simpleSafePrefixProject start (hij.trans hjk) pfx := by
  apply Subtype.ext
  funext t
  rfl

theorem fullClose_of_arbitrarily_long_simple_safe_codes
    (start : LatticePoint)
    (arbitrarilyLong : forall n, exists code : Fin n -> GridDirection,
      SimpleSafeCode start code) :
    Erdos1212FullClose := by
  classical
  let Prefix : Nat -> Type := SimpleSafePrefix start
  letI prefixNonempty : forall n, Nonempty (Prefix n) := fun n =>
    ⟨⟨(arbitrarilyLong n).choose, (arbitrarilyLong n).choose_spec⟩⟩
  letI prefixFinite : forall n, Finite (Prefix n) := fun n =>
    Finite.of_injective Subtype.val Subtype.val_injective
  apply fullClose_of_finite_simple_prefix_system
    (Prefix := Prefix)
    (project := fun hij pfx => simpleSafePrefixProject start hij pfx)
    (point := fun _ pfx t => codedPoint start pfx.val t)
  · intro i pfx
    exact simpleSafePrefixProject_refl start pfx
  · intro i j k hij hjk pfx
    exact simpleSafePrefixProject_trans start hij hjk pfx
  · intro i pfx
    exact Set.toFinite _
  · intro i j hij pfx t ht
    exact codedPoint_restrict start hij pfx.val t ht
  · intro n pfx t ht
    exact pfx.property.1 t ht
  · intro n pfx t ht
    rw [codedPoint_succ start pfx.val ht]
    exact adjacent_gridStep (codedPoint start pfx.val t) (pfx.val ⟨t, ht⟩)
      (pfx.property.1 t (Nat.le_of_lt ht))
  · intro n pfx s t hs ht hst
    exact pfx.property.2 s t hs ht hst

theorem fullClose_of_arbitrarily_far_simple_safe_codes
    (start : LatticePoint)
    (arbitrarilyFar : forall bound, exists n,
      exists code : Fin n -> GridDirection,
        SimpleSafeCode start code /\
        (bound <= (codedPoint start code n).x \/
          bound <= (codedPoint start code n).y)) :
    Erdos1212FullClose := by
  apply fullClose_of_arbitrarily_long_simple_safe_codes start
  intro depth
  obtain ⟨n, code, hcode, hfar⟩ :=
    arbitrarilyFar (max start.x start.y + depth)
  have hdepth : depth <= n := by
    rcases hfar with hx | hy
    · have hupper := codedPoint_x_le start code n
      have hstart : start.x <= max start.x start.y := le_max_left _ _
      omega
    · have hupper := codedPoint_y_le start code n
      have hstart : start.y <= max start.x start.y := le_max_right _ _
      omega
  exact ⟨restrictCode hdepth code,
    simpleSafeCode_restrict start hdepth code hcode⟩

end Erdos1212Kernel
end

/- Erdos1212Kernel.FiniteReachability -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

theorem adjacent_symm {p q : LatticePoint} : Adjacent p q -> Adjacent q p := by
  intro h
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl ⟨h.1, h.2.symm⟩)
  · exact Or.inl ⟨h.1, h.2.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.symm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.symm⟩))

theorem adjacent_irrefl (p : LatticePoint) : ¬ Adjacent p p := by
  intro h
  rcases h with h | h | h | h <;> omega

def latticeGraph : SimpleGraph LatticePoint where
  Adj := Adjacent
  symm := ⟨fun _ _ => adjacent_symm⟩
  loopless := { irrefl := fun p => adjacent_irrefl p }

theorem exists_gridDirection_of_adjacent {p q : LatticePoint}
    (h : Adjacent p q) : exists direction, gridStep p direction = q := by
  rcases h with h | h | h | h
  · refine ⟨.east, ?_⟩
    exact LatticePoint.ext (by simpa [gridStep] using h.1.symm)
      (by simpa [gridStep] using h.2.symm)
  · refine ⟨.west, ?_⟩
    apply LatticePoint.ext
    · simp [gridStep]
      omega
    · simpa [gridStep] using h.2.symm
  · refine ⟨.north, ?_⟩
    exact LatticePoint.ext (by simpa [gridStep] using h.2.symm)
      (by simpa [gridStep] using h.1.symm)
  · refine ⟨.south, ?_⟩
    apply LatticePoint.ext
    · simpa [gridStep] using h.2.symm
    · simp [gridStep]
      omega

noncomputable def gridDirectionOfAdjacent {p q : LatticePoint}
    (h : Adjacent p q) : GridDirection :=
  (exists_gridDirection_of_adjacent h).choose

theorem gridDirectionOfAdjacent_spec {p q : LatticePoint}
    (h : Adjacent p q) :
    gridStep p (gridDirectionOfAdjacent h) = q :=
  (exists_gridDirection_of_adjacent h).choose_spec

noncomputable def walkCode {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish) :
    Fin walk.length -> GridDirection :=
  fun t => gridDirectionOfAdjacent (walk.adj_getVert_succ t.isLt)

theorem codedPoint_walkCode {start finish : LatticePoint}
    (walk : latticeGraph.Walk start finish) (t : Nat)
    (ht : t <= walk.length) :
    codedPoint start (walkCode walk) t = walk.getVert t := by
  induction t with
  | zero => simp [codedPoint]
  | succ t ih =>
      have hstep : t < walk.length := by omega
      rw [codedPoint_succ start (walkCode walk) hstep, ih (by omega)]
      exact gridDirectionOfAdjacent_spec (walk.adj_getVert_succ hstep)

def ArbitrarilyFarSafeReachable (start : LatticePoint) : Prop :=
  forall bound, exists finish : LatticePoint,
    (bound <= finish.x \/ bound <= finish.y) /\
    exists walk : latticeGraph.Walk start finish,
      forall p, p ∈ walk.support -> SafePoint p

theorem fullClose_of_arbitrarily_far_safe_reachable
    (start : LatticePoint) (hreached : ArbitrarilyFarSafeReachable start) :
    Erdos1212FullClose := by
  apply fullClose_of_arbitrarily_far_simple_safe_codes start
  intro bound
  obtain ⟨finish, hfar, walk, hwalkSafe⟩ := hreached bound
  let path : latticeGraph.Walk start finish := walk.toPath
  have pathIsPath : path.IsPath := by
    exact walk.toPath.property
  have pathSupport : path.support ⊆ walk.support := by
    exact walk.support_toPath_subset
  let code : Fin path.length -> GridDirection := walkCode path
  refine ⟨path.length, code, ?_, ?_⟩
  · constructor
    · intro t ht
      rw [show codedPoint start code t = path.getVert t by
        exact codedPoint_walkCode path t ht]
      exact hwalkSafe _ (pathSupport (path.getVert_mem_support t))
    · intro s t hs ht hst heq
      apply hst
      apply pathIsPath.getVert_injOn hs ht
      rw [← codedPoint_walkCode path s hs,
        ← codedPoint_walkCode path t ht]
      exact heq
  · simpa [code, path, codedPoint_walkCode path path.length (Nat.le_refl _)]
      using hfar

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorRayExtraction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-! The existing finite-simple-prefix Koenig argument, retaining its actual
injectivity proof and the carrier/edge constraints required by the paper. -/
theorem corridor_ray_of_finite_simple_prefix_system
    (S : LatticePoint → Prop) (E : LatticePoint → LatticePoint → Prop)
    {Prefix : Nat -> Type*}
    [Finite (Prefix 0)] [forall n, Nonempty (Prefix n)]
    (project : {i j : Nat} -> i <= j -> Prefix j -> Prefix i)
    (project_refl : forall {i} (pfx : Prefix i),
      project (Nat.le_refl i) pfx = pfx)
    (project_trans : forall {i j k} (hij : i <= j) (hjk : j <= k)
      (pfx : Prefix k),
      project hij (project hjk pfx) = project (hij.trans hjk) pfx)
    (finite_fibres : forall i (pfx : Prefix i),
      Set.Finite {longer : Prefix (i + 1) |
        project (Nat.le_add_right i 1) longer = pfx})
    (point : forall n, Prefix n -> Nat -> LatticePoint)
    (point_project : forall {i j} (hij : i <= j) (pfx : Prefix j)
      (t : Nat), t <= i ->
      point i (project hij pfx) t = point j pfx t)
    (safe : forall n (pfx : Prefix n) (t : Nat), t <= n ->
      SafePoint (point n pfx t))
    (adjacent : forall n (pfx : Prefix n) (t : Nat), t < n ->
      Adjacent (point n pfx t) (point n pfx (t + 1)))
    (simple : forall n (pfx : Prefix n) (s t : Nat),
      s <= n -> t <= n -> s ≠ t ->
      point n pfx s ≠ point n pfx t) :
    (∀ n (pfx : Prefix n) t, t ≤ n → S (point n pfx t)) →
    (∀ n (pfx : Prefix n) t, t < n → E (point n pfx t) (point n pfx (t + 1))) →
    ∃ path : ℕ → LatticePoint, Function.Injective path ∧
      (∀ t, SafePoint (path t)) ∧ (∀ t, Adjacent (path t) (path (t + 1))) ∧
      (∀ t, S (path t)) ∧ (∀ t, E (path t) (path (t + 1))) := by
  intro hS hE
  let projection : {i j : Nat} -> i <= j -> Prefix j -> Prefix i :=
    fun hij pfx => project hij pfx
  have projection_refl : forall {i} (pfx : Prefix i),
      projection (by rfl) pfx = pfx := by
    intro i pfx
    simpa [projection] using project_refl pfx
  have projection_trans : forall {i j k} (hij : i <= j) (hjk : j <= k)
      (pfx : Prefix k),
      projection hij (projection hjk pfx) =
        projection (hij.trans hjk) pfx := by
    intro i j k hij hjk pfx
    simpa [projection] using project_trans hij hjk pfx
  have projection_finite : forall i (pfx : Prefix i),
      Set.Finite {longer : Prefix (i + 1) |
        projection (Nat.le_add_right i 1) longer = pfx} := by
    intro i pfx
    simpa [projection] using finite_fibres i pfx
  have hsections : exists chosen : (i : Nat) -> Prefix i,
      forall {i j} (hij : i <= j),
        projection hij (chosen j) = chosen i := by
    apply exists_seq_forall_proj_of_forall_finite projection
    · intro i pfx
      exact projection_refl pfx
    · intro i j k hij hjk pfx
      exact projection_trans hij hjk pfx
    · intro i pfx
      exact projection_finite i pfx
  obtain ⟨chosen, coherent⟩ := hsections
  let path : Nat -> LatticePoint := fun t => point t (chosen t) t
  have path_eq_later (i j : Nat) (hij : i <= j) :
      path i = point j (chosen j) i := by
    have hpoint := point_project hij (chosen j) i (Nat.le_refl i)
    have hcoherent : project hij (chosen j) = chosen i := by
      simpa [projection] using coherent hij
    rw [hcoherent] at hpoint
    simpa [path] using hpoint
  have path_safe : forall t, SafePoint (path t) := by
    intro t
    exact safe t (chosen t) t (Nat.le_refl t)
  have path_adjacent : forall t, Adjacent (path t) (path (t + 1)) := by
    intro t
    have hstep := adjacent (t + 1) (chosen (t + 1)) t (by omega)
    rw [path_eq_later t (t + 1) (by omega)]
    simpa [path] using hstep
  have path_injective : Function.Injective path := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdistinct := simple j (chosen j) i j
        (Nat.le_of_lt hlt) (Nat.le_refl j) hne
      exact hdistinct <| by
        rw [← path_eq_later i j (Nat.le_of_lt hlt)]
        simpa [path] using hij
    · have hji : j ≠ i := fun h => hne h.symm
      have hdistinct := simple i (chosen i) j i
        (Nat.le_of_lt hgt) (Nat.le_refl i) hji
      exact hdistinct <| by
        rw [← path_eq_later j i (Nat.le_of_lt hgt)]
        simpa [path] using hij.symm
  refine ⟨path, path_injective, path_safe, path_adjacent, ?_, ?_⟩
  · intro t
    exact hS t (chosen t) t (Nat.le_refl t)
  · intro t
    have hstep := hE (t + 1) (chosen (t + 1)) t (by omega)
    rw [path_eq_later t (t + 1) (by omega)]
    simpa [path] using hstep

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorConstrainedPrefixes -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

def CorridorConstrainedCode (start : LatticePoint)
    (S : LatticePoint → Prop) (E : LatticePoint → LatticePoint → Prop)
    {n : ℕ} (code : Fin n → GridDirection) : Prop :=
  SimpleSafeCode start code ∧
    (∀ t, t ≤ n → S (codedPoint start code t)) ∧
    (∀ t, t < n → E (codedPoint start code t) (codedPoint start code (t + 1)))

theorem corridorConstrainedCode_restrict (start : LatticePoint)
    (S : LatticePoint → Prop) (E : LatticePoint → LatticePoint → Prop)
    {i j : ℕ} (hij : i ≤ j) (code : Fin j → GridDirection)
    (h : CorridorConstrainedCode start S E code) :
    CorridorConstrainedCode start S E (restrictCode hij code) := by
  refine ⟨simpleSafeCode_restrict start hij code h.1, ?_, ?_⟩
  · intro t ht
    rw [codedPoint_restrict start hij code t ht]
    exact h.2.1 t (ht.trans hij)
  · intro t ht
    rw [codedPoint_restrict start hij code t ht.le,
      codedPoint_restrict start hij code (t + 1) (by omega)]
    exact h.2.2 t (lt_of_lt_of_le ht hij)

def CorridorConstrainedPrefix (start : LatticePoint)
    (S : LatticePoint → Prop) (E : LatticePoint → LatticePoint → Prop) (n : ℕ) :=
  {code : Fin n → GridDirection // CorridorConstrainedCode start S E code}

def corridorConstrainedProject (start : LatticePoint)
    (S : LatticePoint → Prop) (E : LatticePoint → LatticePoint → Prop)
    {i j : ℕ} (hij : i ≤ j) (p : CorridorConstrainedPrefix start S E j) :
    CorridorConstrainedPrefix start S E i :=
  ⟨restrictCode hij p.val, corridorConstrainedCode_restrict start S E hij p.val p.property⟩

theorem corridor_ray_of_arbitrarily_long_constrained_codes
    (start : LatticePoint) (S : LatticePoint → Prop)
    (E : LatticePoint → LatticePoint → Prop)
    (hlong : ∀ n, ∃ code : Fin n → GridDirection, CorridorConstrainedCode start S E code) :
    ∃ P : ℕ → LatticePoint, Function.Injective P ∧
      (∀ t, SafePoint (P t)) ∧ (∀ t, Adjacent (P t) (P (t + 1))) ∧
      (∀ t, S (P t)) ∧ (∀ t, E (P t) (P (t + 1))) := by
  classical
  let Prefix := CorridorConstrainedPrefix start S E
  letI : ∀ n, Nonempty (Prefix n) := fun n =>
    ⟨⟨(hlong n).choose, (hlong n).choose_spec⟩⟩
  letI : ∀ n, Finite (Prefix n) := fun n =>
    Finite.of_injective Subtype.val Subtype.val_injective
  apply corridor_ray_of_finite_simple_prefix_system S E
    (Prefix := Prefix) (project := fun hij p => corridorConstrainedProject start S E hij p)
    (point := fun _ p t => codedPoint start p.val t)
  · intro i p
    apply Subtype.ext
    funext t
    rfl
  · intro i j k hij hjk p
    apply Subtype.ext
    funext t
    rfl
  · intro i p
    exact Set.toFinite _
  · intro i j hij p t ht
    exact codedPoint_restrict start hij p.val t ht
  · intro n p t ht
    exact p.property.1.1 t ht
  · intro n p t ht
    rw [codedPoint_succ start p.val ht]
    exact adjacent_gridStep _ _ (p.property.1.1 t ht.le)
  · intro n p s t hs ht hst
    exact p.property.1.2 s t hs ht hst
  · intro n p t ht
    exact p.property.2.1 t ht
  · intro n p t ht
    exact p.property.2.2 t ht

theorem corridor_ray_of_arbitrarily_far_constrained_codes
    (start : LatticePoint) (S : LatticePoint → Prop)
    (E : LatticePoint → LatticePoint → Prop)
    (hfar : ∀ bound, ∃ n, ∃ code : Fin n → GridDirection,
      CorridorConstrainedCode start S E code ∧
      (bound ≤ (codedPoint start code n).x ∨ bound ≤ (codedPoint start code n).y)) :
    ∃ P : ℕ → LatticePoint, Function.Injective P ∧
      (∀ t, SafePoint (P t)) ∧ (∀ t, Adjacent (P t) (P (t + 1))) ∧
      (∀ t, S (P t)) ∧ (∀ t, E (P t) (P (t + 1))) := by
  apply corridor_ray_of_arbitrarily_long_constrained_codes start S E
  intro depth
  obtain ⟨n, code, hc, hbound⟩ := hfar (max start.x start.y + depth)
  have hdepth : depth ≤ n := by
    rcases hbound with hx | hy
    · have h := codedPoint_x_le start code n
      have hs := le_max_left start.x start.y
      omega
    · have h := codedPoint_y_le start code n
      have hs := le_max_right start.x start.y
      omega
  exact ⟨restrictCode hdepth code, corridorConstrainedCode_restrict start S E hdepth code hc⟩

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorConstrainedWalks -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

/-- Loop erasure and Koenig extraction preserve both the vertex carrier and
the actual walked edges. No induced-graph enlargement is used. -/
theorem corridor_ray_of_arbitrarily_far_constrained_walks
    (start : LatticePoint) (S : LatticePoint → Prop)
    (E : LatticePoint → LatticePoint → Prop)
    (hfar : ∀ bound, ∃ finish : LatticePoint,
      (bound ≤ finish.x ∨ bound ≤ finish.y) ∧
      ∃ w : latticeGraph.Walk start finish,
        (∀ p ∈ w.support, SafePoint p ∧ S p) ∧
        (∀ p q, w.toSubgraph.Adj p q → E p q)) :
    ∃ P : ℕ → LatticePoint, Function.Injective P ∧
      (∀ t, SafePoint (P t)) ∧ (∀ t, Adjacent (P t) (P (t + 1))) ∧
      (∀ t, S (P t)) ∧ (∀ t, E (P t) (P (t + 1))) := by
  classical
  apply corridor_ray_of_arbitrarily_far_constrained_codes start S E
  intro bound
  obtain ⟨finish, hf, walk, hw, he⟩ := hfar bound
  let path : latticeGraph.Walk start finish := walk.toPath
  have hpath : path.IsPath := walk.toPath.property
  have hsupport : path.support ⊆ walk.support := walk.support_toPath_subset
  have hedges {p q : LatticePoint} (h : path.toSubgraph.Adj p q) :
      walk.toSubgraph.Adj p q := by
    rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges] at h ⊢
    exact walk.edges_toPath_subset h
  let code := walkCode path
  have hget (t : ℕ) (ht : t ≤ path.length) : codedPoint start code t = path.getVert t :=
    codedPoint_walkCode path t ht
  refine ⟨path.length, code, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [hget t ht]
    exact (hw _ (hsupport (path.getVert_mem_support t))).1
  · intro s t hs ht hst heq
    apply hst
    apply hpath.getVert_injOn hs ht
    rwa [← hget s hs, ← hget t ht]
  · intro t ht
    rw [hget t ht]
    exact (hw _ (hsupport (path.getVert_mem_support t))).2
  · intro t ht
    rw [hget t ht.le, hget (t + 1) (by omega)]
    exact he _ _ (hedges (path.toSubgraph_adj_getVert ht))
  · simpa [hget path.length le_rfl] using hf

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.RosserLowerSieveBasics -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped ArithmeticFunction BigOperators
open Finset Real Nat


namespace BoundingSieve

variable {s : BoundingSieve}

/-- Lower Rosser/Moebius coefficients: their divisor sum is bounded above by
the exact coprimality indicator. -/
def IsLowerMoebius (muMinus : Nat → Real) : Prop :=
  ∀ n : Nat, ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0

theorem sum_lowerMoebius_le_siftedSum
    (muMinus : Nat → Real) (hmu : IsLowerMoebius muMinus) :
    ∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d ≤
      s.siftedSum := by
  have hreindex :
      (∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d) =
        ∑ n ∈ s.support,
          s.weights n *
            ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, muMinus d := by
    calc
      (∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d) =
          ∑ d ∈ divisors s.prodPrimes,
            ∑ n ∈ s.support,
              if d ∣ n then s.weights n * muMinus d else 0 := by
        apply Finset.sum_congr rfl
        intro d _hd
        rw [BoundingSieve.multSum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _hn
        split_ifs <;> ring
      _ = ∑ n ∈ s.support,
          ∑ d ∈ divisors s.prodPrimes,
            if d ∣ n then s.weights n * muMinus d else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ n ∈ s.support,
          s.weights n *
            ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, muMinus d := by
        apply Finset.sum_congr rfl
        intro n _hn
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hsets :
            (divisors s.prodPrimes).filter (fun d => d ∣ n) =
              (Nat.gcd s.prodPrimes n).divisors := by
          rw [← divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero
            (Nat.gcd_dvd_left _ _)]
          ext d
          simp +contextual [dvd_gcd_iff]
        rw [hsets]
  rw [hreindex, BoundingSieve.siftedSum_eq_sum_support_mul_ite]
  apply Finset.sum_le_sum
  intro n _hn
  apply mul_le_mul_of_nonneg_left
  · simpa using hmu (Nat.gcd s.prodPrimes n)
  · exact s.weights_nonneg n

theorem lowerMoebius_main_sub_error_le_siftedSum
    (muMinus : Nat → Real) (hmu : IsLowerMoebius muMinus) :
    s.totalMass * s.mainSum muMinus - s.errSum muMinus ≤
      s.siftedSum := by
  have hraw := sum_lowerMoebius_le_siftedSum
    (s := s) muMinus hmu
  have hexpand :
      (∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d) =
        s.totalMass * s.mainSum muMinus +
          ∑ d ∈ divisors s.prodPrimes, muMinus d * s.rem d := by
    rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _hd
    rw [s.multSum_eq_main_err]
    ring
  have hrem :
      -s.errSum muMinus ≤
        ∑ d ∈ divisors s.prodPrimes, muMinus d * s.rem d := by
    rw [BoundingSieve.errSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro d _hd
    rw [← abs_mul]
    exact neg_abs_le (muMinus d * s.rem d)
  calc
    s.totalMass * s.mainSum muMinus - s.errSum muMinus ≤
        s.totalMass * s.mainSum muMinus +
          ∑ d ∈ divisors s.prodPrimes, muMinus d * s.rem d :=
      by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          add_le_add_left hrem (s.totalMass * s.mainSum muMinus)
    _ = ∑ d ∈ divisors s.prodPrimes, muMinus d * s.multSum d :=
      hexpand.symm
    _ ≤ s.siftedSum := hraw

end BoundingSieve

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.RosserTruncatedAlternating -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators

def oddTruncatedAlternatingChoose (m r : Nat) : Int :=
  ∑ k ∈ Finset.range (min (2 * r) (m + 1)),
    (-1 : Int) ^ k * m.choose k

theorem sum_choose_mul_truncated_eq_oddTruncated
    (m r : Nat) :
    (∑ k ∈ Finset.range (m + 1),
      m.choose k •
        (if k < 2 * r then (-1 : Int) ^ k else 0)) =
      oddTruncatedAlternatingChoose m r := by
  simp only [nsmul_eq_mul', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hset :
      (Finset.range (m + 1)).filter (fun k => k < 2 * r) =
        Finset.range (min (2 * r) (m + 1)) := by
    ext k
    simp [and_comm]
  rw [hset]
  unfold oddTruncatedAlternatingChoose
  apply Finset.sum_congr rfl
  intro k _hk
  ring

/-- The unconditioned odd Bonferroni truncation is a lower Moebius divisor
sum.  Iwaniec's Rosser restrictions delete terms while preserving this
direction. -/
theorem oddTruncatedAlternatingChoose_le_indicator (m r : Nat) :
    oddTruncatedAlternatingChoose m r ≤ if m = 0 then 1 else 0 := by
  cases r with
  | zero =>
      simp [oddTruncatedAlternatingChoose]
      split_ifs <;> omega
  | succ r =>
      by_cases hm : m < 2 * (r + 1)
      · have hmin : min (2 * (r + 1)) (m + 1) = m + 1 :=
          min_eq_right (by omega)
        rw [oddTruncatedAlternatingChoose, hmin,
          Int.alternating_sum_range_choose]
      · have hmLower : 2 * (r + 1) ≤ m := by omega
        have hmPos : 0 < m := by omega
        let t := 2 * (r + 1) - 1
        have htSucc : t + 1 = 2 * (r + 1) := by
          dsimp [t]
          omega
        have htOdd : Odd t := by
          refine ⟨r, ?_⟩
          dsimp [t]
          omega
        have hmEq : m = (m - 1) + 1 := by omega
        have hmin : min (2 * (r + 1)) (m + 1) = 2 * (r + 1) :=
          min_eq_left (by omega)
        rw [oddTruncatedAlternatingChoose, hmin, ← htSucc, hmEq,
          Int.alternating_sum_range_choose_eq_choose, htOdd.neg_one_pow]
        simp

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.RosserTruncatedLowerMoebius -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega BigOperators
open Finset Nat UniqueFactorizationMonoid


def truncatedLowerMoebiusInt (r n : Nat) : Int :=
  if ArithmeticFunction.cardFactors n < 2 * r then
    ArithmeticFunction.moebius n
  else 0

def truncatedLowerMoebius (r n : Nat) : Real :=
  truncatedLowerMoebiusInt r n

theorem truncatedLowerMoebiusInt_of_squarefree
    {r n : Nat} (hsquare : Squarefree n) :
    truncatedLowerMoebiusInt r n =
      if ArithmeticFunction.cardFactors n < 2 * r then
        (-1 : Int) ^ ArithmeticFunction.cardFactors n
      else 0 := by
  simp [truncatedLowerMoebiusInt, hsquare]

theorem normalizedFactorSubset_prod_data
    {n : Nat}
    (t : Finset Nat)
    (ht : t ∈ (normalizedFactors n).toFinset.powerset) :
    Squarefree t.val.prod ∧
      ArithmeticFunction.cardFactors t.val.prod = t.card ∧
      ArithmeticFunction.moebius t.val.prod = (-1 : Int) ^ t.card := by
  have hsubset : t ⊆ (normalizedFactors n).toFinset :=
    Finset.mem_powerset.mp ht
  have hirr : ∀ x : Nat, x ∈ t.val → Irreducible x := by
    intro x hx
    apply irreducible_of_normalized_factor x
    apply Multiset.mem_toFinset.mp
    exact hsubset (by simpa using hx)
  have hprod0 : t.val.prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff]
    intro hzero
    exact not_irreducible_zero (hirr 0 hzero)
  have hfactors : normalizedFactors t.val.prod = t.val :=
    Nat.factors_multiset_prod_of_irreducible hirr
  have hsquare : Squarefree t.val.prod := by
    rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      hprod0, hfactors]
    exact t.nodup
  have homega : ArithmeticFunction.cardFactors t.val.prod = t.card := by
    rw [ArithmeticFunction.cardFactors_apply, ← Multiset.coe_card,
      ← Nat.factors_eq, hfactors]
    rfl
  exact ⟨hsquare, homega, by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsquare, homega]⟩

theorem normalizedFactorSubset_prod_primeFactors
    {n : Nat}
    (t : Finset Nat)
    (ht : t ∈ (normalizedFactors n).toFinset.powerset) :
    (t.val.prod).primeFactors = t := by
  have hsubset : t ⊆ (normalizedFactors n).toFinset :=
    Finset.mem_powerset.mp ht
  have hirr : ∀ x : Nat, x ∈ t.val → Irreducible x := by
    intro x hx
    apply irreducible_of_normalized_factor x
    apply Multiset.mem_toFinset.mp
    exact hsubset (by simpa using hx)
  have hfactors : normalizedFactors t.val.prod = t.val :=
    Nat.factors_multiset_prod_of_irreducible hirr
  have hlist : (t.val.prod).primeFactorsList = t.val := by
    rw [← Nat.factors_eq]
    exact hfactors
  ext x
  rw [Nat.mem_primeFactors_iff_mem_primeFactorsList]
  constructor
  · intro hx
    have hx' : x ∈ ((t.val.prod).primeFactorsList : Multiset Nat) := hx
    have hxt : x ∈ t.val := hlist ▸ hx'
    exact hxt
  · intro hxt
    have hxt' : x ∈ t.val := hxt
    have hx : x ∈ ((t.val.prod).primeFactorsList : Multiset Nat) :=
      hlist.symm ▸ hxt'
    exact hx

theorem truncatedLowerMoebiusInt_subset_prod
    {n r : Nat}
    (t : Finset Nat)
    (ht : t ∈ (normalizedFactors n).toFinset.powerset) :
    truncatedLowerMoebiusInt r t.val.prod =
      if t.card < 2 * r then (-1 : Int) ^ t.card else 0 := by
  obtain ⟨hsquare, homega, hmu⟩ := normalizedFactorSubset_prod_data t ht
  unfold truncatedLowerMoebiusInt
  rw [homega, hmu]

theorem truncatedLowerMoebiusInt_divisor_sum_eq
    {n r : Nat} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, truncatedLowerMoebiusInt r d) =
      oddTruncatedAlternatingChoose
        (normalizedFactors n).toFinset.card r := by
  let factors := (normalizedFactors n).toFinset
  have hfilter :
      (∑ d ∈ n.divisors, truncatedLowerMoebiusInt r d) =
        ∑ d ∈ n.divisors with Squarefree d,
          truncatedLowerMoebiusInt r d := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hnotSquare : ¬ Squarefree d := by
      intro hsquare
      exact hnot (Finset.mem_filter.mpr ⟨hd, hsquare⟩)
    simp [truncatedLowerMoebiusInt,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnotSquare]
  rw [hfilter, Nat.sum_divisors_filter_squarefree hn]
  change
    (∑ t ∈ factors.powerset,
      truncatedLowerMoebiusInt r t.val.prod) = _
  calc
    (∑ t ∈ factors.powerset,
        truncatedLowerMoebiusInt r t.val.prod) =
      ∑ t ∈ factors.powerset,
        (if t.card < 2 * r then (-1 : Int) ^ t.card else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact truncatedLowerMoebiusInt_subset_prod t (by simpa [factors] using ht)
    _ = ∑ k ∈ Finset.range (factors.card + 1),
        factors.card.choose k •
          (if k < 2 * r then (-1 : Int) ^ k else 0) := by
      exact Finset.sum_powerset_apply_card
        (fun k => if k < 2 * r then (-1 : Int) ^ k else 0)
    _ = oddTruncatedAlternatingChoose factors.card r :=
      sum_choose_mul_truncated_eq_oddTruncated factors.card r

theorem truncatedLowerMoebiusInt_isLower (r : Nat) :
    ∀ n : Nat,
      (∑ d ∈ n.divisors, truncatedLowerMoebiusInt r d) ≤
        if n = 1 then 1 else 0 := by
  intro n
  by_cases hn0 : n = 0
  · subst n
    simp [truncatedLowerMoebiusInt]
  · rw [truncatedLowerMoebiusInt_divisor_sum_eq hn0]
    have hbound := oddTruncatedAlternatingChoose_le_indicator
      (normalizedFactors n).toFinset.card r
    by_cases hn1 : n = 1
    · subst n
      simpa using hbound
    · have hfactorsNonempty : (normalizedFactors n).toFinset.card ≠ 0 := by
        rw [Finset.card_ne_zero]
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hnormalized : normalizedFactors n = 0 := by
          rw [← Multiset.toFinset_eq_empty]
          exact hempty
        have hnUnit : IsUnit n :=
          (normalizedFactors_eq_zero_iff hn0).mp hnormalized
        exact hn1 (Nat.isUnit_iff.mp hnUnit)
      simpa only [if_neg hn1, if_neg hfactorsNonempty] using hbound

theorem truncatedLowerMoebius_isLower (r : Nat) :
    BoundingSieve.IsLowerMoebius (truncatedLowerMoebius r) := by
  intro n
  have h := truncatedLowerMoebiusInt_isLower r n
  unfold truncatedLowerMoebius
  exact_mod_cast h

theorem abs_truncatedLowerMoebiusInt_le_one (r n : Nat) :
    |truncatedLowerMoebiusInt r n| ≤ 1 := by
  unfold truncatedLowerMoebiusInt
  split_ifs
  · exact ArithmeticFunction.abs_moebius_le_one
  · simp

theorem abs_truncatedLowerMoebius_le_one (r n : Nat) :
    |truncatedLowerMoebius r n| ≤ 1 := by
  unfold truncatedLowerMoebius
  exact_mod_cast abs_truncatedLowerMoebiusInt_le_one r n

theorem BoundingSieve.truncatedLower_errSum_le
    (s : BoundingSieve) (r : Nat) :
    s.errSum (truncatedLowerMoebius r) ≤
      ∑ d ∈ s.prodPrimes.divisors, |s.rem d| := by
  unfold BoundingSieve.errSum
  apply Finset.sum_le_sum
  intro d _hd
  calc
    |truncatedLowerMoebius r d| * |s.rem d| ≤
        1 * |s.rem d| :=
      mul_le_mul_of_nonneg_right
        (abs_truncatedLowerMoebius_le_one r d) (abs_nonneg _)
    _ = |s.rem d| := one_mul _

theorem BoundingSieve.truncatedLower_main_sub_fullRemainder_le_sifted
    (s : BoundingSieve) (r : Nat) :
    s.totalMass * s.mainSum (truncatedLowerMoebius r) -
        (∑ d ∈ s.prodPrimes.divisors, |s.rem d|) ≤
      s.siftedSum := by
  have hlower := BoundingSieve.lowerMoebius_main_sub_error_le_siftedSum
    (s := s) (truncatedLowerMoebius r) (truncatedLowerMoebius_isLower r)
  have herr := BoundingSieve.truncatedLower_errSum_le s r
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.RosserRestrictedPairing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators


variable {α : Type*} [DecidableEq α]

def rosserTruncatedSubsets (factors : Finset α) (r : Nat) : Finset (Finset α) :=
  factors.powerset.filter fun subset => subset.card < 2 * r

def rosserAllowedSubsets
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Finset (Finset α) :=
  (rosserTruncatedSubsets factors r).filter fun subset => allowed subset

def rosserRemovedSubsets
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Finset (Finset α) :=
  (rosserTruncatedSubsets factors r).filter fun subset => !allowed subset

def rosserRemovedEven
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Finset (Finset α) :=
  (rosserRemovedSubsets factors r allowed).filter fun subset => Even subset.card

def rosserRemovedOdd
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Finset (Finset α) :=
  (rosserRemovedSubsets factors r allowed).filter fun subset => Odd subset.card

def rosserRestrictedAlternatingSum
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) : Int :=
  ∑ subset ∈ rosserAllowedSubsets factors r allowed,
    (-1 : Int) ^ subset.card

omit [DecidableEq α] in
theorem rosserTruncated_alternatingSum_eq_oddTruncated
    (factors : Finset α) (r : Nat) :
    (∑ subset ∈ rosserTruncatedSubsets factors r,
        (-1 : Int) ^ subset.card) =
      oddTruncatedAlternatingChoose factors.card r := by
  unfold rosserTruncatedSubsets
  rw [Finset.sum_filter]
  calc
    (∑ subset ∈ factors.powerset,
        if subset.card < 2 * r then (-1 : Int) ^ subset.card else 0) =
      ∑ k ∈ Finset.range (factors.card + 1),
        factors.card.choose k •
          (if k < 2 * r then (-1 : Int) ^ k else 0) := by
      exact Finset.sum_powerset_apply_card
        (fun k => if k < 2 * r then (-1 : Int) ^ k else 0)
    _ = oddTruncatedAlternatingChoose factors.card r :=
      sum_choose_mul_truncated_eq_oddTruncated factors.card r

theorem rosserRemoved_even_union_odd
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    rosserRemovedEven factors r allowed ∪ rosserRemovedOdd factors r allowed =
      rosserRemovedSubsets factors r allowed := by
  ext subset
  constructor
  · intro h
    rcases Finset.mem_union.mp h with heven | hodd
    · exact (Finset.mem_filter.mp heven).1
    · exact (Finset.mem_filter.mp hodd).1
  · intro h
    rcases Nat.even_or_odd subset.card with heven | hodd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, heven⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hodd⟩)

omit [DecidableEq α] in
theorem rosserRemoved_even_disjoint_odd
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    Disjoint (rosserRemovedEven factors r allowed)
      (rosserRemovedOdd factors r allowed) := by
  rw [Finset.disjoint_left]
  intro subset heven hodd
  have he := (Finset.mem_filter.mp heven).2
  have ho := (Finset.mem_filter.mp hodd).2
  exact (Nat.not_even_iff_odd.mpr ho) he

theorem rosserRemoved_alternatingSum_eq_card_sub
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    (∑ subset ∈ rosserRemovedSubsets factors r allowed,
        (-1 : Int) ^ subset.card) =
      (rosserRemovedEven factors r allowed).card -
        (rosserRemovedOdd factors r allowed).card := by
  rw [← rosserRemoved_even_union_odd factors r allowed,
    Finset.sum_union (rosserRemoved_even_disjoint_odd factors r allowed)]
  have heven :
      (∑ subset ∈ rosserRemovedEven factors r allowed,
          (-1 : Int) ^ subset.card) =
        (rosserRemovedEven factors r allowed).card := by
    calc
      _ = ∑ _subset ∈ rosserRemovedEven factors r allowed, (1 : Int) := by
        apply Finset.sum_congr rfl
        intro subset hsubset
        exact ((Finset.mem_filter.mp hsubset).2.neg_one_pow)
      _ = _ := by simp
  have hodd :
      (∑ subset ∈ rosserRemovedOdd factors r allowed,
          (-1 : Int) ^ subset.card) =
        -(rosserRemovedOdd factors r allowed).card := by
    calc
      _ = ∑ _subset ∈ rosserRemovedOdd factors r allowed, (-1 : Int) := by
        apply Finset.sum_congr rfl
        intro subset hsubset
        exact ((Finset.mem_filter.mp hsubset).2.neg_one_pow)
      _ = _ := by simp
  rw [heven, hodd]
  rw [sub_eq_add_neg]

omit [DecidableEq α] in
theorem rosserTruncated_alternatingSum_eq_allowed_add_removed
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool) :
    (∑ subset ∈ rosserTruncatedSubsets factors r,
        (-1 : Int) ^ subset.card) =
      rosserRestrictedAlternatingSum factors r allowed +
        ∑ subset ∈ rosserRemovedSubsets factors r allowed,
          (-1 : Int) ^ subset.card := by
  unfold rosserRestrictedAlternatingSum rosserAllowedSubsets
    rosserRemovedSubsets
  simpa using (Finset.sum_filter_add_sum_filter_not
    (s := rosserTruncatedSubsets factors r)
    (p := fun subset => allowed subset)
    (f := fun subset => (-1 : Int) ^ subset.card)).symm

/-- Generic sign-pairing consumer for Iwaniec restrictions.  Constructing an
injection from removed odd nodes to removed even nodes is enough to retain the
lower Bonferroni direction. -/
theorem rosserRestrictedAlternatingSum_le_truncated_of_card
    (factors : Finset α) (r : Nat) (allowed : Finset α → Bool)
    (hpair : (rosserRemovedOdd factors r allowed).card ≤
      (rosserRemovedEven factors r allowed).card) :
    rosserRestrictedAlternatingSum factors r allowed ≤
      ∑ subset ∈ rosserTruncatedSubsets factors r,
        (-1 : Int) ^ subset.card := by
  have hsplit := rosserTruncated_alternatingSum_eq_allowed_add_removed
    factors r allowed
  have hremoved := rosserRemoved_alternatingSum_eq_card_sub
    factors r allowed
  rw [hremoved] at hsplit
  have hpairInt :
      ((rosserRemovedOdd factors r allowed).card : Int) ≤
        (rosserRemovedEven factors r allowed).card := by
    exact_mod_cast hpair
  omega

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.RosserRestrictedLowerMoebius -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega BigOperators
open Finset Nat UniqueFactorizationMonoid


def restrictedLowerMoebiusInt
    (r : Nat) (allowed : Finset Nat → Bool) (n : Nat) : Int :=
  if ArithmeticFunction.cardFactors n < 2 * r ∧ allowed n.primeFactors then
    ArithmeticFunction.moebius n
  else 0

def restrictedLowerMoebius
    (r : Nat) (allowed : Finset Nat → Bool) (n : Nat) : Real :=
  restrictedLowerMoebiusInt r allowed n

theorem restrictedLowerMoebiusInt_subset_prod
    {n r : Nat} {allowed : Finset Nat → Bool}
    (t : Finset Nat)
    (ht : t ∈ (normalizedFactors n).toFinset.powerset) :
    restrictedLowerMoebiusInt r allowed t.val.prod =
      if t.card < 2 * r ∧ allowed t then (-1 : Int) ^ t.card else 0 := by
  obtain ⟨hsquare, homega, hmu⟩ := normalizedFactorSubset_prod_data t ht
  have hpf := normalizedFactorSubset_prod_primeFactors t ht
  unfold restrictedLowerMoebiusInt
  rw [homega, hmu, hpf]

theorem restrictedLowerMoebiusInt_divisor_sum_eq
    {n r : Nat} {allowed : Finset Nat → Bool} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, restrictedLowerMoebiusInt r allowed d) =
      rosserRestrictedAlternatingSum
        (normalizedFactors n).toFinset r allowed := by
  let factors := (normalizedFactors n).toFinset
  have hfilter :
      (∑ d ∈ n.divisors, restrictedLowerMoebiusInt r allowed d) =
        ∑ d ∈ n.divisors with Squarefree d,
          restrictedLowerMoebiusInt r allowed d := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hnotSquare : ¬ Squarefree d := fun hs =>
      hnot (Finset.mem_filter.mpr ⟨hd, hs⟩)
    simp [restrictedLowerMoebiusInt,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnotSquare]
  rw [hfilter, Nat.sum_divisors_filter_squarefree hn]
  change (∑ t ∈ factors.powerset,
    restrictedLowerMoebiusInt r allowed t.val.prod) = _
  calc
    _ = ∑ t ∈ factors.powerset,
        (if t.card < 2 * r ∧ allowed t then (-1 : Int) ^ t.card else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact restrictedLowerMoebiusInt_subset_prod t (by simpa [factors] using ht)
    _ = ∑ t ∈ rosserAllowedSubsets factors r allowed,
        (-1 : Int) ^ t.card := by
      unfold rosserAllowedSubsets rosserTruncatedSubsets
      rw [Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _ht
      by_cases hcard : t.card < 2 * r <;>
        by_cases ha : allowed t <;> simp [hcard, ha]
    _ = _ := rfl

theorem restrictedLowerMoebius_isLower_of_pairing
    (r : Nat) (allowed : Finset Nat → Bool)
    (hpair : ∀ n : Nat,
      (rosserRemovedOdd (normalizedFactors n).toFinset r allowed).card ≤
        (rosserRemovedEven (normalizedFactors n).toFinset r allowed).card) :
    BoundingSieve.IsLowerMoebius (restrictedLowerMoebius r allowed) := by
  intro n
  by_cases hn0 : n = 0
  · subst n
    simp [restrictedLowerMoebius, restrictedLowerMoebiusInt]
  · have hsum := restrictedLowerMoebiusInt_divisor_sum_eq
      (n := n) (r := r) (allowed := allowed) hn0
    have hrestrict := rosserRestrictedAlternatingSum_le_truncated_of_card
      (normalizedFactors n).toFinset r allowed (hpair n)
    rw [rosserTruncated_alternatingSum_eq_oddTruncated] at hrestrict
    have halt := oddTruncatedAlternatingChoose_le_indicator
      (normalizedFactors n).toFinset.card r
    have hfactorZero : (normalizedFactors n).toFinset.card = 0 ↔ n = 1 := by
      rw [Finset.card_eq_zero, Multiset.toFinset_eq_empty,
        normalizedFactors_eq_zero_iff hn0, Nat.isUnit_iff]
    have halt' : oddTruncatedAlternatingChoose
        (normalizedFactors n).toFinset.card r ≤
          if n = 1 then 1 else 0 := by
      simpa only [hfactorZero] using halt
    unfold restrictedLowerMoebius
    exact_mod_cast hsum ▸ hrestrict.trans halt'

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLowerTree -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- The literal lower-sieve recursion in Iwaniec (1971), Lemma 1, equation
`(2.2)`.  `selected` stores the already selected factors in decreasing order and
`tail` the still available smaller factors.  Odd-numbered selections are
unrestricted.  An even-numbered selection is retained precisely when
`evenRestriction prefix factor` holds.  The depth cut `length < 2 * r` is the
odd Bonferroni truncation appearing in `(2.2)` and `(2.6)`. -/
def iwaniecLowerTreeSum
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool) :
    List α → List α → Int
  | _selected, [] => 1
  | selected, factor :: tail =>
      let skipped := iwaniecLowerTreeSum r evenRestriction selected tail
      if selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        skipped -
          iwaniecLowerTreeSum r evenRestriction
            (selected ++ [factor]) tail
      else
        skipped

/-- The two complementary sign invariants behind Iwaniec's lower sieve.

* At odd depth the continuation sum is nonnegative.
* At even depth, provided that an available factor remains, the continuation
  sum is nonpositive.

The proof is the paper's recursion rather than a cardinality surrogate.  The
smallest remaining factor supplies the terminal cancellation in the even
case; at odd depth an even child with a nonempty tail is already nonpositive.
-/
theorem iwaniecLowerTreeSum_parity_bounds
    {α : Type*} (r : Nat)
    (evenRestriction : List α → α → Bool) (tail : List α) :
    (∀ selected : List α,
        selected.length < 2 * r → Odd selected.length →
          0 ≤ iwaniecLowerTreeSum r evenRestriction selected tail) ∧
      (∀ selected : List α,
        selected.length < 2 * r → Even selected.length → tail ≠ [] →
          iwaniecLowerTreeSum r evenRestriction selected tail ≤ 0) := by
  induction tail with
  | nil =>
      constructor
      · intro selected _hdepth _hodd
        simp [iwaniecLowerTreeSum]
      · intro selected _hdepth _heven htail
        exact (htail rfl).elim
  | cons factor tail ih =>
      rcases ih with ⟨ihOdd, ihEven⟩
      constructor
      · intro selected hdepth hodd
        rw [iwaniecLowerTreeSum]
        by_cases hselect :
            selected.length + 1 < 2 * r ∧
              (Even selected.length ∨ evenRestriction selected factor)
        · rw [if_pos hselect]
          have hskip :
              0 ≤ iwaniecLowerTreeSum r evenRestriction selected tail :=
            ihOdd selected hdepth hodd
          by_cases htail : tail = []
          · subst tail
            simp [iwaniecLowerTreeSum]
          · have hchild :
                iwaniecLowerTreeSum r evenRestriction
                    (selected ++ [factor]) tail ≤ 0 := by
              apply ihEven
              · simpa using hselect.1
              · simpa using hodd.add_one
              · exact htail
            omega
        · rw [if_neg hselect]
          exact ihOdd selected hdepth hodd
      · intro selected hdepth heven _htail
        rw [iwaniecLowerTreeSum]
        have hnextDepth : selected.length + 1 < 2 * r := by
          obtain ⟨k, hk⟩ := heven
          omega
        have hselect :
            selected.length + 1 < 2 * r ∧
              (Even selected.length ∨ evenRestriction selected factor) :=
          ⟨hnextDepth, Or.inl heven⟩
        rw [if_pos hselect]
        by_cases htail : tail = []
        · subst tail
          simp [iwaniecLowerTreeSum]
        · have hskip :
              iwaniecLowerTreeSum r evenRestriction selected tail ≤ 0 :=
            ihEven selected hdepth heven htail
          have hchild :
              0 ≤ iwaniecLowerTreeSum r evenRestriction
                  (selected ++ [factor]) tail := by
            apply ihOdd
            · simpa using hnextDepth
            · simpa using heven.add_one
          omega

/-- Root form of Iwaniec's lower Bonferroni inequality.  It is uniform in the
actual even-position restriction, so the later cubic prefix cutoff can be
substituted without adding a new combinatorial premise. -/
theorem iwaniecLowerTreeSum_root_nonpos
    {α : Type*} (r : Nat) (hr : 0 < r)
    (evenRestriction : List α → α → Bool) (factors : List α)
    (hfactors : factors ≠ []) :
    iwaniecLowerTreeSum r evenRestriction [] factors ≤ 0 := by
  exact (iwaniecLowerTreeSum_parity_bounds
    r evenRestriction factors).2 [] (by simp [hr]) (by simp) hfactors

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecLowerExpansion -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Contribution of one ordered sublist to Iwaniec's lower expansion.  The
recursive definition keeps the original quantifier order: after every chosen
factor, the next restriction is evaluated against the entire chosen prefix. -/
def iwaniecLowerContinuationTerm
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool) :
    List α → List α → Int
  | _selected, [] => 1
  | selected, factor :: tail =>
      if selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor) then
        -iwaniecLowerContinuationTerm r evenRestriction
          (selected ++ [factor]) tail
      else
        0

/-- The explicit alternating sublist expansion consumed by the recursive
lower sieve. -/
def iwaniecLowerExpansionSum
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected tail : List α) : Int :=
  (tail.sublists.map fun extension =>
    iwaniecLowerContinuationTerm r evenRestriction selected extension).sum

theorem iwaniecLowerContinuationTerm_ne_zero_length_lt
    {α : Type*} {r : Nat} {evenRestriction : List α → α → Bool}
    {selected extension : List α}
    (hselected : selected.length < 2 * r)
    (hterm : iwaniecLowerContinuationTerm r evenRestriction
      selected extension ≠ 0) :
    selected.length + extension.length < 2 * r := by
  induction extension generalizing selected with
  | nil => simpa using hselected
  | cons factor tail ih =>
      rw [iwaniecLowerContinuationTerm] at hterm
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨ evenRestriction selected factor)
      · rw [if_pos hselect] at hterm
        have hchild : iwaniecLowerContinuationTerm r evenRestriction
            (selected ++ [factor]) tail ≠ 0 := by
          simpa using hterm
        have hnext : (selected ++ [factor]).length < 2 * r := by
          simpa using hselect.1
        have hresult := ih hnext hchild
        simp only [List.length_cons, List.length_append,
          List.length_singleton] at hresult ⊢
        omega
      · rw [if_neg hselect] at hterm
        exact (hterm rfl).elim

theorem List.sum_map_flatMap_pair
    {α β : Type*} [AddCommMonoid β]
    (values : List (List α)) (head : α) (weight : List α → β) :
    ((values.flatMap fun extension => [extension, head :: extension]).map
        weight).sum =
      (values.map weight).sum +
        (values.map fun extension => weight (head :: extension)).sum := by
  induction values with
  | nil => simp
  | cons value values ih => simp [ih, add_assoc, add_left_comm]

theorem List.sum_map_neg
    {α β : Type*} [AddCommGroup β]
    (values : List α) (weight : α → β) :
    (values.map fun value => -weight value).sum =
      -(values.map weight).sum := by
  induction values with
  | nil => simp
  | cons value values ih => simp [ih, add_comm]

/-- Iwaniec's recursive tree is definitionally the alternating sum over all
ordered sublists.  This is the bridge from Lemma 1's recursive proof to the
global divisor coefficient used by the arithmetic sieve. -/
theorem iwaniecLowerExpansionSum_eq_tree
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected tail : List α) :
    iwaniecLowerExpansionSum r evenRestriction selected tail =
      iwaniecLowerTreeSum r evenRestriction selected tail := by
  induction tail generalizing selected with
  | nil =>
      simp [iwaniecLowerExpansionSum, iwaniecLowerContinuationTerm,
        iwaniecLowerTreeSum]
  | cons factor tail ih =>
      rw [iwaniecLowerExpansionSum, List.sublists_cons]
      change
        ((tail.sublists.flatMap fun extension =>
            [extension, factor :: extension]).map
          (fun extension =>
            iwaniecLowerContinuationTerm r evenRestriction selected
              extension)).sum = _
      rw [List.sum_map_flatMap_pair]
      change iwaniecLowerExpansionSum r evenRestriction selected tail +
          (tail.sublists.map fun extension =>
            iwaniecLowerContinuationTerm r evenRestriction selected
              (factor :: extension)).sum = _
      rw [ih, iwaniecLowerTreeSum]
      by_cases hselect :
          selected.length + 1 < 2 * r ∧
            (Even selected.length ∨ evenRestriction selected factor)
      · rw [if_pos hselect]
        simp_rw [iwaniecLowerContinuationTerm, if_pos hselect]
        rw [List.sum_map_neg]
        change iwaniecLowerTreeSum r evenRestriction selected tail -
            iwaniecLowerExpansionSum r evenRestriction
              (selected ++ [factor]) tail = _
        rw [ih]
      · rw [if_neg hselect]
        simp_rw [iwaniecLowerContinuationTerm, if_neg hselect]
        simp

/-- Explicit sublist form of the lower Bonferroni inequality. -/
theorem iwaniecLowerExpansionSum_root_nonpos
    {α : Type*} (r : Nat) (hr : 0 < r)
    (evenRestriction : List α → α → Bool) (factors : List α)
    (hfactors : factors ≠ []) :
    iwaniecLowerExpansionSum r evenRestriction [] factors ≤ 0 := by
  rw [iwaniecLowerExpansionSum_eq_tree]
  exact iwaniecLowerTreeSum_root_nonpos
    r hr evenRestriction factors hfactors

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecOrderedFactors -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


/-- Canonical decreasing order of a finite factor set. -/
def iwaniecDescendingFactors (factors : Finset Nat) : List Nat :=
  factors.sort (fun left right => right ≤ left)

/-- All ordered factor sublists, represented without duplicate list values. -/
def iwaniecOrderedFactorSublists (factors : Finset Nat) : Finset (List Nat) :=
  ⟨(iwaniecDescendingFactors factors).sublists,
    (Finset.sort_nodup factors (fun left right => right ≤ left)).sublists⟩

@[simp]
theorem mem_iwaniecOrderedFactorSublists
    {factors : Finset Nat} {ordered : List Nat} :
    ordered ∈ iwaniecOrderedFactorSublists factors ↔
      List.Sublist ordered (iwaniecDescendingFactors factors) := by
  change ordered ∈ (iwaniecDescendingFactors factors).sublists ↔ _
  exact List.mem_sublists

theorem iwaniecDescendingFactors_injective :
    Function.Injective iwaniecDescendingFactors := by
  intro left right heq
  have hsets := congrArg List.toFinset heq
  simpa [iwaniecDescendingFactors] using hsets

theorem iwaniecDescendingFactors_sublist_of_subset
    {small large : Finset Nat} (hsubset : small ⊆ large) :
    List.Sublist (iwaniecDescendingFactors small)
      (iwaniecDescendingFactors large) := by
  apply List.sublist_of_subperm_of_pairwise
    (r := fun left right : Nat => right ≤ left)
  · apply List.Nodup.subperm
    · exact Finset.sort_nodup small (fun left right => right ≤ left)
    · intro factor hfactor
      have hsmall : factor ∈ small := by
        simpa [iwaniecDescendingFactors] using hfactor
      have hlarge := hsubset hsmall
      simpa [iwaniecDescendingFactors] using hlarge
  · exact Finset.pairwise_sort small (fun left right => right ≤ left)
  · exact Finset.pairwise_sort large (fun left right => right ≤ left)

theorem iwaniecDescendingFactors_toFinset_of_orderedSublist
    {factors : Finset Nat} {ordered : List Nat}
    (hordered : List.Sublist ordered (iwaniecDescendingFactors factors)) :
    iwaniecDescendingFactors ordered.toFinset = ordered := by
  have hnodup : ordered.Nodup :=
    (Finset.sort_nodup factors
      (fun left right : Nat => right ≤ left)).sublist hordered
  apply (List.toFinset_sort (r := fun left right : Nat => right ≤ left)
    hnodup).2
  exact (Finset.pairwise_sort factors
    (fun left right => right ≤ left)).sublist hordered

theorem iwaniecOrderedFactorSublists_eq_image
    (factors : Finset Nat) :
    iwaniecOrderedFactorSublists factors =
      factors.powerset.image iwaniecDescendingFactors := by
  ext ordered
  constructor
  · intro hordered
    have hsublist := mem_iwaniecOrderedFactorSublists.mp hordered
    apply Finset.mem_image.mpr
    refine ⟨ordered.toFinset, ?_, ?_⟩
    · apply Finset.mem_powerset.mpr
      intro factor hfactor
      have hmem : factor ∈ ordered := by simpa using hfactor
      have hambient : factor ∈ iwaniecDescendingFactors factors :=
        hsublist.subset hmem
      simpa [iwaniecDescendingFactors] using hambient
    · exact iwaniecDescendingFactors_toFinset_of_orderedSublist hsublist
  · intro himage
    obtain ⟨subset, hsubset, rfl⟩ := Finset.mem_image.mp himage
    apply mem_iwaniecOrderedFactorSublists.mpr
    exact iwaniecDescendingFactors_sublist_of_subset
      (Finset.mem_powerset.mp hsubset)

/-- Reindex a powerset sum by the literal decreasing ordered sublists. -/
theorem sum_powerset_iwaniecDescendingFactors
    {β : Type*} [AddCommMonoid β]
    (factors : Finset Nat) (weight : List Nat → β) :
    (∑ subset ∈ factors.powerset,
        weight (iwaniecDescendingFactors subset)) =
      ∑ ordered ∈ iwaniecOrderedFactorSublists factors, weight ordered := by
  rw [iwaniecOrderedFactorSublists_eq_image]
  symm
  exact Finset.sum_image fun _left _hleft _right _hright heq =>
    iwaniecDescendingFactors_injective heq

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicLowerMoebius -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega BigOperators
open Finset Nat UniqueFactorizationMonoid


/-- Polynomial form of Iwaniec's literal cutoff
`p_(2i) < (y / (p_1 ... p_(2i-1)))^(1/3)`.  All quantities are positive
natural numbers in the later prime-factor consumer, so cross multiplication
gives exactly the strict cubic prefix condition below. -/
def iwaniecCubicEvenRestriction
    (y : Nat) (selected : List Nat) (factor : Nat) : Bool :=
  decide (factor ^ 3 * selected.prod < y)

/-- Iwaniec's lower Rosser coefficient, with squarefree support and the exact
decreasing prime-factor order from equation `(2.6)`. -/
def iwaniecCubicLowerMoebiusInt (r y n : Nat) : Int :=
  if Squarefree n then
    iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
      (iwaniecDescendingFactors n.primeFactors)
  else
    0

def iwaniecCubicLowerMoebius (r y n : Nat) : Real :=
  iwaniecCubicLowerMoebiusInt r y n

theorem abs_iwaniecLowerContinuationTerm_le_one
    {α : Type*} (r : Nat) (evenRestriction : List α → α → Bool)
    (selected extension : List α) :
    |iwaniecLowerContinuationTerm r evenRestriction selected extension| ≤ 1 := by
  induction extension generalizing selected with
  | nil => simp [iwaniecLowerContinuationTerm]
  | cons factor extension ih =>
      rw [iwaniecLowerContinuationTerm]
      split_ifs
      · simpa using ih (selected ++ [factor])
      · simp

theorem abs_iwaniecCubicLowerMoebiusInt_le_one (r y n : Nat) :
    |iwaniecCubicLowerMoebiusInt r y n| ≤ 1 := by
  unfold iwaniecCubicLowerMoebiusInt
  split_ifs
  · exact abs_iwaniecLowerContinuationTerm_le_one _ _ _ _
  · simp

theorem abs_iwaniecCubicLowerMoebius_le_one (r y n : Nat) :
    |iwaniecCubicLowerMoebius r y n| ≤ 1 := by
  unfold iwaniecCubicLowerMoebius
  exact_mod_cast abs_iwaniecCubicLowerMoebiusInt_le_one r y n

theorem iwaniecCubicLowerMoebiusInt_subset_prod
    {n r y : Nat} (subset : Finset Nat)
    (hsubset : subset ∈ (normalizedFactors n).toFinset.powerset) :
    iwaniecCubicLowerMoebiusInt r y subset.val.prod =
      iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
        (iwaniecDescendingFactors subset) := by
  obtain ⟨hsquare, _homega, _hmu⟩ :=
    normalizedFactorSubset_prod_data subset hsubset
  have hpf := normalizedFactorSubset_prod_primeFactors subset hsubset
  unfold iwaniecCubicLowerMoebiusInt
  rw [if_pos hsquare, hpf]

theorem sum_iwaniecOrderedFactorSublists_eq_expansion
    (r y : Nat) (factors : Finset Nat) :
    (∑ ordered ∈ iwaniecOrderedFactorSublists factors,
        iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
          ordered) =
      iwaniecLowerExpansionSum r (iwaniecCubicEvenRestriction y) []
        (iwaniecDescendingFactors factors) := by
  rfl

theorem iwaniecCubicLowerMoebiusInt_divisor_sum_eq
    {n r y : Nat} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, iwaniecCubicLowerMoebiusInt r y d) =
      iwaniecLowerExpansionSum r (iwaniecCubicEvenRestriction y) []
        (iwaniecDescendingFactors (normalizedFactors n).toFinset) := by
  let factors := (normalizedFactors n).toFinset
  have hfilter :
      (∑ d ∈ n.divisors, iwaniecCubicLowerMoebiusInt r y d) =
        ∑ d ∈ n.divisors with Squarefree d,
          iwaniecCubicLowerMoebiusInt r y d := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hnotSquare : ¬Squarefree d := fun hsquare =>
      hnot (Finset.mem_filter.mpr ⟨hd, hsquare⟩)
    simp [iwaniecCubicLowerMoebiusInt, hnotSquare]
  rw [hfilter, Nat.sum_divisors_filter_squarefree hn]
  change (∑ subset ∈ factors.powerset,
      iwaniecCubicLowerMoebiusInt r y subset.val.prod) = _
  calc
    _ = ∑ subset ∈ factors.powerset,
        iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
          (iwaniecDescendingFactors subset) := by
      apply Finset.sum_congr rfl
      intro subset hsubset
      exact iwaniecCubicLowerMoebiusInt_subset_prod subset
        (by simpa [factors] using hsubset)
    _ = ∑ ordered ∈ iwaniecOrderedFactorSublists factors,
        iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
          ordered :=
      sum_powerset_iwaniecDescendingFactors factors _
    _ = _ := by
      simpa [factors] using
        sum_iwaniecOrderedFactorSublists_eq_expansion r y factors

theorem iwaniecCubicLowerMoebiusInt_isLower
    (r y : Nat) (hr : 0 < r) (n : Nat) :
    (∑ d ∈ n.divisors, iwaniecCubicLowerMoebiusInt r y d) ≤
      if n = 1 then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst n
    simp [iwaniecCubicLowerMoebiusInt]
  · rw [iwaniecCubicLowerMoebiusInt_divisor_sum_eq hn0]
    by_cases hn1 : n = 1
    · subst n
      simp [iwaniecLowerExpansionSum, iwaniecDescendingFactors,
        iwaniecLowerContinuationTerm]
    · rw [if_neg hn1]
      apply iwaniecLowerExpansionSum_root_nonpos r hr
      have hfactorZero :
          (normalizedFactors n).toFinset.card = 0 ↔ n = 1 := by
        rw [Finset.card_eq_zero, Multiset.toFinset_eq_empty,
          normalizedFactors_eq_zero_iff hn0, Nat.isUnit_iff]
      have hcard : (normalizedFactors n).toFinset.card ≠ 0 := fun hzero =>
        hn1 (hfactorZero.mp hzero)
      intro hlist
      have hlength := congrArg List.length hlist
      have : (normalizedFactors n).toFinset.card = 0 := by
        simpa [iwaniecDescendingFactors] using hlength
      exact hcard this

theorem iwaniecCubicLowerMoebius_isLower
    (r y : Nat) (hr : 0 < r) :
    BoundingSieve.IsLowerMoebius (iwaniecCubicLowerMoebius r y) := by
  intro n
  have h := iwaniecCubicLowerMoebiusInt_isLower r y hr n
  unfold iwaniecCubicLowerMoebius
  exact_mod_cast h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecCubicSupport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open scoped BigOperators
open Finset Nat


/-- The exact parity-sensitive invariant carried by Iwaniec's cubic tree.
At odd depth the selected product is already below `y`.  At positive even
depth the square of the last selected factor is retained as slack for the
next unrestricted odd selection. -/
def iwaniecCubicPrefixInvariant
    (y : Nat) (selected : List Nat) (previous : Nat) : Prop :=
  (Even selected.length ∧
      (selected = [] ∨ selected.prod * previous ^ 2 < y)) ∨
    (Odd selected.length ∧ selected.prod < y)

theorem iwaniecCubicPrefixInvariant_nil (y previous : Nat) :
    iwaniecCubicPrefixInvariant y [] previous := by
  exact Or.inl ⟨by simp, Or.inl rfl⟩

theorem iwaniecCubicPrefixInvariant_extend
    {r y previous factor : Nat} {selected : List Nat}
    (hpreviousPos : 0 < previous) (hpreviousLt : previous < y)
    (_hfactorPos : 0 < factor) (hfactorLe : factor ≤ previous)
    (hinvariant : iwaniecCubicPrefixInvariant y selected previous)
    (hselect : selected.length + 1 < 2 * r ∧
      (Even selected.length ∨
        iwaniecCubicEvenRestriction y selected factor)) :
    iwaniecCubicPrefixInvariant y (selected ++ [factor]) factor := by
  rcases hinvariant with ⟨heven, hempty | hslack⟩ | ⟨hodd, hproduct⟩
  · right
    constructor
    · simpa using heven.add_one
    · subst selected
      simpa using hfactorLe.trans_lt hpreviousLt
  · right
    constructor
    · simpa using heven.add_one
    · have hfactorLeSq : factor ≤ previous ^ 2 := by
        calc
          factor ≤ previous := hfactorLe
          _ ≤ previous ^ 2 := by nlinarith
      simp only [List.prod_append, List.prod_singleton]
      exact (Nat.mul_le_mul_left selected.prod hfactorLeSq).trans_lt hslack
  · left
    constructor
    · simpa using hodd.add_one
    · right
      have hnotEven : ¬Even selected.length :=
        Nat.not_even_iff_odd.mpr hodd
      have hrestriction :
          iwaniecCubicEvenRestriction y selected factor = true := by
        rcases hselect.2 with heven | hrestriction
        · exact (hnotEven heven).elim
        · exact hrestriction
      have hcubic : factor ^ 3 * selected.prod < y := by
        simpa [iwaniecCubicEvenRestriction] using hrestriction
      simp only [List.prod_append, List.prod_singleton]
      nlinarith [hcubic]

/-- A nonzero continuation term ends with product below the cubic level.
`previous` is an upper bound for the first available factor; decreasing order
then supplies the bound recursively. -/
theorem iwaniecLowerContinuationTerm_ne_zero_prod_lt
    (r y previous : Nat) (selected extension : List Nat)
    (hy : 1 < y) (hpreviousPos : 0 < previous)
    (hpreviousLt : previous < y)
    (hinvariant : iwaniecCubicPrefixInvariant y selected previous)
    (hpositive : ∀ factor ∈ extension, 0 < factor)
    (hbound : ∀ factor ∈ extension, factor ≤ previous)
    (hordered : extension.Pairwise fun left right => right ≤ left)
    (hterm : iwaniecLowerContinuationTerm r
      (iwaniecCubicEvenRestriction y) selected extension ≠ 0) :
    (selected ++ extension).prod < y := by
  induction extension generalizing selected previous with
  | nil =>
      simp only [List.append_nil]
      rcases hinvariant with ⟨_heven, hempty | hslack⟩ |
        ⟨_hodd, hproduct⟩
      · subst selected
        simpa using hy
      · exact (Nat.le_mul_of_pos_right selected.prod
          (by positivity : 0 < previous ^ 2)).trans_lt hslack
      · exact hproduct
  | cons factor extension ih =>
      have hfactorPos := hpositive factor (by simp)
      have hfactorLe := hbound factor (by simp)
      have hfactorLt : factor < y := hfactorLe.trans_lt hpreviousLt
      have hpair := List.pairwise_cons.mp hordered
      rw [iwaniecLowerContinuationTerm] at hterm
      by_cases hselect : selected.length + 1 < 2 * r ∧
          (Even selected.length ∨
            iwaniecCubicEvenRestriction y selected factor)
      · rw [if_pos hselect] at hterm
        have hchild :
            iwaniecLowerContinuationTerm r
              (iwaniecCubicEvenRestriction y)
              (selected ++ [factor]) extension ≠ 0 := by
          simpa using hterm
        have hresult := ih (selected := selected ++ [factor])
          (previous := factor) hfactorPos hfactorLt
          (iwaniecCubicPrefixInvariant_extend hpreviousPos
            hpreviousLt hfactorPos hfactorLe hinvariant hselect
          ) (by
            intro next hnext
            exact hpositive next (by simp [hnext])) (by
            intro next hnext
            exact hpair.1 next hnext) hpair.2 hchild
        simpa [List.append_assoc] using hresult
      · rw [if_neg hselect] at hterm
        exact (hterm rfl).elim

theorem iwaniecDescendingFactors_positive
    (factors : Finset Nat) (hprime : ∀ p ∈ factors, Nat.Prime p) :
    ∀ p ∈ iwaniecDescendingFactors factors, 0 < p := by
  intro p hp
  have hpMem : p ∈ factors := by
    simpa [iwaniecDescendingFactors] using hp
  exact (hprime p hpMem).pos

theorem iwaniecDescendingFactors_prod
    (factors : Finset Nat) :
    (iwaniecDescendingFactors factors).prod = ∏ p ∈ factors, p := by
  calc
    (iwaniecDescendingFactors factors).prod =
        (↑(iwaniecDescendingFactors factors) : Multiset Nat).prod := rfl
    _ = factors.val.prod := congrArg Multiset.prod
      (Finset.sort_eq factors (fun left right : Nat => right ≤ left))
    _ = ∏ p ∈ factors, p := Finset.prod_val factors

/-- Cubic support of the literal Iwaniec coefficient. -/
theorem iwaniecCubicLowerMoebiusInt_ne_zero_imp_lt
    {r y n : Nat} (hy : 1 < y)
    (hfactorLt : ∀ p ∈ n.primeFactors, p < y)
    (hcoeff : iwaniecCubicLowerMoebiusInt r y n ≠ 0) :
    n < y := by
  by_cases hn1 : n = 1
  · simpa [hn1] using hy
  have hsquare : Squarefree n := by
    by_contra hnotSquare
    exact hcoeff (by simp [iwaniecCubicLowerMoebiusInt, hnotSquare])
  have hfactorNonempty : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hzero
    have hprod : n = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsquare, hzero]
      simp
    exact hn1 hprod
  let ordered := iwaniecDescendingFactors n.primeFactors
  have horderedNonempty : ordered ≠ [] := by
    intro hnil
    have hsets := congrArg List.toFinset hnil
    have htoFinset : ordered.toFinset = n.primeFactors := by
      simp [ordered, iwaniecDescendingFactors]
    rw [htoFinset] at hsets
    exact hfactorNonempty.ne_empty hsets
  obtain ⟨first, tail, horderedEq⟩ := List.exists_cons_of_ne_nil horderedNonempty
  have hfirstMem : first ∈ ordered := by
    rw [horderedEq]
    simp
  have hfirstLt : first < y := by
    apply hfactorLt first
    simpa [ordered, iwaniecDescendingFactors] using hfirstMem
  have hpositive : ∀ p ∈ ordered, 0 < p := by
    apply iwaniecDescendingFactors_positive
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have hbound : ∀ p ∈ ordered, p ≤ first := by
    intro p hp
    have hpair : ordered.Pairwise (fun left right : Nat => right ≤ left) := by
      exact Finset.pairwise_sort n.primeFactors
        (fun left right : Nat => right ≤ left)
    rw [horderedEq] at hp hpair
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpair).1 p hp
  have hterm :
      iwaniecLowerContinuationTerm r (iwaniecCubicEvenRestriction y) []
        ordered ≠ 0 := by
    simpa [iwaniecCubicLowerMoebiusInt, hsquare, ordered] using hcoeff
  have hprodLt := iwaniecLowerContinuationTerm_ne_zero_prod_lt
    r y first [] ordered hy (hpositive first hfirstMem) hfirstLt
    (iwaniecCubicPrefixInvariant_nil y first) hpositive hbound
    (Finset.pairwise_sort n.primeFactors
      (fun left right : Nat => right ≤ left)) hterm
  rw [List.nil_append, iwaniecDescendingFactors_prod,
    Nat.prod_primeFactors_of_squarefree hsquare] at hprodLt
  exact hprodLt

theorem iwaniecCubicLowerMoebius_ne_zero_imp_lt
    {r y n : Nat} (hy : 1 < y)
    (hfactorLt : ∀ p ∈ n.primeFactors, p < y)
    (hcoeff : iwaniecCubicLowerMoebius r y n ≠ 0) :
    n < y := by
  have hcoeffInt : iwaniecCubicLowerMoebiusInt r y n ≠ 0 := by
    intro hzero
    apply hcoeff
    simp [iwaniecCubicLowerMoebius, hzero]
  exact iwaniecCubicLowerMoebiusInt_ne_zero_imp_lt hy hfactorLt
    hcoeffInt

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.UniformCompositeSurvivor -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-!
# Uniform composite survivor coordinates

For a set `Q` of at most `H` prime labels, this file constructs a composite
integer in every interval of one fixed length (once the lower endpoint is
large enough) which is divisible by no member of `Q`.  The length depends
only on `H`, never on the identities or magnitudes of the primes.

The proof is elementary.  Put `M = (H + 1)#`, the primorial through `H + 1`,
and inspect `H + 1` integers in one residue class modulo `M`.  A label at
most `H + 1` divides none of them; a larger prime label divides at most one.
Since there are at most `H` labels, one candidate survives.  Multiplication
by one of the first `H + 1` primes missing from `Q` makes the survivor
composite while retaining coprimality.

Using the primorial rather than `(H + 1)!` is quantitatively decisive:
Mathlib proves `(H + 1)# ≤ 4 ^ (H + 1)`, so the resulting fixed-rank
confinement cost is exponential rather than factorial.
-/

def uniformCoprimeModulus (H : Nat) : Nat :=
  primorial (H + 1)

def uniformCoprimeBase (H lower : Nat) : Nat :=
  (lower / uniformCoprimeModulus H + 1) * uniformCoprimeModulus H + 1

def uniformCoprimeCandidate (H lower index : Nat) : Nat :=
  uniformCoprimeBase H lower + index * uniformCoprimeModulus H

theorem uniformCoprimeModulus_pos (H : Nat) :
    0 < uniformCoprimeModulus H := by
  exact primorial_pos _

theorem uniformCoprimeModulus_le_four_pow (H : Nat) :
    uniformCoprimeModulus H ≤ 4 ^ (H + 1) := by
  exact primorial_le_four_pow _

theorem uniformCoprimeModulus_mono {H K : Nat} (hHK : H ≤ K) :
    uniformCoprimeModulus H ≤ uniformCoprimeModulus K := by
  exact primorial_mono (Nat.add_le_add_right hHK 1)

theorem uniformCoprimeCandidate_gt (H lower index : Nat) :
    lower < uniformCoprimeCandidate H lower index := by
  let M := uniformCoprimeModulus H
  have hM : 0 < M := uniformCoprimeModulus_pos H
  have hmod : lower % M < M := Nat.mod_lt lower hM
  have hdecompose : lower % M + M * (lower / M) = lower :=
    Nat.mod_add_div lower M
  have hbase : lower < (lower / M + 1) * M + 1 := by
    rw [Nat.add_mul]
    rw [Nat.mul_comm M (lower / M)] at hdecompose
    omega
  exact hbase.trans_le <| by
    simp [uniformCoprimeCandidate, uniformCoprimeBase, M]

theorem uniformCoprimeCandidate_le
    {H lower index : Nat} (hindex : index ≤ H) :
    uniformCoprimeCandidate H lower index ≤
      lower + (H + 2) * uniformCoprimeModulus H := by
  let M := uniformCoprimeModulus H
  have hM : 0 < M := uniformCoprimeModulus_pos H
  have hmod : lower % M < M := Nat.mod_lt lower hM
  have hdecompose : lower % M + M * (lower / M) = lower :=
    Nat.mod_add_div lower M
  have hindexMul : index * M ≤ H * M := Nat.mul_le_mul_right M hindex
  have hbase : (lower / M + 1) * M + 1 ≤ lower + M + 1 := by
    rw [Nat.add_mul]
    rw [Nat.mul_comm M (lower / M)] at hdecompose
    omega
  change (lower / M + 1) * M + 1 + index * M ≤
    lower + (H + 2) * M
  have hHM : H * M + (M + 1) ≤ (H + 2) * M := by
    rw [Nat.add_mul]
    omega
  omega

theorem prime_not_dvd_uniformCoprimeCandidate_of_le
    {H lower index q : Nat} (hq : Nat.Prime q) (hqSmall : q ≤ H + 1) :
    ¬ q ∣ uniformCoprimeCandidate H lower index := by
  intro hqCandidate
  have hqModulus : q ∣ uniformCoprimeModulus H := by
    exact hq.dvd_primorial_iff.2 hqSmall
  let coefficient := lower / uniformCoprimeModulus H + 1 + index
  have hcandidateEq :
      uniformCoprimeCandidate H lower index =
        coefficient * uniformCoprimeModulus H + 1 := by
    simp only [uniformCoprimeCandidate, uniformCoprimeBase, coefficient]
    ring
  have hqProduct :
      q ∣ coefficient * uniformCoprimeModulus H :=
    dvd_mul_of_dvd_right hqModulus coefficient
  rw [hcandidateEq] at hqCandidate
  exact hq.not_dvd_one <| (Nat.dvd_add_iff_right hqProduct).mpr hqCandidate

def uniformKilledIndices (H lower q : Nat) : Finset Nat :=
  (Finset.range (H + 1)).filter fun index ↦
    q ∣ uniformCoprimeCandidate H lower index

theorem uniformKilledIndices_card_le_one
    {H lower q : Nat} (hq : Nat.Prime q) :
    (uniformKilledIndices H lower q).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro left right hleft hright
  have hleftData := Finset.mem_filter.mp hleft
  have hrightData := Finset.mem_filter.mp hright
  have hleftBound : left ≤ H := by
    have := Finset.mem_range.mp hleftData.1
    omega
  have hrightBound : right ≤ H := by
    have := Finset.mem_range.mp hrightData.1
    omega
  by_cases hqSmall : q ≤ H + 1
  · exact False.elim <|
      prime_not_dvd_uniformCoprimeCandidate_of_le hq hqSmall hleftData.2
  · have hqLarge : H + 1 < q := by omega
    rcases le_total left right with hle | hle
    · have hcandidatesLe :
          uniformCoprimeCandidate H lower left ≤
            uniformCoprimeCandidate H lower right := by
        simp only [uniformCoprimeCandidate]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _
      have hqDifference :
          q ∣ uniformCoprimeCandidate H lower right -
            uniformCoprimeCandidate H lower left :=
        Nat.dvd_sub hrightData.2 hleftData.2
      have hdifferenceEq :
          uniformCoprimeCandidate H lower right -
              uniformCoprimeCandidate H lower left =
            (right - left) * uniformCoprimeModulus H := by
        simp only [uniformCoprimeCandidate]
        rw [Nat.add_sub_add_left, Nat.sub_mul]
      rw [hdifferenceEq] at hqDifference
      rcases hq.dvd_mul.mp hqDifference with hqIndex | hqModulus
      · by_contra hne
        have hpositive : 0 < right - left := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)
        have hqLe : q ≤ right - left := Nat.le_of_dvd hpositive hqIndex
        omega
      · have hqLe : q ≤ H + 1 := by
          exact hq.dvd_primorial_iff.mp
            (by simpa [uniformCoprimeModulus] using hqModulus)
        omega
    · have hcandidatesLe :
          uniformCoprimeCandidate H lower right ≤
            uniformCoprimeCandidate H lower left := by
        simp only [uniformCoprimeCandidate]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _
      have hqDifference :
          q ∣ uniformCoprimeCandidate H lower left -
            uniformCoprimeCandidate H lower right :=
        Nat.dvd_sub hleftData.2 hrightData.2
      have hdifferenceEq :
          uniformCoprimeCandidate H lower left -
              uniformCoprimeCandidate H lower right =
            (left - right) * uniformCoprimeModulus H := by
        simp only [uniformCoprimeCandidate]
        rw [Nat.add_sub_add_left, Nat.sub_mul]
      rw [hdifferenceEq] at hqDifference
      rcases hq.dvd_mul.mp hqDifference with hqIndex | hqModulus
      · by_contra hne
        have hpositive : 0 < left - right :=
          Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
        have hqLe : q ≤ left - right := Nat.le_of_dvd hpositive hqIndex
        omega
      · have hqLe : q ≤ H + 1 := by
          exact hq.dvd_primorial_iff.mp
            (by simpa [uniformCoprimeModulus] using hqModulus)
        omega

def uniformBadCandidateIndices
    (H lower : Nat) (Q : Finset Nat) : Finset Nat :=
  (Finset.range (H + 1)).filter fun index ↦
    ∃ q ∈ Q, q ∣ uniformCoprimeCandidate H lower index

theorem uniformBadCandidateIndices_eq_biUnion
    (H lower : Nat) (Q : Finset Nat) :
    uniformBadCandidateIndices H lower Q =
      Q.biUnion (uniformKilledIndices H lower) := by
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

theorem uniformBadCandidateIndices_card_le
    {H lower : Nat} {Q : Finset Nat}
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    (uniformBadCandidateIndices H lower Q).card ≤ Q.card := by
  rw [uniformBadCandidateIndices_eq_biUnion]
  calc
    (Q.biUnion (uniformKilledIndices H lower)).card
        ≤ ∑ q ∈ Q, (uniformKilledIndices H lower q).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, 1 := by
      exact Finset.sum_le_sum fun q hq ↦
        uniformKilledIndices_card_le_one (hprime q hq)
    _ = Q.card := by simp

theorem exists_uniformCoprimeCandidate
    {H lower : Nat} {Q : Finset Nat}
    (hcard : Q.card ≤ H)
    (hprime : ∀ q ∈ Q, Nat.Prime q) :
    ∃ candidate,
      lower < candidate ∧
      candidate ≤ lower + (H + 2) * uniformCoprimeModulus H ∧
      ∀ q ∈ Q, ¬ q ∣ candidate := by
  have hbadCard : (uniformBadCandidateIndices H lower Q).card ≤ H :=
    (uniformBadCandidateIndices_card_le hprime).trans hcard
  have hbadLt :
      (uniformBadCandidateIndices H lower Q).card <
        (Finset.range (H + 1)).card := by
    simpa using Nat.lt_of_le_of_lt hbadCard (Nat.lt_succ_self H)
  obtain ⟨index, hindexRange, hindexGood⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hbadLt
  have hindex : index ≤ H := by
    have := Finset.mem_range.mp hindexRange
    omega
  refine ⟨uniformCoprimeCandidate H lower index,
    uniformCoprimeCandidate_gt H lower index,
    uniformCoprimeCandidate_le hindex, ?_⟩
  intro q hq hqDvd
  apply hindexGood
  rw [uniformBadCandidateIndices, Finset.mem_filter]
  exact ⟨hindexRange, q, hq, hqDvd⟩

noncomputable def firstPrimePool (H : Nat) : Finset Nat :=
  (Finset.range (H + 1)).image (Nat.nth Nat.Prime)

theorem nthPrime_injective : Function.Injective (Nat.nth Nat.Prime) := by
  intro left right heq
  have hcount := congrArg Nat.primeCounting' heq
  simpa using hcount

theorem firstPrimePool_card (H : Nat) :
    (firstPrimePool H).card = H + 1 := by
  rw [firstPrimePool, Finset.card_image_of_injective _ nthPrime_injective]
  simp

theorem exists_missing_bounded_prime
    {H : Nat} {Q : Finset Nat} (hcard : Q.card ≤ H) :
    ∃ r,
      Nat.Prime r ∧ r ∉ Q ∧ r ≤ Nat.nth Nat.Prime H := by
  have hpoolCard : Q.card < (firstPrimePool H).card := by
    rw [firstPrimePool_card]
    omega
  obtain ⟨r, hrPool, hrQ⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hpoolCard
  obtain ⟨index, hindexRange, hindexEq⟩ :=
    Finset.mem_image.mp hrPool
  have hindex : index ≤ H := by
    have := Finset.mem_range.mp hindexRange
    omega
  refine ⟨r, ?_, hrQ, ?_⟩
  · rw [← hindexEq]
    exact Nat.prime_nth_prime index
  · rw [← hindexEq]
    exact (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hindex

noncomputable def uniformCompositeSurvivorGap (H : Nat) : Nat :=
  (Nat.nth Nat.Prime H) * (H + 2) * uniformCoprimeModulus H

theorem uniformCompositeSurvivorGap_mono {H K : Nat} (hHK : H ≤ K) :
    uniformCompositeSurvivorGap H ≤ uniformCompositeSurvivorGap K := by
  have hnth : Nat.nth Nat.Prime H ≤ Nat.nth Nat.Prime K :=
    (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hHK
  have hadd : H + 2 ≤ K + 2 := Nat.add_le_add_right hHK 2
  have hmodulus := uniformCoprimeModulus_mono hHK
  simp only [uniformCompositeSurvivorGap]
  exact Nat.mul_le_mul (Nat.mul_le_mul hnth hadd) hmodulus

theorem exists_uniformCompositeSurvivor
    {H lower : Nat} {Q : Finset Nat}
    (hcard : Q.card ≤ H)
    (hprime : ∀ q ∈ Q, Nat.Prime q)
    (hlower : Nat.nth Nat.Prime H ≤ lower) :
    ∃ survivor,
      lower < survivor ∧
      survivor ≤ lower + uniformCompositeSurvivorGap H ∧
      Composite survivor ∧
      ∀ q ∈ Q, ¬ q ∣ survivor := by
  obtain ⟨r, hrPrime, hrQ, hrBound⟩ :=
    exists_missing_bounded_prime hcard
  have hrPos : 0 < r := hrPrime.pos
  obtain ⟨t, htLower, htUpper, htCoprime⟩ :=
    exists_uniformCoprimeCandidate (H := H) (lower := lower / r)
      hcard hprime
  have hlowerDiv : 1 ≤ lower / r := by
    have hrLeLower : r ≤ lower := hrBound.trans hlower
    exact Nat.one_le_div_iff hrPos |>.2 hrLeLower
  have htOne : 1 < t := hlowerDiv.trans_lt htLower
  refine ⟨r * t, ?_, ?_, ?_, ?_⟩
  · have hquotient : lower < r * (lower / r + 1) := by
      have hmod : lower % r < r := Nat.mod_lt lower hrPos
      have hdecompose : lower % r + r * (lower / r) = lower :=
        Nat.mod_add_div lower r
      rw [Nat.mul_add]
      omega
    exact hquotient.trans_le (Nat.mul_le_mul_left r (by omega))
  · have htUpperMul := Nat.mul_le_mul_left r htUpper
    have hfloor : r * (lower / r) ≤ lower := Nat.mul_div_le lower r
    have hgap :
        r * ((H + 2) * uniformCoprimeModulus H) ≤
          uniformCompositeSurvivorGap H := by
      rw [uniformCompositeSurvivorGap]
      simpa [Nat.mul_assoc] using
        (Nat.mul_le_mul_right ((H + 2) * uniformCoprimeModulus H) hrBound)
    calc
      r * t ≤ r *
          (lower / r + (H + 2) * uniformCoprimeModulus H) := htUpperMul
      _ = r * (lower / r) +
          r * ((H + 2) * uniformCoprimeModulus H) := by rw [Nat.mul_add]
      _ ≤ lower + uniformCompositeSurvivorGap H :=
        Nat.add_le_add hfloor hgap
  · exact ⟨r, t, hrPrime.one_lt, htOne, rfl⟩
  · intro q hq hqProduct
    rcases (hprime q hq).dvd_mul.mp hqProduct with hqr | hqt
    · have hqEq : q = r :=
        (Nat.prime_dvd_prime_iff_eq (hprime q hq) hrPrime).mp hqr
      exact hrQ (hqEq ▸ hq)
    · exact htCoprime q hq hqt

end Erdos1212Kernel
end
