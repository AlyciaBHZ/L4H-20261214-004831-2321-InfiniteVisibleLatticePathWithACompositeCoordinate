import Erdos1212Kernel.Part024
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/- Erdos1212Kernel.IwaniecStoppedWordProduct -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecCubicStoppedWord_ne_nil {offset : Nat} {level : Real} {word : List Nat}
    (hstop : iwaniecCubicStoppedWord offset level word) : word ≠ [] := by
  intro h
  subst word
  exact (iwaniecCubicStoppedWord_nil offset level) hstop

theorem iwaniecStoppedWordWeight_eq_last {offset : Nat} {level : Real} {word : List Nat}
    (hstop : iwaniecCubicStoppedWord offset level word) :
    iwaniecStoppedWordWeight offset level word =
      iwaniecPaperR (word.getLast (iwaniecCubicStoppedWord_ne_nil hstop) : Real) / (word.prod : Real) := by
  induction word generalizing offset level with
  | nil => exact ((iwaniecCubicStoppedWord_nil offset level) hstop).elim
  | cons p tail ih =>
      cases tail with
      | nil =>
          have hc := (iwaniecCubicStoppedWord_singleton offset level p).mp hstop
          simp only [iwaniecStoppedWordWeight, if_neg hc, if_true, List.getLast_singleton,
            List.prod_cons, List.prod_nil, Nat.mul_one]
          ring
      | cons q rest =>
          have hc := (iwaniecCubicStoppedWord_cons_cons offset level p q rest).mp hstop
          rw [iwaniecStoppedWordWeight, if_pos hc.1, ih hc.2]
          simp only [List.getLast_cons_cons, List.prod_cons, Nat.cast_mul]
          ring

/-- The full stopped product, not just an admissible prefix. The
two source parities are proved together through their literal quotient. -/
theorem iwaniecCubicStoppedWord_product_bounds (word : List Nat)
    (hpos : ∀ p ∈ word, 0 < p) (horder : word.Pairwise (fun p q => q ≤ p))
    (level : Real) (hy : 1 < level) :
    (iwaniecCubicStoppedWord 0 level word → (∀ p ∈ word, (p : Real) ^ 2 < level) → (word.prod : Real) < level) ∧
    (iwaniecCubicStoppedWord 1 level word → (∀ p ∈ word, (p : Real) ^ 3 < level) → (word.prod : Real) < level) := by
  induction word generalizing level with
  | nil => simp
  | cons p tail ih =>
      have hp : 0 < p := hpos p (by simp)
      have hp0 : (0 : Real) < p := by exact_mod_cast hp
      have hp1 : (1 : Real) ≤ p := by exact_mod_cast hp
      have htpos : ∀ q ∈ tail, 0 < q := fun q hq => hpos q (by simp [hq])
      have htorder := (List.pairwise_cons.mp horder).2
      have hhead := (List.pairwise_cons.mp horder).1
      constructor
      · intro hstop hsquare
        cases tail with
        | nil =>
            have hc := (iwaniecCubicStoppedWord_singleton 0 level p).mp hstop
            exact (hc (Or.inl ⟨0, rfl⟩)).elim
        | cons q rest =>
            have hchild := ((iwaniecCubicStoppedWord_cons_cons 0 level p q rest).mp hstop).2
            have hpSq := hsquare p (by simp)
            have hpLeSq : (p : Real) ≤ (p : Real) ^ 2 := by nlinarith
            have hychild : 1 < level / p := (one_lt_div hp0).mpr (hpLeSq.trans_lt hpSq)
            cases rest with
            | nil =>
                have hqp : (q : Real) ≤ p := by exact_mod_cast hhead q (by simp)
                have hmul := mul_le_mul_of_nonneg_left hqp hp0.le
                simp only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.cast_mul]
                nlinarith only [hmul, hpSq]
            | cons r rest =>
                have hc := (iwaniecCubicStoppedWord_cons_cons 1 (level / p) q r rest).mp hchild
                have hqcube : (q : Real) ^ 3 < level / p := by simpa using hc.1
                have htailCube : ∀ a ∈ q :: r :: rest, (a : Real) ^ 3 < level / p := by
                  intro a ha
                  have haq : a ≤ q := by
                    rcases List.mem_cons.mp ha with rfl | ha
                    · exact le_rfl
                    · exact (List.pairwise_cons.mp htorder).1 a ha
                  exact (pow_le_pow_left₀ (Nat.cast_nonneg a : (0 : Real) ≤ a) (by exact_mod_cast haq) 3).trans_lt hqcube
                have hprod := (ih htpos htorder (level / p) hychild).2 hchild htailCube
                have hmul := (lt_div_iff₀ hp0).mp hprod
                simpa only [List.prod_cons, Nat.cast_mul, mul_comm] using hmul
      · intro hstop hcubes
        cases tail with
        | nil =>
            have hc := (iwaniecCubicStoppedWord_singleton 1 level p).mp hstop
            exact (hc (Or.inr (hcubes p (by simp)))).elim
        | cons q rest =>
            have hc := (iwaniecCubicStoppedWord_cons_cons 1 level p q rest).mp hstop
            have hpCube := hcubes p (by simp)
            have hpSqCube : (p : Real) ^ 2 ≤ (p : Real) ^ 3 := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg (p : Real))]
            have hpLeSq : (p : Real) ≤ (p : Real) ^ 2 := by nlinarith
            have hychild : 1 < level / p := (one_lt_div hp0).mpr (hpLeSq.trans_lt (hpSqCube.trans_lt hpCube))
            have hpChild : (p : Real) ^ 2 < level / p := by
              apply (lt_div_iff₀ hp0).mpr
              nlinarith only [hpCube]
            have htailSq : ∀ a ∈ q :: rest, (a : Real) ^ 2 < level / p := by
              intro a ha
              have hap : (a : Real) ≤ p := by exact_mod_cast hhead a ha
              exact (pow_le_pow_left₀ (Nat.cast_nonneg a : (0 : Real) ≤ a) hap 2).trans_lt hpChild
            have hchild : iwaniecCubicStoppedWord 0 (level / p) (q :: rest) :=
              (iwaniecCubicStoppedWord_add_two 0 (level / p) (q :: rest)).mp hc.2
            have hprod := (ih htpos htorder (level / p) hychild).1 hchild htailSq
            have hmul := (lt_div_iff₀ hp0).mp hprod
            simpa only [List.prod_cons, Nat.cast_mul, mul_comm] using hmul

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedWordMass -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecStoppedWordMass (offset : Nat) (level : Real) (factors : List Nat) (k : Nat) : Real :=
  ((factors.sublistsLen k).map (iwaniecStoppedWordWeight offset level)).sum

@[simp] theorem iwaniecStoppedWordMass_zero (offset : Nat) (level : Real) (factors : List Nat) :
    iwaniecStoppedWordMass offset level factors 0 = 0 := by simp [iwaniecStoppedWordMass]

theorem iwaniecStoppedWordMass_succ_cons (offset : Nat) (level : Real) (p : Nat) (factors : List Nat) (k : Nat) :
    iwaniecStoppedWordMass offset level (p :: factors) (k + 1) =
      iwaniecStoppedWordMass offset level factors (k + 1) +
        if Even offset ∨ (p : Real) ^ 3 < level then
          (p : Real)⁻¹ * iwaniecStoppedWordMass (offset + 1) (level / p) factors k
        else if k = 0 then (p : Real)⁻¹ * iwaniecPaperR (p : Real) else 0 := by
  unfold iwaniecStoppedWordMass
  rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append]
  apply congrArg (fun x : Real => ((factors.sublistsLen (k + 1)).map (iwaniecStoppedWordWeight offset level)).sum + x)
  rw [List.map_map]
  by_cases hc : Even offset ∨ (p : Real) ^ 3 < level
  · simp only [Function.comp_def, iwaniecStoppedWordWeight, if_pos hc, List.sum_map_mul_left_real]
  · rw [if_neg hc]
    by_cases hk : k = 0
    · subst k
      simp [iwaniecStoppedWordWeight, hc]
    · rw [if_neg hk]
      apply List.sum_eq_zero
      intro value hv
      obtain ⟨word, hword, rfl⟩ := List.mem_map.mp hv
      have hne : word ≠ [] := by
        intro hz
        have hlen := List.length_of_sublistsLen hword
        rw [hz, List.length_nil] at hlen
        exact hk hlen.symm
      change iwaniecStoppedWordWeight offset level (p :: word) = 0
      rw [iwaniecStoppedWordWeight, if_neg hc, if_neg hne]

theorem iwaniecStoppedWordMass_first_factor (offset : Nat) (level : Real) (factors : List Nat) (k : Nat) :
    iwaniecStoppedWordMass offset level factors (k + 1) =
      ∑ i : Fin factors.length,
        if Even offset ∨ (factors[i] : Real) ^ 3 < level then
          (factors[i] : Real)⁻¹ * iwaniecStoppedWordMass (offset + 1) (level / factors[i])
            (factors.drop (i.val + 1)) k
        else if k = 0 then (factors[i] : Real)⁻¹ * iwaniecPaperR (factors[i] : Real) else 0 := by
  induction factors with
  | nil => simp [iwaniecStoppedWordMass]
  | cons p factors ih =>
      rw [iwaniecStoppedWordMass_succ_cons, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
        List.getElem_cons_zero, zero_add, List.drop_succ_cons, List.drop_zero,
        Fin.val_succ, List.getElem_cons_succ]
      exact add_comm _ _

theorem iwaniecStoppedWordMass_first_prime (offset : Nat) (level z : Real) (k : Nat) :
    iwaniecStoppedWordMass offset level (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) (k + 1) =
      ∑ p ∈ iwaniecStrictPrimePool z,
        if Even offset ∨ (p : Real) ^ 3 < level then
          (p : Real)⁻¹ * iwaniecStoppedWordMass (offset + 1) (level / p)
            (iwaniecDescendingFactors (iwaniecStrictPrimePool (p : Real))) k
        else if k = 0 then (p : Real)⁻¹ * iwaniecPaperR (p : Real) else 0 := by
  classical
  rw [iwaniecStoppedWordMass_first_factor]
  calc
    _ = ∑ i : Fin (iwaniecDescendingFactors (iwaniecStrictPrimePool z)).length,
        if Even offset ∨ ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real) ^ 3 < level then
          ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real)⁻¹ *
            iwaniecStoppedWordMass (offset + 1) (level / (iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i])
              (iwaniecDescendingFactors (iwaniecStrictPrimePool
                ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real))) k
        else if k = 0 then ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real)⁻¹ *
          iwaniecPaperR ((iwaniecDescendingFactors (iwaniecStrictPrimePool z))[i] : Real) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [iwaniecStrictPrimeSuffix z i]
    _ = _ := iwaniecSum_descendingFactors_real (iwaniecStrictPrimePool z)
      (fun p : Nat => if Even offset ∨ (p : Real) ^ 3 < level then
        (p : Real)⁻¹ * iwaniecStoppedWordMass (offset + 1) (level / p)
          (iwaniecDescendingFactors (iwaniecStrictPrimePool (p : Real))) k
       else if k = 0 then (p : Real)⁻¹ * iwaniecPaperR (p : Real) else 0)

/-- The original stopped layer is exactly the ordered tuple-weight sum. -/
theorem iwaniecPaperStoppedLayer_eq_wordMass (k offset : Nat) (level z : Real) :
    iwaniecPaperStoppedLayer offset level z k =
      iwaniecStoppedWordMass offset level (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) k := by
  induction k generalizing offset level z with
  | zero => simp
  | succ k ih =>
      rw [iwaniecPaperStoppedLayer_first_prime, iwaniecStoppedWordMass_first_prime]
      apply Finset.sum_congr rfl
      intro p hp
      rw [ih (offset + 1) (level / p) p]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedWordSupport -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


def iwaniecStoppedWordSupport (offset : Nat) (level z : Real) (rank : Nat) : Finset (List Nat) := by
  classical
  exact (iwaniecOrderedFactorSublists (iwaniecStrictPrimePool z)).filter
    (fun word => word.length ≤ rank ∧ iwaniecCubicStoppedWord offset level word)

theorem iwaniecStoppedWordMass_eq_finset_layer (offset : Nat) (level z : Real) (k : Nat) :
    iwaniecStoppedWordMass offset level (iwaniecDescendingFactors (iwaniecStrictPrimePool z)) k =
      ∑ word ∈ (iwaniecOrderedFactorSublists (iwaniecStrictPrimePool z)).filter (fun word => word.length = k),
        iwaniecStoppedWordWeight offset level word := by
  classical
  let factors := iwaniecDescendingFactors (iwaniecStrictPrimePool z)
  have hset : (iwaniecOrderedFactorSublists (iwaniecStrictPrimePool z)).filter (fun word => word.length = k) =
      (factors.sublistsLen k).toFinset := by
    ext word
    simp only [factors, Finset.mem_filter, mem_iwaniecOrderedFactorSublists, List.mem_toFinset, List.mem_sublistsLen]
  rw [hset]
  exact (List.sum_toFinset (iwaniecStoppedWordWeight offset level)
    (List.nodup_sublistsLen k (Finset.sort_nodup _ _))).symm

theorem iwaniecPaperStoppedPartial_eq_length_filtered_words (offset : Nat) (level z : Real) (rank : Nat) :
    iwaniecPaperStoppedPartial offset level z rank =
      ∑ word ∈ (iwaniecOrderedFactorSublists (iwaniecStrictPrimePool z)).filter (fun word => word.length ≤ rank),
        iwaniecStoppedWordWeight offset level word := by
  classical
  rw [iwaniecPaperStoppedPartial_eq_sum]
  simp_rw [iwaniecPaperStoppedLayer_eq_wordMass, iwaniecStoppedWordMass_eq_finset_layer]
  have hh := Finset.sum_fiberwise_eq_sum_filter
    (iwaniecOrderedFactorSublists (iwaniecStrictPrimePool z)) (Finset.range (rank + 1))
    List.length (iwaniecStoppedWordWeight offset level)
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using hh

/-- Exact tuple expansion; removing a non-stopped tuple uses its proved
zero weight, not a change in the counted carrier. -/
theorem iwaniecPaperStoppedPartial_eq_word_support (offset : Nat) (level z : Real) (rank : Nat) :
    iwaniecPaperStoppedPartial offset level z rank =
      ∑ word ∈ iwaniecStoppedWordSupport offset level z rank, iwaniecStoppedWordWeight offset level word := by
  classical
  rw [iwaniecPaperStoppedPartial_eq_length_filtered_words]
  symm
  apply Finset.sum_subset
  · intro word hw
    obtain ⟨hmem, hlen, hstop⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hmem, hlen⟩
  · intro word hw hn
    have hnot : ¬iwaniecCubicStoppedWord offset level word := by
      intro hstop
      exact hn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2, hstop⟩)
    exact iwaniecStoppedWordWeight_zero_of_not_stopped offset level word hnot

theorem iwaniecOrderedPrimeSublists_prod_injOn (z : Real) :
    Set.InjOn List.prod (iwaniecOrderedFactorSublists (iwaniecStrictPrimePool z) : Set (List Nat)) := by
  classical
  intro xs hxs ys hys hprod
  have hxsub := mem_iwaniecOrderedFactorSublists.mp hxs
  have hysub := mem_iwaniecOrderedFactorSublists.mp hys
  have hxn : xs.Nodup := (Finset.sort_nodup (iwaniecStrictPrimePool z) (fun a b : Nat => b ≤ a)).sublist hxsub
  have hyn : ys.Nodup := (Finset.sort_nodup (iwaniecStrictPrimePool z) (fun a b : Nat => b ≤ a)).sublist hysub
  have hxp : ∀ p ∈ xs.toFinset, p.Prime := by
    intro p hp
    have hpList : p ∈ xs := List.mem_toFinset.mp hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by
      simpa only [iwaniecDescendingFactors, Finset.mem_sort] using hxsub.subset hpList
    exact (mem_iwaniecStrictPrimePool.mp hpPool).1
  have hyp : ∀ p ∈ ys.toFinset, p.Prime := by
    intro p hp
    have hpList : p ∈ ys := List.mem_toFinset.mp hp
    have hpPool : p ∈ iwaniecStrictPrimePool z := by
      simpa only [iwaniecDescendingFactors, Finset.mem_sort] using hysub.subset hpList
    exact (mem_iwaniecStrictPrimePool.mp hpPool).1
  have hprodX : xs.toFinset.prod id = xs.prod := by simpa using List.prod_toFinset id hxn
  have hprodY : ys.toFinset.prod id = ys.prod := by simpa using List.prod_toFinset id hyn
  have hset : xs.toFinset = ys.toFinset := by
    calc
      _ = (xs.toFinset.prod id).primeFactors := by simpa using (Nat.primeFactors_prod hxp).symm
      _ = (ys.toFinset.prod id).primeFactors := by rw [hprodX, hprodY, hprod]
      _ = _ := by simpa using Nat.primeFactors_prod hyp
  rw [← iwaniecDescendingFactors_toFinset_of_orderedSublist hxsub,
    ← iwaniecDescendingFactors_toFinset_of_orderedSublist hysub, hset]


theorem iwaniecStoppedWordSupport_prod_injOn (offset : Nat) (level z : Real) (rank : Nat) :
    Set.InjOn List.prod (iwaniecStoppedWordSupport offset level z rank : Set (List Nat)) := by
  classical
  apply (iwaniecOrderedPrimeSublists_prod_injOn z).mono
  intro word hw
  exact (Finset.mem_filter.mp hw).1

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecStoppedWordHarmonic -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecStoppedWordSupport_data {offset rank : Nat} {level z : Real} {word : List Nat}
    (hw : word ∈ iwaniecStoppedWordSupport offset level z rank) :
    (∀ p ∈ word, p.Prime ∧ (p : Real) < z) ∧ word.Pairwise (fun p q => q ≤ p) ∧
      iwaniecCubicStoppedWord offset level word := by
  classical
  obtain ⟨hmem, hlen, hstop⟩ := Finset.mem_filter.mp hw
  have hsub := mem_iwaniecOrderedFactorSublists.mp hmem
  refine ⟨?_, (Finset.pairwise_sort _ _).sublist hsub, hstop⟩
  intro p hp
  have hpPool : p ∈ iwaniecStrictPrimePool z := by
    simpa only [iwaniecDescendingFactors, Finset.mem_sort] using hsub.subset hp
  exact mem_iwaniecStrictPrimePool.mp hpPool

theorem iwaniecStoppedWordSupport_prod_gt_one {offset rank : Nat} {level z : Real} {word : List Nat}
    (hw : word ∈ iwaniecStoppedWordSupport offset level z rank) : 1 < word.prod := by
  have hd := iwaniecStoppedWordSupport_data hw
  have hne := iwaniecCubicStoppedWord_ne_nil hd.2.2
  cases word with
  | nil => exact (hne rfl).elim
  | cons p tail =>
      have hp2 := (hd.1 p (by simp)).1.two_le
      have ht : 0 < tail.prod := List.prod_pos (fun q hq => (hd.1 q (by simp [hq])).1.pos)
      have hm := Nat.mul_le_mul_left p (show 1 ≤ tail.prod from ht)
      simp only [Nat.mul_one] at hm
      change 1 < p * tail.prod
      omega

/-- Exact weighted comparison with the source harmonic sum. The unit
integer is absent from the stopped support, making the comparison strict. -/
theorem iwaniecStoppedPartial_add_one_le_harmonic (offset rank : Nat) {level z : Real}
    (hy : 1 < level)
    (hprod : ∀ word ∈ iwaniecStoppedWordSupport offset level z rank, (word.prod : Real) < level) :
    iwaniecPaperStoppedPartial offset level z rank + 1 ≤ (harmonic (Nat.floor level) : Real) := by
  classical
  let S := iwaniecStoppedWordSupport offset level z rank
  let P := S.image List.prod
  have hnot : 1 ∉ P := by
    intro h
    obtain ⟨word, hw, hEq⟩ := Finset.mem_image.mp h
    have hgt := iwaniecStoppedWordSupport_prod_gt_one hw
    omega
  have hsub : insert 1 P ⊆ Finset.Icc 1 (Nat.floor level) := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa only [Nat.cast_one] using hy.le)⟩
    · obtain ⟨word, hw, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨(iwaniecStoppedWordSupport_prod_gt_one hw).le, Nat.le_floor (hprod word hw).le⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : Nat => (n : Real)⁻¹) hsub
    (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  simp only [Finset.sum_insert hnot, Nat.cast_one, inv_one] at hsum
  have himage : (∑ word ∈ S, (word.prod : Real)⁻¹) = ∑ n ∈ P, (n : Real)⁻¹ := by
    symm
    exact Finset.sum_image (fun a ha b hb hab => (iwaniecStoppedWordSupport_prod_injOn offset level z rank) ha hb hab)
  have hweight : iwaniecPaperStoppedPartial offset level z rank ≤ ∑ n ∈ P, (n : Real)⁻¹ := by
    rw [iwaniecPaperStoppedPartial_eq_word_support]
    calc
      _ ≤ ∑ word ∈ S, (word.prod : Real)⁻¹ := Finset.sum_le_sum (fun word hw => iwaniecStoppedWordWeight_le_inv_prod offset level word)
      _ = _ := himage
  have hH : (∑ n ∈ Finset.Icc 1 (Nat.floor level), (n : Real)⁻¹) = (harmonic (Nat.floor level) : Real) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [hH] at hsum
  linarith only [hsum, hweight]

theorem iwaniecStoppedPartial_lt_harmonic (offset rank : Nat) {level z : Real}
    (hy : 1 < level)
    (hprod : ∀ word ∈ iwaniecStoppedWordSupport offset level z rank, (word.prod : Real) < level) :
    iwaniecPaperStoppedPartial offset level z rank < (harmonic (Nat.floor level) : Real) := by
  have hh := iwaniecStoppedPartial_add_one_le_harmonic offset rank hy hprod
  linarith

theorem iwaniecStoppedPartial_lt_one_add_log (offset rank : Nat) {level z : Real}
    (hy : 1 < level)
    (hprod : ∀ word ∈ iwaniecStoppedWordSupport offset level z rank, (word.prod : Real) < level) :
    iwaniecPaperStoppedPartial offset level z rank < 1 + Real.log level :=
  (iwaniecStoppedPartial_lt_harmonic offset rank hy hprod).trans_le (harmonic_floor_le_one_add_log level hy.le)

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryConstruction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- `sigma=1` gives the paper's auxiliary W initial values; `sigma=-1`
gives its auxiliary M initial values. -/
def iwaniecAuxInitial (sigma s : Real) : Real :=
  (1 - sigma) + (s - 1)⁻¹ - Real.log (s - 1)

def iwaniecAuxBase (sigma s : Real) : Real :=
  iwaniecAuxInitial sigma (min s 3)

def iwaniecAuxDelayKernel (s : Real) : Real := s / (s - 1) ^ 2

/-- Method-of-steps construction of the literal delay equation.  Each
iteration propagates the original data only one unit farther. -/
def iwaniecAuxApprox (sigma : Real) : Nat → Real → Real
  | 0 => iwaniecAuxBase sigma
  | n + 1 => fun s => iwaniecAuxBase sigma s +
      sigma * ∫ t in (3 : Real)..(max 3 s),
        iwaniecAuxDelayKernel t * iwaniecAuxApprox sigma n (t - 1)

theorem iwaniecAuxApprox_stable_succ
    (sigma : Real) (n : Nat) {s : Real} (hs : s ≤ (n : Real) + 3) :
    iwaniecAuxApprox sigma (n + 1) s = iwaniecAuxApprox sigma n s := by
  induction n generalizing s with
  | zero => simp [iwaniecAuxApprox, max_eq_left (by simpa using hs)]
  | succ n ih =>
      change iwaniecAuxBase sigma s + sigma *
        (∫ t in (3 : Real)..(max 3 s),
          iwaniecAuxDelayKernel t * iwaniecAuxApprox sigma (n + 1) (t - 1)) =
        iwaniecAuxBase sigma s + sigma *
        (∫ t in (3 : Real)..(max 3 s),
          iwaniecAuxDelayKernel t * iwaniecAuxApprox sigma n (t - 1))
      apply congrArg (fun u : Real => iwaniecAuxBase sigma s + sigma * u)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (3 : Real) s)] at ht
      have hupper : max 3 s ≤ (n : Real) + 4 := by
        apply max_le
        · have hn : (0 : Real) ≤ n := by positivity
          linarith
        · push_cast at hs
          linarith
      dsimp only
      rw [ih (s := t - 1) (by have := ht.2.trans hupper; linarith)]

theorem iwaniecAuxApprox_stable
    (sigma : Real) {m n : Nat} (hmn : m ≤ n) {s : Real} (hs : s ≤ (m : Real) + 3) :
    iwaniecAuxApprox sigma n s = iwaniecAuxApprox sigma m s := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [iwaniecAuxApprox_stable_succ sigma n (by
        have hcast : (m : Real) ≤ n := by exact_mod_cast hmn
        linarith), ih]

/-- A total function whose restriction to the paper's domain `[2,infinity)`
will satisfy its displayed initial data and delay differential equation. -/
def iwaniecAuxFunction (sigma s : Real) : Real :=
  iwaniecAuxApprox sigma ⌈s⌉₊ s

theorem iwaniecAuxFunction_eq_approx
    (sigma : Real) (n : Nat) {s : Real} (hs : s ≤ (n : Real) + 3) :
    iwaniecAuxFunction sigma s = iwaniecAuxApprox sigma n s := by
  unfold iwaniecAuxFunction
  rcases le_total n ⌈s⌉₊ with hle | hge
  · exact iwaniecAuxApprox_stable sigma hle hs
  · symm
    apply iwaniecAuxApprox_stable sigma hge
    have hceil := Nat.le_ceil s
    linarith

theorem iwaniecAuxFunction_initial
    (sigma : Real) {s : Real} (hs : s ≤ 3) :
    iwaniecAuxFunction sigma s = iwaniecAuxInitial sigma s := by
  rw [iwaniecAuxFunction_eq_approx sigma 0 (by simpa using hs)]
  simp [iwaniecAuxApprox, iwaniecAuxBase, min_eq_left hs]

theorem iwaniecAuxFunction_eventuallyEq_approx
    (sigma : Real) (n : Nat) {s : Real} (hs : s < (n : Real) + 3) :
    iwaniecAuxFunction sigma =ᶠ[nhds s] iwaniecAuxApprox sigma n := by
  filter_upwards [Iio_mem_nhds hs] with t ht
  exact iwaniecAuxFunction_eq_approx sigma n ht.le

def iwaniecAuxW : Real → Real := iwaniecAuxFunction 1

def iwaniecAuxM : Real → Real := iwaniecAuxFunction (-1)

theorem iwaniecAuxW_initial {s : Real} (hs : s ≤ 3) :
    iwaniecAuxW s = 1 / (s - 1) - Real.log (s - 1) := by
  unfold iwaniecAuxW
  rw [iwaniecAuxFunction_initial 1 hs]
  simp [iwaniecAuxInitial, one_div]

theorem iwaniecAuxM_initial {s : Real} (hs : s ≤ 3) :
    iwaniecAuxM s = 2 + 1 / (s - 1) - Real.log (s - 1) := by
  unfold iwaniecAuxM
  rw [iwaniecAuxFunction_initial (-1) hs]
  norm_num [iwaniecAuxInitial, one_div]

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryRegularity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxInitial_continuousAt
    (sigma : Real) {s : Real} (hs : 1 < s) :
    ContinuousAt (iwaniecAuxInitial sigma) s := by
  have hshift : ContinuousAt (fun t : Real => t - 1) s :=
    continuousAt_id.sub continuousAt_const
  have hne : s - 1 ≠ 0 := by linarith
  exact (continuousAt_const.add (hshift.inv₀ hne)).sub (hshift.log hne)

theorem iwaniecAuxBase_continuousAt
    (sigma : Real) {s : Real} (hs : 1 < s) :
    ContinuousAt (iwaniecAuxBase sigma) s := by
  have hmin : 1 < min s (3 : Real) := lt_min hs (by norm_num)
  exact (iwaniecAuxInitial_continuousAt sigma hmin).comp (f := fun u : Real => min u 3)
    (continuousAt_id.min continuousAt_const)

theorem iwaniecAuxDelayKernel_continuousAt
    {s : Real} (hs : 1 < s) :
    ContinuousAt iwaniecAuxDelayKernel s := by
  unfold iwaniecAuxDelayKernel
  exact continuousAt_id.div ((continuousAt_id.sub continuousAt_const).pow 2)
    (pow_ne_zero 2 (by linarith : s - 1 ≠ 0))

def iwaniecAuxIntegrand (sigma : Real) (n : Nat) (t : Real) : Real :=
  iwaniecAuxDelayKernel t * iwaniecAuxApprox sigma n (t - 1)

theorem iwaniecAuxIntegrand_continuousOn_of_approx
    (sigma : Real) (n : Nat)
    (happrox : ContinuousOn (iwaniecAuxApprox sigma n) (Set.Ioi (1 : Real))) :
    ContinuousOn (iwaniecAuxIntegrand sigma n) (Set.Ioi (2 : Real)) := by
  intro t ht
  have htTwo : 2 < t := ht
  have hshift : ContinuousAt (fun s : Real => s - 1) t :=
    continuousAt_id.sub continuousAt_const
  have harg : 1 < t - 1 := by linarith
  have hvalue := (happrox.continuousAt (Ioi_mem_nhds harg)).comp
    (f := fun s : Real => s - 1) hshift
  exact ((iwaniecAuxDelayKernel_continuousAt (s := t) (by linarith)).mul hvalue).continuousWithinAt

theorem iwaniecAuxIntegrand_intervalIntegrable_of_approx
    (sigma : Real) (n : Nat)
    (happrox : ContinuousOn (iwaniecAuxApprox sigma n) (Set.Ioi (1 : Real)))
    {a b : Real} (ha : 2 < a) (hb : 2 < b) :
    IntervalIntegrable (iwaniecAuxIntegrand sigma n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (iwaniecAuxIntegrand_continuousOn_of_approx sigma n happrox).mono
  intro t ht
  exact lt_of_lt_of_le (lt_min ha hb) ht.1

theorem iwaniecAuxPrimitive_hasDerivAt_of_approx
    (sigma : Real) (n : Nat)
    (happrox : ContinuousOn (iwaniecAuxApprox sigma n) (Set.Ioi (1 : Real)))
    {s : Real} (hs : 2 < s) :
    HasDerivAt (fun u : Real => ∫ t in (3 : Real)..u, iwaniecAuxIntegrand sigma n t)
      (iwaniecAuxIntegrand sigma n s) s := by
  have hcont := iwaniecAuxIntegrand_continuousOn_of_approx sigma n happrox
  exact intervalIntegral.integral_hasDerivAt_right
    (iwaniecAuxIntegrand_intervalIntegrable_of_approx sigma n happrox (by norm_num) hs)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hcont.continuousAt (Ioi_mem_nhds hs))

theorem iwaniecAuxApprox_continuousOn (sigma : Real) (n : Nat) :
    ContinuousOn (iwaniecAuxApprox sigma n) (Set.Ioi (1 : Real)) := by
  induction n with
  | zero =>
      intro s hs
      exact (iwaniecAuxBase_continuousAt sigma hs).continuousWithinAt
  | succ n ih =>
      intro s hs
      have hsOne : 1 < s := hs
      have hv : 2 < max (3 : Real) s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hprim := (iwaniecAuxPrimitive_hasDerivAt_of_approx sigma n ih hv).continuousAt
      have hmax : ContinuousAt (fun u : Real => max 3 u) s :=
        continuousAt_const.max continuousAt_id
      have hint := hprim.comp hmax
      have hsum := (iwaniecAuxBase_continuousAt sigma hsOne).add
        ((show ContinuousAt (fun _u : Real => sigma) s from continuousAt_const).mul hint)
      exact hsum.continuousWithinAt

theorem iwaniecAuxApprox_succ_hasDerivAt
    (sigma : Real) (n : Nat) {s : Real} (hs : 3 < s) :
    HasDerivAt (iwaniecAuxApprox sigma (n + 1))
      (sigma * iwaniecAuxIntegrand sigma n s) s := by
  have hprim := iwaniecAuxPrimitive_hasDerivAt_of_approx sigma n
    (iwaniecAuxApprox_continuousOn sigma n) (by linarith : 2 < s)
  let model := fun u : Real => iwaniecAuxInitial sigma 3 +
    sigma * ∫ t in (3 : Real)..u, iwaniecAuxIntegrand sigma n t
  have hmodel : HasDerivAt model (sigma * iwaniecAuxIntegrand sigma n s) s := by
    simpa only [model, zero_add] using!
      (hasDerivAt_const s (iwaniecAuxInitial sigma 3)).add (hprim.const_mul sigma)
  have heq : iwaniecAuxApprox sigma (n + 1) =ᶠ[nhds s] model := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    change (3 : Real) < u at hu
    simp only [iwaniecAuxApprox, iwaniecAuxBase, model,
      min_eq_right hu.le, max_eq_right hu.le, iwaniecAuxIntegrand]
  exact hmodel.congr_of_eventuallyEq heq

theorem iwaniecAuxFunction_continuousOn (sigma : Real) :
    ContinuousOn (iwaniecAuxFunction sigma) (Set.Ioi (1 : Real)) := by
  intro s hs
  have hceil := Nat.le_ceil s
  have heq := iwaniecAuxFunction_eventuallyEq_approx sigma ⌈s⌉₊ (by linarith)
  have hcont := (iwaniecAuxApprox_continuousOn sigma ⌈s⌉₊).continuousAt
    (Ioi_mem_nhds hs)
  exact (hcont.congr_of_eventuallyEq heq).continuousWithinAt

/-- Premise-free delay equation for the constructed function.  Local exact
stabilization removes the ceiling from both the derivative and its lag. -/
theorem iwaniecAuxFunction_hasDerivAt
    (sigma : Real) {s : Real} (hs : 3 < s) :
    HasDerivAt (iwaniecAuxFunction sigma)
      (sigma * iwaniecAuxDelayKernel s * iwaniecAuxFunction sigma (s - 1)) s := by
  let n := ⌈s⌉₊
  have hceil : s ≤ (n : Real) := Nat.le_ceil s
  have heq := iwaniecAuxFunction_eventuallyEq_approx sigma (n + 1) (by
    push_cast
    linarith)
  have hderiv := (iwaniecAuxApprox_succ_hasDerivAt sigma n hs).congr_of_eventuallyEq heq
  have hlag := iwaniecAuxFunction_eq_approx sigma n (s := s - 1) (by linarith)
  rw [hlag]
  simpa only [iwaniecAuxIntegrand, mul_assoc] using hderiv

theorem iwaniecAuxW_continuousOn : ContinuousOn iwaniecAuxW (Set.Ici (2 : Real)) := by
  apply (iwaniecAuxFunction_continuousOn 1).mono
  intro s hs
  have h : 2 ≤ s := hs
  change (1 : Real) < s
  linarith

theorem iwaniecAuxM_continuousOn : ContinuousOn iwaniecAuxM (Set.Ici (2 : Real)) := by
  apply (iwaniecAuxFunction_continuousOn (-1)).mono
  intro s hs
  have h : 2 ≤ s := hs
  change (1 : Real) < s
  linarith

theorem iwaniecAuxW_hasDerivAt {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecAuxW (s / (s - 1) ^ 2 * iwaniecAuxW (s - 1)) s := by
  simpa only [iwaniecAuxW, iwaniecAuxDelayKernel, one_mul] using
    iwaniecAuxFunction_hasDerivAt 1 hs

theorem iwaniecAuxM_hasDerivAt {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecAuxM (-s / (s - 1) ^ 2 * iwaniecAuxM (s - 1)) s := by
  have h := iwaniecAuxFunction_hasDerivAt (-1) hs
  simpa only [iwaniecAuxM, iwaniecAuxDelayKernel, neg_one_mul, neg_div] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryUniqueness -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The displayed differential definition implies its integral form using
only the paper's domain.  No derivative at the initial join `s=3` is assumed. -/
theorem iwaniecAuxiliary_integral_equation
    (sigma : Real) (f : Real → Real)
    (hcont : ContinuousOn f (Set.Ici (2 : Real)))
    (hinit : ∀ s ∈ Set.Icc (2 : Real) 3, f s = iwaniecAuxInitial sigma s)
    (hderiv : ∀ s : Real, 3 < s →
      HasDerivAt f (sigma * iwaniecAuxDelayKernel s * f (s - 1)) s)
    {s : Real} (hs : 2 ≤ s) :
    f s = iwaniecAuxBase sigma s +
      sigma * ∫ t in (3 : Real)..(max 3 s), iwaniecAuxDelayKernel t * f (t - 1) := by
  by_cases hsThree : s ≤ 3
  · rw [hinit s ⟨hs, hsThree⟩]
    simp [iwaniecAuxBase, min_eq_left hsThree, max_eq_left hsThree]
  · have hsHigh : 3 < s := lt_of_not_ge hsThree
    have hcontF : ContinuousOn f (Set.Icc (3 : Real) s) := by
      apply hcont.mono
      intro t ht
      have h := ht.1
      change (2 : Real) ≤ t
      linarith
    have hshift : ContinuousOn (fun t : Real => f (t - 1)) (Set.Icc (3 : Real) s) := by
      apply hcont.comp (continuousOn_id.sub continuousOn_const)
      intro t ht
      change (2 : Real) ≤ t - 1
      linarith [ht.1]
    have hkernel : ContinuousOn iwaniecAuxDelayKernel (Set.Icc (3 : Real) s) := by
      intro t ht
      exact (iwaniecAuxDelayKernel_continuousAt (by linarith [ht.1])).continuousWithinAt
    have hint : IntervalIntegrable
        (fun t => sigma * (iwaniecAuxDelayKernel t * f (t - 1))) volume 3 s := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hsHigh.le]
      exact continuousOn_const.mul (hkernel.mul hshift)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsHigh.le hcontF
      (f' := fun t => sigma * (iwaniecAuxDelayKernel t * f (t - 1)))
      (fun t ht => by simpa only [mul_assoc] using hderiv t ht.1) hint
    rw [intervalIntegral.integral_const_mul, hinit 3 (by norm_num)] at hFTC
    simp only [iwaniecAuxBase, min_eq_right hsHigh.le, max_eq_right hsHigh.le]
    linarith

/-- Uniqueness on the exact paper domain, so the method-of-steps object
cannot differ from the auxiliary function specified in the source. -/
theorem iwaniecAuxFunction_unique
    (sigma : Real) (f : Real → Real)
    (hcont : ContinuousOn f (Set.Ici (2 : Real)))
    (hinit : ∀ s ∈ Set.Icc (2 : Real) 3, f s = iwaniecAuxInitial sigma s)
    (hderiv : ∀ s : Real, 3 < s →
      HasDerivAt f (sigma * iwaniecAuxDelayKernel s * f (s - 1)) s) :
    Set.EqOn f (iwaniecAuxFunction sigma) (Set.Ici (2 : Real)) := by
  have hsteps : ∀ n : Nat, ∀ s ∈ Set.Icc (2 : Real) ((n : Real) + 3),
      f s = iwaniecAuxApprox sigma n s := by
    intro n
    induction n with
    | zero =>
        intro s hs
        have hsThree : s ≤ 3 := by simpa using hs.2
        rw [hinit s ⟨hs.1, hsThree⟩]
        simp [iwaniecAuxApprox, iwaniecAuxBase, min_eq_left hsThree]
    | succ n ih =>
        intro s hs
        rw [iwaniecAuxiliary_integral_equation sigma f hcont hinit hderiv hs.1]
        change iwaniecAuxBase sigma s + sigma *
          (∫ t in (3 : Real)..(max 3 s), iwaniecAuxDelayKernel t * f (t - 1)) =
          iwaniecAuxBase sigma s + sigma *
          (∫ t in (3 : Real)..(max 3 s),
            iwaniecAuxDelayKernel t * iwaniecAuxApprox sigma n (t - 1))
        apply congrArg (fun value : Real => iwaniecAuxBase sigma s + sigma * value)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (le_max_left (3 : Real) s)] at ht
        have hupper : max 3 s ≤ (n : Real) + 4 := by
          apply max_le
          · have hn : (0 : Real) ≤ n := by positivity
            linarith
          · have h := hs.2
            push_cast at h
            linarith
        have hlag : t - 1 ∈ Set.Icc (2 : Real) ((n : Real) + 3) := by
          constructor
          · linarith [ht.1]
          · have h := ht.2.trans hupper
            linarith
        dsimp only
        rw [ih (t - 1) hlag]
  intro s hs
  exact hsteps ⌈s⌉₊ s ⟨hs, by have := Nat.le_ceil s; linarith⟩

theorem iwaniecAuxFunction_integral_equation (sigma : Real) {s : Real} (hs : 2 ≤ s) :
    iwaniecAuxFunction sigma s = iwaniecAuxBase sigma s +
      sigma * ∫ t in (3 : Real)..(max 3 s),
        iwaniecAuxDelayKernel t * iwaniecAuxFunction sigma (t - 1) := by
  apply iwaniecAuxiliary_integral_equation sigma (iwaniecAuxFunction sigma)
  · apply (iwaniecAuxFunction_continuousOn sigma).mono
    intro t ht
    change (1 : Real) < t
    have h : 2 ≤ t := ht
    linarith
  · intro t ht
    exact iwaniecAuxFunction_initial sigma ht.2
  · exact fun t ht => iwaniecAuxFunction_hasDerivAt sigma ht
  · exact hs

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryWindowCalculus -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecPrimitiveTwo (f : Real → Real) (s : Real) : Real := ∫ x in (2 : Real)..s, f x

theorem iwaniecIntervalIntegrable_of_continuousOn_one
    (f : Real → Real) (hcont : ContinuousOn f (Set.Ioi (1 : Real)))
    {a b : Real} (ha : 1 < a) (hb : 1 < b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hcont.mono
  intro x hx
  exact lt_of_lt_of_le (lt_min ha hb) hx.1

theorem iwaniecPrimitiveTwo_hasDerivAt
    (f : Real → Real) (hcont : ContinuousOn f (Set.Ioi (1 : Real)))
    {s : Real} (hs : 1 < s) : HasDerivAt (iwaniecPrimitiveTwo f) (f s) s := by
  exact intervalIntegral.integral_hasDerivAt_right
    (iwaniecIntervalIntegrable_of_continuousOn_one f hcont (by norm_num) hs)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hcont.continuousAt (Ioi_mem_nhds hs))

def iwaniecPrimitiveWindow (f : Real → Real) (s : Real) : Real :=
  iwaniecPrimitiveTwo f s - iwaniecPrimitiveTwo f (s - 1)

theorem iwaniecPrimitiveWindow_eq_integral
    (f : Real → Real) (hcont : ContinuousOn f (Set.Ioi (1 : Real)))
    {s : Real} (hs : 2 < s) :
    iwaniecPrimitiveWindow f s = ∫ x in (s - 1)..s, f x := by
  exact intervalIntegral.integral_interval_sub_left
    (iwaniecIntervalIntegrable_of_continuousOn_one f hcont (by norm_num) (by linarith))
    (iwaniecIntervalIntegrable_of_continuousOn_one f hcont (by norm_num) (by linarith))

theorem iwaniecPrimitiveWindow_hasDerivAt
    (f : Real → Real) (hcont : ContinuousOn f (Set.Ioi (1 : Real)))
    {s : Real} (hs : 2 < s) :
    HasDerivAt (iwaniecPrimitiveWindow f) (f s - f (s - 1)) s := by
  have hright := iwaniecPrimitiveTwo_hasDerivAt f hcont (by linarith : 1 < s)
  have hleft := (iwaniecPrimitiveTwo_hasDerivAt f hcont
    (by linarith : 1 < s - 1)).comp s ((hasDerivAt_id s).sub_const 1)
  simpa only [mul_one] using! hright.sub hleft

def iwaniecAuxWWindowKernel (s : Real) : Real := iwaniecAuxW s / s ^ 2

def iwaniecAuxMWindowWeight (s : Real) : Real := 1 - 1 / (2 * s ^ 2)

def iwaniecAuxMWindowKernel (s : Real) : Real := iwaniecAuxMWindowWeight s * iwaniecAuxM s

def iwaniecAuxMCoefficient (s : Real) : Real := ((s - 1) ^ 2 - 1 / 2) / s

theorem iwaniecAuxMCoefficient_hasDerivAt {s : Real} (hs : s ≠ 0) :
    HasDerivAt iwaniecAuxMCoefficient (iwaniecAuxMWindowWeight s) s := by
  have hnum := (((hasDerivAt_id s).sub_const 1).pow 2).sub_const (1 / 2 : Real)
  have hraw := hnum.div (hasDerivAt_id s) hs
  refine hraw.congr_deriv ?_
  unfold iwaniecAuxMWindowWeight
  simp only [Pi.pow_apply, id_eq]
  field_simp [hs]
  ring

theorem iwaniecAuxWWindowKernel_continuousOn :
    ContinuousOn iwaniecAuxWWindowKernel (Set.Ioi (1 : Real)) := by
  apply (iwaniecAuxFunction_continuousOn 1).div (continuousOn_id.pow 2)
  intro s hs
  have hsOne : 1 < s := hs
  exact pow_ne_zero 2 (show s ≠ 0 by linarith)

theorem iwaniecAuxMWindowKernel_continuousOn :
    ContinuousOn iwaniecAuxMWindowKernel (Set.Ioi (1 : Real)) := by
  have hweight : ContinuousOn iwaniecAuxMWindowWeight (Set.Ioi (1 : Real)) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
    intro s hs
    have hsOne : 1 < s := hs
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (show s ≠ 0 by linarith))
  exact hweight.mul (iwaniecAuxFunction_continuousOn (-1))

def iwaniecAuxWConservation (s : Real) : Real :=
  iwaniecAuxW s / s + iwaniecPrimitiveWindow iwaniecAuxWWindowKernel s

def iwaniecAuxMConservation (s : Real) : Real :=
  iwaniecAuxMCoefficient s * iwaniecAuxM s -
    iwaniecPrimitiveWindow iwaniecAuxMWindowKernel s

theorem iwaniecAuxWConservation_hasDerivAt {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecAuxWConservation 0 s := by
  have hdiv := (iwaniecAuxW_hasDerivAt hs).div (hasDerivAt_id s)
    (by linarith : s ≠ 0)
  have hwindow := iwaniecPrimitiveWindow_hasDerivAt iwaniecAuxWWindowKernel
    iwaniecAuxWWindowKernel_continuousOn (by linarith : 2 < s)
  have hraw := hdiv.add hwindow
  refine hraw.congr_deriv ?_
  unfold iwaniecAuxWWindowKernel
  simp only [id_eq]
  field_simp [show s ≠ 0 by linarith, show s - 1 ≠ 0 by linarith]
  ring

theorem iwaniecAuxMConservation_hasDerivAt {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecAuxMConservation 0 s := by
  have hprod := (iwaniecAuxMCoefficient_hasDerivAt (by linarith : s ≠ 0)).mul
    (iwaniecAuxM_hasDerivAt hs)
  have hwindow := iwaniecPrimitiveWindow_hasDerivAt iwaniecAuxMWindowKernel
    iwaniecAuxMWindowKernel_continuousOn (by linarith : 2 < s)
  have hraw := hprod.sub hwindow
  refine hraw.congr_deriv ?_
  unfold iwaniecAuxMCoefficient iwaniecAuxMWindowKernel iwaniecAuxMWindowWeight
  field_simp [show s ≠ 0 by linarith, show s - 1 ≠ 0 by linarith]
  ring

theorem iwaniecAuxWConservation_continuousOn :
    ContinuousOn iwaniecAuxWConservation (Set.Ici (3 : Real)) := by
  intro s hs
  have hsThree : 3 ≤ s := hs
  have hW := (iwaniecAuxFunction_continuousOn 1).continuousAt
    (Ioi_mem_nhds (show (1 : Real) < s by linarith))
  have hwindow := (iwaniecPrimitiveWindow_hasDerivAt iwaniecAuxWWindowKernel
    iwaniecAuxWWindowKernel_continuousOn (show 2 < s by linarith)).continuousAt
  exact ((hW.div continuousAt_id (by linarith : s ≠ 0)).add hwindow).continuousWithinAt

theorem iwaniecAuxMConservation_continuousOn :
    ContinuousOn iwaniecAuxMConservation (Set.Ici (3 : Real)) := by
  intro s hs
  have hsThree : 3 ≤ s := hs
  have hM := (iwaniecAuxFunction_continuousOn (-1)).continuousAt
    (Ioi_mem_nhds (show (1 : Real) < s by linarith))
  have hcoeff := (iwaniecAuxMCoefficient_hasDerivAt (by linarith : s ≠ 0)).continuousAt
  have hwindow := (iwaniecPrimitiveWindow_hasDerivAt iwaniecAuxMWindowKernel
    iwaniecAuxMWindowKernel_continuousOn (show 2 < s by linarith)).continuousAt
  exact ((hcoeff.mul hM).sub hwindow).continuousWithinAt

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryConservation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecAuxWInitialPrimitive (s : Real) : Real := (Real.log (s - 1) + 1) / s

def iwaniecAuxMInitialPrimitive (s : Real) : Real :=
  3 * s + (2 - s) * Real.log (s - 1) - (Real.log (s - 1) - 1) / (2 * s)

theorem iwaniecAuxWInitialPrimitive_hasDerivAt
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    HasDerivAt iwaniecAuxWInitialPrimitive (iwaniecAuxWWindowKernel s) s := by
  have hsNe : s ≠ 0 := by linarith [hs.1]
  have hsSub : s - 1 ≠ 0 := by linarith [hs.1]
  have hlog := ((hasDerivAt_id s).sub_const 1).log hsSub
  have hraw := (hlog.add_const 1).div (hasDerivAt_id s) hsNe
  refine hraw.congr_deriv ?_
  unfold iwaniecAuxWWindowKernel
  rw [iwaniecAuxW_initial hs.2]
  simp only [Pi.add_apply, Pi.sub_apply, id_eq]
  field_simp [hsNe, hsSub]
  ring

theorem iwaniecAuxMInitialPrimitive_hasDerivAt
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    HasDerivAt iwaniecAuxMInitialPrimitive (iwaniecAuxMWindowKernel s) s := by
  have hsNe : s ≠ 0 := by linarith [hs.1]
  have hsSub : s - 1 ≠ 0 := by linarith [hs.1]
  have hlog := ((hasDerivAt_id s).sub_const 1).log hsSub
  have hfirst := (hasDerivAt_id s).const_mul 3
  have hsecond := ((hasDerivAt_const s (2 : Real)).sub (hasDerivAt_id s)).mul hlog
  have hthird := (hlog.sub_const 1).div ((hasDerivAt_id s).const_mul 2)
    (mul_ne_zero (by norm_num) hsNe)
  have hraw := (hfirst.add hsecond).sub hthird
  refine hraw.congr_deriv ?_
  unfold iwaniecAuxMWindowKernel iwaniecAuxMWindowWeight
  rw [iwaniecAuxM_initial hs.2]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
  field_simp [hsNe, hsSub]
  ring

theorem iwaniecAuxWWindowKernel_initial_integral :
    (∫ s in (2 : Real)..3, iwaniecAuxWWindowKernel s) = (2 * Real.log 2 - 1) / 6 := by
  have hderiv : ∀ s ∈ Set.uIcc (2 : Real) 3,
      HasDerivAt iwaniecAuxWInitialPrimitive (iwaniecAuxWWindowKernel s) s := by
    intro s hs
    apply iwaniecAuxWInitialPrimitive_hasDerivAt
    simpa only [Set.uIcc_of_le (show (2 : Real) ≤ 3 by norm_num)] using hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (iwaniecIntervalIntegrable_of_continuousOn_one _
      iwaniecAuxWWindowKernel_continuousOn (by norm_num) (by norm_num))]
  norm_num [iwaniecAuxWInitialPrimitive]
  ring

theorem iwaniecAuxMWindowKernel_initial_integral :
    (∫ s in (2 : Real)..3, iwaniecAuxMWindowKernel s) = (35 - 14 * Real.log 2) / 12 := by
  have hderiv : ∀ s ∈ Set.uIcc (2 : Real) 3,
      HasDerivAt iwaniecAuxMInitialPrimitive (iwaniecAuxMWindowKernel s) s := by
    intro s hs
    apply iwaniecAuxMInitialPrimitive_hasDerivAt
    simpa only [Set.uIcc_of_le (show (2 : Real) ≤ 3 by norm_num)] using hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (iwaniecIntervalIntegrable_of_continuousOn_one _
      iwaniecAuxMWindowKernel_continuousOn (by norm_num) (by norm_num))]
  norm_num [iwaniecAuxMInitialPrimitive]
  ring

theorem iwaniecAuxWConservation_three : iwaniecAuxWConservation 3 = 0 := by
  unfold iwaniecAuxWConservation
  rw [iwaniecPrimitiveWindow_eq_integral _ iwaniecAuxWWindowKernel_continuousOn (by norm_num)]
  norm_num only [show (3 : Real) - 1 = 2 by norm_num]
  rw [iwaniecAuxWWindowKernel_initial_integral, iwaniecAuxW_initial (le_refl 3)]
  norm_num
  ring

theorem iwaniecAuxMConservation_three : iwaniecAuxMConservation 3 = 0 := by
  unfold iwaniecAuxMConservation
  rw [iwaniecPrimitiveWindow_eq_integral _ iwaniecAuxMWindowKernel_continuousOn (by norm_num)]
  norm_num only [show (3 : Real) - 1 = 2 by norm_num]
  rw [iwaniecAuxMWindowKernel_initial_integral, iwaniecAuxM_initial (le_refl 3)]
  norm_num [iwaniecAuxMCoefficient]
  ring

theorem iwaniecConstant_from_three
    (f : Real → Real) (hcont : ContinuousOn f (Set.Ici (3 : Real)))
    (hderiv : ∀ s : Real, 3 < s → HasDerivAt f 0 s)
    {s : Real} (hs : 3 ≤ s) : f s = f 3 := by
  have hc : ContinuousOn f (Set.Icc (3 : Real) s) :=
    hcont.mono (fun _ ht => ht.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc
    (f' := fun _t : Real => 0) (fun t ht => hderiv t ht.1)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at h
  linarith

theorem iwaniecAuxWConservation_zero {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxWConservation s = 0 := by
  rw [iwaniecConstant_from_three _ iwaniecAuxWConservation_continuousOn
    (fun _ ht => iwaniecAuxWConservation_hasDerivAt ht) hs, iwaniecAuxWConservation_three]

theorem iwaniecAuxMConservation_zero {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxMConservation s = 0 := by
  rw [iwaniecConstant_from_three _ iwaniecAuxMConservation_continuousOn
    (fun _ ht => iwaniecAuxMConservation_hasDerivAt ht) hs, iwaniecAuxMConservation_three]

/-- Equation (3.11), including the initial endpoint `s=3`. -/
theorem iwaniecAuxW_window_identity {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxW s = -s * (∫ x in (s - 1)..s, iwaniecAuxW x / x ^ 2) := by
  have h := iwaniecAuxWConservation_zero hs
  unfold iwaniecAuxWConservation at h
  rw [iwaniecPrimitiveWindow_eq_integral _ iwaniecAuxWWindowKernel_continuousOn (by linarith)] at h
  have hdiv : iwaniecAuxW s / s = -(∫ x in (s - 1)..s, iwaniecAuxW x / x ^ 2) := by
    exact eq_neg_of_add_eq_zero_left h
  have hmul := (div_eq_iff (by linarith : s ≠ 0)).1 hdiv
  simpa only [neg_mul, mul_neg, mul_comm] using hmul

/-- Equation (3.12), with the exact coefficient and weighted window. -/
theorem iwaniecAuxM_window_identity {s : Real} (hs : 3 ≤ s) :
    (((s - 1) ^ 2 - 1 / 2) / s) * iwaniecAuxM s =
      ∫ x in (s - 1)..s, (1 - 1 / (2 * x ^ 2)) * iwaniecAuxM x := by
  have h := iwaniecAuxMConservation_zero hs
  unfold iwaniecAuxMConservation at h
  rw [iwaniecPrimitiveWindow_eq_integral _ iwaniecAuxMWindowKernel_continuousOn (by linarith)] at h
  exact sub_eq_zero.mp h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryPositivity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxM_initial_pos
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) : 0 < iwaniecAuxM s := by
  rw [iwaniecAuxM_initial hs.2]
  have hlog := Real.log_le_log (show 0 < s - 1 by linarith [hs.1])
    (show s - 1 ≤ (2 : Real) by linarith [hs.2])
  have hlogTwo := Real.log_le_sub_one_of_pos (show (0 : Real) < 2 by norm_num)
  have hinv : 0 < (1 : Real) / (s - 1) := one_div_pos.mpr (by linarith [hs.1])
  linarith

theorem iwaniecAuxMWindowWeight_pos {s : Real} (hs : 2 ≤ s) :
    0 < iwaniecAuxMWindowWeight s := by
  unfold iwaniecAuxMWindowWeight
  have hden : (1 : Real) < 2 * s ^ 2 := by nlinarith
  have hdiv : (1 : Real) / (2 * s ^ 2) < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 * s ^ 2)]
    linarith
  linarith

theorem iwaniecAuxMCoefficient_pos {s : Real} (hs : 3 ≤ s) :
    0 < iwaniecAuxMCoefficient s := by
  unfold iwaniecAuxMCoefficient
  apply div_pos
  · nlinarith [sq_nonneg (s - 3)]
  · linarith

/-- Strict positivity from the paper's exact conserved weighted window.
The earliest nonpositive point would have a positive window integral and
a nonpositive left side, which is impossible. -/
theorem iwaniecAuxM_pos {s : Real} (hs : 2 ≤ s) : 0 < iwaniecAuxM s := by
  by_contra hnot
  have hsNonpos : iwaniecAuxM s ≤ 0 := le_of_not_gt hnot
  have hsHigh : 3 < s := by
    by_contra hnotHigh
    have hpos := iwaniecAuxM_initial_pos ⟨hs, le_of_not_gt hnotHigh⟩
    linarith
  let bad : Set Real := Set.Icc 3 s ∩ iwaniecAuxM ⁻¹' Set.Iic 0
  have hcont : ContinuousOn iwaniecAuxM (Set.Icc (3 : Real) s) := by
    apply iwaniecAuxM_continuousOn.mono
    intro x hx
    change (2 : Real) ≤ x
    linarith [hx.1]
  have hclosed : IsClosed bad :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  have hnonempty : bad.Nonempty := ⟨s, ⟨⟨hsHigh.le, le_rfl⟩, hsNonpos⟩⟩
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast hnonempty
  have haThree : 3 ≤ a := ha.1.1.1
  have haUpper : a ≤ s := ha.1.1.2
  have haNonpos : iwaniecAuxM a ≤ 0 := ha.1.2
  have hbefore : ∀ x : Real, 2 ≤ x → x < a → 0 < iwaniecAuxM x := by
    intro x hxTwo hxa
    by_cases hxThree : x ≤ 3
    · exact iwaniecAuxM_initial_pos ⟨hxTwo, hxThree⟩
    · by_contra hxNot
      have hxNonpos : iwaniecAuxM x ≤ 0 := le_of_not_gt hxNot
      have hxBad : x ∈ bad := ⟨⟨(lt_of_not_ge hxThree).le, hxa.le.trans haUpper⟩, hxNonpos⟩
      have hax : a ≤ x := ha.2 hxBad
      linarith
  have hint : IntervalIntegrable iwaniecAuxMWindowKernel volume (a - 1) a :=
    iwaniecIntervalIntegrable_of_continuousOn_one _ iwaniecAuxMWindowKernel_continuousOn
      (by linarith) (by linarith)
  have hIntegral : 0 < ∫ x in (a - 1)..a, iwaniecAuxMWindowKernel x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hint _ (by linarith)
    intro x hx
    have hxTwo : 2 ≤ x := by linarith [hx.1]
    exact mul_pos (iwaniecAuxMWindowWeight_pos hxTwo) (hbefore x hxTwo hx.2)
  have hidentity := iwaniecAuxM_window_identity haThree
  change iwaniecAuxMCoefficient a * iwaniecAuxM a =
    ∫ x in (a - 1)..a, iwaniecAuxMWindowKernel x at hidentity
  have hleft : iwaniecAuxMCoefficient a * iwaniecAuxM a ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (iwaniecAuxMCoefficient_pos haThree).le haNonpos
  linarith

theorem iwaniecAuxM_hasDerivAt_negative {s : Real} (hs : 3 < s) :
    deriv iwaniecAuxM s < 0 := by
  rw [(iwaniecAuxM_hasDerivAt hs).deriv]
  have hlag := iwaniecAuxM_pos (s := s - 1) (by linarith)
  have hfactor : -s / (s - 1) ^ 2 < 0 := div_neg_of_neg_of_pos
    (by linarith) (sq_pos_of_pos (by linarith))
  exact mul_neg_of_neg_of_pos hfactor hlag

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryMProperties -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxM_antitoneOn_initial :
    AntitoneOn iwaniecAuxM (Set.Icc (2 : Real) 3) := by
  intro x hx y hy hxy
  rw [iwaniecAuxM_initial hx.2, iwaniecAuxM_initial hy.2]
  have hinv : (1 : Real) / (y - 1) ≤ 1 / (x - 1) :=
    one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith)
  have hlog : Real.log (x - 1) ≤ Real.log (y - 1) :=
    Real.log_le_log (by linarith [hx.1]) (by linarith)
  linarith

theorem iwaniecAuxM_strictAntiOn_high :
    StrictAntiOn iwaniecAuxM (Set.Ici (3 : Real)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (3 : Real))
    (iwaniecAuxM_continuousOn.mono (Set.Ici_subset_Ici.mpr (by norm_num)))
  intro s hs
  rw [interior_Ici] at hs
  exact iwaniecAuxM_hasDerivAt_negative hs

theorem iwaniecAuxM_antitoneOn : AntitoneOn iwaniecAuxM (Set.Ici (2 : Real)) := by
  intro x hx y hy hxy
  change (2 : Real) ≤ x at hx
  change (2 : Real) ≤ y at hy
  by_cases hyThree : y ≤ 3
  · exact iwaniecAuxM_antitoneOn_initial ⟨hx, hxy.trans hyThree⟩ ⟨hy, hyThree⟩ hxy
  · have hyHigh : 3 ≤ y := (lt_of_not_ge hyThree).le
    by_cases hxThree : x ≤ 3
    · exact (iwaniecAuxM_strictAntiOn_high.antitoneOn
        (show (3 : Real) ∈ Set.Ici 3 by simp) hyHigh hyHigh).trans
        (iwaniecAuxM_antitoneOn_initial ⟨hx, hxThree⟩ (by norm_num) hxThree)
    · exact iwaniecAuxM_strictAntiOn_high.antitoneOn
        (lt_of_not_ge hxThree).le hyHigh hxy

theorem iwaniecAuxM_le_three {s : Real} (hs : 2 ≤ s) : iwaniecAuxM s ≤ 3 := by
  have h := iwaniecAuxM_antitoneOn (show (2 : Real) ∈ Set.Ici 2 by simp) hs hs
  rw [iwaniecAuxM_initial (show (2 : Real) ≤ 3 by norm_num)] at h
  norm_num at h
  exact h

def iwaniecAuxMReciprocalKernel (s : Real) : Real := iwaniecAuxM s / s ^ 2

theorem iwaniecAuxMReciprocalKernel_continuousOn :
    ContinuousOn iwaniecAuxMReciprocalKernel (Set.Ioi (1 : Real)) := by
  apply (iwaniecAuxFunction_continuousOn (-1)).div (continuousOn_id.pow 2)
  intro s hs
  have hsOne : 1 < s := hs
  exact pow_ne_zero 2 (show s ≠ 0 by linarith)

theorem iwaniecAuxMReciprocal_point_lt
    {s x : Real} (hs : 3 ≤ s) (hx : s - 1 < x) :
    iwaniecAuxM x / x ^ 2 <
      iwaniecAuxMWindowKernel x / ((s - 1) ^ 2 - 1 / 2) := by
  have hxTwo : 2 ≤ x := by linarith
  have hxPos : 0 < x := by linarith
  have hR : 0 < (s - 1) ^ 2 - (1 / 2 : Real) := by nlinarith [sq_nonneg (s - 3)]
  have hsquare : (s - 1) ^ 2 - (1 / 2 : Real) < x ^ 2 - 1 / 2 := by nlinarith
  rw [div_lt_div_iff₀ (sq_pos_of_pos hxPos) hR]
  have hweight : iwaniecAuxMWindowKernel x * x ^ 2 =
      iwaniecAuxM x * (x ^ 2 - 1 / 2) := by
    unfold iwaniecAuxMWindowKernel iwaniecAuxMWindowWeight
    field_simp [hxPos.ne']
  rw [hweight]
  exact mul_lt_mul_of_pos_left hsquare (iwaniecAuxM_pos hxTwo)

/-- Strict weighted-window comparison consumed in the source's Lemma 6. -/
theorem iwaniecAuxM_reciprocal_window_lt
    {s : Real} (hs : 3 ≤ s) :
    s * (∫ x in (s - 1)..s, iwaniecAuxM x / x ^ 2) < iwaniecAuxM s := by
  let R := (s - 1) ^ 2 - (1 / 2 : Real)
  have hsPos : 0 < s := by linarith
  have hR : 0 < R := by dsimp [R]; nlinarith [sq_nonneg (s - 3)]
  have hcontLeft : ContinuousOn iwaniecAuxMReciprocalKernel (Set.Icc (s - 1) s) := by
    apply iwaniecAuxMReciprocalKernel_continuousOn.mono
    intro x hx
    change (1 : Real) < x
    linarith [hx.1]
  have hcontRight : ContinuousOn (fun x => iwaniecAuxMWindowKernel x / R)
      (Set.Icc (s - 1) s) := by
    apply (iwaniecAuxMWindowKernel_continuousOn.div_const R).mono
    intro x hx
    change (1 : Real) < x
    linarith [hx.1]
  have hlt : (∫ x in (s - 1)..s, iwaniecAuxMReciprocalKernel x) <
      ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x / R := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by linarith) hcontLeft hcontRight
    · intro x hx
      exact (iwaniecAuxMReciprocal_point_lt hs hx.1).le
    · exact ⟨s, ⟨by linarith, le_rfl⟩, iwaniecAuxMReciprocal_point_lt hs (by linarith)⟩
  have hright : (∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x / R) = iwaniecAuxM s / s := by
    rw [intervalIntegral.integral_div]
    have hwindow := iwaniecAuxM_window_identity hs
    change (R / s) * iwaniecAuxM s = ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x at hwindow
    rw [← hwindow]
    field_simp [hsPos.ne', hR.ne']
  rw [hright] at hlt
  have h := (lt_div_iff₀ hsPos).1 hlt
  simpa only [iwaniecAuxMReciprocalKernel, mul_comm] using h

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryRatio -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecAuxAbsRatio (s : Real) : Real := |iwaniecAuxW s| / iwaniecAuxM s

theorem iwaniecAuxAbsRatio_continuousOn :
    ContinuousOn iwaniecAuxAbsRatio (Set.Ici (2 : Real)) := by
  apply iwaniecAuxW_continuousOn.abs.div iwaniecAuxM_continuousOn
  intro s hs
  exact (iwaniecAuxM_pos hs).ne'

theorem iwaniecAuxW_initial_range {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    -(1 / 2 : Real) ≤ iwaniecAuxW s ∧ iwaniecAuxW s ≤ 1 := by
  rw [iwaniecAuxW_initial hs.2]
  have hden : 0 < s - 1 := by linarith [hs.1]
  have hinvLow : (1 / 2 : Real) ≤ 1 / (s - 1) := by
    rw [le_div_iff₀ hden]
    linarith [hs.2]
  have hinvHigh : (1 : Real) / (s - 1) ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith [hs.1]
  have hlogLow : 0 ≤ Real.log (s - 1) := Real.log_nonneg (by linarith [hs.1])
  have hlogHigh := Real.log_le_sub_one_of_pos hden
  constructor <;> linarith [hs.2]

theorem iwaniecAuxW_abs_le_initial {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    |iwaniecAuxW s| ≤ iwaniecAuxM s / 3 := by
  have hrange := iwaniecAuxW_initial_range hs
  have hrelation : iwaniecAuxM s = 2 + iwaniecAuxW s := by
    rw [iwaniecAuxM_initial hs.2, iwaniecAuxW_initial hs.2]
    ring
  rw [abs_le]
  constructor <;> linarith [hrange.1, hrange.2]

theorem iwaniecAuxAbsRatio_le_initial {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    iwaniecAuxAbsRatio s ≤ 1 / 3 := by
  unfold iwaniecAuxAbsRatio
  rw [div_le_iff₀ (iwaniecAuxM_pos hs.1)]
  have h := iwaniecAuxW_abs_le_initial hs
  linarith

/-- Kernel proof of Lemma 6 by the paper's first-contact argument. The
least point at which the ratio reaches the threshold has all earlier
ratios below it; the exact conserved windows then give a contradiction. -/
theorem iwaniecAuxAbsRatio_le_third {s : Real} (hs : 2 ≤ s) :
    iwaniecAuxAbsRatio s ≤ 1 / 3 := by
  by_contra hnot
  have hbad : (1 / 3 : Real) < iwaniecAuxAbsRatio s := lt_of_not_ge hnot
  have hsHigh : 3 < s := by
    by_contra hnotHigh
    have hbound := iwaniecAuxAbsRatio_le_initial ⟨hs, le_of_not_gt hnotHigh⟩
    linarith
  let bad : Set Real := Set.Icc 3 s ∩ iwaniecAuxAbsRatio ⁻¹' Set.Ici (1 / 3)
  have hcont : ContinuousOn iwaniecAuxAbsRatio (Set.Icc (3 : Real) s) := by
    apply iwaniecAuxAbsRatio_continuousOn.mono
    intro x hx
    change (2 : Real) ≤ x
    linarith [hx.1]
  have hclosed : IsClosed bad :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hclosed Set.inter_subset_left
  have hnonempty : bad.Nonempty := ⟨s, ⟨⟨hsHigh.le, le_rfl⟩, hbad.le⟩⟩
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast hnonempty
  have haThree : 3 ≤ a := ha.1.1.1
  have haUpper : a ≤ s := ha.1.1.2
  have hcontact : (1 / 3 : Real) ≤ iwaniecAuxAbsRatio a := ha.1.2
  have hbefore : ∀ x : Real, 2 ≤ x → x < a → iwaniecAuxAbsRatio x ≤ 1 / 3 := by
    intro x hxTwo hxa
    by_cases hxThree : x ≤ 3
    · exact iwaniecAuxAbsRatio_le_initial ⟨hxTwo, hxThree⟩
    · by_contra hxNot
      have hxLarge : (1 / 3 : Real) < iwaniecAuxAbsRatio x := lt_of_not_ge hxNot
      have hxBad : x ∈ bad := ⟨⟨(lt_of_not_ge hxThree).le, hxa.le.trans haUpper⟩, hxLarge.le⟩
      have hax : a ≤ x := ha.2 hxBad
      linarith
  have haPos : 0 < a := by linarith
  have hratioPos : 0 < iwaniecAuxAbsRatio a := by linarith
  have hpoint : ∀ x ∈ Set.Icc (a - 1) a,
      |iwaniecAuxWWindowKernel x| ≤
        iwaniecAuxAbsRatio a * iwaniecAuxMReciprocalKernel x := by
    intro x hx
    have hxTwo : 2 ≤ x := by linarith [hx.1]
    have hratio : iwaniecAuxAbsRatio x ≤ iwaniecAuxAbsRatio a := by
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · exact (hbefore x hxTwo hlt).trans hcontact
      · exact le_rfl
    unfold iwaniecAuxAbsRatio at hratio
    rw [div_le_iff₀ (iwaniecAuxM_pos hxTwo)] at hratio
    unfold iwaniecAuxWWindowKernel iwaniecAuxMReciprocalKernel
    rw [abs_div, abs_of_nonneg (sq_nonneg x)]
    have hscaled := div_le_div_of_nonneg_right hratio (sq_nonneg x)
    convert hscaled using 1 <;> unfold iwaniecAuxAbsRatio <;> ring
  have hAbsInt : IntervalIntegrable (fun x => |iwaniecAuxWWindowKernel x|)
      volume (a - 1) a :=
    iwaniecIntervalIntegrable_of_continuousOn_one _
      iwaniecAuxWWindowKernel_continuousOn.abs (by linarith) (by linarith)
  have hMajorCont : ContinuousOn
      (fun x => iwaniecAuxAbsRatio a * iwaniecAuxMReciprocalKernel x) (Set.Ioi (1 : Real)) :=
    continuousOn_const.mul iwaniecAuxMReciprocalKernel_continuousOn
  have hMajorInt := iwaniecIntervalIntegrable_of_continuousOn_one _ hMajorCont
    (a := a - 1) (b := a) (by linarith) (by linarith)
  have hIntegral := intervalIntegral.integral_mono_on (show a - 1 ≤ a by linarith)
    hAbsInt hMajorInt hpoint
  rw [intervalIntegral.integral_const_mul] at hIntegral
  have hAbsIntegral : |∫ x in (a - 1)..a, iwaniecAuxWWindowKernel x| ≤
      ∫ x in (a - 1)..a, |iwaniecAuxWWindowKernel x| :=
    intervalIntegral.abs_integral_le_integral_abs (show a - 1 ≤ a by linarith)
  have hwindow := iwaniecAuxW_window_identity haThree
  have hAbsWindow : |iwaniecAuxW a| =
      a * |∫ x in (a - 1)..a, iwaniecAuxWWindowKernel x| := by
    rw [hwindow, abs_mul, abs_neg, abs_of_pos haPos]
    rfl
  have hupper : |iwaniecAuxW a| ≤ iwaniecAuxAbsRatio a *
      (a * (∫ x in (a - 1)..a, iwaniecAuxMReciprocalKernel x)) := by
    rw [hAbsWindow]
    have h := mul_le_mul_of_nonneg_left (hAbsIntegral.trans hIntegral) haPos.le
    convert h using 1 <;> ring
  have hgap := iwaniecAuxM_reciprocal_window_lt haThree
  have hstrict := mul_lt_mul_of_pos_left hgap hratioPos
  have hcancel : iwaniecAuxAbsRatio a * iwaniecAuxM a = |iwaniecAuxW a| := by
    unfold iwaniecAuxAbsRatio
    exact div_mul_cancel₀ _ (iwaniecAuxM_pos (by linarith : 2 ≤ a)).ne'
  rw [hcancel] at hstrict
  change iwaniecAuxAbsRatio a *
    (a * (∫ x in (a - 1)..a, iwaniecAuxMReciprocalKernel x)) < |iwaniecAuxW a| at hstrict
  linarith

theorem iwaniecAuxW_abs_le_third_M {s : Real} (hs : 2 ≤ s) :
    |iwaniecAuxW s| ≤ iwaniecAuxM s / 3 := by
  have h := iwaniecAuxAbsRatio_le_third hs
  unfold iwaniecAuxAbsRatio at h
  rw [div_le_iff₀ (iwaniecAuxM_pos hs)] at h
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryProfiles -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


/-- The auxiliary lower function on printed page 12, distinct from the
normalized lower function in Lemma 5. -/
def iwaniecAuxLower (s : Real) : Real := (iwaniecAuxM s + iwaniecAuxW s) / 2

/-- The auxiliary upper function. Its literal initial data also gives
the paper's extension by 1 on `[1,2]`. -/
def iwaniecAuxUpper (s : Real) : Real := (iwaniecAuxM s - iwaniecAuxW s) / 2

def iwaniecAuxG (rank : Nat) (s : Real) : Real :=
  if Even rank then iwaniecAuxLower s else iwaniecAuxUpper s

theorem iwaniecAuxLower_initial {s : Real} (hs : s ≤ 3) :
    iwaniecAuxLower s = 1 + 1 / (s - 1) - Real.log (s - 1) := by
  unfold iwaniecAuxLower
  rw [iwaniecAuxM_initial hs, iwaniecAuxW_initial hs]
  ring

theorem iwaniecAuxUpper_initial {s : Real} (hs : s ≤ 3) :
    iwaniecAuxUpper s = 1 := by
  unfold iwaniecAuxUpper
  rw [iwaniecAuxM_initial hs, iwaniecAuxW_initial hs]
  ring

theorem iwaniecAuxLower_bounds {s : Real} (hs : 2 ≤ s) :
    iwaniecAuxM s / 3 ≤ iwaniecAuxLower s ∧
      iwaniecAuxLower s ≤ 2 * iwaniecAuxM s / 3 := by
  have h := abs_le.mp (iwaniecAuxW_abs_le_third_M hs)
  unfold iwaniecAuxLower
  constructor <;> linarith [h.1, h.2]

theorem iwaniecAuxUpper_bounds {s : Real} (hs : 2 ≤ s) :
    iwaniecAuxM s / 3 ≤ iwaniecAuxUpper s ∧
      iwaniecAuxUpper s ≤ 2 * iwaniecAuxM s / 3 := by
  have h := abs_le.mp (iwaniecAuxW_abs_le_third_M hs)
  unfold iwaniecAuxUpper
  constructor <;> linarith [h.1, h.2]

theorem iwaniecAuxG_bounds (rank : Nat) {s : Real} (hs : 2 ≤ s) :
    iwaniecAuxM s / 3 ≤ iwaniecAuxG rank s ∧
      iwaniecAuxG rank s ≤ 2 * iwaniecAuxM s / 3 := by
  unfold iwaniecAuxG
  split
  · exact iwaniecAuxLower_bounds hs
  · exact iwaniecAuxUpper_bounds hs

theorem iwaniecAuxLower_pos {s : Real} (hs : 2 ≤ s) : 0 < iwaniecAuxLower s :=
  (div_pos (iwaniecAuxM_pos hs) (by norm_num : (0 : Real) < 3)).trans_le
    (iwaniecAuxLower_bounds hs).1

theorem iwaniecAuxUpper_pos {s : Real} (hs : 1 ≤ s) : 0 < iwaniecAuxUpper s := by
  by_cases hsTwo : 2 ≤ s
  · exact (div_pos (iwaniecAuxM_pos hsTwo) (by norm_num : (0 : Real) < 3)).trans_le
      (iwaniecAuxUpper_bounds hsTwo).1
  · rw [iwaniecAuxUpper_initial (by linarith)]
    norm_num

theorem iwaniecAuxG_pos (rank : Nat) {s : Real} (hs : 2 ≤ s) : 0 < iwaniecAuxG rank s :=
  (div_pos (iwaniecAuxM_pos hs) (by norm_num : (0 : Real) < 3)).trans_le
    (iwaniecAuxG_bounds rank hs).1

theorem iwaniecAuxLower_continuousOn :
    ContinuousOn iwaniecAuxLower (Set.Ioi (1 : Real)) :=
  ((iwaniecAuxFunction_continuousOn (-1)).add
    (iwaniecAuxFunction_continuousOn 1)).div_const 2

theorem iwaniecAuxUpper_continuousOn :
    ContinuousOn iwaniecAuxUpper (Set.Ioi (1 : Real)) :=
  ((iwaniecAuxFunction_continuousOn (-1)).sub
    (iwaniecAuxFunction_continuousOn 1)).div_const 2

theorem iwaniecAuxG_continuousOn (rank : Nat) :
    ContinuousOn (iwaniecAuxG rank) (Set.Ioi (1 : Real)) := by
  unfold iwaniecAuxG
  split
  · exact iwaniecAuxLower_continuousOn
  · exact iwaniecAuxUpper_continuousOn

theorem iwaniecAuxLower_hasDerivAt {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecAuxLower
      (-s / (s - 1) ^ 2 * iwaniecAuxUpper (s - 1)) s := by
  have h := ((iwaniecAuxM_hasDerivAt hs).add (iwaniecAuxW_hasDerivAt hs)).div_const 2
  convert h using 1 <;> first | rfl | simp only [iwaniecAuxLower, iwaniecAuxUpper] <;> ring

theorem iwaniecAuxUpper_hasDerivAt {s : Real} (hs : 3 < s) :
    HasDerivAt iwaniecAuxUpper
      (-s / (s - 1) ^ 2 * iwaniecAuxLower (s - 1)) s := by
  have h := ((iwaniecAuxM_hasDerivAt hs).sub (iwaniecAuxW_hasDerivAt hs)).div_const 2
  convert h using 1 <;> first | rfl | simp only [iwaniecAuxLower, iwaniecAuxUpper] <;> ring

theorem iwaniecAuxLower_deriv_neg {s : Real} (hs : 3 < s) :
    deriv iwaniecAuxLower s < 0 := by
  rw [(iwaniecAuxLower_hasDerivAt hs).deriv]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith)))
    (iwaniecAuxUpper_pos (by linarith))

theorem iwaniecAuxUpper_deriv_neg {s : Real} (hs : 3 < s) :
    deriv iwaniecAuxUpper s < 0 := by
  rw [(iwaniecAuxUpper_hasDerivAt hs).deriv]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith)))
    (iwaniecAuxLower_pos (by linarith))

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryDecay -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxMWindowKernel_le_three {s : Real} (hs : 2 ≤ s) :
    iwaniecAuxMWindowKernel s ≤ 3 := by
  have hweight : iwaniecAuxMWindowWeight s ≤ 1 := by
    unfold iwaniecAuxMWindowWeight
    have hnonneg : 0 ≤ (1 : Real) / (2 * s ^ 2) :=
      div_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg s))
    linarith
  exact (mul_le_of_le_one_left (iwaniecAuxM_pos hs).le hweight).trans
    (iwaniecAuxM_le_three hs)

/-- A coarse consequence of the exact source window, used only to
justify the zero boundary term in the improper-integral identities. -/
theorem iwaniecAuxM_le_reciprocal {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxM s ≤ 3 / (s - 2) := by
  have hint := iwaniecIntervalIntegrable_of_continuousOn_one _
    iwaniecAuxMWindowKernel_continuousOn (a := s - 1) (b := s) (by linarith) (by linarith)
  have hbound : (∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x) ≤ 3 := by
    have h := intervalIntegral.integral_mono_on (show s - 1 ≤ s by linarith)
      hint (g := fun _x : Real => (3 : Real)) intervalIntegrable_const
      (fun x hx => iwaniecAuxMWindowKernel_le_three (by linarith [hx.1]))
    simpa only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul, one_mul] using h
  have hcoef : s - 2 ≤ iwaniecAuxMCoefficient s := by
    unfold iwaniecAuxMCoefficient
    rw [le_div_iff₀ (show 0 < s by linarith)]
    nlinarith
  have hwindow := iwaniecAuxM_window_identity hs
  change iwaniecAuxMCoefficient s * iwaniecAuxM s =
    ∫ x in (s - 1)..s, iwaniecAuxMWindowKernel x at hwindow
  have hmul := mul_le_mul_of_nonneg_right hcoef (iwaniecAuxM_pos (s := s) (by linarith)).le
  rw [hwindow] at hmul
  rw [le_div_iff₀ (show 0 < s - 2 by linarith)]
  nlinarith

theorem tendsto_iwaniecAuxM_atTop_zero : Tendsto iwaniecAuxM atTop (nhds 0) := by
  have hshift : Tendsto (fun s : Real => s - 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using! tendsto_atTop_add_const_right atTop (-2 : Real) tendsto_id
  have hmajor : Tendsto (fun s : Real => (3 : Real) / (s - 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hshift
  apply squeeze_zero' (g := fun s : Real => 3 / (s - 2))
  · filter_upwards [eventually_ge_atTop (3 : Real)] with s hs
    exact (iwaniecAuxM_pos (by linarith)).le
  · filter_upwards [eventually_ge_atTop (3 : Real)] with s hs
    exact iwaniecAuxM_le_reciprocal hs
  · exact hmajor

theorem tendsto_iwaniecAuxLower_atTop_zero :
    Tendsto iwaniecAuxLower atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : Real => 2 * iwaniecAuxM s / 3)
  · filter_upwards [eventually_ge_atTop (2 : Real)] with s hs
    exact (iwaniecAuxLower_pos hs).le
  · filter_upwards [eventually_ge_atTop (2 : Real)] with s hs
    exact (iwaniecAuxLower_bounds hs).2
  · simpa using (tendsto_iwaniecAuxM_atTop_zero.const_mul 2).div_const 3

theorem tendsto_iwaniecAuxUpper_atTop_zero :
    Tendsto iwaniecAuxUpper atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : Real => 2 * iwaniecAuxM s / 3)
  · filter_upwards [eventually_ge_atTop (2 : Real)] with s hs
    exact (iwaniecAuxUpper_pos (by linarith)).le
  · filter_upwards [eventually_ge_atTop (2 : Real)] with s hs
    exact (iwaniecAuxUpper_bounds hs).2
  · simpa using (tendsto_iwaniecAuxM_atTop_zero.const_mul 2).div_const 3

theorem tendsto_iwaniecAuxG_atTop_zero (rank : Nat) :
    Tendsto (iwaniecAuxG rank) atTop (nhds 0) := by
  unfold iwaniecAuxG
  split
  · exact tendsto_iwaniecAuxLower_atTop_zero
  · exact tendsto_iwaniecAuxUpper_atTop_zero

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryTail -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


def iwaniecAuxLowerTailKernel (t : Real) : Real :=
  iwaniecAuxUpper (t - 1) * t / (t - 1) ^ 2

def iwaniecAuxUpperTailKernel (t : Real) : Real :=
  iwaniecAuxLower (t - 1) * t / (t - 1) ^ 2

theorem iwaniecAuxLowerTailKernel_pos {t : Real} (ht : 2 ≤ t) :
    0 < iwaniecAuxLowerTailKernel t := by
  exact div_pos (mul_pos (iwaniecAuxUpper_pos (by linarith)) (by linarith))
    (sq_pos_of_pos (by linarith))

theorem iwaniecAuxUpperTailKernel_pos {t : Real} (ht : 3 ≤ t) :
    0 < iwaniecAuxUpperTailKernel t := by
  exact div_pos (mul_pos (iwaniecAuxLower_pos (by linarith)) (by linarith))
    (sq_pos_of_pos (by linarith))

theorem neg_iwaniecAuxLower_hasDerivAt {t : Real} (ht : 3 < t) :
    HasDerivAt (fun s => -iwaniecAuxLower s) (iwaniecAuxLowerTailKernel t) t := by
  convert (iwaniecAuxLower_hasDerivAt ht).neg using 1
  unfold iwaniecAuxLowerTailKernel
  ring

theorem neg_iwaniecAuxUpper_hasDerivAt {t : Real} (ht : 3 < t) :
    HasDerivAt (fun s => -iwaniecAuxUpper s) (iwaniecAuxUpperTailKernel t) t := by
  convert (iwaniecAuxUpper_hasDerivAt ht).neg using 1
  unfold iwaniecAuxUpperTailKernel
  ring

theorem iwaniecAuxLowerTail_integrable_high {s : Real} (hs : 3 ≤ s) :
    IntegrableOn iwaniecAuxLowerTailKernel (Set.Ioi s) := by
  apply integrableOn_Ioi_deriv_of_nonneg
    ((iwaniecAuxLower_continuousOn.continuousAt (Ioi_mem_nhds (by linarith : 1 < s))).neg.continuousWithinAt)
    (fun t ht => neg_iwaniecAuxLower_hasDerivAt (lt_of_le_of_lt hs ht))
    (fun t ht => (iwaniecAuxLowerTailKernel_pos (by linarith [ht.out])).le)
  simpa using! tendsto_iwaniecAuxLower_atTop_zero.neg

theorem iwaniecAuxUpperTail_integrable {s : Real} (hs : 3 ≤ s) :
    IntegrableOn iwaniecAuxUpperTailKernel (Set.Ioi s) := by
  apply integrableOn_Ioi_deriv_of_nonneg
    ((iwaniecAuxUpper_continuousOn.continuousAt (Ioi_mem_nhds (by linarith : 1 < s))).neg.continuousWithinAt)
    (fun t ht => neg_iwaniecAuxUpper_hasDerivAt (lt_of_le_of_lt hs ht))
    (fun t ht => (iwaniecAuxUpperTailKernel_pos (by linarith [ht.out])).le)
  simpa using! tendsto_iwaniecAuxUpper_atTop_zero.neg

theorem iwaniecAuxLower_tail_high {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxLower s = ∫ t in Set.Ioi s, iwaniecAuxLowerTailKernel t := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    ((iwaniecAuxLower_continuousOn.continuousAt (Ioi_mem_nhds (by linarith : 1 < s))).neg.continuousWithinAt)
    (fun t ht => neg_iwaniecAuxLower_hasDerivAt (lt_of_le_of_lt hs ht))
    (fun t ht => (iwaniecAuxLowerTailKernel_pos (by linarith [ht.out])).le)
    (show Tendsto (fun t => -iwaniecAuxLower t) atTop (nhds 0) from
      by simpa using tendsto_iwaniecAuxLower_atTop_zero.neg)
  simpa using h.symm

/-- Source (3.13), with the stated fixedValue branch supplied separately by
`iwaniecAuxUpper_initial`. -/
theorem iwaniecAuxUpper_tail {s : Real} (hs : 3 ≤ s) :
    iwaniecAuxUpper s = ∫ t in Set.Ioi s, iwaniecAuxUpperTailKernel t := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    ((iwaniecAuxUpper_continuousOn.continuousAt (Ioi_mem_nhds (by linarith : 1 < s))).neg.continuousWithinAt)
    (fun t ht => neg_iwaniecAuxUpper_hasDerivAt (lt_of_le_of_lt hs ht))
    (fun t ht => (iwaniecAuxUpperTailKernel_pos (by linarith [ht.out])).le)
    (show Tendsto (fun t => -iwaniecAuxUpper t) atTop (nhds 0) from
      by simpa using tendsto_iwaniecAuxUpper_atTop_zero.neg)
  simpa using h.symm

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryTailInitial -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAuxLowerTailKernel_initial {t : Real} (ht : t ≤ 4) :
    iwaniecAuxLowerTailKernel t = iwaniecAuxDelayKernel t := by
  unfold iwaniecAuxLowerTailKernel iwaniecAuxDelayKernel
  rw [iwaniecAuxUpper_initial (by linarith), one_mul]

def iwaniecAuxInitialTailPrimitive (s : Real) : Real :=
  -(1 + 1 / (s - 1) - Real.log (s - 1))

theorem iwaniecAuxInitialTailPrimitive_hasDerivAt {s : Real} (hs : 1 < s) :
    HasDerivAt iwaniecAuxInitialTailPrimitive (iwaniecAuxDelayKernel s) s := by
  have hsNe : s - 1 ≠ 0 := by linarith
  have hd := (hasDerivAt_id s).sub_const 1
  have hinv := (hasDerivAt_const s (1 : Real)).div hd hsNe
  have hraw := (((hasDerivAt_const s (1 : Real)).add hinv).sub (hd.log hsNe)).neg
  refine hraw.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, id_eq]
  unfold iwaniecAuxDelayKernel
  field_simp [hsNe] <;> ring

theorem iwaniecAuxLowerTail_initial_integrable
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    IntervalIntegrable iwaniecAuxLowerTailKernel volume s 3 := by
  have hc : ContinuousOn iwaniecAuxDelayKernel (Set.uIcc s 3) := by
    intro t ht
    rw [Set.uIcc_of_le hs.2] at ht
    exact (iwaniecAuxDelayKernel_continuousAt (by linarith [hs.1, ht.1])).continuousWithinAt
  apply (hc.congr _).intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hs.2] at ht
  exact iwaniecAuxLowerTailKernel_initial (by linarith [ht.2])

theorem iwaniecAuxLowerTail_initial_integral
    {s : Real} (hs : s ∈ Set.Icc (2 : Real) 3) :
    (∫ t in s..3, iwaniecAuxLowerTailKernel t) =
      iwaniecAuxLower s - iwaniecAuxLower 3 := by
  have hd : ∀ t ∈ Set.uIcc s (3 : Real),
      HasDerivAt iwaniecAuxInitialTailPrimitive (iwaniecAuxLowerTailKernel t) t := by
    intro t ht
    rw [Set.uIcc_of_le hs.2] at ht
    rw [iwaniecAuxLowerTailKernel_initial (by linarith [ht.2])]
    exact iwaniecAuxInitialTailPrimitive_hasDerivAt (by linarith [hs.1, ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (iwaniecAuxLowerTail_initial_integrable hs)]
  rw [iwaniecAuxLower_initial hs.2, iwaniecAuxLower_initial (by norm_num : (3 : Real) ≤ 3)]
  unfold iwaniecAuxInitialTailPrimitive
  ring

theorem iwaniecAuxLowerTail_integrable {s : Real} (hs : 2 ≤ s) :
    IntegrableOn iwaniecAuxLowerTailKernel (Set.Ioi s) := by
  by_cases hsHigh : 3 ≤ s
  · exact iwaniecAuxLowerTail_integrable_high hsHigh
  · have hsLow : s ≤ 3 := (lt_of_not_ge hsHigh).le
    have hfinite := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsLow).mp
      (iwaniecAuxLowerTail_initial_integrable ⟨hs, hsLow⟩)
    have hUnion := hfinite.union (iwaniecAuxLowerTail_integrable_high (s := 3) (by norm_num))
    simpa only [Set.Ioc_union_Ioi_eq_Ioi hsLow] using hUnion

/-- The complete source (3.14), including its nontrivial `[2,3]` branch. -/
theorem iwaniecAuxLower_tail {s : Real} (hs : 2 ≤ s) :
    iwaniecAuxLower s = ∫ t in Set.Ioi s, iwaniecAuxLowerTailKernel t := by
  by_cases hsHigh : 3 ≤ s
  · exact iwaniecAuxLower_tail_high hsHigh
  · have hsLow : s ≤ 3 := (lt_of_not_ge hsHigh).le
    have hsum := intervalIntegral.integral_interval_add_Ioi'
      (iwaniecAuxLowerTail_initial_integrable ⟨hs, hsLow⟩)
      (iwaniecAuxLowerTail_integrable_high (s := 3) (by norm_num))
    rw [iwaniecAuxLowerTail_initial_integral ⟨hs, hsLow⟩,
      ← iwaniecAuxLower_tail_high (s := 3) (by norm_num)] at hsum
    simpa only [sub_add_cancel] using hsum

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecAuxiliaryMonotonicity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

open Filter MeasureTheory intervalIntegral


theorem iwaniecAntitone_join (f : Real → Real) {a b : Real} (hab : a ≤ b)
    (hinit : AntitoneOn f (Set.Icc a b)) (hhigh : AntitoneOn f (Set.Ici b)) :
    AntitoneOn f (Set.Ici a) := by
  intro x hx y hy hxy
  change a ≤ x at hx
  change a ≤ y at hy
  by_cases hyb : y ≤ b
  · exact hinit ⟨hx, hxy.trans hyb⟩ ⟨hy, hyb⟩ hxy
  · have hby : b ≤ y := (lt_of_not_ge hyb).le
    by_cases hxb : x ≤ b
    · exact (hhigh (show b ∈ Set.Ici b by simp) hby hby).trans
        (hinit ⟨hx, hxb⟩ ⟨hab, le_rfl⟩ hxb)
    · exact hhigh (lt_of_not_ge hxb).le hby hxy

theorem iwaniecAuxLower_antitoneOn : AntitoneOn iwaniecAuxLower (Set.Ici (2 : Real)) := by
  apply iwaniecAntitone_join _ (b := 3) (by norm_num)
  · intro x hx y hy hxy
    have hM := iwaniecAuxM_antitoneOn_initial hx hy hxy
    rw [iwaniecAuxM_initial hx.2, iwaniecAuxM_initial hy.2] at hM
    rw [iwaniecAuxLower_initial hx.2, iwaniecAuxLower_initial hy.2]
    linarith
  · apply (strictAntiOn_of_deriv_neg (convex_Ici (3 : Real))
      (iwaniecAuxLower_continuousOn.mono (by
        intro s hs
        change (1 : Real) < s
        linarith [hs.out])) _).antitoneOn
    intro s hs
    rw [interior_Ici] at hs
    exact iwaniecAuxLower_deriv_neg hs

theorem iwaniecAuxUpper_antitoneOn : AntitoneOn iwaniecAuxUpper (Set.Ici (1 : Real)) := by
  apply iwaniecAntitone_join _ (b := 3) (by norm_num)
  · intro x hx y hy _
    rw [iwaniecAuxUpper_initial hx.2, iwaniecAuxUpper_initial hy.2]
  · apply (strictAntiOn_of_deriv_neg (convex_Ici (3 : Real))
      (iwaniecAuxUpper_continuousOn.mono (by
        intro s hs
        change (1 : Real) < s
        linarith [hs.out])) _).antitoneOn
    intro s hs
    rw [interior_Ici] at hs
    exact iwaniecAuxUpper_deriv_neg hs

def iwaniecAuxGStart (rank : Nat) : Real := if Even rank then 2 else 1

def iwaniecAuxGTailStart (rank : Nat) : Real := if Even rank then 2 else 3

theorem iwaniecAuxG_pos_exactDomain (rank : Nat) {s : Real} (hs : iwaniecAuxGStart rank ≤ s) :
    0 < iwaniecAuxG rank s := by
  unfold iwaniecAuxGStart at hs
  unfold iwaniecAuxG
  by_cases hr : Even rank
  · simp only [if_pos hr] at hs ⊢
    exact iwaniecAuxLower_pos hs
  · simp only [if_neg hr] at hs ⊢
    exact iwaniecAuxUpper_pos hs

theorem iwaniecAuxG_antitoneOn_exactDomain (rank : Nat) :
    AntitoneOn (iwaniecAuxG rank) (Set.Ici (iwaniecAuxGStart rank)) := by
  unfold iwaniecAuxG iwaniecAuxGStart
  split
  · exact iwaniecAuxLower_antitoneOn
  · exact iwaniecAuxUpper_antitoneOn

theorem iwaniecAuxG_tail_integrable (rank : Nat) {s : Real} (hs : iwaniecAuxGTailStart rank ≤ s) :
    IntegrableOn (fun t : Real => iwaniecAuxG (rank + 1) (t - 1) * t / (t - 1) ^ 2)
      (Set.Ioi s) := by
  by_cases hr : Even rank
  · have hsTwo : 2 ≤ s := by simpa only [iwaniecAuxGTailStart, if_pos hr] using hs
    simpa only [iwaniecAuxG, Nat.even_add_one, hr, not_true_eq_false, if_false,
      iwaniecAuxLowerTailKernel] using! iwaniecAuxLowerTail_integrable hsTwo
  · have hsThree : 3 ≤ s := by simpa only [iwaniecAuxGTailStart, if_neg hr] using hs
    simpa only [iwaniecAuxG, Nat.even_add_one, hr, not_false_eq_true, if_true,
      iwaniecAuxUpperTailKernel] using! iwaniecAuxUpperTail_integrable hsThree

/-- The paper's two auxiliary integral equations, with both parity and
their different lower endpoint restrictions retained literally. -/
theorem iwaniecAuxG_tail (rank : Nat) {s : Real} (hs : iwaniecAuxGTailStart rank ≤ s) :
    iwaniecAuxG rank s =
      ∫ t in Set.Ioi s, iwaniecAuxG (rank + 1) (t - 1) * t / (t - 1) ^ 2 := by
  by_cases hr : Even rank
  · have hsTwo : 2 ≤ s := by simpa only [iwaniecAuxGTailStart, if_pos hr] using hs
    simpa only [iwaniecAuxG, Nat.even_add_one, hr, not_true_eq_false, if_true, if_false,
      iwaniecAuxLowerTailKernel] using iwaniecAuxLower_tail hsTwo
  · have hsThree : 3 ≤ s := by simpa only [iwaniecAuxGTailStart, if_neg hr] using hs
    simpa only [iwaniecAuxG, Nat.even_add_one, hr, not_false_eq_true, if_true, if_false,
      iwaniecAuxUpperTailKernel] using iwaniecAuxUpper_tail hsThree

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQHarmonic -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperCutoff_prime_square_lt {level s : Real} (hy : 1 < level) (hs : 2 ≤ s)
    {p : Nat} (hp : p ∈ iwaniecStrictPrimePool (Real.exp (Real.log level / s))) : (p : Real) ^ 2 < level := by
  have hcutoff := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Real.log_pos hy).le (by norm_num : (0 : Real) < 2) hs)
  have hlt := (mem_iwaniecStrictPrimePool.mp hp).2.trans_le hcutoff
  have hpow := pow_lt_pow_left₀ hlt (Nat.cast_nonneg p : (0 : Real) ≤ p) (by norm_num : (2 : Nat) ≠ 0)
  have hroot : (Real.exp (Real.log level / 2)) ^ 2 = level := by
    simpa only [Nat.cast_ofNat] using iwaniec_exp_log_div_nat_pow (zero_lt_one.trans hy) (by norm_num : 0 < (2 : Nat))
  rwa [hroot] at hpow

theorem iwaniecStoppedWordSupport_even_product {level z : Real} (hy : 1 < level)
    (hcutoff : ∀ p ∈ iwaniecStrictPrimePool z, (p : Real) ^ 2 < level) (rank : Nat)
    (word : List Nat) (hw : word ∈ iwaniecStoppedWordSupport 0 level z rank) : (word.prod : Real) < level := by
  have hd := iwaniecStoppedWordSupport_data hw
  have hp : ∀ p ∈ word, 0 < p := fun p h => (hd.1 p h).1.pos
  have hsq : ∀ p ∈ word, (p : Real) ^ 2 < level := fun p h => hcutoff p (mem_iwaniecStrictPrimePool.mpr (hd.1 p h))
  exact (iwaniecCubicStoppedWord_product_bounds word hp hd.2.1 level hy).1 hd.2.2 hsq

theorem iwaniecStoppedWordSupport_odd_product {level z : Real} (hy : 1 < level)
    (hcutoff : ∀ p ∈ iwaniecStrictPrimePool z, (p : Real) ^ 3 < level) (rank : Nat)
    (word : List Nat) (hw : word ∈ iwaniecStoppedWordSupport 1 level z rank) : (word.prod : Real) < level := by
  have hd := iwaniecStoppedWordSupport_data hw
  have hp : ∀ p ∈ word, 0 < p := fun p h => (hd.1 p h).1.pos
  have hc : ∀ p ∈ word, (p : Real) ^ 3 < level := fun p h => hcutoff p (mem_iwaniecStrictPrimePool.mpr (hd.1 p h))
  exact (iwaniecCubicStoppedWord_product_bounds word hp hd.2.1 level hy).2 hd.2.2 hc

/-- Source equation (4.8), with the actual Q mass. Every product and
weight premise of the generic harmonic comparison is discharged here. -/
theorem iwaniecPaperQ_add_one_le_harmonic (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : iwaniecAuxGStart rank ≤ s) :
    iwaniecPaperQ rank level s + 1 ≤ (harmonic (Nat.floor level) : Real) := by
  by_cases hr : Even rank
  · have hs2 : 2 ≤ s := by simpa only [iwaniecAuxGStart, if_pos hr] using hs
    rw [iwaniecPaperQ_even_eq_partial hr]
    apply iwaniecStoppedPartial_add_one_le_harmonic 0 rank hy
    exact iwaniecStoppedWordSupport_even_product hy
      (fun p hp => iwaniecPaperCutoff_prime_square_lt hy hs2 hp) rank
  · rw [iwaniecPaperQ_odd_eq_partial hr]
    apply iwaniecStoppedPartial_add_one_le_harmonic 1 rank hy
    exact iwaniecStoppedWordSupport_odd_product hy
      (fun p hp => iwaniecPaperCutoff_prime_cube_lt hy (le_max_left 3 s) hp) rank

theorem iwaniecPaperQ_lt_harmonic (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : iwaniecAuxGStart rank ≤ s) :
    iwaniecPaperQ rank level s < (harmonic (Nat.floor level) : Real) := by
  have hh := iwaniecPaperQ_add_one_le_harmonic rank hy hs
  linarith

theorem iwaniecPaperQ_lt_one_add_log (rank : Nat) {level s : Real}
    (hy : 1 < level) (hs : iwaniecAuxGStart rank ≤ s) :
    iwaniecPaperQ rank level s < 1 + Real.log level :=
  (iwaniecPaperQ_lt_harmonic rank hy hs).trans_le (harmonic_floor_le_one_add_log level hy.le)

theorem iwaniecPaperQ_bounded_level_log_bound (rank : Nat) {level Y s : Real}
    (hy : 1 < level) (hY : level ≤ Y) (hs : iwaniecAuxGStart rank ≤ s) :
    iwaniecPaperQ rank level s < 1 + Real.log Y := by
  have hh := iwaniecPaperQ_lt_one_add_log rank hy hs
  have hlog := Real.log_le_log (zero_lt_one.trans hy) hY
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.IwaniecPaperQPositiveParameter -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section


theorem iwaniecPaperStoppedPartial_zero_of_pool (offset : Nat) (level z : Real) (rank : Nat)
    (hpool : iwaniecStrictPrimePool z = ∅) : iwaniecPaperStoppedPartial offset level z rank = 0 := by
  simp [iwaniecPaperStoppedPartial, iwaniecCubicRealThresholdPartial, hpool, iwaniecDescendingFactors]

theorem iwaniecPaperQ_zero_of_cutoff (rank : Nat) {level s : Real} (hy : 1 < level)
    (hs : iwaniecAuxGStart rank ≤ s) (hcutoff : Real.exp (Real.log level / s) ≤ 2) :
    iwaniecPaperQ rank level s = 0 := by
  have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
  have hs0 : 0 < s := by linarith
  by_cases hr : Even rank
  · rw [iwaniecPaperQ_even_eq_partial hr]
    exact iwaniecPaperStoppedPartial_zero_of_pool _ _ _ _ (iwaniecStrictPrimePool_eq_empty hcutoff)
  · rw [iwaniecPaperQ_odd_eq_partial hr]
    have hcap : Real.exp (Real.log level / max 3 s) ≤ 2 :=
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Real.log_pos hy).le hs0 (le_max_right 3 s))).trans hcutoff
    exact iwaniecPaperStoppedPartial_zero_of_pool _ _ _ _ (iwaniecStrictPrimePool_eq_empty hcap)

/-- The parameter bound used in source (4.8), derived from a genuinely
nonempty prime carrier. The empty stopped mass is handled separately. -/
theorem iwaniecPaperQ_positive_parameter (rank : Nat) {level s : Real} (hy : 1 < level)
    (hs : iwaniecAuxGStart rank ≤ s) (hQ : 0 < iwaniecPaperQ rank level s) : s < 2 * Real.log level := by
  have hstart : 1 ≤ iwaniecAuxGStart rank := by unfold iwaniecAuxGStart; split <;> norm_num
  have hs0 : 0 < s := by linarith
  have hcutoff : 2 < Real.exp (Real.log level / s) := by
    by_contra hn
    have hz := iwaniecPaperQ_zero_of_cutoff rank hy hs (le_of_not_gt hn)
    rw [hz] at hQ
    linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : Real) < 2) hcutoff
  rw [Real.log_exp] at hlog
  have hmul := (lt_div_iff₀ hs0).mp hlog
  have hhalf := mul_le_mul_of_nonneg_right iwaniec_half_le_log_two hs0.le
  nlinarith only [hmul, hhalf]

theorem iwaniecPaperQ_positive_bounded_parameter (rank : Nat) {level Y s : Real} (hy : 1 < level)
    (hY : level ≤ Y) (hs : iwaniecAuxGStart rank ≤ s) (hQ : 0 < iwaniecPaperQ rank level s) :
    s < 2 * Real.log Y := by
  have hh := iwaniecPaperQ_positive_parameter rank hy hs hQ
  have hlog := Real.log_le_log (zero_lt_one.trans hy) hY
  linarith

end

end Erdos1212Kernel
end
