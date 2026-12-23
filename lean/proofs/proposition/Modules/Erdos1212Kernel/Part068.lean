import Erdos1212Kernel.Part000
import Erdos1212Kernel.Part004
import Erdos1212Kernel.Part067
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/- Erdos1212Kernel.AlgebraicCorridorComplexRootProximity -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

theorem multiset_const_pow_lt_prod_of_forall
    {α : Type*} (s : Multiset α) (f : α → ℝ) {r : ℝ}
    (hr : 0 < r) (hs : s ≠ 0) (h : ∀ a ∈ s, r < f a) :
    r ^ s.card < (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
      by_cases hs0 : s = 0
      · subst s
        simpa using h a (Multiset.mem_cons_self a 0)
      · have ha : r < f a := h a (Multiset.mem_cons_self a s)
        have htail : r ^ s.card < (s.map f).prod :=
          ih hs0 (fun b hb => h b (Multiset.mem_cons_of_mem hb))
        have htailPos : 0 < (s.map f).prod := (pow_pos hr _).trans htail
        have hmul := mul_lt_mul htail ha.le hr htailPos.le
        simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hmul

theorem exists_complex_root_norm_sub_le_rpow
    (p : Polynomial ℂ) (hp : p ≠ 0) (hdegree : 0 < p.natDegree)
    (x : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlead : 1 ≤ ‖p.leadingCoeff‖) (heval : ‖p.eval x‖ ≤ ε) :
    ∃ β ∈ p.roots,
      ‖x - β‖ ≤ ε ^ ((p.natDegree : ℝ)⁻¹) := by
  let r : ℝ := ε ^ ((p.natDegree : ℝ)⁻¹)
  by_cases hε0 : ε = 0
  · subst ε
    have heval0 : p.eval x = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm heval (norm_nonneg _)
    refine ⟨x, (Polynomial.mem_roots hp).mpr heval0, ?_⟩
    simp only [sub_self, norm_zero]
    exact Real.rpow_nonneg (by norm_num) _
  by_contra hnot
  push_neg at hnot
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hroots : p.roots ≠ 0 := by
    intro hz
    rw [hz] at hcard
    simp at hcard
    omega
  have hr : 0 < r := by
    dsimp [r]
    exact Real.rpow_pos_of_pos (lt_of_le_of_ne hε (Ne.symm hε0)) _
  have hprod := multiset_const_pow_lt_prod_of_forall p.roots
    (fun β : ℂ => ‖x - β‖) hr hroots (fun β hβ => hnot β hβ)
  have hrpow : r ^ p.natDegree = ε := by
    dsimp [r]
    exact Real.rpow_inv_natCast_pow hε hdegree.ne'
  rw [hcard, hrpow] at hprod
  have hright : (p.roots.map fun β : ℂ => ‖x - β‖).prod =
      ‖(p.roots.map fun β : ℂ => x - β).prod‖ := by
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
  rw [hright] at hprod
  have hevalEq := hsplits.eval_eq_prod_roots x
  have hevalNorm : ‖p.eval x‖ = ‖p.leadingCoeff‖ *
      ‖(p.roots.map fun β : ℂ => x - β).prod‖ := by
    rw [hevalEq, norm_mul]
  have hstrict : ε < ‖p.eval x‖ := by
    rw [hevalNorm]
    exact hprod.trans_le (le_mul_of_one_le_left (norm_nonneg _) hlead)
  linarith

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorHomogeneousEvaluation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

theorem corridorTopPolynomial_eval_mul_pow
    (F : MvPolynomial (Fin 2) ℤ) {x y : ℕ} (hy : 0 < y) :
    (Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)).eval
          ((x : ℝ) / (y : ℝ)) * (y : ℝ) ^ F.totalDegree =
      MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
        (MvPolynomial.map (Int.castRingHom ℝ)
          (MvPolynomial.homogeneousComponent F.totalDegree F)) := by
  let p : Polynomial ℝ :=
    Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)
  have hpDegree : p.natDegree ≤ F.totalDegree := by
    dsimp [p]
    exact Polynomial.natDegree_map_le.trans
      (corridorTopPolynomial_natDegree_le F)
  have heval := Polynomial.eval_homogenize hpDegree
    ![(x : ℝ), (y : ℝ)] (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact_mod_cast hy.ne')
  have hhom : p.homogenize F.totalDegree =
      MvPolynomial.map (Int.castRingHom ℝ)
        (MvPolynomial.homogeneousComponent F.totalDegree F) := by
    dsimp [p]
    rw [Polynomial.homogenize_map,
      corridorTopPolynomial_homogenize_eq]
  rw [hhom] at heval
  simpa [p] using heval.symm

theorem corridorMappedLower_add_top
    (F : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.map (Int.castRingHom ℝ) (corridorLowerPolynomial F) +
        MvPolynomial.map (Int.castRingHom ℝ)
          (MvPolynomial.homogeneousComponent F.totalDegree F) =
      MvPolynomial.map (Int.castRingHom ℝ) F := by
  unfold corridorLowerPolynomial
  simp

theorem corridorTopPolynomial_eval_abs_eq_lower_div
    (F : MvPolynomial (Fin 2) ℤ) {x y : ℕ} (hy : 0 < y)
    (hzero : MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0) :
    |(Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)).eval
        ((x : ℝ) / (y : ℝ))| =
      |((MvPolynomial.eval ![(x : ℤ), (y : ℤ)]
        (corridorLowerPolynomial F) : ℤ) : ℝ)| /
        (y : ℝ) ^ F.totalDegree := by
  have hscale := corridorTopPolynomial_eval_mul_pow F (x := x) hy
  have hmapZero : MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
      (MvPolynomial.map (Int.castRingHom ℝ) F) = 0 := by
    have hmap := MvPolynomial.map_eval (Int.castRingHom ℝ)
      ![(x : ℤ), (y : ℤ)] F
    have hcoords : (((Int.castRingHom ℝ : ℤ →+* ℝ) : ℤ → ℝ) ∘
        ![(x : ℤ), (y : ℤ)]) = ![(x : ℝ), (y : ℝ)] := by
      funext i
      fin_cases i <;> simp
    rw [hcoords] at hmap
    rw [hzero, map_zero] at hmap
    simpa using hmap.symm
  have hsplit := congrArg
    (MvPolynomial.eval ![(x : ℝ), (y : ℝ)])
    (corridorMappedLower_add_top F)
  simp only [map_add] at hsplit
  have htop : MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
      (MvPolynomial.map (Int.castRingHom ℝ)
        (MvPolynomial.homogeneousComponent F.totalDegree F)) =
      -MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
        (MvPolynomial.map (Int.castRingHom ℝ)
          (corridorLowerPolynomial F)) := by
    linarith
  rw [htop] at hscale
  have hyPow : 0 < (y : ℝ) ^ F.totalDegree := by positivity
  have habs := congrArg abs hscale
  rw [abs_mul, abs_of_pos hyPow, abs_neg] at habs
  have hlowerMap :
      MvPolynomial.eval ![(x : ℝ), (y : ℝ)]
        (MvPolynomial.map (Int.castRingHom ℝ) (corridorLowerPolynomial F)) =
      ((MvPolynomial.eval ![(x : ℤ), (y : ℤ)]
        (corridorLowerPolynomial F) : ℤ) : ℝ) := by
    have hmap := MvPolynomial.map_eval (Int.castRingHom ℝ)
      ![(x : ℤ), (y : ℤ)] (corridorLowerPolynomial F)
    have hcoords : (((Int.castRingHom ℝ : ℤ →+* ℝ) : ℤ → ℝ) ∘
        ![(x : ℤ), (y : ℤ)]) = ![(x : ℝ), (y : ℝ)] := by
      funext i
      fin_cases i <;> simp
    rw [hcoords] at hmap
    simpa using hmap.symm
  rw [hlowerMap] at habs
  apply (eq_div_iff hyPow.ne').mpr
  exact habs

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorTopEvaluationBound -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

theorem corridorTopPolynomial_eval_abs_le_homogeneousNumerator
    {N : ℝ} (hN : 0 < N) (F : MvPolynomial (Fin 2) ℤ)
    (hm : 0 < F.totalDegree) (hdegree : F.totalDegree ≤ degree N)
    (hheight : corridorPolynomialHeight F ≤ height N)
    {x y : ℕ} (hy : 0 < y) (hxTwo : (x : ℝ) ≤ 2 * (y : ℝ))
    (hyLower : N / 2 ≤ (y : ℝ))
    (hzero : MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0) :
    |(Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)).eval
        ((x : ℝ) / (y : ℝ))| ≤ homogeneousNumerator N / N := by
  let lowerF := corridorLowerPolynomial F
  let m := F.totalDegree
  have hmPos : 0 < m := hm
  have hmOne : 1 ≤ m := hm
  have hlowerDegree : lowerF.totalDegree ≤ m - 1 := by
    exact corridorLowerPolynomial_totalDegree_le_pred F
  have hX : (1 : ℝ) ≤ 2 * (y : ℝ) := by
    have hyOne : (1 : ℝ) ≤ y := by exact_mod_cast hy
    nlinarith
  have hcoords : ∀ k : Fin 2,
      |(![(x : ℤ), (y : ℤ)] k : ℝ)| ≤ 2 * (y : ℝ) := by
    intro k
    fin_cases k
    · change |(x : ℝ)| ≤ 2 * (y : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg x)]
      exact hxTwo
    · change |(y : ℝ)| ≤ 2 * (y : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg y)]
      nlinarith
  have heval := corridor_polynomial_eval_abs_le lowerF hlowerDegree hX
    ![(x : ℤ), (y : ℤ)] hcoords
  have hmArith : m - 1 + 2 = m + 1 := by omega
  rw [hmArith] at heval
  have hlowerHeight : corridorPolynomialHeight lowerF ≤ height N :=
    (corridorLowerPolynomial_height_le F).trans hheight
  have hchoose : (m + 1).choose 2 ≤ (degree N + 2).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hchooseScale : ((m + 1).choose 2 : ℝ) ≤ (rows N : ℝ) + 1 := by
    have hchooseR : ((m + 1).choose 2 : ℝ) ≤
        ((degree N + 2).choose 2 : ℝ) := by exact_mod_cast hchoose
    have hrows := congrArg (fun n : ℕ => (n : ℝ))
      (corridorInterpolationRowCount_succ (degree N))
    push_cast at hrows
    calc
      ((m + 1).choose 2 : ℝ) ≤
          ((degree N + 2).choose 2 : ℝ) := hchooseR
      _ = (corridorInterpolationRowCount (degree N) : ℝ) + 1 := hrows.symm
      _ = (rows N : ℝ) + 1 := rfl
  have hpowTwo : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ degree N := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hheightR : (corridorPolynomialHeight lowerF : ℝ) ≤
      (height N : ℝ) := by exact_mod_cast hlowerHeight
  have hyRPos : (0 : ℝ) < y := by exact_mod_cast hy
  have hpowEq : (2 * (y : ℝ)) ^ (m - 1) / (y : ℝ) ^ m =
      (2 : ℝ) ^ (m - 1) / (y : ℝ) := by
    rw [mul_pow]
    field_simp [pow_ne_zero _ hyRPos.ne']
    rw [pow_sub_one_mul hm.ne']
  have hscaled :
      (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 * (y : ℝ)) ^ (m - 1)) /
          (y : ℝ) ^ m ≤
        homogeneousNumerator N / N := by
    rw [show (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 * (y : ℝ)) ^ (m - 1)) /
          (y : ℝ) ^ m =
        ((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          ((2 * (y : ℝ)) ^ (m - 1) / (y : ℝ) ^ m) by ring,
      hpowEq]
    rw [show ((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          ((2 : ℝ) ^ (m - 1) / (y : ℝ)) =
        (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 : ℝ) ^ (m - 1)) / (y : ℝ) by ring]
    apply (div_le_div_iff₀ hyRPos hN).mpr
    unfold homogeneousNumerator
    have hNtwoY : N ≤ 2 * (y : ℝ) := by linarith
    have hleftNonneg : 0 ≤ ((m + 1).choose 2 : ℝ) *
        (corridorPolynomialHeight lowerF : ℝ) * (2 : ℝ) ^ (m - 1) := by
      positivity
    have hrightNonneg : 0 ≤ 2 * ((rows N : ℝ) + 1) *
        (2 : ℝ) ^ degree N * (height N : ℝ) := by positivity
    calc
      (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 : ℝ) ^ (m - 1)) * N ≤
        (((m + 1).choose 2 : ℝ) *
          (corridorPolynomialHeight lowerF : ℝ) *
          (2 : ℝ) ^ (m - 1)) * (2 * (y : ℝ)) :=
        mul_le_mul_of_nonneg_left hNtwoY hleftNonneg
      _ ≤ (((rows N : ℝ) + 1) * (height N : ℝ) *
          (2 : ℝ) ^ degree N) * (2 * (y : ℝ)) := by
        gcongr
      _ = (2 * ((rows N : ℝ) + 1) * (2 : ℝ) ^ degree N *
          (height N : ℝ)) * (y : ℝ) := by ring
  rw [corridorTopPolynomial_eval_abs_eq_lower_div F hy hzero]
  dsimp [lowerF, m] at heval hscaled ⊢
  exact (div_le_div_of_nonneg_right heval (pow_nonneg hyRPos.le _)).trans hscaled

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorAvoidanceBasics -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale

noncomputable section

open Filter

theorem totalDegree_pos_of_nonzero_eval_zero
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0)
    {x y : ℕ} (hzero : MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0) :
    0 < F.totalDegree := by
  by_contra hnot
  have hdegree : F.totalDegree = 0 := Nat.eq_zero_of_not_pos hnot
  have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegree
  rw [hconst, MvPolynomial.eval_C] at hzero
  apply hF
  rw [hconst, hzero]
  exact MvPolynomial.C_0

theorem eventually_topPolynomial_eval_abs_le_root_error :
    ∀ᶠ N : ℝ in atTop, ∀ (F : MvPolynomial (Fin 2) ℤ), F ≠ 0 →
      F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      ∀ {x y : ℕ}, 0 < y → (x : ℝ) ≤ 2 * (y : ℝ) →
      N / 2 ≤ (y : ℝ) →
      MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0 →
      |(Polynomial.map (Int.castRingHom ℝ) (corridorTopPolynomial F)).eval
          ((x : ℝ) / (y : ℝ))| ≤ N ^ ((-1 : ℝ) / 2) := by
  filter_upwards [eventually_low_degree_error_le, eventually_large_domain] with N hscale hdom
  intro F hF hdegree hheight x y hy hxTwo hyLower hzero
  exact (corridorTopPolynomial_eval_abs_le_homogeneousNumerator
    (zero_lt_one.trans hdom.1)
    F (totalDegree_pos_of_nonzero_eval_zero F hF hzero) hdegree hheight
    hy hxTwo hyLower hzero).trans hscale

theorem eventually_root_error_lt_one :
    ∀ᶠ N : ℝ in atTop, N ^ ((-1 : ℝ) / 2) < 1 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  rw [← Real.rpow_zero N]
  exact Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)

theorem corridorTopPolynomial_natDegree_pos_of_small_eval
    {N : ℝ} (hN : N ^ ((-1 : ℝ) / 2) < 1)
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) {t : ℝ}
    (heval : |(Polynomial.map (Int.castRingHom ℝ)
      (corridorTopPolynomial F)).eval t| ≤ N ^ ((-1 : ℝ) / 2)) :
    0 < (corridorTopPolynomial F).natDegree := by
  by_contra hnot
  have hdegree : (corridorTopPolynomial F).natDegree = 0 :=
    Nat.eq_zero_of_not_pos hnot
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdegree
  have hpz : corridorTopPolynomial F ≠ 0 := corridorTopPolynomial_ne_zero F hF
  have hc0 : c ≠ 0 := by
    intro hz
    apply hpz
    rw [← hc, hz, Polynomial.C_0]
  have hcOne : (1 : ℝ) ≤ |(c : ℤ)| := by exact_mod_cast Int.one_le_abs hc0
  have hevalC : |(Polynomial.map (Int.castRingHom ℝ)
      (corridorTopPolynomial F)).eval t| = |(c : ℤ)| := by
    rw [← hc]
    simp
  rw [hevalC] at heval
  linarith

/-- The exact univariate witness in the first half of Lemma 6.1. -/
theorem eventually_exists_topPolynomial_small_value :
    ∀ᶠ N : ℝ in atTop, ∀ (F : MvPolynomial (Fin 2) ℤ), F ≠ 0 →
      F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      ∀ {x y : ℕ}, 0 < y → (x : ℝ) ≤ 2 * (y : ℝ) →
      N / 2 ≤ (y : ℝ) →
      MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0 →
      ∃ p : Polynomial ℤ,
        p = corridorTopPolynomial F ∧ p ≠ 0 ∧ 0 < p.natDegree ∧
        p.natDegree ≤ degree N ∧
        (Polynomial.map (Int.castRingHom ℝ) p ∈
          nonzeroBoundedIntegerPolynomialFamily (degree N) (height N)) ∧
        |(Polynomial.map (Int.castRingHom ℝ) p).eval
          ((x : ℝ) / (y : ℝ))| ≤ N ^ ((-1 : ℝ) / 2) := by
  filter_upwards [eventually_topPolynomial_eval_abs_le_root_error,
    eventually_root_error_lt_one] with N hsmall herror
  intro F hF hd hh x y hy hx hyl hz
  have heval := hsmall F hF hd hh hy hx hyl hz
  exact ⟨corridorTopPolynomial F, rfl, corridorTopPolynomial_ne_zero F hF,
    corridorTopPolynomial_natDegree_pos_of_small_eval herror F hF heval,
    (corridorTopPolynomial_natDegree_le F).trans hd,
    corridorTopPolynomial_mem_family hF hd hh, heval⟩

end

end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorIntegerRoot -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

theorem integerPolynomial_complex_leadingCoeff_norm_ge_one
    (p : Polynomial ℤ) (hp : p ≠ 0) :
    1 ≤ ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
  rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
  have h := Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hr : (1 : ℝ) ≤ |(p.leadingCoeff : ℝ)| := by exact_mod_cast h
  simpa using hr

theorem integerPolynomial_exists_close_complex_root
    (p : Polynomial ℤ) (hp : p ≠ 0) (hd : 0 < p.natDegree)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (heval : |(p.map (Int.castRingHom ℝ)).eval t| ≤ ε) :
    ∃ β ∈ (p.map (Int.castRingHom ℂ)).roots,
      ‖(t : ℂ) - β‖ ≤ ε ^ ((p.natDegree : ℝ)⁻¹) := by
  have hpc : p.map (Int.castRingHom ℂ) ≠ 0 := by
    intro hz
    apply hp
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    simpa using hz
  have hdc : (p.map (Int.castRingHom ℂ)).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  have heq : (p.map (Int.castRingHom ℂ)).eval (t : ℂ) =
      (((p.map (Int.castRingHom ℝ)).eval t : ℝ) : ℂ) := by
    clear hp hd heval hpc hdc
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simp [ihp, ihq]
    | monomial n a => simp
  have hevalC : ‖(p.map (Int.castRingHom ℂ)).eval (t : ℂ)‖ ≤ ε := by
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact heval
  have hroot := exists_complex_root_norm_sub_le_rpow
    (p.map (Int.castRingHom ℂ)) hpc (by rwa [hdc]) (t : ℂ) hε
    (integerPolynomial_complex_leadingCoeff_norm_ge_one p hp) hevalC
  simpa only [hdc] using hroot

namespace CorridorScale

theorem eventually_integerPolynomial_close_root_rho :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ p : Polynomial ℤ,
      p ≠ 0 → 0 < p.natDegree → p.natDegree ≤ degree N →
      ∀ t : ℝ, |(p.map (Int.castRingHom ℝ)).eval t| ≤ N ^ ((-1 : ℝ) / 2) →
      ∃ β ∈ (p.map (Int.castRingHom ℂ)).roots,
        ‖(t : ℂ) - β‖ ≤ rho N ^ 2 := by
  filter_upwards [eventually_large_domain, eventually_root_error_le_rho_sq]
    with N hdom hscale
  intro p hp hpd hdeg t heval
  have hN : 0 < N := zero_lt_one.trans hdom.1
  obtain ⟨β, hβ, hnear⟩ := integerPolynomial_exists_close_complex_root
    p hp hpd t (Real.rpow_nonneg hN.le _) heval
  refine ⟨β, hβ, hnear.trans (le_trans ?_ hscale)⟩
  rw [← Real.rpow_mul hN.le]
  apply Real.rpow_le_rpow_of_exponent_le hdom.1.le
  have hpPos : (0 : ℝ) < p.natDegree := by exact_mod_cast hpd
  have hdPos : (0 : ℝ) < degree N := by exact_mod_cast hpd.trans_le hdeg
  have hdegR : (p.natDegree : ℝ) ≤ degree N := by exact_mod_cast hdeg
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 < 2 * (p.natDegree : ℝ))
    (show 2 * (p.natDegree : ℝ) ≤ 2 * (degree N : ℝ) by linarith)
  convert neg_le_neg hdiv using 1 <;> ring

theorem eventually_zero_near_direction_mem_exceptional :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ (F : MvPolynomial (Fin 2) ℤ),
      F ≠ 0 → F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      ∀ (x y : ℕ) (α : ℝ), 0 < y → (x : ℝ) ≤ 2 * (y : ℝ) →
      N / 2 ≤ (y : ℝ) → |(x : ℝ) / (y : ℝ) - α| ≤ rho N →
      MvPolynomial.eval ![(x : ℤ), (y : ℤ)] F = 0 →
      α ∈ algebraicCorridorExceptionalSet N := by
  have hrho := rho_tendsto_zero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_exists_topPolynomial_small_value,
    eventually_integerPolynomial_close_root_rho, hrho] with N hpoly hroot hrho
  intro F hF hd hh x y α hy hx hyl hα hz
  obtain ⟨p, hpEq, hp, hpd, hdeg, hfamily, heval⟩ :=
    hpoly F hF hd hh hy hx hyl hz
  obtain ⟨β, hβ, hnear⟩ := hroot p hp hpd hdeg ((x : ℝ) / (y : ℝ)) heval
  have hmap : (p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) =
      p.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  have hβ' : β ∈ ((p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).roots := by
    rwa [hmap]
  apply complex_root_realPart_mem_exceptional hfamily hβ'
  have hre : |(x : ℝ) / (y : ℝ) - β.re| ≤ rho N ^ 2 := by
    have h := Complex.abs_re_le_norm ((((x : ℝ) / (y : ℝ) : ℝ) : ℂ) - β)
    simpa using h.trans hnear
  have hα' : |α - (x : ℝ) / (y : ℝ)| ≤ rho N := by
    simpa only [abs_sub_comm] using hα
  have htri := abs_add_le (α - (x : ℝ) / (y : ℝ))
    ((x : ℝ) / (y : ℝ) - β.re)
  have hrpos : 0 < rho N := Real.exp_pos _
  have hsum : |α - β.re| ≤ rho N + rho N ^ 2 := by
    rw [sub_add_sub_cancel] at htri
    linarith
  exact hsum.trans_lt (by nlinarith)

end CorridorScale

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorTarget -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

open Filter MeasureTheory

/-!
Literal formal statement of Theorem 1.1 of the published paper.
This module states the target; it does not assert a proof of it.
The historical Erdos1212FullClose proposition is weaker, so it is not used
as a replacement for the simple-ray and limiting-direction conclusion.
-/

def algebraicCorridorSlopeInterval : Set ℝ :=
  Set.Ioo (4 / 3 : ℝ) (5 / 3 : ℝ)

def AlgebraicCorridorRayAt (α : ℝ) : Prop :=
  ∃ P : ℕ → LatticePoint,
    Function.Injective P ∧
    (∀ n, SafePoint (P n)) ∧
    (∀ n, Adjacent (P n) (P (n + 1))) ∧
    Tendsto (fun n => (P n).x / ((P n).y : ℝ)) atTop (nhds α)

def AlgebraicCorridorPaperStatement : Prop :=
  ∀ᵐ α : ℝ ∂(volume.restrict algebraicCorridorSlopeInterval),
    AlgebraicCorridorRayAt α

/-- The almost-everywhere target is on a positive-measure real interval, not an empty nat-division interval. -/
theorem algebraicCorridorSlopeInterval_volume_pos :
    0 < volume algebraicCorridorSlopeInterval := by
  norm_num [algebraicCorridorSlopeInterval, Real.volume_Ioo]

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorDirectionAvoidance -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel.CorridorScale
noncomputable section
open Filter MeasureTheory

/-- The paper's closed lattice corridor, with real coordinate bounds. -/
def directionCorridor (N α : ℝ) (p : LatticePoint) : Prop :=
  N / 2 ≤ (p.x : ℝ) ∧ (p.x : ℝ) ≤ 4 * N ∧
  N / 2 ≤ (p.y : ℝ) ∧ (p.y : ℝ) ≤ 4 * N ∧
  |(p.x : ℝ) / (p.y : ℝ) - α| ≤ rho N

def DirectionAvoidance (N α : ℝ) : Prop :=
  ∀ p : LatticePoint, directionCorridor N α p →
    ∀ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 →
      F.totalDegree ≤ degree N → corridorPolynomialHeight F ≤ height N →
      MvPolynomial.eval ![(p.x : ℤ), (p.y : ℤ)] F ≠ 0

theorem eventually_directionAvoidance_of_not_mem :
    ∀ᶠ N : ℝ in atTop, ∀ α ∈ algebraicCorridorSlopeInterval,
      α ∉ algebraicCorridorExceptionalSet N → DirectionAvoidance N α := by
  have hrho := rho_tendsto_zero.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))
  filter_upwards [eventually_large_domain, hrho,
    eventually_zero_near_direction_mem_exceptional] with N hdom hrho hzero
  intro α hα hnot p hp F hF hd hh hz
  have hαUpper : α < 5 / 3 := hα.2
  have hyR : (0 : ℝ) < p.y := lt_of_lt_of_le (by linarith [hdom.1]) hp.2.2.1
  have hy : 0 < p.y := by exact_mod_cast hyR
  have hratio : (p.x : ℝ) / (p.y : ℝ) ≤ 2 := by
    have h := (abs_le.mp hp.2.2.2.2).2
    linarith
  have hx : (p.x : ℝ) ≤ 2 * (p.y : ℝ) := (div_le_iff₀ hyR).mp hratio
  exact hnot (hzero F hF hd hh p.x p.y α hy hx hp.2.2.1 hp.2.2.2.2 hz)

theorem ae_eventually_directionAvoidance :
    ∀ᵐ α : ℝ ∂volume.restrict algebraicCorridorSlopeInterval,
      ∀ᶠ j : ℕ in atTop, DirectionAvoidance (dyadicScale j) α := by
  have hdyadic : Tendsto dyadicScale atTop atTop := by
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hscale := hdyadic.eventually eventually_directionAvoidance_of_not_mem
  have hae := ae_eventually_outside_dyadic_algebraicCorridorExceptionalSet
  have haeRestricted : ∀ᵐ α : ℝ ∂volume.restrict algebraicCorridorSlopeInterval,
      ∀ᶠ j : ℕ in atTop, α ∉ algebraicCorridorExceptionalSet (dyadicScale j) :=
    ae_restrict_of_ae hae
  filter_upwards [haeRestricted, ae_restrict_mem (by
    exact measurableSet_Ioo : MeasurableSet algebraicCorridorSlopeInterval)]
    with α hα hmem
  filter_upwards [hscale, hα] with j hj hnot
  exact hj α hmem hnot

theorem eventually_no_bad_vertical_crossing_of_directionAvoidance :
    ∀ᶠ N : ℝ in atTop, ∀ α : ℝ, DirectionAvoidance N α →
      ∀ {lower T : ℕ} {start finish : LatticePoint}
        (walk : starLatticeGraph.Walk start finish),
        Nat.floor (N / 2) ≤ lower → lower + T - 1 ≤ Nat.floor (4 * N) →
        N ^ (9 / 10 : ℝ) ≤ (T : ℝ) →
        start.y ≤ lower → lower + T - 1 ≤ finish.y →
        (∀ p, p ∈ walk.support → directionCorridor N α p) →
        ¬(∀ p, p ∈ walk.support → CorridorBad p) := by
  filter_upwards [eventually_bad_vertical_crossing_algebraic_point,
    eventually_ge_atTop (8 : ℝ)] with N hcross hN
  intro α havoid lower T start finish walk hl hu hT hs hf hcorr hbad
  have hcoords : ∀ p, p ∈ walk.support → 1 < p.x ∧ 1 < p.y := by
    intro p hp
    have h := hcorr p hp
    have hx : (1 : ℝ) < p.x := by linarith [h.1]
    have hy : (1 : ℝ) < p.y := by linarith [h.2.2.1]
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
  have hxl : ∀ p, p ∈ walk.support → Nat.floor (N / 2) ≤ p.x := by
    intro p hp
    have h := hcorr p hp
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ N / 2)).trans h.1
  have hbox : ∀ p, p ∈ walk.support →
      p.x ≤ Nat.floor (4 * N) ∧ p.y ≤ Nat.floor (4 * N) := by
    intro p hp
    have h := hcorr p hp
    exact ⟨Nat.le_floor h.2.1, Nat.le_floor h.2.2.2.1⟩
  obtain ⟨base, hb, F, hF, hd, hz, hh⟩ :=
    hcross walk hl hu hT hs hf hcoords hxl hbad hbox
  apply havoid base (hcorr base hb) F hF hd hh
  have hroot : corridorRoot base = ![(base.x : ℤ), (base.y : ℤ)] := by
    funext k
    fin_cases k <;> rfl
  rwa [hroot] at hz

end
end Erdos1212Kernel.CorridorScale
end

/- Erdos1212Kernel.AlgebraicCorridorRectangleReachability -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

structure CorridorRectangle where
  left : ℕ
  right : ℕ
  bottom : ℕ
  top : ℕ
  horizontal : left ≤ right
  vertical : bottom ≤ top

def CorridorRectangle.Contains (R : CorridorRectangle) (p : LatticePoint) : Prop :=
  R.left ≤ p.x ∧ p.x ≤ R.right ∧ R.bottom ≤ p.y ∧ p.y ≤ R.top

def CorridorRectangle.LeftReachable (R : CorridorRectangle) (p : LatticePoint) : Prop :=
  ∃ a : LatticePoint, a.x = R.left ∧
    ∃ w : latticeGraph.Walk a p,
      ∀ v ∈ w.support, R.Contains v ∧ SafePoint v

theorem CorridorRectangle.leftReachable_mem {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.LeftReachable p) : R.Contains p ∧ SafePoint p := by
  obtain ⟨a, ha, w, hw⟩ := hp
  exact hw p (by simpa using w.getVert_mem_support w.length)

theorem CorridorRectangle.leftReachable_of_left {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.Contains p) (hs : SafePoint p) (hl : p.x = R.left) :
    R.LeftReachable p := by
  refine ⟨p, hl, .nil, ?_⟩
  intro v hv
  have heq : v = p := by simpa using hv
  subst v
  exact ⟨hp, hs⟩

theorem CorridorRectangle.leftReachable_step {R : CorridorRectangle} {p q : LatticePoint}
    (hp : R.LeftReachable p) (hpq : Adjacent p q)
    (hq : R.Contains q) (hs : SafePoint q) : R.LeftReachable q := by
  obtain ⟨a, ha, w, hw⟩ := hp
  refine ⟨a, ha, w.concat hpq, ?_⟩
  intro v hv
  erw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
  rcases hv with hv | hv
  · exact hw v hv
  · have heq : v = q := by simpa using hv
    subst v
    exact ⟨hq, hs⟩

/-- Every in-rectangle site immediately outside the left reachable set is bad. -/
theorem CorridorRectangle.frontier_bad {R : CorridorRectangle} {p q : LatticePoint}
    (hp : R.LeftReachable p) (hpq : Adjacent p q)
    (hq : R.Contains q) (hnot : ¬R.LeftReachable q) : CorridorBad q := by
  intro hs
  exact hnot (R.leftReachable_step hp hpq hq hs)

def CorridorRectangle.SafeHorizontalCrossing (R : CorridorRectangle) : Prop :=
  ∃ a b : LatticePoint, a.x = R.left ∧ b.x = R.right ∧
    ∃ w : latticeGraph.Walk a b,
      ∀ v ∈ w.support, R.Contains v ∧ SafePoint v

theorem CorridorRectangle.safeHorizontalCrossing_iff (R : CorridorRectangle) :
    R.SafeHorizontalCrossing ↔ ∃ b : LatticePoint,
      b.x = R.right ∧ R.LeftReachable b := by
  constructor
  · rintro ⟨a, b, ha, hb, w, hw⟩
    exact ⟨b, hb, a, ha, w, hw⟩
  · rintro ⟨b, hb, a, ha, w, hw⟩
    exact ⟨a, b, ha, hb, w, hw⟩

theorem CorridorRectangle.leftReachable_finite (R : CorridorRectangle) :
    {p : LatticePoint | R.LeftReachable p}.Finite := by
  have hfinite : {p : LatticePoint | R.Contains p}.Finite := by
    let f : LatticePoint → ℕ × ℕ := fun p => (p.x, p.y)
    have hinj : Function.Injective f := by
      intro p q h
      exact LatticePoint.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    apply Set.Finite.of_finite_image (f := f) ?_ hinj.injOn
    apply (Set.toFinite (Set.Icc R.left R.right ×ˢ Set.Icc R.bottom R.top)).subset
    rintro v ⟨p, hp, rfl⟩
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
  exact hfinite.subset (fun p hp => (R.leftReachable_mem hp).1)

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorRectangleBoundary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

def CorridorRectangle.leftCells (R : CorridorRectangle) : Finset LatticePoint :=
  R.leftReachable_finite.toFinset

@[simp] theorem CorridorRectangle.mem_leftCells (R : CorridorRectangle) (p : LatticePoint) :
    p ∈ R.leftCells ↔ R.LeftReachable p := Set.Finite.mem_toFinset _

def CorridorRectangle.BoundaryDart (R : CorridorRectangle)
    (d : LatticePoint × GridDirection) : Prop :=
  d.1 ∈ R.leftCells ∧ gridStep d.1 d.2 ∉ R.leftCells

theorem CorridorRectangle.boundary_successor (R : CorridorRectangle)
    {d : LatticePoint × GridDirection} (hd : R.BoundaryDart d) :
    R.BoundaryDart (boundaryDartSuccessorRaw R.leftCells d) := by
  classical
  have hs := (R.leftReachable_mem ((R.mem_leftCells d.1).mp hd.1)).2
  by_cases hdiag : boundaryForwardDiagonal d ∈ R.leftCells
  · constructor
    · simpa [boundaryDartSuccessorRaw, hdiag] using hdiag
    · simpa [boundaryDartSuccessorRaw, hdiag,
        boundaryForwardDiagonal_step_cw hs] using hd.2
  · by_cases hside : boundaryForwardSide d ∈ R.leftCells
    · constructor
      · simpa [boundaryDartSuccessorRaw, hdiag, hside] using hside
      · simpa [boundaryDartSuccessorRaw, hdiag, hside,
          boundaryForwardSide_step_outward hs] using hdiag
    · constructor
      · simpa [boundaryDartSuccessorRaw, hdiag, hside] using hd.1
      · simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
        exact hside

theorem CorridorRectangle.boundary_predecessor_successor (R : CorridorRectangle)
    {d : LatticePoint × GridDirection} (hd : R.BoundaryDart d) :
    boundaryDartPredecessorRaw R.leftCells
      (boundaryDartSuccessorRaw R.leftCells d) = d := by
  classical
  rcases d with ⟨cell, direction⟩
  have hs := (R.leftReachable_mem ((R.mem_leftCells cell).mp hd.1)).2
  have hcell := hd.1
  have hout := hd.2
  by_cases hdiag : boundaryForwardDiagonal (cell, direction) ∈ R.leftCells
  · have hb := backwardDiagonal_after_concaveSuccessor
      (cell := cell) (direction := direction) hs
    simp [boundaryDartSuccessorRaw, hdiag, boundaryDartPredecessorRaw, hb, hcell]
  · by_cases hside : boundaryForwardSide (cell, direction) ∈ R.leftCells
    · have hb := backwardDiagonal_after_straightSuccessor
        (cell := cell) (direction := direction) hs
      have hc := backwardSide_after_straightSuccessor
        (cell := cell) (direction := direction) hs
      simp [boundaryDartSuccessorRaw, hdiag, hside,
        boundaryDartPredecessorRaw, hb, hc, hout, hcell]
    · have hb := backwardDiagonal_after_convexSuccessor
        (cell := cell) (direction := direction) hs
      have hc := backwardSide_after_convexSuccessor
        (cell := cell) (direction := direction) hs
      simp [boundaryDartSuccessorRaw, hdiag, hside,
        boundaryDartPredecessorRaw, hb, hc, hout]

theorem CorridorRectangle.boundary_outside_step (R : CorridorRectangle)
    {d : LatticePoint × GridDirection} (hd : R.BoundaryDart d) :
    StarAdjacentOrEq (boundaryDartOutside d)
      (boundaryDartOutside (boundaryDartSuccessorRaw R.leftCells d)) := by
  classical
  have hs := (R.leftReachable_mem ((R.mem_leftCells d.1).mp hd.1)).2
  by_cases hdiag : boundaryForwardDiagonal d ∈ R.leftCells
  · left
    simpa [boundaryDartOutside, boundaryDartSuccessorRaw, hdiag]
      using (boundaryForwardDiagonal_step_cw hs).symm
  · by_cases hside : boundaryForwardSide d ∈ R.leftCells
    · right
      simpa [boundaryDartOutside, boundaryDartSuccessorRaw, hdiag, hside,
        boundaryForwardSide_step_outward hs] using
        boundaryOutside_starAdjacent_forwardDiagonal hs
    · right
      simpa [boundaryDartOutside, boundaryDartSuccessorRaw, hdiag, hside] using!
        boundaryOutside_starAdjacent_forwardSide hs

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorAuxiliarySide -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

/-- The exterior left side attached in the paper's boundary-tracing argument. -/
def CorridorRectangle.AuxiliaryLeft (R : CorridorRectangle) (p : LatticePoint) : Prop :=
  p.x + 1 = R.left ∧ R.bottom ≤ p.y ∧ p.y ≤ R.top

def CorridorRectangle.AugmentedLeft (R : CorridorRectangle) (p : LatticePoint) : Prop :=
  R.AuxiliaryLeft p ∨ R.LeftReachable p

theorem CorridorRectangle.auxiliaryLeft_outside {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.AuxiliaryLeft p) : ¬R.Contains p := by
  intro h
  have hx := hp.1
  have hl := h.1
  omega

theorem CorridorRectangle.augmentedLeft_inside_iff {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.Contains p) : R.AugmentedLeft p ↔ R.LeftReachable p := by
  constructor
  · rintro (ha | hr)
    · exact False.elim (R.auxiliaryLeft_outside ha hp)
    · exact hr
  · exact Or.inr

theorem CorridorRectangle.auxiliary_adjacent_inside_left
    {R : CorridorRectangle} {p q : LatticePoint}
    (hp : R.AuxiliaryLeft p) (hq : R.Contains q) (hadj : Adjacent p q) :
    q.x = R.left := by
  have hx := hp.1
  have hqx := hq.1
  rcases hadj with h | h | h | h <;> omega

/-- An exterior neighbour within the original rectangle is bad even when its
inside neighbour lies on the auxiliary side. -/
theorem CorridorRectangle.augmented_frontier_bad
    {R : CorridorRectangle} {p q : LatticePoint}
    (hp : R.AugmentedLeft p) (hq : R.Contains q)
    (hadj : Adjacent p q) (hnot : ¬R.AugmentedLeft q) : CorridorBad q := by
  intro hs
  apply hnot
  right
  rcases hp with hp | hp
  · exact R.leftReachable_of_left hq hs
      (R.auxiliary_adjacent_inside_left hp hq hadj)
  · exact R.leftReachable_step hp hadj hq hs

theorem CorridorRectangle.augmentedLeft_finite (R : CorridorRectangle) :
    {p : LatticePoint | R.AugmentedLeft p}.Finite := by
  have haux : {p : LatticePoint | R.AuxiliaryLeft p}.Finite := by
    have hs := (Set.toFinite (Set.Icc R.bottom R.top)).image
      (fun y => (⟨R.left - 1, y⟩ : LatticePoint))
    apply hs.subset
    intro p hp
    refine ⟨p.y, ⟨hp.2.1, hp.2.2⟩, ?_⟩
    apply LatticePoint.ext
    · have hx := hp.1
      dsimp
      omega
    · rfl
  exact haux.union R.leftReachable_finite

theorem CorridorRectangle.augmentedLeft_nonempty (R : CorridorRectangle)
    (hl : 0 < R.left) : {p : LatticePoint | R.AugmentedLeft p}.Nonempty := by
  refine ⟨⟨R.left - 1, R.bottom⟩, Or.inl ?_⟩
  exact ⟨by dsimp; omega, le_rfl, R.vertical⟩

theorem CorridorRectangle.augmentedLeft_misses_right
    {R : CorridorRectangle} (hno : ¬R.SafeHorizontalCrossing)
    {p : LatticePoint} (hp : R.AugmentedLeft p) : p.x ≠ R.right := by
  intro hx
  rcases hp with ha | hr
  · have hleft := ha.1
    have hwidth := R.horizontal
    omega
  · exact hno ((R.safeHorizontalCrossing_iff).mpr ⟨p, hx, hr⟩)

theorem CorridorRectangle.auxiliary_vertical_walk (R : CorridorRectangle)
    (hl : 0 < R.left) (k : ℕ) (hk : R.bottom + k ≤ R.top) :
    ∃ w : latticeGraph.Walk
      ⟨R.left - 1, R.bottom⟩ ⟨R.left - 1, R.bottom + k⟩,
      ∀ p ∈ w.support, R.AuxiliaryLeft p := by
  induction k with
  | zero =>
    refine ⟨.nil, ?_⟩
    intro p hp
    have heq : p = ⟨R.left - 1, R.bottom⟩ := by simpa using hp
    subst p
    exact ⟨by dsimp; omega, le_rfl, R.vertical⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have hadj : Adjacent
        ⟨R.left - 1, R.bottom + k⟩ ⟨R.left - 1, R.bottom + (k + 1)⟩ := by
      exact Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩))
    refine ⟨w.concat hadj, ?_⟩
    intro p hp
    erw [SimpleGraph.Walk.support_concat, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hw p hp
    · have heq : p = ⟨R.left - 1, R.bottom + (k + 1)⟩ := by simpa using hp
      subst p
      exact ⟨by dsimp; omega, by dsimp; omega, hk⟩

theorem CorridorRectangle.augmented_root_walk (R : CorridorRectangle)
    (hl : 0 < R.left) {p : LatticePoint} (hp : R.AugmentedLeft p) :
    ∃ w : latticeGraph.Walk ⟨R.left - 1, R.bottom⟩ p,
      ∀ v ∈ w.support, R.AugmentedLeft v := by
  classical
  have hauxWalk : ∀ a : LatticePoint, R.AuxiliaryLeft a →
      ∃ w : latticeGraph.Walk ⟨R.left - 1, R.bottom⟩ a,
        ∀ v ∈ w.support, R.AugmentedLeft v := by
    intro a ha
    obtain ⟨w, hw⟩ := R.auxiliary_vertical_walk hl (a.y - R.bottom) (by
      have hb := ha.2.1
      have ht := ha.2.2
      omega)
    have heq : (⟨R.left - 1, R.bottom + (a.y - R.bottom)⟩ : LatticePoint) = a := by
      apply LatticePoint.ext <;> dsimp
      · have hx := ha.1
        omega
      · have hy := ha.2.1
        omega
    refine ⟨w.copy rfl heq, ?_⟩
    intro v hv
    exact Or.inl (hw v (by simpa using hv))
  rcases hp with hp | ⟨a, ha, w, hw⟩
  · exact hauxWalk p hp
  · have haMem := (hw a w.start_mem_support).1
    let b : LatticePoint := ⟨R.left - 1, a.y⟩
    have hb : R.AuxiliaryLeft b :=
      ⟨by dsimp [b]; omega, haMem.2.2.1, haMem.2.2.2⟩
    obtain ⟨u, hu⟩ := hauxWalk b hb
    have hba : Adjacent b a := by
      left
      constructor
      · dsimp [b]
        omega
      · rfl
    refine ⟨(u.concat hba).append w, ?_⟩
    intro v hv
    rw [SimpleGraph.Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · erw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
      rcases hv with hv | hv
      · exact hu v hv
      · have heq : v = a := by simpa using hv
        subst v
        exact Or.inr (R.leftReachable_of_left haMem (hw a w.start_mem_support).2 ha)
    · right
      refine ⟨a, ha, w.takeUntil v hv, ?_⟩
      intro z hz
      exact hw z ((w.isSubwalk_takeUntil hv).support_subset hz)

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorAugmentedBoundary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

def CorridorRectangle.augmentedCells (R : CorridorRectangle) : Finset LatticePoint :=
  R.augmentedLeft_finite.toFinset

@[simp] theorem CorridorRectangle.mem_augmentedCells (R : CorridorRectangle) (p : LatticePoint) :
    p ∈ R.augmentedCells ↔ R.AugmentedLeft p := Set.Finite.mem_toFinset _

def CorridorRectangle.AugmentedDart (R : CorridorRectangle)
    (d : LatticePoint × GridDirection) : Prop :=
  d.1 ∈ R.augmentedCells ∧ gridStep d.1 d.2 ∉ R.augmentedCells

theorem CorridorRectangle.augmented_coords {R : CorridorRectangle}
    (hl : 2 < R.left) (hb : 1 < R.bottom) {p : LatticePoint}
    (hp : R.AugmentedLeft p) : 1 < p.x ∧ 1 < p.y := by
  rcases hp with hp | hp
  · have hx := hp.1
    have hy := hp.2.1
    constructor <;> omega
  · have h := (R.leftReachable_mem hp).1
    constructor
    · have hx := h.1
      omega
    · have hy := h.2.2.1
      omega

/-- The wall follower uses only the positive lattice coordinates, not safety
of the auxiliary side. -/
theorem CorridorRectangle.augmented_boundary_successor (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) :
    R.AugmentedDart (boundaryDartSuccessorRaw R.augmentedCells d) := by
  classical
  have hpos := R.augmented_coords hl hb ((R.mem_augmentedCells d.1).mp hd.1)
  have hdiagEq : gridStep (boundaryForwardDiagonal d) (gridDirectionCW d.2) =
      gridStep d.1 d.2 := by
    rcases d with ⟨p, dir⟩
    rcases hpos with ⟨hx, hy⟩
    change 1 < p.x at hx
    change 1 < p.y at hy
    cases dir <;> apply LatticePoint.ext <;>
      simp [boundaryForwardDiagonal, gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
  have hsideEq : gridStep (boundaryForwardSide d) d.2 = boundaryForwardDiagonal d := by
    rcases d with ⟨p, dir⟩
    rcases hpos with ⟨hx, hy⟩
    change 1 < p.x at hx
    change 1 < p.y at hy
    cases dir <;> apply LatticePoint.ext <;>
      simp [boundaryForwardSide, boundaryForwardDiagonal, gridDirectionCCW, gridStep] <;> omega
  by_cases hdiag : boundaryForwardDiagonal d ∈ R.augmentedCells
  · constructor
    · simpa only [boundaryDartSuccessorRaw, if_pos hdiag] using hdiag
    · simpa only [boundaryDartSuccessorRaw, if_pos hdiag, hdiagEq] using hd.2
  · by_cases hside : boundaryForwardSide d ∈ R.augmentedCells
    · constructor
      · simpa only [boundaryDartSuccessorRaw, if_neg hdiag, if_pos hside] using hside
      · simpa only [boundaryDartSuccessorRaw, if_neg hdiag, if_pos hside, hsideEq] using hdiag
    · constructor
      · simpa only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside] using hd.1
      · simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
        exact hside

theorem CorridorRectangle.augmented_boundary_outside_bad (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d)
    (hin : R.Contains (boundaryDartOutside d)) : CorridorBad (boundaryDartOutside d) := by
  have hp := (R.mem_augmentedCells d.1).mp hd.1
  have hpos := R.augmented_coords hl hb hp
  have hadj : Adjacent d.1 (boundaryDartOutside d) := by
    rcases d with ⟨p, dir⟩
    rcases hpos with ⟨hx, hy⟩
    change 1 < p.x at hx
    change 1 < p.y at hy
    cases dir <;> simp [boundaryDartOutside, gridStep, Adjacent] <;> omega
  exact R.augmented_frontier_bad hp hin hadj
    (fun h => hd.2 ((R.mem_augmentedCells _).mpr h))

theorem CorridorRectangle.augmented_boundary_outside_step (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) :
    StarAdjacentOrEq (boundaryDartOutside d)
      (boundaryDartOutside (boundaryDartSuccessorRaw R.augmentedCells d)) := by
  classical
  have hpos := R.augmented_coords hl hb ((R.mem_augmentedCells d.1).mp hd.1)
  rcases d with ⟨p, dir⟩
  rcases hpos with ⟨hx, hy⟩
  change 1 < p.x at hx
  change 1 < p.y at hy
  by_cases hdiag : boundaryForwardDiagonal (p, dir) ∈ R.augmentedCells
  · left
    simp only [boundaryDartSuccessorRaw, if_pos hdiag]
    cases dir <;> apply LatticePoint.ext <;>
      simp [boundaryDartOutside, boundaryForwardDiagonal,
        gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
  · by_cases hside : boundaryForwardSide (p, dir) ∈ R.augmentedCells
    · right
      simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_pos hside]
      cases dir <;>
        simp [boundaryDartOutside, boundaryForwardSide, gridDirectionCCW,
          gridStep, StarAdjacent] <;> omega
    · right
      simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
      cases dir <;>
        simp [boundaryDartOutside, gridDirectionCCW, gridStep, StarAdjacent] <;> omega

theorem CorridorRectangle.augmented_predecessor_successor (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) :
    boundaryDartPredecessorRaw R.augmentedCells
      (boundaryDartSuccessorRaw R.augmentedCells d) = d := by
  classical
  have hpos := R.augmented_coords hl hb ((R.mem_augmentedCells d.1).mp hd.1)
  rcases d with ⟨p, dir⟩
  rcases hpos with ⟨hx, hy⟩
  change 1 < p.x at hx
  change 1 < p.y at hy
  have hcell := hd.1
  have hout := hd.2
  by_cases hdiag : boundaryForwardDiagonal (p, dir) ∈ R.augmentedCells
  · have heq : boundaryBackwardDiagonal
        (boundaryForwardDiagonal (p, dir), gridDirectionCW dir) = p := by
      cases dir <;> apply LatticePoint.ext <;>
        simp [boundaryBackwardDiagonal, boundaryForwardDiagonal,
          gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
    simp [boundaryDartSuccessorRaw, hdiag, boundaryDartPredecessorRaw, heq, hcell]
  · by_cases hside : boundaryForwardSide (p, dir) ∈ R.augmentedCells
    · have hdg : boundaryBackwardDiagonal (boundaryForwardSide (p, dir), dir) =
          gridStep p dir := by
        cases dir <;> apply LatticePoint.ext <;>
          simp [boundaryBackwardDiagonal, boundaryForwardSide,
            gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
      have hsd : boundaryBackwardSide (boundaryForwardSide (p, dir), dir) = p := by
        cases dir <;> apply LatticePoint.ext <;>
          simp [boundaryBackwardSide, boundaryForwardSide,
            gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
      simp [boundaryDartSuccessorRaw, hdiag, hside, boundaryDartPredecessorRaw,
        hdg, hsd, hout, hcell]
    · have hdg : boundaryBackwardDiagonal (p, gridDirectionCCW dir) =
          boundaryForwardDiagonal (p, dir) := by
        cases dir <;> apply LatticePoint.ext <;>
          simp [boundaryBackwardDiagonal, boundaryForwardDiagonal,
            gridDirectionCCW, gridDirectionCW, gridStep] <;> omega
      have hsd : boundaryBackwardSide (p, gridDirectionCCW dir) = gridStep p dir := by
        cases dir <;> rfl
      simp [boundaryDartSuccessorRaw, hdiag, hside, boundaryDartPredecessorRaw,
        hdg, hsd, hout]

theorem CorridorRectangle.augmented_successor_injective (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    Set.InjOn (boundaryDartSuccessorRaw R.augmentedCells)
      {d | R.AugmentedDart d} := by
  intro d hd e he h
  have h' := congrArg (boundaryDartPredecessorRaw R.augmentedCells) h
  rwa [R.augmented_predecessor_successor hl hb hd,
    R.augmented_predecessor_successor hl hb he] at h'

def CorridorRectangle.augmentedDarts (R : CorridorRectangle) :
    Finset (LatticePoint × GridDirection) := by
  classical
  exact (R.augmentedCells ×ˢ Finset.univ).filter
    (fun d => gridStep d.1 d.2 ∉ R.augmentedCells)

@[simp] theorem CorridorRectangle.mem_augmentedDarts (R : CorridorRectangle)
    (d : LatticePoint × GridDirection) : d ∈ R.augmentedDarts ↔ R.AugmentedDart d := by
  classical
  simp [augmentedDarts, AugmentedDart]

def CorridorRectangle.augmentedSuccessor (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) : R.augmentedDarts → R.augmentedDarts :=
  fun d => ⟨boundaryDartSuccessorRaw R.augmentedCells d.val,
    (R.mem_augmentedDarts _).mpr
      (R.augmented_boundary_successor hl hb ((R.mem_augmentedDarts _).mp d.property))⟩

theorem CorridorRectangle.augmentedSuccessor_injective (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    Function.Injective (R.augmentedSuccessor hl hb) := by
  intro d e h
  apply Subtype.ext
  exact R.augmented_successor_injective hl hb
    ((R.mem_augmentedDarts _).mp d.property)
    ((R.mem_augmentedDarts _).mp e.property) (congrArg Subtype.val h)

theorem CorridorRectangle.augmented_orbit_returns (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (d : R.augmentedDarts) :
    ∃ n : ℕ, 0 < n ∧ n ≤ R.augmentedDarts.card ∧
      (R.augmentedSuccessor hl hb)^[n] d = d := by
  classical
  simpa only [Fintype.card_coe] using
    exists_positive_iterate_eq_self_of_fintype_injective
      (R.augmentedSuccessor hl hb) (R.augmentedSuccessor_injective hl hb) d

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorWestBoundary -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

theorem CorridorRectangle.augmented_x_lower {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.AugmentedLeft p) : R.left ≤ p.x + 1 := by
  rcases hp with hp | hp
  · exact hp.1.ge
  · have h := (R.leftReachable_mem hp).1.1
    omega

theorem CorridorRectangle.augmented_y_bounds {R : CorridorRectangle} {p : LatticePoint}
    (hp : R.AugmentedLeft p) : R.bottom ≤ p.y ∧ p.y ≤ R.top := by
  rcases hp with hp | hp
  · exact hp.2
  · exact (R.leftReachable_mem hp).1.2.2

def CorridorRectangle.westDart (R : CorridorRectangle) (y : ℕ) :
    LatticePoint × GridDirection := (⟨R.left - 1, y⟩, .west)

theorem CorridorRectangle.westDart_mem (R : CorridorRectangle)
    (hl : 2 < R.left) {y : ℕ} (hy : R.bottom ≤ y ∧ y ≤ R.top) :
    R.AugmentedDart (R.westDart y) := by
  constructor
  · apply (R.mem_augmentedCells _).mpr
    left
    exact ⟨by dsimp [westDart]; omega, hy⟩
  · intro h
    have hx := R.augmented_x_lower ((R.mem_augmentedCells _).mp h)
    dsimp [westDart, gridStep] at hx
    omega

theorem CorridorRectangle.westDart_successor (R : CorridorRectangle)
    (hl : 2 < R.left) {y : ℕ} (hy : R.bottom < y) (ht : y ≤ R.top) :
    boundaryDartSuccessorRaw R.augmentedCells (R.westDart y) =
      R.westDart (y - 1) := by
  classical
  have hdiag : boundaryForwardDiagonal (R.westDart y) ∉ R.augmentedCells := by
    intro h
    have hx := R.augmented_x_lower ((R.mem_augmentedCells _).mp h)
    dsimp [westDart, boundaryForwardDiagonal, gridDirectionCCW, gridStep] at hx
    omega
  have hside : boundaryForwardSide (R.westDart y) ∈ R.augmentedCells := by
    apply (R.mem_augmentedCells _).mpr
    left
    dsimp [AuxiliaryLeft, boundaryForwardSide, westDart, gridDirectionCCW, gridStep]
    exact ⟨by omega, by omega, by omega⟩
  simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_pos hside]
  rfl

theorem CorridorRectangle.westDart_bottom_turn (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 0 < R.bottom) :
    boundaryDartSuccessorRaw R.augmentedCells (R.westDart R.bottom) =
      (⟨R.left - 1, R.bottom⟩, GridDirection.south) := by
  classical
  have hdiag : boundaryForwardDiagonal (R.westDart R.bottom) ∉ R.augmentedCells := by
    intro h
    have hx := R.augmented_x_lower ((R.mem_augmentedCells _).mp h)
    dsimp [westDart, boundaryForwardDiagonal, gridDirectionCCW, gridStep] at hx
    omega
  have hside : boundaryForwardSide (R.westDart R.bottom) ∉ R.augmentedCells := by
    intro h
    have hy := (R.augmented_y_bounds ((R.mem_augmentedCells _).mp h)).1
    dsimp [westDart, boundaryForwardSide, gridDirectionCCW, gridStep] at hy
    omega
  simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
  rfl

theorem CorridorRectangle.westDart_iterate_to_bottom (R : CorridorRectangle)
    (hl : 2 < R.left) (k : ℕ) (hk : R.bottom + k ≤ R.top) :
    (boundaryDartSuccessorRaw R.augmentedCells)^[k]
      (R.westDart (R.bottom + k)) = R.westDart R.bottom := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rw [R.westDart_successor hl (by omega) hk]
    have hy : R.bottom + (k + 1) - 1 = R.bottom + k := by omega
    rw [hy]
    exact ih (by omega)

theorem CorridorRectangle.westDart_top_to_bottom (R : CorridorRectangle)
    (hl : 2 < R.left) :
    (boundaryDartSuccessorRaw R.augmentedCells)^[R.top - R.bottom]
      (R.westDart R.top) = R.westDart R.bottom := by
  have hy : R.bottom + (R.top - R.bottom) = R.top := by
    have h := R.vertical
    omega
  have h := R.westDart_iterate_to_bottom hl (R.top - R.bottom) (by omega)
  rwa [hy] at h

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorReturnOrbit -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

theorem CorridorRectangle.augmented_iterate_val (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (d : R.augmentedDarts) (n : ℕ) :
    ((R.augmentedSuccessor hl hb)^[n] d).val =
      (boundaryDartSuccessorRaw R.augmentedCells)^[n] d.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change boundaryDartSuccessorRaw R.augmentedCells
      ((R.augmentedSuccessor hl hb)^[n] d).val = _
    rw [ih]

theorem CorridorRectangle.augmented_raw_iterate_mem (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) (n : ℕ) :
    R.AugmentedDart ((boundaryDartSuccessorRaw R.augmentedCells)^[n] d) := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact R.augmented_boundary_successor hl hb ih

theorem CorridorRectangle.westDart_raw_period (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    ∃ n : ℕ, 0 < n ∧
      (boundaryDartSuccessorRaw R.augmentedCells)^[n] (R.westDart R.top) =
        R.westDart R.top := by
  let d : R.augmentedDarts := ⟨R.westDart R.top,
    (R.mem_augmentedDarts _).mpr (R.westDart_mem hl ⟨R.vertical, le_rfl⟩)⟩
  obtain ⟨n, hn, _, hreturn⟩ := R.augmented_orbit_returns hl hb d
  refine ⟨n, hn, ?_⟩
  have h := congrArg Subtype.val hreturn
  rw [R.augmented_iterate_val] at h
  exact h

theorem CorridorRectangle.westDart_bottom_to_top (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    ∃ n : ℕ,
      (boundaryDartSuccessorRaw R.augmentedCells)^[n] (R.westDart R.bottom) =
        R.westDart R.top := by
  obtain ⟨m, hm, hperiod⟩ := R.westDart_raw_period hl hb
  let k := R.top - R.bottom
  have hlong : (boundaryDartSuccessorRaw R.augmentedCells)^[m * (k + 1)]
      (R.westDart R.top) = R.westDart R.top :=
    (Function.IsPeriodicPt.mul_const hperiod (k + 1)).eq
  have hle : k ≤ m * (k + 1) := by nlinarith
  refine ⟨m * (k + 1) - k, ?_⟩
  rw [← R.westDart_top_to_bottom hl, ← Function.iterate_add_apply]
  change (boundaryDartSuccessorRaw R.augmentedCells)^[m * (k + 1) - k + k]
    (R.westDart R.top) = _
  rw [Nat.sub_add_cancel hle]
  exact hlong

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBoundaryCorners -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

def CorridorRectangle.northCorner (R : CorridorRectangle) : LatticePoint × GridDirection :=
  (⟨R.left - 1, R.top⟩, .north)
def CorridorRectangle.southCorner (R : CorridorRectangle) : LatticePoint × GridDirection :=
  (⟨R.left - 1, R.bottom⟩, .south)

theorem CorridorRectangle.northCorner_mem (R : CorridorRectangle) (hl : 2 < R.left) :
    R.AugmentedDart R.northCorner := by
  constructor
  · apply (R.mem_augmentedCells _).mpr
    left
    exact ⟨by dsimp [northCorner]; omega, R.vertical, le_rfl⟩
  · intro h
    have hy := (R.augmented_y_bounds ((R.mem_augmentedCells _).mp h)).2
    dsimp [northCorner, gridStep] at hy
    omega

theorem CorridorRectangle.northCorner_successor (R : CorridorRectangle)
    (hl : 2 < R.left) :
    boundaryDartSuccessorRaw R.augmentedCells R.northCorner = R.westDart R.top := by
  classical
  have hdiag : boundaryForwardDiagonal R.northCorner ∉ R.augmentedCells := by
    intro h
    have hy := (R.augmented_y_bounds ((R.mem_augmentedCells _).mp h)).2
    dsimp [northCorner, boundaryForwardDiagonal, gridDirectionCCW, gridStep] at hy
    omega
  have hside : boundaryForwardSide R.northCorner ∉ R.augmentedCells := by
    intro h
    have hx := R.augmented_x_lower ((R.mem_augmentedCells _).mp h)
    dsimp [northCorner, boundaryForwardSide, gridDirectionCCW, gridStep] at hx
    omega
  simp only [boundaryDartSuccessorRaw, if_neg hdiag, if_neg hside]
  rfl

theorem CorridorRectangle.north_to_south_exterior (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    (boundaryDartSuccessorRaw R.augmentedCells)^[R.top - R.bottom + 2]
      R.northCorner = R.southCorner := by
  rw [show R.top - R.bottom + 2 = (R.top - R.bottom + 1) + 1 by omega,
    Function.iterate_succ_apply, R.northCorner_successor hl,
    Function.iterate_succ_apply', R.westDart_top_to_bottom hl,
    R.westDart_bottom_turn hl (by omega)]
  rfl

theorem CorridorRectangle.south_to_north_orbit (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) :
    ∃ n : ℕ, (boundaryDartSuccessorRaw R.augmentedCells)^[n]
      R.southCorner = R.northCorner := by
  let d : R.augmentedDarts := ⟨R.northCorner,
    (R.mem_augmentedDarts _).mpr (R.northCorner_mem hl)⟩
  obtain ⟨m, hm, _, hperiod⟩ := R.augmented_orbit_returns hl hb d
  have hraw := congrArg Subtype.val hperiod
  rw [R.augmented_iterate_val] at hraw
  let k := R.top - R.bottom + 2
  have hlong : (boundaryDartSuccessorRaw R.augmentedCells)^[m * (k + 1)]
      R.northCorner = R.northCorner :=
    (Function.IsPeriodicPt.mul_const hraw (k + 1)).eq
  have hle : k ≤ m * (k + 1) := by nlinarith
  refine ⟨m * (k + 1) - k, ?_⟩
  rw [← R.north_to_south_exterior hl hb, ← Function.iterate_add_apply]
  change (boundaryDartSuccessorRaw R.augmentedCells)^[m * (k + 1) - k + k]
    R.northCorner = _
  rw [Nat.sub_add_cancel hle]
  exact hlong

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBoundaryLocation -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

theorem CorridorRectangle.augmented_x_upper {R : CorridorRectangle}
    {p : LatticePoint} (hp : R.AugmentedLeft p) : p.x ≤ R.right := by
  rcases hp with hp | hp
  · have hx := hp.1
    have h := R.horizontal
    omega
  · exact (R.leftReachable_mem hp).1.2.1

theorem CorridorRectangle.boundary_outside_x_upper (R : CorridorRectangle)
    (hno : ¬R.SafeHorizontalCrossing)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d) :
    (boundaryDartOutside d).x ≤ R.right := by
  have hp := (R.mem_augmentedCells _).mp hd.1
  have hu := R.augmented_x_upper hp
  have hn := R.augmentedLeft_misses_right hno hp
  rcases d with ⟨p, dir⟩
  change p.x ≤ R.right at hu
  change p.x ≠ R.right at hn
  cases dir <;> simp [boundaryDartOutside, gridStep] <;> omega

theorem CorridorRectangle.boundary_left_of_rectangle_is_west (R : CorridorRectangle)
    (hl : 2 < R.left) {d : LatticePoint × GridDirection}
    (hd : R.AugmentedDart d)
    (hy : R.bottom ≤ (boundaryDartOutside d).y ∧
      (boundaryDartOutside d).y ≤ R.top)
    (hx : (boundaryDartOutside d).x < R.left) :
    d = R.westDart (boundaryDartOutside d).y := by
  have hp := (R.mem_augmentedCells _).mp hd.1
  have hmin := R.augmented_x_lower hp
  have hqnot : ¬R.AugmentedLeft (boundaryDartOutside d) :=
    fun h => hd.2 ((R.mem_augmentedCells _).mpr h)
  have hqNe : (boundaryDartOutside d).x + 1 ≠ R.left := by
    intro heq
    exact hqnot (Or.inl ⟨heq, hy⟩)
  rcases d with ⟨p, dir⟩
  change R.left ≤ p.x + 1 at hmin
  cases dir
  · simp [boundaryDartOutside, gridStep] at hx hqNe
    omega
  · have hpEq : p.x = R.left - 1 := by
      simp [boundaryDartOutside, gridStep] at hx hqNe
      omega
    simp [westDart, boundaryDartOutside, gridStep, hpEq]
    exact LatticePoint.ext hpEq rfl
  · simp [boundaryDartOutside, gridStep] at hx hqNe
    omega
  · simp [boundaryDartOutside, gridStep] at hx hqNe
    omega

theorem CorridorRectangle.boundary_inside_of_not_west (R : CorridorRectangle)
    (hl : 2 < R.left) (hno : ¬R.SafeHorizontalCrossing)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d)
    (hy : R.bottom ≤ (boundaryDartOutside d).y ∧
      (boundaryDartOutside d).y ≤ R.top)
    (hn : d ≠ R.westDart (boundaryDartOutside d).y) :
    R.Contains (boundaryDartOutside d) := by
  refine ⟨?_, R.boundary_outside_x_upper hno hd, hy⟩
  by_contra h
  exact hn (R.boundary_left_of_rectangle_is_west hl hd hy (Nat.lt_of_not_ge h))

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorReturnAvoidsWest -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

theorem CorridorRectangle.southCorner_mem (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) : R.AugmentedDart R.southCorner := by
  have h := R.augmented_boundary_successor hl hb
    (R.westDart_mem hl ⟨le_rfl, R.vertical⟩)
  rwa [R.westDart_bottom_turn hl (by omega)] at h

theorem CorridorRectangle.predecessor_of_west (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom)
    {d : LatticePoint × GridDirection} (hd : R.AugmentedDart d)
    {y : ℕ} (hy : R.bottom ≤ y ∧ y ≤ R.top)
    (hstep : boundaryDartSuccessorRaw R.augmentedCells d = R.westDart y) :
    d = R.northCorner ∨ d = R.westDart (y + 1) := by
  by_cases ht : y = R.top
  · left
    apply R.augmented_successor_injective hl hb hd (R.northCorner_mem hl)
    rw [R.northCorner_successor hl, hstep, ht]
  · right
    have hyNext : R.bottom ≤ y + 1 ∧ y + 1 ≤ R.top := by omega
    apply R.augmented_successor_injective hl hb hd (R.westDart_mem hl hyNext)
    rw [R.westDart_successor hl (by omega) hyNext.2]
    simpa using hstep

/-- Before the first north-corner visit, the return orbit cannot enter the
explicit auxiliary west-side segment. -/
theorem CorridorRectangle.return_orbit_avoids_west (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (n : ℕ)
    (hbefore : ∀ i < n,
      (boundaryDartSuccessorRaw R.augmentedCells)^[i] R.southCorner ≠ R.northCorner) :
    ∀ y, R.bottom ≤ y → y ≤ R.top →
      (boundaryDartSuccessorRaw R.augmentedCells)^[n] R.southCorner ≠ R.westDart y := by
  induction n with
  | zero =>
    intro y hyl hyu heq
    have hdir := congrArg Prod.snd heq
    simp [southCorner, westDart] at hdir
  | succ n ih =>
    intro y hyl hyu heq
    have hmem := R.augmented_raw_iterate_mem hl hb (R.southCorner_mem hl hb) n
    rw [Function.iterate_succ_apply'] at heq
    rcases R.predecessor_of_west hl hb hmem ⟨hyl, hyu⟩ heq with hn | hw
    · exact hbefore n (by omega) hn
    · have hpre := (R.mem_augmentedCells _).mp hmem.1
      rw [hw] at hpre
      have hyNext := R.augmented_y_bounds hpre
      exact ih (fun i hi => hbefore i (by omega)) (y + 1)
        (by omega) hyNext.2 hw

theorem CorridorRectangle.first_return_inside (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (hno : ¬R.SafeHorizontalCrossing)
    (n : ℕ)
    (hbefore : ∀ i < n,
      (boundaryDartSuccessorRaw R.augmentedCells)^[i] R.southCorner ≠ R.northCorner)
    (hy : R.bottom ≤ (boundaryDartOutside
        ((boundaryDartSuccessorRaw R.augmentedCells)^[n] R.southCorner)).y ∧
      (boundaryDartOutside
        ((boundaryDartSuccessorRaw R.augmentedCells)^[n] R.southCorner)).y ≤ R.top) :
    R.Contains (boundaryDartOutside
      ((boundaryDartSuccessorRaw R.augmentedCells)^[n] R.southCorner)) := by
  apply R.boundary_inside_of_not_west hl hno
    (R.augmented_raw_iterate_mem hl hb (R.southCorner_mem hl hb) n) hy
  exact R.return_orbit_avoids_west hl hb n hbefore _ hy.1 hy.2

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorOrbitWalk -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

theorem starWalk_of_sequence (p : ℕ → LatticePoint) (n : ℕ)
    (hstep : ∀ i < n, StarAdjacentOrEq (p i) (p (i + 1))) :
    ∃ w : starLatticeGraph.Walk (p 0) (p n),
      ∀ v ∈ w.support, ∃ i ≤ n, p i = v := by
  induction n with
  | zero =>
    refine ⟨.nil, ?_⟩
    intro v hv
    exact ⟨0, le_rfl, (by simpa using hv : v = p 0).symm⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (fun i hi => hstep i (by omega))
    rcases hstep n (by omega) with heq | hadj
    · refine ⟨w.copy rfl heq, ?_⟩
      intro v hv
      obtain ⟨i, hi, hiv⟩ := hw v (by simpa using hv)
      exact ⟨i, by omega, hiv⟩
    · refine ⟨w.concat hadj, ?_⟩
      intro v hv
      erw [SimpleGraph.Walk.support_concat, List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨i, hi, hiv⟩ := hw v hv
        exact ⟨i, by omega, hiv⟩
      · exact ⟨n + 1, le_rfl, (by simpa using hv : v = p (n + 1)).symm⟩

theorem CorridorRectangle.return_orbit_walk (R : CorridorRectangle)
    (hl : 2 < R.left) (hb : 1 < R.bottom) (hno : ¬R.SafeHorizontalCrossing) :
    ∃ w : starLatticeGraph.Walk
        (boundaryDartOutside R.southCorner) (boundaryDartOutside R.northCorner),
      ∀ v ∈ w.support, R.bottom ≤ v.y → v.y ≤ R.top →
        R.Contains v ∧ CorridorBad v := by
  classical
  let f := boundaryDartSuccessorRaw R.augmentedCells
  have hex : ∃ n : ℕ, f^[n] R.southCorner = R.northCorner :=
    R.south_to_north_orbit hl hb
  let n := Nat.find hex
  have hn : f^[n] R.southCorner = R.northCorner := Nat.find_spec hex
  have hbefore : ∀ i < n, f^[i] R.southCorner ≠ R.northCorner :=
    fun i hi => Nat.find_min hex hi
  let p : ℕ → LatticePoint := fun i => boundaryDartOutside (f^[i] R.southCorner)
  have hstep : ∀ i < n, StarAdjacentOrEq (p i) (p (i + 1)) := by
    intro i hi
    change StarAdjacentOrEq (boundaryDartOutside (f^[i] R.southCorner))
      (boundaryDartOutside (f^[i + 1] R.southCorner))
    rw [Function.iterate_succ_apply']
    exact R.augmented_boundary_outside_step hl hb
      (R.augmented_raw_iterate_mem hl hb (R.southCorner_mem hl hb) i)
  obtain ⟨w, hw⟩ := starWalk_of_sequence p n hstep
  have hend : p n = boundaryDartOutside R.northCorner := by
    dsimp [p]
    rw [hn]
  refine ⟨w.copy rfl hend, ?_⟩
  intro v hv hyl hyu
  erw [SimpleGraph.Walk.support_copy] at hv
  obtain ⟨i, hi, hiv⟩ := hw v hv
  have hbounds : R.bottom ≤ (p i).y ∧ (p i).y ≤ R.top := by
    rw [hiv]
    exact ⟨hyl, hyu⟩
  have hinside : R.Contains (p i) := R.first_return_inside hl hb hno i
    (fun j hj => hbefore j (by omega)) hbounds
  have hbad : CorridorBad (p i) := R.augmented_boundary_outside_bad hl hb
    (R.augmented_raw_iterate_mem hl hb (R.southCorner_mem hl hb) i) hinside
  rw [hiv] at hinside hbad
  exact ⟨hinside, hbad⟩

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBandRestriction -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

theorem corridor_walk_interval_band
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {i j lower B : ℕ} (hij : i ≤ j)
    (hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k)) :
    ∃ subwalk : starLatticeGraph.Walk (walk.getVert i) (walk.getVert j),
      (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
      subwalk.support ⊆ walk.support := by
  let subwalk := corridorWalkInterval walk i j hij
  refine ⟨subwalk, ?_, corridorWalkInterval_support_subset walk i j hij⟩
  · intro p hp
    have hpOriginal : p ∈ walk.support :=
      corridorWalkInterval_support_subset walk i j hij hp
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
    have hklen : k ≤ subwalk.length := by
      have hklt : k < subwalk.support.length := hk
      simpa [SimpleGraph.Walk.length_support] using hklt
    have hki : i ≤ i + k := Nat.le_add_right _ _
    have hkj : i + k ≤ j := by
      dsimp [subwalk, corridorWalkInterval] at hklen
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length] at hklen
      omega
    have hsubGet : subwalk.getVert k = p := by
      rw [subwalk.getVert_eq_support_getElem hklen]
      exact hpk
    have hintervalGet : subwalk.getVert k = walk.getVert (i + k) := by
      dsimp [subwalk, corridorWalkInterval]
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.take_getVert,
        SimpleGraph.Walk.drop_getVert]
      congr
      omega
    have hget : p = walk.getVert (i + k) := hsubGet.symm.trans hintervalGet
    rw [hget]
    exact hband (i + k) hki hkj

theorem exists_corridor_band_subwalk
    {start finish : LatticePoint}
    (walk : starLatticeGraph.Walk start finish)
    {lower B : ℕ} (hB : 2 ≤ B)
    (hstartBelow : start.y ≤ lower)
    (hfinishAbove : lower + B - 1 ≤ finish.y) :
    ∃ bandStart bandFinish : LatticePoint,
      ∃ subwalk : starLatticeGraph.Walk bandStart bandFinish,
        bandStart.y = lower ∧ bandFinish.y = lower + B - 1 ∧
        bandStart ∈ walk.support ∧
        (∀ p, p ∈ subwalk.support → CorridorBandPoint lower B p) ∧
        subwalk.support ⊆ walk.support := by
  let upper := lower + B - 1
  have hlowerUpper : lower < upper := by
    dsimp [upper]
    omega
  have hexistsUpper :
      ∃ k, k ≤ walk.length ∧ upper ≤ (walk.getVert k).y := by
    refine ⟨walk.length, Nat.le_refl _, ?_⟩
    simpa [upper] using hfinishAbove
  let j := Nat.find hexistsUpper
  have hj := Nat.find_spec hexistsUpper
  have hjpos : 0 < j := by
    by_contra hnot
    have hjzero : j = 0 := by omega
    have huStart : upper ≤ start.y := by
      simpa [j, hjzero] using hj.2
    omega
  have hbeforeUpper : ∀ k, k < j → (walk.getVert k).y < upper := by
    intro k hkj
    have hklen : k ≤ walk.length := le_trans (Nat.le_of_lt hkj) hj.1
    have hnot := Nat.find_min hexistsUpper hkj
    push Not at hnot
    exact hnot hklen
  have hadjUpper :
      StarAdjacent (walk.getVert (j - 1)) (walk.getVert j) := by
    have hindex : j - 1 < walk.length := by omega
    have hstep := walk.adj_getVert_succ hindex
    have hsucc : j - 1 + 1 = j := by omega
    simpa [hsucc] using! hstep
  have hjUpper : (walk.getVert j).y = upper := by
    have hprev := hbeforeUpper (j - 1) (by omega)
    have hstep := starAdjacent_y_le_succ hadjUpper
    have hjge : upper ≤ (walk.getVert j).y := by
      simpa [j] using hj.2
    omega
  let lowerHit : ℕ → Prop := fun k => (walk.getVert k).y ≤ lower
  let i := Nat.findGreatest lowerHit j
  have hzeroLower : lowerHit 0 := by
    dsimp [lowerHit]
    simpa using hstartBelow
  have hiLower : lowerHit i :=
    Nat.findGreatest_spec (P := lowerHit) (Nat.zero_le j) hzeroLower
  have hij : i ≤ j := Nat.findGreatest_le j
  have hiltj : i < j := by
    by_contra hnot
    have hijEq : i = j := by omega
    dsimp [lowerHit] at hiLower
    rw [hijEq, hjUpper] at hiLower
    omega
  have hadjLower :
      StarAdjacent (walk.getVert i) (walk.getVert (i + 1)) := by
    have hindex : i < walk.length := lt_of_lt_of_le hiltj hj.1
    exact walk.adj_getVert_succ hindex
  have hafterLower : lower < (walk.getVert (i + 1)).y := by
    have hnot := Nat.findGreatest_is_greatest (P := lowerHit)
      (show i < i + 1 by omega) (show i + 1 ≤ j by omega)
    dsimp [lowerHit] at hnot
    omega
  have hiEq : (walk.getVert i).y = lower := by
    dsimp [lowerHit] at hiLower
    have hstep := starAdjacent_y_le_succ hadjLower
    omega
  have hband : ∀ k, i ≤ k → k ≤ j →
      CorridorBandPoint lower B (walk.getVert k) := by
    intro k hik hkj
    constructor
    · rcases eq_or_lt_of_le hik with rfl | hiklt
      · exact hiEq.ge
      · have hnot := Nat.findGreatest_is_greatest (P := lowerHit) hiklt hkj
        dsimp [lowerHit] at hnot
        omega
    · rcases eq_or_lt_of_le hkj with rfl | hkjlt
      · rw [hjUpper]
        dsimp [upper]
        omega
      · have hkUpper := hbeforeUpper k hkjlt
        dsimp [upper] at hkUpper
        omega
  obtain ⟨subwalk, hsubBand, hsubSupport⟩ :=
    corridor_walk_interval_band walk hij hband
  exact ⟨walk.getVert i, walk.getVert j, subwalk,
    hiEq, by simpa [upper] using hjUpper, walk.getVert_mem_support i,
    hsubBand, hsubSupport⟩


theorem CorridorRectangle.bad_vertical_crossing_of_no_safe_horizontal
    (R : CorridorRectangle) (hl : 2 < R.left) (hb : 1 < R.bottom)
    (hheight : R.bottom < R.top) (hno : ¬R.SafeHorizontalCrossing) :
    ∃ a b : LatticePoint, a.y = R.bottom ∧ b.y = R.top ∧
      ∃ w : starLatticeGraph.Walk a b,
        ∀ p ∈ w.support, R.Contains p ∧ CorridorBad p := by
  obtain ⟨w, hw⟩ := R.return_orbit_walk hl hb hno
  have hB : 2 ≤ R.top - R.bottom + 1 := by omega
  have hlow : (boundaryDartOutside R.southCorner).y ≤ R.bottom := by
    simp [boundaryDartOutside, southCorner, gridStep]
  have hupp : R.bottom + (R.top - R.bottom + 1) - 1 ≤
      (boundaryDartOutside R.northCorner).y := by
    simp [boundaryDartOutside, northCorner, gridStep]
    omega
  obtain ⟨a, b, v, ha, hb', _, hvBand, hvSub⟩ :=
    exists_corridor_band_subwalk w hB hlow hupp
  refine ⟨a, b, ha, ?_, v, ?_⟩
  · omega
  · intro p hp
    have hband := hvBand p hp
    have hlo : R.bottom ≤ p.y := hband.1
    have hhi : p.y ≤ R.top := by
      have h := hband.2
      omega
    exact hw p (hvSub hp) hlo hhi

theorem CorridorScale.eventually_safe_horizontal_crossing :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ (α : ℝ) (R : CorridorRectangle),
      DirectionAvoidance N α →
      2 < R.left → 1 < R.bottom → R.bottom < R.top →
      Nat.floor (N / 2) ≤ R.bottom → R.top ≤ Nat.floor (4 * N) →
      N ^ (9 / 10 : ℝ) ≤ ((R.top - R.bottom + 1 : ℕ) : ℝ) →
      (∀ p, R.Contains p → directionCorridor N α p) →
      R.SafeHorizontalCrossing := by
  filter_upwards [eventually_no_bad_vertical_crossing_of_directionAvoidance]
    with N hnoBad
  intro α R havoid hl hb hheight hlow hupp hsize hcorr
  by_contra hno
  obtain ⟨a, b, ha, hbe, w, hw⟩ :=
    R.bad_vertical_crossing_of_no_safe_horizontal hl hb hheight hno
  apply hnoBad α havoid (lower := R.bottom)
    (T := R.top - R.bottom + 1) w hlow (by omega) hsize
      (by omega) (by omega)
      (fun p hp => hcorr p (hw p hp).1)
  exact fun p hp => (hw p hp).2

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorTranspose -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

def corridorTranspose (p : LatticePoint) : LatticePoint := ⟨p.y, p.x⟩

@[simp] theorem corridorTranspose_twice (p : LatticePoint) :
    corridorTranspose (corridorTranspose p) = p := by cases p; rfl

theorem corridorTranspose_safe (p : LatticePoint) :
    SafePoint (corridorTranspose p) ↔ SafePoint p := by
  simp only [SafePoint, Visible, corridorTranspose, Nat.gcd_comm]
  tauto

theorem corridorTranspose_adjacent (p q : LatticePoint) :
    Adjacent (corridorTranspose p) (corridorTranspose q) ↔ Adjacent p q := by
  simp only [Adjacent, corridorTranspose]
  tauto

theorem corridorTranspose_starAdjacent (p q : LatticePoint) :
    StarAdjacent (corridorTranspose p) (corridorTranspose q) ↔ StarAdjacent p q := by
  simp [StarAdjacent, corridorTranspose, LatticePoint.ext_iff]
  tauto

def CorridorRectangle.transpose (R : CorridorRectangle) : CorridorRectangle :=
  ⟨R.bottom, R.top, R.left, R.right, R.vertical, R.horizontal⟩

@[simp] theorem CorridorRectangle.transpose_contains (R : CorridorRectangle) (p : LatticePoint) :
    R.transpose.Contains (corridorTranspose p) ↔ R.Contains p := by
  simp only [Contains, transpose, corridorTranspose]
  tauto

def corridorTransposeGraphHom : latticeGraph →g latticeGraph where
  toFun := corridorTranspose
  map_rel' := fun {p q} h => (corridorTranspose_adjacent p q).mpr h

def corridorTransposeStarGraphHom : starLatticeGraph →g starLatticeGraph where
  toFun := corridorTranspose
  map_rel' := fun {p q} h => (corridorTranspose_starAdjacent p q).mpr h

def CorridorRectangle.SafeVerticalCrossing (R : CorridorRectangle) : Prop :=
  ∃ a b : LatticePoint, a.y = R.bottom ∧ b.y = R.top ∧
    ∃ w : latticeGraph.Walk a b,
      ∀ v ∈ w.support, R.Contains v ∧ SafePoint v

theorem CorridorRectangle.safeVertical_of_transpose_horizontal (R : CorridorRectangle)
    (h : R.transpose.SafeHorizontalCrossing) : R.SafeVerticalCrossing := by
  obtain ⟨a, b, ha, hb, w, hw⟩ := h
  refine ⟨corridorTranspose a, corridorTranspose b, ha, hb,
    w.map corridorTransposeGraphHom, ?_⟩
  intro v hv
  have hsupport : (w.map corridorTransposeGraphHom).support =
      w.support.map corridorTranspose := SimpleGraph.Walk.support_map _ _
  erw [hsupport, List.mem_map] at hv
  obtain ⟨p, hp, rfl⟩ := hv
  have hs := hw p hp
  constructor
  · have h := (R.transpose_contains (corridorTranspose p)).mp
      (by simpa using hs.1)
    exact h
  · exact (corridorTranspose_safe p).mpr hs.2

theorem CorridorRectangle.bad_horizontal_crossing_of_no_safe_vertical
    (R : CorridorRectangle) (hb : 2 < R.bottom) (hl : 1 < R.left)
    (hwidth : R.left < R.right) (hno : ¬R.SafeVerticalCrossing) :
    ∃ a b : LatticePoint, a.x = R.left ∧ b.x = R.right ∧
      ∃ w : starLatticeGraph.Walk a b,
        ∀ p ∈ w.support, R.Contains p ∧ CorridorBad p := by
  have hn : ¬R.transpose.SafeHorizontalCrossing :=
    fun h => hno (R.safeVertical_of_transpose_horizontal h)
  obtain ⟨a, b, ha, hbe, w, hw⟩ :=
    R.transpose.bad_vertical_crossing_of_no_safe_horizontal hb hl hwidth hn
  refine ⟨corridorTranspose a, corridorTranspose b, ha, hbe,
    w.map corridorTransposeStarGraphHom, ?_⟩
  intro v hv
  erw [SimpleGraph.Walk.support_map, List.mem_map] at hv
  obtain ⟨p, hp, rfl⟩ := hv
  have hs := hw p hp
  constructor
  · exact (R.transpose_contains (corridorTranspose p)).mp (by simpa using hs.1)
  · intro hsafe
    exact hs.2 ((corridorTranspose_safe p).mp hsafe)

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorPolynomialTranspose -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

def corridorSwapIndex : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
def corridorTransposePolynomial (F : MvPolynomial (Fin 2) ℤ) :=
  MvPolynomial.rename corridorSwapIndex F

theorem corridorTransposePolynomial_twice (F : MvPolynomial (Fin 2) ℤ) :
    corridorTransposePolynomial (corridorTransposePolynomial F) = F := by
  unfold corridorTransposePolynomial
  rw [MvPolynomial.rename_rename]
  have h : (corridorSwapIndex ∘ corridorSwapIndex) = id := by
    funext i
    fin_cases i <;> simp [corridorSwapIndex]
  rw [h, MvPolynomial.rename_id_apply]

theorem corridorTransposePolynomial_ne_zero {F : MvPolynomial (Fin 2) ℤ}
    (hF : F ≠ 0) : corridorTransposePolynomial F ≠ 0 := by
  intro h
  have hh := congrArg corridorTransposePolynomial h
  rw [corridorTransposePolynomial_twice] at hh
  exact hF (by simpa [corridorTransposePolynomial] using hh)

theorem corridorTransposePolynomial_totalDegree (F : MvPolynomial (Fin 2) ℤ) :
    (corridorTransposePolynomial F).totalDegree = F.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_rename_le _ _)
  have h := MvPolynomial.totalDegree_rename_le corridorSwapIndex
    (corridorTransposePolynomial F)
  change (corridorTransposePolynomial (corridorTransposePolynomial F)).totalDegree ≤ _ at h
  rwa [corridorTransposePolynomial_twice] at h

theorem corridorTransposePolynomial_eval (F : MvPolynomial (Fin 2) ℤ) (p : LatticePoint) :
    MvPolynomial.eval (corridorRoot p) (corridorTransposePolynomial F) =
      MvPolynomial.eval (corridorRoot (corridorTranspose p)) F := by
  unfold corridorTransposePolynomial
  rw [MvPolynomial.eval_rename]
  have heq : corridorRoot p ∘ corridorSwapIndex = corridorRoot (corridorTranspose p) := by
    funext i
    fin_cases i <;> simp [corridorSwapIndex, corridorRoot, corridorTranspose,
      corridorCoordNat, Function.comp_def] <;> rfl
  rw [heq]

theorem corridorTransposePolynomial_height_le (F : MvPolynomial (Fin 2) ℤ) :
    corridorPolynomialHeight (corridorTransposePolynomial F) ≤ corridorPolynomialHeight F := by
  unfold corridorPolynomialHeight
  apply Finset.sup_le
  intro e he
  have hs := MvPolynomial.support_rename_of_injective
    (p := F) corridorSwapIndex.injective
  change e ∈ (MvPolynomial.rename corridorSwapIndex F).support at he
  rw [hs, Finset.mem_image] at he
  obtain ⟨d, hd, rfl⟩ := he
  rw [corridorTransposePolynomial, MvPolynomial.coeff_rename_mapDomain
    corridorSwapIndex corridorSwapIndex.injective]
  exact Finset.le_sup (f := fun e => (F.coeff e).natAbs) hd

theorem corridorTransposePolynomial_height (F : MvPolynomial (Fin 2) ℤ) :
    corridorPolynomialHeight (corridorTransposePolynomial F) = corridorPolynomialHeight F := by
  apply le_antisymm (corridorTransposePolynomial_height_le F)
  have h := corridorTransposePolynomial_height_le (corridorTransposePolynomial F)
  rwa [corridorTransposePolynomial_twice] at h

theorem CorridorScale.eventually_safe_vertical_crossing :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ (α : ℝ) (R : CorridorRectangle),
      DirectionAvoidance N α →
      2 < R.bottom → 1 < R.left → R.left < R.right →
      Nat.floor (N / 2) ≤ R.left → R.right ≤ Nat.floor (4 * N) →
      N ^ (9 / 10 : ℝ) ≤ ((R.right - R.left + 1 : ℕ) : ℝ) →
      (∀ p, R.Contains p → directionCorridor N α p) →
      R.SafeVerticalCrossing := by
  filter_upwards [eventually_bad_vertical_crossing_algebraic_point,
    Filter.eventually_ge_atTop (8 : ℝ)] with N hcross hN
  intro α R havoid hb hl hwidth hleft hright hsize hcorr
  by_contra hno
  have hn : ¬R.transpose.SafeHorizontalCrossing :=
    fun h => hno (R.safeVertical_of_transpose_horizontal h)
  obtain ⟨a, b, ha, hbe, w, hw⟩ :=
    R.transpose.bad_vertical_crossing_of_no_safe_horizontal hb hl hwidth hn
  have hcor : ∀ p ∈ w.support, directionCorridor N α (corridorTranspose p) := by
    intro p hp
    exact hcorr _ ((R.transpose_contains (corridorTranspose p)).mp
      (by simpa using (hw p hp).1))
  have hcoords : ∀ p ∈ w.support, 1 < p.x ∧ 1 < p.y := by
    intro p hp
    have h := hcor p hp
    have hx : (1 : ℝ) < p.x := by
      have hh := h.2.2.1
      change N / 2 ≤ (p.x : ℝ) at hh
      linarith
    have hy : (1 : ℝ) < p.y := by
      have hh := h.1
      change N / 2 ≤ (p.y : ℝ) at hh
      linarith
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
  have hxl : ∀ p ∈ w.support, Nat.floor (N / 2) ≤ p.x := by
    intro p hp
    have h := (hcor p hp).2.2.1
    exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ N / 2)).trans h
  have hbox : ∀ p ∈ w.support,
      p.x ≤ Nat.floor (4 * N) ∧ p.y ≤ Nat.floor (4 * N) := by
    intro p hp
    have h := hcor p hp
    exact ⟨Nat.le_floor h.2.2.2.1, Nat.le_floor h.2.1⟩
  obtain ⟨base, hbase, F, hF, hd, hz, hh⟩ :=
    hcross (lower := R.left) (T := R.right - R.left + 1) w
      hleft (by omega) hsize (by exact ha.le) (by dsimp [CorridorRectangle.transpose] at hbe; omega)
      hcoords hxl (fun p hp => (hw p hp).2) hbox
  have hz' : MvPolynomial.eval (corridorRoot (corridorTranspose base))
      (corridorTransposePolynomial F) = 0 := by
    rw [corridorTransposePolynomial_eval, corridorTranspose_twice]
    exact hz
  have hroot : corridorRoot (corridorTranspose base) =
      ![((corridorTranspose base).x : ℤ), ((corridorTranspose base).y : ℤ)] := by
    funext i
    fin_cases i <;> rfl
  apply havoid _ (hcor base hbase) _ (corridorTransposePolynomial_ne_zero hF)
    (by rwa [corridorTransposePolynomial_totalDegree])
    (by rwa [corridorTransposePolynomial_height])
  rwa [hroot] at hz'

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorScaleGluing -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

noncomputable section

/-! A path-level consumer for the last section of the paper.  It is deliberately
independent of how the finite crossings were obtained: once consecutive
scale pieces are safe walks with matching endpoints, their finite concatenated
walks give the exact input expected by the existing Kőnig extraction. -/

structure CorridorSafeWalk (start finish : LatticePoint) where
  walk : latticeGraph.Walk start finish
  safe : ∀ p, p ∈ walk.support → SafePoint p

def corridorChainWalk
    (endpoint : ℕ → LatticePoint)
    (segment : ∀ n, CorridorSafeWalk (endpoint n) (endpoint (n + 1))) :
    ∀ n, latticeGraph.Walk (endpoint 0) (endpoint n)
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (corridorChainWalk endpoint segment n).append (segment n).walk

theorem corridorChainWalk_safe
    (endpoint : ℕ → LatticePoint)
    (segment : ∀ n, CorridorSafeWalk (endpoint n) (endpoint (n + 1)))
    (hroot : SafePoint (endpoint 0)) :
    ∀ n p, p ∈ (corridorChainWalk endpoint segment n).support →
      SafePoint p := by
  intro n
  induction n with
  | zero =>
      intro p hp
      have hp0 : p = endpoint 0 := by
        simpa [corridorChainWalk] using hp
      rw [hp0]
      exact hroot
  | succ n ih =>
      intro p hp
      rw [show corridorChainWalk endpoint segment (n + 1) =
        (corridorChainWalk endpoint segment n).append (segment n).walk by
        rfl, SimpleGraph.Walk.mem_support_append_iff] at hp
      rcases hp with hp | hp
      · exact ih p hp
      · exact (segment n).safe p hp

theorem arbitrarily_far_safe_reachable_of_corridor_chain
    (root : LatticePoint)
    (endpoint : ℕ → LatticePoint)
    (hzero : endpoint 0 = root)
    (segment : ∀ n, CorridorSafeWalk (endpoint n) (endpoint (n + 1)))
    (hroot : SafePoint root)
    (hfar : ∀ bound : ℕ,
      ∃ n, bound ≤ (endpoint n).x ∨ bound ≤ (endpoint n).y) :
    Erdos1212FullClose := by
  subst root
  apply fullClose_of_arbitrarily_far_safe_reachable (endpoint 0)
  intro bound
  obtain ⟨n, hn⟩ := hfar bound
  exact ⟨endpoint n, hn, corridorChainWalk endpoint segment n,
    corridorChainWalk_safe endpoint segment hroot n⟩

end

end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorBridgeWalk -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel
noncomputable section

/-- Join any two vertices on a supplied walk without leaving its support. -/
theorem walk_between_support_vertices
    {G : SimpleGraph LatticePoint} {a b p q : LatticePoint}
    (w : G.Walk a b) (hp : p ∈ w.support) (hq : q ∈ w.support) :
    ∃ v : G.Walk p q, v.support ⊆ w.support := by
  classical
  let u := w.takeUntil p hp
  let v := w.takeUntil q hq
  refine ⟨u.reverse.append v, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · have hzu : z ∈ u.support := by simpa using hz
    exact (w.isSubwalk_takeUntil hp).support_subset hzu
  · exact (w.isSubwalk_takeUntil hq).support_subset hz

/-- The literal three-walk concatenation used for adjacent squares: travel
along the first crossing, the bridge, then the second crossing. -/
theorem corridor_three_walk_bridge
    {a b c d e f p q : LatticePoint}
    (left : latticeGraph.Walk a b) (bridge : latticeGraph.Walk c d)
    (right : latticeGraph.Walk e f)
    (hpLeft : p ∈ left.support) (hpBridge : p ∈ bridge.support)
    (hqBridge : q ∈ bridge.support) (hqRight : q ∈ right.support) :
    ∃ joined : latticeGraph.Walk a f,
      ∀ z ∈ joined.support,
        z ∈ left.support ∨ z ∈ bridge.support ∨ z ∈ right.support := by
  classical
  obtain ⟨middle, hmiddle⟩ := walk_between_support_vertices bridge hpBridge hqBridge
  obtain ⟨last, hlast⟩ := walk_between_support_vertices right hqRight right.end_mem_support
  let first := left.takeUntil p hpLeft
  refine ⟨(first.append middle).append last, ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact Or.inl ((left.isSubwalk_takeUntil hpLeft).support_subset hz)
    · exact Or.inr (Or.inl (hmiddle hz))
  · exact Or.inr (Or.inr (hlast hz))

theorem corridor_safe_three_walk_bridge
    {a b c d e f p q : LatticePoint}
    (left : CorridorSafeWalk a b) (bridge : CorridorSafeWalk c d)
    (right : CorridorSafeWalk e f)
    (hpLeft : p ∈ left.walk.support) (hpBridge : p ∈ bridge.walk.support)
    (hqBridge : q ∈ bridge.walk.support) (hqRight : q ∈ right.walk.support) :
    ∃ joined : CorridorSafeWalk a f,
      ∀ z ∈ joined.walk.support,
        z ∈ left.walk.support ∨ z ∈ bridge.walk.support ∨ z ∈ right.walk.support := by
  obtain ⟨w, hw⟩ := corridor_three_walk_bridge left.walk bridge.walk right.walk
    hpLeft hpBridge hqBridge hqRight
  have hsafe : ∀ z ∈ w.support, SafePoint z := by
    intro z hz
    rcases hw z hz with hz | hz | hz
    · exact left.safe z hz
    · exact bridge.safe z hz
    · exact right.safe z hz
  exact ⟨⟨w, hsafe⟩, hw⟩

/-- Any pointwise corridor constraint on the original three paths is retained. -/
theorem corridor_three_walk_bridge_preserves
    {a b c d e f p q : LatticePoint} (P : LatticePoint → Prop)
    (left : CorridorSafeWalk a b) (bridge : CorridorSafeWalk c d)
    (right : CorridorSafeWalk e f)
    (hpLeft : p ∈ left.walk.support) (hpBridge : p ∈ bridge.walk.support)
    (hqBridge : q ∈ bridge.walk.support) (hqRight : q ∈ right.walk.support)
    (hleft : ∀ z ∈ left.walk.support, P z)
    (hbridge : ∀ z ∈ bridge.walk.support, P z)
    (hright : ∀ z ∈ right.walk.support, P z) :
    ∃ joined : CorridorSafeWalk a f, ∀ z ∈ joined.walk.support, P z := by
  obtain ⟨joined, hj⟩ := corridor_safe_three_walk_bridge left bridge right
    hpLeft hpBridge hqBridge hqRight
  refine ⟨joined, ?_⟩
  intro z hz
  rcases hj z hz with hz | hz | hz
  · exact hleft z hz
  · exact hbridge z hz
  · exact hright z hz

end
end Erdos1212Kernel
end

/- Erdos1212Kernel.AlgebraicCorridorCrossingFlux -/
section
/- Alex Chengyu Li, Erdos 1212, Apache-2.0, upstream 400001f0847afe36a26c588d34445210dbdc116e.
   Adapted for Lean 4.35 with default elaboration limits. -/

namespace Erdos1212Kernel

/-- Signed crossing of the horizontal half-line above the query lattice site. -/
def corridorEdgeFlux (p a b : LatticePoint) : ℤ :=
  ((if p.y < a.y then 1 else 0) - (if p.y < b.y then 1 else 0)) *
    (if p.x < a.x then 1 else 0)

def corridorVertexFlux (p q a : LatticePoint) : ℤ :=
  ((if p.y < a.y then 1 else 0) - (if q.y < a.y then 1 else 0)) *
    (if p.x < a.x then 1 else 0)

theorem corridorEdgeFlux_move
    {p q a b : LatticePoint} (hpq : Adjacent p q) (hab : Adjacent a b)
    (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b) :
    corridorEdgeFlux p a b - corridorEdgeFlux q a b =
      corridorVertexFlux p q a - corridorVertexFlux p q b := by
  have hpa' : p.x ≠ a.x ∨ p.y ≠ a.y := by
    by_contra h
    push Not at h
    exact hpa (LatticePoint.ext h.1 h.2)
  have hpb' : p.x ≠ b.x ∨ p.y ≠ b.y := by
    by_contra h
    push Not at h
    exact hpb (LatticePoint.ext h.1 h.2)
  have hqa' : q.x ≠ a.x ∨ q.y ≠ a.y := by
    by_contra h
    push Not at h
    exact hqa (LatticePoint.ext h.1 h.2)
  have hqb' : q.x ≠ b.x ∨ q.y ≠ b.y := by
    by_contra h
    push Not at h
    exact hqb (LatticePoint.ext h.1 h.2)
  rcases hpq with hpq | hpq | hpq | hpq <;>
    rcases hab with hab | hab | hab | hab <;>
    unfold corridorEdgeFlux corridorVertexFlux <;>
    simp only [hpq.1, hpq.2, hab.1, hab.2, sub_self, zero_mul, sub_zero] <;>
    split_ifs <;> omega

def corridorWalkFlux (p : LatticePoint) {a b : LatticePoint} :
    latticeGraph.Walk a b → ℤ
  | .nil => 0
  | @SimpleGraph.Walk.cons _ _ a c b h w =>
      corridorEdgeFlux p a c + corridorWalkFlux p w

theorem corridorWalkFlux_move {p q a b : LatticePoint}
    (hpq : Adjacent p q) (w : latticeGraph.Walk a b)
    (hp : p ∉ w.support) (hq : q ∉ w.support) :
    corridorWalkFlux p w - corridorWalkFlux q w =
      corridorVertexFlux p q a - corridorVertexFlux p q b := by
  induction w with
  | nil => simp [corridorWalkFlux]
  | @cons a c b h w ih =>
    have hpa : p ≠ a := by intro heq; subst p; exact hp (by simp)
    have hqa : q ≠ a := by intro heq; subst q; exact hq (by simp)
    have hpw : p ∉ w.support := fun hh => hp (by simp [hh])
    have hqw : q ∉ w.support := fun hh => hq (by simp [hh])
    have hpc : p ≠ c := by
      intro heq
      subst p
      exact hpw w.start_mem_support
    have hqc : q ≠ c := by
      intro heq
      subst q
      exact hqw w.start_mem_support
    have hedge := corridorEdgeFlux_move hpq h hpa hpc hqa hqc
    have htail := ih hpw hqw
    simp only [corridorWalkFlux]
    omega

end Erdos1212Kernel
end
