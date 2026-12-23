import Target
import Erdos1212Kernel.AlgebraicCorridorPaperClose

/- Alex Chengyu Li, Infinite paths in the composite-restricted visible lattice,
   Theorem 1.1. Adapted modules from crabsatellite/erdos-1212-visible-lattice-path,
   revision 400001f0847afe36a26c588d34445210dbdc116e, Apache-2.0.
   The argument below converts the almost-everywhere conclusion into the
   requested injective path and proves escape from every bounded box. -/
open Filter MeasureTheory Erdos1212Kernel

theorem LatticeTransfer.composite {x : ℕ} (hx : Composite x) : ¬ Nat.Prime x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  intro hp
  have e := hp.eq_one_or_self_of_dvd a (dvd_mul_right a b)
  have h := Nat.mul_lt_mul_of_pos_left hb (show 0 < a by omega)
  rw [mul_one] at h
  omega

theorem LatticeTransfer.escape (f : ℕ → ℕ × ℕ) (h : Function.Injective f) :
    Tendsto (fun n => (f n).1 + (f n).2) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have finite : Set.Finite {p : ℕ × ℕ | ¬ b ≤ p.1 + p.2} := by
    apply ((Set.finite_Iic b).prod (Set.finite_Iic b)).subset
    rintro ⟨x,y⟩ hx
    change ¬ b ≤ x + y at hx
    exact ⟨show x ≤ b by omega, show y ≤ b by omega⟩
  rw [← Nat.cofinite_eq_atTop]
  exact h.tendsto_cofinite.eventually (show ∀ᶠ p : ℕ × ℕ in cofinite, b ≤ p.1+p.2 from finite)

theorem LatticeTransfer.applyLi (h : AlgebraicCorridorPaperStatement) : wishpool_target_prop := by
  obtain ⟨α,_,P,hi,hs,ha,_⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae algebraicCorridorSlopeInterval_volume_pos.ne' h
  let f := fun n => ((P n).x,(P n).y)
  have inj : Function.Injective f := by
    intro m n e
    apply hi
    cases h₁ : P m
    cases h₂ : P n
    simp [f,h₁,h₂] at e
    exact congrArg₂ LatticePoint.mk e.1 e.2
  refine ⟨f, inj, ?_, ?_, LatticeTransfer.escape f inj⟩
  · intro n
    rcases ha n with ⟨x,y⟩|⟨x,y⟩|⟨y,x⟩|⟨y,x⟩
    · exact Or.inr ⟨y.symm,Or.inr x⟩
    · exact Or.inr ⟨y.symm,Or.inl x⟩
    · exact Or.inl ⟨x.symm,Or.inr y⟩
    · exact Or.inl ⟨x.symm,Or.inl y⟩
  · intro n
    obtain ⟨x,y,g,c⟩ := hs n
    exact ⟨x,y,g,c.imp LatticeTransfer.composite LatticeTransfer.composite⟩

theorem wishpool_solution : wishpool_target_prop :=
  LatticeTransfer.applyLi CorridorScale.algebraicCorridor_paper_close
