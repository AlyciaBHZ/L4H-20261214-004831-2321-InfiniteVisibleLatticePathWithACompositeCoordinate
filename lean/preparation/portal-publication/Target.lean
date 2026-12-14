import Mathlib

def wishpool_target_prop : Prop := (
let adjacent (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
  (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))
let valid (p : ℕ × ℕ) : Prop :=
  1 < p.1 ∧ 1 < p.2 ∧ Nat.gcd p.1 p.2 = 1 ∧
    (¬ Nat.Prime p.1 ∨ ¬ Nat.Prime p.2)
∃ f : ℕ → ℕ × ℕ,
  Function.Injective f ∧
    (∀ n, adjacent (f n) (f (n + 1))) ∧
    (∀ n, valid (f n)) ∧
    Filter.Tendsto (fun n => (f n).1 + (f n).2) Filter.atTop Filter.atTop
)
