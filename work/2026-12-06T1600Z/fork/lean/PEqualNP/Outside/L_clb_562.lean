import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_562 : (
  ∃ a : ℕ, ∀ b : ℕ, ∃ (n e : ℕ) (f : (Fin n → Bool) → Bool),
    1 ≤ e ∧ e + Nat.log 2 n < n ∧
    (∀ x y : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + Nat.log 2 n →
      (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) ∧
    PEqualNP.MetaComplexity.HasLeafSize n f (n ^ a) ∧
    ∀ φ : PEqualNP.ReadOnceFormula.Formula n, φ.leaves.length ≤ n ^ b →
      ∃ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card ∧
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + Nat.log 2 n ∧
        φ.eval x ≠ f x
  ) := by
  sorry
