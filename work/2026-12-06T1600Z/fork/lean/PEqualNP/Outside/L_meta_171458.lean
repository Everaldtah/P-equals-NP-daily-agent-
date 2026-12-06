import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171458 : (
  ¬ ((∀ c v0 : ℕ, ∃ v : ℕ, v0 ≤ v ∧
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C →
        (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (if (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card < (v * (v - 1) / 2 / 2) then False else if (v * (v - 1) / 2 / 2) < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card then True else (∃ S : Finset (Fin v), S.card = (v / 16) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)))) →
        v ^ c < C.size))
  ) := by
  sorry
