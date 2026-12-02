import Mathlib
import PEqualNP.Defs
import PEqualNP.MetaComplexity.L115547
import PEqualNP.Library.L3476
import PEqualNP.Outside.L_clb_252

theorem PEqualNP.Outside.L_clb_254 : (∀ c : ℕ, ∃ v0 : ℕ, ∀ v : ℕ, v0 ≤ v → let m := Nat.log 2 v; let k := m ^ 2 + 1; let T := m - 9 * (Nat.log 2 m + 1); ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T → (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → v ^ c < C.size) := by
  sorry
