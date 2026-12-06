import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_727 : (
  ∀ (m N F W : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool),
    1 ≤ m →
    (∀ (x y : Fin m → Bool), (e x y).length = N) →
    (∀ p : ℕ, (∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ (x y y' : Fin m → Bool), (e x y).getD p false = (e x y').getD p false)) →
    (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
      (N + j = C.output → g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.maj} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
        g.inputs.length ≤ F) ∧
      (N + j ≠ C.output → g.inputs.length ≤ W ∧ ∀ i ∈ g.inputs, i < N ∨ N + j ≤ i ∨
        ∃ h : PEqualNP.CircuitLowerBounds.Gate, C.gates[i - N]? = some h ∧ h.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ ∀ i' ∈ h.inputs, i' < N)) →
    (∀ (x y : Fin m → Bool), C.eval (e x y) = true ↔
      Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card) →
    2 ^ m ≤ 8 * F ^ 2 * (W + 2)
  ) := by
  sorry
