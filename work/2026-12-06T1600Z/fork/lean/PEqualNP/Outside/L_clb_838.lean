import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_838 : (
  ∃ c : ℕ, ∀ n s e : ℕ, 1 ≤ s →
    ∃ mu : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo mu ∧
      mu.size ≤ (n + s + 2) ^ c ∧
      ∀ (P : Fin (s * (2 + 2 * (n + s))) → Bool) (f : (Fin n → Bool) → Bool),
        (∀ x : Fin n → Bool, f x =
          (PEqualNP.CircuitLowerBounds.Circuit.mk
            (List.ofFn (fun g : Fin s =>
              PEqualNP.CircuitLowerBounds.Gate.mk
                (if (List.ofFn P).getD ((g : ℕ) * (2 + 2 * (n + s))) false = true then
                  (if (List.ofFn P).getD ((g : ℕ) * (2 + 2 * (n + s)) + 1) false = true then
                    PEqualNP.CircuitLowerBounds.GateOp.not
                  else PEqualNP.CircuitLowerBounds.GateOp.and)
                else PEqualNP.CircuitLowerBounds.GateOp.or)
                [(Finset.univ.filter (fun t : Fin (n + s) =>
                    (List.ofFn P).getD ((g : ℕ) * (2 + 2 * (n + s)) + 2 + (t : ℕ)) false = true)).card,
                  (Finset.univ.filter (fun t : Fin (n + s) =>
                    (List.ofFn P).getD ((g : ℕ) * (2 + 2 * (n + s)) + 2 + (n + s) + (t : ℕ)) false
                      = true)).card]))
            (n + s - 1)).eval (List.ofFn x)) →
        (∀ x y : Fin n → Bool,
          e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
          (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + Nat.clog 2 n →
          (∀ i : Fin n, x i = true → y i = true) →
          mu.eval (List.ofFn P ++ List.ofFn x) = true →
          mu.eval (List.ofFn P ++ List.ofFn y) = true) ∧
        ((∀ x y : Fin n → Bool,
            e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
            (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + Nat.clog 2 n →
            (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
          ∀ x : Fin n → Bool,
            e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
            (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + Nat.clog 2 n →
            mu.eval (List.ofFn P ++ List.ofFn x) = f x)
  ) := by
  sorry
