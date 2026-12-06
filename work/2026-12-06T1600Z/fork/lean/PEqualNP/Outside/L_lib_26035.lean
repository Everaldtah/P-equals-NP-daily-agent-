import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26035 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
    ∃ T : List (List ℕ),
    let leafs : ℕ := ((Finset.range T.length).filter (fun i => (T.getD i []).length = 2)).card
    let nx : (ℕ → Bool) → ℕ → ℕ := fun A i =>
      if A ((T.getD i []).getD 0 0) then (T.getD i []).getD 2 0 else (T.getD i []).getD 1 0
    let tree : Prop :=
      0 < T.length ∧
      (∀ i : ℕ, i < T.length → ((T.getD i []).length = 2 ∨ ((T.getD i []).length = 3 ∧ i < (T.getD i []).getD 1 0 ∧
         (T.getD i []).getD 1 0 < (T.getD i []).getD 2 0 ∧ (T.getD i []).getD 2 0 < T.length))) ∧
      (∀ i j : ℕ, i < j → j < T.length → (T.getD i []).length = 3 → (T.getD j []).length = 3 →
         ((T.getD i []).getD 1 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 1 0 ≠ (T.getD j []).getD 2 0 ∧
          (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 1 0 ∧ (T.getD i []).getD 2 0 ≠ (T.getD j []).getD 2 0))
    let finds : Prop :=
      ∀ (A : ℕ → Bool) (i : ℕ), i < T.length → (T.getD i []).length = 2 →
        (∀ R : ℕ → Prop, R 0 → (∀ j : ℕ, R j → (T.getD j []).length = 3 → R (nx A j)) → R i) →
        ((T.getD i []).getD 0 0 < Cl.length ∧
         ∀ p : ℕ, p < (Cl.getD ((T.getD i []).getD 0 0) []).length →
           (A ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 / 2) != ((Cl.getD ((T.getD i []).getD 0 0) []).getD p 0 % 2 == 1)) =
             ((T.getD i []).getD 1 0 == 1))
    tree ∧ finds ∧ leafs ≤ 51
  ) := by
  sorry
