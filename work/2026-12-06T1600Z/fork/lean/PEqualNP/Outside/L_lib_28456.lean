import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28456 : (
  ¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 9 20) 0 10) 4 ∅)
  ) := by
  sorry
