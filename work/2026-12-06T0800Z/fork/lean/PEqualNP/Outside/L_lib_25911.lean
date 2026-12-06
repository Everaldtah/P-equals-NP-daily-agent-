import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25911 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [18, 24, 26], [18, 28, 8], [30, 20, 26], [32, 34, 36], [22, 38, 34], [30, 0, 8], [32, 4, 6], [32, 40, 24], [22, 26, 4], [30, 6, 14], [22, 8, 16], [34, 4, 24], [42, 44, 4], [34, 46, 0], [20, 36, 14], [42, 26, 16], [24, 0, 48], [24, 12, 22], [38, 14, 32], [2, 8, 46], [2, 14, 50], [40, 46, 18], [28, 36, 44], [40, 10, 30], [46, 50, 30], [44, 8, 50], [46, 10, 36], [44, 48, 34], [44, 14, 10], [26, 8, 34], [36, 52, 8], [52, 12, 2], [48, 14, 4]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 37
  ) := by
  sorry
