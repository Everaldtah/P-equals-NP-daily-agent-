import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2216 : (
  ∀ h D : Nat, 1 ≤ h → h ≤ D →
    let g := D-h
    let I := Fin (h+1)
    let J := Fin (D+1)
    let V := I × J
    let adj := fun (a b : V) =>
      (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
      (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
    let pos := fun (s : Bool) (j : J) => ((if s then Fin.last h else (0 : I)), j)
    let sideWord := fun (A : J → Fin 3 → Bool) =>
      (List.ofFn (fun j : J => List.ofFn (A j))).flatten
    let inputs := 6*(D+1)+2
    ∀ G : SimpleGraph V, (∀ a b, G.Adj a b → adj a b) →
      (∀ (s : Bool) (j : Fin D), G.Adj (pos s j.castSucc) (pos s j.succ)) →
      let good := fun (A B : J → Fin 3 → Bool) (f : V → Fin 3) =>
        (∀ a b, G.Adj a b → f a ≠ f b) ∧ ∀ j : J,
          A j (f (pos false j)) = true ∧ B j (f (pos true j)) = true
      let ws := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (A B : J → Fin 3 → Bool) =>
        C.wires (sideWord A ++ sideWord B ++ [false,true])
      let solves := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
        ∀ A B : J → Fin 3 → Bool, (ws C A B).getD C.output false = true ↔ ∃ f, good A B f
      let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
        C.output < inputs+C.size
      (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Bool → J → Fin 3 → Nat),
        legal C ∧ solves C ∧ C.size ≤ 2000*(D+1)*(g+1)^2*(3*D+1)^g ∧
        (∀ s j c, tap s j c < inputs+C.size) ∧
        ∀ (A B : J → Fin 3 → Bool) s j c,
          (ws C A B).getD (tap s j c) false = true ↔ ∃ f, good A B f ∧ f (pos s j) = c) ∧
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, legal C → solves C → 6*(D+1) ≤ C.size+1
  ) := by
  sorry
