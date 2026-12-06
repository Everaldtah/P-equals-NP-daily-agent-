import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3367 : (
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ (q m r : Nat), 2 ≤ q → 2 ≤ m → 1 ≤ r →
    let C := Fin q
    let V := Fin (q*m+r)
    ∀ (z : V → C),
    (∀ i : C, (Finset.univ.filter (fun v : V => z v = i)).card =
      if i.val = 0 then m+r else m) →
    let J := r + min m (2*r)
    let s := (m+r)/J
    let v := (m+r)%J
    let two := (J-v)*Nat.choose (2*s) 2 + v*Nat.choose (2*s+2) 2
    let price := Nat.choose (q-1) 2 * (2*m) + (q-1)*(2*(m+r))
    let answer := Nat.choose (q-1) 2 * Nat.choose (2*m) 2 + (q-1)*two
    let E := fun (G : SimpleGraph V) =>
      (Finset.univ : Finset (V × V)).filter (fun uv =>
        z uv.1 < z uv.2 ∧ G.Adj uv.1 uv.2)
    let wrong := fun (w : V → C) => ¬ ∃ g : Equiv.Perm C, ∀ u, w u = g (z u)
    let ok := fun (G : SimpleGraph V) =>
      (E G).card = price ∧ (∀ u v : V, G.Adj u v → z u ≠ z v) ∧
      (∀ w, wrong w → 2 ≤ ((E G).filter (fun uv => w uv.1 = w uv.2)).card)
    let fails := fun (G : SimpleGraph V) (F : Finset (V × V)) =>
      ∃ w, wrong w ∧ ∀ e ∈ E G \ F, w e.1 ≠ w e.2
    let count := fun (G : SimpleGraph V) => (((E G).powersetCard 2).filter (fails G)).card
    (∀ G, ok G → answer ≤ count G) ∧ (∃ G, ok G ∧ count G = answer)
  ) := by
  sorry
