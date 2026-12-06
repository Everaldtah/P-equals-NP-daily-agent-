import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25661 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : Nat), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.Connected →
    let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
    let degree := fun u : Fin n => (Finset.univ.filter (fun v => G.Adj u v)).card
    let L := Finset.univ.filter (fun u => degree u = 1)
    ∀ (w : Fin n × Fin n → Nat), (∀ e ∈ E, 0 < w e) →
      let W := ∑ e ∈ E, w e
      let legal := fun (q : Nat) (h : Fin n → Nat) (x : Fin n → Fin n → Nat) =>
        (∀ u v, G.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u) ∧
        (∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → q ≤ x u v + x u z) ∧
        ∀ i ∈ L, ∀ j, G.Adj i j → x i j = h i
      let fee := fun (x : Fin n → Fin n → Nat) => ∑ e ∈ E, w e * (x e.1 e.2 + x e.2 e.1)
      let deficit := fun (A : Finset (Fin n × Fin n)) (S : Finset (Fin n)) =>
        let cell := fun u : Fin n => (Finset.univ : Finset (Fin n)).filter (fun v =>
          ∀ U : Finset (Fin n), u ∈ U → (∀ f ∈ A, f.1 ∈ U ↔ f.2 ∈ U) → v ∈ U)
        ∑ U ∈ (Finset.univ : Finset (Fin n)).image cell,
          ((A.filter (fun e => e.1 ∈ U)).card + (S ∩ U).card - U.card)
      let active := fun (t : Nat) => E.filter (fun e => t < w e)
      let levels := Finset.range (E.sup w)
      ∀ S : Finset (Fin n), S ⊆ L →
        let h := fun i => if i ∈ S then 1 else 0
        let P := W + ∑ t ∈ levels, deficit (active t) S
        (∃ x, legal 1 h x ∧ fee x = P) ∧
        ∀ x, legal 1 h x → P ≤ fee x ∧ (fee x = P ↔
          ∀ t ∈ levels, ((active t).filter (fun e => x e.1 e.2 + x e.2 e.1 = 2)).card =
            deficit (active t) S)
  ) := by
  sorry
