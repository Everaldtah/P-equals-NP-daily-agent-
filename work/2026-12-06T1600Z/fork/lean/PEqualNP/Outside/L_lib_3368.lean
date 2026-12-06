import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3368 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ q : Nat, 3 ≤ q →
    let C := Fin q
    let colors := (Finset.univ : Finset C)
    let clique := fun {V : Type} (G : SimpleGraph V) (a : C → V) =>
      ∀ i j, i ≠ j → G.Adj (a i) (a j)
    let lists := fun {V : Type} [Fintype V] (G : SimpleGraph V) (a : C → V) =>
      let start := fun v => colors.filter (fun i => ¬G.Adj v (a i))
      let step := fun (L : V → Finset C) (v : V) => (L v).filter
        (fun i => ∀ u : V, G.Adj u v → L u ≠ {i})
      (step^[Fintype.card V*q]) start
    let full := fun {V : Type} [Fintype V] (L : V → Finset C) =>
      ((Finset.univ : Finset V).filter (fun v => L v = colors)).card
    let saving := fun h : Nat =>
      h^2 - ((h % q)*(h/q+1)^2 + (q - h % q)*(h/q)^2)
    (∀ (n m : Nat) (z : Fin n → C) (G : SimpleGraph (Fin n)),
      (∀ i, m ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card) →
      let t := ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2)).card
      3*t < m^2 → ∃ a : C → Fin n, (∀ i, z (a i) = i) ∧ clique G a ∧
        ((∃ v, lists G a v = ∅) ∨
          (let h := full (lists G a)
           2*(q-1)*h < m ∧ (q-1)*m*h ≤ t + saving h))) ∧
    ∀ m s : Nat, 2 ≤ m → s ≤ m →
      let V := C × Fin m
      ∃ G : SimpleGraph V, (∀ u v, G.Adj u v → u.1 ≠ v.1) ∧
        ((Finset.univ : Finset (V × V)).filter
          (fun e => e.1.1 < e.2.1 ∧ ¬G.Adj e.1 e.2)).card = (q-1)*m*s - saving s ∧
        (∃ a : C → V, clique G a ∧ full (lists G a) = s) ∧
        ∀ a : C → V, clique G a → (∀ v, (lists G a v).Nonempty) ∧ s ≤ full (lists G a)
  ) := by
  sorry
