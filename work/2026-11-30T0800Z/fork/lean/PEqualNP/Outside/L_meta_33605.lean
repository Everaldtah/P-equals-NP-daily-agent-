import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_33605 : (let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)

let frame := fun j : Nat => j.bits.flatMap (fun b => [true,b]) ++ [false]
∃ (count : List Bool → List Bool) (d : Nat), fast count ∧
∀ (n : Nat), 2 ≤ n →
  ∀ (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))),
  let ends := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧
    ∀ z ∈ neg, ¬(ends e ⊆ z.1) ∧ ¬(ends e ⊆ z.2))
  let proper := fun (X : Finset (Fin n)) (side : Fin n → Bool) =>
    ∀ e ∈ E, e.1 ∉ X → e.2 ∉ X → side e.1 ≠ side e.2
  (∀ R ∈ pos, ∀ e ∈ E, ends e ⊆ R → ∀ f ∈ E, ends f ⊆ R →
    ¬Disjoint (ends e) (ends f)) →
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R S : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
  let fits := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false)

  let size := fun f : Fn => (Finset.univ.filter (fun z : Fin n × Fin n =>
    z.1 < z.2 ∧ obs f {z.1,z.2} ∅ = true)).card
  let hist := fun s : Nat => Nat.card {f : Fn // fits f ∧ size f = s}

  let bank := fun R : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ R))
  let input := header n ++ header pos.length ++ pos.flatMap bank ++
    header neg.length ++ neg.flatMap (fun z => bank z.1 ++ bank z.2)

  ∀ (q b a : Nat), 2 ≤ b → 1 ≤ a →
    let possible := ∃ (X : Finset (Fin n)) (side : Fin n → Bool), X.card ≤ q ∧ proper X side
    let prefixBits := header q ++ header b ++ header a ++ input
    let ell := 2^(d*(q+1)) * (prefixBits.length+2)^d
    let out := fun tape : Fin ell → Bool => count (prefixBits ++ List.ofFn tape)
    (∀ tape, out tape = [] ↔ ¬possible) ∧
    (possible → ∃ (X : Finset (Fin n)) (side : Fin n → Bool),
      X.card ≤ q ∧ proper X side ∧
      ∃ z : (Fin ell → Bool) → Fin (n/2+1) → Nat,
        (∀ tape, out tape = bank X ++ List.ofFn side ++
          (List.finRange (n/2+1)).flatMap (fun s => frame (z tape s))) ∧
        (∀ tape s, z tape s = 0 ↔ hist s.val = 0) ∧
        2^a * Nat.card {tape : Fin ell → Bool // ∀ s : Fin (n/2+1),
          (4*b-4)*hist s.val ≤ z tape s ∧ z tape s ≤ (4*b+4)*hist s.val} ≥ (2^a-1)*2^ell)) := by
  sorry
