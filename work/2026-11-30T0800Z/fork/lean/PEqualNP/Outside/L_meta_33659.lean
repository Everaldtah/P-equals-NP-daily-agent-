import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_33659 : (let header := fun z : Nat => List.replicate z true ++ [false]
let pairs := fun n : Nat => (List.finRange n).flatMap (fun i =>
  ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
let bits := fun (width value : Nat) => (List.range width).map (fun h => value.testBit h)
∃ (M : Turing.TM2ComputableAux Bool Bool) (c : Nat), (∀ i, Finite (M.tm.Γ i)) ∧
∀ (k w : Nat) (crown : Bool), 2 ≤ k → (crown = true → 7 ≤ k) →
  let nr := if crown then k+2 else k
  let nc := if crown then k+1 else k
  let A := fun (i : Fin nr) (j : Fin nc) => if crown then
    decide (i.val ≠ k+1 ∧ ¬ (i.val < k ∧ i.val = j.val)) else decide (i.val = j.val)
  let Fn := (Fin nr → Bool) → (Fin nc → Bool) → Bool
  let eligible := fun f : Fn => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (if crown then PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2*k+1 else PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*k) ∧
    PEqualNP.Represents.Represents A C ∧ ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)
  ∀ (hard : List ((Fin nr → Bool) × (Fin nc → Bool)))
    (soft : List (((Fin nr → Bool) × (Fin nc → Bool)) × Bool)),
  let fits := fun f : Fn => eligible f ∧ ∀ h ∈ hard, f h.1 h.2 = crown
  let score := fun f : Fn => (soft.filter (fun t => decide (f t.1.1 t.1.2 = t.2))).length
  let probe := fun f : Fn => (pairs k).toFinset.filter (fun e =>
    f (fun i => decide (i.val = e.1.val ∨ i.val = e.2.val)) (fun _ => false) = !crown)
  let active := fun S : Finset (Fin k × Fin k) =>
    ∃ cube : Finset (Fin k × Fin k) → Fn,
      (∀ T ⊆ S, fits (cube T) ∧ probe (cube T) = T) ∧
      S.powerset.sum (fun T => (-1 : Int)^(S.card-T.card)*(score (cube T) : Int)) ≠ 0
  let E := (pairs k).toFinset.filter (fun e => @decide (∃ f : Fn, fits f ∧ probe f = {e}) (Classical.propDecidable _))
  let together := fun e f => ∃ S, e ∈ S ∧ f ∈ S ∧ active S
  let tag := fun e : Fin k × Fin k => k+e.1.val*k+e.2.val
  let vertices := (Finset.range k) ∪ E.image tag
  let layout := List.range k ++ (pairs k).map tag
  let decomp := fun (width t : Nat) (par : Fin (t+1) → Fin (t+1))
      (B : Fin (t+1) → Finset Nat) =>
    par 0 = 0 ∧ (∀ i, i ≠ 0 → par i < i) ∧
    (∀ i, B i ⊆ vertices ∧ (B i).card ≤ width+1) ∧
    (∀ v ∈ vertices, ∃ a, v ∈ B a ∧ ∀ i, v ∈ B i → i ≠ a → i ≠ 0 ∧ v ∈ B (par i)) ∧
    (∀ e ∈ E, (∃ i, tag e ∈ B i ∧ e.1.val ∈ B i) ∧ (∃ i, tag e ∈ B i ∧ e.2.val ∈ B i)) ∧
    ∀ e ∈ E, ∀ f ∈ E, e ≠ f → together e f → ∃ i, tag e ∈ B i ∧ tag f ∈ B i
  let treeword := fun (t : Nat) (par : Fin (t+1) → Fin (t+1)) (B : Fin (t+1) → Finset Nat) =>
    header (t+1) ++ (List.finRange (t+1)).flatMap (fun i =>
      bits ((t+1).log2+1) (par i).val ++ layout.map (fun v => decide (v ∈ B i)))
  let banks := fun z : (Fin nr → Bool) × (Fin nc → Bool) => List.ofFn z.1 ++ List.ofFn z.2
  let x := [crown] ++ header k ++ header hard.length ++ hard.flatMap banks ++
    header soft.length ++ soft.flatMap (fun t => banks t.1 ++ [t.2])
  let W := (pairs k).length+1
  let code := fun f : Fn => (pairs k).map (fun e => decide (e ∈ probe f))
  let lexkey := fun a : List Bool => a.foldl (fun (acc : Nat) bit => 2*acc + (if bit then 1 else 0)) 0
  let member := fun (s j : Nat) (f : Fn) => fits f ∧ (probe f).card = s ∧ score f = j
  let count := fun s j : Nat => Nat.card {f : Fn // member s j f}
  let run := fun (r : Nat) (out : List Bool) =>
    let input := header w ++ x ++ bits W r
    Nonempty (Turing.TM2OutputsInTime M.tm (input.map M.inputAlphabet.invFun)
      (some (out.map M.outputAlphabet.invFun)) (2^(c*(w+1))*(input.length+2)^c))
  let has := ∃ (t : Nat) (par : Fin (t+1) → Fin (t+1)) (B : Fin (t+1) → Finset Nat), decomp w t par B
  (¬has ∧ (∃ f : Fn, fits f) ∧ ∀ r < 2^W, run r [false]) ∨
    ∃ (t : Nat) (par : Fin (t+1) → Fin (t+1)) (B : Fin (t+1) → Finset Nat),
      decomp (5*w+4) t par B ∧ ∀ r < 2^W,
      ∃ cell : Fin (k/2+1) → Fin (soft.length+1) → List Bool,
        run r ([true] ++ treeword t par B ++ (List.finRange (k/2+1)).flatMap
          (fun s => (List.finRange (soft.length+1)).flatMap (fun j => cell s j))) ∧
        ∀ s j, let num := count s.val j.val
               (num ≤ r → cell s j = bits W num ++ List.replicate W false) ∧
               (r < num → ∃ f : Fn, member s.val j.val f ∧
                 Nat.card {g : Fn // member s.val j.val g ∧ lexkey (code g) < lexkey (code f)} = r ∧
                 cell s j = bits W num ++ [true] ++ code f)) := by
  sorry
