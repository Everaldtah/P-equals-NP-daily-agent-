import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.PBTest.PB
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

-- 29 Nov (koolkao): parent/move and hash tables split into blocks of 64 entries (PT s b, HT s b) with a block index
-- HB s (first hash of each block), so each lookup shifts a ~2 kbit number instead of a whole level's table.
def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

end PEqualNP.Outside.PBTest.PB

namespace PEqualNP.Outside.PBTest
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

namespace PB.Lf0
def fT : BFn 5 := fun x => (1952513448 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 21, 22, 26, 28, 29, 30]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x46a746a746a746a7, 0x46a746a746a746a7, 0x46a746a746a746a7, 0x46a746a746a746a7, 0xffffffffffff0000, 0xffff0000ffff0000, 0xffff0000ffff0000, 0xffff0000], fw [0x9b359b359b359b35, 0x9b359b359b359b35, 0x9b359b359b359b35, 0x9b359b359b359b35, 0xffffffff00000000, 0xffff0000ffffffff, 0xffff, 0xffff00000000], fw [0xefc6efc6efc6efc6, 0xefc6efc6efc6efc6, 0xefc6efc6efc6efc6, 0xefc6efc6efc6efc6, 0xffff000000000000, 0xffffffff00000000, 0xffff, 0xffff000000000000], fw [0xf3f8f3f8f3f8f3f8, 0xf3f8f3f8f3f8f3f8, 0xf3f8f3f8f3f8f3f8, 0xf3f8f3f8f3f8f3f8, 0xffffffffffffffff, 0x0, 0xffff0000, 0x0], fw [0xfc00fc00fc00fc00, 0xfc00fc00fc00fc00, 0xfc00fc00fc00fc00, 0xfc00fc00fc00fc00, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff00000000, 0x0]]
def NN : ℕ → ℕ
  | 5 => 1285
  | 6 => 4562
  | 7 => 1127
  | 8 => 37
  | 9 => 1
  | _ => 0
def HTl5 : List ℕ := [fw [0xbbdc0300b93ac6e, 0xb4e45880ae6391b, 0xabdb26f0a7873e0, 0xa29be1f09d36ae7, 0x9c62bb809aeee6a, 0x98dc00d096dee2f, 0x9532f540920f7dd, 0x8b54cbd088c9a14, 0x84846b907a3fd7f, 0x79bb3bc0768c6b7, 0x6fae6ec06bfd506, 0x6bb8db705e79ac7, 0x5bad95d05b76758, 0x5a58671059227e2, 0x5876f230570c1be, 0x540fb93053f5dfe, 0x533093c047d0a59, 0x4790670046f6628, 0x4349549041e4975, 0x3fc40a403bfacfd, 0x38c21a303533768, 0x335523b0331811b, 0x2c6dabc02c2a807, 0x29f8bcc028f8923, 0x28252ea028083d8, 0x243604601bdf2ae, 0x185918e01683f56, 0x167e9aa014f71b0, 0x14adc3c012c0660, 0x1121da300e12f04, 0xa1921c00a0b030, 0x992dfe00513a8f], fw [0x16eec46b16b86de2, 0x16b534b2163e0eb0, 0x161741af15bb2f59, 0x15a46601155437b8, 0x153f5244152b850f, 0x15164e9d150e129f, 0x14b981441473c40d, 0x14720eac14676816, 0x142f5aed14293212, 0x13f4e23013d2063b, 0x13cf0bf313c4b3ca, 0x13800028134c9076, 0x134b7bd9132c456d, 0x12d9179812a4ac7c, 0x129a195a120eca6c, 0x11df47ac11d2c7f9, 0x1157006b115362c4, 0x114e75a7111cead4, 0x10f0ac4210d8b3d0, 0x10d7e7651077b99a, 0x10563204101c2114, 0x10118fd7100b57b5, 0xffe200a0ffc7cc5, 0xfdc5c3f0fbc67ed, 0xf75ad300f6b20c2, 0xf5442840f364671, 0xe4bacf50de0e5f6, 0xddf1cff0cf0258a, 0xcd6c88d0cd37856, 0xc6e869a0c59a8fa, 0xc3e650d0c315630, 0xc1f50bd0bf3fb68], fw [0x22d3e87022b9deed, 0x22b4636322783cbd, 0x226ac0cf21a5d766, 0x21891f372178fe8a, 0x21698019212d6337, 0x20d7dbab20aed804, 0x2091dbcc2070a8b3, 0x206494f3206417a6, 0x1ffbc0671fdc5586, 0x1fcadfb31f8424be, 0x1f20bd4a1edde90b, 0x1ec35a841e3d35e3, 0x1e0da5711d8f973d, 0x1d77d1131cf6305d, 0x1caf23921c881c47, 0x1c531f371c1476dc, 0x1bbb5fad1b99721d, 0x1b95062c1b86db5e, 0x1b35dfb61b297c2a, 0x1b1193f61b03aa29, 0x1ac416ed1ab9e8a7, 0x1a9888eb1a158304, 0x1a02431319f88aae, 0x19d064f719af2d28, 0x195965c019584a59, 0x193d9f0519009c35, 0x18ba443218ad371c, 0x187256f118564c29, 0x1835492e1817bbc4, 0x1814ca3517c9df97, 0x17c1b8ad17a68047, 0x178fa209173db714], fw [0x307002ca30696582, 0x303450c52f8e4fd0, 0x2f8cc3262efb0bb8, 0x2de02fd32d6280ec, 0x2d295a112d114b14, 0x2cbc65c62cbaeab4, 0x2c91f12e2c82c61d, 0x2c6504732c61a85a, 0x2c191f4a2be677e4, 0x2bbdc53b2b811a73, 0x2b5f389d2b1df11b, 0x2b15fc5d2acbe5d8, 0x2ab3b3032ab39c42, 0x29dedccf29de4d3d, 0x29a33f8629917565, 0x2968c2bc295b525b, 0x28b5ef50288eb9c4, 0x2825918a28063f38, 0x27fbccc227622fa3, 0x272a3da226fe9d3c, 0x26e6679b26aec3e6, 0x269752f2267e6482, 0x263e792526251a1a, 0x25ae0c6b255764c1, 0x2537e6a824f8d068, 0x24d5eb8f24d491fe, 0x24accf2a23f3c21d, 0x23c74fe8238abb4f, 0x238265b6237fb737, 0x237779102345baee, 0x233f09ae232728e8, 0x2302171922da9cd8], fw [0x3c347c083c342476, 0x3be23e4f3bb0a2bd, 0x3b9ca3fc3b84e009, 0x3b494bc23b311494, 0x3b1b00473af30cc0, 0x3ab967913a8d7d29, 0x3a815fb239e13619, 0x39d7c16039ce2b9d, 0x39b98c4b3929fb97, 0x38fadcb438ef11e7, 0x38cd77b038a4c507, 0x389f050f3879d303, 0x38741164385c80f2, 0x385a01253854ef2d, 0x384a95ee37c3c327, 0x37900ec23787b2f9, 0x3778df4d37366b3d, 0x36dcee9c3672698b, 0x363cef19359de071, 0x35941d98350ff9f1, 0x34f6035c34c5ba88, 0x34a37a4e342735ef, 0x33a6deca3394dc95, 0x3374b1da32fab90a, 0x32dfa0c232c9b3c2, 0x32aa375b32a93fb5, 0x329726a332783499, 0x32521da4323f4a5e, 0x31f99d2231ccd4ea, 0x316a6e6a30ff2d76, 0x30e90bcf309b9b0f, 0x3098c7af30888e17], fw [0x477ac27047520fc7, 0x474f285747352d63, 0x4734f06c4700dd2b, 0x46b5f28d464e4687, 0x46472d2446425c8d, 0x4629ca0a461cc685, 0x4619e91946070294, 0x45d2e1e545cd88cf, 0x45a480d84565a287, 0x4530285d450b7fb4, 0x44f5fdb944f06aa6, 0x447763fd441ed91f, 0x440c9acb43eb61ee, 0x43a5943a42cce316, 0x42c1e5c84276d233, 0x420d038241cf08ee, 0x41b38e21415cc81a, 0x41402a144108d735, 0x40f74f8440bf809f, 0x40b5328840af70e9, 0x409f21f5406e8607, 0x403f75ba403a889d, 0x3fcd38553fc3fa5b, 0x3fbfbf563fa2f418, 0x3f43f3353f16b042, 0x3f01a6b63efda2cd, 0x3eeb16293e407821, 0x3e15cd923de334a2, 0x3dca4d503d922689, 0x3d5e4fa33d195dba, 0x3ccb2ff53cbb265c, 0x3c97b6dd3c631449], fw [0x5524bc8b549a1f61, 0x544c252c53f7d908, 0x53d9470253d91ab0, 0x539f40495389cdbd, 0x53541e1f5313acc1, 0x52bc78a7529a3516, 0x5250eea5523ff2d5, 0x522b1ca4521249ad, 0x51fc5c4f51e6cfee, 0x51d8621f51c25371, 0x51a0765950fe3e8b, 0x4fc3eea14fb76286, 0x4fb621f54f9aeafa, 0x4f4081804ef6ab09, 0x4e89a60c4e08e854, 0x4dd2fc5f4dbdb303, 0x4da58ce94d6b87e2, 0x4d54609a4d3a3a61, 0x4d2948d94cc77670, 0x4ca1ce714c9eadd8, 0x4c63e4094c47fa50, 0x4c0675954be451b4, 0x4bd312044b2b7fe5, 0x4ac7ed7e4ac68895, 0x4a8119224a63fb47, 0x4a158f2049efbd1f, 0x4971a0df4962d6b7, 0x494e53f649033423, 0x48f6d90a48b1e721, 0x489aa0a0482121d3, 0x480897da47ff59e0, 0x47dd558a47cb75a1], fw [0x63b963a9639535df, 0x6361e55f634944bd, 0x62de237f629ff5ba, 0x6260c4d06215ecd7, 0x61e6cc0061d736af, 0x61833999616ccac7, 0x6155cf3e6127aaca, 0x6117ca8d60cda939, 0x60cab20160422b88, 0x5f98d6755f8dc437, 0x5f5578785f1210fd, 0x5e38538e5e32be7d, 0x5d679cbf5d422e46, 0x5d375a7e5cdf7093, 0x5cd91f1f5cd57ee6, 0x5c6ab7345bf0ab1f, 0x5bc59abc5bc54b58, 0x5bb665205b7e0424, 0x5b34c8c25b1fed20, 0x5a96e0f85a765bdb, 0x5a59b9945a222f73, 0x59c617cf59628568, 0x58ec18d758da9767, 0x58a302c4588f527c, 0x58779b75583c4a9b, 0x582b7e44581eda2b, 0x580fe1cc57b0bb56, 0x57a9e8b05799dd18, 0x577accba5734c447, 0x56e8f88556e37d71, 0x565f11fc56049597, 0x55d4416055a1dc52], fw [0x6fef8d7a6fafc0e7, 0x6f8d10c66f7ed9d2, 0x6eefa9066eabd24c, 0x6e47b08a6e387f21, 0x6d720ca16d1b8623, 0x6cc034316ca9d6a5, 0x6c7e397f6c62c6ff, 0x6c57316b6c1d75d7, 0x6c092b706bdab4ef, 0x6bc8004a6b8b5582, 0x6b83c9d36b208efe, 0x6b20376c6b0407e8, 0x6af069f76aee01df, 0x6a54edb16a1d278a, 0x69d0dcf569912ec3, 0x6981adf4696b6670, 0x693fe70b690cb429, 0x690908be68fe994b, 0x6877f9fa68615384, 0x6812b11867d768cf, 0x67b98aa66790d7fd, 0x6780469967410223, 0x670c015967061ee9, 0x66bd2c8c6686d948, 0x660c510565e5dd99, 0x65a8715265a2fc44, 0x659fcf6a65559868, 0x64aeaf876457b894, 0x644a05866427dbe3, 0x6406a4c16400aadd, 0x63fc0ce763fb72ee, 0x63e2165263c407ab], fw [0x7cd91f8f7c919fdf, 0x7c4073907c382a7e, 0x7c2284427c1a0ee0, 0x7c199ead7b8d7392, 0x7b4a39797b340d46, 0x7b259a2d7b23be52, 0x7ac7ad3a7abf24fa, 0x7abb53c17a9692b6, 0x7a92aeca7a8f2787, 0x798e5ff27914d290, 0x78af001678878fca, 0x786bed9d784ee9ad, 0x7825f1b877e2ec00, 0x779dfa177751abcc, 0x769c914f76904b0b, 0x7682c14b76214059, 0x75ad6c2675a81b80, 0x75133e937505fc0f, 0x74f20af074b99904, 0x7499b3d174448af5, 0x743e28a873f3baed, 0x7384a12c737f7911, 0x73663793735bee83, 0x7352140d7346e538, 0x7331562273296164, 0x72f8adc172b3df0e, 0x729e70c972801bbe, 0x7258870f72247763, 0x71a3f939714d3ce2, 0x7140962870f4d514, 0x70ddfff670d12e76, 0x70509fe26ff4ea2b], fw [0x8b2e17c78b1da019, 0x8afbb4538a8f6670, 0x8a54d4898945cc8a, 0x892ee389890e4269, 0x884d3578880994ef, 0x87f0243f87e28622, 0x87e1520887d82bcd, 0x8776f5f4875dcf24, 0x87243fff86fbf4c2, 0x86a89afa86574f2d, 0x8653dd2885cf7f0c, 0x85c4ccf78560135b, 0x854b24f285157c40, 0x84d44be9845c22cd, 0x8454fe3283f63d3c, 0x83d2f05383ca03f7, 0x839ce2d68387d080, 0x83340d0f8324806e, 0x831f65ef831ec8ba, 0x8310094e82dfd616, 0x82bd382d82b24fa0, 0x8257972a8212da6b, 0x81fb99118176a4ab, 0x8135c79b8117144e, 0x8113124480fcf88f, 0x80d2e2e480cbc981, 0x80bf6d9780ae6667, 0x80abc7fa80a5d3e2, 0x8057a4a580217b5e, 0x7fb4c4ba7ea3757c, 0x7e6a2e357e5c9fde, 0x7e4209717ce3bdef], fw [0x986ba8c09854ca82, 0x9836ce6f982e353b, 0x97f51bb497eaac41, 0x97c986fc979ba6a1, 0x979ac8c097640cf0, 0x96ff137596fde698, 0x96f1377b96ac4c3f, 0x9657a52995aa886f, 0x955a30f895229e5a, 0x949484489494346c, 0x948f0f3a93be3a6d, 0x9369774c93368f2a, 0x932a461d9313eed9, 0x92c6b3b692b01aa1, 0x9298ea1a92947e29, 0x926ed335925b29b4, 0x9253b752923557b3, 0x91b960a49193ee8a, 0x91866b8890c29e57, 0x90ae05a79058ddbd, 0x901cb18d90138b52, 0x90033a538ffb6eea, 0x8ff0b8548fb9bc2f, 0x8f975ee78f8e2777, 0x8f628d5e8f38af36, 0x8f3754478ebb615b, 0x8eb7ef568eb1ddd5, 0x8e55c1948db4acaf, 0x8d798e6e8d3c0543, 0x8d1ed1738c53afb5, 0x8c0e4fd88c0c94f6, 0x8c0596e58b82dae8], fw [0xa7606fbaa733c8c2, 0xa6d8fbada692e6ac, 0xa68dc7cda64bb895, 0xa5f6b85ba5ca9f13, 0xa5b52936a588a445, 0xa574c882a572615f, 0xa5250b27a5108584, 0xa4ab76fda4043227, 0xa3f86000a3e7a6ac, 0xa3e230bea3c39eb8, 0xa39910e9a32cd128, 0xa302276aa2e5efe1, 0xa2dacb11a289c0e2, 0xa258d257a23e2703, 0xa21d6918a215745a, 0xa1298b27a0d4ed10, 0xa090ed62a036f3e3, 0x9fbd331a9f9f6c75, 0x9edba0709ebbb757, 0x9e61e2c99e0e9a9d, 0x9d7707479d712f9c, 0x9d2492179cf56a2e, 0x9cdfb9f59c808826, 0x9bac47279b9aa158, 0x9b4f4e5e9b1aa003, 0x9acfddae9acf45a4, 0x9ac6c7e59aad9a1d, 0x9a33e5719a1d72d2, 0x99f4c02999da14d5, 0x99c1cb0d991217d5, 0x98fdfddc98bcefeb, 0x98b8b1899876352e], fw [0xb53c55c1b4c3d413, 0xb45dc7a0b44ec604, 0xb440f08db440a494, 0xb430dadeb42c23dc, 0xb3972edab3662992, 0xb3339c73b3176cef, 0xb2dbc02eb2af895c, 0xb262c21eb25b8004, 0xb213b37db18f41c2, 0xb1524ebdb0f0179c, 0xb0b8361fb062b7a1, 0xb0297394afff253a, 0xafd38cf5afccefad, 0xafaf4be4af97daf0, 0xaf3a70d5aec92752, 0xae78574aae6bc1ed, 0xae386ea6ae1ed4d9, 0xae05fe98add6738d, 0xad58db96ad017a43, 0xacc2148eac8b434d, 0xac82edb4ac4642ec, 0xac33bf85ac27b0e6, 0xac029f17abf57b59, 0xabc53285ab714314, 0xab214f66ab162a96, 0xaad53c3faa798688, 0xaa7429d7aa58c89d, 0xaa1b9badaa11ad23, 0xa97b3a7da965547a, 0xa95ae4dda91343cd, 0xa8cc4ce7a8214548, 0xa7fea573a79b130c], fw [0xc4d2745cc4cb0e61, 0xc4b12abbc487d7be, 0xc46b61eec4420a0a, 0xc431c483c4319c92, 0xc2a613d1c1985c0e, 0xc180911fc17a5b01, 0xc15ae62bc1167881, 0xc0dbeb8ac0d6fe6d, 0xc002ac20bff65107, 0xbf9e1c86bf9a8006, 0xbf9a189dbe9fb112, 0xbe7a3a6dbe66daed, 0xbe4ea054bdfe2173, 0xbdf22e4cbda4024c, 0xbd7b2f1dbd77b546, 0xbd41d48abd05cdcf, 0xbc8d8e1bbc06e4ef, 0xbbfb4108bbf6c8ab, 0xbbaabf59bb9bb0ab, 0xbb980633bb97aea1, 0xbb6e80a7bb3e4855, 0xbadd0b74ba09b30f, 0xb9f6fdb6b9c8d4a4, 0xb969ed80b95fdcee, 0xb9495c17b8f164fd, 0xb897d514b889025c, 0xb85e44beb8084f32, 0xb7ff5a07b72dc3c8, 0xb7122270b70edf5b, 0xb70d8a6ab66308ea, 0xb6599db2b649e21a, 0xb5f14599b53ff01e], fw [0xd03760cad01dc661, 0xcfdca88ccfb67a8b, 0xcf90d276cf59c357, 0xcf4eba07cf418f56, 0xcf393820cf0df6ad, 0xce92c975ce8954e8, 0xce591cd8ce20b355, 0xce0c07b2cdffbf74, 0xcd75f7d9cd31136f, 0xcd040d94ccebe9ec, 0xcca61c38cc9cc88e, 0xcc764a8acc6f87d4, 0xcc6d2408cc188ae7, 0xcc10a588cb88ad08, 0xcb32caf6cb23fd17, 0xcab204f0ca9ac7e8, 0xca5d5018ca2cee3e, 0xca0efe18c9c0089d, 0xc9bbf0a4c999ad13, 0xc93ffdb8c93b109b, 0xc9187d78c8c48259, 0xc8bd97a3c869914d, 0xc83e0ba5c7fe2acb, 0xc7fdb688c7fa5f4e, 0xc7eb9e27c7b1318f, 0xc752685dc7135a82, 0xc6cad54ec6b599f2, 0xc6a9ae77c6981551, 0xc661ab17c650f12a, 0xc61dbd53c5c238bf, 0xc58050b0c57d340f, 0xc57cf8e3c4dcb830], fw [0xd9fefb38d9fa6b23, 0xd97ee212d970bdef, 0xd9603ccdd9397325, 0xd907aea3d8fb63c6, 0xd8d8c06bd89b72f8, 0xd82dd076d817428a, 0xd8157cf8d80ed3f1, 0xd7ff56c3d7f73307, 0xd7d520cfd7a2c64e, 0xd76a93ded74e2b97, 0xd70d72dbd6cec662, 0xd6ce28fad6b24a87, 0xd6984e72d64c82b0, 0xd63778dad5fda2e9, 0xd5c7fe6ed58cf375, 0xd5646c07d537cb8b, 0xd532367ad4d82813, 0xd4d39a02d4cfa622, 0xd4b1aa0fd4994a49, 0xd47a33b6d44c050d, 0xd42c07e3d3f826a7, 0xd3ea5e1ed3c8757c, 0xd39470ddd3648345, 0xd3574d4bd316171e, 0xd2f0451dd2d6276d, 0xd2cf8732d2c0da1e, 0xd274d7efd25ec941, 0xd2522c2bd21f651d, 0xd1f69456d1d50c98, 0xd1b182b5d175d3d8, 0xd1605737d1355e6a, 0xd0a4f0d2d0606471], fw [0xe493ed2de47e8c22, 0xe43a3e35e3f1e1bb, 0xe3ed049de3e98709, 0xe3e985c3e3ae065f, 0xe31cedd4e30c6279, 0xe304f4f3e2c69fcd, 0xe28341d0e281054e, 0xe2630d66e21faf69, 0xe2037fe5e19b9c52, 0xe18fda7ae16a1f09, 0xe13cd299e11f6229, 0xe1120d0fe0d054f2, 0xe07f0dc7e07b54b8, 0xe04a3376dfe9d476, 0xdfa9a784dfa5f363, 0xdf9cb906df9521e1, 0xdf818da4df5f99fa, 0xdf4bc895def14e62, 0xded3adf7deb902a3, 0xde759b28de2c0b91, 0xde18c952de0596e6, 0xdd9aa75fdd6d95ff, 0xdd4d3e30dd3d1c4b, 0xdd0cd486dce66c68, 0xdca79973dc25bda3, 0xdbae2784dbae263e, 0xdb92a54ddb59896d, 0xdb3692f7db2ba4a2, 0xdafce44ddaf5b535, 0xdae18e4fdada18bd, 0xdac2db6fda89763d, 0xda59fdc2da2e3d51], fw [0xf31c7171f30d9eb9, 0xf2dde48af2bf78ae, 0xf2b9c46bf28ceb8f, 0xf19226c7f0ded0bb, 0xf0b7f220f0915ffb, 0xf0846f04f080ce97, 0xf0418a21f034aa4f, 0xef603ae8ef48481c, 0xef1446d0ef067036, 0xeee263fdeed36261, 0xeed041dceec59309, 0xeeb0ec59ee46cb21, 0xedd535aaed9c094c, 0xed4a8d84ecf11191, 0xeca5a140ec12b690, 0xebac75f0eb2b8a75, 0xeae753feeabc64d3, 0xeab99d5aeaac2ffd, 0xea841929ea83c197, 0xea6303acea518c0a, 0xea514f2de9ce3137, 0xe9ca6f5ae98643f6, 0xe8fdc954e8fb1ad5, 0xe8f409f3e8d687f6, 0xe8cef09be8a37136, 0xe87d7ab7e8560076, 0xe8356f0de7dd77f3, 0xe74094e7e70482d5, 0xe6f46228e6cf1c5e, 0xe621ffa4e5df7b44, 0xe548340be51506e4, 0xe4f42e64e49c20e8], fw [0xfe766df1fe06840d, 0xfdf536a1fdd9e43e, 0xfdd771fbfd8cefae, 0xfd79afcffd2e15af, 0xfd2dcd1cfc73e666, 0xfc66bf91fc5595d4, 0xfc418218fc29e962, 0xfc245319fbfd953f, 0xfbf935bffba5b2d4, 0xfb5b9acafaf9f2b1, 0xfaf62191fa9d1258, 0xfa87487dfa6f3f60, 0xfa35d5bbfa1f1c63, 0xfa1eddecfa0f814b, 0xf9cd864cf9c9dc55, 0xf98d577ef8fb110e, 0xf8eb5f7df87f61d0, 0xf8785cbbf8761ca8, 0xf83a6fe7f8215a13, 0xf8128a41f804fb62, 0xf7baadfcf7ac5a4a, 0xf7ab3ff7f7a54bdf, 0xf7a0fc0ff70ba161, 0xf6949835f6476998, 0xf6326ecaf5a271df, 0xf57ffe6cf57ec17d, 0xf52af589f509b36e, 0xf459a7f3f43b15ed, 0xf431a096f42116fc, 0xf416041ef3ee89dd, 0xf3e8f394f3c968b6, 0xf35054def31daf88], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffbb2ed0, 0xff91bae8ff3feb4c, 0xff21c857feda32b6]]
def HTl6 : List ℕ := [fw [0x33898e803263c9a, 0x322f706031bb650, 0x31800d002fb4cc1, 0x2df419902d3ff39, 0x2cd3d2402c772cf, 0x2c4355802c38b85, 0x2b14fa602b0db4b, 0x2acf65b02a924ef, 0x2a39bfb028252ea, 0x27c7897026f7e41, 0x267746b02613b4b, 0x258311002505592, 0x24468b9023263ba, 0x22e9d27022724bf, 0x1f7594401f04bcb, 0x1efa63001e85d8e, 0x1e48b6e01c7c580, 0x1c3bccf01bccb10, 0x1bc79c401a6c633, 0x1a5fb6e01901ba7, 0x18a4f680165dea6, 0x15f51cd01461ea3, 0x1403dc300fa534b, 0xf4313d00ed7e3c, 0xd5bf9700ccb8e4, 0xbb3f6c00bac9e1, 0xb1807800aa89b1, 0xa849ce0089ebd5, 0x66f11b0057b648, 0x528f6900510a35, 0x4b495d004568a4, 0x3d9003001a3810], fw [0x702f08806ff2b79, 0x6fae6ec06f07fbe, 0x6e967de06d5b2b5, 0x6b8212506b807be, 0x6aff7d306abe0a8, 0x677a1920650891d, 0x639bb230638af9f, 0x6260e1a06240df4, 0x60a203d05fee586, 0x5e0103a05bb7cdd, 0x5bad95d05bab756, 0x5b7675805736c6d, 0x55dec2a055724ef, 0x539d7cd052ea37b, 0x52e72460524ef62, 0x51d24e305172fea, 0x50e266b04f9b350, 0x4f2340f04de2b06, 0x4b87d210499d71e, 0x497248f0492fb4c, 0x482f0c404790670, 0x470f43504634c75, 0x44ede8e044e5496, 0x449090b043a6835, 0x42f6695041e4975, 0x412edf403fab636, 0x3eb7e5803d7efef, 0x3d3bc8f03cd7ebf, 0x3bfacfd039d8891, 0x39bd53303989756, 0x3852b3803844125, 0x34d077b0342d400], fw [0xac0dc320aaaddc6, 0xaa91c210aa029e7, 0xa92f6300a920379, 0xa7cbf950a60379c, 0xa5ce9b80a4c6fbc, 0xa4a8a080a48bacc, 0xa1a3a2f0a0630c9, 0xa03250509f7d913, 0x9cbe41609c9f0d4, 0x9c62bb809c5aeed, 0x9b668ef09b5c755, 0x9aa30d109aa0475, 0x99f5c65099ed26c, 0x99422cb098ce87a, 0x97d12aa096bc348, 0x958d7430950a58d, 0x93508cf091592a6, 0x913560e09111f1c, 0x90e9bdf09053498, 0x8f0a39108da3984, 0x8bc4b7e08a64915, 0x8a1a4f608a1a231, 0x897af85089315cd, 0x877485208757999, 0x87256f608714b72, 0x86f6ca40865350f, 0x864309c0836ee58, 0x8096b4907cd9bd0, 0x7c4d73807af1279, 0x797c3ae0784ce4b, 0x76a2a200755edbf, 0x742c28b073001e0], fw [0xe59758e0e44c225, 0xe1a4ee90e17b487, 0xe09ad190dfcf553, 0xdf9be410df616db, 0xddb1f520dd1211e, 0xdc1fe580dc1b933, 0xdaa4b0b0d9b335f, 0xd994baf0d963015, 0xd9284740d8d3c5a, 0xd604ee70d5709fd, 0xd522fba0d447404, 0xd38d3060d2eda9c, 0xd2de6e90cee9d53, 0xcdbf5ff0cd2097d, 0xccf2fba0c7b0db0, 0xc59a8fa0c550c86, 0xc4a09df0c3d4487, 0xc390cf30c1de54e, 0xc1a59080c0aa7a9, 0xbff824f0bf65d95, 0xbf5b6410bf52a9b, 0xbe9939c0be85353, 0xbd9c6490bd7f838, 0xbd734b80bbfa0aa, 0xbafd43f0b93ac6e, 0xb8727a60b7b72a8, 0xb791eed0b785b9d, 0xb667ac90b607d8f, 0xb5e568b0b18e59a, 0xb0a997e0af68897, 0xaf4a8770ae6e6ed, 0xae051fc0ad1c7a8], fw [0x11cac8eb11c08bb4, 0x11991afd1196cf8b, 0x1195a124118dc9f8, 0x1175de36116da469, 0x116495ef116461f0, 0x114af47d114926c5, 0x114057341128d27d, 0x111cead41118d638, 0x111741be11159909, 0x1100904710f157b6, 0x10e0e35a10c9473d, 0x10b4cd8910acaaf7, 0x108d409a1075566e, 0x1072b088106a7ac4, 0x105bac9f1050505a, 0x103a38b9102958fa, 0x1025082a1015f47f, 0x10118fd7100ce6c8, 0x1007da4c1000393e, 0xffbd5dc0fe361b0, 0xfbc67ed0fa69351, 0xf87dbc20f84482d, 0xf80ae010f763aed, 0xf6b20c20f544284, 0xf4d7a0c0f4bbe83, 0xf482d080f364671, 0xf2cbc210f11123a, 0xeff589b0ef0c573, 0xede30710ebc3782, 0xeb585760e882022, 0xe8603130e7a60df, 0xe740f240e67e350], fw [0x14712b7a1463947d, 0x145ed87d1459c86f, 0x1450bcd614429958, 0x143fc36e143c0a66, 0x143ae1d41438ffa5, 0x14321cf8142f66a2, 0x142f014c1423b2d8, 0x141e64d7140e0300, 0x1409d4d914067245, 0x13fdbe7613eb33c4, 0x13e9b31813e20224, 0x13e1b37313dd311b, 0x13dc6dcb13cf77bf, 0x13c2872b13b49d6e, 0x13b3bb22139d5d36, 0x1399de3d13957590, 0x1385856913800028, 0x13599ce0134492af, 0x13339b121324ee60, 0x13224672131673fd, 0x131559e31302b387, 0x12fc3bb712fb5157, 0x12ed8b5412e8e496, 0x12e5ed9912e22085, 0x12cd62fe12bee697, 0x12a8a40b12a2cc10, 0x129a195a128fe5ac, 0x128e9814126700fa, 0x1264c39f12102af9, 0x12036e9311f7c74f, 0x11efd14311da31f1, 0x11d6c68511d13906], fw [0x18c2671118ac54c7, 0x183f839318314acb, 0x181ec13518035ba9, 0x17f76a7517e4c02f, 0x17c5e04717c5b5d1, 0x17b779df179dd014, 0x177760a217748f2a, 0x1768e6c91765d0ac, 0x17509d31173ab820, 0x17298c7217141443, 0x170fffa016eb234e, 0x16cfc0ba16cdd7e9, 0x16a8d453168bf2b8, 0x168021aa165a30a2, 0x165965991655ae6e, 0x164e9649162efe22, 0x162b31c51611da6d, 0x160ee60915fd5ddd, 0x15f5f11c15dbcb6a, 0x15db01d115c79f5e, 0x15c336b115bb2f59, 0x15aa4b6115a88632, 0x15a04655159bae6c, 0x1589b8be15899311, 0x15888b441580a573, 0x1545a3af15361bab, 0x153341e8152cf3ee, 0x150e129f14fb9ab2, 0x14f2414414dd05d9, 0x14ae1c0d14a4a5cc, 0x14a28992149f9ccd, 0x1499d8b8147562fb], fw [0x1c61d0a41c5b9502, 0x1c45345e1c43eb4e, 0x1c380d4f1c31d869, 0x1c3165da1c25ca01, 0x1c208c201c1b2cfa, 0x1c17cd501bfdf06b, 0x1bd8bcbb1bbdaf0e, 0x1bbd91911bb88f99, 0x1b96b32d1b8a9c75, 0x1b7ff2341b66d08f, 0x1b63fb731b604de5, 0x1b57166c1b50b968, 0x1b38f0e61b36b0dc, 0x1b3376eb1b32c1da, 0x1b2c530b1b23b0ab, 0x1b1faae91b03aa29, 0x1af8751d1ad4dadd, 0x1ad0c95a1aad27b4, 0x1a9d10791a9cbd70, 0x1a9888eb1a53e371, 0x1a363eac1a24c6f6, 0x1a2473ae1a21b6d2, 0x1a10342b1a0c988b, 0x19d73ee319d100a9, 0x19c1e80819b9dfe0, 0x199b1bba19957eba, 0x1981ed3619771bfd, 0x19771bed197592cf, 0x1969dfae1968f20c, 0x1964320219584a59, 0x193d9f051925c5c1, 0x18ea6e1818dbc87c], fw [0x1fae76251fa99f81, 0x1f7fd1eb1f782671, 0x1f677fb91f6679e5, 0x1f64ebf71f5fe2b6, 0x1f4f9c241f4c69c3, 0x1f3f68f61f3267a4, 0x1f2e8ac01f2dfef7, 0x1f2c960e1f20bd4a, 0x1f09376e1efabe97, 0x1ef1acc81ee433d8, 0x1eded7271ed567e4, 0x1ebe42d01ebd77c7, 0x1eb963e41ea81771, 0x1ea15a821e961c97, 0x1e9310501e747f95, 0x1e6e2ded1e3f13ff, 0x1e088e4f1df3924e, 0x1dedcaec1debe2b7, 0x1dda09b91dcd6ffa, 0x1dc3b77a1dc0fa86, 0x1dac9e9b1daa83cc, 0x1da0d8b11da079f5, 0x1d8e8c2d1d849552, 0x1d74e4fd1d7276b7, 0x1d7151601d6082fb, 0x1d4118071d36fa37, 0x1d26535f1d1e4898, 0x1d13fcae1d062dd0, 0x1ce949811ce329b6, 0x1cd975291ca6ab86, 0x1c99db651c881c47, 0x1c7d04151c789aa6], fw [0x2345baee2337570a, 0x23374edc2336597b, 0x232c25e82329daad, 0x23275ddd232728e8, 0x2302171922fe5a13, 0x22fb8f2522da9cd8, 0x22c20a9222bc6038, 0x22a81f9d229eeda1, 0x2297058c228f42f6, 0x226737b4223fddaa, 0x223fc9ad221df20e, 0x22199c772204d528, 0x21dc374621d9fc8f, 0x21d67b3f21cd043a, 0x21c833ac21bb7161, 0x21a76f7021a6021c, 0x2178fe8a2172d9b9, 0x215c021921511161, 0x212f6649211b4f43, 0x210e9428210b77c8, 0x210636fa20e054d2, 0x20de2d1620cfcd92, 0x20b3b70a20ada0f7, 0x20a1433a208e3cb0, 0x208acaab207279a4, 0x2069dfc4206028a9, 0x2052966a204a2447, 0x2035f3e920322c39, 0x20078c0a20013fcc, 0x2000882b1fdf9432, 0x1fdde7231fdb1c0c, 0x1fd2fd211fce99d2], fw [0x26fe9d3c26fc4359, 0x26f9a25526f61c15, 0x26f4c36926e376f6, 0x26dfe14426d17a4d, 0x26ced74726ce7a07, 0x26cb4b4126c3395e, 0x26b1acd726a34b97, 0x26a2e76c269e03d0, 0x269752f2269533c6, 0x267a7384263fb930, 0x263565cb262ef1d3, 0x262c3554262a88b4, 0x2627423c262358db, 0x261900a12604eadf, 0x25fc5a0b25d6b54d, 0x25cb296425c29226, 0x25c249ae25a5d7c5, 0x25a3f45c255a6817, 0x2543d10c2533931e, 0x24fcb64924e54edd, 0x24d7fc5b24d5eb8f, 0x24d53aea24c0ae7e, 0x24beda9d24a7124c, 0x24a1d4f224998f0b, 0x2497c4d224521a0b, 0x245203f7244ce83a, 0x24379cfd240d23ea, 0x23cee19123adf00c, 0x23a6db2723a18eff, 0x2383cb7c238265b6, 0x2376ee212367b290, 0x235f103023538d90], fw [0x2a7399fd2a68e756, 0x2a464c752a44853f, 0x2a4099572a258959, 0x2a09a9c429dfb108, 0x29d2575929cbe868, 0x29ac65e429a982ec, 0x29a521a729973415, 0x2951728829452802, 0x2942ff3b293a4f44, 0x293962182933e296, 0x2915619229010903, 0x28f29a3428e4aee2, 0x28dddcb528dc48e7, 0x28c82cc028b4bf43, 0x2889d712287da5fd, 0x28649a59285661b7, 0x2854e2ad283264cc, 0x28322fd228256dbf, 0x28167b9128128853, 0x280db0a227f46fa4, 0x27dc74b527cfcc05, 0x27ca8c1327c13c1e, 0x27bb8ea7279e49c3, 0x279679d22794d195, 0x278b7698278afba9, 0x2787c94827781ed3, 0x276ff11f27622fa3, 0x275df859273c2bc3, 0x2735a9a227321ed9, 0x272d0c4d2723150d, 0x272180da2715af88, 0x270272e927019f76], fw [0x2e1de4ef2dffc11b, 0x2de34fe72ddccdbd, 0x2ddac0662dd6923f, 0x2d8733452d6d7cad, 0x2d6280ec2d606ea9, 0x2d4586eb2d4021ed, 0x2d0b63202cf088cf, 0x2cd933a32cbe55d6, 0x2cba9a102cb1e9e3, 0x2cae0ee22c8d7990, 0x2c8939f02c75baf9, 0x2c72fc822c713618, 0x2c6910602c625f0e, 0x2c4b86452c48836f, 0x2c36366e2c1cb09e, 0x2c0aed552c05ba9d, 0x2bf04e272be405d2, 0x2bd0215a2bb96a3e, 0x2bace0ee2b9df66c, 0x2b8a646b2b81f8bd, 0x2b72b68f2b71689f, 0x2b6ffc612b46ff8c, 0x2b3cd1f42b3c6c7c, 0x2b2ef7662b2abd6f, 0x2b280e3b2b19fa24, 0x2b1728b72b15fc5d, 0x2b1348112afff773, 0x2af726a32ae4f32a, 0x2ac714272ac51f75, 0x2ac3fc772ac3499f, 0x2a8fcb402a7d1a12, 0x2a7c11ad2a7620f7], fw [0x318207123175e2a3, 0x315d2e6d313c6888, 0x313aaaf53116b915, 0x3111668330b90582, 0x30b0a67030aefdb7, 0x309ef336309319e8, 0x309255a030920e64, 0x308e92ac308dca49, 0x308094563072e985, 0x306dc451306b7b6a, 0x306965823065ee58, 0x3057640430491027, 0x3032319930025bf1, 0x2fe175f22fd02664, 0x2fc17aea2fac59c9, 0x2fa752622f9a71a2, 0x2f8593082f7fbc71, 0x2f74bec02f65a865, 0x2f5ce05f2f467973, 0x2f43c93e2f317b9a, 0x2f2aae862f1b40c9, 0x2f17694e2f09d98c, 0x2f070e812f038abf, 0x2f0215fe2ef1c202, 0x2eed38082ee2b246, 0x2ee139c02ed0934b, 0x2ecfe0712ecd00e0, 0x2eb2b1082ea37c1a, 0x2ea020252e9ae6c7, 0x2e927fe82e612ca0, 0x2e54e99f2e51fe7d, 0x2e40a9042e2dbc25], fw [0x34e0a1d434d9cd27, 0x34c3a53234b71a4c, 0x34b4c1a234ac959d, 0x34aa50d634a37a4e, 0x347d3849346d5970, 0x345631fd34411a22, 0x343f6dda342c3b19, 0x342badac3425eac3, 0x342538ea34110258, 0x33f8bb2a33dc256c, 0x33d40e8f33c8a527, 0x33c029c233acc824, 0x33ab11ba33a49017, 0x338f1fe3338aef8e, 0x336e49a8335761ba, 0x3350082b33438f87, 0x3341d243333af184, 0x332361ec332052af, 0x330924ec32fe8b64, 0x32fab90a32ea92e6, 0x32cf8d8832cb2ac5, 0x32bfcf8532ab256f, 0x329e06d6329726a3, 0x328e468032899b87, 0x3281abfa327a734a, 0x3267587c3260e8de, 0x323f4a5e32124f90, 0x320db6de3205d068, 0x31eeb3a731d2939a, 0x31be725f31bd7504, 0x31b4e5bd31af9e7b, 0x319d7446318f6cc9], fw [0x38e0c71138cebc81, 0x38cd77b038cd6de9, 0x38c2737938a923c2, 0x389c97cb389643c7, 0x387e37933879d303, 0x3871134c386d911e, 0x3857d63e3833e820, 0x3822762f380e4460, 0x380b85e938031a9a, 0x37ca525737c0f28d, 0x37bf136f37b80a2c, 0x37a070a2379e4404, 0x3783c27b377f28c3, 0x377b06d7377089b4, 0x3760b441375b7f9a, 0x373c14e4371c9945, 0x371a8224370b3ff6, 0x36fef8f536d5d271, 0x36d55b5b36c2073a, 0x369049243683d6a4, 0x367c0889367834f8, 0x3666e8ea36638c1a, 0x3659447436467a43, 0x3640dfeb361a3c31, 0x360eaa5e35ff9d30, 0x35eb3e6f35dbeb89, 0x35a4341b359c0ac9, 0x355ef9bc3555df4c, 0x355421f8353ea425, 0x353930e935226804, 0x35213ddf35122110, 0x34fc257e34f63333], fw [0x3c5c61ac3c50ca67, 0x3c4c61dd3c2a97cb, 0x3c256a4c3c1784f1, 0x3bdfef9c3bd25bd6, 0x3ba2723b3b83a72e, 0x3b7651093b72918c, 0x3b648b613b629d92, 0x3b361cd53b2ece16, 0x3b251fe93b1822a7, 0x3b00192a3aec34c2, 0x3ae572283ae2708b, 0x3ae11cbe3ad961c5, 0x3ad5a6923ad5339e, 0x3ac4fb0c3ab992ce, 0x3aa5fcdc3a74dd32, 0x3a4daf153a4c9085, 0x3a4567493a343bd9, 0x3a2b094f3a22848d, 0x3a18f7eb39fffec2, 0x39f4209d39eafe00, 0x39e8c11b39e58083, 0x39dcd3a939b62d09, 0x39a7ae293992a48d, 0x397578b13974b0b7, 0x39512e87394ad048, 0x39369cfe39338c74, 0x392a2b1b39272b01, 0x3926d5cf39260071, 0x392566df391fdb5f, 0x39121aa83911a51d, 0x39064d2539048d05, 0x38f6209238eb87f5], fw [0x403f75ba403a889d, 0x40377a9040186431, 0x4017bc573ffa72f4, 0x3feebb643fe52184, 0x3fdd6aac3fc3fa5b, 0x3fbf22003fb9dde4, 0x3fb696d03fa0e07f, 0x3f96df1f3f74aed3, 0x3f62c7633f47bf95, 0x3f3b11e03f2a3de7, 0x3f27a94a3f0d42f7, 0x3f06d30f3efda2cd, 0x3ee7e8d23ecd6aba, 0x3ec8ca6a3ebf3629, 0x3e7057533e171f28, 0x3e03d9303dfc3b90, 0x3dfa8c3b3deb04e1, 0x3dd9afe73dd93f23, 0x3dd57a6c3dcf353e, 0x3dbacf6b3dae002b, 0x3d6e7ef23d622785, 0x3d53f6463d4d8095, 0x3d430d6d3d370a52, 0x3d3192b83d25eaea, 0x3d04c7753d0316e1, 0x3d020fdc3cfad468, 0x3cf5b7d43cf41a9e, 0x3ce9903a3cc05fbf, 0x3cbc5a4e3cb0c64b, 0x3ca10ad23c987758, 0x3c848bdb3c7d9222, 0x3c5d24ea3c5ccd58], fw [0x431f1d1c431eba56, 0x431c4be243110617, 0x4305cae243003eeb, 0x42ff69de42fa15f6, 0x42f5e7cf42e9d16c, 0x42d39ad142d300dc, 0x42bb8ab542b7316a, 0x42b496c34287f00a, 0x425bf75e425a90a1, 0x424edb4842479533, 0x423592f642355f7f, 0x421fae08421a3f37, 0x420d203441ff2232, 0x41fb0f0f41f4789b, 0x41eec67d41d2008f, 0x41b859d641b540b5, 0x41b49e3d41b10142, 0x418e47d741762cd6, 0x4175b74b417474f0, 0x4171fc83416ab645, 0x416337384141acaa, 0x413aaac0412a4554, 0x41089e2141066bb6, 0x40fd245140fc3def, 0x40e3b47340dd102b, 0x40d5257a40d1a34c, 0x40c9303640c1296e, 0x40bd4bfc40b29859, 0x409335c3408dc994, 0x4072568e406c276c, 0x406a8ce6406580fe, 0x40604685404fa3b3], fw [0x48632ef34828efbb, 0x4822cbcf4811d8b7, 0x47f0e15847df677b, 0x47bdb0d447b3036b, 0x47b00e584778fc4c, 0x476ae53d47628e86, 0x475dd6454735fca3, 0x47234857470dea9d, 0x46f7f07946ee99f1, 0x46d6471246c74b5c, 0x46b5f28d46a2ec02, 0x46766a474654ff8b, 0x4650997d4644cc74, 0x46406511463d9682, 0x46250c7146000f05, 0x45e95fb0459b1fd4, 0x457e09ea45575629, 0x455620a84545788f, 0x4538ad55452f7a23, 0x4524c644451c7dd1, 0x44fe984c44ed3296, 0x44ebc5f7448ea9f9, 0x448bba9f4487c162, 0x447dc3f74466e44c, 0x4465f750445bf2af, 0x4451172a444d38d1, 0x443c2626443543ad, 0x441906e44407c93e, 0x43d6a3ba43b4b61c, 0x43a5943a439a2f03, 0x438f66474380fe4e, 0x43717c5a4332fcc5], fw [0x4be16fc74bde7125, 0x4bd58e884bd31204, 0x4bc9dbb94bc855ac, 0x4bb3a0344ba872b5, 0x4b9a124e4b753e66, 0x4b6173aa4b4de39a, 0x4b3b9e704b38fbc1, 0x4b3147544b2530f1, 0x4b22195c4b173508, 0x4b11dcf74b0b9082, 0x4b02fbc24af45963, 0x4aef17214aeebf83, 0x4ac2132b4aa9a487, 0x4aa17f1b4a811922, 0x4a749e194a68e123, 0x4a5a49cf4a4ea28b, 0x4a3cd9f84a158f20, 0x4a1232f54a0d6014, 0x4a0bbddf49fad74a, 0x49efbd1f49ec91d1, 0x49d5b63b49cfe9fc, 0x499d9cac499ce3ca, 0x4985d8574962dc42, 0x4961367f49604365, 0x4937be9649379d74, 0x49145a6049118011, 0x48fc88f348f8ab81, 0x48f7eb7b48f1dbc2, 0x48c83eb948c458b3, 0x48ad498248a786f1, 0x489d50dc489c9dd7, 0x4890e3f1488191b0], fw [0x4fa854464f9fca00, 0x4f9aeafa4f922404, 0x4f8764594f7edfb0, 0x4f76dda14f62c83b, 0x4f4c3b9f4f1b4d49, 0x4efdc3914ef90848, 0x4ef212f74ef18727, 0x4ed7f62a4ec33a3e, 0x4ec10ccb4eb4abab, 0x4eb354044eb003e0, 0x4e91caad4e7e4a33, 0x4e7318a04e63ee24, 0x4e63e4514e4d202a, 0x4e3b6e8a4e1e7a9a, 0x4e1a11ed4e13f69d, 0x4e1188484e0051ea, 0x4dce1c5d4db68a9b, 0x4da98abd4d9d40aa, 0x4d9cbf834d88ccd2, 0x4d80d8144d6a89f6, 0x4d2e5abe4d27686d, 0x4d1579c44d12adb1, 0x4ccf664f4cb61fdd, 0x4cb14aff4c92e5a2, 0x4c76b17c4c70a332, 0x4c6f037a4c63e409, 0x4c61b99d4c5f48d4, 0x4c5d64564c55378e, 0x4c45022e4c36fe6a, 0x4c2652fb4c126655, 0x4c0b78aa4bfbbae6, 0x4bf2aa5e4bf240c6], fw [0x531678ab530892ad, 0x530676c652e6fc1d, 0x52d79e0d52b2b4b9, 0x529d67bd52835e75, 0x5278397d526ed079, 0x526a9d3a52670f67, 0x525fd4c3524fd332, 0x522b1ca4522361d2, 0x52226c715217c0d4, 0x520f78d051ea6d09, 0x51e46d0051dd55db, 0x51cc05a351c25371, 0x51bfcbe151b0f74b, 0x51aed68a51ae1d88, 0x51a0e2b9519bd0c4, 0x517ab960517aa363, 0x515ea26f5156f6ba, 0x5140882e513f0d71, 0x5128f7ad512200e6, 0x511fd41851107f22, 0x50de701d50d4a40f, 0x50bcf13550b6e606, 0x50b5073850a9dcec, 0x50a218c1509e8e78, 0x509382665085bbfd, 0x506fd10950580cbb, 0x5057496b504d383c, 0x5021baf3500e551b, 0x500e2f6e500a71cc, 0x4fe423684fdfa02a, 0x4fdc7ee64fca68df, 0x4fca400c4fc3eea1], fw [0x56cebf1156c887ab, 0x56bffb73569b8529, 0x568e438d568a5cb9, 0x5688d36756828cc8, 0x567e241b5666d77f, 0x566131805659da1f, 0x56557172563ab311, 0x561604e756010f4d, 0x55f7553155ede77a, 0x55e4ea4255db708e, 0x55d5635f55d496ad, 0x55bd8d4355b75e37, 0x55b2693b55b1266f, 0x55a5e97b559b3f36, 0x557da3a755519e56, 0x553b02425503cd06, 0x54cb1fe054a0d63e, 0x549a1f615495de7c, 0x5491804e548a6529, 0x546f8ad8546780f7, 0x545f9bcf545afc64, 0x544dc5da54467b0d, 0x54451ce35441c76b, 0x543ac52f543abc4f, 0x542dede7542da04b, 0x53fbb85a53f56ed3, 0x53ed8e6953d21541, 0x53bfcad053b8d019, 0x53a28440539d0def, 0x538de7e85389431f, 0x534d3c7c532fb8e8, 0x5323aff353176793], fw [0x5a287f725a25cc8e, 0x5a16d39a5a05c047, 0x5a02e56d59f714d8, 0x59f0aad659ea1a55, 0x59db3bb859d8f91e, 0x59d1062059bbf3a7, 0x59b3271d59b1326b, 0x59ac800459873ac9, 0x5974866e596e6d11, 0x5968430359628568, 0x595450c9593d60b8, 0x5929423f59218726, 0x59167c6a5914c1b9, 0x58f9cff458f466b0, 0x58dcbf9058dcac44, 0x58cee1eb58bf217a, 0x58aa3da258a0ff83, 0x5892a8f058911126, 0x588f527c58726749, 0x584d768458388aae, 0x58313af85828fc44, 0x5825750e580974a9, 0x58059f9157fe548a, 0x57f417a857eb9a13, 0x57db298557d8ade3, 0x57c8b50f57b23d26, 0x57a83a2f5795952f, 0x578f14db57858c93, 0x577accba5760df13, 0x57599175574751e0, 0x5744f32f573951a3, 0x571e77c256e090be], fw [0x5d40e5d75d2cbbfa, 0x5d1b83625d0e1e86, 0x5cebd4115cbbcf45, 0x5cbafd8f5c76f984, 0x5c6d2d765c51a097, 0x5c4f6f6d5c46b31e, 0x5c4266535c3717df, 0x5c2327455c0d74c6, 0x5bf776165bf30211, 0x5bf0fcfd5bf09622, 0x5befd2d25bdcb209, 0x5bd1b20d5bce1b5b, 0x5bc9476d5baa68cc, 0x5ba230655b8a2d43, 0x5b8544585b7ec6bd, 0x5b7e04245b78b280, 0x5b6a88f45b64f4a0, 0x5b5f0f785b5af477, 0x5b40ebeb5b391e70, 0x5b3853675b354b08, 0x5b2e7f2a5b224964, 0x5b12d90d5b0debf0, 0x5af0502f5aeda8f8, 0x5acb21955ab9ef9f, 0x5aac09345aaa5e33, 0x5aa26eec5a990281, 0x5a96b8e65a767761, 0x5a6f79725a68f504, 0x5a68c4d55a662421, 0x5a5ec1575a5dcbf6, 0x5a4ad8555a396d16, 0x5a3312825a308039], fw [0x60ea27bd60de69e9, 0x60cda93960bb7595, 0x6089873c606df35f, 0x606c9a7d6060d493, 0x605431b1600b7adb, 0x5ff5e7585fdbc698, 0x5fd7e7c45faaa854, 0x5f75eed05f74df7d, 0x5f59d7475f594e25, 0x5f5578785f52014e, 0x5f4858835f4376fa, 0x5f43025d5f32e30c, 0x5f1bf0435f13727d, 0x5f0888135f03e730, 0x5eee6ee75ebdec4d, 0x5ebc395a5e98cdae, 0x5e96fd635e96946c, 0x5e78f78d5e5bc318, 0x5e5b675f5e3f82bc, 0x5e328c695e2a52ee, 0x5e205eb85e1b7065, 0x5e16d0135e10c2e4, 0x5e0bac5c5dfcb301, 0x5df2bdbc5dec85f4, 0x5dddd4f85dd104ec, 0x5dcde8e05dc9f0fb, 0x5dbbf3675dbbeb39, 0x5db04a3b5dad8fb5, 0x5d9aac485d96e509, 0x5d8a6e5a5d83bfea, 0x5d4980b25d46a6ef, 0x5d41921a5d40fc95], fw [0x64cfbe4d64ca18d9, 0x64c9219c64c32072, 0x64ba108d64b93a4a, 0x64a9f973649c16a5, 0x645deae8645d895f, 0x645084c5644567b3, 0x643ae10e642b3257, 0x641f57f664115572, 0x640e7afa6403bc2a, 0x63ed0f9e63e21652, 0x63d8d3f963d2a1ea, 0x63d1141563ccdda6, 0x63b430a463a9fb40, 0x6373b2ec6371ed9f, 0x63694b3f634e01df, 0x632068b36306811a, 0x62fd106c62facb14, 0x62f5f69062dc991f, 0x62b6ca3362b13e34, 0x62997e05629724b0, 0x628ba504626e7207, 0x626854bf62674878, 0x6261bc956240cd77, 0x621a854a6211dd4f, 0x620c65a56206b69c, 0x61ee86a261ec91f0, 0x61e6cc0061c501cd, 0x61af4c37619573a9, 0x618955e061833999, 0x613b8a1e611f7093, 0x610ce05b610670a9, 0x60f7aad160f2316b], fw [0x67bd605367b98aa6, 0x679536b86790d7fd, 0x678caa14678b8b78, 0x677ed67f676c9a41, 0x67676fcb6758f13a, 0x674102236737475c, 0x6703dd6466fefe78, 0x66faa69a66fa5756, 0x66f798df66e840fa, 0x66e3c2f666df50ce, 0x66d1a7d766a67557, 0x668a56fa6684ae93, 0x667d4fc4667ae241, 0x666debee666a2781, 0x6660c52f66527906, 0x663a2b2366392ce2, 0x66317d4b6606951a, 0x66012ff365febe76, 0x65f752ec65f53c67, 0x65f169f665f01e60, 0x65ee808865e17bfe, 0x65c4d61c65c16e51, 0x65bbc5fa65b78295, 0x65a115336597e46e, 0x6593abcf65820674, 0x657e1421657c5c1a, 0x656dc50e65681b7f, 0x6557a8ef65547d0e, 0x653417c96533f995, 0x6527339665149d64, 0x64fabd5464ecda30, 0x64df75f964d13d57], fw [0x6b6d1d646b524cc1, 0x6b416e226b2d02d3, 0x6b2752da6b254131, 0x6b208efe6b20376c, 0x6b16aac16b0530b3, 0x6aef1b2d6aee01df, 0x6ae350f96adf0e72, 0x6adcb8ea6ad28435, 0x6ad0d0c36aca984d, 0x6aacd2486a9751f4, 0x6a904db66a6e4e4d, 0x6a585ac96a5485e4, 0x6a4d16276a315715, 0x6a2736e96a1d278a, 0x69e8137569e59e27, 0x69e0694169cbc839, 0x69af4ae369a1871f, 0x699f9c4c69930012, 0x699260256986d687, 0x69717d79696b69d7, 0x69206bb469171c45, 0x6909f458690781ac, 0x68ed1d3c68ec11b8, 0x68e6ddce68e0234e, 0x68cdff4468c4e6c1, 0x68c256a668b5eb97, 0x68a2814c68a0a2dc, 0x689bb24b68833c41, 0x687471d46859372d, 0x68453a96683445de, 0x6828fa5467fe2d9e, 0x67f3b5ed67c865e3], fw [0x6ec5b67f6eabd24c, 0x6ea9d5476e9e3d51, 0x6e8cf5f36e7e04d3, 0x6e71176d6e612803, 0x6e60c1c96e473ade, 0x6e184fe66e13bc40, 0x6dfccdd66df715c7, 0x6df2e6056df0ccea, 0x6ddbfe176dd12cf6, 0x6dc875c06db973a6, 0x6dacba886da57cdc, 0x6d9308746d78191b, 0x6d5ddd046d5328ec, 0x6d361cd96d1d4c78, 0x6d16e4a96d0df588, 0x6cfe7ff76cebf4d9, 0x6ce8dd136cd41385, 0x6cb542cb6cad0d39, 0x6c9ef33c6c97b49f, 0x6c95b6c46c858653, 0x6c8316556c7e397f, 0x6c7d37916c7775db, 0x6c6814e56c67ce58, 0x6c664b206c52be7e, 0x6c505c386c4968af, 0x6c447dce6c400c27, 0x6c3ce6276c13491e, 0x6c092b706c035dd1, 0x6c006ea86be1caca, 0x6bbeaf516bb2140d, 0x6b98ad7f6b83c9d3, 0x6b7cf19e6b6e0fda], fw [0x7208409a71eaaa68, 0x71dce6a471bf13d2, 0x71ae86e171ae5c09, 0x71aa35fe719d43a4, 0x718cfcb071880ef9, 0x71810657717e063d, 0x716f6a16716b93da, 0x7153338671527bca, 0x7146a397713aee3e, 0x7139ab137127713d, 0x712668d470fffefe, 0x70e9fb2570e5254c, 0x70dde0d170cb16a0, 0x70c8751a70c34091, 0x70b9222470a51337, 0x70a340257097b76c, 0x7094bbfc7077ff60, 0x7069c6be706962a8, 0x706847b470623fcc, 0x706087e6704eea2f, 0x703e38b27025ed5a, 0x700c9f336ff4ea2b, 0x6fe9a8026fddf11a, 0x6fda6c296fa26041, 0x6f9f49106f81c657, 0x6f77b96d6f729425, 0x6f715d606f5e6984, 0x6f3e60c16f3bb6a9, 0x6f35b6db6f257bd8, 0x6f18e2766f14149b, 0x6f0477276ef5f737, 0x6ef1f5cd6edace5a], fw [0x74ca3a7a74c0e5d8, 0x74b6d0ac74b3a894, 0x74a9be9274849b1f, 0x746fb336746a1ce0, 0x7464829d744b5531, 0x7445dcf8743bce2d, 0x7435e8bb741e525c, 0x741d2a4f741740ea, 0x73ffa99f73fcbfad, 0x73e2ba7a73cccf45, 0x73b7196f73b70333, 0x73b24e8073b1f4f4, 0x73adbb6f73a805e9, 0x73a58050739edbc5, 0x73900e75738edb8f, 0x73826c88737abcef, 0x7379d495736bdb38, 0x7352140d73520a46, 0x7340f486733cc32a, 0x73394bc77337f7fa, 0x7329d76673296164, 0x7328391c730aba09, 0x72f8adc172d6804b, 0x72d565d472d2b179, 0x72c5ebd972c11d68, 0x72bbbb8b72ba18af, 0x728b17157284530b, 0x7281d775726b23ed, 0x72688ba8724e300d, 0x72452d69723b068d, 0x7220fdac721f0fbb, 0x7217f1ed72085ed8], fw [0x786a1a53785e4c44, 0x784ee9ad784596a0, 0x783f83fb7815c0f8, 0x78006d5677f7bbbb, 0x77ecf63977e2ec00, 0x77d9ac5777d56f8e, 0x779dfa177799c909, 0x7798f80f778b501e, 0x778963d2777cf4a4, 0x77641e33774a2eaa, 0x773fd6ac773e7de0, 0x773562a87726d454, 0x77157b0576ed0035, 0x76d5299b76c85578, 0x76c251b876bac6dd, 0x769d602d769c214e, 0x769a84337693d38b, 0x76864398766f452c, 0x7666afaa7656f833, 0x764f1bc57636ec66, 0x762e458a76214059, 0x7610ccb67603bff0, 0x75f0545175dc2b49, 0x75c87e2475c4f6e4, 0x75a81a487591ac05, 0x757207b6755ba2b1, 0x753825b375326cd4, 0x752fe1db751a6313, 0x75111f677505fc0f, 0x750510cd7502654f, 0x74f9133374f7e273, 0x74e7288374d3bd62], fw [0x7bb61c747bb0bfc3, 0x7b9e3b9e7b9d5df5, 0x7b9c0a287b94e456, 0x7b8d73927b808c18, 0x7b6e071a7b62c472, 0x7b5e032b7b4dcc93, 0x7b340d467b32c882, 0x7b14750e7b1265f1, 0x7b0e0ca67aef2943, 0x7acf361b7ac7171f, 0x7abf24fa7abda683, 0x7ab16bdd7aa95243, 0x7aa3eb2d7a9d008e, 0x7a980f537a75a82d, 0x7a57ea247a45a1b9, 0x7a43be5d7a3e7a41, 0x7a344e3b7a28dbcb, 0x7a2214a37a07dc7e, 0x79f5390f79f520a3, 0x79e5188579e2186b, 0x79e0918879db13eb, 0x799867b2797e1464, 0x796694387964112c, 0x795333c47921ceb0, 0x79141eed7912fb66, 0x78eee5ba78eaf4e8, 0x78db5e9478d7a8f8, 0x78d42d4078d316f1, 0x78d01b8178bbf1c1, 0x78a67eef789be76b, 0x78992daf789297b0, 0x7888f6c07877cc2d], fw [0x802c3c5e801d73ee, 0x80150aa3800e13dc, 0x8004ac957fe671ce, 0x7fd457947fcfd5a6, 0x7fca7b467fc95d0f, 0x7fc830617fb4c4ba, 0x7fa11a2e7f9109e8, 0x7f71cef37f682bb7, 0x7f42807b7f1f798a, 0x7f125dfc7ed5b387, 0x7ec971387ea3757c, 0x7e99b3617e951ad7, 0x7e9257b87e5444f2, 0x7e178ef97df34811, 0x7df108767df092eb, 0x7dde12d87dbfb4df, 0x7dbb4e0b7db79922, 0x7d8e65557d7f5f4e, 0x7d66e3ee7d57bba4, 0x7d50011a7d4c7eec, 0x7d3bcdc77d393320, 0x7d2586177d21cb79, 0x7d093fc67ced322e, 0x7ce498437cde7b8a, 0x7cdb365e7cbffaa4, 0x7cbea7d57cba2f53, 0x7ca57c657c919fdf, 0x7c5a4d8b7c569cec, 0x7c3d964f7c2e1b78, 0x7c2a54107c07f6ff, 0x7bff4eb67bea2aab, 0x7be773967be64183], fw [0x837bf72f837bb769, 0x8376781f83760299, 0x83721ed4834dc576, 0x833108ea8326d0fd, 0x83211191831b4126, 0x83157e0b82f145e7, 0x82ea4f2082e7cb50, 0x82d8601382d15121, 0x82d11b6d82ccec0d, 0x82bb319782b4305b, 0x82a9b3e782922b19, 0x828cedf98275f12d, 0x826beeac82643b50, 0x8235e994822c5cf2, 0x8226c53882146576, 0x8203b22c81dfc9f9, 0x81d98ecc81bf2e28, 0x8191c1ea8188ddb8, 0x8184beae817c3792, 0x815ae36f814be7b9, 0x813f70c28127885f, 0x811e027a811d5dde, 0x8114b7f2810a911d, 0x810985998104a8ac, 0x80f42c1880dbde5b, 0x80d48d3480d2e2e4, 0x80cdf73580c968d1, 0x80ae666780a9a8ce, 0x80a579d880a32f45, 0x809d70d2809a736d, 0x80919c9a805bcde9, 0x80584f4080517f5a], fw [0x8784f61687722885, 0x875cec9e875ad5c1, 0x872d836686fc2868, 0x86fbf4c286fb4dd9, 0x86d7ad0986d5256f, 0x86c1be4286a64cb6, 0x86a0e3a986951c2e, 0x867c860a86741541, 0x86572d26864cf209, 0x863ae0e286324892, 0x86309f75861085d8, 0x860b548085f39abf, 0x85f2f8a785dc121f, 0x85c1653285bbbde1, 0x85972d6e858b609f, 0x8587981f857492a5, 0x854b24f2853f3453, 0x853a80c1852450cb, 0x84f58ed884ed2243, 0x84e57edb84c17655, 0x84c131308491fc71, 0x848dbfdb847c3f8f, 0x847c3d228470325f, 0x846d3a1c846d05fb, 0x845681fa844a53b1, 0x8446388c84384b03, 0x84271538841e9d10, 0x8413166b83f14ae6, 0x83ed1b7d83e5c0dd, 0x83de08a783d2f053, 0x83beefcf83b82c20, 0x839e23f783892c18], fw [0x8b3b82638b2f874b, 0x8b2f6c008b2e7949, 0x8b232ad58adca918, 0x8adbe5c88ac84d7e, 0x8ac112bb8aa4f3c9, 0x8a8c96388a8ad766, 0x8a828ef88a510796, 0x8a3b483c8a24665d, 0x8a1b52c78a179b23, 0x89e7649889c8a5bc, 0x89a6f3b489a28fad, 0x899642f4898b855f, 0x89891c52898414df, 0x89830ec4897f359f, 0x8976af5489769c3f, 0x8972a3c5896678f7, 0x89583e468942bee5, 0x8941d883892c269f, 0x890e4269890dc142, 0x8902e69088e88a81, 0x88e5085388e09cd5, 0x88cea35c889892fa, 0x8894a15c888e4d79, 0x8877a20a88506a28, 0x8849736188478754, 0x8840c3498823dc02, 0x8816b9bb87fc0d29, 0x87f0243f87e8f50c, 0x87d82bcd87d095dc, 0x87d0574f87ce84dc, 0x87c8bf3a87b2889f, 0x87ad2e78879115cd], fw [0x8f36ad5e8f2d9059, 0x8f25f4148f0f9a94, 0x8ee4382c8ec9a3e5, 0x8ea0d3a08e89cf4e, 0x8e88518e8e7e6a76, 0x8e7756488e6fb918, 0x8e6e11818e6201c6, 0x8e5158858e45a999, 0x8e3f47be8e257760, 0x8e190fa18e16ac64, 0x8dfcc4b78df7f053, 0x8dc2f7a48db0a7dc, 0x8da84c508d8d2f0a, 0x8d8b13238d6ee39f, 0x8d6b987a8d4e0e46, 0x8d1ed1738cfcd5da, 0x8cf569198cbc87de, 0x8ca7fe2f8c9ff266, 0x8c9c5d318c8ed023, 0x8c8d0c718c84c923, 0x8c6ad8d08c699497, 0x8c5d96148c53afb5, 0x8c4c4a0f8c43f1da, 0x8c435bfe8c40753b, 0x8c3593a88c32b9e5, 0x8c2e2c838c275294, 0x8c1c3e4e8bea08c1, 0x8bdfc9978bc718ca, 0x8bc4bd568bbd990e, 0x8bb1d7a48bad940a, 0x8b9f14ca8b82dae8, 0x8b630c7a8b59406c], fw [0x92c20d5492bd270b, 0x92b64f5392b01aa1, 0x929f5a6a92947e29, 0x92943d1f92930b9d, 0x9282a02a92715d6a, 0x926daed6925fc5e2, 0x923557b3923216f4, 0x9206b04991f7753d, 0x91ebfd3b91dac182, 0x91c5484d91b960a4, 0x91a6d11391a2fd99, 0x919d061791749b86, 0x9171d370915467b5, 0x91535b6e912e5316, 0x9109b77e910540c9, 0x91001ca090fcb5da, 0x90f2c99290ea6678, 0x90d7bdba90d6ae89, 0x90d3f27f90c72c44, 0x90c5ceca90c54f33, 0x90bf4f6e90adfdf6, 0x90a8c98790964ce2, 0x907fd78090745593, 0x9058ddbd9057734b, 0x903d93899017e98f, 0x90041ebf8ff28d49, 0x8ff107bc8fd95f62, 0x8fd63ab38fb9bc2f, 0x8fb4ef808fabe7b3, 0x8f9cf4e38f9bce6b, 0x8f7a8d8f8f6e5774, 0x8f4a56478f39379d], fw [0x95ef7ce395ef2551, 0x95e3abd595db6e9c, 0x95bdbacd95bcefc4, 0x95b0248a9599624f, 0x9592884d95756498, 0x95584845953ed026, 0x953e8bfc95364e88, 0x9515ceea95000a4d, 0x94ed42e994e35db4, 0x94e14f5d94d7bcb6, 0x94d5b9f494b05c3d, 0x94a99fb594a64aa9, 0x9498f599948f0f3a, 0x947fbec59470f32d, 0x946e196a9469bdf4, 0x945800e994409004, 0x9437db5a94229103, 0x9420c591941c895f, 0x940613bd93f71095, 0x93e8f38f93e84cf9, 0x93e1087f93d8ed26, 0x93d1c04d93c16430, 0x93a62383939e6bff, 0x9397c72793949ff1, 0x93937e2e93928b77, 0x9369d8ce936148a1, 0x9357778b934b1206, 0x93224d00931a2e56, 0x9318089d9317454d, 0x9313eed992fd6868, 0x92fc724092f8ffbb, 0x92f1056b92c7f5bd], fw [0x99fe411699ef76fd, 0x99da14d599c5635d, 0x99c368b999bce3b9, 0x99af35cb998ebaf3, 0x998dc8989977f0cd, 0x9976d8cf99763a38, 0x9975de6c995619b6, 0x9944c77b994098da, 0x991d6a0b99167c7d, 0x98f6767298f39dc1, 0x98e3e9ae98da6fa9, 0x98d91cfa98cc7c37, 0x98bcefeb98babad5, 0x988169ab9878f30e, 0x98625617984c4681, 0x98288f70981ac740, 0x98119a38980fdaa0, 0x97ffe09997ed1301, 0x97e5649497bcb97b, 0x97bc783597b6c4be, 0x97b3517997868b11, 0x97846c6e976a4db9, 0x9765033297640cf0, 0x976084ca97465b6b, 0x9745fd3597454a23, 0x971f97b19710d21b, 0x96c810b296ab5bd9, 0x9678bd0a96779e6e, 0x9664152e9660d6e5, 0x965fac819652b7b8, 0x962b7f439609e0b5, 0x9607709995f591d6], fw [0x9de20a2d9dcde7d2, 0x9d965c7f9d7fed51, 0x9d79eb819d512e6f, 0x9d4916d89d42bfff, 0x9d3651359d2feea0, 0x9d28a26e9d249217, 0x9d1979e59d0a5cd7, 0x9d0462dc9cecfb8b, 0x9c82efdf9c81d2c3, 0x9c7bef899c57445c, 0x9c451aad9c440c66, 0x9c4152ee9c40d049, 0x9c1719b39c15e1e1, 0x9c144cab9bfbd955, 0x9be183089bdc24d1, 0x9bd3827c9bc8c8db, 0x9bc0267b9bac4727, 0x9b9ca8269b81c9ba, 0x9b694a879b514f2b, 0x9b4ff9e49b3c6f2e, 0x9b3a8bfc9b38c7ed, 0x9b3090c49af88690, 0x9af84f4d9af05941, 0x9ad642ff9ad1c104, 0x9ac6c7e59ac619c0, 0x9ac13cc69aba5e5c, 0x9aae738d9aa1e35e, 0x9a964c059a962922, 0x9a7666349a68fc66, 0x9a6807059a40df32, 0x9a39df989a30079d, 0x9a295a7b9a1d72d2], fw [0xa158c990a107dbbc, 0xa0e9dfbca0c80b3f, 0xa0c66845a0af7373, 0xa0a797dba092f074, 0xa090ed62a089569a, 0xa085cc50a076d58c, 0xa06b0fa2a06897b1, 0xa02fa2a8a02251c3, 0xa01e8845a007dc6c, 0xa007af62a003f589, 0x9ffe96589fec11f4, 0x9fdb2fc39fce5fe7, 0x9fc7a4bd9fb7a511, 0x9f9fb7039f815cba, 0x9f7c38459f75a6b4, 0x9f6f07e79f641256, 0x9f5ab8a09f58a4b3, 0x9f55d9b49f545aaa, 0x9f448d419f43f58b, 0x9f2bb9c39f120050, 0x9f0e223f9f0a9a7d, 0x9f00fb479edb89cf, 0x9ed3de219eca0410, 0x9ec8275c9eb879eb, 0x9eb5262b9eb2fdf3, 0x9eac72139e95f1cf, 0x9e942e779e918922, 0x9e90081e9e885887, 0x9e7a25a69e5d7056, 0x9e4da6999e383043, 0x9e150def9dfcf8cb, 0x9df91a529df84f49], fw [0xa57a5170a572568e, 0xa567f8dca556fa3d, 0xa53fc261a53a5a76, 0xa5316ea5a4ee8fdb, 0xa4dc0983a4d412cd, 0xa499e31fa4776dc4, 0xa465059ea4383bf3, 0xa42cdb09a429d4be, 0xa42438a9a4179c6f, 0xa40cdafda3ffbdfc, 0xa3fb8600a3e775e1, 0xa3e1a5bca3d3ccda, 0xa3c38a9ca3a50811, 0xa37dedfba375823a, 0xa370ae15a364bfab, 0xa363ece8a35cc310, 0xa3529ba1a339dfcb, 0xa30a6552a2f5bde1, 0xa2f1a3c8a2e5efe1, 0xa2de869ca2dba0cf, 0xa2c38792a2b946bb, 0xa2b8e23ba28d64d8, 0xa2799a16a278ad16, 0xa276725fa2695c28, 0xa243e540a23ed1f1, 0xa23e2703a23caf6c, 0xa236456aa22e6f63, 0xa21d6918a216a0b4, 0xa215745aa1f8c1b1, 0xa1f6ccffa1c784a9, 0xa1ad305ea182fb4c, 0xa176a478a1685f53], fw [0xa90e2799a8cf21d0, 0xa8ceda9ca8cc4ce7, 0xa8a7cf18a89cec43, 0xa8502422a84d285b, 0xa84305f4a82cefad, 0xa801d0d0a7f30496, 0xa7de8e78a7d5c345, 0xa7ce94a9a7c317a0, 0xa7b9ebe2a79ee8b9, 0xa79b6ef1a79b130c, 0xa79291e5a7913939, 0xa789118ea77fecc6, 0xa77c5714a7789988, 0xa7750793a76aefd7, 0xa7656655a7647481, 0xa74d5fd5a731a996, 0xa7056395a701d3ee, 0xa6f41a4ca6f3d970, 0xa6f085b0a6ec6ab5, 0xa6e6861aa6d15154, 0xa6c18284a6bfceab, 0xa6bb2b57a698cfdb, 0xa68dc7cda6850b05, 0xa67826fda66ecc66, 0xa6652062a652e7c3, 0xa62ed56ca62d7548, 0xa61484aca6018dfb, 0xa5eb8d01a5e9af9d, 0xa5d68c8ca5d21c6f, 0xa59a6363a5930369, 0xa58c4183a58a41a6, 0xa588a445a5869729], fw [0xaceabd70acdd1b6c, 0xacd390c6acb9266e, 0xaca3ac18aca2306d, 0xac9362ecac6629b7, 0xac5f982eac37df08, 0xac33f130ac33233e, 0xac21e001ac1e243b, 0xac11990dac0dde6f, 0xac0d3a3eabf57b59, 0xabd94524abcfbd9c, 0xabc53285abac0d9a, 0xab9887b0ab45c4d7, 0xab4051abab3c1e5e, 0xab2c4110ab219a0e, 0xab19e621ab1918f1, 0xab0e301baaf441c0, 0xaade00e4aadcbf44, 0xaadca8edaad3868c, 0xaab6c722aaaa89b7, 0xaaa6a33caaa182f6, 0xaa9cd2b9aa9262a1, 0xaa8a31e3aa817a1d, 0xaa798688aa7429d7, 0xaa6e445faa41615e, 0xaa2cbac0aa23279f, 0xa9d3e357a9cef074, 0xa9a3bed8a99d7ed3, 0xa9982818a9891384, 0xa972c879a932b437, 0xa924047da91a354d, 0xa91a1bcda919cedc, 0xa91876b8a90f3544], fw [0xb032a6d7b002fae7, 0xafff253aaff6a413, 0xaff5988fafe46a25, 0xafe06942afe03f0e, 0xafd0c55aafcf0205, 0xafcdf16aafccefad, 0xafb8d954af97daf0, 0xaf95bbc4af89ad2a, 0xaf7fff48af7daf90, 0xaf7c1a6aaf735758, 0xaf6d091baf6c5641, 0xaf684a55af62728d, 0xaf40412eaf3ff1ea, 0xaf37d0e9af0e0ba1, 0xaefce209aefa5f7f, 0xaef15f6faedd1ed4, 0xaed4a820aecff18e, 0xaecf9867aec06a8a, 0xae9d4f5dae9b6c29, 0xae8e4748ae8445fc, 0xae83957fae742a36, 0xae6feb77ae602c3e, 0xae565952ae308b0b, 0xae12237dae0708e5, 0xae01e58fadfe70f2, 0xadfd3e47ade66f7a, 0xadc6ac9eada14474, 0xad9bbffbad52a209, 0xad4057e8ad3ab188, 0xad3824fbad2e0607, 0xad25660fad11dd8a, 0xad0dabe8ad08bb06], fw [0xb387f729b3848684, 0xb37421fbb3685018, 0xb36818d6b35c4555, 0xb3512bf2b350053b, 0xb3339c73b32c2f52, 0xb3261157b3232613, 0xb31bbd97b3180872, 0xb30ee611b3062082, 0xb2eee5f7b2e5e93c, 0xb2e03906b2d2df57, 0xb2d1d3d3b28ba856, 0xb278f2cfb2720320, 0xb264035eb262158f, 0xb25706e9b24c144b, 0xb229983cb226b371, 0xb2175962b2019101, 0xb1f4e577b1e1c486, 0xb1e0d316b1d8de58, 0xb1c47309b1b7d469, 0xb1b30153b1b27160, 0xb1a33191b17e2dfb, 0xb1620423b15cb6d9, 0xb15b42cbb144df46, 0xb132eccab131ac4c, 0xb12ecb70b12e8434, 0xb1263d12b121fc8a, 0xb1186fe8b1008243, 0xb0d84bc8b0d05403, 0xb0c0b898b0bb88c3, 0xb09be990b0779b4d, 0xb07505e2b074f0ae, 0xb06c9c34b062b7a1], fw [0xb7a5ccf1b7a40418, 0xb7a22793b78acceb, 0xb771ce8bb76a04e3, 0xb755719db74a11bb, 0xb7413102b73f2e38, 0xb73cab02b7355e1b, 0xb72ed424b6ff1023, 0xb6fa680eb6b1a258, 0xb6ae3f47b6a65c5d, 0xb6924865b68cd572, 0xb65ff425b65cf40b, 0xb65956d4b64fad45, 0xb639d077b6388099, 0xb5f097c8b5e760cf, 0xb5e71985b5deeccc, 0xb5bd2762b5ae96e0, 0xb592a903b58744c5, 0xb57606dfb564a64a, 0xb53ff01eb530b17f, 0xb521600eb5182ba9, 0xb50f6dddb50670f4, 0xb506429bb4df0b9d, 0xb4b25843b4ad7828, 0xb47b335fb471f09d, 0xb4619f82b45d3f86, 0xb458dbddb4504b2e, 0xb44cf892b44105e7, 0xb427655eb414a4a9, 0xb40449e5b3f4ab2c, 0xb3d76754b3cbbf9e, 0xb3c57914b3bfd7bc, 0xb399e96ab390533e], fw [0xba828f10ba7a5ef3, 0xba556c2dba4df96c, 0xba3cf086ba337fbe, 0xba2ca766b9d8675d, 0xb9d312ceb9a2c2f5, 0xb998a918b9929662, 0xb98e5247b97ef8e1, 0xb96f88e7b9615d30, 0xb95d5c0fb957ec02, 0xb939cddbb932b997, 0xb931de11b91a0ddf, 0xb919b734b91392d9, 0xb91143bfb8f44c0e, 0xb8e392d2b8d0ae62, 0xb8cf4198b8cc247f, 0xb8b4b8b2b8b05033, 0xb8a6227ab89ffdb7, 0xb8898a9cb875a4d3, 0xb8752f48b86f21ba, 0xb86954d2b862af35, 0xb8591ec0b84a0da0, 0xb844513cb83246ac, 0xb8320398b830f814, 0xb825fda4b82577a2, 0xb820384bb81b9e93, 0xb8183995b816e5c8, 0xb8084f32b807967f, 0xb7f7f56ab7e1c1be, 0xb7e13d6db7d49d77, 0xb7d11b49b7d0686f, 0xb7c1fa0cb7b90f15, 0xb7b779efb7b21056], fw [0xbe552090be4ea054, 0xbe2431bdbe22c054, 0xbe2098f9be0e18b8, 0xbe0ac995bdf6bb31, 0xbdef9050bde5d475, 0xbde42442bdba4c62, 0xbdae2c84bda4024c, 0xbd856cbdbd75e244, 0xbd56b9fbbd41d48a, 0xbd24846ebd118a56, 0xbd0d145dbcfa8d8a, 0xbcef6fb1bce8d7ad, 0xbcd6a989bcd257ef, 0xbcd2091dbcca35b3, 0xbcc70d9bbcafb774, 0xbca51815bc884e89, 0xbc5941ffbc430c01, 0xbc3b7982bc23e9ea, 0xbc1e68cebc19df6b, 0xbc14852cbc1024b4, 0xbc069d2cbbfecb80, 0xbbfb4108bbef199e, 0xbbc05783bbb8e557, 0xbb97aea1bb8e21f6, 0xbb8a16d0bb7dbe95, 0xbb721c62bb64c709, 0xbb27cba2bb12d78e, 0xbb0d3358bb0ad46f, 0xbafc5678bae90655, 0xbad68477bad61bb7, 0xbad3ce45bab0d8bb, 0xba99a700ba8536eb], fw [0xc206d523c1f87d8c, 0xc1f57d72c1ec0ff3, 0xc1cb5cbec1bea638, 0xc1aae86cc198b3bf, 0xc18e1c93c182182e, 0xc180911fc175f3f4, 0xc159c1ccc1585e3c, 0xc15516b9c13902d3, 0xc1193c16c10b90b6, 0xc0f1d202c0f01837, 0xc0eb190dc0cdbb75, 0xc0c52f51c0b10458, 0xc0b08ecdc0a9967a, 0xc09e0ebac0844a79, 0xc07fb0c1c07cc545, 0xc07a9490c0675447, 0xc060ae7cc05c0798, 0xc04bce5dc03dbf4f, 0xc03b89ccc00ffcfc, 0xc002ac20bff153bf, 0xbfdabc24bfc3d0b0, 0xbfad2e10bf9a189d, 0xbf9059abbf845ea2, 0xbf7a8dbdbf3d795c, 0xbf248f87bf16f618, 0xbf03c5d9bf00252e, 0xbee6ca4cbed6895e, 0xbed46ce1beb3bba1, 0xbea3396dbe9c92c7, 0xbe98f9f4be7a3a6d, 0xbe6a5d3abe5a6a6a, 0xbe586a28be57453b], fw [0xc5b423a8c5b141c9, 0xc597d8d9c5959bae, 0xc58050b0c57ecdb4, 0xc577a8d9c5635c4e, 0xc5615094c555f949, 0xc54ce9dbc52b1fc9, 0xc5243732c5147a1e, 0xc4ffc9e7c4eeeecd, 0xc4e0fd19c4b76e51, 0xc4a902bac49c3780, 0xc477471dc436a4d3, 0xc4272c0ac41838b7, 0xc401e1e0c400cdad, 0xc3fe1fc3c3f74022, 0xc3d65304c3d62e90, 0xc3c9817bc3bf7cda, 0xc3b0c2fcc3af6f2f, 0xc3ab2bbec3a85f06, 0xc39fb03ac3968bc6, 0xc3936727c392a2dd, 0xc3925d9fc36c304f, 0xc3580085c3539fb5, 0xc34f1674c34d1883, 0xc3184047c3117b3c, 0xc3089c55c3028e4a, 0xc2e29b22c2dd5ba7, 0xc2d50685c2cebcb3, 0xc2b07d09c2998a4b, 0xc28b3c4dc2863b8e, 0xc26e765fc269550d, 0xc25f5c47c24d5b97, 0xc23724fcc221459c], fw [0xc9787fadc9728c10, 0xc952d5c9c94f4b2f, 0xc940b4cec94049b8, 0xc930b1ddc91efb56, 0xc91ec757c91e0780, 0xc9184455c91738d1, 0xc8ffa4c3c8fbf2a5, 0xc8ef4362c8dc3ac4, 0xc8d77050c8c7dfcf, 0xc8c6a5ebc8af7baf, 0xc8ae4e87c89c0e01, 0xc89b48c1c89719ee, 0xc8872de2c87b5369, 0xc86f32f0c85aa537, 0xc853ae70c849627a, 0xc82cb344c82bc841, 0xc7ff3035c7fe2acb, 0xc7f37ffcc7dee0e3, 0xc7db9568c7d52790, 0xc7c465e8c7b9ed61, 0xc7b76987c79a7d9d, 0xc781255fc76eecfd, 0xc70c20a5c705b306, 0xc6c88e37c6b599f2, 0xc6a5bcbfc69da29a, 0xc69c84d5c69895d8, 0xc6694b7dc65f35a8, 0xc64bb527c638e2a5, 0xc6379250c62dd612, 0xc62d00bcc603eca0, 0xc5fd33b6c5fb5c66, 0xc5d319e6c5cf5d9b], fw [0xcce4623fccaedc25, 0xcc9830b6cc8eb696, 0xcc8b4ca6cc7c119a, 0xcc5db8b8cc5c4978, 0xcc58b0ffcc511653, 0xcc450ecdcc3d4165, 0xcc1fa51acc1b7363, 0xcbfc6439cbfa9df4, 0xcbf92e3acbf66fcd, 0xcbec2281cbea596a, 0xcbe49a5bcbd9752e, 0xcbcdbd24cbbc12b3, 0xcbbac528cbae52c7, 0xcb9c678bcb90f84b, 0xcb8bea8ecb89dd26, 0xcb8583dbcb6f02d5, 0xcb50fce7cb461a57, 0xcb361af4cb2d65e4, 0xcb20569fcafb970d, 0xcaef4e7bcaee54c3, 0xcad8c891cad2888d, 0xcabf42cdcabd18ee, 0xcaa05300ca9d5ff3, 0xca9c85ecca88bb1c, 0xca85a387ca7f53b3, 0xca728481ca6b3e43, 0xca5d119dca57c7f2, 0xca348872c9fcc5ed, 0xc9d82844c9bdd3fa, 0xc9bbf0a4c9b22cb6, 0xc9a07e03c99cdfba, 0xc999ad13c9952151], fw [0xd17ae5edd175e87c, 0xd175d3d8d163b6f1, 0xd14f6b27d14d3c18, 0xd143fb1dd13e8bf1, 0xd12ff836d12b37dd, 0xd114ec20d11260b5, 0xd10be65cd0de2d8e, 0xd0d6a846d0cc8207, 0xd0b76556d0b3979f, 0xd0a2979cd079844a, 0xd0700c15d0697696, 0xd066b5dcd0600ed6, 0xd03c3fd0d02ffc14, 0xd0248097d0156595, 0xd0141f70d0135371, 0xd00e59ced00d6717, 0xcfd5f2b2cfb3265c, 0xcfa07055cf908923, 0xcf7c222acf71df46, 0xcf49174ccf47802a, 0xcf40e86dcf390e2f, 0xcf1a360acf009703, 0xced825e0ceb80645, 0xceb11ea3ce944e14, 0xce928c9dce559d22, 0xce46008dce21acb3, 0xce06ffc6cdef832d, 0xcdcd32b3cdc2d752, 0xcda63673cd884960, 0xcd8204c5cd8035ee, 0xcd7d9c18cd56ddae, 0xcd0710e9ccfca9f8], fw [0xd4ba1d0fd4afc238, 0xd4ad07b2d4a6d4d6, 0xd49eee60d4982e2a, 0xd4825959d47c1515, 0xd47b2e3cd4785479, 0xd45a6911d431cf52, 0xd42fa355d42a5db8, 0xd422cc2fd41264f5, 0xd3f32e9ed3e149de, 0xd3df82ecd3c53cab, 0xd3c025c3d3bb4742, 0xd3aa625ad3aa2c85, 0xd3a8a70ed39edb00, 0xd3931825d37413dd, 0xd360f20cd3511894, 0xd32851fad32243ac, 0xd321805cd312baf3, 0xd3060608d2f38592, 0xd2f0451dd2dfa24d, 0xd2dbb285d2d7e571, 0xd2cd9358d2ca77e3, 0xd2bfd7a2d2bee241, 0xd29e3c6dd28b2ec1, 0xd2896584d286e2d9, 0xd27af1bed26a00f1, 0xd2521735d248837d, 0xd2172f30d1f9337f, 0xd1f4386ed1ed8c3b, 0xd1e0a5e9d1d11ff3, 0xd1ce2765d1ca9992, 0xd1956e78d19245c7, 0xd18219aed17de057], fw [0xd889c6bad87f67ae, 0xd877659fd876b4f5, 0xd8747a6bd8377cd3, 0xd8371aa0d82b8aab, 0xd81bd547d80489ae, 0xd7e99fbad7d5c773, 0xd7baed92d7ad3ecb, 0xd7a094e5d788ff39, 0xd786bb58d7732aed, 0xd77197e8d764fd7b, 0xd74c9ca4d74790c9, 0xd737291fd729d2c0, 0xd71f0298d71a99eb, 0xd71104c2d6db5be3, 0xd6cea45bd6caf975, 0xd6c8a8c3d6a7aed5, 0xd6a4361bd6984e72, 0xd6710c7dd66b11f4, 0xd662d5e0d65a0313, 0xd651794bd6512ae7, 0xd634a20ad6206489, 0xd5ff8249d5ede6e4, 0xd5cbb3f8d5bd644a, 0xd5bb9573d5b8fb9d, 0xd5a54d33d5967560, 0xd55ec54ed55adf5c, 0xd555bf8cd5458a2c, 0xd53efab9d5385684, 0xd537cb8bd532367a, 0xd51ae862d512ee53, 0xd4f2c8c4d4ed98c3, 0xd4ebdcf4d4e1f7c5], fw [0xdc493b87dc2dc029, 0xdc2437f1dc2238de, 0xdc1e87badc19389d, 0xdc164bf1dbebbe17, 0xdbd4c937dbc23ad8, 0xdbae2784dbace8d7, 0xdba76497dba6e335, 0xdba5f07edb8c7819, 0xdb8c59c5db5d62e5, 0xdb4302fcdb397f7d, 0xdb23e9d0db22f46f, 0xdb0df2f7db02c19f, 0xdaeaf507dae18e4f, 0xdad5e2e6dad37c7b, 0xdad219e7dac4fd61, 0xdab2bf71da8332b5, 0xda6d7bf0da61bcb6, 0xda4da83bda3b319e, 0xda317df1da05f917, 0xd9fc8869d9fa4311, 0xd9ee2689d9c9ae4c, 0xd9c8f178d9ba361a, 0xd998f602d9969cad, 0xd9940a64d98597a4, 0xd9853877d96b57bb, 0xd9666f98d9603ccd, 0xd945baf4d93054f2, 0xd92203a7d8cdb0c8, 0xd8cac80ad8bff64d, 0xd8b9f027d8a8dc44, 0xd8a051fed892ac02, 0xd890bd81d8908d78], fw [0xdee9d4bfdecf0239, 0xdebe3810debe1541, 0xdebd3902debcd850, 0xdeb902a3deb7e635, 0xdeb08f0cde91775a, 0xde8f2d71de893cae, 0xde7c8511de6c123e, 0xde682d60de66e7c8, 0xde586937de3d2d50, 0xde23e3dfde035561, 0xde028a58ddfa1e97, 0xdde7b8f7dde31cbf, 0xdddd7265ddd96e1c, 0xddd822e1ddd78429, 0xddcb1696ddc931ca, 0xddc0bb16ddb336e0, 0xdd963ee1dd8849e1, 0xdd842690dd7a5a3e, 0xdd6f3687dd6bb20e, 0xdd603d2cdd57fd03, 0xdd5647e7dd4143e5, 0xdd3f0b63dd32dd7d, 0xdd267f72dd2393ee, 0xdd136f54dd09a346, 0xdcfe3673dcfc4058, 0xdcedf885dcedb34e, 0xdce2345bdce119ef, 0xdcdcaa69dcd04255, 0xdcc3c144dcb0ab6e, 0xdca30c3edc93ebe6, 0xdc8e6fe6dc862a98, 0xdc66184edc53f472], fw [0xe2a8db75e297bad8, 0xe28341d0e270997a, 0xe25980bbe24e37aa, 0xe23cbf82e235a296, 0xe21faf69e2075592, 0xe20450fde2037fe5, 0xe2031b3ae1fc1fad, 0xe1de866fe1d41aa4, 0xe1d1fc32e1bfa978, 0xe19befbee188fd45, 0xe163049fe14c8e24, 0xe13c0bb4e131c2f6, 0xe125fd0ce120d3cd, 0xe119fef1e11216cb, 0xe0f8fdd4e0f74eb5, 0xe0d054f2e0bf0419, 0xe0aeda89e0a7b6a9, 0xe09f1449e09bc8c7, 0xe091d822e07b54b8, 0xe073d8bbe072dc58, 0xe05c1a0de059aac8, 0xe055bb96e053b403, 0xe047d9dee01effc0, 0xe01345a0e00ede03, 0xe004b278e00449a3, 0xe002d3bfdff8ec0d, 0xdff708c2dff64d17, 0xdfec9539dfebcd87, 0xdfdfeccadfcf470f, 0xdfc45ebedfba4385, 0xdf64e9d0df58af2a, 0xdf4f66dfdef87e26], fw [0xe6357e1ce62d43f8, 0xe614cda1e60bd225, 0xe60a0870e6026135, 0xe5ec5c0fe59db54e, 0xe59b9cb1e5973324, 0xe5935c88e5569a8c, 0xe549fd70e53ec0cd, 0xe53995f8e535bbff, 0xe5321259e529580a, 0xe51d6147e4f7fe14, 0xe4ef9082e4caffc2, 0xe4bc960fe4bacc94, 0xe4b1571de48f53f7, 0xe4695145e45d0047, 0xe4587fb4e4467110, 0xe43fd005e439a66e, 0xe438db65e434c782, 0xe42946e8e41cc475, 0xe40f3e5ce40d839e, 0xe405c10fe4043e9f, 0xe3e7dc3ce3debf58, 0xe3d53918e3c9c89d, 0xe3ba779de3ad000d, 0xe39eb896e39e6b39, 0xe38bcd6ce36ef5ec, 0xe36e23e6e3674655, 0xe35839c1e349527c, 0xe33c5e24e3339a80, 0xe31cedd4e30bb454, 0xe2df5de4e2d18e1e, 0xe2b3af1be2b1ba69, 0xe2b18c0ae2a98e29], fw [0xe9b39215e9adf9e7, 0xe9a85ec3e998208d, 0xe9888788e95ef105, 0xe9455031e9417f23, 0xe9003e16e8f64911, 0xe8e7e00ee8da73ce, 0xe8d9cd4ce8d84cad, 0xe8a37136e89a0b5f, 0xe86b0bd7e85a5f45, 0xe8560076e843fef8, 0xe8392310e833212b, 0xe827f4bee825e0d1, 0xe811fa88e80d5f5f, 0xe7e49d49e7e1c4ee, 0xe7dd77f3e7d7b2e4, 0xe7bcc158e7b78a42, 0xe79b7448e799f53e, 0xe7940eafe77bfe11, 0xe77be051e767d90d, 0xe763596ae761b7c9, 0xe7579ae4e7451449, 0xe7331467e726ccca, 0xe70f9ea4e6f837d5, 0xe6f46228e6e17efb, 0xe6db8c63e6be3866, 0xe6bc7b65e6b7e496, 0xe6b0a4fbe6a771c3, 0xe6a38ce5e6a30aea, 0xe6997ee9e693c8bc, 0xe68899b2e65de421, 0xe65de181e6472eed, 0xe642fc4ae6418493], fw [0xecdba346eccd65a4, 0xeccc7c9eecbe38c3, 0xecad8277ec9b093b, 0xec8829c3ec7dd687, 0xec74d123ec717fb3, 0xec6f2709ec69d33d, 0xec5b44e2ec5823fa, 0xec49dda5ec49372b, 0xec404010ec379db0, 0xec269d54ec19db10, 0xec109764ebe8c7e2, 0xebe6a080ebe2b65a, 0xebd9cabeebd51ed2, 0xebb648a9ebb32091, 0xeba5ec52eba2a5da, 0xeb9be11eeb94643f, 0xeb7a8f29eb77bda9, 0xeb69c558eb67d076, 0xeb4fffe6eb4bc51a, 0xeb4554f5eb38d9e9, 0xeb23f18beb1130a8, 0xeb0ceda3eafe7ccf, 0xeafc37aaeaf06875, 0xeaeceb8feae753fe, 0xeab1c67deaa4f84d, 0xea9e53c2ea8de371, 0xea841929ea83c197, 0xea7a34ecea6b5335, 0xea690682ea518c0a, 0xea4bc0b3ea17d679, 0xe9cd7da9e9cbd54e, 0xe9c9e09ce9bc3f0c], fw [0xf0a66b5cf0a4d602, 0xf0a0ed72f0638929, 0xf0614056f038ae8a, 0xf023420cf01b5dd9, 0xf00b2edeeffadf54, 0xeff820ddefd82c79, 0xefd22fd5efcd50e9, 0xefb7de8aefb17128, 0xefa98c95efa0ecf7, 0xefa0c85fef9d174e, 0xef8adef8ef77442a, 0xef6aaf7fef530104, 0xef4dbaf7ef29d245, 0xef16127cef077f53, 0xef071d18eeffcfbc, 0xeefd3799eef7daea, 0xeee6a496eee263fd, 0xeee15cffeed4e78b, 0xeecaa599eec1f64f, 0xeeb03210eea27932, 0xee994106ee7f2eba, 0xee7c6ca1ee5c9eb0, 0xee500c9dee214e51, 0xee1ca815ee1bb96e, 0xedfb4552edf9099b, 0xedd914d3edd4a198, 0xedd2e979edc4b22e, 0xedba3edaedadc86a, 0xeda294daed9c094c, 0xed59aac6ed567030, 0xed456a2bed1044b3, 0xecf9098cecdd3bef], fw [0xf41f7205f41edfb8, 0xf41732bff4155830, 0xf3ee89ddf3ee8877, 0xf3ee8016f3e3d8f7, 0xf3dfcfb3f3de2244, 0xf3d33d61f3d04d3d, 0xf3c2d299f3c0cbc6, 0xf3bc0ca2f3b14cae, 0xf3a38147f380b47a, 0xf378068bf354cf11, 0xf3538dc5f342088d, 0xf337972ff3192120, 0xf2ff79b1f2f0244b, 0xf2e90b45f2e057d2, 0xf2d62fc2f2cf5e66, 0xf2bce882f2b59471, 0xf2afd2e1f2a4d4a8, 0xf29cd5f2f29b8225, 0xf28ceb8ff2819837, 0xf2553bebf232407f, 0xf217a443f1fc08b6, 0xf1eea140f1ec99b6, 0xf1e31967f1ceae18, 0xf1b9fa78f19c3a49, 0xf19226c7f17dccc9, 0xf1530b7df14ab278, 0xf13131ccf0fcfdb6, 0xf0f6f2f5f0f4b904, 0xf0eccc3df0ea5981, 0xf0e7b888f0e49082, 0xf0e286d7f0e19068, 0xf0d47649f0c28233], fw [0xf71b6144f714443e, 0xf7140e42f7104710, 0xf6f38070f6f36e03, 0xf6d0d2b0f6cf4da3, 0xf6c7a85ef6b7cc26, 0xf6a3052bf6992189, 0xf6978d53f68cca21, 0xf68c5a9df675b1e9, 0xf673b5fbf66499a4, 0xf65cd67ef65bee46, 0xf65718f3f64e816f, 0xf649d969f6440b86, 0xf610011df5be3e97, 0xf5b4f1a2f5b41026, 0xf5ad9537f5a532f7, 0xf591cfb5f5892df1, 0xf580f2d5f566d31e, 0xf566b04af5660710, 0xf5601e5af55b20d4, 0xf5569622f54ba438, 0xf54b8a02f52110ef, 0xf51702cbf5079add, 0xf50692b0f4fc77f6, 0xf4f1166cf4e946ac, 0xf4e252c8f4dee0ce, 0xf4bf2cdcf4befb9d, 0xf4bac608f4acdf38, 0xf497135af48ddd52, 0xf472fd35f4677a95, 0xf45c9d5ef45733a1, 0xf44bf6e9f44b440f, 0xf43ead00f4220005], fw [0xfa75f01cfa7196d1, 0xfa472b95fa398781, 0xfa2a00c5fa1eddec, 0xfa1cd186fa14f608, 0xfa0952bffa068739, 0xf9ebc535f9e28fa7, 0xf9a92be4f9a3c823, 0xf99b9275f9919302, 0xf98e6b02f98c65f6, 0xf97c9414f96c9151, 0xf96b66a9f967971e, 0xf9610fe4f91ff3b5, 0xf91ff007f91cefed, 0xf8e73edbf8e68927, 0xf8de7918f8ba8b42, 0xf8b65522f8a79943, 0xf8a4e6acf89fd10e, 0xf89ee8aef86e6f13, 0xf868ba21f84c7023, 0xf83ee8bff83d9d9e, 0xf83c3ea7f83b3323, 0xf82c5caef825d9a2, 0xf8165feef8128a41, 0xf80a091af807ada3, 0xf804ff25f80420a9, 0xf7f3ce49f7e2670c, 0xf7db5658f7c34a24, 0xf7a920cbf7a168dd, 0xf78db32ef78a9d5a, 0xf76149c7f75e8c19, 0xf75b45e6f738971e, 0xf72b0219f72a4cf5], fw [0xfe9f16d3fe908dca, 0xfe846e13fe81b0c3, 0xfe745baefe540ef2, 0xfe44fa1cfe40652d, 0xfe3422dffe2cfb63, 0xfe11a765fdfdff52, 0xfdf0ccacfdf05127, 0xfdef6fabfdec76ea, 0xfdd339dcfdccdf59, 0xfdc06d5efd85231d, 0xfd6aa4defd56a523, 0xfd490301fd19a7a2, 0xfd0acc7dfcfa8c61, 0xfcf52ea3fcf3a926, 0xfcf312bcfcd6e338, 0xfca46ccffc8555a4, 0xfc764b8ffc5ad18a, 0xfc529244fbff3a42, 0xfbfa78fbfbea4263, 0xfbd0da02fba3b845, 0xfb902d13fb861830, 0xfb709ed0fb68c0a7, 0xfb5b9acafb4eb80b, 0xfb4ea406fb49cbae, 0xfb39765efb25c9e8, 0xfb176e67fb08e6d6, 0xfb016872fafefe81, 0xfae6445efad83577, 0xfad6e1aafab2fe0b, 0xfaaabdfcfaa7b023, 0xfa9c33a8fa8d84ae, 0xfa87487dfa818e55], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff526c5ffed8833, 0xffe48050ffc7f423, 0xffb7691fffa0aa69, 0xff9ca94cff96a56b, 0xff9153a5ff6169dc, 0xff56a075ff0b79c5, 0xff03c024ff0307e3, 0xfecfcf4cfeb255e0, 0xfeb2009cfe9f3952]]
def HTl7 : List ℕ := [fw [0xfe361b00fbc67ed, 0xeff589b0e44c225, 0xddd8e7d0d88f7c9, 0xd604ee70d1ada65, 0xcee9d530ca21170, 0xc72b2c10bff824f, 0xbe853530bafd43f, 0xb62dd870ac0dc32, 0xa92f6300a920379, 0xa395a1f0a279d14, 0x99ed26c096ca45e, 0x927572108da3984, 0x8a6491508714b72, 0x82e6d310829d388, 0x7cd84e207cbf5f1, 0x7c06c900753c2b4, 0x71885fb06d5b2b5, 0x6cbaffe06a64154, 0x689ac010638af9f, 0x5bab756055724ef, 0x54d98440524ef62, 0x46da581041e4975, 0x39bd53303844125, 0x35c9a6e034ee57c, 0x31bb65002df4199, 0x2b14fa60289db7c, 0x212f9a001c7c580, 0x18a4f68016ec785, 0x140f78f013144d9, 0x11649a900c4d298, 0x805f2a0057b648, 0x2e34590018415a], fw [0x1e14f1141df3c0d4, 0x1df3924e1def19a3, 0x1debe2b71dd93298, 0x1dc0fa861db2a4ec, 0x1d84b2f91d079993, 0x1c9a62e01c99db65, 0x1c881c471c2aa9e7, 0x1b2c530b1b275a4c, 0x1b23b0ab1acc28da, 0x1a6fdae11a53e371, 0x1a05d416193fe814, 0x193d9f0519005ebb, 0x17db5b6517db1bd3, 0x17c7ee3017c5e047, 0x1777756f17574f7c, 0x170eb8ff16cdd7e9, 0x16a8d45316820e7b, 0x15d30ca315c79f5e, 0x1549537414d61d2c, 0x1457757214327dbb, 0x142667581409d4d9, 0x134492af13333fd4, 0x1324ee60131559e3, 0x13124c1713009f1f, 0x12fb515712cba20f, 0x12aeb9b0127be4a6, 0x1200592c11f9e1e8, 0x11f7c74f11d13906, 0x11bc8fe61195a124, 0x1128d27d111cead4, 0x107c1a5a1065330d, 0x10162a500feab8d3], fw [0x2b806e5d2b797796, 0x2b71689f2b6fa86e, 0x2b3748f22b188f47, 0x2aefbd092adc35e8, 0x2a8fcb402a520e1f, 0x2a25895929d25759, 0x2968de8f29620afa, 0x29017b9029010903, 0x28bb64d4287da5fd, 0x285b0dae283264cc, 0x27c200a627ab7832, 0x27321ed9270272e9, 0x26fe9d3c26f61c15, 0x26f3f42326dfe144, 0x26ce7a0726ce282c, 0x269533c625fc5a0b, 0x2566598325517d79, 0x245d892a24521a0b, 0x2443d350243eba43, 0x24379cfd242e38eb, 0x240d23ea24006914, 0x237e8e102379ac68, 0x235079202337570a, 0x22da9cd822582205, 0x2244560721f59d18, 0x21dc374621b5fe78, 0x2178fe8a208c8d51, 0x207c83211fce99d2, 0x1f918d1f1f5b1086, 0x1f56a7d91f4f9c24, 0x1f1537071ebe42d0, 0x1eb963e41e3f13ff], fw [0x381b704c3783c27b, 0x377f28c3375b7f9a, 0x372c31153719d68c, 0x36b9861336b808e7, 0x3683d6a436589dc4, 0x359c0ac9358fca17, 0x35681d09355fe4cf, 0x3545503f353c1ea8, 0x3512211034f63333, 0x34ae992534a37a4e, 0x344db0d634110258, 0x33ecc88733c724bf, 0x33bc229933a49017, 0x333af184333422f4, 0x32d50a8a32bfcf85, 0x329726a332899b87, 0x32124f9031d4c497, 0x31af9e7b313c6888, 0x309b02b130920e64, 0x3059e67b30323199, 0x2ff8cf462fd02664, 0x2f43c93e2f317b9a, 0x2f0454502ef88953, 0x2ee139c02ed0934b, 0x2ecfe0712ea37c1a, 0x2e54e99f2e532f0a, 0x2e40a9042da3bd2a, 0x2d8464842ce05223, 0x2ccb2aa22c713618, 0x2c4a2e132c15d791, 0x2c05ba9d2bf787e7, 0x2bdc7bdb2b96a8c0], fw [0x4811d8b748050d95, 0x477943504632d553, 0x46000f0545edd888, 0x4549f3774545788f, 0x4540a77d44ccb615, 0x4487c1624437dff1, 0x43d46c56439a2f03, 0x4340c8fd42fe5b82, 0x42fa15f642f5e7cf, 0x42e9d16c42bb8ab5, 0x427992f94269b5d1, 0x41eec67d41ecb215, 0x41d5d63c41d2008f, 0x41c97f6841689719, 0x40fc3def40cfbd5e, 0x40bd4bfc4058a6a3, 0x401a6fe43ff48a76, 0x3fe130483f2f7bf1, 0x3f07333c3efda2cd, 0x3ef444833ee7e8d2, 0x3e68cc223de9bb10, 0x3d1e60b63cfc464e, 0x3caf9a993c9b5dff, 0x3c5340ad3c4c61dd, 0x3c2a97cb3b361cd5, 0x3ad5a6923aa1fd25, 0x3a4c908539d48808, 0x39c8cad939369cfe, 0x3913b00a39064d25, 0x38c47301389643c7, 0x38945dd93857d63e, 0x3856c8de3836ed42], fw [0x57009c8056c887ab, 0x56c3763556828cc8, 0x55bd8d4355b75e37, 0x54f4773e5424613c, 0x53ff213053fbb85a, 0x538de7e85323aff3, 0x52b951cd5298d01b, 0x5291229e52528c16, 0x5235eec7522361d2, 0x52226c7151ea6d09, 0x50f1c3c450ae64df, 0x509382665080b5fa, 0x50759c47506f6e1c, 0x504d7c9050080dd1, 0x4fca400c4f9fca00, 0x4f76dda14ee465ab, 0x4edc11cf4e75c90c, 0x4e5f8e3b4e1e7a9a, 0x4e1a11ed4e14e0bd, 0x4e0149fd4dcbbe59, 0x4da98abd4d9332d8, 0x4d6a89f64c806aac, 0x4c4efbdd4c3f7d93, 0x4c1266554c0fcbdb, 0x4bf240c64b4de39a, 0x4b3147544b11dcf7, 0x4ae51b844aa9a487, 0x4a7d640a4a172c91, 0x4a04deed49efbd1f, 0x49a3f69e4976df6d, 0x48f8ab81488191b0, 0x486fc69648632ef3], fw [0x63da218963cc0ed4, 0x63c9abc263a96397, 0x63694b3f633f94db, 0x629724b062555389, 0x623f4ee86232f2c8, 0x62101f08620c65a5, 0x61e6cc0061c11d80, 0x6184ebdf61833999, 0x6152c48960f92fa7, 0x60a24b006089873c, 0x5fdae9815f5b24b5, 0x5f59d7475f557878, 0x5f4376fa5ef71d66, 0x5ee4e23c5ebc395a, 0x5e3d378d5e328c69, 0x5dcd79495dc94b22, 0x5dbbf3675d8eee08, 0x5d46a6ef5d40fc95, 0x5d2cbbfa5cebd411, 0x5cc229d05c6d927f, 0x5c6b0f355bf77616, 0x5bf5af005ba1d343, 0x5b98cd905b90af4f, 0x5b60fc495b385367, 0x5b011f7e5ac88ed1, 0x5a33128259d10620, 0x59b3271d59b1326b, 0x58fc120858e6bd45, 0x58a5785b58313af8, 0x5825750e57b513da, 0x5744a8de574368cf, 0x571fc530571e77c2], fw [0x73c21da0737abcef, 0x7352140d73520a46, 0x72085ed871f1db15, 0x7146a39770926fa0, 0x7090f096706087e6, 0x701466746feeb971, 0x6f9a06426f5e6984, 0x6f3bb6a96f047727, 0x6ee09d6c6ede0cc5, 0x6edace5a6e7fa358, 0x6e60c1c96e13bc40, 0x6df2e6056de11bfd, 0x6db8bf516d7f5d65, 0x6d24a1fb6cfcbc67, 0x6cfbfa5f6ce49b1f, 0x6cae30996c74b66a, 0x6c13ce1b6be1caca, 0x6b7470776b5d182e, 0x6b5cb7796b16aac1, 0x6b1388286aee01df, 0x6a7594c66a2bc694, 0x69e2113169af4ae3, 0x69171c4568ec11b8, 0x68596134683cf8f3, 0x67b98aa666fa5756, 0x66f798df66e1e1c0, 0x668a56fa6606951a, 0x66050aba6604aaa7, 0x65f752ec65c16e51, 0x657d07da64fabd54, 0x64d6f4d264ce3679, 0x64760c8364201c6c], fw [0x82a6594481cafc32, 0x81c66a8a815ae36f, 0x814be7b9811cd4fa, 0x80d9f86d80d6c08c, 0x80d251b080cab63f, 0x80c968d180ba457c, 0x80a9a8ce80482d08, 0x801cce5d80150aa3, 0x800e13dc7fb3689a, 0x7fa11a2e7f71cef3, 0x7e9e24b97e3cae92, 0x7db799227da1e4b4, 0x7d5bb9377d50011a, 0x7d3933207cdfc8f8, 0x7cba2f537cb5fe45, 0x7c569cec7b62c472, 0x7b4dcc937b1265f1, 0x7af2a4ad7ada14bf, 0x7ad2fec87ac5a970, 0x7abf24fa7a9d008e, 0x7a2d3a9a798f9cad, 0x78ed786178ed687f, 0x78cf27d1788f56ba, 0x786e3f8277897f45, 0x778963d276cad969, 0x76a95605769c214e, 0x7691c15c7656f833, 0x76405e7c7549a133, 0x75111f6774c26393, 0x74ad440174849b1f, 0x747ebf6c746a1ce0, 0x7438b6a273f57827], fw [0x91429c3890ce0ce0, 0x90a04860903f6011, 0x8fd63ab38f6d9e18, 0x8ee4382c8ed2aa0f, 0x8eb278308ea7c1de, 0x8e256d998ddb0272, 0x8dab18c98da84c50, 0x8cfcd5da8ca7fe2f, 0x8c9c5d318c3593a8, 0x8c32b9e58c1a06ea, 0x8c0bd7a88c0a7803, 0x8bd63cec8bad940a, 0x8b630c7a8b59406c, 0x8b3b82638b2e7949, 0x8b232ad58adca918, 0x8adbe5c88ac164a0, 0x8a24665d8a0f19fc, 0x8a0031ff89c713d7, 0x89ae31ad899f4521, 0x8902e690889892fa, 0x8890624f88748224, 0x87c8bf3a87b9e981, 0x879dbe99877bced5, 0x87743c31876b26d1, 0x8723f6bb8709db2e, 0x86fb4dd9864cf209, 0x863be65185ea0e14, 0x8587981f853ba05e, 0x8502006784c17655, 0x84a8ff318491fc71, 0x83ae8cf48376781f, 0x8307a35082e7cb50], fw [0x9f545aaa9f120050, 0x9eca04109ebe9ab1, 0x9e95f1cf9e5d7056, 0x9e2f86cd9dbb2ea3, 0x9d6bb64e9d2dcf74, 0x9d0462dc9c9d1217, 0x9c1f4b0c9bd1f81c, 0x9bc8b0349bc0267b, 0x9b9ccc249b60c960, 0x9affe1119aa24746, 0x9a747d8199f3f1f2, 0x99ef9a5a99e7d05b, 0x99da14d5991d6a0b, 0x98edf58998cc7c37, 0x98c1d3ea97dce36d, 0x977bfb1e972a003f, 0x971fb1eb96779e6e, 0x9668c16b96662cc7, 0x96105c0795e598a6, 0x95e3abd595bdbacd, 0x95bcefc49592884d, 0x953e8bfc94ff507f, 0x94ed42e994cef38b, 0x9440900493d8ed26, 0x93a623839389f183, 0x936148a19317454d, 0x92fd686892cf650f, 0x92bd270b92ab354e, 0x929657b8925fc5e2, 0x925cc72592409882, 0x922ba7d191c9453b, 0x916f84a191535b6e], fw [0xadeaa8a0adaf6ddd, 0xad4057e8ad332935, 0xad0bdc3aaca753f1, 0xaca3ac18aca0141a, 0xac21e001ac11990d, 0xabd94524abac0d9a, 0xaad3868caad33299, 0xaaaa89b7aa798688, 0xaa677847a99d7ed3, 0xa9891384a8f7837e, 0xa89cec43a87bafa3, 0xa7f40996a7d0392d, 0xa79291e5a731a996, 0xa701d3eea6ec74c4, 0xa6d5e71ba6c18284, 0xa6b6df2ea6850b05, 0xa60ee5b6a6018dfb, 0xa5f68e28a5e153d6, 0xa5dcfa8ba525f62d, 0xa4f7c9b0a475c222, 0xa43ad3afa42438a9, 0xa3d649e3a3ae7689, 0xa385acb3a370ae15, 0xa33a8dbca30a6552, 0xa2bf96eaa2b8e23b, 0xa2ab564fa26c8e22, 0xa23e2703a23bbde1, 0xa23a47c9a215745a, 0xa1f90d14a1f8ef57, 0xa19ad5f5a1685f53, 0xa02a90969f655fc4, 0x9f6412569f55d9b4], fw [0xbcefb67dbced5085, 0xbce8d7adbbb6cad8, 0xbba2c95bbb8e21f6, 0xbad61bb7baceedc9, 0xba99a700ba76b2b1, 0xba6abc50ba3775a9, 0xb976d84eb94c7d82, 0xb919b734b8b4b8b2, 0xb875a4d3b8752f48, 0xb862af35b844513c, 0xb7d49d77b7d11b49, 0xb79a776db771ce8b, 0xb760951ab7419094, 0xb6e0a845b6487503, 0xb5e760cfb5462352, 0xb527f947b5118936, 0xb4ad7828b49d8e8a, 0xb4191745b3dcaf27, 0xb37e2402b35c4555, 0xb3341813b2d1d3d3, 0xb262158fb2019101, 0xb1c47309b1a41354, 0xb17bcd6ab1292b25, 0xb121fc8ab1186fe8, 0xb0c842d6b0b70f28, 0xb0954516b074f0ae, 0xaff6a413aff5988f, 0xafe03f0eafccefad, 0xaf95bbc4af94ff23, 0xaf7daf90aec06a8a, 0xaeba55e1ae8d6e0e, 0xae0c6f05adfe70f2], fw [0xcb6f02d5cb2d65e4, 0xcaf05b0ccae0798e, 0xca9c85ecca88bb1c, 0xca691f17ca5d10fe, 0xca377f29c9bdd3fa, 0xc9b22cb6c9a35cf3, 0xc993cdddc92c5e3b, 0xc89b48c1c86665a5, 0xc8522410c813bb3b, 0xc8053f1ac7f13bc1, 0xc796329dc7661fb2, 0xc6d0b718c67f70ed, 0xc5b423a8c5aacacd, 0xc59be5fdc54ce9db, 0xc4a902bac49c3780, 0xc45c76d7c3b0c2fc, 0xc39fdddfc3925d9f, 0xc3783bd1c33ef590, 0xc2d50685c24d5b97, 0xc23724fcc1e34d10, 0xc1d53741c180911f, 0xc16f4160c159c1cc, 0xc0fbdbd5c0e56688, 0xc0d4f14ec0c8a40d, 0xc060ae7cbff153bf, 0xbfc3d0b0bf8f3dbd, 0xbf5925c2bf1d0281, 0xbe93061cbe6a5d3a, 0xbe441168be2d6dbe, 0xbe22c054bdf74b65, 0xbdc1daf0bd75e244, 0xbd4e38d4bd118a56], fw [0xdbae4138db3a81d5, 0xdb244704db0df2f7, 0xdae18e4fdad99986, 0xdaaf2cf3da05f917, 0xd9fa4311d9969cad, 0xd94e048ed8f623a7, 0xd85385d0d80489ae, 0xd7baed92d788ff39, 0xd7711e52d71568bb, 0xd5ede6e4d5bd644a, 0xd56d0a53d55adf5c, 0xd53efab9d51ae862, 0xd4c0d70cd46c6cb8, 0xd3511894d3415c4e, 0xd326e6a5d2a47e9c, 0xd26a00f1d2617fca, 0xd226a0b2d210c595, 0xd2056046d200977b, 0xd1ca9992d1b1543a, 0xd186fc40d12ff836, 0xd108c07bd0bac422, 0xd0b3e80ad09fd139, 0xd005d8a7cfa4f058, 0xcfa300b2cf8eb9bd, 0xcf71df46cea2babf, 0xce8ec14cce2fa8a8, 0xcd8204c5cd7d9c18, 0xcd7c4dc0cd28f6df, 0xcce4623fcc97d65c, 0xcbf66fcdcbed8b08, 0xcbebd33bcbb28608, 0xcb89dd26cb89250d], fw [0xea7a34ecea518c0a, 0xe9cd088ee95a06ab, 0xe8ef486ae8bc281f, 0xe86b0bd7e8556818, 0xe825e0d1e7ef0277, 0xe7bcc158e7b7c592, 0xe769ec41e761b7c9, 0xe74f19bde6f46228, 0xe6ee316ee6bc7b65, 0xe65de181e600c937, 0xe59db54ee55c1e6f, 0xe465e3c2e451efca, 0xe41cc475e3fc32db, 0xe3ee1a65e39e6b39, 0xe3882efee3674655, 0xe33c5e24e2ef2630, 0xe2b18c0ae25845ea, 0xe21faf69e21953f7, 0xe1d1fc32e1715406, 0xe15186d2e09f1449, 0xe01effc0dfec9539, 0xdf9fa999df81580c, 0xdf7c660ddf6f9ad3, 0xdf58af2adebcd850, 0xdeb902a3de6c123e, 0xde586937de19f82e, 0xddfa1e97dda869d8, 0xdd7a5a3edd670dc6, 0xdd603d2cdd456ec3, 0xdd3c1836dd20beea, 0xdcfe3673dcedf885, 0xdbfd7219dbba4de1], fw [0xf59de879f591cfb5, 0xf564ebe9f549b9d1, 0xf5145619f501b1bc, 0xf4d95c6af4bf2cdc, 0xf486d563f4861213, 0xf46a0000f41732bf, 0xf4165e91f4141026, 0xf40023c0f3ce92a8, 0xf3c8398cf3b57642, 0xf393ef2cf2b59471, 0xf29cd5f2f29b8225, 0xf28ceb8ff222466d, 0xf1eea140f1d9cbb1, 0xf1ceae18f15efec7, 0xf0e49082f0e19068, 0xf0c14a37f090c79d, 0xf0638929ef9cc6e6, 0xef07add9eefd906d, 0xeed4e78bee994106, 0xee7c6ca1ee614b84, 0xee0767e6edd4a198, 0xed769481ed567030, 0xed3d6444ed374890, 0xed1044b3ecdba346, 0xec91f79bec717fb3, 0xec379db0ec28afb1, 0xec109764ec05a461, 0xebe6a080ebca6647, 0xebb648a9ebb32091, 0xeb4554f5eafc37aa, 0xeae753feeae13d02, 0xeaa4f84dea83c197], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff17fb62, 0xfef94b9dfe8f13a8, 0xfe2cfb63fdeabc4f, 0xfd8ec587fd19da2e, 0xfcf312bcfca55f85, 0xfc640bbafb65fb24, 0xfb621f40fb49cbae, 0xfb0eed40fb0b2db5, 0xfaae04f1fa75f01c, 0xfa7196d1fa65b531, 0xfa3d9eeafa14f608, 0xf9a92be4f98d42f3, 0xf98c65f6f96b66a9, 0xf893d0d9f87a7fbd, 0xf84dbd91f83ee8bf, 0xf832b1fcf80a091a, 0xf7db5658f7d1c9ad, 0xf7a920cbf75b45e6, 0xf752789bf73a4d8f, 0xf6c7a85ef6214b7f]]
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffa75f01c, 0xed567030ea7a34ec, 0xea518c0ae65de181, 0xdeb902a3d9969cad, 0xcd8204c5c4a902ba, 0xc24d5b97ba99a700, 0xb5e760cfaf95bbc4, 0xa9891384a370ae15, 0xa23e270399da14d5, 0x8da84c508a24665d, 0x82e7cb507c569cec, 0x6b16aac161833999, 0x5ebc395a5dbbf367, 0x571e77c242f5e7cf, 0x40bd4bfc3c4c61dd, 0x341102582f43c93e, 0x2901090326f61c15, 0x269533c62178fe8a, 0x1dc0fa86193d9f05]]
def NB : ℕ → ℕ
  | 5 => 21
  | 6 => 72
  | 7 => 18
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 5 => fw [0xfeda32b6, 0xf31daf88e49c20e8, 0xda2e3d51d0606471, 0xc4dcb830b53ff01e, 0xa79b130c9876352e, 0x8b82dae87ce3bdef, 0x6ff4ea2b63c407ab, 0x55a1dc5247cb75a1, 0x3c63144930888e17, 0x22da9cd8173db714, 0xbf3fb6800513a8f]
  | 6 => fw [0xfe9f3952fa818e55, 0xf72a4cf5f4220005, 0xf0c28233ecdd3bef, 0xe9bc3f0ce6418493, 0xe2a98e29def87e26, 0xdc53f472d8908d78, 0xd4e1f7c5d17de057, 0xccfca9f8c9952151, 0xc5cf5d9bc221459c, 0xbe57453bba8536eb, 0xb7b21056b390533e, 0xb062b7a1ad08bb06, 0xa90f3544a5869729, 0xa1685f539df84f49, 0x9a1d72d295f591d6, 0x92c7f5bd8f39379d, 0x8b59406c879115cd, 0x83892c1880517f5a, 0x7be641837877cc2d, 0x74d3bd6272085ed8, 0x6edace5a6b6e0fda, 0x67c865e364d13d57, 0x60f2316b5d40fc95, 0x5a30803956e090be, 0x531767934fc3eea1, 0x4bf240c6488191b0, 0x4332fcc5404fa3b3, 0x3c5ccd5838eb87f5, 0x34f63333318f6cc9, 0x2e2dbc252a7620f7, 0x27019f7623538d90, 0x1fce99d21c789aa6, 0x18dbc87c147562fb, 0x11d139060e67e350, 0xad1c7a8073001e0, 0x342d400001a3810]
  | 7 => fw [0xf6214b7fea83c197, 0xdbba4de1cb89250d, 0xbd118a56adfe70f2, 0x9f55d9b491535b6e, 0x82e7cb5073f57827, 0x64201c6c571e77c2, 0x48632ef33836ed42, 0x2b96a8c01e3f13ff, 0xfeab8d30018415a]
  | 8 => 0x193d9f05
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl5 : List ℕ := [fw [0xab720300ce00001, 0x24341077b202002e, 0x742028633204bf34, 0x35f21500ad0000, 0x18b35103f610404b, 0x43500c8f35004c51, 0x201672050163215, 0xd59104056e3500b, 0x2e250054cb30007d, 0xcae204008034, 0x95f10400312200, 0x63510067310004, 0x71010a4b20401832, 0x500ef72100476103, 0xa24252078910000, 0x560000944104019c, 0x341004e0000c9c25, 0x4700000653410, 0x8d33206f2210080, 0x332109722500ef23, 0x5002cb3401026302, 0x2e000063f34101, 0x9d2020a583500c68, 0x3400284100057b21, 0x4087d10100e33510, 0x6b100030e3510b2, 0x1204056f21403193, 0x500c6835000ca205], fw [0x58532106b13500d, 0xc735000ce10101e5, 0x351009d32005e031, 0x35f21400567210, 0x35b205057d104018, 0x900004c510303ac2, 0x2071d310062cb30, 0x163210117420504, 0xbf330086421300ce, 0x7420355224015e00, 0x1ce2040b371000, 0x3ed20505d435001c, 0x6203003a30103ec2, 0x5054c10207c1204, 0x987102047f10404, 0x7e104002624001f5, 0x21508f5321047610, 0x210da35007423400, 0x1d9102011d000112, 0x302024d20505083, 0x30003d2050025301, 0x1108340007521401, 0x10000007d732095f, 0x10100f131010ce20, 0x402c32150f103040, 0x944103000a231004, 0xe72305e320504eb1, 0x309c210300ca202], fw [0x1d9741066110001, 0x2335007e02340614, 0x35002803500c4635, 0x1001a2010aac2400, 0xb37101011d721057, 0xd103063034108b3a, 0x10a921030a45710, 0x1062040f5a20509, 0xc10001d53500117, 0x100062c1020b0734, 0x10bd2100027a3510, 0x3ec204054c10405f, 0xf240043a21000bb3, 0x20bce2140676204, 0x15e7140e9b64005, 0x241040bbc1000a33, 0x102051e1020aa133, 0xa22300fa03020, 0xa2c10401d9000011, 0x11010f4634004493, 0x3010d130408cb213, 0xa11102001a22000, 0x3310037734007da, 0x341056d350021335, 0x10ade1000813a010, 0xc7205074735004e, 0xb1040a8235001117, 0x4201107230273351], fw [0x646204036b00001, 0x25205048d350064a, 0x3500813100030f30, 0x1033700011402040, 0x2967230597340010, 0xc102066110302c43, 0x400b543500beb104, 0x2d33010b5a10302, 0x84743027f742051e, 0x72006ec100030c00, 0xf2c22002c03500, 0x88822410f720400e, 0x1100061b1020b371, 0x20bbc10101de340, 0x9b2205060710402, 0x49301099b10002f4, 0x34002ca00003f535, 0x8321206b43511, 0x1a7304007a2050ac, 0xf10005cc30407821, 0x1e010102ff321, 0x400205054a22101, 0x8a2020277101056e, 0x3400a87310041c20, 0x407ed25102840000, 0x5873500353313002, 0x2202002821502780, 0x50301004d310], fw [0x779102077810403, 0x86350047f1000856, 0x102005f340048235, 0x1076410200293400, 0x5e32031031100016, 0x534008461040e0a3, 0x4001643400c9c204, 0x7573500fae2500b, 0xcf350040220403fd, 0x36b7430e0a35, 0x4e100051f3411, 0xf221007fc350067, 0x83500bef20405bf2, 0x2405433400e42350, 0x105c21008b310001, 0xc41000aee2040ef9, 0x213033774102fd34, 0x1012334006ec1020, 0x8321001d31007b, 0xe10202f2350029a3, 0x203c43400399000, 0x11793400aa921501, 0xa2200739230000d, 0x31003b034000cd34, 0x24a31204863200, 0xbbc1030827350078, 0x21030fab20507781, 0x3098d3400482302], fw [0xd441020dd010108, 0x992400856104040c, 0x2500a91350003930, 0x3078720505683100, 0xd2e10105a4350053, 0x2351084610304fe3, 0x2105293410162215, 0x9f2350071530205, 0x8b205110835001f5, 0x21007cf204009534, 0x8ea10205eb3500, 0xea7301008230101b, 0x53510d2635007432, 0x15047e1010256205, 0x75734005c725004, 0x9f34004e335310cf, 0x10008a525100e110, 0x205b734101913500, 0xa5331006b102025, 0xe312052a20500a32, 0x207be1040169230, 0x2443500d441010b, 0x93100003b31007f5, 0x24003ff35009c724, 0x104b932101272140, 0x545340087610302c, 0xab12024d2040f963, 0x3078210400e0204], fw [0x7c4310023a3010c, 0xfe250039b22100ce, 0x10401ba32102e331, 0x2071235000572100, 0x332340060e34101f, 0x4340051e7410ba22, 0x2001e83320c9b101, 0x11a735008712050f, 0xda34004ad330046e, 0x35009c2101009420, 0x208ea1030dd01030, 0xcf350007d103002, 0xe100083421501f32, 0x1502ad2100584323, 0x53c101061d20505, 0xa8100032520505cb, 0x202019f341096335, 0x10b6035000093010, 0x6943510f5a2040ac, 0xb20403333120aaa2, 0x52002e1040293251, 0x1f2301007c20403, 0xb620300b020109f5, 0x25001f8215026d35, 0x21d35008761040, 0x399b12030c100044, 0x122105c220504767, 0x4106c23030225240], fw [0x661742116723009, 0x79a4201e010400ad, 0xa420af410306ef34, 0x1014a21500403210, 0xdd4310000032100d, 0xf351078720209be3, 0x400ad224100dd301, 0x61b74308612040a, 0xc010206f9341000b, 0x3100f00205009e34, 0x102d135108712040, 0x42b3100846100031, 0x32400fff22005b11, 0x80f2040061212, 0x15e10100cd3500b, 0x21205007b2210aac, 0x2500f9a10003aa25, 0xd3210106b13510, 0x8f92050ba5240013, 0x11020987104038f3, 0x1211b9350014c210, 0xeea202073510006, 0xa020404523400979, 0x10401111040af320, 0x40110102011e2200, 0xa2c1020779100076, 0x620203692500a0b2, 0x5000b34006b7340], fw [0x7f8340056f21506, 0x1b10001992040914, 0x350005d230043a21, 0x50af410408832150, 0x2961020a8b3400ce, 0x520501cb2020a073, 0x50114020507ed352, 0xbc301092520402, 0x84104027f1040274, 0x63001a6210027410, 0x30b8110200293300, 0x8521210f0220018, 0xf301018535108342, 0x1006ab3500284621, 0x1ce20510f720506, 0xbd743074734003db, 0x2510b5a1010b8824, 0x15e10000542010, 0x6ad732011e250022, 0x633010ba35004563, 0x405e3204091f214, 0x3ac20504c57040b, 0x4434008f92040352, 0x34004d02050ee730, 0x40373350094f2050, 0xa451010ca9313016, 0x5350046e3400c062, 0x5010f2210766205], fw [0x503320068c32105, 0x762100b6634005c3, 0x2030277a43117935, 0x8b90000eb93500, 0x54e3010330330058, 0x8350023322000471, 0x84c3500302204, 0x5d93400a3a73000, 0xf63500c4f340036b, 0x104027f100057d10, 0x1961000f393020, 0x22020400f8221115, 0xc2040b8110402853, 0x40035e3400605321, 0x90d215033710405, 0xe220502a03300279, 0x220079673104ac20, 0x507897430b663500, 0xd591000f112140fe, 0x73500e0225007797, 0x4300462121183202, 0xb49102077474204, 0xca301093934000c5, 0x25007ae204076474, 0x1043b204026a2050, 0x1d9730044f3040e2, 0xa2500a7034102752, 0x210cb435007d4000], fw [0x9d520503193400a, 0xe35202752520436, 0x20209f2351034920, 0x301a221010942040, 0x47610407a930306f, 0x120505e621502f72, 0x311633400b44350, 0x9d0353061831209, 0x4d240006b1030069, 0x104013f25107ff25, 0x22525006aa2500, 0x561030a5b250004, 0x710300293500df22, 0x5001712120cab240, 0xf8f203061a35009, 0x2f35005bf21408e0, 0x350002e103082924, 0xa8a20301272130, 0x9843310088350018, 0x91000c3210003fd6, 0x420c17204075c204, 0x3fd1040e4234000, 0x21204099830203f6, 0x10205a810106bf21, 0x5019b2050bfc2500, 0x1c7350011a22302f, 0x2320059a33108567, 0x310c6f34104e4350], fw [0x111102011010301, 0xc1030d963310a08, 0x7430a9134004f721, 0x50ba63100f543030, 0x5383210445350070, 0x42140e7d10310523, 0x5001961030189104, 0xe1101009a2200e, 0x6e34000ce1020265, 0x210026e2510a6720, 0x5014b10305246320, 0x12232000ad101014, 0xa21007f920506e93, 0x120a5c34003da203, 0x456350051910400, 0x70210076d35007a1, 0x24002c3210011d10, 0x4011710206902250, 0x389224078c205007, 0xd102011010401082, 0x2004d73200470205, 0xd3e1040e4820509, 0x79731006b1010069, 0x10201dc25001f821, 0x4045235000561020, 0xb8f303004e103002, 0x62020705352014ba, 0x11161210002e102], fw [0x8e333002af10409, 0x54302099b10101df, 0x301059b3520f8624, 0x5e621401843310, 0x943120989102029, 0x610408212400b3e2, 0x21060a34001e0102, 0xcf13400ade74102, 0x7f101027810401d9, 0x10100f63400acf74, 0x201af2100dd32050, 0x6910001c4101005, 0x220106f430100d02, 0x310161302061b104, 0x188210003b33002, 0x3010207b32420b36, 0x340019610105a735, 0x18910108dc2050, 0x6212210001312026, 0xe20105dd104015e1, 0x402c0320014b101, 0xa45743115f2040a, 0x3a74208972140055, 0x21306f0350052520, 0x2010421001c41040, 0x730105b1623011, 0xd102035b20301171, 0x108b310208dd340], fw [0x7bb205079610306, 0x50204078910401bc, 0x302003f220002821, 0x400a022000142510, 0x1c821503921040fb, 0x410400633310bd27, 0x43076410405ee350, 0xa661010f9a10404, 0x3b20502443310665, 0x35002ca102062025, 0x2bf1020f162040, 0x93212096930401a, 0x120205ab3100b937, 0x4306d42020165330, 0xd7c20506a020506, 0x9022400462100e7f, 0x341027a350023431, 0x406ec64102841030, 0x27f1020d79340027, 0x8102027710202082, 0x130107301030f351, 0x3e02520e5820510, 0xd135000f8301076f, 0x2020b497410c2535, 0x10666301007e3230, 0x19f31305d8203000, 0xd350020c21002301, 0x102ca10302bf103], fw [0x4030100adb1306, 0xd921005d33010c17, 0x20504c51010cf135, 0x11633300aef3500, 0x65e204006e34303f, 0x6103022b3210e823, 0x50047f103047e103, 0x3af202072220509, 0x320301122050468, 0x1031174204000f30, 0x100ad10003b32101, 0x54341094730203b, 0x8101033762308642, 0x5052d2030ae7225, 0x38520207be10000, 0xa92510f802040010, 0x3020b6e204026121, 0x4039210202573100, 0x813103003a341064, 0xa3400e2b35002eb2, 0x50036b10305a9253, 0x12c3400f513510d, 0x59a030fad35011b7, 0x3300c3474206dc34, 0xf93400c583510, 0x20a2040a1e34002d, 0x5341002b2040e6e3, 0x5001d973103b8104], fw [0x57d101046a33104, 0x1420204eb10103ba, 0x2210078310010ca2, 0x1008a34101d91000, 0xb8825000c220508c, 0xd2020a6610003ed2, 0x408dd350055e341, 0x59e214034920500, 0x7c205087610004c5, 0x104007d100007d10, 0x1053c1040d793500, 0x9441020813a4109d, 0xc204006910303263, 0x4051e1030470202, 0xf452500dc03010b, 0x8333000442510033, 0x340004e101047f10, 0x10047102090c1010, 0x393203034a2040b6, 0x92210af5352030d2, 0x10002e10108f4103, 0x118024007a635004, 0xeb10202f92210ab7, 0x204009c30204ac20, 0x408c332004e83500, 0xa5d20509d4100016, 0x9204037c22105c32, 0x401062050ed6340], fw [0x62c1040c762500e, 0x7b20401c4a0300d3, 0x32004fe3230f6d35, 0x1015e10210231000, 0x57d1020407250014, 0x3240014b102007d1, 0x4036135009c2100, 0x11c925002771000c, 0xb620503b62040201, 0x204006b104015920, 0x503f220501311010, 0xbfe3200913341112, 0xd31009e163000561, 0x4054c1030117103, 0x4e104010c10000, 0x471040110101010c, 0x10109d41010f7334, 0x108b3a4106df2520, 0x1fb2050c2822106d, 0x925103123400a0b2, 0x406bd100051e101, 0x51910104f721000, 0xce100025620306f9, 0x34005a81040b1530, 0x401b53100eb82050, 0xe110307f430403b, 0x8100023d20503b12, 0x4099b6210580103], fw [0x15e10303932040a, 0x5d20400f9350029c, 0x35005f4324090b24, 0x14b104037c2040, 0xacf104056f23208b, 0x2250036724108f41, 0x62c1030001212, 0x56b210f0c74302, 0x6420404053400728, 0x2100dc734010ce20, 0x5011710401111030, 0x1d8240010c10400b, 0x72050a921020d512, 0x502062210f30204, 0xe472040cee2500c, 0xb430403e022101c4, 0x1030004201061120, 0x50278b21036c3130, 0xc8f30405dd10100e, 0x1104063c35006633, 0x500b37714019a351, 0xce1030a6662103, 0x39301088224003b4, 0x32101ef205008a33, 0x105b110109693500, 0xa3c101002a32100a, 0xd10405a810201891, 0x206c922008e8221], fw [0x1181a0301f735003, 0x3710306212250bd2, 0x1040002212004f34, 0xb3f20500da2130, 0x30c10309b22040aa, 0xe250017e34002301, 0x4112a3500754340, 0xabf350045021400, 0xaa21000003510d44, 0x10008ea100026a20, 0x410d635006472040, 0x11db2100ec2050b2, 0x9340078910202af1, 0x3007e2420868251, 0x10332098910002, 0x3a341006e2520266, 0x2100008332027810, 0x632102961010, 0x49c34000612130d6, 0x8312028410201903, 0x500b893500b37103, 0x83f25000b832002, 0x5e34202741020477, 0x3400032301024934, 0x10858351001e3130, 0x1663400189103061, 0xb7200bbc71404dd2, 0x20c4f3500230103], fw [0x33710207a435003, 0xf610106f82500553, 0x2020030331034920, 0x408ca10302c73500, 0x1833105b9250096, 0x43500cbf21000143, 0x5201a22150a62250, 0xf534108a421000, 0x67341066b2020762, 0x32109c634004e433, 0x106a340018f2310, 0x51a205011f312104, 0xf2400ea9340065e2, 0x50a3c10002af100, 0x87d103087610203, 0x7334002ca104030c, 0xa01037a33102bf10, 0x4014b10002cd3310, 0x7be10102af10109d, 0xf2050e2b3400dd01, 0x4e734004d0204, 0x6cd23206fa35007, 0x39321004d330032b, 0x3100074350005320, 0x4027810301062030, 0x6402040277104027, 0x410400fd21504c51, 0x4834002d5331], fw [0x32, 0x225002fb20404e73, 0x500524100092d215]]
def PTl6 : List ℕ := [fw [0x17b100008322100, 0x38303000f000011a, 0xe20002b740000e00, 0x46b51029ea400, 0x386204034122000d, 0xd101000d0000034b, 0x40000a73001c4b30, 0x55b50028025000, 0xf0330000a710014c, 0x7030168231020c10, 0xdc102004b3310, 0x24cb5002fb361014, 0xda3000353210441b, 0x5000b7b50023b105, 0x244b30000a00001, 0x61615015bb21006c, 0xa2101c770400da10, 0x5034fb3000090000, 0x23510501ca73400d, 0x81050106605012c7, 0x21019aa50032c650, 0x1be23102f9a5000, 0xe1e40002fb4000da, 0x62301f3313005c74, 0x20f10200852230, 0x20000290a50001, 0xab510451a5000d41, 0x5022d104032b104], fw [0x10d704011e35002, 0x612040280b30024c, 0x104001e00001fdf2, 0x22510200e1f420, 0x3e4b31012310401c, 0xfe200225103001a0, 0xef10500b5a50, 0xee105011936000, 0x3362000e7210293, 0x3400019000000235, 0x10371b5002461040, 0x18000008a232006, 0xca30024410400160, 0xdb510326204, 0x44e04024cb4002, 0x4535000fe62100e6, 0x105017323501f610, 0x21f605003d1020, 0x11a102006e205005, 0x3b5200e3340014eb, 0x5000572030196741, 0x142604001400000, 0xd8a3101342050175, 0xb30002230300e140, 0x40034a3002191010, 0xe01050013000006, 0xc65003db60500120, 0x24da02016b253], fw [0x3000003f0f1004, 0x227040226750002f, 0x28a10035910, 0x5010b61500607040, 0x23b1030108101007, 0x1b3100cb10004236, 0x20000a7320146f03, 0x1eaa31023510301, 0x2c340000971403aa, 0x1000295604010410, 0x500e560502591030, 0x2b0000052750022, 0xf10001deb3000567, 0x130080603014c721, 0x97100013210302, 0x2da300143a31022f, 0x1040403500022c10, 0x2002800000113630, 0x270000014e41022, 0xd10200fe10500027, 0x520052721006d221, 0x22c104002600000, 0xfc105012d1040033, 0xa10012c102008d70, 0x5034d60401066040, 0xec50000f7102034, 0xfb50012910203c27, 0x50019723200fe603], fw [0x290610003c00002, 0xe0a0500d9230022b, 0x3130142104012ca5, 0x5132302026120, 0x2bda500246102011, 0x860303f2b5003cea, 0x500271104014fa02, 0x4d331013f10300, 0x167130385710018f, 0x2520030a41026f10, 0x202496050045a400, 0x370000062341012, 0xda50026d104002b7, 0x3100147230196b51, 0x10e105003fa5003, 0x2fb40018c624020c, 0x621002bb51003400, 0x15572002661010, 0x2d5320010d101003, 0x3000019c60402651, 0x200137420012742, 0x3202018b21402, 0x6110000a22210012, 0xa510012b41021f61, 0x4010b10100d47030, 0x16db130219f02018, 0x722301cba40009c7, 0x4035965101a7620], fw [0x234332025a22100, 0xc610002e7b300046, 0x151102001440, 0x3014f10201ca7300, 0x26571000ae705004, 0x5a5001f420300450, 0x44000042a100, 0x219501002874302, 0x1c22000566200371, 0x103014e10300e1e1, 0x26754014c1020, 0x1087030091f40022, 0x670300cba50031c2, 0x30011a4030169605, 0x14a104022370301, 0x1a10401e0220025c, 0x3500070206011810, 0x2003f000003e0000, 0xa8a21026db30001, 0xea0200bc22100747, 0x1001461030044100, 0x24c102001360300, 0x84b40028c20403bb, 0x500001e752003d00, 0x1e0330020f7100, 0x219f03009771200e, 0xa50001370302852, 0x20001a743041fa50], fw [0x3dfb50000821204, 0x2a60402661030045, 0xb400097705003ee4, 0x3026510400347420, 0x2d33230014f04001, 0xea050091e21006a3, 0x510412360012f105, 0x5600000b122101, 0x2d105003275200c3, 0xb41000f7210014f4, 0x30033a510033b410, 0xe1e32028c100002, 0xfa30028c10401eba, 0x40030a42015b104, 0x1ea100042235001, 0x53340005500000cb, 0xb300053000028c70, 0x5011af3100520000, 0xe1f310030743004, 0xf000009022101c4a, 0x40012610501f9632, 0x2e743006633103, 0x3223002a4a04002b, 0x34002a6a040056b1, 0x37664003d06030, 0x3400259104003, 0x760200d8703002b7, 0x410014f010048000], fw [0x1cc2350356e3000, 0xdf704013f621003f, 0x752043d36002bd72, 0x1b962100640000, 0x13fb40038f104016, 0xd10200a470400af3, 0x600219f420092714, 0xd1a50003d75301, 0x8ca50029e1030071, 0xa510423603006c62, 0x10009b30005f0000, 0x398604003c75300d, 0x8b4001381050304a, 0x503ee710021eb40, 0x1bf2230264b3000, 0xdab5102711030080, 0x7050043363000833, 0x5c00000a81000, 0x12c33000f0320005, 0x3a410044e0100397, 0x3201a8e02016e603, 0x2bdb30020210001, 0x63101014ea50026d, 0x10102f7b5000a335, 0x1eb60501611040, 0x1e97030132105044, 0x110000b570303856, 0x50045b20301ce100], fw [0x14e105016db5000, 0x56753017e10100de, 0x3300151614005d32, 0x1014c10501cb6030, 0x219e31028c103005, 0x3a42020ca040242b, 0x30000275100ff221, 0x3a1b500409a4000, 0x5575300f92240041, 0x3230089351018ba1, 0x40052751017b1040, 0x4f75201cb703017, 0xa103007100000136, 0x203287100146102, 0x32bb500084a3000, 0x5c612030c7100081, 0xa020411b50017534, 0x6c00001967320, 0x3063200014e43032, 0xb720024461400487, 0x54007da410046734, 0x9e321009770402, 0xe0a040142105017a, 0xb310140105027ba2, 0x1039810500be2230, 0x1a8f400045712004, 0x47230009310013f1, 0x50427a50003d704], fw [0xdab52040410000, 0x3ef41029e1010035, 0x21302bd10401b4a5, 0x1e623500840000, 0xa1010149323015, 0xc105018b104015b1, 0x50092101003e100, 0x60734046633000, 0x144020096361008a, 0x3500044f41008200, 0x15710500810000, 0x2752200290b30005, 0x5a500242b4000444, 0x301bbb210080000, 0x71712007d00002, 0x7a02007b000019d, 0xb210050303007a22, 0x1005510001861040, 0x339b400030721005, 0xcb4003f2b300244a, 0x51003ef2300f3321, 0x2cf332031ab3000, 0x33b31020c6050151, 0x103018d712003e40, 0x1014f103021f6120, 0x9320501f210000c, 0x67050074000002f3, 0x2016970300a5332], fw [0xe5204009200001, 0x6e105016d1050123, 0x605039860300a910, 0x1f921401963410, 0xcf71300b3205009, 0x1000019d1030099b, 0x410099a5100a3750, 0x11624100aa35301, 0x26a0102c161301b3, 0xf4300c670401c320, 0x500b5650008d0000, 0x169a040304a0401c, 0xff400045b500084b, 0x21016910102f3604, 0xd310019610301, 0x9822101eaa500115, 0x22300c0323003e40, 0x73e4202351020, 0x24971400ac614007, 0xd7120162105017b7, 0x2304516030293b40, 0x2b51032422101, 0x9cb5001ec2240062, 0x350009f321000d10, 0x301e8252045d3030, 0x6473402c1105010, 0x260400a9624018cb, 0x30014fa210088000], fw [0xa700002f1a4200, 0xc432300253100081, 0x71301fca20003b20, 0x3017b10501993320, 0x43330017a105000, 0x9705002fb3003cb6, 0x2000aca1002de105, 0x1e205002331000, 0xc0353002f1000262, 0x712007d742000732, 0x10196b31007b7410, 0x306220006b230005, 0x3721007975300711, 0x119331003ee41, 0x163a50026571500, 0xf23210360604005c, 0xb5001caa510108b4, 0x4fa400052b210, 0x218210000ab5300d, 0x8a0101a710301dd3, 0x30011e242019e350, 0x9b31000c32003, 0xf7a5000fb3230099, 0x85330029661, 0x201a210402132130, 0x1192520028603030, 0x5250030070500717, 0x52006f75202e5a41], fw [0x41522000e065001, 0xc823102f57030073, 0xf3200b500002ff20, 0x5007340100a67230, 0x2a46040202604005, 0x561000a460401222, 0x302743030186105, 0x13272000a3b3101, 0xf7210427b4000a3, 0x100002d31000e320, 0x3012662100f92300, 0x52230019b52029, 0x3721038fa5200412, 0x300018b520091f31, 0xc6a2100ac00002, 0x5e314029660401b4, 0xb3001b910401be23, 0x203e47040176a320, 0x2f6b3002bd10102e, 0x7a50033010202e51, 0x5017c10503ec203, 0x26d720008475101, 0xb41030225b4002bd, 0xa3001b31020091e4, 0x20375b400196a510, 0xa90000014f23024, 0x961402e0105008c3, 0x6100a80000410604], fw [0xa610019a10502, 0xc161502fd102012f, 0x74003aaa51015c70, 0x3002bb4002bd3400, 0x323029062002f, 0x91040196105020e2, 0x2102b133101d8e30, 0x21c22500e660400, 0xd8603009c72402d0, 0x10200daa42009975, 0x300c600003a5a020, 0x8d6040073f41009, 0x7713041fa4000d17, 0x302d010300c3000, 0x44402006820401, 0x61605024273000a7, 0xf0203aa612019da3, 0x1ca102000aa530, 0xbd000021eb50018, 0xd1010126b0100cd6, 0x2102b632301c0340, 0x2d235036775004, 0xe0100d834100fe, 0xa50028f60503df10, 0x30039101018b1030, 0xcf101044d20601a, 0x210000b700001e23, 0x21029ea310126a41], fw [0x2f6b50014e72001, 0xa8e41008bf410215, 0x2210338232003061, 0xae714000ea400, 0x10b10000fa22102e, 0x7103023a22000da0, 0x19e33001b3f40, 0x16eb40003e50000, 0xac72300ce70301a8, 0x10403f5650000210, 0x10143a3200915000, 0x2e510300a3b5000c, 0xbb100129b5001deb, 0x4102e5a5101f6a40, 0x2e01020044e0300, 0x55b400019a5202c8, 0xf410002b41000210, 0x8bf3201492240, 0xa471401dd30500a, 0x3751022222302966, 0x130018a52032f740, 0x20270502bd62300, 0x5e302000db1000cf, 0x1de721003ef0, 0x300ce0000028b400, 0x2ee6150026b5100b, 0x1361005671001a26, 0x1200166100215242], fw [0x289a5001cfe3201, 0xc4b5001f1102000e, 0x60301093410163b2, 0x100d535001556210, 0x293b5000a740200c, 0x3753018610004091, 0x50044f230065220, 0x2a4723000631003, 0x1a101000a7140242, 0xb50015bb4001f161, 0xbd75301b91020, 0x430201ea102031, 0xaa5000da7230255b, 0x102f1a0200b4603, 0x2d5312002030101, 0xb340301b41050130, 0x20500b5a2101b310, 0x401f9a14010b7040, 0x3ef01000eb20031, 0x1a0400d8b5100e10, 0x73e4100e0000, 0x14da31014ca0201, 0xdb34000b572400fc, 0x321001030100b474, 0x1000970400fcb300, 0xa0a020012b5100d, 0x1723010e74000b0a, 0x2101ac1050409720], fw [0xd8a5102c060401, 0xcf10400da743015b, 0x72100e1f200044e4, 0x10019b100091f210, 0x14100030510000d, 0x8741003f70200b77, 0x4003f714010fa52, 0xd6752030c72001, 0xa7b4002f0f4102e0, 0x60401c3203024960, 0x401cb101001a7100, 0x8be410310b51015, 0x82050080621009f3, 0x3003ee2300d1743, 0x1ca10300cf72303, 0x102016c60501c6, 0x10500a7f4200cd75, 0x3003c71400396300, 0x13d30401ca71003e, 0xb70503f0e1001d26, 0x2002fd1030239241, 0x155a5101b3f3101, 0xef35000bf34002f9, 0x10300e270302d836, 0x411103002ea400, 0x27b400073f2001f, 0xde2001cab5100336, 0x10029110000ee000], fw [0x38203022db5100, 0xa100010f00001f9, 0x710020c10400e673, 0x40207b320108b020, 0x5572100dc705033, 0x9104027b62100e0a, 0x2100352200151b31, 0x3f2b400219f4302, 0x32102f3613017b, 0x102002710002de71, 0x5012f652010d0000, 0x249615011d341016, 0xd7040073400017aa, 0x4000df75300a6605, 0x403e40037e10000, 0x56b510033b510132, 0x74001d210500b710, 0xdca2100a52210, 0x2021020013a5002b, 0xa734010d10001d26, 0x10030b101003ee42, 0x1263200a3b4000, 0x8410001a7703000e, 0x100005ca5000e836, 0x30565003e71000, 0x21f604010f620005, 0x73400106000022fb, 0x5101cf402001e703], fw [0x38f340021910202, 0x7f2210190b520013, 0x713030460400e140, 0x203e775002562300, 0x2ee21000fe743014, 0xb020409b3002c11, 0x100fc7210039715, 0xaf32100c120301, 0x6a204037572001ea, 0x10500f5604010f72, 0x3008b100005f7130, 0x151b50010b70500f, 0x77540444b4003006, 0x3400a8a500028a50, 0x26c22501c4b4000, 0xc3b4003f9740020e, 0x35100eea02015333, 0x9140301deb500, 0x19a400084a50012, 0xa35300e5a0401b3e, 0x200ee7130302350, 0xa7e420014e0204, 0x9b400013b5001de, 0x102007bb40011ae4, 0x40350302f96200, 0xfeb50007160400d, 0xf603042a60500e6a, 0x3102cc205031a103], fw [0x1b3e21013732301, 0x90b41010d7540264, 0xb4002467120444b3, 0x12f00000102010, 0x12d0000091e4000c, 0xd603003760301267, 0x20022510100d4605, 0xecf4301f910303, 0x6060303671000207, 0xa41037fb50019bb3, 0x31662300327500, 0x14f4200ec40101e, 0xaa21003770200a75, 0x10296a50006a231, 0x1fb60302de71401, 0xdeb4001fde30014e, 0xb4001f6105010875, 0x2001e605017c7400, 0x106723013b70302f, 0x46210163b310102a, 0x31034f1050071b30, 0x11ae1003cbb4000, 0x53a31013a352021f, 0x10403a9100000520, 0x100efa5001027510, 0x3062301f210503b, 0x420301cfe1002bd6, 0x21002130400e1f43], fw [0x12033003da36003, 0x677400008202024c, 0x61002966140055a4, 0x304a21020c1050, 0x1b3f30020a105004, 0x6614028910000ece, 0x40152364002e720, 0x49721003ee4002, 0x30b3200a7f41000e, 0x3030230b01016b32, 0x100a3a40021ea500, 0x74a320073e43040, 0x9a30020710500797, 0x2100d8b41011af20, 0x202103013d31300, 0x2872100126130362, 0x1040286b20032b75, 0xa7f21003d1000, 0x22c10303e330301f, 0xd403024c712000db, 0x30020263100ecf21, 0x10f7530264b5000, 0x9271001d8f400381, 0xb300246b4003bcb5, 0x73e32004d2120, 0x2ba71003c235000c, 0x203008d60500a01, 0x10e7410190720], fw [0x13104007161001, 0x6b35102191040012, 0x104024c101024534, 0x6b250026fb400, 0x17aa30001d34000c, 0x42030263a3202ee6, 0x32008be43012d721, 0x2c0603025130400, 0x893020290a4001f0, 0xa5002e8321032b70, 0x302fdb3002b33230, 0xd575001c6b21024, 0x2330030971004023, 0x303541030375104, 0x246101041921001, 0x1d220000a10300c1, 0x30300eeb50005232, 0x196a410027b300, 0x910102f3605001, 0x4504023b60500542, 0x40018a510052100, 0x371101012375202, 0x4610005561303c9, 0x100008be32018aa4, 0x8923100433230, 0x118704044d205034, 0x560300021050014e, 0x420129a500024230], fw [0x29560500c3b1000, 0x32350006a30302ee, 0xa1002b626100d5b5, 0x3e2a3002b72240, 0x1e1050249713026, 0x4b2101a8f01029e1, 0x219f310028610, 0xdc1030242a5001, 0x123003832210219, 0xe01001a10400c920, 0x5022610500196200, 0x4873200a0743013, 0x8a40009760201d21, 0x100467210018620, 0x223105021e73000, 0x3361200b7b510018, 0x102024c100013874, 0x3001610100466040, 0x3a5a0400dd75000f, 0xcb210290b2100d41, 0x301fdf40035e103, 0x2201010271b4000, 0x4334000141020022, 0x340003f734008331, 0x300d010202aa2510, 0x10d60501d8e32010, 0xd603012da4002194, 0x3028f6040079703], fw [0x26b351016e72100, 0x301040026710002e, 0x1040018a31006cb4, 0x1b730402711010, 0x23c105015bb30027, 0x5221023b10202e26, 0x3000dc2050162a40, 0xa660401cfe2102, 0xe06050150230002b, 0x1040235101026035, 0x19d350016c6040, 0x926140091e01009, 0x9a31012370400e06, 0x40267b3003dde01, 0x1deb21007022101, 0x2310000f77030230, 0x10501e0213002810, 0x400fcb4000daa310, 0x261010042240002, 0x610500e1f2100306, 0x20006b3510140742, 0xbdb20005672400, 0xb7a500140a510140, 0xb41013f74101dd22, 0x4003061300e42300, 0x23b6040374350042, 0x620400be3040027b, 0x50000c220011a710], fw [0x8930300cc20300, 0xfa500249101009f, 0x213003c105014650, 0x157a40038a1030, 0x339b300300100015, 0xc724015b7230455a, 0x5003c2704019d721, 0x86340019aa4001, 0x8f353033da510039, 0x614002ea50017b00, 0x10e7020423a010, 0x2812210039103004, 0x4e020356f3001cff, 0x41000036000fd103, 0x2c410100e833101, 0x46100025d2300033, 0x6400233a32014ea3, 0x14f0300267320, 0x73f300151754042, 0xb604003410400647, 0x25025971000b7a51, 0x3310400a072101, 0x76000000ea500030, 0xb51039bb500082b5, 0x7b620031d3020, 0x34b2310079613018, 0x7321000d1000271b, 0x210026b310012610], fw [0xc832100dc60300, 0x48105010d6040034, 0x74000fca400451a4, 0x6632100461030, 0x419a10004d202014, 0xb3100b0a04018a0, 0x20410100c5205, 0x1d7304004510102, 0xbdb5000441020290, 0x1040127221016c10, 0x74715013c2040, 0x441b310064604009, 0x35203c310002551, 0x5016975301b3f02, 0xbdb40012db2102, 0x86b21006c64002a4, 0x204006c100004032, 0x1028910300072100, 0x3f1050030b21014, 0xfa40016372400f23, 0x600081b5000cf620, 0x162742027e34001, 0xcb72000ecf010071, 0x714019e230002120, 0x3017b70302802400, 0x24c10302ce10000f, 0x6205003d10502ec2, 0x200001310045e203], fw [0x3eb70400cb10101, 0x1af1002a6605019a, 0x13261203ddf0, 0x1010fa3100561010, 0x53b510056105040, 0x9a5001d8e3101767, 0x5200ece4303b8b50, 0x196000001a71300, 0xb4a0302621010039, 0x7140071b50003f71, 0x30053640000da520, 0x3bc10403bbe40005, 0x510503186030258a, 0x3002ee2140052102, 0x5310400cd70401, 0x74753000ea52004f, 0x1050207b41019000, 0x817240049a400, 0x84a40038fb40029, 0x61030262615003d7, 0x1403646140207b31, 0x339b5000a860301, 0xfca21016ca3103b1, 0x614011e230007d71, 0x300fcb520219f400, 0x34b50000a630014, 0x7232030460500573, 0x300bc3010091f41], fw [0x27b102014421303, 0x2f3400091f430018, 0xb210302214018671, 0x2018574200e51000, 0x64103011b23502e, 0x43600423b4002842, 0x500229603044e604, 0x110b52015b10001, 0xa8000005f650002b, 0xa5000d510000e570, 0x4005572403db6030, 0x60103012db40000, 0xdb21005f10501bf3, 0x2400003100059304, 0x17cb30012d10003, 0xc2b5000ece24017c, 0xb400364a51000330, 0x2029f35003b7b500, 0x831202c8e41027, 0x1105015bb50035e7, 0x14017a742020ca21, 0x3f2740019a72000, 0x960401961000009, 0xa300190a5101fde3, 0x100c6603015cb500, 0x3f120401f3212016, 0xf3210002a5100d6a, 0x200073e3000bdb10], fw [0x1d2a3201d4b0301, 0x83303013322600ac, 0x715018d603030560, 0x303cb70300807040, 0x18b10003a560402b, 0xd10300f7605028c1, 0x50044f030190a52, 0x3bc10301a8f0200, 0xb932103162130030, 0xa52032c620028910, 0x501b3e0100647120, 0x2ea510190753007, 0x1105002f60200976, 0x302c0b4102f0e13, 0x6c64203b710100, 0x445040289612002b, 0xa520106a02006c10, 0x4005f714010b7120, 0x18d753019db40023, 0x371300dda24004f1, 0x2ba530423a50, 0x8b500007350400, 0xdca05018a7130073, 0x10003cb60300dd10, 0x3535000783030, 0xe3100030621017, 0x7221002d24000fca, 0x5202ce73202c0a50], fw [0x18b4101cf00000, 0x8410501a87320268, 0x710004871400fd10, 0x14eb3000197210, 0x91e430267340001, 0x4502001872000811, 0x10018b010100210, 0x8b504008064101, 0xf065000473510233, 0xb5102961050055a2, 0x80104011ae320, 0x2f0e4100fdb5001b, 0x3e4203857140233b, 0x4102ec221007d104, 0x7b1040037a5002, 0x93105017cb500110, 0xa520002620002bb2, 0x1000fb4002e2a410, 0x3c3604019aa21006, 0xb32100bdb3001616, 0x4008c36001fba50, 0x218710019d75203, 0xa9705019c7530102, 0xa50019b713012225, 0x176b4102427200, 0xfea21019a723031, 0x9236001b20302901, 0x5007410201a8f31], fw [0x10b605014f10002, 0xeea14024cb510028, 0xb210015360039820, 0x4009110300212010, 0x270b40007d10001d, 0x80000295a04012a2, 0x1300ec40001f4364, 0xcd72401c661000, 0xa7e01018c71002d3, 0x3500032b50008e33, 0x1021861001f27030, 0x204715014b23002b, 0xd33001c6a5001eb6, 0x400997200151704, 0x797240246b3100, 0x5362102a470300ef, 0xb4001eab4000e661, 0x4030cb4202266030, 0x647030102620010, 0xea3000c671401d20, 0x1296030092730, 0x12023101e835101, 0xce703011ae4302fc, 0x22001c6a400108a5, 0x2a6a05019da400, 0x91504022da4102c, 0xe1030324225030d2, 0x12021b32101e2341], fw [0x1cb75303f934002, 0xa834003d76150122, 0x30303e410002ba63, 0x5007350300243300, 0x682030099721004, 0x570201c672302cea, 0x51011c3020371100, 0xe4330018ab4000, 0x14f1303c970500b5, 0x60403cbb5000a064, 0x1f3312001c3600, 0x146e0301c472301f, 0x4204039d34002e71, 0x20146f4102ceb31, 0x367b40010f62102, 0xf7b3101a84020118, 0x6050068304019db5, 0x3a970400f71000, 0x21e330009910502f, 0x3a03013e3210207b, 0x20298a500097101, 0xcbb400044f0202, 0xf774002497040053, 0xa52004fa31022635, 0x311604000ab510, 0x3c6100094321010, 0x92210354b4100916, 0x3000921020120360], fw [0x42210000a074502, 0xe8341019c60300c3, 0x7210123a0301b3f4, 0x1019062000892030, 0x1f0a0200d8702015, 0xca5000716140132a, 0x3000c361301c8350, 0xb0105042b60303, 0x4b224000a7340222, 0x30401d8f20000971, 0x20019b500286a200, 0x5921301d360500a, 0xe101017573004362, 0x5001e6030150240, 0x8170300ac10201, 0xd8f410289a400204, 0xa3203f2103002bb2, 0x2f31030186b400, 0x997240258b30020, 0x734201f071202336, 0x10037e6030343225, 0x1b3f320049b4000, 0xa910103f710002ba, 0x10301f200001b340, 0x10037b4001ce7130, 0x5ca4001a8f4200a, 0x3105006d301024d7, 0x12038fb50000eb10], fw [0x19732103c970400, 0x187240091401012b, 0x2060016715017aa5, 0x79b5004046040, 0xa7e400405103030, 0x410400362600048b, 0x3201de7530059203, 0x3e03230376b4100, 0x46b2102ce105013b, 0x605008d1000376b0, 0x102cea4103c76040, 0x52b200316a13008, 0x2604014c60501027, 0x400a7f010080602, 0x300104006ca5101, 0xfd000008b5030258, 0x72001f673203d1b5, 0x1030632102d06130, 0x1d8742011e33000e, 0x1f10024634000932, 0x6007834001b4720, 0x29b32100cba3000, 0xa7e3100bb2300012, 0x1010066330022f61, 0x200b5102018ca400, 0x280a400080a2103c, 0xba01020c60400c31, 0xb4104002e100], fw [0x39b10001cbb4001, 0x4c20401d84020227, 0x34100d610503fb20, 0x303b110101b3e410, 0x80204023c74202e, 0x210301b3b0102223, 0x2400ac713024cb31, 0xd51050207b5201, 0xe9603006232101f0, 0x71300b3221014930, 0x300d110400cf1020, 0x280a5002e263500a, 0xb0201eaa510080a, 0x520140b510042340, 0xcd105023074100, 0xcb102007da5103bc, 0x723020a00001ea73, 0x29375001e97410, 0x356100011d221003, 0x4b2100daa0102e2b, 0x4100fca500303350, 0x409b500055b4100, 0x53b3201a8e420233, 0xa1200c3b21016db5, 0x1001972401cf5010, 0x3e73500014501018, 0xab500030720016cb, 0x3201181000102724], fw [0x23735302f7b4000, 0x4450003f5b5103ee, 0x715028f100023335, 0x2008d70403502300, 0xa230101f3240009, 0xd301027134000197, 0x23021f7050138603, 0x1a8f30003310100, 0x187230044f130196, 0x301029b24102ee10, 0x3014a10101b4a400, 0x16714028065000d, 0xf102008da2104511, 0x401fb743007bb21, 0x12970301a840300, 0xec50203cd71500dd, 0x10502f3100013210, 0x17ca5003023400, 0x9d221014ab51011, 0x9330003ef3102337, 0x2000f33600161a31, 0x1021000073e4000, 0xb3206016723100d8, 0x64000a7503012cb3, 0xdc62301fcb200, 0xaa221010f72401f, 0x67420261a0402461, 0x1440400d8104], fw [0x226723026eb4002, 0x300000079b410073, 0x500003d60301cd71, 0x2008260301002230, 0xa7f30020a603026, 0x1205002f702011a4, 0x1f303008c321, 0x219e420163b5003, 0x103038e32000f7, 0x105036735003c361, 0x402a824102433510, 0xe1e41009c605025, 0xe3200308e300255b, 0x41028b7400207a52, 0xef64200d6b3000, 0x1960301eab500044, 0x40000ef1040162a3, 0x20774200491000, 0xa6621023361301d, 0x8e1002fdb5002f51, 0x502e4350018cb52, 0x258710003973501, 0x8ab2100191010122, 0x32302191000046a5, 0x1810003782350, 0x280a30025430400d, 0x1a40013b10000ce7, 0x4011e340018d604], fw [0x18ca52000e10200, 0xaa2030218a3201cf, 0xf30000d104002ea3, 0x37736000872040, 0x10d1050316102023, 0x73200b4a5300121, 0x397340075321, 0x19aa30018a61000, 0x7026204167050018, 0xb31010b10501cf40, 0x30308e1003ee7140, 0xa104024d703026, 0x875100091020267b, 0x4000445010390261, 0x289b51014f62100, 0xe7204030c10501d3, 0x1000108105023c00, 0x10610201046400, 0xbf33001a633000e, 0xce03014b23101fdf, 0x3203084030359b50, 0x2104010410402, 0x8ca0402e02050271, 0x1000180a21026d35, 0x1fd50103b81000, 0x3e5030102105016, 0xd10001d8f3103d71, 0x102956030126a31], fw [0x27b604001e10400, 0xd1a5201c4a500118, 0x1050123604034e33, 0x2c330019ba210, 0x1a1020300704002, 0xea210045713013fb, 0x3000ec5040097a02, 0x1910400b060301, 0xb7130073f2102fd, 0xb4001ee3030403e3, 0x1810402297530, 0x126a510016105042, 0x7a30010123202267, 0x43005d21000d4621, 0x1a7250014930400, 0xc020500d162001b3, 0xf0101c22210034a4, 0x11060301522030, 0x7c33000b4100025, 0x8a21011a50400e15, 0x4040461200e6a50, 0x3b532001b960400, 0x2b1000008230003e, 0x404016eb5003d060, 0x4039e23500bda210, 0x308f32027a304019, 0xa3500249100000f1, 0x40220753021f732], fw [0xe2a5002c321200, 0x2f104002e102008b, 0xf21004fa30005430, 0x3000a10203682310, 0x2bb5001c8223000, 0x9104002d360019c7, 0x4002b1030030100, 0x1532100a740100, 0x7ba3001766320219, 0xe030226b40027735, 0x1026c220028db510, 0x416703017661003f, 0x9b40002810202bb7, 0x510438b0101b3e32, 0x2102002710500, 0xeb500308f400304, 0x20500261020037a4, 0x190a4102337520, 0x405b300262b40004, 0xe21201bc34001517, 0x1200253500230742, 0xa0b53024830302, 0x6661001066030023, 0x3500060100028c20, 0x50258a4000b42030, 0x146f240019b40037, 0x5b30025500001cfe, 0x4100d4a520118653], fw [0x1cd714037510102, 0x4ca51004fa410010, 0x30200953210289a4, 0x1026873200dc6040, 0x14c60300fe70301d, 0x52030146e2402f96, 0x30014f02013b105, 0x1e9a02001610300, 0x4e33001f06040039, 0x1050427a40024973, 0x40140a10000b3000, 0x2db2210037104007, 0x3502031c32004323, 0x200014103008be02, 0x1e70400e6a5100, 0x6d2030356f400013, 0x1020146f4003eb10, 0x1210201c6b400, 0x18a6200102b5002e, 0x20400321010293b, 0x210132642037ba23, 0x1d230001e10000, 0x34a51030cb30000f, 0x1020155a31000e10, 0x100fea40030b6100, 0x3ee03000d101026, 0x800001b3e43006c2, 0x500034101012e100], fw [0x1d3a31002bb3000, 0x8060402a6204002b, 0x1010356104004910, 0x4012b205030cb400, 0x223b020048103008, 0xb502014610400461, 0x2045560403e2a50, 0x19a710002810300, 0x12a4100441040027, 0x103000963502ee61, 0x34f10100261040, 0x26db40006c10200d, 0x1b2100ceb0201906, 0x23031160500b3262, 0x7340400e424001, 0xe0321011a5030258, 0x7230142101039860, 0x5004336000eea500, 0x2002210140104032, 0x4206003f10302b92, 0x30003e10200f5100, 0x147230037b10300, 0xa632015cb03006c, 0xb3003e7b50001e10, 0x203f2340029ea500, 0x18aa500064705003, 0xd1040014e0301465, 0x20049b21001a103], fw [0x169604003710300, 0x8b40400042210082, 0x1010048b2100e140, 0x100b4620005b3300, 0x2eb30024472000b, 0x7604008010100b56, 0x300397100034102, 0x140610027071302, 0x623002aa353034d, 0x605003210203c036, 0x56102014db300, 0x30420402f9b50017, 0x22301cda300014f, 0x21015110500a6703, 0x14f105004722101, 0xb471402296210081, 0x7040051223026875, 0x2003f60400551040, 0x1ae32100fdb41003, 0x103006333001fca, 0x30004f104014d100, 0x2f101002e10302, 0x647430016613012c, 0x1000359102014c60, 0x4005cb0202627520, 0x8bf0203a5204011, 0x721002f4a2100daa, 0x410142100014d623], fw [0x24ca50003ef0200, 0x12212030cb5000cd, 0xa50019c714021861, 0x5028074201cff100, 0x52b300367b50030, 0xca40035970300a87, 0x3032e704041d203, 0x93302001970300, 0x2ba4001c6703003f, 0x10200aa260016910, 0x50162b50003e1010, 0x14b232016e70300d, 0x4603006410200efa, 0x30011ae300072330, 0x2b6363016310200, 0x3d1030305a5000a7, 0x400032e100016110, 0x1001c331001b3130, 0x26f70302bd710006, 0x102029610001c62, 0x4000002030070205, 0xa614003c10301, 0x4d72100746100002, 0xa3101a8f41000030, 0x3007d702005c1040, 0x39102015b102015, 0x7642004035001a32, 0x302e83500423640], fw [0x257320007734001, 0xeaa40000aa320295, 0x7420429f10003b32, 0x3031774000741050, 0x27ba050293741007, 0x3103017ab5000561, 0x30099b2103e2a40, 0x28da4100bc32300, 0xd470401cb6230055, 0x10300c3b5000e1f3, 0x20427b5003242050, 0x521010290723004, 0xf10201a970500723, 0x20012ca520071101, 0x30a21036734000, 0x39632026db5000a7, 0x40402082600044f2, 0x4019bb4003bbf230, 0x28b71303bc740000, 0xdb400049103006c1, 0x3028bb400048104, 0x3112040155a4103, 0xcd710000aa510114, 0x350020335000dab3, 0x1004610400145030, 0x126620016d10101b, 0x960300bdb50016c1, 0x20033a410044103], fw [0x14733202a475302, 0x29a400014f410064, 0x1040151a500404a5, 0x29223001eb2050, 0x2a41000190613002, 0xfa40008810402e32, 0x503773500044f04, 0x1a7a5000b771402, 0xa6604010e61200fe, 0xb400084104000fa3, 0x601040223b510, 0x18cb5002c410003b, 0x8104017573400746, 0x140290b500094330, 0x82104016370400, 0x811020006321033d, 0x6100028703001962, 0x30174714012cb210, 0x356e020092610008, 0x102002f61200b01, 0x18623039b704, 0x217223014370400, 0xfb30001661403d9, 0x231010fa51007d10, 0x1003071300c52040, 0x3c61400ecf3100b, 0xd71001b7313017a1, 0x402243300297753], fw [0x1ee350019b10100, 0x59314002ba410286, 0x710010eb02019a10, 0x2009c10501427040, 0x9910403aa604009, 0x836002f71000126b, 0x410071102014ca52, 0x18a21007bb5004, 0x5560303b7a5001fc, 0x61000e4340037320, 0x60092105037f7400, 0xbf23000e1503025, 0x51010017320038e3, 0x4003192030338230, 0xc52020219e4000, 0x4a30303c9104000f, 0xb5000d1250003961, 0x5031c32102ff2060, 0x4447200200302016, 0x9603028bb50008d1, 0x10398a04001aa51, 0x398102008e35000, 0x19310022da400129, 0xa40001e71203bb10, 0x18c102008b1030, 0x18b105018a10100c, 0xba40002220300a86, 0x2101c47140044f21], fw [0xec402001872100, 0xac105020c205011a, 0xf210076302008410, 0x100be34102497050, 0x1d261403bbe4301b, 0x4b50006461501662, 0x300a91050266a40, 0x8110300a810201, 0xc522100a7103005e, 0x33002c072301a710, 0x502c8e1000862400, 0xdd102004450300a, 0x310401b3504014cb, 0x2102be7540012612, 0xdc10000e150000, 0x33a3103b870401a9, 0x612007b101006061, 0x50039634005f6130, 0x15ba5000fc72400a, 0x105032b35000b07, 0x501a210502bbb51, 0x223a51023e21201, 0xfb3101f6612003e, 0x501019f10100bda3, 0x423703022e3500, 0x2e9313007410401d, 0x372500e1e2000ec5, 0x30073101019c105], fw [0x863030099a4100, 0xfc7230012710002c, 0x30200c310400c535, 0x1003ef4303133510, 0x921040262b50013, 0x422100d6a3003bb4, 0x3006a22000bd101, 0x3f910003bb10202, 0xf50000375b50020f, 0x310003a340011320, 0x300d4a2101b96530, 0x3f71200b710300c, 0xfa4003b810500746, 0x1500ac613000d740, 0x2fe231008d10400, 0xb4b4000a3b300228, 0x230008330200cda4, 0x100a4b5003bcb400, 0xcba41035220501b, 0x4613008b10102f73, 0x40006d32302c4a32, 0x2a4603014ca0403, 0x8f10000e70302c4, 0x734003c71302be61, 0x4005423102102310, 0x1ac64100ce612045, 0xab5000ae10202206, 0x50039a320169a02], fw [0xa910300a810300, 0xa710200a6103001a, 0xb21011a50200a410, 0x4003c6130155b510, 0xa310100d4102030, 0x8000003b304027b2, 0x500513100014401, 0x28db4100d110200, 0x3961001b622100d0, 0x10400cf105008462, 0x303732050400f010, 0xce10102f7b30028, 0xd10100a010103bbf, 0x3100cd10200cb105, 0xcbb5001cb10500, 0x55703008bf400055, 0x7230266b4001cd61, 0x201fb712014c7050, 0x5671403df10000c, 0x221006e22101153, 0x210050340005c100, 0x56614001d33003, 0x59b40001a613013c, 0x22302f570400e610, 0x9c10400e26020, 0x2453300099103001, 0x4e230071a50004b3, 0x4000971030146504], fw [0x19ab30022962303, 0xd7610011a4040202, 0x60500e210000b410, 0x2038e24100e11040, 0x38ab400091f32010, 0x6705008722300d4b, 0x32000db500025242, 0x2bd74001cd71500, 0x7350100b4101030a, 0x70301f06030044e4, 0x3030ca5002b62210, 0x1a121003e1b4100d, 0xd104022fb03014fb, 0x400163b510096321, 0x8d625002b73004, 0x110000dc1050110, 0x723035d360009962, 0x103c035003e52210, 0xae1040099a0101d, 0x3101015822101b3e, 0x4000ac1030126724, 0x34a5000da10201, 0x20350006e301003e, 0xe21020472501cd71, 0xefb3000daa510, 0x38f75001b4713001, 0xab41013120300a61, 0xd610401cf631], fw [0x23c102001862403, 0xe4705029d2210016, 0x615014010100cd10, 0x301f010100cb1030, 0xbb330044e100016, 0xea4001ab321018b6, 0x1400cda2100ac615, 0x189313016634002, 0x4523104636030230, 0x101028ba50005c70, 0x3022e35201502320, 0xf5102015ba40004, 0xfb3004447100308f, 0x2003eb6140091e02, 0x30b41023922000, 0x202210290b4000ec, 0x10402f16030218a1, 0x4871001757500, 0x17f20400c310301c, 0xdb40024d60500976, 0x10308f1200bd103, 0x13a4002f775302, 0x7a313039123102f6, 0x74200e610201de10, 0x5000a63400277210, 0x31073200e510101c, 0x6603020461400082, 0x500146f3100b7102], fw [0xefb5003c210003, 0x6060501fb10400dc, 0x1010258b400044e2, 0x303a8a4000d8a500, 0x106105006410000d, 0xa1030403f4000486, 0x1402e01000064614, 0xdc70401fdf1003, 0x2871400914000073, 0xf4203c5350007972, 0x3036b330004fa500, 0x102102009c70500d, 0x6102026210000b76, 0x12002332100d4100, 0xeb40010134000, 0xd165000d6a400142, 0xb300370203006061, 0x40014e21013fa400, 0x17e7400096221008, 0x160400d4104030a7, 0x4300853210291605, 0xda72000fd10500, 0x99b5100927150308, 0x742001962400fc10, 0x400d110301427130, 0x28a20008b50100c, 0xf10301a760302c8f, 0x300429e100108603], fw [0xa4a50042324002, 0x18614008bf42000f, 0xb21022da500028b5, 0x53b4104101030, 0x9c100000eb13020, 0x7641009833000ec1, 0x10190b420277302, 0xa7502014c20303, 0x8402001810101a7, 0xa40019061002b620, 0x6011010400741010, 0x444a400405b50015, 0x5725010f10202021, 0x100e61040044401, 0xcd10001a320400, 0xe510201fe64203af, 0x223002d23202a460, 0x50048b51036b3310, 0xa3a5001fd641029, 0x374000e210304011, 0x300e11020048b31, 0xbd624018c72001, 0xd103010ea52003e, 0x40300df103031874, 0x1009c60404196100, 0x10b1030146503000, 0xf10101a260401a32, 0x23000e1030034721], fw [0x18b51026810100, 0x50240006cb50020f, 0xb1001d3604030410, 0x10eb5003c76050, 0x16d713002b330006, 0x604005e23001021, 0x100a07410290a30, 0x291604013432304, 0x5b40000d7210002, 0xb1000fca30014920, 0x4032f753032e7320, 0x262632032d73400f, 0xe10300fd10103101, 0x1882620028a40, 0x27101001910001, 0x8cb40011e3600014, 0x4000286a40029335, 0x1db220019ab400, 0xa67050039635011, 0xa10300997230091f, 0x42020c7050119340, 0x16e1000293b3002, 0xfb321020a642038e, 0x321016171503dfb4, 0x3e92060270b500, 0xf5101042772001e, 0xb204033a70301464, 0x201c6620021eb30], fw [0x43230034274100, 0x2fb0200a7e3000dc, 0x22101f1632011af4, 0x512210044e210, 0x27b210051303010, 0xf103013510402587, 0x14004d2300161714, 0x1a7a01019d75000, 0xc223000fb100274, 0x3130008231032bb4, 0x73e200084b500, 0xb7614007db4002c, 0x330203bbf40010d1, 0x4033a753002eb50, 0x1671000cf71500, 0x27b3102201050281, 0x20600b5621002fb5, 0x161705012e1010, 0x2be610012c10400e, 0x5634011f230010b1, 0x401f33200244a10, 0x8a321017610101, 0x55724026fa50008b, 0xe31037fb4000cfb1, 0x13b4001291040, 0x186b500126104002, 0xeb40006070500012, 0x30005f61000cbb21], fw [0x1f6a51000db4102, 0x33651010861301a7, 0xb500176710018c72, 0x4010661402df3200, 0x142103026f723001, 0x31030012103007bb, 0x3000e15020052b40, 0x1cbb4200e670403, 0xf9b50019ca5000d8, 0x6020244a50003b30, 0x3000f10301b4b400, 0xae10000ac101000, 0xe10401cab52003ee, 0x2000d1020266b30, 0xd4705011a10100, 0x37b32027f3610348, 0x604022c10002da36, 0x25332101f1a530, 0x16d712019a75000a, 0x910201be33000091, 0x50120321020c204, 0x34875103bbf3000, 0xf762102853200052, 0x73001d122101fba4, 0xa87040403e020, 0x3ce100039a360035, 0x6e4200e1f30026fb, 0x500002103017e102], fw [0xdb20002120401, 0x53350014f10400ee, 0x604007ba5002f160, 0x40102a2100a86040, 0x1e10301b4b5101c, 0xdb20024264200413, 0x4001d4b1300e0621, 0x21f100005f61400, 0x3973000d8a4102a6, 0x1000441b40014d10, 0x1012c10103b71000, 0x14c103007c321006, 0xa250014fa5002976, 0x130308f41005b230, 0x1a7650014a10500, 0x19103003770301fb, 0xa5200ec501012910, 0x3010d61203a8a300, 0x18103001e705015, 0x5b41001610400606, 0x500b06210110621, 0x8160300cf71402, 0xf0e40027b6050013, 0xb02030ca3003e920, 0x50123102023a3200, 0x121103000d340003, 0x6203000eb21011d3, 0x2000141010143102], fw [0x3410301d522300, 0xec1000033102037f, 0x10000ecf23002d35, 0x2ac313003c7100, 0x266140123614013, 0xf10101cc23102581, 0x20315604005cb32, 0x32e604005020300, 0x213030403f300026, 0x610023b603016310, 0x5002bb3100301020, 0x1c7b1203cba40003, 0xef420049b3001611, 0x5002f103002e101, 0x2f9a40004861000, 0x27a500280640018b, 0x1010120220018c72, 0x30143b30024d1050, 0x25340002b102011, 0x8621002334000a41, 0xe560403c3605, 0x1f9614001a10100, 0x9140200271040155, 0x105000da50024910, 0x3016c704014c7040, 0x1351020031230024, 0x6b5000852100258a, 0x5002446130049b31], fw [0x63231001310501, 0x9220004223203fd, 0x33000121050444a5, 0x64704002fa500, 0x26d10501c4720014, 0xd104000f10501751, 0x40071b510053b01, 0xe105040971002, 0x32321000d105003c, 0x1040013612007724, 0x14a10202671040, 0x265101001a620026, 0x4104013fb5001343, 0x101631000262105, 0x24471300e060302, 0x7070302257030146, 0x10103c7100000a10, 0x500dc62100892500, 0x2fa350016e104016, 0xd1030009103006b2, 0x2000ae704016c105, 0x3a7203003710000, 0x46b500014e040034, 0xb3001431040258b5, 0x244a300229a500, 0x1f9610038ab30003, 0xa220036d22000556, 0x301421020032a50], fw [0x13d314027b65101, 0x61102004f1010045, 0x100026160402c532, 0x300f7603027b1050, 0x110a21001e10103b, 0x1610003c71502866, 0x303cba50001b303, 0x43350004910200, 0x7ba400012a32001a, 0x1050266721018b71, 0x5008d6210091e320, 0x91e310046101003, 0xfb50001910501312, 0x2301cbb500371704, 0x45103004410101, 0xdea40001810503f7, 0x6040100321009626, 0xbe22100286200, 0x2bda4000ece41002, 0x7b20002662000903, 0x400271b500275240, 0xf923201bf33000, 0x3f1040046b20011a, 0x501026f6410110a5, 0xc8350003e1030, 0x141040013100011, 0x8604014f10101291, 0x28d710026f104], fw [0x60105017d30300, 0x5f1030032b4000ce, 0x100045a704013fa2, 0x1011330400301050, 0x2da361015c303042, 0x7b30011af42002f1, 0x5002e1050286b50, 0x271721010932000, 0x5c101012f100016e, 0x103016d104002c20, 0x2012cb40016c1010, 0xb0203012d703008, 0x8b210108612013fa, 0x50002b1050059303, 0x18c104018da0201, 0x8a1050146f4303b7, 0xb40008be0300aa25, 0x2006622000281050, 0x267b5001be230002, 0x7102028010400053, 0x3016910301cba50, 0x2610302c8f4002, 0x6774003bc3400071, 0x704003ee010423a4, 0x5724001631040, 0x551010094223008, 0x60500531020033b, 0x2002662402c0b50], fw [0x25c35101a210103, 0x2fb5000c66210259, 0x71400a8101000a21, 0x200d8712018b6150, 0xee60301d3715003, 0x6313024674000457, 0x3023e2200051321, 0x3c6150044e2403, 0xbcb30000f1000037, 0x105004d30200c025, 0x1019d104019c1010, 0x122204019e340014, 0x6e40004c221019b1, 0x5019bb500161612, 0x3aa73400b510002, 0x95104008be40038a, 0xb5001c6b50001f30, 0x2018ca3001fcb300, 0x64105004fb5000a, 0x7e02044e6050356e, 0x40003410501d8f10, 0x128330003310500, 0x1521000cd60403b8, 0x7130073f4300b761, 0x300b922500002400, 0x31110002e2b01019, 0x6104017510100f57, 0x401cc204005b350], fw [0x1b4104012361200, 0xd8240011e3230044, 0x404007db50004510, 0x501a960301b01030, 0xa8b310143a30007, 0x3102016c63401a2a, 0x5000c5203018b714, 0x8bf430403f0200, 0xc36030281205025e, 0x3210222303006471, 0x30132a4000d8b010, 0x448610014aa4100a, 0x7f40003e402003f1, 0x1003e10400bd621, 0xc3703007110400, 0x1a610019db3002f6, 0xb40006c2400226b5, 0x28c60400cd7030, 0x11ae310081a50015, 0x2410146501005f7, 0x15003d10100ec403, 0x229b42015110000, 0x3f6320127332003f, 0x61501a910500a6b4, 0x2004610001a71040, 0x53b0201b4b1000b, 0xda5000c9204003c1, 0x103da32100ecf04], fw [0x37a100019b10300, 0xa0a03011af300093, 0x221014a73200e010, 0x41330014d7050, 0x1c410101b4a30001, 0x4e130088103026e1, 0x3acb500044f43, 0x20332100a0a5203, 0x1920401961020227, 0x26200841030422b5, 0x2a472403a56030, 0x7735001c0350028, 0x9b5000551020264a, 0x520444b500082103, 0x53105008110400, 0x24201236020002, 0xb3100d160301bb10, 0x4024b32001c66400, 0x267a52003ef21020, 0x27150080103018ab, 0x30042d205004b330, 0x12f703007d10302, 0xc1a10007b1020055, 0x62501cda40007910, 0x1018d10300dc2040, 0x49105026b221001, 0x8a01018b102018a1, 0x300b76020046105], fw [0x1d310202c410300, 0xceb3201d37050097, 0x1040436206042771, 0x42b605008e3400, 0x2666200161614028, 0x661000641010266b, 0x5002a620500f9204, 0x4022001a910300, 0x9110201a710100f6, 0x204018aa30014732, 0x50042230000eb030, 0x18c6210223b50006, 0x10100343400097b, 0x42005f1010411b40, 0x2c0102001b22101, 0xcd105014a1000068, 0x30303aa605028435, 0x10083203008d1050, 0x20b31301a2102003, 0xa5101f91010244b, 0x40000a3130060613, 0x5c10500ac72000, 0x5f61502717400009, 0x100037ab3001cda2, 0x1ca1050146f230, 0x1c710503e7b31015, 0xc1000004201019d1, 0x20219e02019c103], fw [0x79b4002d664100, 0xcb721032d1000074, 0x63200e6b32020920, 0x400a7f3101f6a310, 0xa61010078203001, 0x8621001aa4103db6, 0x400a31020161100, 0x71103000261000, 0x556200109240000a, 0x612041fa30025721, 0x20019b2103b42050, 0x175b40001b302003, 0x4b1001db35003e27, 0x410046704028b612, 0x25e22000a010303, 0x4a330006c10501f1, 0xa32005272000bc20, 0x3009834004227500, 0x16722101b4102012, 0xc7400046b300266a, 0x3002f46030019220, 0x3ae30200b0a0302, 0x98604003f7040169, 0x20401b0101000333, 0x20280a51011a4020, 0x2321018d614041, 0x1100009c101018b6, 0x34018a62401f1630], fw [0xda4000ece2000, 0x73f31000271003b8, 0x7030119230010d61, 0x300f560300b71040, 0x1ce10301cd10301f, 0x1103008210500811, 0x504107140217204, 0x2bd7300030b4203, 0x5650001cda500053, 0xa5101ed10402e265, 0x8010500b41030, 0x1ef360014ca03007, 0xd10501ca104007b1, 0x5009770301c7103, 0x2d242029520402, 0xbb710002c2300244, 0xb51017c100015c70, 0x4032fb30002a2200, 0xb833100b010300b, 0xd720000960502393, 0x20001ab100373221, 0x18a410026a5101, 0xa9605002924000aa, 0x25000734030295a5, 0x10074103001d3310, 0x73104019c624001, 0x1303019b62402272, 0x20034fb40003f100], fw [0x26160500ce10400, 0x915010049b500091, 0x104014ca0101fc10, 0x10080a0400fcb500, 0x8d60303a8a5000c, 0xd1040142b5003421, 0x200cb10403b2100, 0x26d75001fca5003, 0xcea4000c534100dd, 0xa23018c62301be35, 0x12cb500146e410, 0x8d102032ea5000d, 0xca04013f72001c23, 0x32034d100003a324, 0x1b962401fb10100, 0xff30100097020039, 0x3130032a400044e1, 0x3011d24001d31040, 0x7da50008920200c, 0x610401f910500363, 0x201832030019a50, 0x37f34000cdb5002, 0x61a050044f01017a, 0xb40010eb3002fb36, 0x3ee3100bd1040, 0x40a330011b234000, 0x8302008810500292, 0x2003f7a5102d8321], fw [0xbda4001bf30401, 0x96b0100a0104012c, 0x7300008331045a10, 0x298603008e3300, 0xdc104006523003a, 0x5605013f71001a8e, 0x1026eb500046b31, 0x38f740023122101, 0x2f10202e32060304, 0x621013fa30012361, 0x3026c22101222520, 0x3d0a50013322501e, 0xba0500d8103001c3, 0x210042334018ca21, 0x2a82200082a5002, 0x64721009c10300ec, 0xe0101464030444a3, 0x31560300991020, 0x9710500a0b52036, 0x9330020210500ecf, 0x24032e71402e5b41, 0x91e41013022500, 0xd51030234260012a, 0x25200d4101001450, 0x1bf23001cd6100, 0xe1e3000d110102f, 0x610400d010300921, 0x30196b410345100], fw [0x2321000ee10201, 0xf910202467310263, 0x10000ec10301eb10, 0xb01020229a210, 0x34860301c8230042, 0x3b5000ab302027b6, 0x3038fb300056a51, 0x28ca05000a61304, 0x1060502c8f100029, 0x32001f97140132b3, 0xe6101035b1000, 0x1222230101330021, 0x950001fde1001f11, 0x100e51040442330, 0xecf03030b64004, 0x1f752003ef400368, 0x20401a9a12005122, 0x19ab5001f11040, 0xa74030084b30020, 0xf10500a810500a71, 0x400a6105010d705, 0x53b420108b5000, 0x48a5100a310301b0, 0x50103051040002b2, 0x10266a500026b320, 0x1b46140109321002, 0x20500f021201fcb, 0x2100dd1030073f40], fw [0x2bdb40015226300, 0x1e604010610400cd, 0x62301d8f3003bbe3, 0x113610146e430, 0x37b50010410201a, 0xb314014920301502, 0x35020ca0500da620, 0x267140027a4000, 0x73e2100c61050202, 0x10400d8a4001b471, 0x9962001b3e300, 0xfd104016eb21012, 0x9b31022110400fc1, 0x30305a4000bd102, 0x14e01028c60500, 0x83510030b5201de, 0x624012db50017574, 0xb710500a23230, 0x16a2140410100008, 0xd7030219103006ca, 0x40018b632010d602, 0xb510500dd71500, 0xa7f320053b31004f, 0xb4001b4a5100b410, 0x5023e34001c77050, 0x3e7b400316650003, 0x622101a77210053a, 0x2038f3500091f01], fw [0xd1105006ca50, 0xd0105010b10200, 0xce10502c5204020c, 0x10301a9100003210, 0x101360011af430, 0x17e73001f6a50043, 0xe6040223b4000c73, 0x210108103024b220]]
def PTl7 : List ℕ := [fw [0x23a50001a34000, 0x1b2100131040009, 0xe420008404000810, 0x50011f43000e4020, 0x10f13000fe12001, 0x4e1000111010006a, 0x40000be140012103, 0x10612000fa3000, 0x5e31000d4030004, 0x6030008e24000c40, 0x40009100000ee400, 0xa1040004e13000, 0x7f420003e20000de, 0x52000ff530023f50, 0xaf040018b5000, 0xce13000ae040010, 0xf1400091010015e3, 0x1010200074040, 0x71050009e50001, 0xd3400018a3000111, 0x30006f41000af21, 0xee10000ee3100, 0x2e21000b4040013, 0x4000008103001e60, 0x5000f502001be400, 0x7e040009f52002, 0xf04000640400061, 0x2000be13000de42], fw [0xcf250013f5300, 0x11a300010e200012, 0x7020016f050000e4, 0x10010e420008e310, 0xdf100023e40000, 0xb104000eb1000235, 0x56040017f03, 0xda100011f5000, 0x12f410015f01001d, 0x5000011501000000, 0x10f530013f540, 0xbe030001500001, 0x6605000bf250004e, 0x3000af130020b50, 0x13102000f40300, 0x17e5000106130007, 0xe320009f230012f4, 0x3000af10000fe420, 0xa1020001100001, 0x1f420012102000a6, 0x130018e40000de53, 0x6b30001650000, 0x105020009f40000c, 0xe140009f20000ee2, 0x9105001af300, 0x166040011a40001, 0x72500006e310008f, 0x41000ae510009e03], fw [0x12e320001f4100, 0x1e100000ff51000b, 0xf5300014030005e0, 0x4000ce15001ab400, 0x13f030014f32000, 0x47230017f04000ff, 0x100006f300000f40, 0x12e30000aa5000, 0xb405000b1020010, 0x4030018f02000b62, 0x1000ef30000e1020, 0xf21000ff20000, 0x9a4000196030012f, 0x5100004000001753, 0x10e120020e0300, 0x1bf50000b7040011, 0xe31000be15000d10, 0x3000ae43000fb410, 0x13502000be05001, 0xe500016f04000c1, 0x40014101001df03, 0x14000009e1300, 0xef430006e400000, 0x730000de30001250, 0x200107100011f520, 0xfe43000fe40000, 0xdb20000df140015f, 0x30000fb400015f20], fw [0xdf50001ff2000, 0x2e410010b200011, 0xe42000cf050004f5, 0x30013e520014f420, 0x3f50000ef31001, 0x2500000ae03000ce, 0x4001be50000b500, 0x15e010012b4000, 0x440000063500003, 0xf320000403000340, 0x1e230016f240, 0x207040005704001, 0x2e42000df42000e4, 0x3000e1040015f31, 0xab21000cf5300, 0x5a210002f410010, 0xe13000f103000950, 0x14501000d4040, 0xd1010000e40000, 0x2f320013e42000c4, 0x5000fb300002401, 0xc102001061400, 0x21f3000114020021, 0xe4000164000001f2, 0x3000de400010e300, 0x15f320024500001, 0x8f40001fe400011e, 0x41000de540018f30], fw [0x231000004e0500, 0x1e240017f510001, 0x7210018400000640, 0x144020001e410, 0x16e130002400001, 0x2f5000054050018a, 0x310011f530005f04, 0x176210000e4200, 0x14e31000ee210023, 0xf400018e02000ef2, 0x13e530010f400, 0x101030004404000, 0x3404001ab500001f, 0x530000e210012e02, 0x16f54000de3200, 0x17503000ff120005, 0xe210002100000ce4, 0x30015f410012e410, 0xcf04000fe50000, 0x4e530010f540003e, 0x50000f5000000f30, 0xf105000f61200, 0x9b500010f100004, 0x6050017400001650, 0x30018a5000134030, 0x10b500005400001, 0x54000001405000a7, 0x3000be43000fe41], fw [0x11f310011a2100, 0x6e430015e310016, 0x6210014f10001740, 0x10011403001ef050, 0x111050001613001, 0x31030005e240017e, 0x2300194000006f51, 0xae50001fe3000, 0x4604000c7030018, 0xe310004e52000fb5, 0x5e430001f030, 0x10f420003e53001, 0x1e43000b60400121, 0x10006b500007400, 0x164040004e2100, 0x9e400014e320014, 0xe300003e320013f0, 0x40019f0300154010, 0x104040010105001, 0x6e23000fe320018f, 0x5200196040005f51, 0x17030018a4100, 0x2e4300241000017, 0xe4300067500012f5, 0x300064050004f430, 0x52040003f40001, 0xe140002e320023a, 0x400012f100011102], fw [0x18e420008e4300, 0x16f51001ae410010, 0x61000015020015f4, 0x20009f500001e250, 0xbf04000af03000, 0x250000182400013f, 0x42001bf400000103, 0x19401002050000, 0xde100018b010004, 0xe0400084000008b5, 0x2001410200061000, 0x19e530013404000, 0x5040012f320006b, 0x400017e210007e54, 0xe430010e3200, 0x21e10000db40000d, 0xa5000171000010f3, 0x19f04000fe300, 0x24740001a400000, 0x1f2500115000007e, 0x4300124030012105, 0x184020013e5400, 0xfb5100081000005, 0xa04000c1000006e2, 0x40017e040018e410, 0x1aa40000f710001, 0x6e240012e430019e, 0x430007f020000f43], fw [0x6e25001540200, 0x1510400025030012, 0xb300007f50000510, 0x5000ff400016e210, 0x1ab30001c400001, 0x8f5300015040015e, 0x3200041040012b41, 0x13e32001ae4300, 0x310400055020008, 0x704001d703000f71, 0x20018f01001b4030, 0x5e250006f25000, 0xfe10000ce050016e, 0x3000a4000004505, 0x35050014e4000, 0x4e54001b4000012, 0xe1200005020003e5, 0x400141040009e520, 0x19e510017f54000, 0x1724000ab5000161, 0x40023f030009400, 0x15101000fa4100, 0x25040005f250012, 0xa500001105001a40, 0x30008e540008a520, 0x1d1000006f50001, 0xa400004f54000df, 0x200003f540011e21], fw [0x1bf54000850500, 0x1d400001ab21000e, 0xf400006504000150, 0x5000af2500184030, 0x8e52000ba21000, 0xff3000181050019e, 0x5001ef04001a103, 0x1b41001de0300, 0xef100004a520009, 0xf540010e100021f2, 0x17f430017e030, 0x1fe200004621000, 0x85000018a400018e, 0x4300005030012b51, 0x1bb500014e2100, 0x1af5200055040011, 0xe400017404002434, 0x171050008f520, 0x75050001f50001, 0xce4000045020007e, 0x5000035030016f13, 0x61050024f4000, 0x17e240002f03001b, 0xe230018b310019f2, 0x4000650000181020, 0x65020016401001, 0x6105001be300001b, 0x500006f400024f30], fw [0x1df500018e2100, 0x4f130003f200015, 0xf40001be24000a72, 0x10012f02001af210, 0x15010008504001, 0xdf54000be0400004, 0x40002e020012a40, 0x15e200006a5000, 0xda2000055050024, 0xf500012e10001af2, 0x1a105000fa200, 0xa100000a105001, 0x4e200002f210011a, 0x5000087030017e13, 0x501000450400, 0x19f43001ae300003, 0x504001df40000910, 0x4001610000195000, 0xa502001b103001, 0xae420011e30001bf, 0x30000ae250001f13, 0x19404001b50000, 0xd71300056030009, 0x50500075040017a5, 0x9e54001cf530, 0x86030016e43000, 0x81020018f310018a, 0x210019e540000f10], fw [0x16a21001e10400, 0x5100001d404001d, 0x1050001104000c50, 0x7f3200054020, 0x18f500012710000, 0xb5020010f50001ae, 0x310016e04000f610, 0xbe21000440500, 0x3405001de240010, 0xf200018e30001e40, 0x550300001020, 0x47040006f31001, 0xff40001cf3200045, 0x100035020007500, 0x19e13000970300, 0xcf03001bf410005, 0xe03001c403000240, 0x40018b40001c1050, 0x24b400018b30000, 0xb400001fe01000a5, 0x100047030020100, 0xb705001b40400, 0x1b1050002f020012, 0xa41000af500024b3, 0x5f3100095020, 0x25020006505001, 0xa5000001f20001ce, 0x430008f040018702], fw [0x8f03001ef1300, 0xee300008503001a, 0xe500024e40000db3, 0xaf430021e200, 0x18602001fe32000, 0x87240024b50001e4, 0x1000d7140002101, 0x9f13000510400, 0xf31000b505000d, 0x71000074050001f5, 0x40008e0300041020, 0x3103000d105002, 0x4e500004f0400011, 0x3001ee510005705, 0xa505000c10100, 0x8f31001ce020012, 0xf40001de50000750, 0x3001ee03000d4000, 0x18a010009504000, 0x6f20001be310000f, 0x32000c5020004a21, 0xdf40002473000, 0xde50000ff500000, 0x1000006e50000c40, 0x21030004f030, 0x16e05001df43001, 0x7650000650300085, 0x2000b1010014f30], fw [0xf400000350000, 0x81040022400001e, 0xe0400214030010a2, 0x1ee430000e200, 0x20f130001f21000, 0xb5010006f540005f, 0x5300017230011621, 0x21e30001bb4000, 0x1d74000061010012, 0xa3000025010020f1, 0x20105000af200, 0x4f410003f42000, 0x5f050000f410020f, 0x30009405000a500, 0x71040017f5000, 0x1503000a5040020, 0x400000e5030005f5, 0x4001ff210017a210, 0x51010008723000, 0x95010018e010004f, 0x420005703001a740, 0x3f43000840500, 0xd50400041000004, 0x103001f402000610, 0x4001f10400005000, 0xc5050014f20000, 0x2f40001de1300055, 0x1f510005605], fw [0x1ba30000ef2100, 0x9f420023e030005, 0x6210008621000750, 0x20005e410001e030, 0x91030010a30002, 0x4e300008f500001f, 0x100017604000df32, 0x4e230010e4000, 0xb5040003e300020, 0xe43000cf430001e5, 0x30008f2400016030, 0x5f230006501000, 0x81010000401000e4, 0x7f030021f40, 0x4f51000a10100, 0x19e030003f520002, 0xe310000e300015e4, 0x1ee05000d5050, 0x243300023400000, 0x91020019f050005f, 0x3000c501000bf43, 0x10a50001261200, 0x47050006f530005, 0x5010001e430022f0, 0x20021f310007f040, 0x45000002f42000, 0x9f030005e05001a7, 0x2100045030007102], fw [0x244000004e4100, 0x1de40000da300005, 0x2030003e42000640, 0x30002e03000b6030, 0xf42000a503000, 0x8f530006e510008a, 0x21000b105000db10, 0x12e50000950300, 0xe40400086230007, 0xe42001db400008a5, 0xfb20000ff320, 0x54030012b50000, 0xaf54000d50000085, 0x1000e5020004401, 0xcf200005e5100, 0x1e5100034020008, 0x604000de20000bf0, 0x50014f400009f410, 0x7f53000ce03000, 0x6e410004e430003e, 0x40000d5030018e50, 0x12602000c50400, 0x23e31000f5040000, 0xe31000fa400004f0, 0x5000af5100024020, 0x8f23000a103000, 0x6f23001af400022e, 0x320021e21000b402], fw [0x402000010400, 0x9e430005f24000d, 0xf540019e04000960, 0x30007e0300207030, 0xcf15000d102000, 0x8403000bf14000da, 0x400004f520002102, 0x3f53000c10300, 0xe320010f32000b, 0x6050008e21000bf0, 0x3000ae13001e6030, 0x23e500020f50001, 0x96050006e53001ff, 0x100011010012f30, 0x16603001af5000, 0xe1030009e230002, 0xf430001e40000bf1, 0x50012610000b1030, 0x4b42000af24000, 0xf405000740300104, 0xd1040010b40, 0x101001bb3000, 0xc1050001f24001b, 0x1000008e410002e4, 0x9f51000a7040, 0x5e53000fe20000, 0x7e02001db500001a, 0x40000f5030006e30], fw [0x20e500002f3100, 0x1e50000ff41000d, 0x5020009e410008e0, 0x400061030011e500, 0x11f400007f54000, 0xf1020004e42000c5, 0x30020e040011502, 0xbf240003e4300, 0x1ef030002403000d, 0xb50000c705000210, 0x4000df3000111000, 0x1f430010713000, 0x1f40001a1000001a, 0x5000104050008e23, 0x21f100006f2400, 0xdf5300014040001, 0x1020008624000510, 0x3000a404000cf140, 0x1625000b503000, 0xf20001050300175, 0x176030001b40, 0x11400000410100, 0xd6100009f100003, 0x102000ae53001910, 0x1e50000107140, 0xf101000fa50000, 0x9b4000156300001e, 0x540005a03000e101], fw [0xce530001e13001, 0x2405000ef420011f, 0x300012e400005f41, 0x101040008f5400, 0x6e54000df13000f, 0xf43001e6040004f2, 0x300124000003f300, 0xe10001ff30000, 0xcf24000540400051, 0x20010b30001ae40, 0x7103000c70400, 0x16f03000be530008, 0xe500018640000440, 0x20004105000e5010, 0x34030003105000, 0xb1000011405000ae, 0x5400236030005e54]]
def PTl8 : List ℕ := [fw [0xe100000f2000004, 0x200001040000e32, 0x1010000f4200, 0xe3100004010000, 0xe300000e200000f4, 0x100005000000f310, 0xf320000100000, 0x102000040400005, 0x10000f100000503, 0x502000010300, 0x5040000e430000, 0xf430000e420000e2, 0x10000f3000004030, 0xe400000f40000, 0xf21000040000007, 0x300000e410000000]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 256 (Sgen 256 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
theorem z_4 : span (Z 4) 0 0 = true := rfl
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
theorem h_5_336_12 : span (Z 5) 12 336 = true := by decide +kernel
theorem h_5_348_12 : span (Z 5) 12 348 = true := by decide +kernel
theorem h_5_360_12 : span (Z 5) 12 360 = true := by decide +kernel
theorem h_5_372_12 : span (Z 5) 12 372 = true := by decide +kernel
theorem h_5_384_12 : span (Z 5) 12 384 = true := by decide +kernel
theorem h_5_396_12 : span (Z 5) 12 396 = true := by decide +kernel
theorem h_5_408_12 : span (Z 5) 12 408 = true := by decide +kernel
theorem h_5_420_12 : span (Z 5) 12 420 = true := by decide +kernel
theorem h_5_432_12 : span (Z 5) 12 432 = true := by decide +kernel
theorem h_5_444_12 : span (Z 5) 12 444 = true := by decide +kernel
theorem h_5_456_12 : span (Z 5) 12 456 = true := by decide +kernel
theorem h_5_468_12 : span (Z 5) 12 468 = true := by decide +kernel
theorem h_5_480_12 : span (Z 5) 12 480 = true := by decide +kernel
theorem h_5_492_12 : span (Z 5) 12 492 = true := by decide +kernel
theorem h_5_504_12 : span (Z 5) 12 504 = true := by decide +kernel
theorem h_5_516_12 : span (Z 5) 12 516 = true := by decide +kernel
theorem h_5_528_12 : span (Z 5) 12 528 = true := by decide +kernel
theorem h_5_540_12 : span (Z 5) 12 540 = true := by decide +kernel
theorem h_5_552_12 : span (Z 5) 12 552 = true := by decide +kernel
theorem h_5_564_12 : span (Z 5) 12 564 = true := by decide +kernel
theorem h_5_576_12 : span (Z 5) 12 576 = true := by decide +kernel
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
theorem h_5_828_12 : span (Z 5) 12 828 = true := by decide +kernel
theorem h_5_840_12 : span (Z 5) 12 840 = true := by decide +kernel
theorem h_5_852_12 : span (Z 5) 12 852 = true := by decide +kernel
theorem h_5_864_12 : span (Z 5) 12 864 = true := by decide +kernel
theorem h_5_876_12 : span (Z 5) 12 876 = true := by decide +kernel
theorem h_5_888_12 : span (Z 5) 12 888 = true := by decide +kernel
theorem h_5_900_12 : span (Z 5) 12 900 = true := by decide +kernel
theorem h_5_912_12 : span (Z 5) 12 912 = true := by decide +kernel
theorem h_5_924_12 : span (Z 5) 12 924 = true := by decide +kernel
theorem h_5_936_12 : span (Z 5) 12 936 = true := by decide +kernel
theorem h_5_948_12 : span (Z 5) 12 948 = true := by decide +kernel
theorem h_5_960_12 : span (Z 5) 12 960 = true := by decide +kernel
theorem h_5_972_12 : span (Z 5) 12 972 = true := by decide +kernel
theorem h_5_984_12 : span (Z 5) 12 984 = true := by decide +kernel
theorem h_5_996_12 : span (Z 5) 12 996 = true := by decide +kernel
theorem h_5_1008_12 : span (Z 5) 12 1008 = true := by decide +kernel
theorem h_5_1020_12 : span (Z 5) 12 1020 = true := by decide +kernel
theorem h_5_1032_12 : span (Z 5) 12 1032 = true := by decide +kernel
theorem h_5_1044_12 : span (Z 5) 12 1044 = true := by decide +kernel
theorem h_5_1056_12 : span (Z 5) 12 1056 = true := by decide +kernel
theorem h_5_1068_12 : span (Z 5) 12 1068 = true := by decide +kernel
theorem h_5_1080_12 : span (Z 5) 12 1080 = true := by decide +kernel
theorem h_5_1092_12 : span (Z 5) 12 1092 = true := by decide +kernel
theorem h_5_1104_12 : span (Z 5) 12 1104 = true := by decide +kernel
theorem h_5_1116_12 : span (Z 5) 12 1116 = true := by decide +kernel
theorem h_5_1128_12 : span (Z 5) 12 1128 = true := by decide +kernel
theorem h_5_1140_12 : span (Z 5) 12 1140 = true := by decide +kernel
theorem h_5_1152_12 : span (Z 5) 12 1152 = true := by decide +kernel
theorem h_5_1164_12 : span (Z 5) 12 1164 = true := by decide +kernel
theorem h_5_1176_12 : span (Z 5) 12 1176 = true := by decide +kernel
theorem h_5_1188_12 : span (Z 5) 12 1188 = true := by decide +kernel
theorem h_5_1200_12 : span (Z 5) 12 1200 = true := by decide +kernel
theorem h_5_1212_12 : span (Z 5) 12 1212 = true := by decide +kernel
theorem h_5_1224_12 : span (Z 5) 12 1224 = true := by decide +kernel
theorem h_5_1236_12 : span (Z 5) 12 1236 = true := by decide +kernel
theorem h_5_1248_12 : span (Z 5) 12 1248 = true := by decide +kernel
theorem h_5_1260_12 : span (Z 5) 12 1260 = true := by decide +kernel
theorem h_5_1272_12 : span (Z 5) 12 1272 = true := by decide +kernel
theorem h_5_1284_1 : span (Z 5) 1 1284 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_336_24 : span (Z 5) 24 336 = true := @span_join (Z 5) 12 336 12 h_5_336_12 h_5_348_12
theorem j_5_360_24 : span (Z 5) 24 360 = true := @span_join (Z 5) 12 360 12 h_5_360_12 h_5_372_12
theorem j_5_384_24 : span (Z 5) 24 384 = true := @span_join (Z 5) 12 384 12 h_5_384_12 h_5_396_12
theorem j_5_408_24 : span (Z 5) 24 408 = true := @span_join (Z 5) 12 408 12 h_5_408_12 h_5_420_12
theorem j_5_432_24 : span (Z 5) 24 432 = true := @span_join (Z 5) 12 432 12 h_5_432_12 h_5_444_12
theorem j_5_456_24 : span (Z 5) 24 456 = true := @span_join (Z 5) 12 456 12 h_5_456_12 h_5_468_12
theorem j_5_480_24 : span (Z 5) 24 480 = true := @span_join (Z 5) 12 480 12 h_5_480_12 h_5_492_12
theorem j_5_504_24 : span (Z 5) 24 504 = true := @span_join (Z 5) 12 504 12 h_5_504_12 h_5_516_12
theorem j_5_528_24 : span (Z 5) 24 528 = true := @span_join (Z 5) 12 528 12 h_5_528_12 h_5_540_12
theorem j_5_552_24 : span (Z 5) 24 552 = true := @span_join (Z 5) 12 552 12 h_5_552_12 h_5_564_12
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_24 : span (Z 5) 24 816 = true := @span_join (Z 5) 12 816 12 h_5_816_12 h_5_828_12
theorem j_5_840_24 : span (Z 5) 24 840 = true := @span_join (Z 5) 12 840 12 h_5_840_12 h_5_852_12
theorem j_5_864_24 : span (Z 5) 24 864 = true := @span_join (Z 5) 12 864 12 h_5_864_12 h_5_876_12
theorem j_5_888_24 : span (Z 5) 24 888 = true := @span_join (Z 5) 12 888 12 h_5_888_12 h_5_900_12
theorem j_5_912_24 : span (Z 5) 24 912 = true := @span_join (Z 5) 12 912 12 h_5_912_12 h_5_924_12
theorem j_5_936_24 : span (Z 5) 24 936 = true := @span_join (Z 5) 12 936 12 h_5_936_12 h_5_948_12
theorem j_5_960_24 : span (Z 5) 24 960 = true := @span_join (Z 5) 12 960 12 h_5_960_12 h_5_972_12
theorem j_5_984_24 : span (Z 5) 24 984 = true := @span_join (Z 5) 12 984 12 h_5_984_12 h_5_996_12
theorem j_5_1008_24 : span (Z 5) 24 1008 = true := @span_join (Z 5) 12 1008 12 h_5_1008_12 h_5_1020_12
theorem j_5_1032_24 : span (Z 5) 24 1032 = true := @span_join (Z 5) 12 1032 12 h_5_1032_12 h_5_1044_12
theorem j_5_1056_24 : span (Z 5) 24 1056 = true := @span_join (Z 5) 12 1056 12 h_5_1056_12 h_5_1068_12
theorem j_5_1080_24 : span (Z 5) 24 1080 = true := @span_join (Z 5) 12 1080 12 h_5_1080_12 h_5_1092_12
theorem j_5_1104_24 : span (Z 5) 24 1104 = true := @span_join (Z 5) 12 1104 12 h_5_1104_12 h_5_1116_12
theorem j_5_1128_24 : span (Z 5) 24 1128 = true := @span_join (Z 5) 12 1128 12 h_5_1128_12 h_5_1140_12
theorem j_5_1152_24 : span (Z 5) 24 1152 = true := @span_join (Z 5) 12 1152 12 h_5_1152_12 h_5_1164_12
theorem j_5_1176_24 : span (Z 5) 24 1176 = true := @span_join (Z 5) 12 1176 12 h_5_1176_12 h_5_1188_12
theorem j_5_1200_24 : span (Z 5) 24 1200 = true := @span_join (Z 5) 12 1200 12 h_5_1200_12 h_5_1212_12
theorem j_5_1224_24 : span (Z 5) 24 1224 = true := @span_join (Z 5) 12 1224 12 h_5_1224_12 h_5_1236_12
theorem j_5_1248_24 : span (Z 5) 24 1248 = true := @span_join (Z 5) 12 1248 12 h_5_1248_12 h_5_1260_12
theorem j_5_1272_13 : span (Z 5) 13 1272 = true := @span_join (Z 5) 12 1272 1 h_5_1272_12 h_5_1284_1
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_432_48 : span (Z 5) 48 432 = true := @span_join (Z 5) 24 432 24 j_5_432_24 j_5_456_24
theorem j_5_480_48 : span (Z 5) 48 480 = true := @span_join (Z 5) 24 480 24 j_5_480_24 j_5_504_24
theorem j_5_528_48 : span (Z 5) 48 528 = true := @span_join (Z 5) 24 528 24 j_5_528_24 j_5_552_24
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_816_48 : span (Z 5) 48 816 = true := @span_join (Z 5) 24 816 24 j_5_816_24 j_5_840_24
theorem j_5_864_48 : span (Z 5) 48 864 = true := @span_join (Z 5) 24 864 24 j_5_864_24 j_5_888_24
theorem j_5_912_48 : span (Z 5) 48 912 = true := @span_join (Z 5) 24 912 24 j_5_912_24 j_5_936_24
theorem j_5_960_48 : span (Z 5) 48 960 = true := @span_join (Z 5) 24 960 24 j_5_960_24 j_5_984_24
theorem j_5_1008_48 : span (Z 5) 48 1008 = true := @span_join (Z 5) 24 1008 24 j_5_1008_24 j_5_1032_24
theorem j_5_1056_48 : span (Z 5) 48 1056 = true := @span_join (Z 5) 24 1056 24 j_5_1056_24 j_5_1080_24
theorem j_5_1104_48 : span (Z 5) 48 1104 = true := @span_join (Z 5) 24 1104 24 j_5_1104_24 j_5_1128_24
theorem j_5_1152_48 : span (Z 5) 48 1152 = true := @span_join (Z 5) 24 1152 24 j_5_1152_24 j_5_1176_24
theorem j_5_1200_48 : span (Z 5) 48 1200 = true := @span_join (Z 5) 24 1200 24 j_5_1200_24 j_5_1224_24
theorem j_5_1248_37 : span (Z 5) 37 1248 = true := @span_join (Z 5) 24 1248 13 j_5_1248_24 j_5_1272_13
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_96 : span (Z 5) 96 768 = true := @span_join (Z 5) 48 768 48 j_5_768_48 j_5_816_48
theorem j_5_864_96 : span (Z 5) 96 864 = true := @span_join (Z 5) 48 864 48 j_5_864_48 j_5_912_48
theorem j_5_960_96 : span (Z 5) 96 960 = true := @span_join (Z 5) 48 960 48 j_5_960_48 j_5_1008_48
theorem j_5_1056_96 : span (Z 5) 96 1056 = true := @span_join (Z 5) 48 1056 48 j_5_1056_48 j_5_1104_48
theorem j_5_1152_96 : span (Z 5) 96 1152 = true := @span_join (Z 5) 48 1152 48 j_5_1152_48 j_5_1200_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_1152_133 : span (Z 5) 133 1152 = true := @span_join (Z 5) 96 1152 37 j_5_1152_96 j_5_1248_37
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_517 : span (Z 5) 517 768 = true := @span_join (Z 5) 384 768 133 j_5_768_384 j_5_1152_133
theorem j_5_0_1285 : span (Z 5) 1285 0 = true := @span_join (Z 5) 768 0 517 j_5_0_768 j_5_768_517
theorem z_5 : span (Z 5) 1285 0 = true := j_5_0_1285
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
theorem h_6_36_12 : span (Z 6) 12 36 = true := by decide +kernel
theorem h_6_48_12 : span (Z 6) 12 48 = true := by decide +kernel
theorem h_6_60_12 : span (Z 6) 12 60 = true := by decide +kernel
theorem h_6_72_12 : span (Z 6) 12 72 = true := by decide +kernel
theorem h_6_84_12 : span (Z 6) 12 84 = true := by decide +kernel
theorem h_6_96_12 : span (Z 6) 12 96 = true := by decide +kernel
theorem h_6_108_12 : span (Z 6) 12 108 = true := by decide +kernel
theorem h_6_120_12 : span (Z 6) 12 120 = true := by decide +kernel
theorem h_6_132_12 : span (Z 6) 12 132 = true := by decide +kernel
theorem h_6_144_12 : span (Z 6) 12 144 = true := by decide +kernel
theorem h_6_156_12 : span (Z 6) 12 156 = true := by decide +kernel
theorem h_6_168_12 : span (Z 6) 12 168 = true := by decide +kernel
theorem h_6_180_12 : span (Z 6) 12 180 = true := by decide +kernel
theorem h_6_192_12 : span (Z 6) 12 192 = true := by decide +kernel
theorem h_6_204_12 : span (Z 6) 12 204 = true := by decide +kernel
theorem h_6_216_12 : span (Z 6) 12 216 = true := by decide +kernel
theorem h_6_228_12 : span (Z 6) 12 228 = true := by decide +kernel
theorem h_6_240_12 : span (Z 6) 12 240 = true := by decide +kernel
theorem h_6_252_12 : span (Z 6) 12 252 = true := by decide +kernel
theorem h_6_264_12 : span (Z 6) 12 264 = true := by decide +kernel
theorem h_6_276_12 : span (Z 6) 12 276 = true := by decide +kernel
theorem h_6_288_12 : span (Z 6) 12 288 = true := by decide +kernel
theorem h_6_300_12 : span (Z 6) 12 300 = true := by decide +kernel
theorem h_6_312_12 : span (Z 6) 12 312 = true := by decide +kernel
theorem h_6_324_12 : span (Z 6) 12 324 = true := by decide +kernel
theorem h_6_336_12 : span (Z 6) 12 336 = true := by decide +kernel
theorem h_6_348_12 : span (Z 6) 12 348 = true := by decide +kernel
theorem h_6_360_12 : span (Z 6) 12 360 = true := by decide +kernel
theorem h_6_372_12 : span (Z 6) 12 372 = true := by decide +kernel
theorem h_6_384_12 : span (Z 6) 12 384 = true := by decide +kernel
theorem h_6_396_12 : span (Z 6) 12 396 = true := by decide +kernel
theorem h_6_408_12 : span (Z 6) 12 408 = true := by decide +kernel
theorem h_6_420_12 : span (Z 6) 12 420 = true := by decide +kernel
theorem h_6_432_12 : span (Z 6) 12 432 = true := by decide +kernel
theorem h_6_444_12 : span (Z 6) 12 444 = true := by decide +kernel
theorem h_6_456_12 : span (Z 6) 12 456 = true := by decide +kernel
theorem h_6_468_12 : span (Z 6) 12 468 = true := by decide +kernel
theorem h_6_480_12 : span (Z 6) 12 480 = true := by decide +kernel
theorem h_6_492_12 : span (Z 6) 12 492 = true := by decide +kernel
theorem h_6_504_12 : span (Z 6) 12 504 = true := by decide +kernel
theorem h_6_516_12 : span (Z 6) 12 516 = true := by decide +kernel
theorem h_6_528_12 : span (Z 6) 12 528 = true := by decide +kernel
theorem h_6_540_12 : span (Z 6) 12 540 = true := by decide +kernel
theorem h_6_552_12 : span (Z 6) 12 552 = true := by decide +kernel
theorem h_6_564_12 : span (Z 6) 12 564 = true := by decide +kernel
theorem h_6_576_12 : span (Z 6) 12 576 = true := by decide +kernel
theorem h_6_588_12 : span (Z 6) 12 588 = true := by decide +kernel
theorem h_6_600_12 : span (Z 6) 12 600 = true := by decide +kernel
theorem h_6_612_12 : span (Z 6) 12 612 = true := by decide +kernel
theorem h_6_624_12 : span (Z 6) 12 624 = true := by decide +kernel
theorem h_6_636_12 : span (Z 6) 12 636 = true := by decide +kernel
theorem h_6_648_12 : span (Z 6) 12 648 = true := by decide +kernel
theorem h_6_660_12 : span (Z 6) 12 660 = true := by decide +kernel
theorem h_6_672_12 : span (Z 6) 12 672 = true := by decide +kernel
theorem h_6_684_12 : span (Z 6) 12 684 = true := by decide +kernel
theorem h_6_696_12 : span (Z 6) 12 696 = true := by decide +kernel
theorem h_6_708_12 : span (Z 6) 12 708 = true := by decide +kernel
theorem h_6_720_12 : span (Z 6) 12 720 = true := by decide +kernel
theorem h_6_732_12 : span (Z 6) 12 732 = true := by decide +kernel
theorem h_6_744_12 : span (Z 6) 12 744 = true := by decide +kernel
theorem h_6_756_12 : span (Z 6) 12 756 = true := by decide +kernel
theorem h_6_768_12 : span (Z 6) 12 768 = true := by decide +kernel
theorem h_6_780_12 : span (Z 6) 12 780 = true := by decide +kernel
theorem h_6_792_12 : span (Z 6) 12 792 = true := by decide +kernel
theorem h_6_804_12 : span (Z 6) 12 804 = true := by decide +kernel
theorem h_6_816_12 : span (Z 6) 12 816 = true := by decide +kernel
theorem h_6_828_12 : span (Z 6) 12 828 = true := by decide +kernel
theorem h_6_840_12 : span (Z 6) 12 840 = true := by decide +kernel
theorem h_6_852_12 : span (Z 6) 12 852 = true := by decide +kernel
theorem h_6_864_12 : span (Z 6) 12 864 = true := by decide +kernel
theorem h_6_876_12 : span (Z 6) 12 876 = true := by decide +kernel
theorem h_6_888_12 : span (Z 6) 12 888 = true := by decide +kernel
theorem h_6_900_12 : span (Z 6) 12 900 = true := by decide +kernel
theorem h_6_912_12 : span (Z 6) 12 912 = true := by decide +kernel
theorem h_6_924_12 : span (Z 6) 12 924 = true := by decide +kernel
theorem h_6_936_12 : span (Z 6) 12 936 = true := by decide +kernel
theorem h_6_948_12 : span (Z 6) 12 948 = true := by decide +kernel
theorem h_6_960_12 : span (Z 6) 12 960 = true := by decide +kernel
theorem h_6_972_12 : span (Z 6) 12 972 = true := by decide +kernel
theorem h_6_984_12 : span (Z 6) 12 984 = true := by decide +kernel
theorem h_6_996_12 : span (Z 6) 12 996 = true := by decide +kernel
theorem h_6_1008_12 : span (Z 6) 12 1008 = true := by decide +kernel
theorem h_6_1020_12 : span (Z 6) 12 1020 = true := by decide +kernel
theorem h_6_1032_12 : span (Z 6) 12 1032 = true := by decide +kernel
theorem h_6_1044_12 : span (Z 6) 12 1044 = true := by decide +kernel
theorem h_6_1056_12 : span (Z 6) 12 1056 = true := by decide +kernel
theorem h_6_1068_12 : span (Z 6) 12 1068 = true := by decide +kernel
theorem h_6_1080_12 : span (Z 6) 12 1080 = true := by decide +kernel
theorem h_6_1092_12 : span (Z 6) 12 1092 = true := by decide +kernel
theorem h_6_1104_12 : span (Z 6) 12 1104 = true := by decide +kernel
theorem h_6_1116_12 : span (Z 6) 12 1116 = true := by decide +kernel
theorem h_6_1128_12 : span (Z 6) 12 1128 = true := by decide +kernel
theorem h_6_1140_12 : span (Z 6) 12 1140 = true := by decide +kernel
theorem h_6_1152_12 : span (Z 6) 12 1152 = true := by decide +kernel
theorem h_6_1164_12 : span (Z 6) 12 1164 = true := by decide +kernel
theorem h_6_1176_12 : span (Z 6) 12 1176 = true := by decide +kernel
theorem h_6_1188_12 : span (Z 6) 12 1188 = true := by decide +kernel
theorem h_6_1200_12 : span (Z 6) 12 1200 = true := by decide +kernel
theorem h_6_1212_12 : span (Z 6) 12 1212 = true := by decide +kernel
theorem h_6_1224_12 : span (Z 6) 12 1224 = true := by decide +kernel
theorem h_6_1236_12 : span (Z 6) 12 1236 = true := by decide +kernel
theorem h_6_1248_12 : span (Z 6) 12 1248 = true := by decide +kernel
theorem h_6_1260_12 : span (Z 6) 12 1260 = true := by decide +kernel
theorem h_6_1272_12 : span (Z 6) 12 1272 = true := by decide +kernel
theorem h_6_1284_12 : span (Z 6) 12 1284 = true := by decide +kernel
theorem h_6_1296_12 : span (Z 6) 12 1296 = true := by decide +kernel
theorem h_6_1308_12 : span (Z 6) 12 1308 = true := by decide +kernel
theorem h_6_1320_12 : span (Z 6) 12 1320 = true := by decide +kernel
theorem h_6_1332_12 : span (Z 6) 12 1332 = true := by decide +kernel
theorem h_6_1344_12 : span (Z 6) 12 1344 = true := by decide +kernel
theorem h_6_1356_12 : span (Z 6) 12 1356 = true := by decide +kernel
theorem h_6_1368_12 : span (Z 6) 12 1368 = true := by decide +kernel
theorem h_6_1380_12 : span (Z 6) 12 1380 = true := by decide +kernel
theorem h_6_1392_12 : span (Z 6) 12 1392 = true := by decide +kernel
theorem h_6_1404_12 : span (Z 6) 12 1404 = true := by decide +kernel
theorem h_6_1416_12 : span (Z 6) 12 1416 = true := by decide +kernel
theorem h_6_1428_12 : span (Z 6) 12 1428 = true := by decide +kernel
theorem h_6_1440_12 : span (Z 6) 12 1440 = true := by decide +kernel
theorem h_6_1452_12 : span (Z 6) 12 1452 = true := by decide +kernel
theorem h_6_1464_12 : span (Z 6) 12 1464 = true := by decide +kernel
theorem h_6_1476_12 : span (Z 6) 12 1476 = true := by decide +kernel
theorem h_6_1488_12 : span (Z 6) 12 1488 = true := by decide +kernel
theorem h_6_1500_12 : span (Z 6) 12 1500 = true := by decide +kernel
theorem h_6_1512_12 : span (Z 6) 12 1512 = true := by decide +kernel
theorem h_6_1524_12 : span (Z 6) 12 1524 = true := by decide +kernel
theorem h_6_1536_12 : span (Z 6) 12 1536 = true := by decide +kernel
theorem h_6_1548_12 : span (Z 6) 12 1548 = true := by decide +kernel
theorem h_6_1560_12 : span (Z 6) 12 1560 = true := by decide +kernel
theorem h_6_1572_12 : span (Z 6) 12 1572 = true := by decide +kernel
theorem h_6_1584_12 : span (Z 6) 12 1584 = true := by decide +kernel
theorem h_6_1596_12 : span (Z 6) 12 1596 = true := by decide +kernel
theorem h_6_1608_12 : span (Z 6) 12 1608 = true := by decide +kernel
theorem h_6_1620_12 : span (Z 6) 12 1620 = true := by decide +kernel
theorem h_6_1632_12 : span (Z 6) 12 1632 = true := by decide +kernel
theorem h_6_1644_12 : span (Z 6) 12 1644 = true := by decide +kernel
theorem h_6_1656_12 : span (Z 6) 12 1656 = true := by decide +kernel
theorem h_6_1668_12 : span (Z 6) 12 1668 = true := by decide +kernel
theorem h_6_1680_12 : span (Z 6) 12 1680 = true := by decide +kernel
theorem h_6_1692_12 : span (Z 6) 12 1692 = true := by decide +kernel
theorem h_6_1704_12 : span (Z 6) 12 1704 = true := by decide +kernel
theorem h_6_1716_12 : span (Z 6) 12 1716 = true := by decide +kernel
theorem h_6_1728_12 : span (Z 6) 12 1728 = true := by decide +kernel
theorem h_6_1740_12 : span (Z 6) 12 1740 = true := by decide +kernel
theorem h_6_1752_12 : span (Z 6) 12 1752 = true := by decide +kernel
theorem h_6_1764_12 : span (Z 6) 12 1764 = true := by decide +kernel
theorem h_6_1776_12 : span (Z 6) 12 1776 = true := by decide +kernel
theorem h_6_1788_12 : span (Z 6) 12 1788 = true := by decide +kernel
theorem h_6_1800_12 : span (Z 6) 12 1800 = true := by decide +kernel
theorem h_6_1812_12 : span (Z 6) 12 1812 = true := by decide +kernel
theorem h_6_1824_12 : span (Z 6) 12 1824 = true := by decide +kernel
theorem h_6_1836_12 : span (Z 6) 12 1836 = true := by decide +kernel
theorem h_6_1848_12 : span (Z 6) 12 1848 = true := by decide +kernel
theorem h_6_1860_12 : span (Z 6) 12 1860 = true := by decide +kernel
theorem h_6_1872_12 : span (Z 6) 12 1872 = true := by decide +kernel
theorem h_6_1884_12 : span (Z 6) 12 1884 = true := by decide +kernel
theorem h_6_1896_12 : span (Z 6) 12 1896 = true := by decide +kernel
theorem h_6_1908_12 : span (Z 6) 12 1908 = true := by decide +kernel
theorem h_6_1920_12 : span (Z 6) 12 1920 = true := by decide +kernel
theorem h_6_1932_12 : span (Z 6) 12 1932 = true := by decide +kernel
theorem h_6_1944_12 : span (Z 6) 12 1944 = true := by decide +kernel
theorem h_6_1956_12 : span (Z 6) 12 1956 = true := by decide +kernel
theorem h_6_1968_12 : span (Z 6) 12 1968 = true := by decide +kernel
theorem h_6_1980_12 : span (Z 6) 12 1980 = true := by decide +kernel
theorem h_6_1992_12 : span (Z 6) 12 1992 = true := by decide +kernel
theorem h_6_2004_12 : span (Z 6) 12 2004 = true := by decide +kernel
theorem h_6_2016_12 : span (Z 6) 12 2016 = true := by decide +kernel
theorem h_6_2028_12 : span (Z 6) 12 2028 = true := by decide +kernel
theorem h_6_2040_12 : span (Z 6) 12 2040 = true := by decide +kernel
theorem h_6_2052_12 : span (Z 6) 12 2052 = true := by decide +kernel
theorem h_6_2064_12 : span (Z 6) 12 2064 = true := by decide +kernel
theorem h_6_2076_12 : span (Z 6) 12 2076 = true := by decide +kernel
theorem h_6_2088_12 : span (Z 6) 12 2088 = true := by decide +kernel
theorem h_6_2100_12 : span (Z 6) 12 2100 = true := by decide +kernel
theorem h_6_2112_12 : span (Z 6) 12 2112 = true := by decide +kernel
theorem h_6_2124_12 : span (Z 6) 12 2124 = true := by decide +kernel
theorem h_6_2136_12 : span (Z 6) 12 2136 = true := by decide +kernel
theorem h_6_2148_12 : span (Z 6) 12 2148 = true := by decide +kernel
theorem h_6_2160_12 : span (Z 6) 12 2160 = true := by decide +kernel
theorem h_6_2172_12 : span (Z 6) 12 2172 = true := by decide +kernel
theorem h_6_2184_12 : span (Z 6) 12 2184 = true := by decide +kernel
theorem h_6_2196_12 : span (Z 6) 12 2196 = true := by decide +kernel
theorem h_6_2208_12 : span (Z 6) 12 2208 = true := by decide +kernel
theorem h_6_2220_12 : span (Z 6) 12 2220 = true := by decide +kernel
theorem h_6_2232_12 : span (Z 6) 12 2232 = true := by decide +kernel
theorem h_6_2244_12 : span (Z 6) 12 2244 = true := by decide +kernel
theorem h_6_2256_12 : span (Z 6) 12 2256 = true := by decide +kernel
theorem h_6_2268_12 : span (Z 6) 12 2268 = true := by decide +kernel
theorem h_6_2280_12 : span (Z 6) 12 2280 = true := by decide +kernel
theorem h_6_2292_12 : span (Z 6) 12 2292 = true := by decide +kernel
theorem h_6_2304_12 : span (Z 6) 12 2304 = true := by decide +kernel
theorem h_6_2316_12 : span (Z 6) 12 2316 = true := by decide +kernel
theorem h_6_2328_12 : span (Z 6) 12 2328 = true := by decide +kernel
theorem h_6_2340_12 : span (Z 6) 12 2340 = true := by decide +kernel
theorem h_6_2352_12 : span (Z 6) 12 2352 = true := by decide +kernel
theorem h_6_2364_12 : span (Z 6) 12 2364 = true := by decide +kernel
theorem h_6_2376_12 : span (Z 6) 12 2376 = true := by decide +kernel
theorem h_6_2388_12 : span (Z 6) 12 2388 = true := by decide +kernel
theorem h_6_2400_12 : span (Z 6) 12 2400 = true := by decide +kernel
theorem h_6_2412_12 : span (Z 6) 12 2412 = true := by decide +kernel
theorem h_6_2424_12 : span (Z 6) 12 2424 = true := by decide +kernel
theorem h_6_2436_12 : span (Z 6) 12 2436 = true := by decide +kernel
theorem h_6_2448_12 : span (Z 6) 12 2448 = true := by decide +kernel
theorem h_6_2460_12 : span (Z 6) 12 2460 = true := by decide +kernel
theorem h_6_2472_12 : span (Z 6) 12 2472 = true := by decide +kernel
theorem h_6_2484_12 : span (Z 6) 12 2484 = true := by decide +kernel
theorem h_6_2496_12 : span (Z 6) 12 2496 = true := by decide +kernel
theorem h_6_2508_12 : span (Z 6) 12 2508 = true := by decide +kernel
theorem h_6_2520_12 : span (Z 6) 12 2520 = true := by decide +kernel
theorem h_6_2532_12 : span (Z 6) 12 2532 = true := by decide +kernel
theorem h_6_2544_12 : span (Z 6) 12 2544 = true := by decide +kernel
theorem h_6_2556_12 : span (Z 6) 12 2556 = true := by decide +kernel
theorem h_6_2568_12 : span (Z 6) 12 2568 = true := by decide +kernel
theorem h_6_2580_12 : span (Z 6) 12 2580 = true := by decide +kernel
theorem h_6_2592_12 : span (Z 6) 12 2592 = true := by decide +kernel
theorem h_6_2604_12 : span (Z 6) 12 2604 = true := by decide +kernel
theorem h_6_2616_12 : span (Z 6) 12 2616 = true := by decide +kernel
theorem h_6_2628_12 : span (Z 6) 12 2628 = true := by decide +kernel
theorem h_6_2640_12 : span (Z 6) 12 2640 = true := by decide +kernel
theorem h_6_2652_12 : span (Z 6) 12 2652 = true := by decide +kernel
theorem h_6_2664_12 : span (Z 6) 12 2664 = true := by decide +kernel
theorem h_6_2676_12 : span (Z 6) 12 2676 = true := by decide +kernel
theorem h_6_2688_12 : span (Z 6) 12 2688 = true := by decide +kernel
theorem h_6_2700_12 : span (Z 6) 12 2700 = true := by decide +kernel
theorem h_6_2712_12 : span (Z 6) 12 2712 = true := by decide +kernel
theorem h_6_2724_12 : span (Z 6) 12 2724 = true := by decide +kernel
theorem h_6_2736_12 : span (Z 6) 12 2736 = true := by decide +kernel
theorem h_6_2748_12 : span (Z 6) 12 2748 = true := by decide +kernel
theorem h_6_2760_12 : span (Z 6) 12 2760 = true := by decide +kernel
theorem h_6_2772_12 : span (Z 6) 12 2772 = true := by decide +kernel
theorem h_6_2784_12 : span (Z 6) 12 2784 = true := by decide +kernel
theorem h_6_2796_12 : span (Z 6) 12 2796 = true := by decide +kernel
theorem h_6_2808_12 : span (Z 6) 12 2808 = true := by decide +kernel
theorem h_6_2820_12 : span (Z 6) 12 2820 = true := by decide +kernel
theorem h_6_2832_12 : span (Z 6) 12 2832 = true := by decide +kernel
theorem h_6_2844_12 : span (Z 6) 12 2844 = true := by decide +kernel
theorem h_6_2856_12 : span (Z 6) 12 2856 = true := by decide +kernel
theorem h_6_2868_12 : span (Z 6) 12 2868 = true := by decide +kernel
theorem h_6_2880_12 : span (Z 6) 12 2880 = true := by decide +kernel
theorem h_6_2892_12 : span (Z 6) 12 2892 = true := by decide +kernel
theorem h_6_2904_12 : span (Z 6) 12 2904 = true := by decide +kernel
theorem h_6_2916_12 : span (Z 6) 12 2916 = true := by decide +kernel
theorem h_6_2928_12 : span (Z 6) 12 2928 = true := by decide +kernel
theorem h_6_2940_12 : span (Z 6) 12 2940 = true := by decide +kernel
theorem h_6_2952_12 : span (Z 6) 12 2952 = true := by decide +kernel
theorem h_6_2964_12 : span (Z 6) 12 2964 = true := by decide +kernel
theorem h_6_2976_12 : span (Z 6) 12 2976 = true := by decide +kernel
theorem h_6_2988_12 : span (Z 6) 12 2988 = true := by decide +kernel
theorem h_6_3000_12 : span (Z 6) 12 3000 = true := by decide +kernel
theorem h_6_3012_12 : span (Z 6) 12 3012 = true := by decide +kernel
theorem h_6_3024_12 : span (Z 6) 12 3024 = true := by decide +kernel
theorem h_6_3036_12 : span (Z 6) 12 3036 = true := by decide +kernel
theorem h_6_3048_12 : span (Z 6) 12 3048 = true := by decide +kernel
theorem h_6_3060_12 : span (Z 6) 12 3060 = true := by decide +kernel
theorem h_6_3072_12 : span (Z 6) 12 3072 = true := by decide +kernel
theorem h_6_3084_12 : span (Z 6) 12 3084 = true := by decide +kernel
theorem h_6_3096_12 : span (Z 6) 12 3096 = true := by decide +kernel
theorem h_6_3108_12 : span (Z 6) 12 3108 = true := by decide +kernel
theorem h_6_3120_12 : span (Z 6) 12 3120 = true := by decide +kernel
theorem h_6_3132_12 : span (Z 6) 12 3132 = true := by decide +kernel
theorem h_6_3144_12 : span (Z 6) 12 3144 = true := by decide +kernel
theorem h_6_3156_12 : span (Z 6) 12 3156 = true := by decide +kernel
theorem h_6_3168_12 : span (Z 6) 12 3168 = true := by decide +kernel
theorem h_6_3180_12 : span (Z 6) 12 3180 = true := by decide +kernel
theorem h_6_3192_12 : span (Z 6) 12 3192 = true := by decide +kernel
theorem h_6_3204_12 : span (Z 6) 12 3204 = true := by decide +kernel
theorem h_6_3216_12 : span (Z 6) 12 3216 = true := by decide +kernel
theorem h_6_3228_12 : span (Z 6) 12 3228 = true := by decide +kernel
theorem h_6_3240_12 : span (Z 6) 12 3240 = true := by decide +kernel
theorem h_6_3252_12 : span (Z 6) 12 3252 = true := by decide +kernel
theorem h_6_3264_12 : span (Z 6) 12 3264 = true := by decide +kernel
theorem h_6_3276_12 : span (Z 6) 12 3276 = true := by decide +kernel
theorem h_6_3288_12 : span (Z 6) 12 3288 = true := by decide +kernel
theorem h_6_3300_12 : span (Z 6) 12 3300 = true := by decide +kernel
theorem h_6_3312_12 : span (Z 6) 12 3312 = true := by decide +kernel
theorem h_6_3324_12 : span (Z 6) 12 3324 = true := by decide +kernel
theorem h_6_3336_12 : span (Z 6) 12 3336 = true := by decide +kernel
theorem h_6_3348_12 : span (Z 6) 12 3348 = true := by decide +kernel
theorem h_6_3360_12 : span (Z 6) 12 3360 = true := by decide +kernel
theorem h_6_3372_12 : span (Z 6) 12 3372 = true := by decide +kernel
theorem h_6_3384_12 : span (Z 6) 12 3384 = true := by decide +kernel
theorem h_6_3396_12 : span (Z 6) 12 3396 = true := by decide +kernel
theorem h_6_3408_12 : span (Z 6) 12 3408 = true := by decide +kernel
theorem h_6_3420_12 : span (Z 6) 12 3420 = true := by decide +kernel
theorem h_6_3432_12 : span (Z 6) 12 3432 = true := by decide +kernel
theorem h_6_3444_12 : span (Z 6) 12 3444 = true := by decide +kernel
theorem h_6_3456_12 : span (Z 6) 12 3456 = true := by decide +kernel
theorem h_6_3468_12 : span (Z 6) 12 3468 = true := by decide +kernel
theorem h_6_3480_12 : span (Z 6) 12 3480 = true := by decide +kernel
theorem h_6_3492_12 : span (Z 6) 12 3492 = true := by decide +kernel
theorem h_6_3504_12 : span (Z 6) 12 3504 = true := by decide +kernel
theorem h_6_3516_12 : span (Z 6) 12 3516 = true := by decide +kernel
theorem h_6_3528_12 : span (Z 6) 12 3528 = true := by decide +kernel
theorem h_6_3540_12 : span (Z 6) 12 3540 = true := by decide +kernel
theorem h_6_3552_12 : span (Z 6) 12 3552 = true := by decide +kernel
theorem h_6_3564_12 : span (Z 6) 12 3564 = true := by decide +kernel
theorem h_6_3576_12 : span (Z 6) 12 3576 = true := by decide +kernel
theorem h_6_3588_12 : span (Z 6) 12 3588 = true := by decide +kernel
theorem h_6_3600_12 : span (Z 6) 12 3600 = true := by decide +kernel
theorem h_6_3612_12 : span (Z 6) 12 3612 = true := by decide +kernel
theorem h_6_3624_12 : span (Z 6) 12 3624 = true := by decide +kernel
theorem h_6_3636_12 : span (Z 6) 12 3636 = true := by decide +kernel
theorem h_6_3648_12 : span (Z 6) 12 3648 = true := by decide +kernel
theorem h_6_3660_12 : span (Z 6) 12 3660 = true := by decide +kernel
theorem h_6_3672_12 : span (Z 6) 12 3672 = true := by decide +kernel
theorem h_6_3684_12 : span (Z 6) 12 3684 = true := by decide +kernel
theorem h_6_3696_12 : span (Z 6) 12 3696 = true := by decide +kernel
theorem h_6_3708_12 : span (Z 6) 12 3708 = true := by decide +kernel
theorem h_6_3720_12 : span (Z 6) 12 3720 = true := by decide +kernel
theorem h_6_3732_12 : span (Z 6) 12 3732 = true := by decide +kernel
theorem h_6_3744_12 : span (Z 6) 12 3744 = true := by decide +kernel
theorem h_6_3756_12 : span (Z 6) 12 3756 = true := by decide +kernel
theorem h_6_3768_12 : span (Z 6) 12 3768 = true := by decide +kernel
theorem h_6_3780_12 : span (Z 6) 12 3780 = true := by decide +kernel
theorem h_6_3792_12 : span (Z 6) 12 3792 = true := by decide +kernel
theorem h_6_3804_12 : span (Z 6) 12 3804 = true := by decide +kernel
theorem h_6_3816_12 : span (Z 6) 12 3816 = true := by decide +kernel
theorem h_6_3828_12 : span (Z 6) 12 3828 = true := by decide +kernel
theorem h_6_3840_12 : span (Z 6) 12 3840 = true := by decide +kernel
theorem h_6_3852_12 : span (Z 6) 12 3852 = true := by decide +kernel
theorem h_6_3864_12 : span (Z 6) 12 3864 = true := by decide +kernel
theorem h_6_3876_12 : span (Z 6) 12 3876 = true := by decide +kernel
theorem h_6_3888_12 : span (Z 6) 12 3888 = true := by decide +kernel
theorem h_6_3900_12 : span (Z 6) 12 3900 = true := by decide +kernel
theorem h_6_3912_12 : span (Z 6) 12 3912 = true := by decide +kernel
theorem h_6_3924_12 : span (Z 6) 12 3924 = true := by decide +kernel
theorem h_6_3936_12 : span (Z 6) 12 3936 = true := by decide +kernel
theorem h_6_3948_12 : span (Z 6) 12 3948 = true := by decide +kernel
theorem h_6_3960_12 : span (Z 6) 12 3960 = true := by decide +kernel
theorem h_6_3972_12 : span (Z 6) 12 3972 = true := by decide +kernel
theorem h_6_3984_12 : span (Z 6) 12 3984 = true := by decide +kernel
theorem h_6_3996_12 : span (Z 6) 12 3996 = true := by decide +kernel
theorem h_6_4008_12 : span (Z 6) 12 4008 = true := by decide +kernel
theorem h_6_4020_12 : span (Z 6) 12 4020 = true := by decide +kernel
theorem h_6_4032_12 : span (Z 6) 12 4032 = true := by decide +kernel
theorem h_6_4044_12 : span (Z 6) 12 4044 = true := by decide +kernel
theorem h_6_4056_12 : span (Z 6) 12 4056 = true := by decide +kernel
theorem h_6_4068_12 : span (Z 6) 12 4068 = true := by decide +kernel
theorem h_6_4080_12 : span (Z 6) 12 4080 = true := by decide +kernel
theorem h_6_4092_12 : span (Z 6) 12 4092 = true := by decide +kernel
theorem h_6_4104_12 : span (Z 6) 12 4104 = true := by decide +kernel
theorem h_6_4116_12 : span (Z 6) 12 4116 = true := by decide +kernel
theorem h_6_4128_12 : span (Z 6) 12 4128 = true := by decide +kernel
theorem h_6_4140_12 : span (Z 6) 12 4140 = true := by decide +kernel
theorem h_6_4152_12 : span (Z 6) 12 4152 = true := by decide +kernel
theorem h_6_4164_12 : span (Z 6) 12 4164 = true := by decide +kernel
theorem h_6_4176_12 : span (Z 6) 12 4176 = true := by decide +kernel
theorem h_6_4188_12 : span (Z 6) 12 4188 = true := by decide +kernel
theorem h_6_4200_12 : span (Z 6) 12 4200 = true := by decide +kernel
theorem h_6_4212_12 : span (Z 6) 12 4212 = true := by decide +kernel
theorem h_6_4224_12 : span (Z 6) 12 4224 = true := by decide +kernel
theorem h_6_4236_12 : span (Z 6) 12 4236 = true := by decide +kernel
theorem h_6_4248_12 : span (Z 6) 12 4248 = true := by decide +kernel
theorem h_6_4260_12 : span (Z 6) 12 4260 = true := by decide +kernel
theorem h_6_4272_12 : span (Z 6) 12 4272 = true := by decide +kernel
theorem h_6_4284_12 : span (Z 6) 12 4284 = true := by decide +kernel
theorem h_6_4296_12 : span (Z 6) 12 4296 = true := by decide +kernel
theorem h_6_4308_12 : span (Z 6) 12 4308 = true := by decide +kernel
theorem h_6_4320_12 : span (Z 6) 12 4320 = true := by decide +kernel
theorem h_6_4332_12 : span (Z 6) 12 4332 = true := by decide +kernel
theorem h_6_4344_12 : span (Z 6) 12 4344 = true := by decide +kernel
theorem h_6_4356_12 : span (Z 6) 12 4356 = true := by decide +kernel
theorem h_6_4368_12 : span (Z 6) 12 4368 = true := by decide +kernel
theorem h_6_4380_12 : span (Z 6) 12 4380 = true := by decide +kernel
theorem h_6_4392_12 : span (Z 6) 12 4392 = true := by decide +kernel
theorem h_6_4404_12 : span (Z 6) 12 4404 = true := by decide +kernel
theorem h_6_4416_12 : span (Z 6) 12 4416 = true := by decide +kernel
theorem h_6_4428_12 : span (Z 6) 12 4428 = true := by decide +kernel
theorem h_6_4440_12 : span (Z 6) 12 4440 = true := by decide +kernel
theorem h_6_4452_12 : span (Z 6) 12 4452 = true := by decide +kernel
theorem h_6_4464_12 : span (Z 6) 12 4464 = true := by decide +kernel
theorem h_6_4476_12 : span (Z 6) 12 4476 = true := by decide +kernel
theorem h_6_4488_12 : span (Z 6) 12 4488 = true := by decide +kernel
theorem h_6_4500_12 : span (Z 6) 12 4500 = true := by decide +kernel
theorem h_6_4512_12 : span (Z 6) 12 4512 = true := by decide +kernel
theorem h_6_4524_12 : span (Z 6) 12 4524 = true := by decide +kernel
theorem h_6_4536_12 : span (Z 6) 12 4536 = true := by decide +kernel
theorem h_6_4548_12 : span (Z 6) 12 4548 = true := by decide +kernel
theorem h_6_4560_2 : span (Z 6) 2 4560 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_216_24 : span (Z 6) 24 216 = true := @span_join (Z 6) 12 216 12 h_6_216_12 h_6_228_12
theorem j_6_240_24 : span (Z 6) 24 240 = true := @span_join (Z 6) 12 240 12 h_6_240_12 h_6_252_12
theorem j_6_264_24 : span (Z 6) 24 264 = true := @span_join (Z 6) 12 264 12 h_6_264_12 h_6_276_12
theorem j_6_288_24 : span (Z 6) 24 288 = true := @span_join (Z 6) 12 288 12 h_6_288_12 h_6_300_12
theorem j_6_312_24 : span (Z 6) 24 312 = true := @span_join (Z 6) 12 312 12 h_6_312_12 h_6_324_12
theorem j_6_336_24 : span (Z 6) 24 336 = true := @span_join (Z 6) 12 336 12 h_6_336_12 h_6_348_12
theorem j_6_360_24 : span (Z 6) 24 360 = true := @span_join (Z 6) 12 360 12 h_6_360_12 h_6_372_12
theorem j_6_384_24 : span (Z 6) 24 384 = true := @span_join (Z 6) 12 384 12 h_6_384_12 h_6_396_12
theorem j_6_408_24 : span (Z 6) 24 408 = true := @span_join (Z 6) 12 408 12 h_6_408_12 h_6_420_12
theorem j_6_432_24 : span (Z 6) 24 432 = true := @span_join (Z 6) 12 432 12 h_6_432_12 h_6_444_12
theorem j_6_456_24 : span (Z 6) 24 456 = true := @span_join (Z 6) 12 456 12 h_6_456_12 h_6_468_12
theorem j_6_480_24 : span (Z 6) 24 480 = true := @span_join (Z 6) 12 480 12 h_6_480_12 h_6_492_12
theorem j_6_504_24 : span (Z 6) 24 504 = true := @span_join (Z 6) 12 504 12 h_6_504_12 h_6_516_12
theorem j_6_528_24 : span (Z 6) 24 528 = true := @span_join (Z 6) 12 528 12 h_6_528_12 h_6_540_12
theorem j_6_552_24 : span (Z 6) 24 552 = true := @span_join (Z 6) 12 552 12 h_6_552_12 h_6_564_12
theorem j_6_576_24 : span (Z 6) 24 576 = true := @span_join (Z 6) 12 576 12 h_6_576_12 h_6_588_12
theorem j_6_600_24 : span (Z 6) 24 600 = true := @span_join (Z 6) 12 600 12 h_6_600_12 h_6_612_12
theorem j_6_624_24 : span (Z 6) 24 624 = true := @span_join (Z 6) 12 624 12 h_6_624_12 h_6_636_12
theorem j_6_648_24 : span (Z 6) 24 648 = true := @span_join (Z 6) 12 648 12 h_6_648_12 h_6_660_12
theorem j_6_672_24 : span (Z 6) 24 672 = true := @span_join (Z 6) 12 672 12 h_6_672_12 h_6_684_12
theorem j_6_696_24 : span (Z 6) 24 696 = true := @span_join (Z 6) 12 696 12 h_6_696_12 h_6_708_12
theorem j_6_720_24 : span (Z 6) 24 720 = true := @span_join (Z 6) 12 720 12 h_6_720_12 h_6_732_12
theorem j_6_744_24 : span (Z 6) 24 744 = true := @span_join (Z 6) 12 744 12 h_6_744_12 h_6_756_12
theorem j_6_768_24 : span (Z 6) 24 768 = true := @span_join (Z 6) 12 768 12 h_6_768_12 h_6_780_12
theorem j_6_792_24 : span (Z 6) 24 792 = true := @span_join (Z 6) 12 792 12 h_6_792_12 h_6_804_12
theorem j_6_816_24 : span (Z 6) 24 816 = true := @span_join (Z 6) 12 816 12 h_6_816_12 h_6_828_12
theorem j_6_840_24 : span (Z 6) 24 840 = true := @span_join (Z 6) 12 840 12 h_6_840_12 h_6_852_12
theorem j_6_864_24 : span (Z 6) 24 864 = true := @span_join (Z 6) 12 864 12 h_6_864_12 h_6_876_12
theorem j_6_888_24 : span (Z 6) 24 888 = true := @span_join (Z 6) 12 888 12 h_6_888_12 h_6_900_12
theorem j_6_912_24 : span (Z 6) 24 912 = true := @span_join (Z 6) 12 912 12 h_6_912_12 h_6_924_12
theorem j_6_936_24 : span (Z 6) 24 936 = true := @span_join (Z 6) 12 936 12 h_6_936_12 h_6_948_12
theorem j_6_960_24 : span (Z 6) 24 960 = true := @span_join (Z 6) 12 960 12 h_6_960_12 h_6_972_12
theorem j_6_984_24 : span (Z 6) 24 984 = true := @span_join (Z 6) 12 984 12 h_6_984_12 h_6_996_12
theorem j_6_1008_24 : span (Z 6) 24 1008 = true := @span_join (Z 6) 12 1008 12 h_6_1008_12 h_6_1020_12
theorem j_6_1032_24 : span (Z 6) 24 1032 = true := @span_join (Z 6) 12 1032 12 h_6_1032_12 h_6_1044_12
theorem j_6_1056_24 : span (Z 6) 24 1056 = true := @span_join (Z 6) 12 1056 12 h_6_1056_12 h_6_1068_12
theorem j_6_1080_24 : span (Z 6) 24 1080 = true := @span_join (Z 6) 12 1080 12 h_6_1080_12 h_6_1092_12
theorem j_6_1104_24 : span (Z 6) 24 1104 = true := @span_join (Z 6) 12 1104 12 h_6_1104_12 h_6_1116_12
theorem j_6_1128_24 : span (Z 6) 24 1128 = true := @span_join (Z 6) 12 1128 12 h_6_1128_12 h_6_1140_12
theorem j_6_1152_24 : span (Z 6) 24 1152 = true := @span_join (Z 6) 12 1152 12 h_6_1152_12 h_6_1164_12
theorem j_6_1176_24 : span (Z 6) 24 1176 = true := @span_join (Z 6) 12 1176 12 h_6_1176_12 h_6_1188_12
theorem j_6_1200_24 : span (Z 6) 24 1200 = true := @span_join (Z 6) 12 1200 12 h_6_1200_12 h_6_1212_12
theorem j_6_1224_24 : span (Z 6) 24 1224 = true := @span_join (Z 6) 12 1224 12 h_6_1224_12 h_6_1236_12
theorem j_6_1248_24 : span (Z 6) 24 1248 = true := @span_join (Z 6) 12 1248 12 h_6_1248_12 h_6_1260_12
theorem j_6_1272_24 : span (Z 6) 24 1272 = true := @span_join (Z 6) 12 1272 12 h_6_1272_12 h_6_1284_12
theorem j_6_1296_24 : span (Z 6) 24 1296 = true := @span_join (Z 6) 12 1296 12 h_6_1296_12 h_6_1308_12
theorem j_6_1320_24 : span (Z 6) 24 1320 = true := @span_join (Z 6) 12 1320 12 h_6_1320_12 h_6_1332_12
theorem j_6_1344_24 : span (Z 6) 24 1344 = true := @span_join (Z 6) 12 1344 12 h_6_1344_12 h_6_1356_12
theorem j_6_1368_24 : span (Z 6) 24 1368 = true := @span_join (Z 6) 12 1368 12 h_6_1368_12 h_6_1380_12
theorem j_6_1392_24 : span (Z 6) 24 1392 = true := @span_join (Z 6) 12 1392 12 h_6_1392_12 h_6_1404_12
theorem j_6_1416_24 : span (Z 6) 24 1416 = true := @span_join (Z 6) 12 1416 12 h_6_1416_12 h_6_1428_12
theorem j_6_1440_24 : span (Z 6) 24 1440 = true := @span_join (Z 6) 12 1440 12 h_6_1440_12 h_6_1452_12
theorem j_6_1464_24 : span (Z 6) 24 1464 = true := @span_join (Z 6) 12 1464 12 h_6_1464_12 h_6_1476_12
theorem j_6_1488_24 : span (Z 6) 24 1488 = true := @span_join (Z 6) 12 1488 12 h_6_1488_12 h_6_1500_12
theorem j_6_1512_24 : span (Z 6) 24 1512 = true := @span_join (Z 6) 12 1512 12 h_6_1512_12 h_6_1524_12
theorem j_6_1536_24 : span (Z 6) 24 1536 = true := @span_join (Z 6) 12 1536 12 h_6_1536_12 h_6_1548_12
theorem j_6_1560_24 : span (Z 6) 24 1560 = true := @span_join (Z 6) 12 1560 12 h_6_1560_12 h_6_1572_12
theorem j_6_1584_24 : span (Z 6) 24 1584 = true := @span_join (Z 6) 12 1584 12 h_6_1584_12 h_6_1596_12
theorem j_6_1608_24 : span (Z 6) 24 1608 = true := @span_join (Z 6) 12 1608 12 h_6_1608_12 h_6_1620_12
theorem j_6_1632_24 : span (Z 6) 24 1632 = true := @span_join (Z 6) 12 1632 12 h_6_1632_12 h_6_1644_12
theorem j_6_1656_24 : span (Z 6) 24 1656 = true := @span_join (Z 6) 12 1656 12 h_6_1656_12 h_6_1668_12
theorem j_6_1680_24 : span (Z 6) 24 1680 = true := @span_join (Z 6) 12 1680 12 h_6_1680_12 h_6_1692_12
theorem j_6_1704_24 : span (Z 6) 24 1704 = true := @span_join (Z 6) 12 1704 12 h_6_1704_12 h_6_1716_12
theorem j_6_1728_24 : span (Z 6) 24 1728 = true := @span_join (Z 6) 12 1728 12 h_6_1728_12 h_6_1740_12
theorem j_6_1752_24 : span (Z 6) 24 1752 = true := @span_join (Z 6) 12 1752 12 h_6_1752_12 h_6_1764_12
theorem j_6_1776_24 : span (Z 6) 24 1776 = true := @span_join (Z 6) 12 1776 12 h_6_1776_12 h_6_1788_12
theorem j_6_1800_24 : span (Z 6) 24 1800 = true := @span_join (Z 6) 12 1800 12 h_6_1800_12 h_6_1812_12
theorem j_6_1824_24 : span (Z 6) 24 1824 = true := @span_join (Z 6) 12 1824 12 h_6_1824_12 h_6_1836_12
theorem j_6_1848_24 : span (Z 6) 24 1848 = true := @span_join (Z 6) 12 1848 12 h_6_1848_12 h_6_1860_12
theorem j_6_1872_24 : span (Z 6) 24 1872 = true := @span_join (Z 6) 12 1872 12 h_6_1872_12 h_6_1884_12
theorem j_6_1896_24 : span (Z 6) 24 1896 = true := @span_join (Z 6) 12 1896 12 h_6_1896_12 h_6_1908_12
theorem j_6_1920_24 : span (Z 6) 24 1920 = true := @span_join (Z 6) 12 1920 12 h_6_1920_12 h_6_1932_12
theorem j_6_1944_24 : span (Z 6) 24 1944 = true := @span_join (Z 6) 12 1944 12 h_6_1944_12 h_6_1956_12
theorem j_6_1968_24 : span (Z 6) 24 1968 = true := @span_join (Z 6) 12 1968 12 h_6_1968_12 h_6_1980_12
theorem j_6_1992_24 : span (Z 6) 24 1992 = true := @span_join (Z 6) 12 1992 12 h_6_1992_12 h_6_2004_12
theorem j_6_2016_24 : span (Z 6) 24 2016 = true := @span_join (Z 6) 12 2016 12 h_6_2016_12 h_6_2028_12
theorem j_6_2040_24 : span (Z 6) 24 2040 = true := @span_join (Z 6) 12 2040 12 h_6_2040_12 h_6_2052_12
theorem j_6_2064_24 : span (Z 6) 24 2064 = true := @span_join (Z 6) 12 2064 12 h_6_2064_12 h_6_2076_12
theorem j_6_2088_24 : span (Z 6) 24 2088 = true := @span_join (Z 6) 12 2088 12 h_6_2088_12 h_6_2100_12
theorem j_6_2112_24 : span (Z 6) 24 2112 = true := @span_join (Z 6) 12 2112 12 h_6_2112_12 h_6_2124_12
theorem j_6_2136_24 : span (Z 6) 24 2136 = true := @span_join (Z 6) 12 2136 12 h_6_2136_12 h_6_2148_12
theorem j_6_2160_24 : span (Z 6) 24 2160 = true := @span_join (Z 6) 12 2160 12 h_6_2160_12 h_6_2172_12
theorem j_6_2184_24 : span (Z 6) 24 2184 = true := @span_join (Z 6) 12 2184 12 h_6_2184_12 h_6_2196_12
theorem j_6_2208_24 : span (Z 6) 24 2208 = true := @span_join (Z 6) 12 2208 12 h_6_2208_12 h_6_2220_12
theorem j_6_2232_24 : span (Z 6) 24 2232 = true := @span_join (Z 6) 12 2232 12 h_6_2232_12 h_6_2244_12
theorem j_6_2256_24 : span (Z 6) 24 2256 = true := @span_join (Z 6) 12 2256 12 h_6_2256_12 h_6_2268_12
theorem j_6_2280_24 : span (Z 6) 24 2280 = true := @span_join (Z 6) 12 2280 12 h_6_2280_12 h_6_2292_12
theorem j_6_2304_24 : span (Z 6) 24 2304 = true := @span_join (Z 6) 12 2304 12 h_6_2304_12 h_6_2316_12
theorem j_6_2328_24 : span (Z 6) 24 2328 = true := @span_join (Z 6) 12 2328 12 h_6_2328_12 h_6_2340_12
theorem j_6_2352_24 : span (Z 6) 24 2352 = true := @span_join (Z 6) 12 2352 12 h_6_2352_12 h_6_2364_12
theorem j_6_2376_24 : span (Z 6) 24 2376 = true := @span_join (Z 6) 12 2376 12 h_6_2376_12 h_6_2388_12
theorem j_6_2400_24 : span (Z 6) 24 2400 = true := @span_join (Z 6) 12 2400 12 h_6_2400_12 h_6_2412_12
theorem j_6_2424_24 : span (Z 6) 24 2424 = true := @span_join (Z 6) 12 2424 12 h_6_2424_12 h_6_2436_12
theorem j_6_2448_24 : span (Z 6) 24 2448 = true := @span_join (Z 6) 12 2448 12 h_6_2448_12 h_6_2460_12
theorem j_6_2472_24 : span (Z 6) 24 2472 = true := @span_join (Z 6) 12 2472 12 h_6_2472_12 h_6_2484_12
theorem j_6_2496_24 : span (Z 6) 24 2496 = true := @span_join (Z 6) 12 2496 12 h_6_2496_12 h_6_2508_12
theorem j_6_2520_24 : span (Z 6) 24 2520 = true := @span_join (Z 6) 12 2520 12 h_6_2520_12 h_6_2532_12
theorem j_6_2544_24 : span (Z 6) 24 2544 = true := @span_join (Z 6) 12 2544 12 h_6_2544_12 h_6_2556_12
theorem j_6_2568_24 : span (Z 6) 24 2568 = true := @span_join (Z 6) 12 2568 12 h_6_2568_12 h_6_2580_12
theorem j_6_2592_24 : span (Z 6) 24 2592 = true := @span_join (Z 6) 12 2592 12 h_6_2592_12 h_6_2604_12
theorem j_6_2616_24 : span (Z 6) 24 2616 = true := @span_join (Z 6) 12 2616 12 h_6_2616_12 h_6_2628_12
theorem j_6_2640_24 : span (Z 6) 24 2640 = true := @span_join (Z 6) 12 2640 12 h_6_2640_12 h_6_2652_12
theorem j_6_2664_24 : span (Z 6) 24 2664 = true := @span_join (Z 6) 12 2664 12 h_6_2664_12 h_6_2676_12
theorem j_6_2688_24 : span (Z 6) 24 2688 = true := @span_join (Z 6) 12 2688 12 h_6_2688_12 h_6_2700_12
theorem j_6_2712_24 : span (Z 6) 24 2712 = true := @span_join (Z 6) 12 2712 12 h_6_2712_12 h_6_2724_12
theorem j_6_2736_24 : span (Z 6) 24 2736 = true := @span_join (Z 6) 12 2736 12 h_6_2736_12 h_6_2748_12
theorem j_6_2760_24 : span (Z 6) 24 2760 = true := @span_join (Z 6) 12 2760 12 h_6_2760_12 h_6_2772_12
theorem j_6_2784_24 : span (Z 6) 24 2784 = true := @span_join (Z 6) 12 2784 12 h_6_2784_12 h_6_2796_12
theorem j_6_2808_24 : span (Z 6) 24 2808 = true := @span_join (Z 6) 12 2808 12 h_6_2808_12 h_6_2820_12
theorem j_6_2832_24 : span (Z 6) 24 2832 = true := @span_join (Z 6) 12 2832 12 h_6_2832_12 h_6_2844_12
theorem j_6_2856_24 : span (Z 6) 24 2856 = true := @span_join (Z 6) 12 2856 12 h_6_2856_12 h_6_2868_12
theorem j_6_2880_24 : span (Z 6) 24 2880 = true := @span_join (Z 6) 12 2880 12 h_6_2880_12 h_6_2892_12
theorem j_6_2904_24 : span (Z 6) 24 2904 = true := @span_join (Z 6) 12 2904 12 h_6_2904_12 h_6_2916_12
theorem j_6_2928_24 : span (Z 6) 24 2928 = true := @span_join (Z 6) 12 2928 12 h_6_2928_12 h_6_2940_12
theorem j_6_2952_24 : span (Z 6) 24 2952 = true := @span_join (Z 6) 12 2952 12 h_6_2952_12 h_6_2964_12
theorem j_6_2976_24 : span (Z 6) 24 2976 = true := @span_join (Z 6) 12 2976 12 h_6_2976_12 h_6_2988_12
theorem j_6_3000_24 : span (Z 6) 24 3000 = true := @span_join (Z 6) 12 3000 12 h_6_3000_12 h_6_3012_12
theorem j_6_3024_24 : span (Z 6) 24 3024 = true := @span_join (Z 6) 12 3024 12 h_6_3024_12 h_6_3036_12
theorem j_6_3048_24 : span (Z 6) 24 3048 = true := @span_join (Z 6) 12 3048 12 h_6_3048_12 h_6_3060_12
theorem j_6_3072_24 : span (Z 6) 24 3072 = true := @span_join (Z 6) 12 3072 12 h_6_3072_12 h_6_3084_12
theorem j_6_3096_24 : span (Z 6) 24 3096 = true := @span_join (Z 6) 12 3096 12 h_6_3096_12 h_6_3108_12
theorem j_6_3120_24 : span (Z 6) 24 3120 = true := @span_join (Z 6) 12 3120 12 h_6_3120_12 h_6_3132_12
theorem j_6_3144_24 : span (Z 6) 24 3144 = true := @span_join (Z 6) 12 3144 12 h_6_3144_12 h_6_3156_12
theorem j_6_3168_24 : span (Z 6) 24 3168 = true := @span_join (Z 6) 12 3168 12 h_6_3168_12 h_6_3180_12
theorem j_6_3192_24 : span (Z 6) 24 3192 = true := @span_join (Z 6) 12 3192 12 h_6_3192_12 h_6_3204_12
theorem j_6_3216_24 : span (Z 6) 24 3216 = true := @span_join (Z 6) 12 3216 12 h_6_3216_12 h_6_3228_12
theorem j_6_3240_24 : span (Z 6) 24 3240 = true := @span_join (Z 6) 12 3240 12 h_6_3240_12 h_6_3252_12
theorem j_6_3264_24 : span (Z 6) 24 3264 = true := @span_join (Z 6) 12 3264 12 h_6_3264_12 h_6_3276_12
theorem j_6_3288_24 : span (Z 6) 24 3288 = true := @span_join (Z 6) 12 3288 12 h_6_3288_12 h_6_3300_12
theorem j_6_3312_24 : span (Z 6) 24 3312 = true := @span_join (Z 6) 12 3312 12 h_6_3312_12 h_6_3324_12
theorem j_6_3336_24 : span (Z 6) 24 3336 = true := @span_join (Z 6) 12 3336 12 h_6_3336_12 h_6_3348_12
theorem j_6_3360_24 : span (Z 6) 24 3360 = true := @span_join (Z 6) 12 3360 12 h_6_3360_12 h_6_3372_12
theorem j_6_3384_24 : span (Z 6) 24 3384 = true := @span_join (Z 6) 12 3384 12 h_6_3384_12 h_6_3396_12
theorem j_6_3408_24 : span (Z 6) 24 3408 = true := @span_join (Z 6) 12 3408 12 h_6_3408_12 h_6_3420_12
theorem j_6_3432_24 : span (Z 6) 24 3432 = true := @span_join (Z 6) 12 3432 12 h_6_3432_12 h_6_3444_12
theorem j_6_3456_24 : span (Z 6) 24 3456 = true := @span_join (Z 6) 12 3456 12 h_6_3456_12 h_6_3468_12
theorem j_6_3480_24 : span (Z 6) 24 3480 = true := @span_join (Z 6) 12 3480 12 h_6_3480_12 h_6_3492_12
theorem j_6_3504_24 : span (Z 6) 24 3504 = true := @span_join (Z 6) 12 3504 12 h_6_3504_12 h_6_3516_12
theorem j_6_3528_24 : span (Z 6) 24 3528 = true := @span_join (Z 6) 12 3528 12 h_6_3528_12 h_6_3540_12
theorem j_6_3552_24 : span (Z 6) 24 3552 = true := @span_join (Z 6) 12 3552 12 h_6_3552_12 h_6_3564_12
theorem j_6_3576_24 : span (Z 6) 24 3576 = true := @span_join (Z 6) 12 3576 12 h_6_3576_12 h_6_3588_12
theorem j_6_3600_24 : span (Z 6) 24 3600 = true := @span_join (Z 6) 12 3600 12 h_6_3600_12 h_6_3612_12
theorem j_6_3624_24 : span (Z 6) 24 3624 = true := @span_join (Z 6) 12 3624 12 h_6_3624_12 h_6_3636_12
theorem j_6_3648_24 : span (Z 6) 24 3648 = true := @span_join (Z 6) 12 3648 12 h_6_3648_12 h_6_3660_12
theorem j_6_3672_24 : span (Z 6) 24 3672 = true := @span_join (Z 6) 12 3672 12 h_6_3672_12 h_6_3684_12
theorem j_6_3696_24 : span (Z 6) 24 3696 = true := @span_join (Z 6) 12 3696 12 h_6_3696_12 h_6_3708_12
theorem j_6_3720_24 : span (Z 6) 24 3720 = true := @span_join (Z 6) 12 3720 12 h_6_3720_12 h_6_3732_12
theorem j_6_3744_24 : span (Z 6) 24 3744 = true := @span_join (Z 6) 12 3744 12 h_6_3744_12 h_6_3756_12
theorem j_6_3768_24 : span (Z 6) 24 3768 = true := @span_join (Z 6) 12 3768 12 h_6_3768_12 h_6_3780_12
theorem j_6_3792_24 : span (Z 6) 24 3792 = true := @span_join (Z 6) 12 3792 12 h_6_3792_12 h_6_3804_12
theorem j_6_3816_24 : span (Z 6) 24 3816 = true := @span_join (Z 6) 12 3816 12 h_6_3816_12 h_6_3828_12
theorem j_6_3840_24 : span (Z 6) 24 3840 = true := @span_join (Z 6) 12 3840 12 h_6_3840_12 h_6_3852_12
theorem j_6_3864_24 : span (Z 6) 24 3864 = true := @span_join (Z 6) 12 3864 12 h_6_3864_12 h_6_3876_12
theorem j_6_3888_24 : span (Z 6) 24 3888 = true := @span_join (Z 6) 12 3888 12 h_6_3888_12 h_6_3900_12
theorem j_6_3912_24 : span (Z 6) 24 3912 = true := @span_join (Z 6) 12 3912 12 h_6_3912_12 h_6_3924_12
theorem j_6_3936_24 : span (Z 6) 24 3936 = true := @span_join (Z 6) 12 3936 12 h_6_3936_12 h_6_3948_12
theorem j_6_3960_24 : span (Z 6) 24 3960 = true := @span_join (Z 6) 12 3960 12 h_6_3960_12 h_6_3972_12
theorem j_6_3984_24 : span (Z 6) 24 3984 = true := @span_join (Z 6) 12 3984 12 h_6_3984_12 h_6_3996_12
theorem j_6_4008_24 : span (Z 6) 24 4008 = true := @span_join (Z 6) 12 4008 12 h_6_4008_12 h_6_4020_12
theorem j_6_4032_24 : span (Z 6) 24 4032 = true := @span_join (Z 6) 12 4032 12 h_6_4032_12 h_6_4044_12
theorem j_6_4056_24 : span (Z 6) 24 4056 = true := @span_join (Z 6) 12 4056 12 h_6_4056_12 h_6_4068_12
theorem j_6_4080_24 : span (Z 6) 24 4080 = true := @span_join (Z 6) 12 4080 12 h_6_4080_12 h_6_4092_12
theorem j_6_4104_24 : span (Z 6) 24 4104 = true := @span_join (Z 6) 12 4104 12 h_6_4104_12 h_6_4116_12
theorem j_6_4128_24 : span (Z 6) 24 4128 = true := @span_join (Z 6) 12 4128 12 h_6_4128_12 h_6_4140_12
theorem j_6_4152_24 : span (Z 6) 24 4152 = true := @span_join (Z 6) 12 4152 12 h_6_4152_12 h_6_4164_12
theorem j_6_4176_24 : span (Z 6) 24 4176 = true := @span_join (Z 6) 12 4176 12 h_6_4176_12 h_6_4188_12
theorem j_6_4200_24 : span (Z 6) 24 4200 = true := @span_join (Z 6) 12 4200 12 h_6_4200_12 h_6_4212_12
theorem j_6_4224_24 : span (Z 6) 24 4224 = true := @span_join (Z 6) 12 4224 12 h_6_4224_12 h_6_4236_12
theorem j_6_4248_24 : span (Z 6) 24 4248 = true := @span_join (Z 6) 12 4248 12 h_6_4248_12 h_6_4260_12
theorem j_6_4272_24 : span (Z 6) 24 4272 = true := @span_join (Z 6) 12 4272 12 h_6_4272_12 h_6_4284_12
theorem j_6_4296_24 : span (Z 6) 24 4296 = true := @span_join (Z 6) 12 4296 12 h_6_4296_12 h_6_4308_12
theorem j_6_4320_24 : span (Z 6) 24 4320 = true := @span_join (Z 6) 12 4320 12 h_6_4320_12 h_6_4332_12
theorem j_6_4344_24 : span (Z 6) 24 4344 = true := @span_join (Z 6) 12 4344 12 h_6_4344_12 h_6_4356_12
theorem j_6_4368_24 : span (Z 6) 24 4368 = true := @span_join (Z 6) 12 4368 12 h_6_4368_12 h_6_4380_12
theorem j_6_4392_24 : span (Z 6) 24 4392 = true := @span_join (Z 6) 12 4392 12 h_6_4392_12 h_6_4404_12
theorem j_6_4416_24 : span (Z 6) 24 4416 = true := @span_join (Z 6) 12 4416 12 h_6_4416_12 h_6_4428_12
theorem j_6_4440_24 : span (Z 6) 24 4440 = true := @span_join (Z 6) 12 4440 12 h_6_4440_12 h_6_4452_12
theorem j_6_4464_24 : span (Z 6) 24 4464 = true := @span_join (Z 6) 12 4464 12 h_6_4464_12 h_6_4476_12
theorem j_6_4488_24 : span (Z 6) 24 4488 = true := @span_join (Z 6) 12 4488 12 h_6_4488_12 h_6_4500_12
theorem j_6_4512_24 : span (Z 6) 24 4512 = true := @span_join (Z 6) 12 4512 12 h_6_4512_12 h_6_4524_12
theorem j_6_4536_24 : span (Z 6) 24 4536 = true := @span_join (Z 6) 12 4536 12 h_6_4536_12 h_6_4548_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_48 : span (Z 6) 48 192 = true := @span_join (Z 6) 24 192 24 j_6_192_24 j_6_216_24
theorem j_6_240_48 : span (Z 6) 48 240 = true := @span_join (Z 6) 24 240 24 j_6_240_24 j_6_264_24
theorem j_6_288_48 : span (Z 6) 48 288 = true := @span_join (Z 6) 24 288 24 j_6_288_24 j_6_312_24
theorem j_6_336_48 : span (Z 6) 48 336 = true := @span_join (Z 6) 24 336 24 j_6_336_24 j_6_360_24
theorem j_6_384_48 : span (Z 6) 48 384 = true := @span_join (Z 6) 24 384 24 j_6_384_24 j_6_408_24
theorem j_6_432_48 : span (Z 6) 48 432 = true := @span_join (Z 6) 24 432 24 j_6_432_24 j_6_456_24
theorem j_6_480_48 : span (Z 6) 48 480 = true := @span_join (Z 6) 24 480 24 j_6_480_24 j_6_504_24
theorem j_6_528_48 : span (Z 6) 48 528 = true := @span_join (Z 6) 24 528 24 j_6_528_24 j_6_552_24
theorem j_6_576_48 : span (Z 6) 48 576 = true := @span_join (Z 6) 24 576 24 j_6_576_24 j_6_600_24
theorem j_6_624_48 : span (Z 6) 48 624 = true := @span_join (Z 6) 24 624 24 j_6_624_24 j_6_648_24
theorem j_6_672_48 : span (Z 6) 48 672 = true := @span_join (Z 6) 24 672 24 j_6_672_24 j_6_696_24
theorem j_6_720_48 : span (Z 6) 48 720 = true := @span_join (Z 6) 24 720 24 j_6_720_24 j_6_744_24
theorem j_6_768_48 : span (Z 6) 48 768 = true := @span_join (Z 6) 24 768 24 j_6_768_24 j_6_792_24
theorem j_6_816_48 : span (Z 6) 48 816 = true := @span_join (Z 6) 24 816 24 j_6_816_24 j_6_840_24
theorem j_6_864_48 : span (Z 6) 48 864 = true := @span_join (Z 6) 24 864 24 j_6_864_24 j_6_888_24
theorem j_6_912_48 : span (Z 6) 48 912 = true := @span_join (Z 6) 24 912 24 j_6_912_24 j_6_936_24
theorem j_6_960_48 : span (Z 6) 48 960 = true := @span_join (Z 6) 24 960 24 j_6_960_24 j_6_984_24
theorem j_6_1008_48 : span (Z 6) 48 1008 = true := @span_join (Z 6) 24 1008 24 j_6_1008_24 j_6_1032_24
theorem j_6_1056_48 : span (Z 6) 48 1056 = true := @span_join (Z 6) 24 1056 24 j_6_1056_24 j_6_1080_24
theorem j_6_1104_48 : span (Z 6) 48 1104 = true := @span_join (Z 6) 24 1104 24 j_6_1104_24 j_6_1128_24
theorem j_6_1152_48 : span (Z 6) 48 1152 = true := @span_join (Z 6) 24 1152 24 j_6_1152_24 j_6_1176_24
theorem j_6_1200_48 : span (Z 6) 48 1200 = true := @span_join (Z 6) 24 1200 24 j_6_1200_24 j_6_1224_24
theorem j_6_1248_48 : span (Z 6) 48 1248 = true := @span_join (Z 6) 24 1248 24 j_6_1248_24 j_6_1272_24
theorem j_6_1296_48 : span (Z 6) 48 1296 = true := @span_join (Z 6) 24 1296 24 j_6_1296_24 j_6_1320_24
theorem j_6_1344_48 : span (Z 6) 48 1344 = true := @span_join (Z 6) 24 1344 24 j_6_1344_24 j_6_1368_24
theorem j_6_1392_48 : span (Z 6) 48 1392 = true := @span_join (Z 6) 24 1392 24 j_6_1392_24 j_6_1416_24
theorem j_6_1440_48 : span (Z 6) 48 1440 = true := @span_join (Z 6) 24 1440 24 j_6_1440_24 j_6_1464_24
theorem j_6_1488_48 : span (Z 6) 48 1488 = true := @span_join (Z 6) 24 1488 24 j_6_1488_24 j_6_1512_24
theorem j_6_1536_48 : span (Z 6) 48 1536 = true := @span_join (Z 6) 24 1536 24 j_6_1536_24 j_6_1560_24
theorem j_6_1584_48 : span (Z 6) 48 1584 = true := @span_join (Z 6) 24 1584 24 j_6_1584_24 j_6_1608_24
theorem j_6_1632_48 : span (Z 6) 48 1632 = true := @span_join (Z 6) 24 1632 24 j_6_1632_24 j_6_1656_24
theorem j_6_1680_48 : span (Z 6) 48 1680 = true := @span_join (Z 6) 24 1680 24 j_6_1680_24 j_6_1704_24
theorem j_6_1728_48 : span (Z 6) 48 1728 = true := @span_join (Z 6) 24 1728 24 j_6_1728_24 j_6_1752_24
theorem j_6_1776_48 : span (Z 6) 48 1776 = true := @span_join (Z 6) 24 1776 24 j_6_1776_24 j_6_1800_24
theorem j_6_1824_48 : span (Z 6) 48 1824 = true := @span_join (Z 6) 24 1824 24 j_6_1824_24 j_6_1848_24
theorem j_6_1872_48 : span (Z 6) 48 1872 = true := @span_join (Z 6) 24 1872 24 j_6_1872_24 j_6_1896_24
theorem j_6_1920_48 : span (Z 6) 48 1920 = true := @span_join (Z 6) 24 1920 24 j_6_1920_24 j_6_1944_24
theorem j_6_1968_48 : span (Z 6) 48 1968 = true := @span_join (Z 6) 24 1968 24 j_6_1968_24 j_6_1992_24
theorem j_6_2016_48 : span (Z 6) 48 2016 = true := @span_join (Z 6) 24 2016 24 j_6_2016_24 j_6_2040_24
theorem j_6_2064_48 : span (Z 6) 48 2064 = true := @span_join (Z 6) 24 2064 24 j_6_2064_24 j_6_2088_24
theorem j_6_2112_48 : span (Z 6) 48 2112 = true := @span_join (Z 6) 24 2112 24 j_6_2112_24 j_6_2136_24
theorem j_6_2160_48 : span (Z 6) 48 2160 = true := @span_join (Z 6) 24 2160 24 j_6_2160_24 j_6_2184_24
theorem j_6_2208_48 : span (Z 6) 48 2208 = true := @span_join (Z 6) 24 2208 24 j_6_2208_24 j_6_2232_24
theorem j_6_2256_48 : span (Z 6) 48 2256 = true := @span_join (Z 6) 24 2256 24 j_6_2256_24 j_6_2280_24
theorem j_6_2304_48 : span (Z 6) 48 2304 = true := @span_join (Z 6) 24 2304 24 j_6_2304_24 j_6_2328_24
theorem j_6_2352_48 : span (Z 6) 48 2352 = true := @span_join (Z 6) 24 2352 24 j_6_2352_24 j_6_2376_24
theorem j_6_2400_48 : span (Z 6) 48 2400 = true := @span_join (Z 6) 24 2400 24 j_6_2400_24 j_6_2424_24
theorem j_6_2448_48 : span (Z 6) 48 2448 = true := @span_join (Z 6) 24 2448 24 j_6_2448_24 j_6_2472_24
theorem j_6_2496_48 : span (Z 6) 48 2496 = true := @span_join (Z 6) 24 2496 24 j_6_2496_24 j_6_2520_24
theorem j_6_2544_48 : span (Z 6) 48 2544 = true := @span_join (Z 6) 24 2544 24 j_6_2544_24 j_6_2568_24
theorem j_6_2592_48 : span (Z 6) 48 2592 = true := @span_join (Z 6) 24 2592 24 j_6_2592_24 j_6_2616_24
theorem j_6_2640_48 : span (Z 6) 48 2640 = true := @span_join (Z 6) 24 2640 24 j_6_2640_24 j_6_2664_24
theorem j_6_2688_48 : span (Z 6) 48 2688 = true := @span_join (Z 6) 24 2688 24 j_6_2688_24 j_6_2712_24
theorem j_6_2736_48 : span (Z 6) 48 2736 = true := @span_join (Z 6) 24 2736 24 j_6_2736_24 j_6_2760_24
theorem j_6_2784_48 : span (Z 6) 48 2784 = true := @span_join (Z 6) 24 2784 24 j_6_2784_24 j_6_2808_24
theorem j_6_2832_48 : span (Z 6) 48 2832 = true := @span_join (Z 6) 24 2832 24 j_6_2832_24 j_6_2856_24
theorem j_6_2880_48 : span (Z 6) 48 2880 = true := @span_join (Z 6) 24 2880 24 j_6_2880_24 j_6_2904_24
theorem j_6_2928_48 : span (Z 6) 48 2928 = true := @span_join (Z 6) 24 2928 24 j_6_2928_24 j_6_2952_24
theorem j_6_2976_48 : span (Z 6) 48 2976 = true := @span_join (Z 6) 24 2976 24 j_6_2976_24 j_6_3000_24
theorem j_6_3024_48 : span (Z 6) 48 3024 = true := @span_join (Z 6) 24 3024 24 j_6_3024_24 j_6_3048_24
theorem j_6_3072_48 : span (Z 6) 48 3072 = true := @span_join (Z 6) 24 3072 24 j_6_3072_24 j_6_3096_24
theorem j_6_3120_48 : span (Z 6) 48 3120 = true := @span_join (Z 6) 24 3120 24 j_6_3120_24 j_6_3144_24
theorem j_6_3168_48 : span (Z 6) 48 3168 = true := @span_join (Z 6) 24 3168 24 j_6_3168_24 j_6_3192_24
theorem j_6_3216_48 : span (Z 6) 48 3216 = true := @span_join (Z 6) 24 3216 24 j_6_3216_24 j_6_3240_24
theorem j_6_3264_48 : span (Z 6) 48 3264 = true := @span_join (Z 6) 24 3264 24 j_6_3264_24 j_6_3288_24
theorem j_6_3312_48 : span (Z 6) 48 3312 = true := @span_join (Z 6) 24 3312 24 j_6_3312_24 j_6_3336_24
theorem j_6_3360_48 : span (Z 6) 48 3360 = true := @span_join (Z 6) 24 3360 24 j_6_3360_24 j_6_3384_24
theorem j_6_3408_48 : span (Z 6) 48 3408 = true := @span_join (Z 6) 24 3408 24 j_6_3408_24 j_6_3432_24
theorem j_6_3456_48 : span (Z 6) 48 3456 = true := @span_join (Z 6) 24 3456 24 j_6_3456_24 j_6_3480_24
theorem j_6_3504_48 : span (Z 6) 48 3504 = true := @span_join (Z 6) 24 3504 24 j_6_3504_24 j_6_3528_24
theorem j_6_3552_48 : span (Z 6) 48 3552 = true := @span_join (Z 6) 24 3552 24 j_6_3552_24 j_6_3576_24
theorem j_6_3600_48 : span (Z 6) 48 3600 = true := @span_join (Z 6) 24 3600 24 j_6_3600_24 j_6_3624_24
theorem j_6_3648_48 : span (Z 6) 48 3648 = true := @span_join (Z 6) 24 3648 24 j_6_3648_24 j_6_3672_24
theorem j_6_3696_48 : span (Z 6) 48 3696 = true := @span_join (Z 6) 24 3696 24 j_6_3696_24 j_6_3720_24
theorem j_6_3744_48 : span (Z 6) 48 3744 = true := @span_join (Z 6) 24 3744 24 j_6_3744_24 j_6_3768_24
theorem j_6_3792_48 : span (Z 6) 48 3792 = true := @span_join (Z 6) 24 3792 24 j_6_3792_24 j_6_3816_24
theorem j_6_3840_48 : span (Z 6) 48 3840 = true := @span_join (Z 6) 24 3840 24 j_6_3840_24 j_6_3864_24
theorem j_6_3888_48 : span (Z 6) 48 3888 = true := @span_join (Z 6) 24 3888 24 j_6_3888_24 j_6_3912_24
theorem j_6_3936_48 : span (Z 6) 48 3936 = true := @span_join (Z 6) 24 3936 24 j_6_3936_24 j_6_3960_24
theorem j_6_3984_48 : span (Z 6) 48 3984 = true := @span_join (Z 6) 24 3984 24 j_6_3984_24 j_6_4008_24
theorem j_6_4032_48 : span (Z 6) 48 4032 = true := @span_join (Z 6) 24 4032 24 j_6_4032_24 j_6_4056_24
theorem j_6_4080_48 : span (Z 6) 48 4080 = true := @span_join (Z 6) 24 4080 24 j_6_4080_24 j_6_4104_24
theorem j_6_4128_48 : span (Z 6) 48 4128 = true := @span_join (Z 6) 24 4128 24 j_6_4128_24 j_6_4152_24
theorem j_6_4176_48 : span (Z 6) 48 4176 = true := @span_join (Z 6) 24 4176 24 j_6_4176_24 j_6_4200_24
theorem j_6_4224_48 : span (Z 6) 48 4224 = true := @span_join (Z 6) 24 4224 24 j_6_4224_24 j_6_4248_24
theorem j_6_4272_48 : span (Z 6) 48 4272 = true := @span_join (Z 6) 24 4272 24 j_6_4272_24 j_6_4296_24
theorem j_6_4320_48 : span (Z 6) 48 4320 = true := @span_join (Z 6) 24 4320 24 j_6_4320_24 j_6_4344_24
theorem j_6_4368_48 : span (Z 6) 48 4368 = true := @span_join (Z 6) 24 4368 24 j_6_4368_24 j_6_4392_24
theorem j_6_4416_48 : span (Z 6) 48 4416 = true := @span_join (Z 6) 24 4416 24 j_6_4416_24 j_6_4440_24
theorem j_6_4464_48 : span (Z 6) 48 4464 = true := @span_join (Z 6) 24 4464 24 j_6_4464_24 j_6_4488_24
theorem j_6_4512_48 : span (Z 6) 48 4512 = true := @span_join (Z 6) 24 4512 24 j_6_4512_24 j_6_4536_24
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 j_6_576_48 j_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 j_6_672_48 j_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 j_6_768_48 j_6_816_48
theorem j_6_864_96 : span (Z 6) 96 864 = true := @span_join (Z 6) 48 864 48 j_6_864_48 j_6_912_48
theorem j_6_960_96 : span (Z 6) 96 960 = true := @span_join (Z 6) 48 960 48 j_6_960_48 j_6_1008_48
theorem j_6_1056_96 : span (Z 6) 96 1056 = true := @span_join (Z 6) 48 1056 48 j_6_1056_48 j_6_1104_48
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 j_6_1152_48 j_6_1200_48
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 j_6_1248_48 j_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 j_6_1344_48 j_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 j_6_1440_48 j_6_1488_48
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 j_6_1536_48 j_6_1584_48
theorem j_6_1632_96 : span (Z 6) 96 1632 = true := @span_join (Z 6) 48 1632 48 j_6_1632_48 j_6_1680_48
theorem j_6_1728_96 : span (Z 6) 96 1728 = true := @span_join (Z 6) 48 1728 48 j_6_1728_48 j_6_1776_48
theorem j_6_1824_96 : span (Z 6) 96 1824 = true := @span_join (Z 6) 48 1824 48 j_6_1824_48 j_6_1872_48
theorem j_6_1920_96 : span (Z 6) 96 1920 = true := @span_join (Z 6) 48 1920 48 j_6_1920_48 j_6_1968_48
theorem j_6_2016_96 : span (Z 6) 96 2016 = true := @span_join (Z 6) 48 2016 48 j_6_2016_48 j_6_2064_48
theorem j_6_2112_96 : span (Z 6) 96 2112 = true := @span_join (Z 6) 48 2112 48 j_6_2112_48 j_6_2160_48
theorem j_6_2208_96 : span (Z 6) 96 2208 = true := @span_join (Z 6) 48 2208 48 j_6_2208_48 j_6_2256_48
theorem j_6_2304_96 : span (Z 6) 96 2304 = true := @span_join (Z 6) 48 2304 48 j_6_2304_48 j_6_2352_48
theorem j_6_2400_96 : span (Z 6) 96 2400 = true := @span_join (Z 6) 48 2400 48 j_6_2400_48 j_6_2448_48
theorem j_6_2496_96 : span (Z 6) 96 2496 = true := @span_join (Z 6) 48 2496 48 j_6_2496_48 j_6_2544_48
theorem j_6_2592_96 : span (Z 6) 96 2592 = true := @span_join (Z 6) 48 2592 48 j_6_2592_48 j_6_2640_48
theorem j_6_2688_96 : span (Z 6) 96 2688 = true := @span_join (Z 6) 48 2688 48 j_6_2688_48 j_6_2736_48
theorem j_6_2784_96 : span (Z 6) 96 2784 = true := @span_join (Z 6) 48 2784 48 j_6_2784_48 j_6_2832_48
theorem j_6_2880_96 : span (Z 6) 96 2880 = true := @span_join (Z 6) 48 2880 48 j_6_2880_48 j_6_2928_48
theorem j_6_2976_96 : span (Z 6) 96 2976 = true := @span_join (Z 6) 48 2976 48 j_6_2976_48 j_6_3024_48
theorem j_6_3072_96 : span (Z 6) 96 3072 = true := @span_join (Z 6) 48 3072 48 j_6_3072_48 j_6_3120_48
theorem j_6_3168_96 : span (Z 6) 96 3168 = true := @span_join (Z 6) 48 3168 48 j_6_3168_48 j_6_3216_48
theorem j_6_3264_96 : span (Z 6) 96 3264 = true := @span_join (Z 6) 48 3264 48 j_6_3264_48 j_6_3312_48
theorem j_6_3360_96 : span (Z 6) 96 3360 = true := @span_join (Z 6) 48 3360 48 j_6_3360_48 j_6_3408_48
theorem j_6_3456_96 : span (Z 6) 96 3456 = true := @span_join (Z 6) 48 3456 48 j_6_3456_48 j_6_3504_48
theorem j_6_3552_96 : span (Z 6) 96 3552 = true := @span_join (Z 6) 48 3552 48 j_6_3552_48 j_6_3600_48
theorem j_6_3648_96 : span (Z 6) 96 3648 = true := @span_join (Z 6) 48 3648 48 j_6_3648_48 j_6_3696_48
theorem j_6_3744_96 : span (Z 6) 96 3744 = true := @span_join (Z 6) 48 3744 48 j_6_3744_48 j_6_3792_48
theorem j_6_3840_96 : span (Z 6) 96 3840 = true := @span_join (Z 6) 48 3840 48 j_6_3840_48 j_6_3888_48
theorem j_6_3936_96 : span (Z 6) 96 3936 = true := @span_join (Z 6) 48 3936 48 j_6_3936_48 j_6_3984_48
theorem j_6_4032_96 : span (Z 6) 96 4032 = true := @span_join (Z 6) 48 4032 48 j_6_4032_48 j_6_4080_48
theorem j_6_4128_96 : span (Z 6) 96 4128 = true := @span_join (Z 6) 48 4128 48 j_6_4128_48 j_6_4176_48
theorem j_6_4224_96 : span (Z 6) 96 4224 = true := @span_join (Z 6) 48 4224 48 j_6_4224_48 j_6_4272_48
theorem j_6_4320_96 : span (Z 6) 96 4320 = true := @span_join (Z 6) 48 4320 48 j_6_4320_48 j_6_4368_48
theorem j_6_4416_96 : span (Z 6) 96 4416 = true := @span_join (Z 6) 48 4416 48 j_6_4416_48 j_6_4464_48
theorem j_6_4512_50 : span (Z 6) 50 4512 = true := @span_join (Z 6) 48 4512 2 j_6_4512_48 h_6_4560_2
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_576_192 : span (Z 6) 192 576 = true := @span_join (Z 6) 96 576 96 j_6_576_96 j_6_672_96
theorem j_6_768_192 : span (Z 6) 192 768 = true := @span_join (Z 6) 96 768 96 j_6_768_96 j_6_864_96
theorem j_6_960_192 : span (Z 6) 192 960 = true := @span_join (Z 6) 96 960 96 j_6_960_96 j_6_1056_96
theorem j_6_1152_192 : span (Z 6) 192 1152 = true := @span_join (Z 6) 96 1152 96 j_6_1152_96 j_6_1248_96
theorem j_6_1344_192 : span (Z 6) 192 1344 = true := @span_join (Z 6) 96 1344 96 j_6_1344_96 j_6_1440_96
theorem j_6_1536_192 : span (Z 6) 192 1536 = true := @span_join (Z 6) 96 1536 96 j_6_1536_96 j_6_1632_96
theorem j_6_1728_192 : span (Z 6) 192 1728 = true := @span_join (Z 6) 96 1728 96 j_6_1728_96 j_6_1824_96
theorem j_6_1920_192 : span (Z 6) 192 1920 = true := @span_join (Z 6) 96 1920 96 j_6_1920_96 j_6_2016_96
theorem j_6_2112_192 : span (Z 6) 192 2112 = true := @span_join (Z 6) 96 2112 96 j_6_2112_96 j_6_2208_96
theorem j_6_2304_192 : span (Z 6) 192 2304 = true := @span_join (Z 6) 96 2304 96 j_6_2304_96 j_6_2400_96
theorem j_6_2496_192 : span (Z 6) 192 2496 = true := @span_join (Z 6) 96 2496 96 j_6_2496_96 j_6_2592_96
theorem j_6_2688_192 : span (Z 6) 192 2688 = true := @span_join (Z 6) 96 2688 96 j_6_2688_96 j_6_2784_96
theorem j_6_2880_192 : span (Z 6) 192 2880 = true := @span_join (Z 6) 96 2880 96 j_6_2880_96 j_6_2976_96
theorem j_6_3072_192 : span (Z 6) 192 3072 = true := @span_join (Z 6) 96 3072 96 j_6_3072_96 j_6_3168_96
theorem j_6_3264_192 : span (Z 6) 192 3264 = true := @span_join (Z 6) 96 3264 96 j_6_3264_96 j_6_3360_96
theorem j_6_3456_192 : span (Z 6) 192 3456 = true := @span_join (Z 6) 96 3456 96 j_6_3456_96 j_6_3552_96
theorem j_6_3648_192 : span (Z 6) 192 3648 = true := @span_join (Z 6) 96 3648 96 j_6_3648_96 j_6_3744_96
theorem j_6_3840_192 : span (Z 6) 192 3840 = true := @span_join (Z 6) 96 3840 96 j_6_3840_96 j_6_3936_96
theorem j_6_4032_192 : span (Z 6) 192 4032 = true := @span_join (Z 6) 96 4032 96 j_6_4032_96 j_6_4128_96
theorem j_6_4224_192 : span (Z 6) 192 4224 = true := @span_join (Z 6) 96 4224 96 j_6_4224_96 j_6_4320_96
theorem j_6_4416_146 : span (Z 6) 146 4416 = true := @span_join (Z 6) 96 4416 50 j_6_4416_96 j_6_4512_50
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_384 : span (Z 6) 384 1920 = true := @span_join (Z 6) 192 1920 192 j_6_1920_192 j_6_2112_192
theorem j_6_2304_384 : span (Z 6) 384 2304 = true := @span_join (Z 6) 192 2304 192 j_6_2304_192 j_6_2496_192
theorem j_6_2688_384 : span (Z 6) 384 2688 = true := @span_join (Z 6) 192 2688 192 j_6_2688_192 j_6_2880_192
theorem j_6_3072_384 : span (Z 6) 384 3072 = true := @span_join (Z 6) 192 3072 192 j_6_3072_192 j_6_3264_192
theorem j_6_3456_384 : span (Z 6) 384 3456 = true := @span_join (Z 6) 192 3456 192 j_6_3456_192 j_6_3648_192
theorem j_6_3840_384 : span (Z 6) 384 3840 = true := @span_join (Z 6) 192 3840 192 j_6_3840_192 j_6_4032_192
theorem j_6_4224_338 : span (Z 6) 338 4224 = true := @span_join (Z 6) 192 4224 146 j_6_4224_192 j_6_4416_146
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_2304_768 : span (Z 6) 768 2304 = true := @span_join (Z 6) 384 2304 384 j_6_2304_384 j_6_2688_384
theorem j_6_3072_768 : span (Z 6) 768 3072 = true := @span_join (Z 6) 384 3072 384 j_6_3072_384 j_6_3456_384
theorem j_6_3840_722 : span (Z 6) 722 3840 = true := @span_join (Z 6) 384 3840 338 j_6_3840_384 j_6_4224_338
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_1536 : span (Z 6) 1536 1536 = true := @span_join (Z 6) 768 1536 768 j_6_1536_768 j_6_2304_768
theorem j_6_3072_1490 : span (Z 6) 1490 3072 = true := @span_join (Z 6) 768 3072 722 j_6_3072_768 j_6_3840_722
theorem j_6_0_3072 : span (Z 6) 3072 0 = true := @span_join (Z 6) 1536 0 1536 j_6_0_1536 j_6_1536_1536
theorem j_6_0_4562 : span (Z 6) 4562 0 = true := @span_join (Z 6) 3072 0 1490 j_6_0_3072 j_6_3072_1490
theorem z_6 : span (Z 6) 4562 0 = true := j_6_0_4562
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
theorem h_7_36_12 : span (Z 7) 12 36 = true := by decide +kernel
theorem h_7_48_12 : span (Z 7) 12 48 = true := by decide +kernel
theorem h_7_60_12 : span (Z 7) 12 60 = true := by decide +kernel
theorem h_7_72_12 : span (Z 7) 12 72 = true := by decide +kernel
theorem h_7_84_12 : span (Z 7) 12 84 = true := by decide +kernel
theorem h_7_96_12 : span (Z 7) 12 96 = true := by decide +kernel
theorem h_7_108_12 : span (Z 7) 12 108 = true := by decide +kernel
theorem h_7_120_12 : span (Z 7) 12 120 = true := by decide +kernel
theorem h_7_132_12 : span (Z 7) 12 132 = true := by decide +kernel
theorem h_7_144_12 : span (Z 7) 12 144 = true := by decide +kernel
theorem h_7_156_12 : span (Z 7) 12 156 = true := by decide +kernel
theorem h_7_168_12 : span (Z 7) 12 168 = true := by decide +kernel
theorem h_7_180_12 : span (Z 7) 12 180 = true := by decide +kernel
theorem h_7_192_12 : span (Z 7) 12 192 = true := by decide +kernel
theorem h_7_204_12 : span (Z 7) 12 204 = true := by decide +kernel
theorem h_7_216_12 : span (Z 7) 12 216 = true := by decide +kernel
theorem h_7_228_12 : span (Z 7) 12 228 = true := by decide +kernel
theorem h_7_240_12 : span (Z 7) 12 240 = true := by decide +kernel
theorem h_7_252_12 : span (Z 7) 12 252 = true := by decide +kernel
theorem h_7_264_12 : span (Z 7) 12 264 = true := by decide +kernel
theorem h_7_276_12 : span (Z 7) 12 276 = true := by decide +kernel
theorem h_7_288_12 : span (Z 7) 12 288 = true := by decide +kernel
theorem h_7_300_12 : span (Z 7) 12 300 = true := by decide +kernel
theorem h_7_312_12 : span (Z 7) 12 312 = true := by decide +kernel
theorem h_7_324_12 : span (Z 7) 12 324 = true := by decide +kernel
theorem h_7_336_12 : span (Z 7) 12 336 = true := by decide +kernel
theorem h_7_348_12 : span (Z 7) 12 348 = true := by decide +kernel
theorem h_7_360_12 : span (Z 7) 12 360 = true := by decide +kernel
theorem h_7_372_12 : span (Z 7) 12 372 = true := by decide +kernel
theorem h_7_384_12 : span (Z 7) 12 384 = true := by decide +kernel
theorem h_7_396_12 : span (Z 7) 12 396 = true := by decide +kernel
theorem h_7_408_12 : span (Z 7) 12 408 = true := by decide +kernel
theorem h_7_420_12 : span (Z 7) 12 420 = true := by decide +kernel
theorem h_7_432_12 : span (Z 7) 12 432 = true := by decide +kernel
theorem h_7_444_12 : span (Z 7) 12 444 = true := by decide +kernel
theorem h_7_456_12 : span (Z 7) 12 456 = true := by decide +kernel
theorem h_7_468_12 : span (Z 7) 12 468 = true := by decide +kernel
theorem h_7_480_12 : span (Z 7) 12 480 = true := by decide +kernel
theorem h_7_492_12 : span (Z 7) 12 492 = true := by decide +kernel
theorem h_7_504_12 : span (Z 7) 12 504 = true := by decide +kernel
theorem h_7_516_12 : span (Z 7) 12 516 = true := by decide +kernel
theorem h_7_528_12 : span (Z 7) 12 528 = true := by decide +kernel
theorem h_7_540_12 : span (Z 7) 12 540 = true := by decide +kernel
theorem h_7_552_12 : span (Z 7) 12 552 = true := by decide +kernel
theorem h_7_564_12 : span (Z 7) 12 564 = true := by decide +kernel
theorem h_7_576_12 : span (Z 7) 12 576 = true := by decide +kernel
theorem h_7_588_12 : span (Z 7) 12 588 = true := by decide +kernel
theorem h_7_600_12 : span (Z 7) 12 600 = true := by decide +kernel
theorem h_7_612_12 : span (Z 7) 12 612 = true := by decide +kernel
theorem h_7_624_12 : span (Z 7) 12 624 = true := by decide +kernel
theorem h_7_636_12 : span (Z 7) 12 636 = true := by decide +kernel
theorem h_7_648_12 : span (Z 7) 12 648 = true := by decide +kernel
theorem h_7_660_12 : span (Z 7) 12 660 = true := by decide +kernel
theorem h_7_672_12 : span (Z 7) 12 672 = true := by decide +kernel
theorem h_7_684_12 : span (Z 7) 12 684 = true := by decide +kernel
theorem h_7_696_12 : span (Z 7) 12 696 = true := by decide +kernel
theorem h_7_708_12 : span (Z 7) 12 708 = true := by decide +kernel
theorem h_7_720_12 : span (Z 7) 12 720 = true := by decide +kernel
theorem h_7_732_12 : span (Z 7) 12 732 = true := by decide +kernel
theorem h_7_744_12 : span (Z 7) 12 744 = true := by decide +kernel
theorem h_7_756_12 : span (Z 7) 12 756 = true := by decide +kernel
theorem h_7_768_12 : span (Z 7) 12 768 = true := by decide +kernel
theorem h_7_780_12 : span (Z 7) 12 780 = true := by decide +kernel
theorem h_7_792_12 : span (Z 7) 12 792 = true := by decide +kernel
theorem h_7_804_12 : span (Z 7) 12 804 = true := by decide +kernel
theorem h_7_816_12 : span (Z 7) 12 816 = true := by decide +kernel
theorem h_7_828_12 : span (Z 7) 12 828 = true := by decide +kernel
theorem h_7_840_12 : span (Z 7) 12 840 = true := by decide +kernel
theorem h_7_852_12 : span (Z 7) 12 852 = true := by decide +kernel
theorem h_7_864_12 : span (Z 7) 12 864 = true := by decide +kernel
theorem h_7_876_12 : span (Z 7) 12 876 = true := by decide +kernel
theorem h_7_888_12 : span (Z 7) 12 888 = true := by decide +kernel
theorem h_7_900_12 : span (Z 7) 12 900 = true := by decide +kernel
theorem h_7_912_12 : span (Z 7) 12 912 = true := by decide +kernel
theorem h_7_924_12 : span (Z 7) 12 924 = true := by decide +kernel
theorem h_7_936_12 : span (Z 7) 12 936 = true := by decide +kernel
theorem h_7_948_12 : span (Z 7) 12 948 = true := by decide +kernel
theorem h_7_960_12 : span (Z 7) 12 960 = true := by decide +kernel
theorem h_7_972_12 : span (Z 7) 12 972 = true := by decide +kernel
theorem h_7_984_12 : span (Z 7) 12 984 = true := by decide +kernel
theorem h_7_996_12 : span (Z 7) 12 996 = true := by decide +kernel
theorem h_7_1008_12 : span (Z 7) 12 1008 = true := by decide +kernel
theorem h_7_1020_12 : span (Z 7) 12 1020 = true := by decide +kernel
theorem h_7_1032_12 : span (Z 7) 12 1032 = true := by decide +kernel
theorem h_7_1044_12 : span (Z 7) 12 1044 = true := by decide +kernel
theorem h_7_1056_12 : span (Z 7) 12 1056 = true := by decide +kernel
theorem h_7_1068_12 : span (Z 7) 12 1068 = true := by decide +kernel
theorem h_7_1080_12 : span (Z 7) 12 1080 = true := by decide +kernel
theorem h_7_1092_12 : span (Z 7) 12 1092 = true := by decide +kernel
theorem h_7_1104_12 : span (Z 7) 12 1104 = true := by decide +kernel
theorem h_7_1116_11 : span (Z 7) 11 1116 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_24 : span (Z 7) 24 24 = true := @span_join (Z 7) 12 24 12 h_7_24_12 h_7_36_12
theorem j_7_48_24 : span (Z 7) 24 48 = true := @span_join (Z 7) 12 48 12 h_7_48_12 h_7_60_12
theorem j_7_72_24 : span (Z 7) 24 72 = true := @span_join (Z 7) 12 72 12 h_7_72_12 h_7_84_12
theorem j_7_96_24 : span (Z 7) 24 96 = true := @span_join (Z 7) 12 96 12 h_7_96_12 h_7_108_12
theorem j_7_120_24 : span (Z 7) 24 120 = true := @span_join (Z 7) 12 120 12 h_7_120_12 h_7_132_12
theorem j_7_144_24 : span (Z 7) 24 144 = true := @span_join (Z 7) 12 144 12 h_7_144_12 h_7_156_12
theorem j_7_168_24 : span (Z 7) 24 168 = true := @span_join (Z 7) 12 168 12 h_7_168_12 h_7_180_12
theorem j_7_192_24 : span (Z 7) 24 192 = true := @span_join (Z 7) 12 192 12 h_7_192_12 h_7_204_12
theorem j_7_216_24 : span (Z 7) 24 216 = true := @span_join (Z 7) 12 216 12 h_7_216_12 h_7_228_12
theorem j_7_240_24 : span (Z 7) 24 240 = true := @span_join (Z 7) 12 240 12 h_7_240_12 h_7_252_12
theorem j_7_264_24 : span (Z 7) 24 264 = true := @span_join (Z 7) 12 264 12 h_7_264_12 h_7_276_12
theorem j_7_288_24 : span (Z 7) 24 288 = true := @span_join (Z 7) 12 288 12 h_7_288_12 h_7_300_12
theorem j_7_312_24 : span (Z 7) 24 312 = true := @span_join (Z 7) 12 312 12 h_7_312_12 h_7_324_12
theorem j_7_336_24 : span (Z 7) 24 336 = true := @span_join (Z 7) 12 336 12 h_7_336_12 h_7_348_12
theorem j_7_360_24 : span (Z 7) 24 360 = true := @span_join (Z 7) 12 360 12 h_7_360_12 h_7_372_12
theorem j_7_384_24 : span (Z 7) 24 384 = true := @span_join (Z 7) 12 384 12 h_7_384_12 h_7_396_12
theorem j_7_408_24 : span (Z 7) 24 408 = true := @span_join (Z 7) 12 408 12 h_7_408_12 h_7_420_12
theorem j_7_432_24 : span (Z 7) 24 432 = true := @span_join (Z 7) 12 432 12 h_7_432_12 h_7_444_12
theorem j_7_456_24 : span (Z 7) 24 456 = true := @span_join (Z 7) 12 456 12 h_7_456_12 h_7_468_12
theorem j_7_480_24 : span (Z 7) 24 480 = true := @span_join (Z 7) 12 480 12 h_7_480_12 h_7_492_12
theorem j_7_504_24 : span (Z 7) 24 504 = true := @span_join (Z 7) 12 504 12 h_7_504_12 h_7_516_12
theorem j_7_528_24 : span (Z 7) 24 528 = true := @span_join (Z 7) 12 528 12 h_7_528_12 h_7_540_12
theorem j_7_552_24 : span (Z 7) 24 552 = true := @span_join (Z 7) 12 552 12 h_7_552_12 h_7_564_12
theorem j_7_576_24 : span (Z 7) 24 576 = true := @span_join (Z 7) 12 576 12 h_7_576_12 h_7_588_12
theorem j_7_600_24 : span (Z 7) 24 600 = true := @span_join (Z 7) 12 600 12 h_7_600_12 h_7_612_12
theorem j_7_624_24 : span (Z 7) 24 624 = true := @span_join (Z 7) 12 624 12 h_7_624_12 h_7_636_12
theorem j_7_648_24 : span (Z 7) 24 648 = true := @span_join (Z 7) 12 648 12 h_7_648_12 h_7_660_12
theorem j_7_672_24 : span (Z 7) 24 672 = true := @span_join (Z 7) 12 672 12 h_7_672_12 h_7_684_12
theorem j_7_696_24 : span (Z 7) 24 696 = true := @span_join (Z 7) 12 696 12 h_7_696_12 h_7_708_12
theorem j_7_720_24 : span (Z 7) 24 720 = true := @span_join (Z 7) 12 720 12 h_7_720_12 h_7_732_12
theorem j_7_744_24 : span (Z 7) 24 744 = true := @span_join (Z 7) 12 744 12 h_7_744_12 h_7_756_12
theorem j_7_768_24 : span (Z 7) 24 768 = true := @span_join (Z 7) 12 768 12 h_7_768_12 h_7_780_12
theorem j_7_792_24 : span (Z 7) 24 792 = true := @span_join (Z 7) 12 792 12 h_7_792_12 h_7_804_12
theorem j_7_816_24 : span (Z 7) 24 816 = true := @span_join (Z 7) 12 816 12 h_7_816_12 h_7_828_12
theorem j_7_840_24 : span (Z 7) 24 840 = true := @span_join (Z 7) 12 840 12 h_7_840_12 h_7_852_12
theorem j_7_864_24 : span (Z 7) 24 864 = true := @span_join (Z 7) 12 864 12 h_7_864_12 h_7_876_12
theorem j_7_888_24 : span (Z 7) 24 888 = true := @span_join (Z 7) 12 888 12 h_7_888_12 h_7_900_12
theorem j_7_912_24 : span (Z 7) 24 912 = true := @span_join (Z 7) 12 912 12 h_7_912_12 h_7_924_12
theorem j_7_936_24 : span (Z 7) 24 936 = true := @span_join (Z 7) 12 936 12 h_7_936_12 h_7_948_12
theorem j_7_960_24 : span (Z 7) 24 960 = true := @span_join (Z 7) 12 960 12 h_7_960_12 h_7_972_12
theorem j_7_984_24 : span (Z 7) 24 984 = true := @span_join (Z 7) 12 984 12 h_7_984_12 h_7_996_12
theorem j_7_1008_24 : span (Z 7) 24 1008 = true := @span_join (Z 7) 12 1008 12 h_7_1008_12 h_7_1020_12
theorem j_7_1032_24 : span (Z 7) 24 1032 = true := @span_join (Z 7) 12 1032 12 h_7_1032_12 h_7_1044_12
theorem j_7_1056_24 : span (Z 7) 24 1056 = true := @span_join (Z 7) 12 1056 12 h_7_1056_12 h_7_1068_12
theorem j_7_1080_24 : span (Z 7) 24 1080 = true := @span_join (Z 7) 12 1080 12 h_7_1080_12 h_7_1092_12
theorem j_7_1104_23 : span (Z 7) 23 1104 = true := @span_join (Z 7) 12 1104 11 h_7_1104_12 h_7_1116_11
theorem j_7_0_48 : span (Z 7) 48 0 = true := @span_join (Z 7) 24 0 24 j_7_0_24 j_7_24_24
theorem j_7_48_48 : span (Z 7) 48 48 = true := @span_join (Z 7) 24 48 24 j_7_48_24 j_7_72_24
theorem j_7_96_48 : span (Z 7) 48 96 = true := @span_join (Z 7) 24 96 24 j_7_96_24 j_7_120_24
theorem j_7_144_48 : span (Z 7) 48 144 = true := @span_join (Z 7) 24 144 24 j_7_144_24 j_7_168_24
theorem j_7_192_48 : span (Z 7) 48 192 = true := @span_join (Z 7) 24 192 24 j_7_192_24 j_7_216_24
theorem j_7_240_48 : span (Z 7) 48 240 = true := @span_join (Z 7) 24 240 24 j_7_240_24 j_7_264_24
theorem j_7_288_48 : span (Z 7) 48 288 = true := @span_join (Z 7) 24 288 24 j_7_288_24 j_7_312_24
theorem j_7_336_48 : span (Z 7) 48 336 = true := @span_join (Z 7) 24 336 24 j_7_336_24 j_7_360_24
theorem j_7_384_48 : span (Z 7) 48 384 = true := @span_join (Z 7) 24 384 24 j_7_384_24 j_7_408_24
theorem j_7_432_48 : span (Z 7) 48 432 = true := @span_join (Z 7) 24 432 24 j_7_432_24 j_7_456_24
theorem j_7_480_48 : span (Z 7) 48 480 = true := @span_join (Z 7) 24 480 24 j_7_480_24 j_7_504_24
theorem j_7_528_48 : span (Z 7) 48 528 = true := @span_join (Z 7) 24 528 24 j_7_528_24 j_7_552_24
theorem j_7_576_48 : span (Z 7) 48 576 = true := @span_join (Z 7) 24 576 24 j_7_576_24 j_7_600_24
theorem j_7_624_48 : span (Z 7) 48 624 = true := @span_join (Z 7) 24 624 24 j_7_624_24 j_7_648_24
theorem j_7_672_48 : span (Z 7) 48 672 = true := @span_join (Z 7) 24 672 24 j_7_672_24 j_7_696_24
theorem j_7_720_48 : span (Z 7) 48 720 = true := @span_join (Z 7) 24 720 24 j_7_720_24 j_7_744_24
theorem j_7_768_48 : span (Z 7) 48 768 = true := @span_join (Z 7) 24 768 24 j_7_768_24 j_7_792_24
theorem j_7_816_48 : span (Z 7) 48 816 = true := @span_join (Z 7) 24 816 24 j_7_816_24 j_7_840_24
theorem j_7_864_48 : span (Z 7) 48 864 = true := @span_join (Z 7) 24 864 24 j_7_864_24 j_7_888_24
theorem j_7_912_48 : span (Z 7) 48 912 = true := @span_join (Z 7) 24 912 24 j_7_912_24 j_7_936_24
theorem j_7_960_48 : span (Z 7) 48 960 = true := @span_join (Z 7) 24 960 24 j_7_960_24 j_7_984_24
theorem j_7_1008_48 : span (Z 7) 48 1008 = true := @span_join (Z 7) 24 1008 24 j_7_1008_24 j_7_1032_24
theorem j_7_1056_48 : span (Z 7) 48 1056 = true := @span_join (Z 7) 24 1056 24 j_7_1056_24 j_7_1080_24
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 j_7_0_48 j_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 j_7_96_48 j_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 j_7_192_48 j_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 j_7_288_48 j_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 j_7_384_48 j_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 j_7_480_48 j_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 j_7_576_48 j_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 j_7_672_48 j_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 j_7_768_48 j_7_816_48
theorem j_7_864_96 : span (Z 7) 96 864 = true := @span_join (Z 7) 48 864 48 j_7_864_48 j_7_912_48
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 j_7_960_48 j_7_1008_48
theorem j_7_1056_71 : span (Z 7) 71 1056 = true := @span_join (Z 7) 48 1056 23 j_7_1056_48 j_7_1104_23
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_167 : span (Z 7) 167 960 = true := @span_join (Z 7) 96 960 71 j_7_960_96 j_7_1056_71
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_359 : span (Z 7) 359 768 = true := @span_join (Z 7) 192 768 167 j_7_768_192 j_7_960_167
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1127 : span (Z 7) 1127 0 = true := @span_join (Z 7) 768 0 359 j_7_0_768 j_7_768_359
theorem z_7 : span (Z 7) 1127 0 = true := j_7_0_1127
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
theorem h_8_36_1 : span (Z 8) 1 36 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_13 : span (Z 8) 13 24 = true := @span_join (Z 8) 12 24 1 h_8_24_12 h_8_36_1
theorem j_8_0_37 : span (Z 8) 37 0 = true := @span_join (Z 8) 24 0 13 j_8_0_24 j_8_24_13
theorem z_8 : span (Z 8) 37 0 = true := j_8_0_37
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 5 fT t → 10 ≤ t := by
  refine prove_base 5 256 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )
end PB.Lf0

end PEqualNP.Outside.PBTest
