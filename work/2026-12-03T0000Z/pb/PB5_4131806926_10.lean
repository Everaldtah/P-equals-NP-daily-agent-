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
def fT : BFn 5 := fun x => (4131806926 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31, 1, 2, 3, 6, 7, 9, 10, 11, 12, 14, 17, 18, 22, 25, 26, 28, 29, 30, 31]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2925ad24b5a4, 0x96b492d6925ad24b, 0x5a496b492d6925ad, 0x24b5a496b492d692, 0x5afffff00001ffff, 0xfffff80000ffffe0, 0x3fffffffff000, 0x1ffffc000000000], fw [0x32d6f65adecb, 0x5bd96b7b2d6f65ad, 0xecb5bd96b7b2d6f6, 0x5adecb5bd96b7b2d, 0x6f7ffff00001ffff, 0xc000000000ffffe0, 0x3ffff80000000, 0x0], fw [0x3c98c79318f2, 0x631e4c63c98c7931, 0x8f2631e4c63c98c7, 0x9318f2631e4c63c9, 0x8c0000000001ffff, 0xffffffffff000000, 0x3fffffffff000, 0x1fffffffff80000], fw [0x3f1f07e3e0fc, 0x7c1f8f83f1f07e3e, 0xfc7c1f8f83f1f07, 0xe3e0fc7c1f8f83f1, 0xf07ffffffffe0000, 0x0, 0x3ffffffffffff, 0xfe00000000000000], fw [0x3fe007fc00ff, 0x801ff003fe007fc0, 0xff801ff003fe007, 0xfc00ff801ff003fe, 0x7fffffffffffff, 0xffffffffffffffff, 0xfffc000000000000, 0x0]]
def NN : ℕ → ℕ
  | 4 => 10
  | 5 => 2251
  | 6 => 5484
  | 7 => 1177
  | 8 => 38
  | 9 => 1
  | _ => 0
def HTl4 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf3e2d68bdee557f6, 0xd1ff129b5e7d628a, 0x5981aa2549ea232c, 0x4383b43b2e86f1a3, 0xb2deb7f03ebbd9c]]
def HTl5 : List ℕ := [fw [0x796711007765497, 0x749c11807498896, 0x72167c1071dce8b, 0x716efbe06f523e2, 0x6e6f3ef06aa635b, 0x67ea3a4066b82fe, 0x63827e00610d7f7, 0x607f46505edf5fd, 0x5daadbd0583a949, 0x5707ff2056c875a, 0x554ee7205331f11, 0x51537df04faa8f3, 0x4c9c33004c51607, 0x48c58ec0485d515, 0x453082b0451ffa3, 0x444e00f0437ee0d, 0x436251404141561, 0x3c6e85003969fb4, 0x35969410352dd77, 0x3517b5003445a35, 0x310ea6c030f687c, 0x2e04baf02e021c9, 0x294560e0282f2f2, 0x27e7cd301dfe79c, 0x1d362d001c5b179, 0x181ba120143abb6, 0x13f1e9b0125bc14, 0x11f383d0110b2f3, 0x10fd70300ff40be, 0xe90557008f9d62, 0x6a0d4900322807, 0x21babd000ccdbf], fw [0xeab3eea0ea145dd, 0xe6582f60e4a0abd, 0xe2bf8e70e2934e0, 0xd7f5c6a0d7c9919, 0xd465ad80d4118ac, 0xd39e1830d2d580c, 0xd2d20ee0cea2b80, 0xc9818f10c7ac496, 0xc43e1fc0c229221, 0xc2223e70c042237, 0xbf1f0840bdb1772, 0xbd80e900bc151c2, 0xb8ebed40b8af1cd, 0xb7afcc20b67fc3c, 0xb624c550b3a3f3d, 0xb0c0e400b05c831, 0xaede01c0ad683fb, 0xaaf8a1c0a9f1da6, 0xa7d2f680a4829fd, 0xa469e250a3c1baa, 0xa36a88f09c6a662, 0x9abb69d096494bf, 0x95f23bb091ad857, 0x913b82508f440e1, 0x8ec77dd08befb9f, 0x8bc964308b877c8, 0x8b6c423086388ad, 0x862777b084ab798, 0x836985c082d0f94, 0x8268bbd07f88f24, 0x7edf6a607e6cf18, 0x7d72c2507979309], fw [0x165ec80c1649340f, 0x1622edbd161fbd7e, 0x1614a792160dbe72, 0x15ebc8cf15a4901d, 0x152ae1f814f4b9f1, 0x14e3719614b5ae2e, 0x149ecbab1487a1bf, 0x147a4dcf141883d3, 0x1417654a140a8c7d, 0x13e861c413b01794, 0x139143e41371ef09, 0x12ce56ff12aa0105, 0x1297daa912966cea, 0x12925d511290b3f1, 0x1288095712527dc5, 0x124bf9ee11d0a7fa, 0x11c93f0711b53743, 0x11326404111eaf2e, 0x1116120811118369, 0x10f83f4510ef5f3c, 0x10de347e10c771eb, 0x10c1989310aa071c, 0x108f275310896f8a, 0x107d80d710515bed, 0x1035f7a210352309, 0x102eeac310284dc7, 0xff10e950fcb2582, 0xfa702ed0fa31346, 0xf7c77940f75b79a, 0xf15fecd0f06691f, 0xef10db10eef6c0e, 0xec2071a0eb9d4b5], fw [0x1e4de3b41e3c84e3, 0x1e2eff211e278828, 0x1e19e9c31e12aa81, 0x1df0f6f81da62db7, 0x1d99afda1d966d2c, 0x1d90e2121d530210, 0x1d4c80251d49a9f4, 0x1d42bdc91d3cba2c, 0x1d1061c71cf86501, 0x1cd7e1751cb3bf73, 0x1ca4a96b1ca321a6, 0x1c5b1a741c3382e7, 0x1c10b4801c0239c7, 0x1bf758c91be542fa, 0x1bc64e071b99e642, 0x1b8fa6e71b4e8bee, 0x1b2ec9301a9c5b97, 0x1a9050b51a833481, 0x1a79547e1a73c10f, 0x1a36d42f19e48ec3, 0x19222c4518ffcb3c, 0x18f46d5718eeb091, 0x18e1d26118d44c9f, 0x18ccd5a618ab6216, 0x18aace2b18852e61, 0x183965321824960c, 0x1798cf9b1784ca3c, 0x176103841731be54, 0x1719ae2d1716c4d6, 0x1700f9b216e8be0b, 0x16e2b83e16dda81f, 0x16c356a416a19f87], fw [0x251584402507b578, 0x24d459a22492b250, 0x247b7dd2242d4fcc, 0x23f4b8e723e43030, 0x23acddbe2387571b, 0x236be110235895e4, 0x23554034233ecb83, 0x2338845323341008, 0x232526ea23036192, 0x22d1cd9822ceea86, 0x22cdd5d722c23da4, 0x22bd7e1a22af3535, 0x2281bdfc2278ac71, 0x2253ce30223fbbd4, 0x222dc164222399ab, 0x2210bc5321f93d17, 0x21d606ee21c99561, 0x21a7592321a7141d, 0x219d6d0121576115, 0x21546cb8214956cc, 0x2142d2f520e3fb1d, 0x20d74c1e20d5b0bf, 0x208b77a5203b2d10, 0x201bd9aa2009a207, 0x1fe88b781fc2499a, 0x1fb8bf431fb681f1, 0x1f96ccd31f66e1d8, 0x1f4ba5581f319767, 0x1f1c8cbb1f053c13, 0x1edf9cd71ec8421f, 0x1eb584151e751e17, 0x1e6c211f1e66fc1f], fw [0x2d1c164a2cf9ac90, 0x2ce45b1e2cbc6c71, 0x2caef04a2ca28dcd, 0x2c8db7982c79011d, 0x2c1e857a2c092189, 0x2c0670042b937a2a, 0x2b9250bf2b8957cd, 0x2b4290f92b347e18, 0x2b04de882ab7874b, 0x2a905b322a689359, 0x2a6147fe2a51de1f, 0x2a4167b62a412451, 0x29f957e029f8e184, 0x29efed1629ea4685, 0x29d63e8d299216a6, 0x294bd9e72939be2b, 0x29372fea29256ead, 0x291da028290cde51, 0x28c1201728bb51b1, 0x28ae208528aa49ad, 0x288772da287e592e, 0x28696dbd27ff19f7, 0x27d35ef327cf445b, 0x2793d5d6279381db, 0x276413ae274e4431, 0x270527dd26f9198a, 0x26c8f31726badc7b, 0x26b460af268f7dd3, 0x2657dc8b262ea54b, 0x2602a1f425c6b52d, 0x25ba3a9b2565a4be, 0x254affb2252956a8], fw [0x336c6ab23364243f, 0x335bb85933387c69, 0x332bc9973316d03d, 0x32ef7b8132dd895a, 0x32b1ebc6326e6097, 0x326e3b92326ac8a4, 0x32563d2e322c2301, 0x321ed303320cca5a, 0x31e8eb3931b1b7d1, 0x31a56431319048ce, 0x3169062b315301ec, 0x3107c1a630fb5430, 0x30eab46a309dfb73, 0x309a53f8307d5b04, 0x3064e924305cfc7c, 0x2fef00df2fdd1461, 0x2fd9c6db2fbbfa80, 0x2fac90a12f8c7811, 0x2f4f9d182f2adf84, 0x2f294f502f069ccf, 0x2efe60fd2eeecb12, 0x2eecd1412eb26b5c, 0x2e8da5da2e5f43bc, 0x2e3cdd302e0f69eb, 0x2e08e1402df567be, 0x2dddc9e72dd53460, 0x2dac5d1c2d9b325e, 0x2d96ac1f2d89d85d, 0x2d6f103f2d59cc79, 0x2d54449d2d5042db, 0x2d3a99332d2dec51, 0x2d2735d32d2097e2], fw [0x3d1d9a733cd0d7cd, 0x3c6088193c51623c, 0x3c42e1c63c1b9ffd, 0x3bd7a5d03ba3eec0, 0x3b53a7463af5e7cd, 0x3aecc94a3ae01c68, 0x3ab825163a968b35, 0x3a8905783a7362e7, 0x3a4b2b513a44461a, 0x3a2d9f3e39cccb35, 0x39b93f4639875afc, 0x39671d35394b363c, 0x393046d03928d6f5, 0x38f03eb938ee122b, 0x38e513bb3873d16e, 0x384978943842f4bd, 0x383923a237df6710, 0x378407f8377f9d40, 0x37657b9d3741acf0, 0x36e83a7236e00230, 0x36df6e6236c1802f, 0x367d7ffc36592964, 0x3630894535de0c4f, 0x35c9cbeb351643c5, 0x34cdd29b34ccf6ab, 0x34bdd89434b1637d, 0x34978bd73484de51, 0x348146b23472024f, 0x345665b03445ba7a, 0x34425f8a341784ed, 0x33cf5d0433c9ed67, 0x33c9df7f33868eb0], fw [0x4481655444626f1f, 0x444879eb4424edf3, 0x43cf0a8443b6e4e9, 0x43a300c8438882ae, 0x431f0f004315acea, 0x430df8bc4304defb, 0x427f26c242610fcc, 0x4242d8ac4241030b, 0x42326dcb422b8a4f, 0x4222a29e4208b656, 0x41e9188f41e65488, 0x41c2a56b419a9f2a, 0x4176f5f7412f73f0, 0x412de96340fe7bc8, 0x40fe385440f28752, 0x40ba1e74409f1fb5, 0x406f4fbf40686f62, 0x4051eee0404e0c82, 0x40357a98402fcc6c, 0x400a48833fe16b3a, 0x3fdfb1c93fc671e6, 0x3fa95bdc3f9a5734, 0x3f952e383f82df4e, 0x3f7b8b8a3eecf55f, 0x3ebba82b3eb16927, 0x3ea2197e3e61924c, 0x3e53eaaf3e4c840f, 0x3e14d9573e1035f9, 0x3e0a6eb83df976f0, 0x3d92cc8d3d8c580f, 0x3d8b8fa13d827eea, 0x3d665d833d368949], fw [0x4b6fbfef4b3d740b, 0x4b27de174b1c419c, 0x4ae878c24adde89b, 0x4ad9c02e4acfca8a, 0x4aa5ddb34a9fd7e6, 0x4a9ac7c74a6f4e40, 0x4a6d8aa24a41e91c, 0x4a35552a4a25a69f, 0x4a18deb549fdeb02, 0x49df2adb4929024f, 0x491782ed49006e04, 0x48d4614b48a1abee, 0x4820664b48155165, 0x4803584847f199cf, 0x478ea1c0475df3f7, 0x4746230d473c867a, 0x472f0eb146cc53a3, 0x46baa4c6468b76a7, 0x46874eaa4684e94e, 0x464dd399463b5909, 0x46377b0646247729, 0x461edb57460f9d6d, 0x4609199646052ecf, 0x45f42dca45edd376, 0x45e9450145be0f8e, 0x45a96cfe45a41f81, 0x459b01044585f35b, 0x45252a0545196a60, 0x44c9776444c56eae, 0x44b6d9fe44b55eed, 0x44b474a244ae6dfc, 0x449caf47448a62dd], fw [0x52727e3752690a15, 0x523ebdf752311e76, 0x52170247520c85f1, 0x51de4b2551d71e0a, 0x51cfca2951ae16a0, 0x51a32ced517875e5, 0x516915005164a5ef, 0x51538cd4512b37fa, 0x5129d40e50ec19a5, 0x50e7ea1250d45b07, 0x50ba433250912e7b, 0x5086dd5f507de8d5, 0x5061c91350602db4, 0x5058b20b502e3971, 0x4ff57a494fcedb2f, 0x4fc926e24fa262a2, 0x4f9f4a0b4f952b12, 0x4f6b1b184f6854bd, 0x4f4cc68f4f1a1ca9, 0x4f0954b64efc7658, 0x4ecd4a834ebf4655, 0x4e8fb9084e748bcf, 0x4e568d174e219fe8, 0x4e1797514dfd7614, 0x4de7aaaf4dc3ef86, 0x4d6da95d4d52b998, 0x4d3873c34cf5616c, 0x4ced52344ce66a09, 0x4c8a5a254c63993e, 0x4c5dc71e4c3e3c68, 0x4c13b7574bbb7a57, 0x4b7e2f204b7b5fb5], fw [0x5983d4d559750363, 0x59292e1d59139be3, 0x590e601c590c5373, 0x58d64c5b58a82130, 0x587a7e5a585cb129, 0x584f171e5845cea6, 0x58389d7a582736d7, 0x57fc4f6457f4b9f8, 0x57be684557bc02e9, 0x57a8e0f35791c4a1, 0x579049a6577a82f4, 0x576f266456ec28f6, 0x56e29f2f56e01aa3, 0x56d1feee569439f6, 0x567f5d4c56510400, 0x563edda45633198c, 0x5621c5985619fac8, 0x55f6cb765592c39e, 0x557e469b557aadea, 0x555c76c1555ae642, 0x55289d35551a0aa4, 0x551480bd55118c60, 0x5506767454fff29d, 0x54ea8feb54d9b0c0, 0x54cc35d354b88664, 0x548fc23c54515786, 0x54510a17541c746b, 0x53dcfa9d53d02e03, 0x53c0186f539af662, 0x538d2e5d536c1cb1, 0x53382372530ea335, 0x52db9f4e52c25bbb], fw [0x6085d125607629bd, 0x604a24a160435f15, 0x60199a5f5ff82301, 0x5fda85e25fb7b77b, 0x5f9920bb5f91e86c, 0x5f6071c45f467775, 0x5efb70e95ec9abf7, 0x5ec5b4365eb55c79, 0x5eaf951d5e96a231, 0x5e8c50e05e77ed29, 0x5e74a6f35e6705f5, 0x5e65f4ca5df8a219, 0x5d9ef27c5d935e35, 0x5d8233775d0b0a62, 0x5cdabfd05ccc4cc0, 0x5cc5cce65ca6ce37, 0x5c9b70525c90952a, 0x5c82b0f45c7e24b4, 0x5c73d8a15c526511, 0x5c3b78d65c2c315c, 0x5bda0fce5ba9026f, 0x5b797f595b65d4f8, 0x5b594adb5b594a42, 0x5b2743d85b0ae68f, 0x5aff639f5aac7629, 0x5aa7fcad5a9c7ebe, 0x5a9630075a7c06da, 0x5a63ff7e5a5618b9, 0x5a3463425a2b2b81, 0x59ebc4f359d9f9f2, 0x59c9f0b859b4c16d, 0x59a053a9599ba475], fw [0x677c9783676255dd, 0x675e2fa96727337a, 0x66df874e66db1303, 0x66cc29e5666f0b6e, 0x66648115661faf6c, 0x65de696665d480cd, 0x65ba069c65869cf1, 0x6570985c655ea9ce, 0x653f177a65037b39, 0x64fe6410648afe18, 0x647e4f19647cb3ba, 0x64743cfc645773a0, 0x644ff02264485589, 0x6428c935642208cc, 0x641046e66409a724, 0x6407532263fb4ec8, 0x63ea240a63e0e2a5, 0x63c2dca56374eb47, 0x635053c0633face8, 0x631352bd62fc4eaa, 0x62eea13462e7ff2c, 0x62c3bc7762ac3f0e, 0x629b1765621ccc54, 0x6213241a61e92779, 0x61d1952f6198b8ea, 0x6185c89a6140b2d5, 0x61239e04611e4cc8, 0x611ac5c361196642, 0x611164456102048e, 0x60ff215260f38320, 0x60eb0bf960ddb217, 0x60dd7ee16086ad24], fw [0x6f58c3d26f305ac8, 0x6f0d5c436ee67a9d, 0x6ee492c56eb83c84, 0x6eb307756e9d3c10, 0x6e4625206e2b3880, 0x6e084af96de099f4, 0x6db667056d765eee, 0x6d3a8b7e6d17f023, 0x6d0a25e96cf2dce2, 0x6ce292c96cdc0e16, 0x6cc6b2e96cc0caf3, 0x6c887b016c682312, 0x6c5523806c30f116, 0x6bd1344b6bc9bdf0, 0x6bc7cd256ba61cf2, 0x6b9d876b6b6acfff, 0x6b477b776b3a84d6, 0x6b08b14d6ae2085d, 0x6adabd276aacd755, 0x6a9952e86a86ff9b, 0x6a85490c6a6ff612, 0x6a6154eb6a5e2dbb, 0x6a34e10b6a30f0d1, 0x6a043b266a00bf9f, 0x69eda8ed69d5a846, 0x69cec30f69b74f10, 0x692c99ef6926c849, 0x690fd80e68f19a2a, 0x686e8325682d62b6, 0x6828a09f682198eb, 0x6813855867fe4e63, 0x67e14633678b332b], fw [0x76dc8f7776d2cc92, 0x76ce40ee76a51885, 0x76337bd276257d9d, 0x7611cb9f75db2ee3, 0x75c5d5fe75b3cd55, 0x75aad322758fabc4, 0x7584588975578efb, 0x75535dae75257df9, 0x751070507502cc86, 0x74ef1d5674dcbd79, 0x74cbb68474b9d1b7, 0x74afa6fa74acc7b3, 0x7491b7657473fa8c, 0x7465d1fe7463a642, 0x744feba3744156f3, 0x73ecec1473c91368, 0x7362fd7b735776dc, 0x72fbdb8472de96d0, 0x72d1117072953e00, 0x728e81d9726f84c3, 0x7256f7cc721e4136, 0x7211afd67209a3b7, 0x71cd55a171b98339, 0x71b66ce67194e5a3, 0x71536017713f9706, 0x7122bdb070e6a84e, 0x70daba1b708b5e19, 0x70449b69700a92d3, 0x6ff3ba486fb02484, 0x6fad72ff6fa088d7, 0x6f94c5786f761ffe, 0x6f6f29e66f644911], fw [0x7ed180ab7eabc6d4, 0x7e93cc457e8cea32, 0x7e7705217e6eafba, 0x7e6cb8d37e654b10, 0x7e4f09be7e3d8e30, 0x7e3ab70b7e276b8b, 0x7dff08c47dfdb0b5, 0x7de88ce77db08100, 0x7dac1cdd7d9da322, 0x7d90de957d2159fd, 0x7d1917bf7d0c49cf, 0x7d084de67cf67fa1, 0x7c8c16b67c7d5e83, 0x7c431f767c368b9f, 0x7c14d71a7bf545cb, 0x7be0269d7bc077f0, 0x7b92ca0b7b5256fb, 0x7b4bc1687b2b0af3, 0x7b19fdd37b174a5c, 0x7b0342b57ac10c47, 0x7aaf6fc27a582050, 0x7a3aab1879f49aae, 0x79cd936a795e3be2, 0x795ddb66791d0016, 0x78e92f3c78d72e75, 0x78a86f737873f9a6, 0x7871944a785ede40, 0x7837792378354634, 0x782215b278059993, 0x77e20d9b77cf5bc7, 0x779bcd1f778c2a2c, 0x77765fff77191eb5], fw [0x8692a626865fba2d, 0x862629bd85d445c9, 0x85c9a59985c8e692, 0x85ac428d85943db2, 0x858d578385420b21, 0x8541a2258535958d, 0x84f3c00784e6f3b6, 0x84e5633784d4ec5e, 0x84c7305984b70128, 0x844622b0843c9fc6, 0x841844aa83ee74f2, 0x838bfad7838927c5, 0x833c313383217ef5, 0x82dcad4c82c2a067, 0x827c65fd82512eda, 0x824cd8b0823d0010, 0x82077bcc81fcb832, 0x81f3870a81c83521, 0x81810f2e817e3d0e, 0x80e9b97380e3e753, 0x80c5428680948da6, 0x8090abdd8077dac8, 0x8076969a806dde78, 0x8060bc748055c42b, 0x804779cd803402d5, 0x800b2bb780044f55, 0x7ff007367fea2110, 0x7fe3e8ca7fd57c6b, 0x7fc394407f818853, 0x7f7faf407f780a15, 0x7f4e74527f2cdf97, 0x7f04cda07ee07109], fw [0x8d485bf98d047911, 0x8cf20b7b8c83b0c2, 0x8c6e0fc08c6a70df, 0x8c296cef8c2924d0, 0x8c16384f8bef762b, 0x8bed58a88bc1d76e, 0x8bb026128baffdba, 0x8b5568208b4f9600, 0x8b4ee4498b2c460c, 0x8b21046d8b1ae2f1, 0x8ae3c7378ad72435, 0x8ad611ac8a814494, 0x8a7de0118a6ffe02, 0x8a6282828a51599e, 0x8a4495dd8a39e2cc, 0x8a3279a28a2f8e9a, 0x8a2f42ed8a2e5285, 0x8a20acfc8a047e26, 0x89f4d694897b9d5c, 0x89651289893b6643, 0x892a90fa89177581, 0x88f5613588d7f81d, 0x88d72a4c88d0f9bd, 0x88d0c3e18896d068, 0x886454d388631ad2, 0x885c61e8885b779d, 0x884ae75d8843b242, 0x880951cf880855ad, 0x87eeb98987d99413, 0x878473c5872cf3f2, 0x86ef2a4a86cbc2dd, 0x86cb93b786a5b03f], fw [0x92e4075592df5802, 0x92d7f90292cec97f, 0x92ca29dd92b8574c, 0x9289e0729286cb9f, 0x9282d3de92727c21, 0x923ffa4b9236bc03, 0x92231472921b341d, 0x920e8977917e9368, 0x915c1224915ad8f7, 0x9156d05791545520, 0x914245529134074b, 0x912190879100767d, 0x90fe54d390e694f0, 0x90d8fdce90d88546, 0x90cdc8b6908c8183, 0x908a0a659062b72c, 0x90315d209029b0b9, 0x8fd091338fc561db, 0x8fbaba528fb9abe3, 0x8f829ff68f3ec149, 0x8f34096a8f333bac, 0x8f31680b8f3001d1, 0x8f1c65618f06147a, 0x8ed01f2b8eacb54f, 0x8ea680928e80c329, 0x8e7d40268e5a239f, 0x8e5010ed8e46dae1, 0x8e41cac28e31dcce, 0x8e211f268e09850e, 0x8df182ea8dd2c1b4, 0x8daa840c8da2374d, 0x8d7af5698d648ef6], fw [0x998b3c949985d880, 0x99848445997a11d6, 0x994714ad99051a50, 0x9901e93d9901c617, 0x98d2a24298bbbf9a, 0x98bb83b898ad796f, 0x98a6f59898a0518d, 0x984f066498312879, 0x9818d2c8980d22b5, 0x97f20f5c97e17304, 0x97a50406979e024d, 0x9794c30c97671b6a, 0x9745f947972bc276, 0x972898859716aa08, 0x9710ba50970b958a, 0x970a9bb596f8d275, 0x96c9a59896ac30ae, 0x968329d4966fda82, 0x96695eb69638f7f1, 0x95d8a53f95d772ab, 0x95d543ba95854e20, 0x9579a3559555199b, 0x9542d2e2951937a3, 0x94fffdb994fa8fcf, 0x94e0e2a3949fff8f, 0x94335ddf94334965, 0x94319aa69408cc0e, 0x940730af93726153, 0x935640639349659d, 0x9342d8f99336cf74, 0x9324c9cc931652b4, 0x92f3c98a92f14a59], fw [0xa081c2cba063645b, 0xa0501211a023d585, 0xa00d5cb79ffce0dc, 0x9fe552029fdb8fa6, 0x9f3a6e029f31175a, 0x9f0cd7f39f049b1f, 0x9efb64599ef5c29c, 0x9ee69fd39ece46d3, 0x9ebb9ad69eb6589f, 0x9eb084ea9e9f2805, 0x9e14a98c9e0b0279, 0x9e07d8ca9ded2f39, 0x9de56c469dda57e0, 0x9dbddf479dacb489, 0x9d92c7ee9d909749, 0x9d8a32679d42a770, 0x9d352d749d34d8a8, 0x9d2ad7d09ce31ae5, 0x9ca9d3809c6d25db, 0x9c4f242b9c115360, 0x9c0c53b69bdfa075, 0x9bbb6e0b9b8d3f34, 0x9b6305e49b613338, 0x9b5bb1409b524a1a, 0x9b50ca259b4433f3, 0x9b03d7139afa8c10, 0x9af704919ac8315c, 0x9aa93a2c9a949fcb, 0x9a6c85529a50815c, 0x9a26604799fcb480, 0x99f6b89199f62258, 0x99e9359899da1c87], fw [0xa8846726a861ab6a, 0xa83eb486a7fe769b, 0xa7fd3416a7ef5884, 0xa7c90bc7a7ae561d, 0xa769d6b6a74bfba6, 0xa717a348a6ef7782, 0xa6df2195a6d32451, 0xa6b1d474a68f0227, 0xa67d020da66defb1, 0xa65e37e2a63d1e33, 0xa5fd161ca5eba8b8, 0xa5e5874ca5cce1e5, 0xa5c3cf4fa5bdf8c7, 0xa541ef42a51ea6a8, 0xa5195fc8a507b66d, 0xa4e54a26a4cb41cc, 0xa4a37ebba4920ef4, 0xa4713d9da462673e, 0xa45be367a43644b9, 0xa4270056a409c591, 0xa3fb1988a3f032f2, 0xa3e7112aa3d22434, 0xa338eb67a32168b9, 0xa315e37aa310b660, 0xa2f502f9a2ed7a70, 0xa2b5b893a26913c5, 0xa25c5f74a23da52c, 0xa2379018a2205409, 0xa21beae3a1c339fc, 0xa1a44e69a13a6130, 0xa0f50910a0db43b5, 0xa0b20d5da09fb271], fw [0xb02f7dfcb02d6f16, 0xb02d18a0b022844d, 0xafd7f411afd1f6c2, 0xafb12b28afb0c76a, 0xafa38b1aaf95a8ac, 0xaf6caccaaf460806, 0xaf03ed32aef3b9e3, 0xaea5f2d6aea1f366, 0xae8d0cd1ae24bddc, 0xae018216ade4b1ce, 0xadc53400adb16198, 0xad978219ad7309dc, 0xad5e763bad1b5b8a, 0xad073edfac95e052, 0xac746abbac658f1b, 0xac158620abfc8034, 0xabfa98b5abd3c0ca, 0xabba8853aba5515e, 0xab58ecc7ab46f262, 0xab32b4fbab281cff, 0xaae7bc96aad63e5d, 0xaac4d120aaa1c751, 0xaa951a6faa54dd4f, 0xaa4b893caa39698f, 0xaa35feeaaa2f90b7, 0xaa2f748eaa160e69, 0xaa0f3b26a9e29d45, 0xa999516fa988add8, 0xa93f6f4ba93a5920, 0xa917d79aa8f6640a, 0xa8aa7e34a8a57f5f, 0xa89d4d0ca8915664], fw [0xb7d56452b7c25168, 0xb793ef0fb7327e02, 0xb6fb2114b6e55321, 0xb6cecfb7b6b19e52, 0xb6a2de7fb679a73f, 0xb6682ee1b662ab2b, 0xb66177d9b60b673e, 0xb605aff5b5ffcc2e, 0xb5feb8b8b5fdfac7, 0xb5f6c479b5edf4a3, 0xb5c49b74b5b0a6b2, 0xb574589cb5608634, 0xb5480a93b514de75, 0xb4ee5313b481bd16, 0xb451ad4eb4460f52, 0xb42f3224b3eb9e64, 0xb3de9bc1b3838647, 0xb37f11fcb37d0270, 0xb33bc873b31d2f08, 0xb319ec7ab3162ce1, 0xb2e90c98b2c3ae65, 0xb2ba3206b25a0a70, 0xb2443f0bb2424c00, 0xb23424c9b224baea, 0xb212177bb1f7d6b3, 0xb1ed281bb1d30d42, 0xb1c7c529b1c77d05, 0xb1a26309b1572f09, 0xb139d89db1224e12, 0xb11d61e9b0c5c9ee, 0xb0b39f49b08995c4, 0xb086abd7b0338d6c], fw [0xbe5ababcbe39496b, 0xbdf9ab26bdf75f10, 0xbde1ae13bddab712, 0xbdd62337bd9ca8b6, 0xbd859b27bd3ec0ab, 0xbd350101bd2f5d12, 0xbd28d93bbd0bdbd1, 0xbd05725ebce197d2, 0xbcd63cd2bc9b6810, 0xbc65bcd7bc553d3d, 0xbc54237dbc189745, 0xbbf88cb5bbd459c1, 0xbbcc3003bbad0da6, 0xbb891096bb7c0775, 0xbb42d01abb332d27, 0xbb32bb88bb2dc3c7, 0xbb234ea3bb10534c, 0xbb0485ecbae9ad08, 0xbae007b5badcdc1e, 0xbaac49f2ba9b5574, 0xba84c891ba839272, 0xba7543e9ba4fc5ce, 0xba43e378ba3db39c, 0xba34f786ba1cd9d5, 0xb9e7d5b0b9cf12d2, 0xb9c8995ab96b7637, 0xb946766ab936aebf, 0xb92b5b84b902025a, 0xb8f0282ab8cc80f4, 0xb89c9e55b856a9f5, 0xb84e0688b84a4b6e, 0xb802fe23b7de83cf], fw [0xc4a3b498c48609a7, 0xc46b5f98c45ebd50, 0xc43b90a1c41d9995, 0xc41a5ef8c3ffcf80, 0xc3fcc726c3ee7cc8, 0xc39c98d4c3970a31, 0xc391240bc376cb8b, 0xc35ddb63c35c90bd, 0xc30b0bcbc2f05b54, 0xc2ed2179c2e4e03e, 0xc2d3e292c2ccfb16, 0xc2c47ffec2af46c1, 0xc29b2837c2877404, 0xc269d4f7c242d441, 0xc233ed2dc22e0015, 0xc2233854c21e081c, 0xc2145d67c1c08ebf, 0xc1a60bbfc1a5b112, 0xc18c1c11c15783fb, 0xc148a0e9c120b466, 0xc11e1307c0e555ec, 0xc0ded215c0c85cf8, 0xc0985f8ac08af372, 0xc03f5402c034dac7, 0xc00db012c006fc74, 0xbfe6e394bfe64478, 0xbfdd8a48bfbbda15, 0xbfaa7850bf677aeb, 0xbf5c31e1bf3ed877, 0xbf195d54bef2c463, 0xbede2415bebe865f, 0xbeba7ec6be680f42], fw [0xcd1c8c8dcd08201d, 0xcc93a31ecc814ac7, 0xcc7e2d47cc5d4c14, 0xcc302fc9cbffffed, 0xcb80970ecb02dcf2, 0xcae11d73ca72c5d8, 0xca39a921ca0b6e55, 0xc9e02988c9dbf495, 0xc9c7e08ec9a847b5, 0xc99a15acc93b40ad, 0xc932a443c91fe247, 0xc8e9e9dac8d1c58a, 0xc8b7ad34c89ac302, 0xc88f9745c88df6b1, 0xc88c6632c8842596, 0xc87b8f21c86e3354, 0xc8624f3ec85d1f37, 0xc84aed84c823bba4, 0xc7f7e1a5c7cf85d2, 0xc7cf09ecc7c24e42, 0xc7b07d91c793748a, 0xc74d467fc72f80fb, 0xc6d6c81bc6d0763c, 0xc6b81ec5c6a126fd, 0xc6955448c69518aa, 0xc6243223c602f670, 0xc5f3dbabc5ae7ec7, 0xc5a3bb2dc533f100, 0xc517f89fc51174c8, 0xc510b338c4fc6571, 0xc4ed3f94c4bb747b, 0xc4b77d55c4ac5664], fw [0xd3ba0084d3b2c776, 0xd38e5722d37fdc59, 0xd360aeded2ee3702, 0xd2e5188fd2c3685c, 0xd2c183f7d278ba7e, 0xd2772226d26da492, 0xd2665d2ad244c5cf, 0xd2403588d23b347f, 0xd231567cd230d650, 0xd2244321d1fec13e, 0xd1e5a11ed1cb44a8, 0xd1c82221d14db6f1, 0xd1493a48d13d8946, 0xd10b91f1d0e9571a, 0xd0d34acfd0ba51b3, 0xd0a89c44d0a7ab0d, 0xd065c0aad027dadf, 0xcff8c653cfea40e4, 0xcfe92619cfe0302c, 0xcf9c4994cf723138, 0xcf6517a4cf232c02, 0xcef5e744ced73661, 0xcec54e70cec1e5ec, 0xceaa25fbce8aca32, 0xce711cc8ce603cbc, 0xce29a4face24e30c, 0xce0da104cdf85c99, 0xcdddce81cda199a8, 0xcd81feeecd77ac2e, 0xcd485c3ccd41a3ed, 0xcd38a9c3cd37317e, 0xcd35c95bcd24cbce], fw [0xdb450548db007505, 0xdad16f57dab18ade, 0xda54d4c6d9e9df12, 0xd9d4a6c1d9cba2b7, 0xd9b9f183d9a2a6f4, 0xd995b72cd97e75a6, 0xd97de477d970385f, 0xd92d0bd3d920a650, 0xd8dbc650d8cbeb69, 0xd8c4d615d8a700b4, 0xd8601282d85b36c7, 0xd847028ad7d58051, 0xd7bf0b9cd7ad529a, 0xd77a10a5d77226d6, 0xd766e6a2d731958a, 0xd6efb5e3d6e2e66e, 0xd6dc3181d6d6789b, 0xd698d58dd62dce9a, 0xd629d6d9d6197f1c, 0xd6091182d5f3ac9f, 0xd5e602f8d5ca176d, 0xd5a9c60fd5897ed4, 0xd5702bf9d5259663, 0xd513a7d5d503151f, 0xd50060e1d4ff7696, 0xd4f9a476d4eb852a, 0xd4c9f053d4af6bb2, 0xd4a557ced491f8a3, 0xd4771d02d46fc71b, 0xd45f37a0d450ecef, 0xd44b7cdfd41a0c78, 0xd3ddc73cd3d95163], fw [0xe2796542e2629dd1, 0xe25d5b9ae25787e5, 0xe2437fe0e22aba49, 0xe2294d19e2063798, 0xe1f91894e1e88213, 0xe1e23de9e1dec4a8, 0xe1d33f3de1bea1be, 0xe1aedbc5e19e8ec8, 0xe1943234e18c6f41, 0xe18253a8e1810b74, 0xe16e8140e164e242, 0xe1313562e12d56a2, 0xe10f0e15e0e1abfe, 0xe0da9775e0d2f637, 0xe0bd5604e0accb07, 0xe09ba655e040a888, 0xe018964cdfb192e4, 0xdf97c883df90e072, 0xdf627106df574cbe, 0xdf4b2137deefd4a3, 0xdeece158dee8d192, 0xdedabafcde86be64, 0xde63099fde523a17, 0xde23095dde1f8897, 0xde15ec01de13884d, 0xdd8cab7edd323f8f, 0xdd2114d1dd110220, 0xdd00c620dcece76f, 0xdc7d2e32dc79a53d, 0xdc78d7f5dc629f07, 0xdc1d7bd8dbf07fc8, 0xdb77cb0bdb4894eb], fw [0xeb2c7173eb075502, 0xeaf86468eab840bc, 0xeaac5735ea925360, 0xea4e64beea36c6e7, 0xea24845fe9efa91f, 0xe9dc902de9ced6c9, 0xe9c83091e98c8a47, 0xe9743011e9643397, 0xe952a990e9205131, 0xe8fad143e8d1fe1d, 0xe8968293e87244c7, 0xe87238cbe871be99, 0xe83d94eee80704dd, 0xe7ec772ae7eb4dbf, 0xe7b13e89e78d7b18, 0xe714bb9ae707c256, 0xe6e0dfaae6e02aa5, 0xe6ca5f40e6c86bb4, 0xe6beb715e6269753, 0xe5eef931e5c9123e, 0xe5902ceae5739f29, 0xe55f82b1e55d0589, 0xe54af491e5144eb1, 0xe50fb5f9e4d5a7bd, 0xe4803738e446b56c, 0xe43642bce3faa267, 0xe3e5f856e3dfa3f5, 0xe3a3e3d7e38c54fd, 0xe360aac2e359a529, 0xe343da05e30d5daf, 0xe307e057e2b0d98b, 0xe2ab9e1ae28e6ceb], fw [0xf1586493f14bd952, 0xf13e8514f1360ded, 0xf12f8a16f0ffe3b1, 0xf0c51e99f0c25e85, 0xf0ab315bf0a7e330, 0xf09eb77af0935c7a, 0xf0543425f0271083, 0xf022dc7ff0187c96, 0xf00c9216eff475b6, 0xefdf8bb0efb94d5c, 0xefa71a6def917969, 0xef80663cef7b64a6, 0xef76f876ef76f05b, 0xef68073def36865a, 0xef0b36c7ef005e6d, 0xeeffefc2eefbc4ae, 0xeeeaa11deea33338, 0xee852001ee7d4158, 0xee5583c5ee48ca4c, 0xee41e839ee3c1d6a, 0xee0f32e0ee059a23, 0xedfbe04aedf28c37, 0xeded242cede537b1, 0xedcc294cedc2032b, 0xedbccef4ed89a040, 0xed738f04ed54ded6, 0xed52a129ed2895df, 0xed25c1c4ed1a2c71, 0xecd65804ec9a09ee, 0xec73ae99ec616b95, 0xebd9ad26eba4c678, 0xeb49abb3eb47c812], fw [0xf8a3b9caf89f6015, 0xf897314af8749cfd, 0xf8495057f844c761, 0xf8287da1f8174440, 0xf80be25ef8020328, 0xf7f8b049f7e2e90f, 0xf7be4fd6f75a02c7, 0xf74b0c3bf72909ba, 0xf6ba0d62f6a42851, 0xf667f70bf64b684c, 0xf60a1a6af5fe154b, 0xf5f969fcf5e94efb, 0xf5e057fcf5db27c4, 0xf5cff702f5a8fdc3, 0xf59ed9aef58943d0, 0xf54e7d2df5493bb9, 0xf50ceda3f4f100d8, 0xf4ca532df4a2d2d2, 0xf4a27594f49bf1bd, 0xf493577df477d012, 0xf46d0ac0f441fa4a, 0xf3ed9b20f3e93a45, 0xf3d6622ef3d41b9b, 0xf39aa9f0f378f9bd, 0xf378e498f3386b62, 0xf3330120f3202b89, 0xf2ee2f77f2eacc7a, 0xf2dd6d46f2d67cfc, 0xf29abcdef2779e6e, 0xf24b89f4f2210bbe, 0xf1f46f9ff1c012ff, 0xf1a88511f16c36fb], fw [0xfed9be83feada8f7, 0xfe912714fe90b003, 0xfe7c0504fe77f550, 0xfe61b356fe5949cd, 0xfe534cedfe2bcb8c, 0xfdf6c8c9fde49345, 0xfdcf4f7ffdc160e2, 0xfd8f54b4fd59de24, 0xfd573554fd5527dd, 0xfd4719b1fd2d94bd, 0xfd2476d8fd0dd45b, 0xfcf1601dfca70982, 0xfc9fdccffc7bf30a, 0xfc54c1e7fc38aec9, 0xfc1f6ee6fbfedad3, 0xfbe56e23fbb8b110, 0xfbaa011efb7c674d, 0xfb7a618efb3a92c5, 0xfb25bf1bfb0a6627, 0xfad4fb53fad0862d, 0xfaabba7cfaa510bf, 0xfa8f2c1efa846f6d, 0xfa781d1afa58a14d, 0xfa5273f0fa2cdf65, 0xfa24fc09fa20aa3a, 0xfa1c7688fa133495, 0xfa06efe6f9ef3d6f, 0xf9e48ca1f99db9bd, 0xf9826157f96b9e6f, 0xf9628543f94e3cc5, 0xf8f265b6f8bd2138, 0xf8b98519f8aa5f3c], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffb2678, 0xffdfc76cffba2bda, 0xffb3a803ffb196f5, 0xff6ea9eaff325bd4, 0xfefc70e4fef8e60d, 0xfef8b6e7fef3bf50]]
def HTl6 : List ℕ := [fw [0x32bd7db03169386, 0x31553970314003a, 0x30ecfc0030e0e30, 0x3054ca303036146, 0x2f49dce02f27ac9, 0x2ed8e9f02e97766, 0x2e04baf02d39912, 0x2d21de102cde313, 0x2ab6d5402a7f80c, 0x294560e028c0b7c, 0x28aeff102845b76, 0x27c3b85021e6d8d, 0x1e6749a01c3315c, 0x1ac689e018821a9, 0x187cfac016849c3, 0x1635827015e3aa7, 0x154ffa80154bb95, 0x14bd393014a0db0, 0x1331495012b1c36, 0x1270a11012661e9, 0x121ec91010fd703, 0x10bc59f0107848c, 0xfc753c00f07897, 0xe463a100e23b36, 0xb9dfe800b69569, 0xa22ce400907fe7, 0x827361007f4101, 0x78141b0056d26c, 0x4e6f580049ee12, 0x386b2f00361445, 0x2c663e001cc929, 0x1b63140006b94b], fw [0x5ee8e5105e80a7a, 0x5d9a3cd05d0a86a, 0x5caa54405c26c22, 0x592bc910590dd5a, 0x57b8bb90576316f, 0x574cb5a05707ff2, 0x5548f440534b954, 0x5231b4a05170654, 0x50e29b604faa8f3, 0x4ec829b04e90d6f, 0x4e2ed6304d9dd77, 0x4d4231304c4e882, 0x4b579bd04b04c45, 0x4a2b0e804968db3, 0x47d4bee0473f686, 0x470a08a046b0de2, 0x46528f10457c790, 0x453ab34044e05c7, 0x44746800447117e, 0x440fdd8043b9678, 0x4389049043806b9, 0x424c7f104218d1b, 0x40ec9e60402e6e3, 0x3fc21d303ee056f, 0x3eabab203e9fc8a, 0x3e84de003e1c76d, 0x3d921d703bc19bc, 0x3b37efe039b671b, 0x39a7a9203968637, 0x37e9331036da6b6, 0x364d70c033cb28e, 0x3325bb2032eaf53], fw [0x8922909087fd743, 0x87036500867dec0, 0x862777b08576aa4, 0x8463409082e4b94, 0x81ca55b08145d71, 0x80e7f7e07ffd337, 0x7f3f4c607f0123c, 0x7ef807b07e8277a, 0x7e05e2d07d72c25, 0x7d1d30507cd1d45, 0x7cb7a4807c36e7e, 0x7b2c60907b135e4, 0x7ae65df07a41017, 0x7967110078486f7, 0x7845a7d07812bba, 0x77340cc075e60ca, 0x759fdd8074d08bf, 0x7489a5f072784f4, 0x72740810726c5af, 0x715ce8b07006fd3, 0x6fb99aa06f2f50a, 0x6e520d306de3161, 0x6d9cdc806c421bd, 0x6c0980a06b9bd01, 0x6b9821b06b4ad8a, 0x6a8a10a06955476, 0x69071c4068fde66, 0x68505d40680d40c, 0x67ea3a4067a0acb, 0x65f52c50639713c, 0x63827e0062bc76f, 0x612d18805fcbd34], fw [0xc223e040c1f0004, 0xc0b00d40c042237, 0xbf37e590beb0214, 0xbe3c0990be0c798, 0xbcfa34e0bc151c2, 0xbb3f56f0bb050ca, 0xb96cae30b928801, 0xb7b3d120b50124e, 0xb4ef2b90b436f03, 0xb360b200b321ce3, 0xb2114d90b19a01f, 0xb134cfe0aea15be, 0xadd4a9c0ad9fabe, 0xac281190aaf8a1c, 0xa9da8750a7ea5bf, 0xa76345e0a70657d, 0xa43fda10a3622cd, 0xa2115310a1e219b, 0xa1bb6c20a16268a, 0xa0502a60a048647, 0x9e27cb809e0f97d, 0x9dae5ce09d65fd0, 0x9d5ade609d0f4b3, 0x9abb69d09a76e0d, 0x991a3fb0986f54e, 0x97f724e096b9917, 0x961c42f09215405, 0x91bb0220912f1eb, 0x90d5f4309020a18, 0x8bc964308b6c423, 0x8a54580089fa0a3, 0x8985cc60897cba4], fw [0xf4e9c100f356bc4, 0xf30972f0f2c22e7, 0xf1cb8710f08ece9, 0xefe88950ee1af93, 0xed0a5c70ec2071a, 0xebd91cb0ebd122f, 0xea996b10ea43ef6, 0xe9339710e8b97ab, 0xe6a5c190e68c580, 0xe6582f60e5f71a3, 0xe587b220e3eb33e, 0xe2e0e030e2d67af, 0xe2a46e10e0c415c, 0xe0902830e0715c8, 0xdfe90080df58313, 0xde3dd840de2ee02, 0xde187ed0dda864c, 0xdd085b90dc26f10, 0xdb2d10f0dac7e5f, 0xda5cfe60d8f09cd, 0xd74d6dd0d72c7b0, 0xd6990f80d609f8c, 0xd5a37340d59251d, 0xd3f47bf0d1730a4, 0xd09f2cc0cea2b80, 0xcdeeacd0cd49159, 0xcc1df040cbf40e4, 0xcb15ac40c9ad58f, 0xc98320b0c9687d1, 0xc8f68810c8c4b14, 0xc5d97b40c4ef24e, 0xc2ecf4b0c22da5d], fw [0x1211eef61205db4b, 0x11f7b13e11edc68f, 0x11cb56a211c30f12, 0x11a7799011a583e4, 0x1199d65e1192745c, 0x118bb21a117da9d0, 0x116a53d1115c1590, 0x1148b64e113dd356, 0x1137512711336024, 0x112bd7f3112a33e1, 0x112874c51123315b, 0x11217fa21120388e, 0x1107e4ff11052422, 0x10ef5f3c10ec322a, 0x10e5b97810e27387, 0x10e0884b10cd4c67, 0x10c491fc10bac2a7, 0x10aa071c10a341a5, 0x109ba77d1089ab58, 0x1078632b106f26b4, 0x105883561054fe3a, 0x104b949c103c5717, 0x1035f7a210219e19, 0x101ad2b01019a17c, 0x1016589a1000b8fc, 0xfee43fa0fdca626, 0xfccd6e90fcb17ff, 0xfc5f7bf0fab345d, 0xf9daf350f918368, 0xf9062940f8efa1e, 0xf8758ee0f82b501, 0xf7b28110f771878], fw [0x1548238b1538cb77, 0x1533a2aa15275dec, 0x1512e8fc150ffd80, 0x14ed10db14e71b1b, 0x14dc142a14d25417, 0x14b7d0d314b3d0db, 0x14ab05de149ecbab, 0x14776af3147611d5, 0x1470480e146a0c19, 0x1467f11214643944, 0x1463a4a8145ad121, 0x14420e7d143b8aa6, 0x143304231418482f, 0x1417654a140dc079, 0x140b5d78140a2143, 0x13efa97713ebf1e8, 0x13e8334c13e35df0, 0x13e0f89a13ddf786, 0x13d747c413cc924c, 0x13cbb6a113a8a23d, 0x13a40fb6138cde11, 0x138273ec13749c39, 0x136a4b0a135fb70a, 0x1332cc191322f15b, 0x130730e113070eaf, 0x1301596312f81473, 0x12dc396412d9fca6, 0x12d10d6712c79499, 0x12aa010512a4a64a, 0x1297daa912921456, 0x1267cd8f125c9298, 0x12521c92121c83c2], fw [0x186e2d59183cc3f6, 0x182eef3d1828af11, 0x181e949b18182d0c, 0x1807486217ff58cc, 0x17ff369a17e73a0a, 0x17d6b26917ca4180, 0x17c856a1178d15e5, 0x177af88017783e57, 0x175db39c1750c801, 0x174097fd1734bb5b, 0x173126b7172f4068, 0x172c5638170c9f59, 0x170417561700f9b2, 0x16fa374c16f4e496, 0x16f29dbc16e8c4f3, 0x16dda76c16da4376, 0x16c9466116a45bac, 0x1694b30f16779770, 0x1671e57716659483, 0x165d6d7a165d3876, 0x1655b8d91627dcb7, 0x1622edbd161bff77, 0x161a0ed71614a792, 0x16018d0d15faeb2a, 0x15f8642015dbf9da, 0x15cc791115c68d88, 0x15b9804d15b907c6, 0x15b701e515b335d8, 0x15b190cd15a624dd, 0x15805355157e7d3b, 0x156a306c1569332d, 0x1564f6201555c46b], fw [0x1ba851de1ba73f56, 0x1ba2ffd41b97d22d, 0x1b95e28e1b90564f, 0x1b8b6d821b82b5d0, 0x1b7a1a761b73d789, 0x1b6af8281b590150, 0x1b38d60c1b34bdc5, 0x1b1b67a61b0c211d, 0x1af5a5a91af177d6, 0x1ae31c3f1acfa297, 0x1ac432031abdae2c, 0x1abb9d1e1aaae95b, 0x1a8c398c1a80fc4d, 0x1a7ec4d11a7cc17f, 0x1a775efb1a500780, 0x1a3885961a342fc0, 0x1a264c511a133150, 0x19fddf8e19fca534, 0x19f5242719f1d13b, 0x19d3720619c19178, 0x19bc665f19a5ae70, 0x199ab62c1995084e, 0x1988671e19752603, 0x1966455d1950943c, 0x1948fafa192c239a, 0x1922681a1904f6ca, 0x1902426518f46d57, 0x18f3570b18d4e7f4, 0x18ccd5a618b9399f, 0x18b3a82418ab6216, 0x189caecc18801996, 0x187c59a11874b130], fw [0x1ec492751ebeea1d, 0x1eb559f81eb27443, 0x1e9f602c1e97e98f, 0x1e9786701e96596c, 0x1e8043bb1e7e9e8c, 0x1e6665271e57a095, 0x1e2f75571e2f47e7, 0x1e27ea421e27c6da, 0x1e0293911dee872e, 0x1de904df1de81a16, 0x1de4a7ab1ddf2a82, 0x1dbd18b81dabaf2c, 0x1d9cb4621d99afda, 0x1d8dd7651d8a448c, 0x1d6acfff1d4c8025, 0x1d487c2f1d399304, 0x1d34e5181d2c113e, 0x1d19a2b31d14fa96, 0x1d1054f71d045156, 0x1d00cc271cf5690f, 0x1ce2c7461cdb6704, 0x1cd9c7091cd860f4, 0x1cc603e21c97f184, 0x1c566f0d1c51103b, 0x1c4269aa1c3f786b, 0x1c3d81c51c3b2bc4, 0x1c2ebdbf1c2ba458, 0x1c2064551c12c2c9, 0x1bfdc3f21bfce433, 0x1bf9e60e1bef3647, 0x1be3a5fc1be289fe, 0x1bb9d7c81bb945df], fw [0x226ae54722353644, 0x2220b664221f17fb, 0x2218996722059b88, 0x21f93d1721f7fd5f, 0x21f0fa1321e79c88, 0x21cf571521c99561, 0x21c9624921ac46aa, 0x21a3ae64218977db, 0x2189014421865d8b, 0x2181e6622165d1c8, 0x2159686921576115, 0x214894a3210bd6b8, 0x21060fcf20fd115a, 0x20e9163420d74c1e, 0x20a514cd2093ea0f, 0x2074e15f206699d7, 0x20632908205864fb, 0x2044bcd0203d499a, 0x2020181920164fa0, 0x200d9f031ff9b456, 0x1fe30ae51fdc1fa0, 0x1fd7a1d31fc24a83, 0x1fb19bae1fb0eb8d, 0x1fa9f5f51f7bd0ba, 0x1f6b78bf1f5e552b, 0x1f5d67981f53f7dd, 0x1f525bd21f45387a, 0x1f44a4731f341476, 0x1f2e905a1f0efa2a, 0x1f0c690d1efd2f12, 0x1ee4ef031ede1e82, 0x1edb6b6d1edb4188], fw [0x2549614c2539ddaf, 0x252956a825274bcb, 0x2524dab225158440, 0x250b7dc72506a973, 0x24f5579624e3d51e, 0x24e16f6224d7d9ef, 0x24d5013d24c890cf, 0x24b7f7e824aa6f82, 0x24a164a5249bdc21, 0x2499f71b2495cbbb, 0x2477265d246a8085, 0x245ad7e824509eab, 0x243dbc492435f1c4, 0x242fe7952429fe2c, 0x2424d147241e2165, 0x241445532410a527, 0x2409b0582403c979, 0x23e4303023e3faf3, 0x23ce2f8e23c1bc5c, 0x23ace2ee2396cba8, 0x237ff172237514e8, 0x2371ab6a235c7071, 0x234de15423419cdd, 0x234096a123388453, 0x233708ab23341008, 0x232526ea23188a81, 0x231778b723136072, 0x2307f48222fbe773, 0x22eb9d6122bd7e1a, 0x229a0bf32292fb4a, 0x228e4441228a4348, 0x2288ac932278ac71], fw [0x283b04922814b6f1, 0x27ff19f727feca5c, 0x27f71e0427f44665, 0x27ed041727eab5ad, 0x27d11d5d27a3636d, 0x279ce399279381db, 0x276ff8cb27674b55, 0x275ed9402757a626, 0x275643ab27507b43, 0x274bb66427460325, 0x273a973527236928, 0x271e401427181cc0, 0x27022d0627007482, 0x26e7864f26de1311, 0x26d77c6226cfe64d, 0x26c952a826ac4e7e, 0x26ab9dfd26aad1e8, 0x26a1c4fb269df75d, 0x269c730e269a4857, 0x2693dd8b26877ab6, 0x266f9fbf26697c7d, 0x2657dc8b264b51c0, 0x262ea54b261d6d28, 0x261435a42609c281, 0x260269b525fc04fc, 0x25eb32bf25e9d222, 0x25d563b125cf22e0, 0x25ca5d2325b9a8c7, 0x25a361fb25906659, 0x257704dc2575a0b4, 0x256de1592565a4be, 0x25648be825638916], fw [0x2ba76c392b923c5c, 0x2b8957cd2b831df6, 0x2b6b1e232b39ebfd, 0x2b39aa292b34accf, 0x2b33dcdb2b301633, 0x2b2ea2e52b1c655d, 0x2b13b3032b103c2d, 0x2b0e89422b028900, 0x2affb7dd2afbb11e, 0x2ad3b2fc2ad0c19e, 0x2ad053362ac527d4, 0x2ac413a82ac2850e, 0x2a9764e62a819cc1, 0x2a7109912a6520bc, 0x2a6147fe2a500fdb, 0x2a4350802a3e656e, 0x29f2c14929eb60f5, 0x29e0edd629caced5, 0x29a22170298c2ff3, 0x297637ad296fe515, 0x295f7bec29552feb, 0x294812a5293b7c69, 0x293760f2292f4dec, 0x2929cc6b291ae707, 0x290bbb8c29020819, 0x28ce467728b5547f, 0x28ae208528a9c910, 0x2887e19c2876621a, 0x286e423e286df0c2, 0x286c63fa285f949a, 0x2859476e2853c8c3, 0x28536e02284218d2], fw [0x2f24f83f2f10e5f4, 0x2ede52ad2edb1e88, 0x2ed4d8012ed2dca7, 0x2eb179b82eae5a83, 0x2ea53e282e9ab8d0, 0x2e8f5eb12e4bc805, 0x2e49fd702e2eb6d8, 0x2e18c9ee2e18919b, 0x2e0ea8502e075f89, 0x2df8e88f2df05e04, 0x2de33f8c2dddc9e7, 0x2dac5d1c2da51c2f, 0x2da2b7582da287c8, 0x2d96ac1f2d921e9f, 0x2d920f7b2d8af775, 0x2d8ad3ad2d65def7, 0x2d5bc6aa2d55c165, 0x2d25fc3f2d1abf97, 0x2d14db6d2d1145e0, 0x2cf23cc92cf08041, 0x2ce45b1e2cde9bf9, 0x2cc042322cbe533c, 0x2cb9708d2ca0e4f1, 0x2ca093752c9f06ad, 0x2c9ea0c02c844814, 0x2c61fdc72c218ea6, 0x2c19fe3b2c0e0a77, 0x2c09d0ac2c092189, 0x2c0670042bfc7ad8, 0x2bed950f2bea7f24, 0x2bdce3372bbf5e23, 0x2bbd303c2bb44350], fw [0x31aef2a8318ee7ea, 0x315db0e8314b7d61, 0x31496a043147b672, 0x3145ca983135c65a, 0x312a75a13124df7c, 0x31168095310f526b, 0x3101886830fc4014, 0x30f2c6b830f16b6e, 0x30eb8a6f30eab46a, 0x30e0b08430cf85c6, 0x30c85b5830c23fa6, 0x30b8f78630a442a9, 0x309a53f83083cab9, 0x307d5b04307b891e, 0x307b254d3074c88b, 0x3065837d3056b46d, 0x30552d5a30461bb7, 0x3041125e303c735f, 0x3035c92d302ca9d9, 0x302c8014302b05b8, 0x301e3063301d155e, 0x2fe14f612fdfef3b, 0x2fd8ec4d2fd84dfb, 0x2fcf4eed2fca3f13, 0x2fbbfa802fb00338, 0x2f7b92602f717857, 0x2f61a42a2f610643, 0x2f5e76c12f5b4859, 0x2f56383a2f537e50, 0x2f4a13ae2f42ee5a, 0x2f429df52f412bf5, 0x2f3aa3992f2bce39], fw [0x345c91b234524ea0, 0x344d9f8f3446cff0, 0x34264786341f9162, 0x341bdb2e341a3290, 0x3414d471340ccc2d, 0x340af0ae3406658a, 0x3404e4a933fb1d7f, 0x33f58ad733f471c6, 0x33f0ecc133e81afe, 0x33d882bc33cf5d04, 0x33cd51fa33ae3513, 0x33a7f89f339aa54c, 0x3391181833869ec8, 0x337d0027336ab74f, 0x3361598c3351b0ef, 0x33513203334bd825, 0x334388a73340a8fb, 0x3339f52433349550, 0x332bc9973321032c, 0x3318c0ca3314ced8, 0x331040c432d97be2, 0x32d812a732d04a3e, 0x32c0917932bf2997, 0x328ad0db328899d6, 0x3280659e3273ffc5, 0x326bb0e0326ac8a4, 0x321ed30332156ce6, 0x321014cd31f5c957, 0x31e8eb3931e70f5b, 0x31dc99f931d4c784, 0x31ccacd431cca7c7, 0x31bd766031bc29f0], fw [0x37579a3a3756f977, 0x373bb2d9372fe678, 0x3723938837215acb, 0x3713bd653712ea35, 0x370b05f1370ab55a, 0x36c7f66436bf227f, 0x36bd738e36b43830, 0x36b3085136b1bd76, 0x36a03791369c4ff2, 0x36948c42368dd469, 0x366371e33657b40c, 0x36495cd4362f9f19, 0x362f877c36207255, 0x360efd47360d921c, 0x36093d563605f8da, 0x35fd094635eecca3, 0x35eb694235e9217a, 0x35e46d3e35a75f8b, 0x3597423635873a29, 0x357e201435786d4b, 0x3569884635486733, 0x353c01e3353bdfb1, 0x3539c57035237fdc, 0x351b5a4f3511db3d, 0x34e3c38434e00006, 0x34df0c3934ccf6ab, 0x34be8b6434bc347a, 0x34b4228634ad983f, 0x34a2e95e34a2be23, 0x34a1834934873f60, 0x347a7cd03476ff90, 0x34713fa2345dd315], fw [0x39d000e139cff130, 0x39ce7a9639cd52d7, 0x39ca072e39c1e6e7, 0x39bb631039ac06f7, 0x399fc526398e499c, 0x39667367395ffdac, 0x395bcad6393a66e6, 0x3937edbd3931eb02, 0x392ef41d391d043e, 0x39180fc139005b24, 0x38f12e1738f03eb9, 0x38eecd1338ece57b, 0x38df2c7338d425fc, 0x38b9971338a62d17, 0x389a6585388c8716, 0x3881ff11387643bf, 0x387107423869df01, 0x3849789438479c32, 0x3842f4bd382ab2b4, 0x3826f779382500e9, 0x38224899381c3c37, 0x3810cadc37feffd5, 0x37f8518337f58097, 0x37ee130937e1e799, 0x37d6e76a37d58bb2, 0x37c8c09237c32bfe, 0x37c13f2937af898f, 0x37aeb57e379b234a, 0x378b6cd837877297, 0x378407f8377eb4a4, 0x377dcc2e377cf48d, 0x377abe03375c2eee], fw [0x3cd0d7cd3cb6b236, 0x3c9365f43c77735c, 0x3c771f603c66f3d5, 0x3c599a2c3c3bdea0, 0x3c3663fc3c2d55f8, 0x3c2aa69c3c18cc68, 0x3c14c1a33c098a1d, 0x3c082e653c044e83, 0x3bfe97aa3beb8e3a, 0x3be8b1d73bd8652f, 0x3bb9daaa3bad60b6, 0x3b914f8c3b8f4156, 0x3b5a50403b57391c, 0x3b54e76f3b548450, 0x3b47839c3b4474a9, 0x3b44601f3b41a69f, 0x3b4190ef3b3acdbf, 0x3b1ea1393b05ba07, 0x3afb045e3afa9917, 0x3af8845b3af08ae4, 0x3aee89ff3aecc94a, 0x3aec73373ac08815, 0x3abd964f3aa62791, 0x3aa41d143aa23722, 0x3a968b353a7bff87, 0x3a68ad0c3a67bfab, 0x3a6667873a531508, 0x3a4cfe0e3a36782b, 0x3a29d2503a0e86da, 0x3a0ad3a03a00b153, 0x39fe592f39fc35cb, 0x39f690e439ee1722], fw [0x40604a57403f24df, 0x403eefdd40331095, 0x403295b540313a5d, 0x402bf3d340196e51, 0x3fd0b44c3fca3efd, 0x3fc3f23f3fb8e553, 0x3f98210f3f952e38, 0x3f75ef503f720e4b, 0x3f6e5a073f5709d3, 0x3f5074b43f4b6c0d, 0x3f4416833f320634, 0x3f2a3a113f27e327, 0x3f0e980b3f0d31f6, 0x3ef66ed03ef03902, 0x3ee564c33ed8ca44, 0x3ece5c583ec8b0ac, 0x3ec6756b3ebf13b4, 0x3eb33dab3ea73566, 0x3e9c1f3e3e958731, 0x3e8b400f3e85e13d, 0x3e84bc383e82ab2a, 0x3e8286f03e6719b2, 0x3e5e4cf73e5380e0, 0x3e4c840f3e14f94d, 0x3df881703df34275, 0x3db786d23db102fb, 0x3daef1ed3dab72cd, 0x3d937f783d800008, 0x3d4788fa3d43b1f2, 0x3d3102c23d1ee3d7, 0x3d1e40483d13365a, 0x3cd75f8d3cd5f223], fw [0x43fb700b43f4c7b7, 0x43cbac5943bef954, 0x43bde35d43a0fcba, 0x439aa2ca437f9510, 0x436aebbb435cdcc4, 0x434702ae43447896, 0x433fd4a9432c9d9f, 0x4315acea42ee31fa, 0x42ee0fc842c4d373, 0x427f26c242768473, 0x42740640426b2164, 0x4266b659425a3a98, 0x4250631e42423b02, 0x4222a29e422189c8, 0x421c914b42157407, 0x41fa8eff41f71b85, 0x41ea8e5f41e8ad99, 0x41e7668941e66cb0, 0x41e6548841c87ba7, 0x41c283a341bbafb0, 0x41b2a2bb419ea795, 0x419ea0ca41858eaf, 0x417db5af4177c0ca, 0x417654a5416587d9, 0x4150e2fb4131f685, 0x411e5240411756dc, 0x40fe385440ec253b, 0x40dd7cbc40d33343, 0x40bd957a40aeb91c, 0x40a9c213409b3629, 0x4091b101408a42be, 0x407eba3c407bd4e0], fw [0x46af86e6469cdcdb, 0x46971c4e4692c4e8, 0x468b76a74684b441, 0x46849a37467a9c0d, 0x464dd399464c959c, 0x4633358d4619d1df, 0x46190f634605f651, 0x45f5265645e7b56b, 0x45d9a36a45c2faf3, 0x45b9805945b5317d, 0x45a67c6c45a006e1, 0x4586db6645845aab, 0x457ec9744572b3a8, 0x456e55654556f606, 0x45471c0b452f24a4, 0x4529739245278c1b, 0x451aa7f0450e5f05, 0x450ad04a4508376e, 0x45053da244e44ee2, 0x44cd64e444c5ed7c, 0x44bce57144b55eed, 0x44b474a244a7be4e, 0x44a5eb4044a3422a, 0x44977b92448e1b3d, 0x4477e24f4471c792, 0x4471929044653868, 0x4460614d445b3308, 0x445ad944444d58df, 0x44492fdf443e4dd0, 0x443c3397443582d3, 0x442643fc4423cf6a, 0x4408b4444401e7e8], fw [0x498204e64972d902, 0x49608bab495fa748, 0x495774654950eb1b, 0x4946e354493d72fd, 0x4937e05549330fe4, 0x4928813249262cf3, 0x4912e41349112914, 0x490f0f03490c8f54, 0x4909693348f0c252, 0x48ed70cf48e0a473, 0x48e0220748df3a84, 0x48d2c85f48cbd409, 0x48b4743c48a5f44a, 0x489b1b2b48917dad, 0x4890106a488f73bf, 0x488746e04883bb28, 0x486e064d483c32d4, 0x483bbd2a48272bc1, 0x48244ee9481ab8bc, 0x480c993e47ff2e25, 0x47f8aa4e47eba0c5, 0x47eb51cb47d752a8, 0x47cbcaec47c740eb, 0x47c5660a47b5cce1, 0x47b4cae847a91190, 0x47a36f9f479656cd, 0x478a6660477f82ee, 0x47612f5e475a81f9, 0x4753e244473e9aa1, 0x47397cf4472f0eb1, 0x46f2b23746dcd11b, 0x46db44f646da007d], fw [0x4ca43b6b4c9f778b, 0x4c8d68974c8a5a25, 0x4c5061b54c3d393e, 0x4c3811544c31188b, 0x4c30c7124c2e7637, 0x4c0ee1bb4c0717cd, 0x4c00eb284bf7a179, 0x4bdf94924bd1558e, 0x4bc7feba4bc3b2dd, 0x4bc3a8564bc38347, 0x4bbfc77d4bbd0913, 0x4bbb606c4b8f09e4, 0x4b8a00ed4b876128, 0x4b837d164b81ad9a, 0x4b816c084b6e22f1, 0x4b6a71794b63c7a1, 0x4b5861ff4b5568da, 0x4b4238df4b3fb97b, 0x4b2b5d784b2a7be1, 0x4b2868124b1ad344, 0x4b1a43c74b061c6f, 0x4afdb7a54afa59bf, 0x4ab2e3264aa8aaad, 0x4aa772ce4aa5e49b, 0x4aa1c69c4a9fd7e6, 0x4a9ac7c74a898fa4, 0x4a80229e4a699685, 0x4a60a3df4a3d221a, 0x4a3774bf4a366c5a, 0x4a00e0e249ce43c0, 0x49beebac49beacb5, 0x499dae4549878690], fw [0x4fa262a24f989cc7, 0x4f962d9a4f93b4dd, 0x4f7c27774f6c7a98, 0x4f4cc68f4f4bc67a, 0x4f2ed36a4f1b5ccf, 0x4f136cfb4f110959, 0x4f0be5a54f064daf, 0x4ef5f5b44ee060e8, 0x4ecfdcef4ec26c86, 0x4ea706914e8fb908, 0x4e8f7e174e8cc23f, 0x4e671eb84e63fa88, 0x4e529ad24e4f969f, 0x4e4d66404e36776e, 0x4e2d2edf4e25a8ba, 0x4e20d6614e176878, 0x4e0f70124e0ac0b0, 0x4e091b814e00feac, 0x4de5a4ee4dd6b471, 0x4dd635714dd050f8, 0x4dcf1b2f4dc52496, 0x4db9c4dc4db64e22, 0x4db243cf4d7d76c6, 0x4d7787464d75f566, 0x4d41b1b64d4094ad, 0x4d3d6d324d31c66b, 0x4d3082204d29f398, 0x4d03c4124cfe20d9, 0x4ce250a54cdc6a28, 0x4cda133e4ccef5cb, 0x4cc2b31d4cc0c822, 0x4cbf620d4cb9e993], fw [0x52c25bbb52b10ced, 0x5288b28e5277a8c2, 0x5275710e526494c6, 0x525da06b5231cf61, 0x52305c5d52282c6e, 0x521847a15214c03d, 0x5211ed3652115f14, 0x520c85f151f0427f, 0x51de4b2551da3c81, 0x51bfb33951be6be7, 0x51b9018651b34457, 0x51ae16a0519e033c, 0x51888ae8517ddc70, 0x5168e77b515cd47f, 0x5159d40a51591d87, 0x51538cd45153815a, 0x514cd2e1510f0cdb, 0x510c8eee50f204c0, 0x50eec37850ec6189, 0x50e64aba50c9ca0d, 0x50c3636a50be339f, 0x50b288b750ab8249, 0x5095809c5085644a, 0x50830468507585c6, 0x506eac4c5061c913, 0x505cdf655052af80, 0x503f661450366b7c, 0x502ae28250252f06, 0x501bc7a6500e2fe3, 0x5003c2134ffb8c34, 0x4ff3882f4fcd3ea4, 0x4fc9d6074fa94b9c], fw [0x552862bd55164b53, 0x551480bd55067674, 0x54fff29d54fba996, 0x54d93a1754c8f660, 0x54c8829d54b556d3, 0x54a8d0c75486f5a3, 0x54855233547fd48b, 0x5478d4ac54744f62, 0x54702dbb546efb26, 0x546c8f8f546bb35e, 0x545d8535544a8766, 0x5446f9ce54447077, 0x5439f26d54370bc2, 0x5430ae535430162a, 0x542a9a59542048b0, 0x5408789853ff8651, 0x53cb3f7a53c0a477, 0x53c0350053b34c4c, 0x53a8ad7e53a4eba5, 0x53a2185e539f1d4b, 0x539546f55384f444, 0x537dccc15379a0cd, 0x536ebb56536e77e8, 0x5364187353594dd2, 0x5358ac8353523758, 0x534ad24953335d5b, 0x532752a053222b0c, 0x531e09c4531da6a5, 0x531185325310c106, 0x530cf65152fd2c5a, 0x52ea7c1b52cc19d2, 0x52cb627b52c3bb6c], fw [0x583ac9dc58389d7a, 0x583446055828ce8c, 0x581df27c5810be84, 0x57f2d7b357e1caa5, 0x57bf603057bc02e9, 0x57b1243e5796ac72, 0x5786516d578207a8, 0x577e4abf577a942f, 0x57765c165775ffcb, 0x576a392457595b4f, 0x574b12b1572affd4, 0x57292b1657202c28, 0x571d1ece571a65bb, 0x570c70d456f91744, 0x56e9563556d0801a, 0x56c5142a56bf9125, 0x56bc106256a8bd09, 0x569432045684f876, 0x567f5d4c566babea, 0x56563543564ba945, 0x56448fe9563edda4, 0x563d043b5638f4c6, 0x5633198c561fa4ef, 0x55f10e9a55ebf1fd, 0x55d0a5ef55cf764e, 0x55bd9ae155abcaf3, 0x559eb439559d8ccf, 0x55962a8e5591efc5, 0x558f7732558681f1, 0x557408cd5572599d, 0x556966525540d959, 0x5539c67e5529ca36], fw [0x5bce12515bca662d, 0x5bc5cfcc5bbf3007, 0x5b94aef35b8e3d05, 0x5b5ee14b5b4018bc, 0x5b3c82d25b1bf8e8, 0x5b0d9aeb5afd3823, 0x5afa7e7d5af5bff4, 0x5aeeb3155ae2b237, 0x5ae02c1b5ad5fa4d, 0x5ad53c685ab57f50, 0x5aaed95b5aab14c1, 0x5a8fc7ee5a8d05f5, 0x5a6870ad5a587567, 0x5a54c1c159ee1aea, 0x59ebc4f359eaac1d, 0x59e6658d59ddf3d6, 0x59da8cd059d02f82, 0x59be539759a85267, 0x5999e5745983d4d5, 0x597b5eab59737c0c, 0x595893c8594eb104, 0x594d86015943a374, 0x593c7d63592cc377, 0x58fd4da358f8aa86, 0x58e1900158daa5a5, 0x58d4802958d17b22, 0x58bea8c358b9cae1, 0x58a9d20758a5192e, 0x588c850e5873fe7f, 0x5857617f584e4d6c, 0x584e2fb55847dc91, 0x5842631e58408f6d], fw [0x5ecba8ea5ec7fd49, 0x5ec26aa15eb55c79, 0x5ea963865ea2ba6f, 0x5ea1dba85e9bc4d7, 0x5e987ad15e8c5ad6, 0x5e8622a05e6b34fe, 0x5e62a0195e5c1adf, 0x5e5999ab5e307e96, 0x5e078f5c5dfc57e2, 0x5dfa19e35ddb8bae, 0x5ddab8e25dd75f1d, 0x5dbec6db5db1b60d, 0x5d935e355d89b871, 0x5d8955525d83349a, 0x5d81563a5d683226, 0x5d6474065d5e5b6d, 0x5d5ae4e45d2f6a19, 0x5d2d04bd5d2b4d39, 0x5d1c9b945d19e7ae, 0x5d0d48585d086f29, 0x5d0297065cf3ca05, 0x5cece9095cdabfd0, 0x5cc6da2e5cc59d12, 0x5cc04c865cbd521e, 0x5c9d7e0e5c92cb7b, 0x5c7b5c4d5c573d92, 0x5c479a9f5c41ae2e, 0x5c32ed305c2b61e6, 0x5c2b106a5c2983a2, 0x5bf5f7125beec254, 0x5be956a55be3c6f1, 0x5bd496285bd1d699], fw [0x627e1788625b00de, 0x6221472961fa4814, 0x61edb65561ec2284, 0x61e8366061e1e6df, 0x61dcca7061c23b82, 0x61b3f8ed61aa38b1, 0x61968299619007da, 0x618bdad5618a62c4, 0x6184362461547972, 0x6147f35561314787, 0x612c891b6120824e, 0x610e85b460f38320, 0x60eb0bf960b8479f, 0x60b757f260af5c71, 0x60ac902860a7cf22, 0x607f63ef607be863, 0x607354d760684d6d, 0x6060135b6057a0aa, 0x60512923604822f4, 0x6046e40c60366604, 0x600731db5ffa9ef6, 0x5ff780595fe7c56d, 0x5fe6229f5fe22ebf, 0x5fdc7fd05fd2a753, 0x5fd103115fc6f054, 0x5fc60ded5fb4c31a, 0x5f91e86c5f7c7cba, 0x5f7b313d5f6f2585, 0x5f60dac35f48a543, 0x5f4677755f37fef6, 0x5f1e34505f1ada84, 0x5eeb83385edbc0c0], fw [0x650b245165089d09, 0x65037b396502ea40, 0x64fae8c064e4ca57, 0x64e14cc964cba848, 0x64ad302564ab475b, 0x64a5f78a64a59183, 0x64a335936499de41, 0x6494be336488c8cc, 0x6472cac16471fe0a, 0x646e4079645773a0, 0x64565aca644c17c8, 0x64485589642208cc, 0x641e183264177fd9, 0x640a629363f7988c, 0x63f61c0c63ed16ee, 0x63e8427f63e2940c, 0x63cc5b1e63c0c3ce, 0x63ba5fb163ba1fd9, 0x63956da36381a665, 0x63691260635ccc16, 0x6353c695634e220a, 0x63485aa56338b208, 0x633799ed6336f83a, 0x6333dba963327594, 0x631b96696306fe32, 0x63046a9363000e02, 0x62fafad862f29437, 0x62e7ff2c62d60f0b, 0x62ce059c62b8c553, 0x62b38b3e6298388f, 0x628f3752628e60ff, 0x628bf1fe6285217d], fw [0x687e58e4687c560d, 0x687bab0c68785e4c, 0x686faea3686e8325, 0x6869a9686868068f, 0x685ea2f16855ecc7, 0x6855e929684867a0, 0x68445f0868276f59, 0x6813855867fe4e63, 0x67fb843767d75238, 0x67d741a767c504a1, 0x67a50cc9679660f9, 0x678f719967897cca, 0x6780c4bd67741dd6, 0x67651847676470ae, 0x674549cc6742c6b0, 0x671aa25067084923, 0x66f6a5df66c88393, 0x66c2ec3f66beba15, 0x66ba636d66b56e06, 0x66b2dc3e66a0ca7e, 0x6695324f6692a05c, 0x6692322e666f0b6e, 0x665dd34b6647f083, 0x663eb525663d8546, 0x662ee0e7662ceac7, 0x65f4933565d8cc35, 0x65d21e9265d02293, 0x65bdaf27658cdbc5, 0x6579499865774917, 0x656c863a65616ea1, 0x654d0e4a653ff104, 0x653f17bb6511378a], fw [0x6b92ab5a6b873350, 0x6b825ed56b4e1699, 0x6b43e6946b3b8569, 0x6b3892276b37ddab, 0x6b2ec5536b227027, 0x6b13f49e6aed0620, 0x6ae2a69a6ae19a30, 0x6ae1027f6adabd27, 0x6ad466586ad37450, 0x6ab9c7646a8e894a, 0x6a8856716a85160c, 0x6a8222766a5db23e, 0x6a5b1a156a51d4e3, 0x6a4fae256a4a0eab, 0x6a2071c76a1f46a5, 0x6a10a84d6a067c7c, 0x69dd91fd69d5a846, 0x69d477ce69cdfbf4, 0x69b453f069b0c57c, 0x69add01969a5861a, 0x69a0a29b6990d51d, 0x697c66ac697293b7, 0x695461de691ca3af, 0x6903a17e68f06447, 0x68ed707868e4886b, 0x68e09f8468d7856a, 0x68d1cc7368cbdf9b, 0x68b92eb568ae56e5, 0x68a51b1668a0e32c, 0x689e98fb6892ec62, 0x688db625688c85bf, 0x688ad8196880a636], fw [0x6ed375916ed15a41, 0x6ece5cf46eb5a403, 0x6eb307756e9d3c10, 0x6e7ab5f76e775631, 0x6e75fa896e698809, 0x6e6347396e462520, 0x6e404b5e6e2c727b, 0x6e2881ed6e25dc8e, 0x6e16d1ea6e125ddf, 0x6e09d0c16e084af9, 0x6e04c66a6dea537b, 0x6de612496dd65d8e, 0x6dd0b8096db95573, 0x6daf61ee6da3489a, 0x6d929abf6d765eee, 0x6d74ed486d5d8abf, 0x6d283a776d216a21, 0x6d0a8ea56cf3695c, 0x6ceaa5176ce292c9, 0x6cad367d6ca25c6c, 0x6ca021f06c9db34f, 0x6c89512f6c66207c, 0x6c5fa99b6c54ea86, 0x6c4df4ee6c4d958c, 0x6c3b2bff6c34d5b3, 0x6c3451be6c30f116, 0x6c298e326c1d6515, 0x6c14f3bd6c0d92cc, 0x6c0cc4de6bf2a134, 0x6be417216bd450cf, 0x6bd28f536bb2f394, 0x6b94f9f36b940712], fw [0x718db0e77185807d, 0x71797bcc71777a02, 0x7176881e716c8fc8, 0x713d1fb071391276, 0x712a271d71280c37, 0x711d47ca7100d19a, 0x70f6686670efd401, 0x70edac3370db5ff0, 0x70daba1b70cf4f77, 0x70c1945070bc8431, 0x709980037092902d, 0x707da2577065bb55, 0x70586a6070479670, 0x7045829070449b69, 0x70414f3e70343f08, 0x70176fc170115079, 0x700f3538700a54bc, 0x700a254d70006f6a, 0x6fbbb7526fb5aa65, 0x6faac6686fa61372, 0x6f9fe66c6f94c578, 0x6f88f7d36f86f645, 0x6f80d2d66f80b94c, 0x6f71bca86f6f29e6, 0x6f66976d6f66611e, 0x6f4f79516f4e6f34, 0x6f4554346f43b684, 0x6f3e0aec6f34a6a2, 0x6f16e9a76f0ee440, 0x6f0cca116f0b0777, 0x6f0860696ef73a4c, 0x6eef98866edbafca], fw [0x74808846747c8b3b, 0x74751c56746e221e, 0x7458c53574563336, 0x744a127474476266, 0x744156f3743404aa, 0x74222848740ca318, 0x740c37ae74081091, 0x73fc6a9873fc4487, 0x73fc0f8573f29d0f, 0x73efb55d73ed5ef6, 0x73ecec1473e81559, 0x73e674c773db6742, 0x73d41e3d73d3acd4, 0x73a2d3947388525c, 0x7386f236737be701, 0x737ae31e73765937, 0x737651e87338b099, 0x732b79af7323fb87, 0x73139eb87308a725, 0x7303fcf472fe9b0f, 0x72f8346c72e759b9, 0x72cd9c3472ca519e, 0x72bb338772ac168f, 0x72a0b43f727ea1a5, 0x72785db0725bb219, 0x7256b80f724300e5, 0x723193027209a3b7, 0x720984bf72088ae1, 0x72020fa671fdd739, 0x71f2cb0071cd55a1, 0x71caa7dc71b0f879, 0x71af7cc071a94499], fw [0x77e09bf577def95b, 0x77d2a1de77c2de29, 0x77c2a011779bcd1f, 0x778c2a2c7789c63f, 0x774cc5ce773e4451, 0x7730ea767730c55a, 0x772dec94772da1c3, 0x77259bba770e0b19, 0x77085c8776f8b3ea, 0x76e9cd3b76d2cc92, 0x76a0846076953cdf, 0x7679417976712c61, 0x764f0685764af367, 0x763a03db7639e6bd, 0x7637c82e763527fa, 0x7630305b762e568a, 0x761a36a67612b6d5, 0x7610c7a475d564fd, 0x75c5d5fe75c41f0c, 0x75bc6fe175b9c546, 0x75b7aea775a38c58, 0x7597a385758fabc4, 0x758e1ed4757fa34b, 0x7564795b755e51c6, 0x755b884b755abdbd, 0x7535eae575257df9, 0x751bd1ae7517c3c4, 0x74e466f574dcc955, 0x74c2af7074bd8390, 0x74b6556674b494f6, 0x74afa6fa74a3430f, 0x7499c9b37498d21d], fw [0x7b2be6d17b2832de, 0x7b24cf297b1f9df9, 0x7afe9d357af03a67, 0x7ae2b5d47adb8965, 0x7ac10c477ac08f0b, 0x7ab9da327aaf52f9, 0x7a9be1127a917730, 0x7a831e6e7a61c32b, 0x7a20c6f67a0953f5, 0x79ffc5a379fe47e6, 0x79f9092979f0548c, 0x79ee664679ec67f9, 0x79eb20d479db1896, 0x79bb6e2c79b5ac2a, 0x79b544d979b49517, 0x79af653179936a42, 0x7991045b7990f479, 0x798b5dd7797d5ec4, 0x7956c20779538519, 0x794d9b2579254082, 0x791d9bc7790e4a87, 0x790b14b978e304de, 0x78e05a7c78cf5014, 0x78c7eff278c25d4a, 0x78a6a4c1788eec7b, 0x78860f347873f9a6, 0x7871944a7859896e, 0x78549b3a784b3ae5, 0x78488644782001a9, 0x781e028b781b6813, 0x7815f1d5780d9953, 0x780a1fa377e20d9b], fw [0x7d45e6027d277a3a, 0x7d2159fd7d1e7fd7, 0x7d18c7847d16309f, 0x7d14940d7d127a5c, 0x7cfed2007cea5052, 0x7ce4039a7cd8edfd, 0x7ccc2eab7ccb11a2, 0x7caa6f1e7c9f2c9f, 0x7c9d41af7c9129e7, 0x7c6ccd9a7c62990c, 0x7c61c4cd7c609a0e, 0x7c5eed3f7c54d5f6, 0x7c51eb217c5145a2, 0x7c4d30127c446688, 0x7c40dad07c3f9fd2, 0x7c3bed167c2eb860, 0x7c2c062f7c208d54, 0x7c1577507c14d71a, 0x7c12344a7c079d79, 0x7c06067b7bfd4c6b, 0x7bf542c47be0a22e, 0x7bdea2927bd7d864, 0x7bd2fced7bcc03e4, 0x7bca93ee7bc94b94, 0x7bc077f07bbb9580, 0x7b9a93a97b98bea0, 0x7b8d59d77b88ea94, 0x7b85b7cb7b5bd283, 0x7b5578b17b5570c7, 0x7b5415957b4c6b5d, 0x7b4bc1687b478608, 0x7b33e43c7b2d4354], fw [0x8076969a8064daa3, 0x805d16c78050a584, 0x804779cd804113aa, 0x803eb743802fc8be, 0x800df6d0800d815d, 0x7ff530fc7fea2110, 0x7fbbc49e7fb7f8b8, 0x7fb43fbd7fa063fc, 0x7f98db197f813fe5, 0x7f80a2ef7f799c1e, 0x7f6328907f5cc217, 0x7f5087147f45609b, 0x7f421f5d7f3d4e08, 0x7f3be0057f346b21, 0x7f2d93037f2cdf97, 0x7f14f98a7ef331be, 0x7eee86977ee61059, 0x7ee5ee277ed6436f, 0x7ec5a2e57eb77967, 0x7eb5c1217eb19b41, 0x7eacbd027e9b864e, 0x7e9635637e8cea32, 0x7e8be7727e88b7ad, 0x7e7705217e67be32, 0x7e65ca557e5a59e4, 0x7e1dc3877dff08c4, 0x7dfa38ef7df40109, 0x7dee45677de9a17f, 0x7de207e47dc0662b, 0x7dbe008a7d9d93df, 0x7d7455d27d64cd02, 0x7d5cf67f7d5acded], fw [0x836eaea8836bf55d, 0x8355bc6f83502739, 0x834f9e3c834ec6ce, 0x8341dc1883404eeb, 0x833afec18331d362, 0x83299a408318b30c, 0x831890da83071dee, 0x82fe0cce82f6fc25, 0x82d2d94c82b434f1, 0x82ada1b982abc8ef, 0x829d80908285387c, 0x82794fba826fb3a7, 0x82590629824e3861, 0x824cd8b0824b44cb, 0x8245a2da824473fb, 0x823fee9e823004eb, 0x82077bcc82036299, 0x81f3870a81e38127, 0x81bad95281afc4c1, 0x81a2c49681a0fc72, 0x819a457081931641, 0x81736dca81694fc5, 0x814b4eb88148d352, 0x8147a091813a8273, 0x812703038116a64d, 0x8116008e810ee58a, 0x810915a881063d64, 0x80fdb45580bdcbdb, 0x80b4c3d080b0cb26, 0x80ad545180aa6483, 0x809989d0807f8b02, 0x807c81b58076de7e], fw [0x85ed7c0585dff43f, 0x85d9a18f85d2f316, 0x85cf0cde85c9a599, 0x85c7813085c39446, 0x85c15a6b85b3a4d6, 0x85ad622785acd217, 0x85943db28592cc0c, 0x857b8b8f8571b052, 0x856aaa4e856833df, 0x855b22e48559a5b6, 0x8538e017852c91aa, 0x8519f42785056580, 0x850213fd85014792, 0x84f2957784e6f3b6, 0x84d8f98084c9ae96, 0x84c7b9ab84c3ab01, 0x84c03b3084bc8bb1, 0x84917f48848a975f, 0x8487158c846aea7d, 0x84611d608460dff0, 0x8452b4778432ea56, 0x8421d21c8420f386, 0x841a6faf840fcf28, 0x840408bb840289c2, 0x83f70c8483e8022a, 0x83dfa63883d915c3, 0x83c680e383c00b92, 0x83bf33c683b51a9f, 0x83a18a7283985bf7, 0x8392f58d83894a74, 0x837f22bd837c15e9, 0x8377614d83770b49], fw [0x88b8a68188b80c2b, 0x88b76edd88b7406c, 0x88b6ce8888acf41e, 0x88ac98768896d068, 0x88842a9088812b9d, 0x88728433885efd1e, 0x885104f28846c4ac, 0x88354e858829af37, 0x8807644887e87b7b, 0x87e41f6787dcd92c, 0x87dc85ce87d99413, 0x87d8578d87afb73f, 0x879e9810878afe48, 0x8781df4c877d54a8, 0x877c8473876c22ae, 0x876195488749aad6, 0x87474bd2874213ec, 0x873a0e3687265d42, 0x87161dcb8715bed5, 0x871255168710ce62, 0x87017a6386fdc8f7, 0x86eb7b9186e47248, 0x86ccea2f86cbc2dd, 0x86c956d786bd99ce, 0x86a79bc386977f49, 0x8692a6268688c272, 0x8688822386816e03, 0x867716ae866b3515, 0x864dd2fd864c50db, 0x8639648c862629bd, 0x861ac013860eab1d, 0x860db95486013d93], fw [0x8b4ee4498b37b3d7, 0x8b3454118b312ea3, 0x8b299d2e8b2685e9, 0x8b0832598afd6426, 0x8af67c5d8ae3c737, 0x8abef6718aba4ae5, 0x8ab577388aa7515b, 0x8aa675dd8aa31f7f, 0x8aa0f7bf8a87b518, 0x8a83d4168a79300a, 0x8a6a27c78a5c405b, 0x8a51599e8a4f71c6, 0x8a466a678a45449f, 0x8a3f1ede8a3e1f49, 0x8a2bb73c8a24d46e, 0x8a1354eb8a0c12a9, 0x89f732a789f52e27, 0x89ec4c5e89de1468, 0x89c6f98e89c137bd, 0x89c0947a89bdad02, 0x89b8d54a89b61672, 0x89aea068899941b0, 0x898eb8668986b23f, 0x8980a6658978baa8, 0x89654be7895aac77, 0x895281ae894f0f6d, 0x894ea2d2894508eb, 0x8933ea4589297a27, 0x8915586089065e57, 0x88fdf90188e5df87, 0x88e5d3b588da62f5, 0x88d72a4c88d1f19d], fw [0x8e211f268e183467, 0x8dfb03a28df99c41, 0x8df610568df3ebaa, 0x8df182ea8de7c496, 0x8ddce8498dd065ca, 0x8dc8d4288da38535, 0x8d7d86b88d75bacf, 0x8d67371f8d65afb0, 0x8d60c5da8d44b140, 0x8d3370b98d2c37a3, 0x8d17779c8d06eb3a, 0x8cf9d14b8cf1d0af, 0x8ceb49348cea7c5c, 0x8ce9e31f8ce475f8, 0x8cdb97e58cbe5d26, 0x8cb9e70e8cb6f378, 0x8cb5ca2e8ca812ba, 0x8c97c54d8c89d1c0, 0x8c8499368c67f138, 0x8c6292668c5e62c6, 0x8c5ad5268c5289ed, 0x8c4e7fff8c45e159, 0x8c3744738c3676ba, 0x8c2f66c88c19ee49, 0x8c12a3008c0b6d14, 0x8bf8e9da8bea2702, 0x8bd132e68bce2ebc, 0x8bb481ff8ba63120, 0x8ba129fb8b9fad49, 0x8b9788058b9495cd, 0x8b9437fb8b6e43e6, 0x8b54e3228b50148b], fw [0x91032df690fe54d3, 0x90ed2ed890e567e8, 0x90dcbec990c736fa, 0x90bfb6ae90a523d4, 0x90a5133990a12a2a, 0x9090aab490816594, 0x90811b79907a59ca, 0x9072d92a90666508, 0x904ba2ec9045503c, 0x90441fea903ea1c3, 0x9038894c90381dec, 0x902d9059902adfbf, 0x90145d3a8fe43c39, 0x8fd3ccae8fcd8d88, 0x8fc8e3f08fc31dd9, 0x8fb9abe38fb829c2, 0x8fa2c4a98f9e2638, 0x8f75ab208f5eade1, 0x8f508ae28f283a5e, 0x8f21fd198f20969d, 0x8f1c65618f15e823, 0x8f1197368f06f9af, 0x8f047d358ef9a27a, 0x8eed27dc8eeced98, 0x8ee974988ee9127d, 0x8ed75fe68ed0747d, 0x8ec1d63f8eba57cb, 0x8eb79e258eafc8e0, 0x8e8600298e7d4026, 0x8e77e7528e5cff0e, 0x8e5a112d8e527a3e, 0x8e4ce7968e3541c2], fw [0x943c83979432a83b, 0x9430747f93f42669, 0x93ea9fa393c6cc96, 0x93bc521793ba517f, 0x93a84dd393a0fab9, 0x9398f16893945219, 0x938f5c51938da43c, 0x93832d959361e0f5, 0x93488ad693227d35, 0x931e9b0692d2f124, 0x92c1752f92bcf289, 0x92b2e8a092b27359, 0x92a0696092888e69, 0x9286cb9f9282d3de, 0x927cd6d592796dc1, 0x92727c2192536f81, 0x9244063a92434248, 0x9236bc03922a5545, 0x921bdfe6921afef9, 0x91dd7a6991cf1f30, 0x91cec0c291cd88f6, 0x91c22b7e91b8c0d0, 0x91b6b10591b6730d, 0x91abc41e91a93c9b, 0x919392859193688d, 0x91820474917e9368, 0x917db76c917753f3, 0x916977a49160c7d7, 0x915c1224915946ca, 0x9156c793914af044, 0x913e75e2913b7a8b, 0x9120ff8e9118048c], fw [0x97be42c097bb9b15, 0x979fb3b4979e024d, 0x9794790597811b0d, 0x9774f1df976b04af, 0x974b71c7972d4ee2, 0x9729bc589719ebbe, 0x9715be51970b41b2, 0x970b1b6e96ef953c, 0x96dbc34d96da9096, 0x96c41dda96b34726, 0x96af798896a2f320, 0x968c7a6996830f10, 0x96731ccd96695eb6, 0x9656ae18964f465e, 0x96475516963ce193, 0x961e7a84960b01ef, 0x95dbdf4e95d6cfb6, 0x95d3c4af95be2c23, 0x95bbc33895b767bc, 0x95b72746957f5b2a, 0x9566b63495430d14, 0x95340f639530acd5, 0x952def579511991a, 0x9505842494fffdb9, 0x94db006b94d4c3df, 0x94c84de294c26799, 0x94bef87a94b03ad0, 0x949b78b49490831b, 0x948d67359486986c, 0x947262bd946fc9e5, 0x946aa4f594684ef4, 0x9459cbda94598bb2], fw [0x9ac72f239ac327d9, 0x9abb67719ab0fee9, 0x9aab7b7a9a905930, 0x9a800be79a778315, 0x9a6ed47b9a6c8552, 0x9a6c17259a6b7f74, 0x9a69238f9a689e0d, 0x9a5dea269a4fc004, 0x9a3b34ff9a37f37d, 0x9a27629799e82f33, 0x99cf3d7c99aa8c25, 0x99a76e4e9995ebdd, 0x998b3c94998196d0, 0x9966b2169956a535, 0x9950f392993468bf, 0x9931fafa992d84ec, 0x991a8bd3990a2df2, 0x98fd10ac98ec5ef9, 0x98d237fd98ce5732, 0x98bd7b7198b2e0b4, 0x98a48e2298864974, 0x9873a0b79867a74f, 0x98654aee9862025f, 0x985f5f659851d9a3, 0x9846e6469845e874, 0x984335b198398c8d, 0x9832382f982cc16d, 0x982b60219827722b, 0x981217799808d5d9, 0x97ef120b97d754e5, 0x97d7192597cc7487, 0x97c86a3097c74bab], fw [0x9ddc0f7d9dd0ba2d, 0x9dd0852b9dcdc7f5, 0x9dcd8fa29dbddf47, 0x9dbc5d909db43983, 0x9d92c7ee9d9179df, 0x9d8f435f9d8a49b3, 0x9d8a32679d83c5dc, 0x9d818fcb9d76847c, 0x9d1349269cf5b3ff, 0x9cf4c5649cf01e24, 0x9ce3805e9cdd4403, 0x9cdc67409cce87d5, 0x9cacf0109ca73ad0, 0x9ca5fe9c9c8db735, 0x9c8027fb9c65f434, 0x9c5bb5329c50d502, 0x9c4202209c38b2a0, 0x9c37fc769c2dda2b, 0x9c15d2819c130c6f, 0x9bff173a9bea2690, 0x9be966199be749d1, 0x9bdb49009bc38bea, 0x9bbeceb39bbc53ae, 0x9bbb6e0b9b99f4ad, 0x9b970ba29b7a978d, 0x9b69bae29b48c940, 0x9b4083a29b36e3d8, 0x9b2778cd9b18c091, 0x9b121a3e9b0d3349, 0x9b0ad6199b0615db, 0x9aee00069ad595d3, 0x9ad179d49ac9a7b3], fw [0xa064a370a04d88bc, 0xa04d178aa0231669, 0xa01a2747a00e7981, 0x9ff636519ff17166, 0x9fd264e19fd21365, 0x9fd0869d9faf6ce8, 0x9fa783589fa51d7b, 0x9f999e049f806db8, 0x9f7984c49f78d994, 0x9f7326559f7132d1, 0x9f67ba659f508c58, 0x9f4b1b229f46096b, 0x9f4039049f3ae7d6, 0x9f3704049f325d33, 0x9f3090679f27992e, 0x9f1ba7bb9f1374c8, 0x9f0b4fcb9f0b3641, 0x9f049b1f9eeb2811, 0x9ee422fa9edb3b87, 0x9ed9f6469ed3fda1, 0x9ecfd1299ec2fbe3, 0x9ebb9ad69eb55e0d, 0x9eb49de69eb084ea, 0x9ea37d169e9350b4, 0x9e872f169e5924e1, 0x9e5743509e52df3d, 0x9e43f6539e369088, 0x9e3408f09e310fd8, 0x9e2c89e19e16f552, 0x9e0ca9669e01e02f, 0x9dfdd3039df92cba, 0x9df780539de400e3], fw [0xa32168b9a300d62c, 0xa2efa83ea2ed7a70, 0xa2dd7120a2cab734, 0xa2caac20a2bacd72, 0xa2b53e9ca2ae787c, 0xa2a97f1ba2a88a76, 0xa2a82adca29c6598, 0xa28e79e9a28581f0, 0xa2809226a276b08c, 0xa2745c55a272abe5, 0xa268ccada25cf0ea, 0xa2581929a242c7d2, 0xa242b332a2401519, 0xa2369384a21f7782, 0xa218c58fa2074b82, 0xa2070217a1ecc9ba, 0xa1ec7194a1e4d852, 0xa1e2fc36a1e2345a, 0xa1d1d3dba1c800f2, 0xa1c18869a1adfb55, 0xa1adc47ca195f760, 0xa1919800a176f05f, 0xa16d7dd2a16c8196, 0xa1219655a10f93f0, 0xa102623aa1010513, 0xa0e55a1fa0d9dd83, 0xa0d4ad4ca0d407b8, 0xa0c39e8fa0a99a01, 0xa0a7c4bfa0a3854a, 0xa0a325baa09fb271, 0xa09b13f2a098745c, 0xa0987258a08cb7ca], fw [0xa6750897a6693637, 0xa64bb646a6478c84, 0xa63da445a6363a4d, 0xa61f1447a6177b05, 0xa5faa3a5a5e5874c, 0xa5d9837aa5d5705c, 0xa5bf32aba5baf6e1, 0xa5b2074da5ac324f, 0xa5a6db12a58f395b, 0xa5846f3ea584651c, 0xa57ea49ea55fb0d0, 0xa54e9c01a532ddd0, 0xa529139aa5209247, 0xa50acf2ca50654f7, 0xa4eef650a4ed1635, 0xa4cdb6a5a4cb41cc, 0xa4c113c9a4ba6db2, 0xa4b04560a4af3b38, 0xa4aea69ca4a240b9, 0xa49983aea498e0ad, 0xa498c18ba467044f, 0xa465e8c3a4565f6c, 0xa4552337a4070830, 0xa4033b66a3fe6ee6, 0xa3ef11aaa3dc4a9b, 0xa3d48f69a3be94d9, 0xa3be819fa3b7618f, 0xa3ac2777a3aab8fe, 0xa389c6c3a372dbb7, 0xa36df34fa363331a, 0xa346177ba3431667, 0xa33de6aaa32d827b], fw [0xa91b716ea914f2e4, 0xa8f3749aa8df6350, 0xa8d8181aa8afa004, 0xa8a9ed3ba89591ae, 0xa88b2c9ca887c5ea, 0xa882a3ffa86e951a, 0xa8632f00a85cab29, 0xa85b88aea859cd09, 0xa8567e09a855f1c5, 0xa84cc8e5a845d34d, 0xa83da7eea835b26a, 0xa8323bfea82b41c6, 0xa815e4dda8154374, 0xa80d126ba7fe769b, 0xa7fe1a92a7e23329, 0xa7cdcc94a7ca6db2, 0xa7c53039a7aa7e9e, 0xa7a891eca7a5e508, 0xa795563ba77736de, 0xa7763d30a771d4cb, 0xa76162aca73c709e, 0xa73a3682a733c6e7, 0xa73363c8a730b15a, 0xa72eef5fa72d3a6a, 0xa7232113a7144334, 0xa71044dca6fda2e4, 0xa6fb1d29a6fac990, 0xa6f6c5c3a6e8b51c, 0xa6dfb503a6d9788f, 0xa6d8ae32a6cb52af, 0xa6b29bb6a6ac7f81, 0xa6a97704a678eb35], fw [0xab7ed41fab6d5f34, 0xab66699aab66067b, 0xab58ecc7ab53bc31, 0xab38e89bab35e94b, 0xab0f33f7ab0f0a9b, 0xab0c1b42ab09e576, 0xab08b020ab06c29f, 0xab069f12aafdf562, 0xaad9e47eaad63e5d, 0xaad1c67daac7c373, 0xaab5bd06aaaf4c1e, 0xaaa1c751aa951a6f, 0xaa85d5f4aa7a2f37, 0xaa70a977aa701091, 0xaa66065aaa62957a, 0xaa616668aa4b893c, 0xaa4b5424aa429016, 0xaa3c354aaa3bd8d5, 0xaa2e4c09aa2bc8cf, 0xaa22ad90aa1b24c5, 0xaa08130faa01af20, 0xa9eef37ea9eb7632, 0xa9ea9990a9e627dc, 0xa9e48841a9e29d45, 0xa9e00a42a9ded502, 0xa9dc15d8a9d40d60, 0xa9d36912a9cce53b, 0xa9b14751a99f36ba, 0xa99b9630a979218d, 0xa976e4eea954c32d, 0xa94e5146a92f41eb, 0xa9204c93a91fe9e8], fw [0xada8407cada75b1f, 0xad98383ead924456, 0xad91fd95ad8494f8, 0xad7cccd4ad6c84d9, 0xad6bf266ad646e27, 0xad5f2ae9ad5b56eb, 0xad54d314ad487d7f, 0xad3a7e6cad358852, 0xad2e78d4ad2362e8, 0xad20efc3ad1bc9a3, 0xad1b5b8aad0c2f69, 0xad0a3572ad0786c3, 0xacf33423ace14dc9, 0xace08d61acdf8b41, 0xacdabb6facc83461, 0xaca422c0aca13a19, 0xac8da58dac8b41aa, 0xac8947ebac87dc24, 0xac862db8ac7f71d0, 0xac787600ac6fe9e7, 0xac6ebad2ac658f1b, 0xac5d99b4ac5803b4, 0xac48ccf8ac47e627, 0xac2d9b8aac22ae07, 0xac05a5ecabfd1065, 0xabfcdaf7abf84dc9, 0xabeb6203abdd29a6, 0xabda60ababce334e, 0xabc509b8abbed97d, 0xabb5fa1cabb3c1f8, 0xab97c4cbab96ec64, 0xab8e7cbcab7fbfb9], fw [0xb0e499e2b0d35047, 0xb0ae2afcb0a12342, 0xb0903c67b0892fe1, 0xb088314ab07c7ae7, 0xb07c1169b06b1a0d, 0xb04f6bc9b03f40c5, 0xb037785cb02af07c, 0xb02ae158b00f0ac9, 0xaff4f7e9afe793bc, 0xafd1f6c2afd0b27d, 0xafca677eafb3c7d9, 0xaf9ef9d1af8b1a1c, 0xaf68d609af688bfe, 0xaf59f68faf449660, 0xaf3ae00baf39ae55, 0xaf396552af37729d, 0xaf327bc4af2f988a, 0xaf2bda2aaf2b738a, 0xaf292076af23580e, 0xaf2018a3af12906f, 0xaf0b7d17aedee0a6, 0xae94091bae7daeb3, 0xae67c09cae511d45, 0xae4107fcae403e16, 0xae3bcbabae2a2c76, 0xae274c75ae20b258, 0xae1dc5b7ae1c0158, 0xae19fef6ae1644aa, 0xae021d10ae018216, 0xae006940add86ca6, 0xadd54680add4b2aa, 0xadc53400adad7f77], fw [0xb49f9d68b484498b, 0xb48262ebb47aeb83, 0xb47a1853b471e378, 0xb458654ab456483d, 0xb451ad4eb447c485, 0xb43ee103b41a366f, 0xb3e4da5eb3db4203, 0xb3ca803db3b12848, 0xb38b9895b384326c, 0xb362ba4db35e6266, 0xb35649eab355fac1, 0xb33e1fcab3369f55, 0xb3301aadb31d7a19, 0xb3145afbb311c01e, 0xb2f02265b2e50de7, 0xb2c57bb6b2a33001, 0xb2a30dcfb2845e58, 0xb278c118b271557f, 0xb26950d7b2610135, 0xb249071ab23424c9, 0xb2330bf3b223b414, 0xb21d0261b2121505, 0xb20fb571b20a4a34, 0xb203ccafb1f7d6b3, 0xb1ebcb29b1da2452, 0xb1d9fdd2b1c4a016, 0xb1c22985b1bdd4e5, 0xb1b2863db19daba0, 0xb19710dab16a3cad, 0xb15f0e32b153779a, 0xb13cbb3ab128308e, 0xb0f3ccbab0f016c1], fw [0xb7910519b791006e, 0xb77ec158b777de16, 0xb75b3659b7526973, 0xb7501cccb74d5710, 0xb74b7676b7466a1c, 0xb73c221eb73480f5, 0xb7342af1b7291505, 0xb7239200b722e9fc, 0xb714549cb7133515, 0xb70fd16db70cbde4, 0xb70219ddb6e12d8b, 0xb6d27caab68e5cb4, 0xb67f3ddfb679a73f, 0xb6715499b647b73a, 0xb644b7b8b634d416, 0xb62e02c9b62d577e, 0xb62065a5b61f70a5, 0xb61016abb60193a3, 0xb5fbb392b5fa2b69, 0xb5f7a402b5ea82cc, 0xb5ea5b8db5db684d, 0xb5cecfe6b5cbb89d, 0xb5c49b74b5c0a2a8, 0xb5b0a6b2b5ad2338, 0xb5946340b58ebb42, 0xb577f8fab55e1c1a, 0xb55035e9b53e21cb, 0xb538bbc2b527f7e1, 0xb51392c3b4ec6699, 0xb4e422abb4c9f3ea, 0xb4c35d0cb4bb9cdb, 0xb4ae3ec3b4a7d495], fw [0xba6dd699ba612bf7, 0xba4fc5ceba49b47b, 0xba3e9764ba3e8dab, 0xba2b86f7ba27b22f, 0xba15d0c9b9e106d6, 0xb9dfc5ebb9decb29, 0xb9d484b6b9cbc3fa, 0xb9c98ac1b9a7a44f, 0xb954d4deb94a8f53, 0xb93b9f1ab935dc04, 0xb926a646b914a54f, 0xb910a5e3b907f86d, 0xb8f2b0abb8db6f55, 0xb8bff6c2b8be673a, 0xb8b8f2b6b8ae4671, 0xb8a9dbe6b89846e0, 0xb894388bb88d1ac6, 0xb88983adb8756620, 0xb86033c5b8501932, 0xb849cc50b8386048, 0xb838060bb8280a25, 0xb8278b41b81f466d, 0xb80d55afb80ba892, 0xb8064b44b7fdc051, 0xb7fd22f0b7ee6561, 0xb7d680f1b7d56452, 0xb7caee5db7c818ae, 0xb7c426fbb7c19745, 0xb7b42c2cb7a50e15, 0xb7a34782b7a31280, 0xb7a2a81ab7a04fd2, 0xb79b27d5b796b858], fw [0xbd809c6fbd7d0a33, 0xbd434896bd3260d2, 0xbd022893bcf26b39, 0xbceb9569bcc92463, 0xbcb54d82bca8a985, 0xbca242e2bc91682f, 0xbc8f62c1bc8f1145, 0xbc8d847dbc75c629, 0xbc752bd3bc746014, 0xbc6ef2edbc6d1f56, 0xbc6a13c6bc62a603, 0xbc54237dbc468d83, 0xbc3ff862bc3c8d1c, 0xbc3811febc35d774, 0xbc189745bc0923a4, 0xbbf26e2dbbf0657b, 0xbbed0f5bbbcabcdf, 0xbbb9e3bdbbac1e1c, 0xbb9fe790bb97a1f4, 0xbb7f4d4bbb719bc6, 0xbb5b06efbb54572c, 0xbb4e36d5bb46b312, 0xbb3efef4bb29aa42, 0xbb1eb4f0bb1b552a, 0xbb1ad2eabb05a8d9, 0xbb039132baf106d0, 0xbae9ad08bad1fbf9, 0xbabde4eebabb1a76, 0xbab8c29cbaaeb718, 0xbaac49f2ba93d989, 0xba8e5274ba86acea, 0xba84c891ba7ab976], fw [0xc02c5155c02af12f, 0xc025cd7ec025c684, 0xc0234fefc01fb20e, 0xc01b826ec018d1e5, 0xc011dd6cbff4641b, 0xbfee6ef0bfeb6983, 0xbfdec0cfbfd948ba, 0xbfc59014bfbdbe28, 0xbfb60982bfaf2e1d, 0xbfaa7850bfa142e3, 0xbf9608c9bf8e528e, 0xbf8da9a2bf82352b, 0xbf7edb5fbf5e49a3, 0xbf4d9acebf382d4a, 0xbf2fa9c5bf29b1c1, 0xbf1e0766bf0f2cb2, 0xbeee8903bee0fafb, 0xbed53885bec43f7e, 0xbeb1d771beaf635f, 0xbea54f85be96c9f9, 0xbe8ead7bbe776a8d, 0xbe679206be61dcdb, 0xbe5e1767be52ac87, 0xbe44d4c0be14d89b, 0xbe026447bdf40ad7, 0xbddd116fbdd89ff2, 0xbdd2d75ebdc7c9f1, 0xbdbfbeb7bdb24dcf, 0xbda96c06bda939b9, 0xbd9ca8b6bd9223cf, 0xbd910598bd8c9369, 0xbd877791bd841936], fw [0xc2b52feec2aa4784, 0xc29a34b9c269d4f7, 0xc2606edac25a5ec0, 0xc220a859c21e081c, 0xc21308e0c2087854, 0xc1ebcfe5c1dd2a75, 0xc1da4100c1cad175, 0xc1c4c682c1b10b52, 0xc1abf430c1a57bee, 0xc1a2ddacc19d50f0, 0xc18c1c11c18aaa6b, 0xc186a583c185019a, 0xc1839ba8c16a962d, 0xc1650385c1612667, 0xc1412dfac13ae200, 0xc132da77c12ea7a1, 0xc11fe052c11e1307, 0xc11e0f7ac11de582, 0xc1135d4cc1109103, 0xc101d0e8c0fd3c1b, 0xc0efe109c0ec52bd, 0xc0e555ecc0ded215, 0xc0db4c38c0d4e595, 0xc0d3177ac0c40ae2, 0xc0c11cc4c0bc96ef, 0xc0b97d57c0b8198f, 0xc0aef057c0a702c7, 0xc09674d1c08c1452, 0xc085907bc077abcd, 0xc07331a6c0544ef1, 0xc04a92d6c0462f9a, 0xc03d02a6c0382ce2], fw [0xc558a3c9c556c7bc, 0xc54f169dc549c791, 0xc53fb626c53e80c6, 0xc52a0e2dc51c4a82, 0xc517f89fc51174c8, 0xc50af816c4ff8836, 0xc4f8bf0ec4f89a33, 0xc4ec853dc4eabc42, 0xc4ea0187c4d24154, 0xc4c20184c4bb747b, 0xc4b56328c4aa49f8, 0xc4a4b750c4a3b498, 0xc47d3589c46a5c6e, 0xc455f2a2c44b7498, 0xc4408ccbc43772a7, 0xc42384b0c41e20b4, 0xc4186f0ec3f96e7e, 0xc3f7a87fc3f521ea, 0xc3ee7cc8c3ebc855, 0xc3d1f0e4c3d1a0bc, 0xc3cd133bc3c64185, 0xc3b48458c3ac5b80, 0xc39cb2e3c396766f, 0xc38aad30c3803d81, 0xc376cb8bc36acffd, 0xc35c5474c332cac8, 0xc3320677c32842e0, 0xc311f290c30daa8a, 0xc2f73fbdc2f17e04, 0xc2ed2179c2decbb8, 0xc2d307cbc2cbe272, 0xc2c5bf0dc2b60d85], fw [0xc85fcf97c85d1f37, 0xc8319a5ac82dba4d, 0xc82ce98dc811cca8, 0xc80cf26fc80c5f86, 0xc8055f1fc7efc7e3, 0xc7e6253ec7d9ed51, 0xc7ba5d0fc7b6d223, 0xc7a29c2ec79e0f7f, 0xc79d1bc8c78f0525, 0xc78c165ac786b4cd, 0xc76c49fec75bf69a, 0xc749a4a0c739f888, 0xc72f80fbc72318e4, 0xc71e6448c715b1a3, 0xc6fcbf6ac6f9332a, 0xc6f6a575c6df9c60, 0xc6d09d3bc6cf315e, 0xc6ce54b0c6c7b9c9, 0xc6c16edbc6abf15e, 0xc6a18621c6a126fd, 0xc69518aac6945ec8, 0xc67a1231c6789804, 0xc66a6e77c65587f5, 0xc6475025c63dc41b, 0xc639f67dc635d59d, 0xc629f1b3c61866ed, 0xc5fd7428c5f3dbab, 0xc5e6e80cc5dd4a73, 0xc5bd4d1ec595ac48, 0xc581ceb8c5800058, 0xc56c9de4c566eb1b, 0xc5665c43c561dc4d], fw [0xcbd01ca7cbce4cd6, 0xcbb6c4bdcbaa0997, 0xcb9bde86cb89942f, 0xcb71c6c6cb61e9e9, 0xcb5848a8cb50bbfb, 0xcb3ec627cb28459c, 0xcb245ed4cb2457a3, 0xcafa8af8caf93d02, 0xcaf885abcaec574c, 0xcae916e7cac7017b, 0xcabffd9ecaae0f86, 0xca980002ca97b03e, 0xca917c2bca79f2d8, 0xca6a7d57ca695752, 0xca6012c8ca4e9ebe, 0xca4192d8ca304443, 0xca0986f5c9fa013b, 0xc9cfbf24c9bf3261, 0xc9876015c986f73a, 0xc97cecf6c9760fd9, 0xc95c8b06c9546522, 0xc92fee2bc92f145d, 0xc92df6cbc92d0b00, 0xc928ef2fc9228e8a, 0xc91d861ec91adc04, 0xc9183de4c916e0e8, 0xc90225dfc8ff3249, 0xc8f7a68fc8f609da, 0xc8f12f0bc8ea4e0f, 0xc8dfabe7c8c2a3cc, 0xc8c0f722c8808748, 0xc87b3b04c86d4a8d], fw [0xcf14fe34cf11775f, 0xcf0182b7cefda34a, 0xcef2375acee3e763, 0xcedeb6d2ced60b1b, 0xced5e039ced2898d, 0xcec7f5c1cec74814, 0xcec64beeceb581e3, 0xceab1992ce9e1027, 0xce7fa457ce75a506, 0xce6a3234ce4d78d8, 0xce29a4face2560d0, 0xce206ec5ce203305, 0xce0b2e59cdcb01fc, 0xcdbaff2dcdaf17ea, 0xcd8d6e90cd8c5d24, 0xcd69423ccd5d196d, 0xcd56bb57cd485c3c, 0xcd436e83cd3eb678, 0xcd37317ecd01af72, 0xcce50d37ccdb1439, 0xccc823b4ccb0da8d, 0xcca8c80ccca7e79d, 0xcc814ac7cc7a9b19, 0xcc754a8dcc6b4aaa, 0xcc66e435cc5e4367, 0xcc577e92cc4d6be0, 0xcc4817fccc476682, 0xcc446f5bcc368022, 0xcc35a326cc113284, 0xcc0f86b4cbf807ed, 0xcbf6ac35cbda434a, 0xcbd644dacbd0b232], fw [0xd1d3bdadd1d3b0cf, 0xd1c82221d1a1208b, 0xd19eb3d1d19be4ef, 0xd191c877d18ec791, 0xd17cf879d17c2a88, 0xd17799a7d170c6a4, 0xd165fb9dd164d275, 0xd15bc150d14f12ab, 0xd14db6f1d14a8830, 0xd13f60cbd0f7fac7, 0xd0eea54cd0ec1179, 0xd0dfb446d0d34acf, 0xd0c02c41d0bc6b3b, 0xd0983fe3d090e61a, 0xd06d45a6d06922d5, 0xd0645a78d05ccd29, 0xd055375fd05296b9, 0xd051aa39d043fed4, 0xd02b2e33d023b4c3, 0xd01fb82dd00c6ec6, 0xd0033885cffefa0f, 0xcff65f51cfec8360, 0xcfe21ad7cfe0d416, 0xcfd2f229cfc46b70, 0xcfb98501cfb3749d, 0xcfb2700fcf90f105, 0xcf8d574ccf8c2414, 0xcf861aebcf814868, 0xcf7bee5bcf6b892e, 0xcf591f9ecf5833ea, 0xcf542b4acf51b013, 0xcf3fa045cf167965], fw [0xd4f2cef4d4e69418, 0xd4e578ddd4ab6341, 0xd4aabf13d4a062dc, 0xd49a4af7d4844cec, 0xd483c1c4d48084c7, 0xd46e39f5d466b9a9, 0xd4604562d4601060, 0xd45855ccd458339a, 0xd4573dc4d453b638, 0xd43f4967d4381f18, 0xd4290204d4281e74, 0xd4233e80d40aa864, 0xd4064ed1d3f2a5e7, 0xd3d1e2bad3b6211f, 0xd3a43259d391d496, 0xd38fea19d38f7a8a, 0xd38db85bd36b48c2, 0xd35448d3d34b5a94, 0xd3491c18d3435026, 0xd336a46cd32e5279, 0xd3280126d31515aa, 0xd2fd58acd2f423ac, 0xd2edb00fd2d09470, 0xd2ba2925d2b1b84d, 0xd2b161f9d2ada2fa, 0xd2a0a575d29e2105, 0xd2945e11d2874b85, 0xd278ba7ed26f8ce9, 0xd26da492d267933f, 0xd256b612d2127d4d, 0xd20ffee5d207b000, 0xd2011428d1fda4af], fw [0xd7d7777ad7ac3152, 0xd7a9dc16d791ed6f, 0xd791d30cd775f2d9, 0xd7446fa0d73ff463, 0xd7361b10d734a737, 0xd72f0521d72b7115, 0xd72a3090d71d5b17, 0xd708ff98d6fc51c0, 0xd6f8cc1ad6e21e42, 0xd6dc3181d6cfb635, 0xd6c18612d6bf3b3b, 0xd6bd64c3d6b91a8d, 0xd6b345d0d6a70511, 0xd69e04b6d69dac80, 0xd679f41fd679e35c, 0xd663f584d637f80c, 0xd632b75fd62f3e1e, 0xd626285dd624a55e, 0xd623d9d0d6197f1c, 0xd6078d33d60654fc, 0xd6056177d5fa43f1, 0xd5f3b32cd5ea4543, 0xd5e3a426d5e0f65d, 0xd5dbbccfd5a9913c, 0xd5a981c1d5a1f7fa, 0xd5921dffd58ffcaa, 0xd585209ad5728e0f, 0xd56b1afdd564ebaf, 0xd5643458d55e9075, 0xd55a27edd549bec4, 0xd5435eabd5291d69, 0xd5259663d507fc86], fw [0xda872565da82c648, 0xda809946da6fbb5e, 0xda6c7e30da5fff8f, 0xda4f21afda44b443, 0xda323c25da246840, 0xda1f6f07da0e3f13, 0xda09aea9da054fa1, 0xda04ac2cd9f5b162, 0xd9ef5eb2d9e9df12, 0xd9e8b039d9c8a1af, 0xd9b2e61cd9a2a6f4, 0xd99bed0fd99a584f, 0xd9929004d98874f1, 0xd9822812d97ac7aa, 0xd9751685d96951f7, 0xd95e6ab7d95de607, 0xd9576230d95641ee, 0xd9418ee6d93d3475, 0xd93bc446d9346404, 0xd92bf0cdd9265e25, 0xd917467cd8e649af, 0xd8dd61c6d8dc7fa1, 0xd8da75b3d8d38261, 0xd8d248d4d8c4d615, 0xd8bd7214d8922861, 0xd889e077d8722db5, 0xd86e2cbcd8561a63, 0xd855e133d855c56f, 0xd843ac42d838f184, 0xd82d5012d81242df, 0xd81067fed7f41384, 0xd7ec690ad7e8c3d2], fw [0xdd3694e2dd35c039, 0xdd302f86dd300d70, 0xdd25d7d2dd04eb87, 0xdccc8babdcc699e7, 0xdcb81125dcb7311e, 0xdcb130eddca86763, 0xdca413a7dc9b63a9, 0xdc848e2fdc7db118, 0xdc735eaddc629f07, 0xdc5c81cfdc5b4697, 0xdc544bfddc52b156, 0xdc4d1379dc3c07e5, 0xdc36fdc8dc33e2d8, 0xdc2a1d03dc139db1, 0xdc11b5e5dc09e88d, 0xdc02f2f5dbff34d6, 0xdbf388f4dbee14b0, 0xdbe7986cdbd84255, 0xdbd2631cdbc475bf, 0xdbc290d3dbbb3a3a, 0xdbb81670dbab86e3, 0xdb96fd3adb878d5a, 0xdb77c870db675dde, 0xdb65d538db5f98c4, 0xdb49f7fadb46b6af, 0xdb364c9fdb13861a, 0xdb0e56f8db06a71d, 0xdafb28ccdaf428c5, 0xdaf0e68fdaf08370, 0xdae5e883dab244ad, 0xdaad3c6cda969837, 0xda93a4a1da887257], fw [0xe08ff8c6e08f2482, 0xe0718238e066c99a, 0xe0384bbde023d8ed, 0xe020b763e01ab95c, 0xe0184098dfec9b7e, 0xdfc5d69adfb56d71, 0xdfa3b4d9dfa03b30, 0xdf923b77df809f27, 0xdf74100fdf7375be, 0xdf72ad2edf718781, 0xdf70f68adf65d1ae, 0xdf627106df54e473, 0xdf4628cddf40f7a8, 0xdf3a0d0adf176b3a, 0xdef308f3deefcc3b, 0xdee7869ddedfdf1f, 0xdecf5507dec3e247, 0xdeb88b78deab9cd5, 0xde9ffd14de9474f4, 0xde926df0de8cb930, 0xde8751adde7513b3, 0xde523a17de3a9191, 0xde285415de1e8610, 0xde1b52ecde056655, 0xde04c6d0ddfd45c3, 0xddef5faedde1fe44, 0xddd8ea99ddbecec8, 0xddb4cac5dd9fd075, 0xdd74f58cdd740294, 0xdd6611aedd645ff5, 0xdd5c2f6add47ab38, 0xdd3ceed8dd37a6c8], fw [0xe33dfcece33a4725, 0xe3382e83e32de2aa, 0xe31a2950e3171bc6, 0xe3068856e2fc0ee1, 0xe2e7d96be2e077b6, 0xe2d79362e2d3b458, 0xe2c89cbfe2ba77c3, 0xe2b2393ce2b0d98b, 0xe2a429a0e2a0d9ae, 0xe275dfe7e272526f, 0xe26d3444e25fc231, 0xe2593e5ae2339fac, 0xe22f5070e221efc7, 0xe21eda2de212a5c7, 0xe20f5964e20ab52d, 0xe2072084e206c571, 0xe1f820dfe1e46c1d, 0xe1c0f7b5e1bea1be, 0xe1bd88e8e1b828e4, 0xe1a4d5fee19702a8, 0xe195bb94e18253a8, 0xe17dd7b2e174caf0, 0xe16e8140e1647ac7, 0xe158d722e14e3b76, 0xe12e79d3e12c948d, 0xe1218dcfe10b6972, 0xe0ff2e5ee0fd8aab, 0xe0f41f3ce0e08290, 0xe0dd2334e0dadf59, 0xe0ce065ce0c8db7e, 0xe0b4a65fe0b40388, 0xe0a06139e09055b6], fw [0xe5eee4c4e5e52cf3, 0xe5e3842be5df8c6a, 0xe5d7e8a1e5d183e5, 0xe5cf34ade5cb4771, 0xe5cb000ee5c456c8, 0xe5bf23bfe5a925b0, 0xe5a43881e593748f, 0xe5902ceae57df502, 0xe574cc2ae570b4f9, 0xe566d779e564cb7a, 0xe54f0f7fe53f684b, 0xe53e4666e5144eb1, 0xe4db4bf4e4d1f797, 0xe4d07f44e4cff549, 0xe4cae2d0e4c8133d, 0xe4b8cab0e4aa464a, 0xe47fa449e473d003, 0xe46b4aa4e45b0d5f, 0xe44ec7bae44c0305, 0xe446b56ce43a7926, 0xe42a1a5de41a0a5c, 0xe41992bce4113a51, 0xe3fc606de3f6f668, 0xe3e0c532e3dfce10, 0xe3ce3fffe3c95df8, 0xe3c12a42e3c01257, 0xe3bfce8ae3bdc609, 0xe3bda4a9e3b9bd4a, 0xe3a4b364e398ac97, 0xe3987461e3959fd9, 0xe38d9b1be365b557, 0xe3482e4ee33f4a35], fw [0xe953354ae943ac7a, 0xe92ebca5e91ca75c, 0xe91b4147e9088320, 0xe90252c2e8e51789, 0xe8e0c260e8da9cb9, 0xe8d1fe1de8c22c13, 0xe8ab578ce88b9161, 0xe8871392e87f47f9, 0xe87e0c17e8661ebc, 0xe86344a8e8616238, 0xe85cbd10e85577d8, 0xe83359dde7ec772a, 0xe7e8da82e7e15583, 0xe7b6b7dce7b67347, 0xe7aa3e61e7a16ee6, 0xe79bbc1de7879fe5, 0xe77b9264e7799a5c, 0xe7779e18e77601c8, 0xe76a679ce75e47f9, 0xe7557795e7550da0, 0xe74fc67ce74b51cf, 0xe7345829e71b820e, 0xe7181938e70b9c9e, 0xe70a3615e7071256, 0xe6fe7d71e6f3befd, 0xe6da99c1e6bdaf66, 0xe6a7d927e69aa7ff, 0xe68eb157e67c1e1f, 0xe6784a0ae6417e00, 0xe6357ce4e6330db9, 0xe62e3f80e61d9eca, 0xe615d67fe6133579], fw [0xec516efdec2967b7, 0xec2218cfec1cd88d, 0xec159815ebecd648, 0xebe95a8febe4aae9, 0xebe07fd5ebd244c1, 0xebcc5251ebca7557, 0xebc288c0ebaa40cb, 0xeb96d830eb93a099, 0xeb6de7fbeb66fadc, 0xeb589cdfeb518199, 0xeb47c812eb3a1412, 0xeb39b509eb341b88, 0xeb312024eb20fed5, 0xeb0fbccceb0a76b8, 0xeaf3984eeadd30e5, 0xead807e9ead7b455, 0xeac57102eac46732, 0xeab840bceab747d7, 0xeab42737eaa22024, 0xea887ce7ea6ed839, 0xea646d9bea5dd67e, 0xea5a5377ea3fe5bc, 0xea36c6e7ea258ec4, 0xea16c132ea103932, 0xe9fdea24e9f8538e, 0xe9f5c23ae9efa91f, 0xe9cd24dfe9c61742, 0xe9bead52e9bad417, 0xe9b4c3aae99887f5, 0xe98b5c82e97ef93f, 0xe97c7357e96a42e0, 0xe961f9dce95a0775], fw [0xef16aadeef1416b3, 0xeef6aa48eeea0104, 0xeee7388ceedcec46, 0xeec4f562eeb7e467, 0xeeb0e871ee8f3a55, 0xee8a66ffee7ce8fe, 0xee67270bee41e839, 0xee2cd8efee2b7d37, 0xee17138cedffc792, 0xedf82dfcedf28c37, 0xede4d1d7edc93dde, 0xedb4cab3edaf160a, 0xed99faf1ed98d90e, 0xed92792ded8f4627, 0xed8f25b9ed85d7fd, 0xed8372a1ed7a774f, 0xed79d45ced7806b1, 0xed764f2ded723491, 0xed679d88ed42c9bc, 0xed2bf687ed1de7e9, 0xed1d29ffed19cb09, 0xed11f486ecfd3fa9, 0xecfbc628ece7f520, 0xece22030ecd65804, 0xeccdc58becc51815, 0xecc27469ecb81882, 0xecb7a722ecb0aeca, 0xeca5ad98ec9f4e59, 0xec9697d1ec929c93, 0xec7663daec76125e, 0xec748596ec6fe003, 0xec593dbdec51e17e], fw [0xf1a59beef1a276bd, 0xf192f549f18c419f, 0xf1827f06f17365cc, 0xf15a29c8f14f4377, 0xf149b311f12fd12e, 0xf11a97d3f11387d4, 0xf10b7122f0f51322, 0xf0ef807af0e6eaf3, 0xf0e6678bf0da162b, 0xf0d4510ff0caba9b, 0xf0bc0fabf0ad60d8, 0xf0a4a03ff09eb77a, 0xf09db83bf086440b, 0xf0809c9cf07fa6e8, 0xf07cc230f06f375c, 0xf0674887f065c92d, 0xf05f628af04e87d7, 0xf042824df03dc6c1, 0xf0317fbcf027f9df, 0xf022dc7ff01f78fb, 0xf016ece2f01239c1, 0xeff531a6efc97ae3, 0xefb48bbdefaa2f03, 0xef9e52cfef917969, 0xef842ca1ef71bdca, 0xef6c0d1def6afa8a, 0xef693dc4ef63be31, 0xef5da355ef53a188, 0xef532bfbef3d3977, 0xef3c6cf3ef31d5fa, 0xef2cefaeef26c2b4, 0xef1daec1ef182697], fw [0xf47a5342f477da57, 0xf4753937f47189b8, 0xf4514e83f448263d, 0xf4476cd9f434c6ed, 0xf43453b2f42fe46a, 0xf42f3445f42b6884, 0xf4237de2f407b27e, 0xf404fb94f3fc6afd, 0xf3e643c0f3e06f97, 0xf3dff744f3d5f18d, 0xf3cd5e36f39aa9f0, 0xf38f3a43f38e96b7, 0xf388e378f37d7788, 0xf378f9bdf374a938, 0xf37431cdf36a18a6, 0xf3612067f3609a75, 0xf3590a01f320f364, 0xf3190790f30f8ef9, 0xf30aba76f2f54cf2, 0xf2e6d169f2de02f1, 0xf2d6bddef2d67cfc, 0xf2ce6c60f2cd10e5, 0xf2ca5b09f2b28012, 0xf2a74323f2a2f95f, 0xf28a2a4cf287d753, 0xf2779e6ef26c1e6f, 0xf265a530f25a18b1, 0xf254892ff22cb275, 0xf224b1aef21fc822, 0xf2184404f20e0430, 0xf1e80af7f1e74111, 0xf1b88107f1a88511], fw [0xf7657173f75eb707, 0xf756e8f5f7539617, 0xf7481334f7429830, 0xf741a7d3f716934f, 0xf7133389f711f7c8, 0xf7056561f6fcfdbc, 0xf6fc49d9f6f55a6f, 0xf6ed831df6e03443, 0xf6d9b06cf6caee58, 0xf6a42851f6951664, 0xf692f277f688873a, 0xf687af91f68630d3, 0xf66b11b1f65f5528, 0xf659ae53f64b617b, 0xf64ae6b7f64a32fc, 0xf61f1fe2f61b6897, 0xf60ad064f5ec2673, 0xf5eb23baf5e501c3, 0xf5db27c4f5d3c131, 0xf5c44b8cf5bee452, 0xf5bdc7b5f59363e6, 0xf58943d0f587f11d, 0xf57b43bef565778a, 0xf55dc75af5595824, 0xf5539efdf5493bb9, 0xf54822e3f547ca13, 0xf545728ef53e13d5, 0xf52000fff516e7ab, 0xf4f951dbf4f16810, 0xf4dccab6f4b9426d, 0xf4a27594f4a09932, 0xf49bf1bdf494755a], fw [0xfad01800fabee0fd, 0xfab8d386fab3e874, 0xfa9bf458fa9adbcb, 0xfa8ea858fa65d640, 0xfa517e70fa27c090, 0xfa046fcdf9e7fc82, 0xf9e48ca1f9d4efce, 0xf9cfe7c6f9bac138, 0xf9baa610f9a8969e, 0xf9a49cb0f996adbd, 0xf98a2f4df97d9d59, 0xf9796268f9611187, 0xf92d69caf92ad785, 0xf91efbf5f8fcd5ce, 0xf8ebe520f8e707fb, 0xf8e373c8f8d2d5b8, 0xf8c6ad00f8c57f5c, 0xf8b99152f8b98519, 0xf8b0b3f7f8aae721, 0xf8aa5f3cf8a9a4e5, 0xf8a7e4a3f89a4cb8, 0xf88f60fcf87dc8b4, 0xf8749cfdf862871d, 0xf861967df85b3f57, 0xf821ee7ef81fc38a, 0xf818e673f80aafde, 0xf7f8b049f7ea4c8c, 0xf7e42d44f7cb6c5c, 0xf7c1396af7b01a3b, 0xf7ac234df7873dc5, 0xf786fa68f77c8a7c, 0xf777b00cf76f428d], fw [0xfdf57ad3fde590a6, 0xfde057e5fdda8557, 0xfdafddc5fda8aebf, 0xfda841c8fd99e3e1, 0xfd884614fd77d805, 0xfd77530ffd66d284, 0xfd573554fd471757, 0xfd3f55d1fd35a70b, 0xfd1e8662fcfae30a, 0xfcf0600efcd1ce52, 0xfcb94757fcb4c637, 0xfca70982fc980dad, 0xfc83f2b1fc6f8a2c, 0xfc656a35fc5cd435, 0xfc55496cfc3cf258, 0xfc3946f6fc38aec9, 0xfc29d638fc242fb4, 0xfc22cf8efc1f6ee6, 0xfc1cef3ffc15255a, 0xfbf70619fbdf0906, 0xfbddad4efbceec50, 0xfbc018bdfbbc6a20, 0xfb8a8fe5fb889596, 0xfb82df9ffb7a81f7, 0xfb663e1dfb60c1cf, 0xfb60c02bfb5b2f27, 0xfb59bef9fb56bd70, 0xfb5200e1fb493602, 0xfb45d63cfb380814, 0xfb34eed6fb18fac2, 0xfb0a6627fae2a39f, 0xfade5e2bfadb83f0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff39fcaffe481b3, 0xffe0761effd0cb5f, 0xffc97f1bffbe34f6, 0xffaa77d8ffa439df, 0xff9a7b45ff997128, 0xff949142ff941256, 0xff8e00f1ff8cef7d, 0xff7775a3ff6f371c, 0xff6ea9eaff650088, 0xff53c24eff46ca35, 0xff3df192ff156850, 0xff134365fee601ef, 0xfedd3865fec5b7eb, 0xfec4d80cfec14b0b, 0xfeb5a553feae492d, 0xfe8bffacfe70aa41, 0xfe6d9f3afe61b356, 0xfe584d39fe3ffed8, 0xfe2dafe5fe2270bc, 0xfe1e89a8fe0871bc, 0xfe079281fe0056b3, 0xfdfc300efdf6c8c9]]
def HTl7 : List ℕ := [fw [0xe0c415c0de187ed, 0xdb2d10f0dac7e5f, 0xda5cfe60d3f47bf, 0xd3d3e7d0cd94bdf, 0xc9b6b1f0c8f6881, 0xc0173980baae48e, 0xb9983840b4ef2b9, 0xb10e4bd0a7ea5bf, 0xa70657d0a211531, 0xa1e219b0a1e1cdc, 0x91bb02209023425, 0x867dec0081ca55b, 0x8145d7107e05e2d, 0x7c36e7e077340cc, 0x7006fd306bb0a9d, 0x65d2a8f0590dd5a, 0x58971520512e489, 0x4e90d6f048fcbd5, 0x47d4bee0456d333, 0x43008d80424c7f1, 0x40ec9e603d7b031, 0x3b37efe035ec5f2, 0x2d3991201e41cb2, 0x1a9a3a9019cf6a7, 0x19aa0940193d167, 0x18821a9017d9879, 0x15e3aa7012661e9, 0x112a2fe0104f90d, 0xf0789700da42ae, 0xc93d6a00bb9da2, 0xa5361000a22ce4, 0x802242001b6314], fw [0x1b4c80741b34bdc5, 0x1b1b67a61af177d6, 0x1ac432031abb9d1e, 0x1a24f3cf1a022c06, 0x19d6cac21995084e, 0x1988671e196f7427, 0x1966455d1964b8d6, 0x1950943c192c76e5, 0x18f6fa1c1890ff99, 0x181cc9ff18182d0c, 0x180d216217e73a0a, 0x16e8c4f31694b30f, 0x168f83591678e6d3, 0x1670444616533c2b, 0x162fc05c15cc7911, 0x1533a2aa14e3f1c1, 0x14da6110149b5fae, 0x147a9e13140a2143, 0x13a40fb6135beb6d, 0x1322f15b12a4a64a, 0x1297cecd1297a5ef, 0x11f7b13e11e8f30c, 0x11d4231e1199d65e, 0x115c03e8114094c4, 0x11217fa210e0d1c7, 0x1089ab581062dcac, 0x105883561019a17c, 0xfd118a50fab345d, 0xf8f236f0f896171, 0xf6356950f1cb871, 0xed0a5c70e9bb785, 0xe6a5c190e6582f6], fw [0x29d53b6829d24ac5, 0x291bd1c028c424b7, 0x2876621a286df0c2, 0x2814af2827ffe909, 0x27ed041727b4ec2b, 0x27a9de1327a3636d, 0x274bb66427481e53, 0x27460325273a9735, 0x26de131126877ab6, 0x266e132e266379b4, 0x264a68a02642a20c, 0x262ea54b25e9d222, 0x25d563b12575a0b4, 0x2565a4be255ba2f1, 0x2549614c24c890cf, 0x24a164a523a680a8, 0x237b5a7f23622672, 0x2313607222eb9d61, 0x22d8a6ec22ba1ed8, 0x22a7a142229a0bf3, 0x227cff41225a5bdb, 0x2216edb420a514cd, 0x209b6f0920733adf, 0x200cb45c1fa9f5f5, 0x1f53f7dd1ee8d680, 0x1ee64cc01ede1e82, 0x1eb201571dbccb59, 0x1d8a448c1d619d8a, 0x1d3993041d1054f7, 0x1d00cc271cd860f4, 0x1cd67a8a1c3b2bc4, 0x1c02c14d1b73d789], fw [0x36860457363d3047, 0x3613af443598d588, 0x356df92a3550f10f, 0x351b5a4f34df0c39, 0x34ccf6ab34c13358, 0x34ad983f34a18349, 0x3476ff9033f58ad7, 0x33d882bc33c78c50, 0x338e49fc33869ec8, 0x3361598c3351b0ef, 0x332bc997331442a3, 0x3312260232b124eb, 0x328bc16b32209ad8, 0x321ed30332156ce6, 0x31d80ec931bd7660, 0x31863e7031706a60, 0x315e7b5f30f2c6b8, 0x30a01095309a53f8, 0x307a1b5d3041125e, 0x302ca9d92fe14f61, 0x2fdfef3b2f61550e, 0x2ee445eb2e4bc805, 0x2e021a972e01c846, 0x2df8e3702de52ae8, 0x2dac32c52d920f7b, 0x2d1171ab2cef4895, 0x2cc942312cc60a88, 0x2ca093752bf588f4, 0x2ba76c392ad3b2fc, 0x2ad053362ac2850e, 0x2a6147fe2a435080, 0x2a12667929f60107], fw [0x4556f606448dccb7, 0x4460614d443582d3, 0x4408b44443b550e4, 0x43ab4068438e384d, 0x4384d1ea435f5734, 0x4344789643228891, 0x427f26c24279d2e1, 0x4266b6594222a29e, 0x421c914b41b2a2bb, 0x4131f68541133440, 0x40e680dd40c4b098, 0x40a552ff4089666f, 0x3fd7695b3f0d31f6, 0x3ea735663e4c840f, 0x3df342753d937f78, 0x3d8a4a753d800008, 0x3d2ae44c3d26be6e, 0x3cf384f13cc6fb71, 0x3c21f5943c1fcbb4, 0x3bd4f2ec3b8bf08d, 0x3b05ba073aedbb06, 0x3ae3ebc63a600748, 0x3a4cfe0e3a375252, 0x3a1fd0a33a1a4a37, 0x39f690e439c8030f, 0x39639915394690fa, 0x3931eb0238a62d17, 0x38633138382a2bc9, 0x3822489937e1e799, 0x375918fe37579a3a, 0x373bb2d936e0cec0, 0x36b1bd7636ae0eef], fw [0x5350585b5330646c, 0x52cc19d25214c03d, 0x51c928a351bfb339, 0x5159d40a510392e5, 0x50f56f6650e44178, 0x50b288b75095809c, 0x4fa876934f053ff2, 0x4ef5f5b44ea46e60, 0x4e981e844dd050f8, 0x4db9c4dc4db243cf, 0x4d5c539f4d5a1ebb, 0x4cffcf7b4ce3a34a, 0x4cbf620d4c3d393e, 0x4c2088ba4bf2de06, 0x4bc7ba934b876128, 0x4b2e81014b1ad344, 0x4aa5e49b4a12984a, 0x49f245cf49e85d07, 0x49beacb5499dae45, 0x49446cab493d72fd, 0x4912e41348f0c252, 0x48e4a9ae488f73bf, 0x48272bc147ff8e6b, 0x47ff2e2547f8aa4e, 0x47c740eb47a91190, 0x4794b4b547612f5e, 0x473613304732aa1e, 0x47190b1546971c4e, 0x4684b4414678cbfe, 0x4667730745e7b56b, 0x45d9a36a45c31848, 0x458db322455758cb], fw [0x62d933fa62ce059c, 0x627970fd626c2e01, 0x62163e60618e7cd7, 0x6147f35560af5c71, 0x609c004b609348d7, 0x5fc6f0545f467775, 0x5efa6c4d5ecba8ea, 0x5ec7e9815e68cf19, 0x5e1bdec95dcd1e09, 0x5d4ce6625d2d04bd, 0x5d1c9b945c2b61e6, 0x5c2b106a5c2983a2, 0x5bf1fd535bc4974c, 0x5baedbed5b7115fd, 0x5b3d16b95b1bf8e8, 0x5b0d9aeb5a8d05f5, 0x5a3cdb0a59ebc4f3, 0x59da8cd05988f761, 0x5935cab45918c299, 0x590e3ec958344605, 0x58108c4357f25612, 0x57e3350657d0ccf9, 0x5780a86b5763a050, 0x5714832256e95635, 0x56d0801a56c5142a, 0x56a8bd0956a30ebe, 0x5690149b5630519e, 0x55f89023558681f1, 0x545a9369542048b0, 0x53ffe61f53fefeb0, 0x53f7b6d253e6dc1f, 0x53c9d404536ebb56], fw [0x706d0d8370343f08, 0x6ff3244a6fbbb752, 0x6f61e6506f4e6f34, 0x6f127ebc6efee35b, 0x6ed2d09b6e89dc3e, 0x6e7ab5f76e634739, 0x6e20ea8f6e1855aa, 0x6dfb3cfc6d772922, 0x6ce51faa6bfd845f, 0x6be417216b940712, 0x6b92ab5a6b78b270, 0x6b37ddab6b181a8a, 0x6aed06206ad237d9, 0x6acbd1366abaf683, 0x6a9dee686a85160c, 0x6a68d29a6a067c7c, 0x69dd91fd691cec0e, 0x69110df668a0e32c, 0x687bab0c685ea2f1, 0x68445f08681c98d2, 0x677e633267730f02, 0x676518476736900a, 0x66ba636d6695324f, 0x666121d36647f083, 0x663d854666015ed6, 0x65b924c865794998, 0x65606633655c3433, 0x65435e1865089d09, 0x6502ea40646e4079, 0x645773a06414fedf, 0x63b53be263956da3, 0x6338b20863327594], fw [0x7e7705217e515c50, 0x7e306b887e2d0bc2, 0x7e1dc3877dc59e65, 0x7dbe008a7da0090c, 0x7d6f693e7d5acded, 0x7cf23c847cede26d, 0x7ce6d0947ccc2eab, 0x7c5b24277c4d3012, 0x7c4466887bd7d864, 0x7bd5842e7bab05af, 0x7b4786087adef416, 0x7a89bac87a3acb9d, 0x79eb20d47991df3a, 0x798b5dd779321c3d, 0x7900e45478d25940, 0x78c7eff278c25d4a, 0x7871944a7863c27a, 0x7853a031783e9e08, 0x763a03db75a38c58, 0x759036af757fa34b, 0x752ebc33752d416b, 0x74bc7d727471cfe0, 0x7447626673fc4487, 0x73fc0f8573efb55d, 0x73e8c435737ade5f, 0x732b79af731b744e, 0x72e759b972e11e77, 0x72ca519e72940c0d, 0x725ef5a87209a3b7, 0x71a55392713d1fb0, 0x7100d19a70db5ff0, 0x70c7a10570c6dd87], fw [0x8b5e8ae48b37b3d7, 0x8b24a6aa8ab452c6, 0x8aa675dd8a79300a, 0x8a7667548a17a304, 0x895aac77895a6e72, 0x893d146e88fdf901, 0x88b7406c887812db, 0x885dfed28834cfb2, 0x8829af37881ea38d, 0x87fe3bd587c5615a, 0x877d54a8874213ec, 0x86d118db86a79bc3, 0x864d8dd785e8acbe, 0x85cf0cde85c9a599, 0x85ad6227857b8b8f, 0x856758ef855b22e4, 0x8519f42784ace1d9, 0x840fcf2883f70c84, 0x83e8022a839dcaea, 0x8392f58d8355bc6f, 0x833e07ed83299a40, 0x828ef78d82893868, 0x827a6423824cd8b0, 0x824cccd481bb3e50, 0x81bad95281a2c496, 0x80fdb455809989d0, 0x807c81b58050a584, 0x804779cd800d815d, 0x7fcd05c97faffdae, 0x7f988c9c7f5142ee, 0x7f32f3887f0424c5, 0x7ee7bbb67e7ca3e5], fw [0x991953db990a2df2, 0x98fd10ac98b3ae92, 0x982b602198116b34, 0x97abea4a979fb3b4, 0x975edc1a97330add, 0x972a1e6a970b41b2, 0x96ef953c96ced615, 0x967eedc095b767bc, 0x957f5b2a94bbd44c, 0x948eaf119430747f, 0x93fbc9db93baf5d4, 0x93832d9592d98cc8, 0x92bcf28992727c21, 0x9269ea829263b0ef, 0x924b715b92434248, 0x9205d38b9203edf2, 0x9183a4d4917e9368, 0x913e75e2902db750, 0x901b78728fff4e67, 0x8fc555e98f8db86b, 0x8f3fc07c8ef9a27a, 0x8ec383828ea6e6a5, 0x8e6c073f8e627293, 0x8e4ce7968e1033a0, 0x8da9b69a8da38535, 0x8ce9e31f8ce6b239, 0x8ce4348c8cb5ca2e, 0x8c97c54d8c0b6d14, 0x8c055bc18c02e5a3, 0x8c01f55c8beab406, 0x8bcdabeb8bc84bd5, 0x8ba691668b6e43e6], fw [0xa6bb463aa69e3e1f, 0xa6693637a613dae0, 0xa5ee4aeaa5d5705c, 0xa5baf6e1a57f7b55, 0xa57c2ec2a57178c9, 0xa562733aa54021a3, 0xa51c6bc5a475d06b, 0xa3d48f69a37c8a57, 0xa363331aa300d62c, 0xa29c9bfda28e79e9, 0xa18d6fefa14a81b8, 0xa12fd087a10efc5b, 0xa0b94a90a0a7c4bf, 0xa09fb2719ff17166, 0x9fe591539fd84da6, 0x9fd213659f309067, 0x9f1374c89f0b3641, 0x9ef9fe1e9ed74ecd, 0x9e778bd09e029d27, 0x9de8da069dcdc7f5, 0x9d92c7ee9d3559e9, 0x9cef869d9cb541c4, 0x9c6f9c9f9c5d94bb, 0x9c4d7ade9c3e815a, 0x9bf28e959beff168, 0x9bbeceb39bbb6e0b, 0x9b99590d9b658d19, 0x9b05ca1c9a778315, 0x9a691ed09a1171c7, 0x99da6f269995ebdd, 0x994d9d4c994d3619, 0x99365bf6992d53eb], fw [0xb355fac1b3129bbe, 0xb2a33001b2a30dcf, 0xb23424c9b1d8052a, 0xb0d35047b0c83247, 0xb0b21ca8b0a12342, 0xb088314ab05b14e6, 0xb03f40c5b022e2e1, 0xafe793bcafe5ff2b, 0xafd1f6c2afc1944e, 0xaf881a72af87c8f6, 0xaf863c2eaf594c50, 0xaf23580eaeca1674, 0xae7daeb3ae6a5377, 0xae403e16ae3e38de, 0xae018216adb80b6e, 0xada8407cada727a6, 0xada36e65ad8652c6, 0xad6c84d9ad652008, 0xad487d7facc83461, 0xac891695abc39bcd, 0xab90fe91ab7fbfb9, 0xab59301dab3582a4, 0xab09e576ab03d423, 0xaa4b893caa31acb1, 0xaa2d38a6aa08130f, 0xa9eb7632a97778d9, 0xa976e4eea954c32d, 0xa94eb1daa91b716e, 0xa907692ea8ef4a49, 0xa8ea6113a8e33a7d, 0xa83badf4a82b41c6, 0xa7fe769ba7aa7e9e], fw [0xc0aafcacc0a702c7, 0xc0993f7fc0801f9b, 0xc05ed7f5bfc364ad, 0xbfb7c2f2bf5e49a3, 0xbf4d9acebf181763, 0xbef45934beb21ec3, 0xbe949637be776a8d, 0xbe5a71babe4e0077, 0xbe4d1c8bbe02a0a9, 0xbe026447bd96360c, 0xbd841936bd393af8, 0xbd1151a6bc91682f, 0xbc8f1145bc75c629, 0xbc746014bc490148, 0xbc382695bc1b1e7a, 0xbbf26e2dbbf0285d, 0xbbed0f5bbbd86398, 0xbbbb5b7dbb3efef4, 0xbb25ea26bb1eb4f0, 0xba68d45dba5230e9, 0xba4fc5ceba3e8dab, 0xb9f1eadbb99a3dd2, 0xb91bb5d5b8d60224, 0xb8be673ab7d757ee, 0xb7b42c2cb7a92082, 0xb73480f5b7291505, 0xb65c90feb60193a3, 0xb5b0a6b2b577f8fa, 0xb4e422abb4c35d0c, 0xb47aeb83b471e378, 0xb449b46fb4484e5a, 0xb4375eceb38d2773], fw [0xd085e95cd0645a78, 0xcfc5e72bcf7bee5b, 0xcefda34ace70341d, 0xce4d78d8cdd0cca0, 0xcdc078cccd8c5d24, 0xcd485c3ccd3eb678, 0xcc7a9b19cbf6ac35, 0xcbe25e71cbb98636, 0xcb8b8f0ccb89942f, 0xcb04462dcae73e12, 0xcac19e55ca97b03e, 0xca6012c8ca5fed59, 0xca00262bc9e044c6, 0xc90044e4c8f12f0b, 0xc8dc5bd7c8b7d0e0, 0xc824ab04c7efc7e3, 0xc79be829c758c811, 0xc74fdca1c7439863, 0xc71bca5cc67a1231, 0xc66fdf26c66bb261, 0xc6441245c639f67d, 0xc6270a2ac5f3dbab, 0xc5ee0e8bc5665c43, 0xc5125342c4bb747b, 0xc499d83cc45d8a26, 0xc41cbe60c407d40b, 0xc3803d81c35d30f9, 0xc332cac8c30daa8a, 0xc2d307cbc27a3f3b, 0xc1bfffc5c132da77, 0xc11de582c101d0e8, 0xc0c55900c0c40ae2], fw [0xddbecec8dd74874e, 0xdd4ad16fdd3842c9, 0xdcc2aeeadc734a11, 0xdc52b156dc1c433d, 0xdc0f068adc09e88d, 0xdc02f2f5dbd2631c, 0xdbd04eb3db878d5a, 0xdaf0e68fdaf08370, 0xdab465fcda969837, 0xda8b1228da887257, 0xda246288da04ac2c, 0xda04544fd9929004, 0xd96951f7d93bc446, 0xd86f403fd855e133, 0xd81242dfd7c62ae9, 0xd728d2b9d6977f11, 0xd5f3b32cd5a9913c, 0xd5a1f7fad585209a, 0xd52b6ebed509f84a, 0xd4ecf02fd4d573f3, 0xd48f4053d4604562, 0xd458339ad4425941, 0xd4233e80d40f8607, 0xd3c9fce6d3bb8716, 0xd36a39e9d336a46c, 0xd2fd58acd2edb00f, 0xd2d09470d26fbdb0, 0xd26da492d20ffee5, 0xd1b9ad0ad1a17c23, 0xd1a1208bd191c877, 0xd1667e4ad13ceec1, 0xd0b78679d09dc453], fw [0xeb93a099eb8818ad, 0xeb4e8a73eb0a76b8, 0xeadea8bcea67fa3e, 0xea4c4dc8ea36c6e7, 0xea2825f9e9b4c3aa, 0xe96a42e0e9142048, 0xe822761de8056e02, 0xe7879fe5e71b820e, 0xe6da99c1e6d13952, 0xe64efe07e64210c5, 0xe63a1f1ce5cf34ad, 0xe55d9d52e51e3665, 0xe48cee7ce4604d8b, 0xe439c8c7e42a1a5d, 0xe41506b3e4024dae, 0xe3fc606de3a4b364, 0xe38c944ee2e077b6, 0xe2c89cbfe2961c7e, 0xe2142a97e1bea1be, 0xe1bd88e8e18e0131, 0xe18253a8e17d9628, 0xe1647ac7e1608e0d, 0xe140715ae1218dcf, 0xe0f32230e0d85fb2, 0xe0c80713e0b2998f, 0xe0a5e569e01ab95c, 0xe004a675dfb56d71, 0xdf96f463df54e473, 0xdef308f3dec3e247, 0xde523a17de1e8610, 0xde0bd474de032e69, 0xddeecc59ddd5e896], fw [0xf83bf257f82f7e1f, 0xf7ea4c8cf7c73c94, 0xf7910af2f7539617, 0xf73147f5f716934f, 0xf6bd51b5f6b2f7e6, 0xf65d8eb8f5db27c4, 0xf59daac5f587f11d, 0xf5493bb9f5487925, 0xf547ca13f4a27594, 0xf49bf1bdf4753937, 0xf42c906ef407b27e, 0xf3e06f97f3d5f18d, 0xf38db8b5f320f364, 0xf30aba76f2f54cf2, 0xf2e6d169f2c7b1ca, 0xf29cf85bf28c4686, 0xf26f3e6bf26cac44, 0xf267eecdf224b1ae, 0xf1d8966cf1a88511, 0xf1705dcff166d214, 0xf15f0e69f15355b4, 0xf14f4377f0ef807a, 0xf065c92df05f628a, 0xf04e87d7f0317fbc, 0xefaa2f03ef693dc4, 0xef182697ef12eb75, 0xee41e839ee3eca20, 0xedd72090edd43ba1, 0xed11f486ecf300ba, 0xecd65804eccdc58b, 0xec9bce9bec76125e, 0xebca7557eba98e57], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffff39fca, 0xffd6d814ffb85434, 0xffb44c6eff6ea9ea, 0xff5d80b0fede6df0, 0xfec165d5fea45dba, 0xfe33ff49fe21b5cb, 0xfe0fd758fcd39d7a, 0xfc9564effc1cef3f, 0xfbceec50fbc3b464, 0xfb5b2f27fb493602, 0xfadb83f0fa87e97f, 0xfa517e70fa046fcd, 0xf90f6c79f88f60fc]]
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf30aba76f04e87d7, 0xf0317fbce3fc606d, 0xe2e077b6e1bea1be, 0xd9929004d2edb00f, 0xcf7bee5bc67a1231, 0xbc746014b7b42c2c, 0xb23424c9ae018216, 0xada8407cad487d7f, 0x9a778315982b6021, 0x96ef953c8aa675dd, 0x7d5acded7209a3b7, 0x713d1fb0645773a0, 0x5c2b106a59ebc4f3, 0x56d0801a4aa5e49b, 0x48f0c2524556f606, 0x4222a29e38a62d17, 0x351b5a4f2ba76c39, 0x2ad3b2fc26de1311, 0x2565a4be07e05e2d]]
def NB : ℕ → ℕ
  | 4 => 1
  | 5 => 36
  | 6 => 86
  | 7 => 19
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 4 => 0x3ebbd9c
  | 5 => fw [0xfef3bf50f8aa5f3c, 0xf16c36fbeb47c812, 0xe28e6cebdb4894eb, 0xd3d95163cd24cbce, 0xc4ac5664be680f42, 0xb7de83cfb0338d6c, 0xa8915664a09fb271, 0x99da1c8792f14a59, 0x8d648ef686a5b03f, 0x7ee0710977191eb5, 0x6f644911678b332b, 0x6086ad24599ba475, 0x52c25bbb4b7b5fb5, 0x448a62dd3d368949, 0x33868eb02d2097e2, 0x252956a81e66fc1f, 0x16a19f870eb9d4b5, 0x7979309000ccdbf]
  | 6 => fw [0xfdf6c8c9fadb83f0, 0xf76f428df494755a, 0xf1a88511ef182697, 0xec51e17ee95a0775, 0xe6133579e33f4a35, 0xe09055b6dd37a6c8, 0xda887257d7e8c3d2, 0xd507fc86d1fda4af, 0xcf167965cbd0b232, 0xc86d4a8dc561dc4d, 0xc2b60d85c0382ce2, 0xbd841936ba7ab976, 0xb796b858b4a7d495, 0xb0f016c1adad7f77, 0xab7fbfb9a91fe9e8, 0xa678eb35a32d827b, 0xa08cb7ca9de400e3, 0x9ac9a7b397c74bab, 0x94598bb29118048c, 0x8e3541c28b50148b, 0x88d1f19d86013d93, 0x83770b498076de7e, 0x7d5acded7b2d4354, 0x77e20d9b7498d21d, 0x71a944996edbafca, 0x6b9407126880a636, 0x6511378a6285217d, 0x5edbc0c05bd1d699, 0x58408f6d5529ca36, 0x52c3bb6c4fa94b9c, 0x4cb9e99349878690, 0x46da007d4401e7e8, 0x407bd4e03cd5f223, 0x39ee1722375c2eee, 0x345dd31531bc29f0, 0x2f2bce392bb44350, 0x284218d225638916, 0x2278ac711edb4188, 0x1bb945df1874b130, 0x1555c46b121c83c2, 0xf7718780c22da5d, 0x897cba405fcbd34, 0x32eaf530006b94b]
  | 7 => fw [0xf88f60fc, 0xeba98e57ddd5e896, 0xd09dc453c0c40ae2, 0xb38d2773a7aa7e9e, 0x992d53eb8b6e43e6, 0x7e7ca3e570c6dd87, 0x63327594536ebb56, 0x455758cb36ae0eef, 0x29f601071b73d789, 0xe6582f6001b6314]
  | 8 => 0x7e05e2d
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl4 : List ℕ := [fw [0x77e31, 0x203e823205e72030, 0x24b312026420201a, 0x9323021e24200b83, 0x210134342022b223]]
def PTl5 : List ℕ := [fw [0xa5000027032103, 0x88a30033d6140463, 0x25009ac10308daa3, 0x1364302059a2340, 0x5942510087000122, 0x4204003e20207161, 0x590320041c303, 0x994102086d22000, 0x7400004d424104f4, 0x30304aa101010e10, 0x6e000047a3500, 0x2b9621049d103049, 0xb10200e72420bc72, 0x3000df204096b101, 0x29c34012bc20404, 0x851010e8235003df, 0x35008ad34000bbb2, 0x42f2040b766430, 0x3971010033000054, 0x9243002d00002d06, 0x340b6962314b9250, 0xe6430205ab25007, 0xe87410c712130774, 0x33006fca4206ae25, 0x214ce25000160001, 0x5383021124240092, 0x4103086a330040ca, 0x4302a46311491350], fw [0xdaf3500153a3001, 0x2d00008ba2501385, 0x204055b104039625, 0xb7610404ff6420, 0x23334103013230b3, 0x321000f4220010e0, 0x1b025008fd220, 0xfe035011db34008, 0xc231000fc000145c, 0x30411e0350053210, 0x200f600006f92040, 0x9872040ee12140ba, 0xc21505fc24101531, 0x102b4b200e29103, 0x2cc3510cf125100, 0xe400008d4250013e, 0x25102fd1000e1010, 0x2016510013692500, 0xbf3205008b2510b1, 0x21040d4e23100e4a, 0x2004ff10204bf331, 0xc6303049d64300, 0xc5000049b64200c4, 0xe9b31000bb00, 0x80034004df2100, 0x9c0104074f223034, 0xb634081132009ba1, 0x400ae00008f7205], fw [0x63f3050a1ca3101, 0x8d20301dc34001d2, 0xc71312015834, 0x112a202030e2051, 0x16f10108f410008c, 0x235101b200011022, 0x406bc25213e3204, 0x1a5000020a60309, 0x1a231068720502af, 0x35105c410205bb10, 0x2018700001850000, 0x86321014025105b, 0x710206922310a9f1, 0x4080e250112b101, 0xffb203040c6140e, 0x5664101ec3500675, 0x251096223002b320, 0x4002821000d63501, 0x6931004cf100015, 0xd000010825105ec3, 0x50076b34003b8302, 0x15300003ee62307, 0x91240066224308b1, 0x3500c7c643015835, 0x1b210106832500, 0x3c20507cf25100d, 0x1103038a250120b2, 0x4001360000bab210], fw [0xc7c6200bb91020e, 0xce20302071000837, 0x3400cc8352021c25, 0x7a520202660000, 0x6a1103077a212006, 0x132500ef3300cb03, 0x41071721207e8630, 0xfa824000d110000, 0xba3130733350068e, 0x102028335006eb21, 0x203f825008032420, 0xdba24012fd240067, 0xf102055f22008d22, 0x5105f13510882205, 0xb761010b6910415, 0x36202080d2320074, 0x10008b72520c7c10, 0x40cf92400b411040, 0x3f735000623120d1, 0x721301cc22101ca2, 0x3101c72510204000, 0x68e10003f530306, 0x8235002c610101d4, 0x22014cb10009ac74, 0x2059425001ea3030, 0xb1210100ed21001e, 0xd350060e103060d1, 0x405b7642059f203], fw [0xd22100a6735009, 0xbc20400f4315073e, 0x1020d1f35000f731, 0x2dd00007f42540, 0xda6251150220300e, 0x132404ff10006963, 0x5000b322102ce000, 0x3a230033d10007, 0x3f2210e2964106fc, 0xa31071b10102c600, 0x58e22107161030, 0x28d25006af62004a, 0xb331070420202722, 0x50114b20502b9000, 0x4c4351008923203, 0x3f34009282500675, 0x250008130102b235, 0x6fc10406fb1020, 0x439205000d25004a, 0xc35300fd324116f1, 0x10ce340009b304, 0x12b204064f35207, 0xac34100ed3420095, 0x25006a1b0203c335, 0xe2e74001d57410, 0x47c3520532621079, 0x224102e925000793, 0x250520350048a250], fw [0x5672500eaa24003, 0x9700001d5a3103bb, 0x25100ab340119a21, 0x49620505873500, 0x15f2320119250089, 0x6243028f30203131, 0xf4c6030181304, 0x74b01017e25000, 0x8361311ed101013b, 0x231077d250004722, 0xf5e250075a6340, 0x1b024008e7230016, 0x733403cd25103f62, 0x4061b32007ba212, 0x111a205102925007, 0x94104054830408ef, 0x351105b641011524, 0x100cc30202612050, 0xdad3511328b03010, 0x322402c01000a5c2, 0x50099d3500334000, 0x1a51000c6b31005, 0x5b10003a91000bbf, 0x1001102250071664, 0x30d5335003150000, 0x113000830320075, 0xa104095720500292, 0x102db22002fd000], fw [0xa84205103631002, 0x8032303aa1000095, 0x20102783310fa534, 0x1054b10008541010, 0x1a425003f023100b, 0x3313008310006bd3, 0x5000382100607353, 0x2b9a21116f1030b, 0xa732002a4b01028f, 0x3120033a03109e22, 0x30809b0301c62210, 0x6a1634005d20101b, 0xe2100411250016a2, 0x401e83040937350, 0x99410001b123107, 0xea250016d2520792, 0x2400809101038a25, 0x103c934000331010, 0x147340067f623002, 0xd10001ce2500c803, 0x51021734108c7242, 0x42a252054b60303, 0x6825108c32530036, 0x230031c35000e130, 0x308be213040c1000, 0x1b1315069d340079, 0x46240e2910400161, 0x106a161407ae330], fw [0x92f10104bf33009, 0x812410b922500c14, 0x22004ac254091610, 0x40e3b104098a2410, 0x8dab120105230013, 0x61010a1120500893, 0x2007bc6130248251, 0x47c253024325303, 0x871000df120308e2, 0x10100fc1000c1331, 0x5071b61005353120, 0x464223006032007c, 0xbb310325341021e2, 0x52049d0000086320, 0x26210000f610000, 0x442120069351051f, 0x2050991341083835, 0x54935009882510, 0xb2325111392510e8, 0xa2050db610302a63, 0x4000d110202b4100, 0x383250000834300, 0xac231087a1010473, 0x2500204701095025, 0x200aea300136b120, 0x1a25002ec30203f, 0x2223019130203503, 0x50141910302af341], fw [0x697204096b64307, 0x9f25009c010205e1, 0x24007e7610025d20, 0x3112935001e61020, 0x3373130112250014, 0x432000222200fc93, 0x31094462401d5100, 0x80961404ff10100, 0x13201099b1030261, 0x204055b000020a60, 0x20983100055a2030, 0x1b26340757350012, 0x1230030830105e12, 0x50021e2200c32204, 0x17f2410a4f22314, 0x7530407d235101a5, 0x102096b103091663, 0x4043720200d63400, 0x2ac2520a13250136, 0xd350031c303146a1, 0xcb43500a36252, 0x80962400f325009, 0x2fa320a292410a26, 0x24100d4321052234, 0x94410413311000, 0x2fa100013e241078, 0x33200a0a2420033b, 0x20792250002d714], fw [0xa6210100a510105, 0xd92510efe3510b43, 0x2510106205026d22, 0x50a5410106153500, 0x22f23005ca25114e, 0x9250016a2030a4c1, 0x400272500087103, 0x114f35011fd25000, 0x831030b1c2240074, 0x1030b16253024323, 0x2006e1020a713500, 0x4302200a0f1020e2, 0xe720063c10002b4b, 0x230ebd3500d54341, 0x56a202091820306, 0xa110102b72030033, 0x104019324005b700, 0x2d10304d92050, 0x1d572104eb2500f1, 0x31040c6d25200f6b, 0x113311040e03350, 0xa203050e2910009, 0xc0a31060e1000388, 0xb100046314064025, 0x16733002041000, 0x73500016103000, 0xb202017724100d1b, 0x400cd03511377204], fw [0xb7f10001361030d, 0xc52020a092500be7, 0x234012d102024c34, 0xde21511373500, 0x9724000ed314115, 0xb34008fa61008fc2, 0x3046522104ffa01, 0xae4103072f23108, 0xd925011042100bc9, 0x241010e103011d22, 0x2e335000793320, 0x483325064d2510b2, 0xaa30060d1010a9fa, 0x320ea531003f0210, 0xb5725010af3500d, 0x6e25000f61020066, 0x33001a5b4002bb20, 0x503887200ae52030, 0x250303009d3120a4, 0xc61400e410207fd2, 0x5012fe25008fb623, 0x2b4102061225111, 0xaa20500d1101129d, 0x35002a4102043532, 0x10aaf20403f92310, 0xc510200c41030b1, 0x835001a1350084e3, 0x4000ae102039c253], fw [0x98205038e20503, 0x4024003602320dfd, 0x251000824200a510, 0xd033510da43500, 0xea5351080910201b, 0x2104002130303881, 0x1001930308ad350, 0x1a510101402320b, 0x2d35002eb251062e, 0x20210a71030ada35, 0x94410000653310, 0x7a7100096bb01037, 0x125100f432101871, 0x401851010149302, 0xab7210116c35005, 0x5133408192500bba, 0x2500c071000ae464, 0x30d9134001ac3400, 0xb4110202aa101070, 0x335006fc00002cf3, 0x20153a1006ac221, 0x34b1010f3020203, 0x3d6241359205015d, 0x10207bc101015310, 0x300f610110f82300, 0x51f20402f12040c0, 0x92520171305029f3, 0x410164304002d102], fw [0x46531301ed34008, 0x13500a03620083d, 0x604025c240098825, 0x2fa72304d92040, 0x58824310ea250003, 0x8310040c6240c251, 0x20bfea300117302, 0xce72540a603500a, 0xf621007a21305ae, 0x25003cf6300cb610, 0x6f52100c071040, 0x1a7231071c3510a3, 0x351041421005d53, 0x40074c251035a250, 0x20a103022f34000, 0x16b100a222500207, 0x1010204102121d35, 0x98630303cf1010, 0x48332102a47340ca, 0xf30105e830204f13, 0x1208c72500a0f623, 0x3af205030334001, 0xe610404f825007cb, 0x102089825009f635, 0x1e6b03037d6200, 0x7462100232010bc, 0x664001d510302b97, 0x2011702200d3b250], fw [0x7ad2500daa25103, 0x9620204c822402d0, 0x10402ce10302cd10, 0x1071ba1002c61030, 0x2c010106a9100007, 0x41020678230063f3, 0x1502b4101006e104, 0x913230027830302, 0xaa10309bc20502a4, 0x1010c66b0400ab35, 0xb201042c1000, 0x47f2150bda210003, 0xf30200fe3500d612, 0x430e2725003ed253, 0x3ec2510c7c10101, 0xb3400582350034b, 0xb03034e20407f323, 0xc25642143d3040, 0x51242080f3400c6, 0x61010d412420d3b2, 0x510aa83500805204, 0xc0763402892500c, 0x42302026610112f7, 0x2040d21252068eb0, 0x1085c2510ae23401, 0x2d724008d8205026, 0x210201d43210e363, 0x40040ca030187100], fw [0x654250037d10202, 0xcd100033220307c4, 0x3010e6b10002dc30, 0x202db321009e3020, 0x59c30500f1224066, 0xb3500979330030b2, 0x1502952030d1db03, 0xe2963011da70301, 0x5923107b9302047b, 0x35108982510e2725, 0x100fc104034b1040, 0xac230093b252085, 0x41020e13350033d1, 0x40cf3b0309b0205, 0xc99240033410204, 0x9124206b7250000d, 0x231003a253048425, 0x1000723109106041, 0x17d1000b5925103c, 0xf7240136b1000876, 0x1000fb2040918250, 0x122a103009d21306, 0x2225308fb10000e7, 0x2400c052100185a0, 0x1032731503302100, 0x88f34009247200b4, 0x1623027730100472, 0x2104d823502dd101], fw [0xbc3340000134002, 0x6d20208af2100ef8, 0x3510870100040c10, 0x4021620501f82200, 0xf12140094350006, 0xf2230ac2352094d3, 0x30006f2520074101, 0x41a30401536410b, 0x5421010392500204, 0xb0112fd250006b31, 0x77e32403ee1030, 0xedc25405143500ed, 0xa25403d335003e71, 0x200e22500687204, 0x3cf103024935001, 0x8510407cb1000376, 0x21504132030e2c24, 0x205a721503fe2500, 0xf372040eb0252000, 0x321001d2100f572, 0x4103a5713085f250, 0x1651040e5721006, 0x4f3120e0025207e7, 0xa10039710200f821, 0x3af2030eac2500, 0x388103038710108c, 0xf30201f020200d32, 0x50034e3030d7f103], fw [0x5e9351008764304, 0xd610208faa100016, 0x1020f502200fab25, 0x100836430d1d6120, 0x4cf101012225208b, 0x100037a23002661, 0x206782400262103, 0xc1125000746430c, 0xec25004723020916, 0x1000e033400aad25, 0x37d74108ac3410, 0x16b40029920500d, 0x725003f930115042, 0x5007e810003f0332, 0x78a3410eef25102, 0xdb23004851030d9a, 0x2420640230131d35, 0xd203022d2500, 0x8cc1000f5724208f, 0xc20500a82120c992, 0x5003f32510adf205, 0x334100021725006, 0x3c101044c1030090, 0x20105883300a3d60, 0x300b22500a593400, 0xc0025003dd2150a7, 0xf720001135000ae1, 0x1042c1020a1c100], fw [0x12d64205eb35005, 0x6d1030b9a3300004, 0x22300d1b410ee120, 0x400c820301bf2500, 0x60eb031178310004, 0xd3400bc335002c32, 0x30119f340013a252, 0xef7643104420311, 0xf620404e82040f4c, 0x10400f6642010c35, 0x2cd10305321010, 0x23825200e4642054, 0x8305068630307131, 0x10141330113d305, 0x167100cad35105, 0x111020ff12430a4f, 0x25103d221000c564, 0x200c4623032a2400, 0xef7103032f31004f, 0xf1030248212050d2, 0x30fd32130c32205, 0x331030e1c22001, 0x4925300ae6420bb8, 0x35100dc242111124, 0xb5233000232050, 0x8dc210071310013f, 0x920301c225004403, 0x2109d530306bf101], fw [0xe410407d83500e, 0x5b350071c34113e3, 0x205038710201d925, 0x30b5e35005f62400, 0x41d212037d104086, 0x22300a0fa2107cb1, 0x300c510400c4102, 0x73d2510f5635002, 0xaa1000a6033001b5, 0x301018763405c410, 0x30d1d10000f13130, 0xae1040a0120300a, 0x210067f72008de2, 0x200215251044f330, 0xa5104048e3010b, 0xd710008e0205049b, 0x100098e220023331, 0x10302500ff53030, 0x871041213251052, 0x331000e025000831, 0x4115e2100310202, 0xa0b350015364305, 0x9610105951020f4c, 0x62412a6351007410, 0x406a960406f13200, 0xb2a0000959331050, 0x12100136643018d3, 0x1015d1000176204], fw [0xe81100002d1040c, 0xa710001531040747, 0x2040b9125013df35, 0xd7202040b1040, 0x672400010350066, 0xc1020bef310025c2, 0x500af4205002c210, 0x4ec240001610403, 0x29213107610202a6, 0x25307ad240020a64, 0x30674305012d1041, 0x681020821235020, 0x4642017020401682, 0x40130425002ed204, 0x63c103148733005, 0x2b205079a3510734, 0x3500136710063e24, 0xaaf20513281000, 0xb9933009a7324064, 0xe30402f621303322, 0x500dca3501015a32, 0x67f71007f220500, 0xc931200f610401d5, 0x64304ac21403aa10, 0x4014a25103782201, 0x12734000382200da, 0xb30074d2050cd03, 0x4101e6b0106bf724], fw [0x689241040622102, 0xaa6230c233500d4c, 0x2031045100136334, 0xc410410be6410, 0x1d5104042135000b, 0xb103049b10403f32, 0x5308cc10101d5701, 0x98cb02048a24011, 0x2735000a51020362, 0x252019e30202b460, 0x3013a202022f2500, 0xd5323013b32100ed, 0x100082325007d83, 0x400cfa1000395232, 0x871010b2d34000, 0x8310204e825006bf, 0x10314dc100138920, 0x40664215088e2350, 0x6af101026264206a, 0x9104018710310686, 0x4202472200287251, 0x114e35010be10104, 0x2c101061534002db, 0x313068e10109fd30, 0x5031225108fc2040, 0x67f103015d103026, 0x32421076b1412823, 0x4006791010cf3101], fw [0x482203036722314, 0xd9100122b2021267, 0x250066c741026210, 0x4121521208892400, 0x9baa0302fd703005, 0x62010e99240047e2, 0x521168b040eaa250, 0x81833010ce35001, 0x2d1030aff2500b9b, 0x2040fd5350038224, 0xd913500e4a3500, 0x51431006eb2520c6, 0xb350001a20107772, 0x51045f2510cad253, 0x10e10404ff10406, 0x112150d9f2500927, 0x35000ae10000fc10, 0x3026c22400f61030, 0x73e1040035310020, 0xa10403f723102ce6, 0x230aa933202cd641, 0x4d61030016a300d, 0xa434000e410311dd, 0x2100d30251038b20, 0x40af631304383200, 0x80e220071b10304e, 0x120200d110403402, 0x50107534001be313], fw [0x12b735005f92500b, 0x5c25000bb10103f9, 0x3320829102082810, 0x202fa10408fa6200, 0x1e61010472313046, 0xa251039521308cc7, 0x2405b71040524252, 0x2dd1040136a2011, 0x3a3050809b210513, 0x24010b7230022c30, 0x102ce10208ec7200, 0x2cd10406b52120d1, 0x51000596104066ca, 0x2034b100047c320, 0xda061002b910403, 0xb725201a51041076, 0x6230388643064022, 0xc50b3012bc2050, 0x2aa1020be23020ff, 0x234004ac224008c3, 0x10a95250087a712, 0x18710207c51010a, 0x3db120b5232404d3, 0x250103d350049424, 0x104272240a037100, 0x7c8252072f330016, 0x5101015d104034b6, 0x241002350003e210], fw [0x3a51040a6930403, 0xf733005e025008cc, 0x1030040300048562, 0x306791040dc32500, 0x129303060e640075, 0x124004b1251066c1, 0x403f42030388104, 0x10fc250037031200, 0xf31002661030017, 0x22112d3101026210, 0x10a5c240063cb020, 0x92100a7f6210a4, 0xc100113a30303f03, 0x20087a103042c632, 0x108e250141324008, 0x7110308701020070, 0x32000463150b8d20, 0x410681000204b310, 0x6cf230077e23001b, 0x220012db0103f42, 0x5001b310143b350, 0x7f532003ae24000, 0x80204085410304bb, 0x25305a7212018d35, 0x1020aa02020a1010, 0x6bfa030207103013, 0x6a30083d1040a1c6, 0x230c39313025c230], fw [0xec301053264106, 0x62251067c251029f, 0x3510f52204020d22, 0xbfa35001d27420, 0xd4231042c103020, 0xa61200c3205048c2, 0x30075e2050f8b603, 0x42215098d25010, 0x5725009133130142, 0x32000c731102fd10, 0x102fa10308281001, 0xc205128630500b, 0xba4100a730103e62, 0x202dd1030924101, 0x11d825002d010202, 0xce104005625101c9, 0x250053720504d664, 0x203e5104142f2520, 0x2c010411c235008f, 0xb10302b910306af1, 0x2000d2011306250, 0x6a9101007323206, 0x1b221070a20503db, 0x350154d30502aa10, 0x4063c6400d9e2500, 0x2a41040895215068, 0xe10304c235104d32, 0x4008bd350037e323], fw [0x29020505f625014, 0x9510103a910203a5, 0x1030e4a340075120, 0x306d121204d61040, 0x6e72020b34205039, 0x71040121250082b2, 0x1205bbb010595642, 0x5e0220144e20409, 0xe12030153a200388, 0x102009b302025d20, 0x5037d1030e7b3200, 0xbd763204aa1020fa, 0x7340089e74109b91, 0x10afe30202ec352, 0x10340120525012, 0x86303071362010df, 0x2500f48251012524, 0x2045331200842021, 0x18134007f2220004, 0x32340d9f240146a6, 0x4011d62500485102, 0x75a1030a627100a, 0xe5205087073113bf, 0x20206112140f1d25, 0x30c4322100831010, 0x98c1030164305098, 0x31010ed0b0204c62, 0x1504ac3230334103], fw [0x3302082810115, 0x5735007cb6420233, 0x3510a7f101042c10, 0x4069021011f62050, 0xa7b103049f304054, 0xb1040656242025f3, 0x20082e24105c1214, 0xae02050ffa33000, 0x802020010241008e, 0x241060e642080d33, 0x1019325008373500, 0x2b974001851000f9, 0xd25001d2a3105321, 0x4005d2030001241, 0x25a350013921502, 0x79250063e250059d, 0x20307e810304e120, 0x301e610002d52210, 0x3e7103017725103e, 0x51020a472040a563, 0x504912201519350, 0x20820403cf10403, 0xd92500fc8350146a, 0x1030a1c10307c510, 0x402b963100432320, 0x23020507302500a0, 0x310306fd10001b21, 0xa323040587213], fw [0x13ca3520a1b25000, 0xe4a1000e22430660, 0x25100642400fa825, 0x11173500b2a1030, 0xf5c31006752020b1, 0x2103089e10406af6, 0x41037e2210cfa103, 0x11d221020a64011, 0xfb34104aa10401e6, 0x604020c250136f35, 0x10c592500fd22501, 0x181350144d100020, 0xf25001ec34012112, 0x100c23340028f352, 0x87010300fc10108, 0x81341075a1000952, 0x31300f4250048510, 0x40536350113e2050, 0x6e92050595104022, 0x7210006925301b26, 0x400672310712212, 0xabb3030f4921200, 0x54241077e23100fc, 0x701057110400ff25, 0x20c8d215003d2510, 0x3b251003a22414d, 0xc10201b625000b93, 0x21063c6430829103], fw [0x7973510334a4101, 0x7525101b26310571, 0x1030e3ba21016222, 0x4088123200871020, 0x27c3300315a4200f, 0x932107cbb2011173, 0x4007f732101d4250, 0x55b101155d30301, 0x522410897241006e, 0x10000d823001cb33, 0x2f0210054b1020, 0x6e103013a2540da, 0x10201372510d6a2, 0x410924102002db04, 0x34c305101eb3004, 0xe25003253510736, 0x64200c5101152835, 0x11c23400cce2410, 0x16b140292251001, 0x6a32061a330010a2, 0x3100432300b76103, 0x360231010323502, 0xae21000ff2530329, 0x3020b691030d3024, 0x102cb220063c7121, 0x19f350010130006f, 0xd613003361402a23, 0x102693400582340], fw [0x8b231401d5b0104, 0x1a305010ea310736, 0x10401f621200f6b0, 0x303a9a43045a2310, 0x305330026263004a, 0xa72308b06410db61, 0x10e10210a6340, 0x1521001df22403, 0x8c22001de22101d9, 0x254075734000fc10, 0x20fb620200d1b240, 0x6fd1010238221017, 0x52500e2e62311242, 0x5001b92520b2e230, 0x28d23005bb10105, 0xb710300f32030315, 0x100028721004d610, 0x86421400746201, 0x1a6310025d204098, 0xc101006e64301902, 0x41098310402da250, 0x59610200c510300, 0xc41010d4e2411545, 0x25005f623000bb10, 0x408fb10106af1040, 0x73e100018221308b, 0x32510083b0200ae1, 0x30ef710000a5103], fw [0x24d2410d1510301, 0xb35001d21030224, 0x240003362406af10, 0x3118e33006a91020, 0x27723113ab100002, 0xd613032620400033, 0x10090e24006a1102, 0x1363350054b74100, 0x1931007a921002fa, 0x1010165643028725, 0x3043920402852410, 0x1b210200e41010ca, 0x12050187b02068e1, 0x402082500871643, 0x91325104ac31301, 0x1035002d52400412, 0x2101221310012232, 0xfef20401871010, 0x595a210185103017, 0xb20204e425000623, 0x220249251089a320, 0x8e72520cb610201, 0xee231016510311db, 0x3500ca92150b7f10, 0x1015d10109403500, 0xfc6420153102002, 0xa3010378221002db, 0x302122310854730], fw [0x35123102d12500c, 0xa774300693010871, 0x1040c8c330153360, 0x3005a2120c543020, 0x73300266104075, 0xa10202cd64008563, 0x410f5e240090b214, 0x8c724002a41000b, 0x3810400d92020319, 0x213031724208fa61, 0x209246410b2a1040, 0xc5632030c243125, 0xa3020ec935108813, 0x310d172410e56b12, 0xa56310207b2307, 0x1b10404342050204, 0xb030f6c215077d20, 0x3008762301062040, 0xd9c34006fd10410e, 0x6310046225100ed3, 0x1202071040d7f100, 0xe0c350021524101, 0xd5b0202b8252113e, 0x20408df351057174, 0x207e8104123c2500, 0xebd34001e6103018, 0x564300d1b2103151, 0x1015224010e4310], fw [0x2fa10202d0b1207, 0xe810207e7104055f, 0x25202d0a40030335, 0x15225005bb1000, 0x3b725404ea3200a2, 0x320205c472002dd1, 0x20199302093b212, 0xe56103015d61205, 0xc235109b96410a03, 0x74007c5102015362, 0x302d01030dac3100, 0x2ce10102cd102127, 0x42100e6c31402c61, 0x209c73510d2a230, 0x2a4b240c3b21001, 0x383510e2e1030bb9, 0x1040e291010087a2, 0x2b910202666240, 0x55ba420985205096, 0x6212038423206722, 0x50e222050382241, 0x9946410e1010101, 0xa5b210a5b215098c, 0x64309a8341079410, 0x102a410300837120, 0x36722401e821201b, 0x83050cb6741035b2, 0x4307ea203098b301], fw [0x2c01020fc5b3104, 0x6d22402783010387, 0x1040678250099410, 0x4020764104632510, 0xb2731302af30104e, 0xe212098c10404de2, 0x500456252096b100, 0x60da4300702120b, 0x8f30401e66340a26, 0x2501118305104425, 0x100234004952030, 0x5c210042b25300e, 0x725002fd62400512, 0x1004202510044210, 0xae1223034b10313, 0x852050913350003d, 0x3110027240082910, 0x4139d60308281040, 0x33d101071b64001b, 0x262403341040fa37, 0x2002173010215312, 0xa0364303f825102, 0xc6642098921500d1, 0xb200342210092410, 0x401da23003151040, 0x1433200e13510b2, 0xe232018761405412, 0x50000532102fd104], fw [0x35a220040c10102, 0xc661303e5b02142b, 0x2301451204037da2, 0x7e764003aa6430, 0x40710106a0221003, 0x310003cfb1408e21, 0x40f9b32501a5b20, 0xef34004d663004, 0xe224303ee102060b, 0x2401166350074b22, 0x1024c35012852040, 0x38762401c632002d, 0xd100067b21003cf1, 0x21045a030383203, 0x3a5b03041735008, 0x71a0204b125302b4, 0xb2105b332010b322, 0x10cb61040397a200, 0xff1350006d312137, 0x5100060e10111b53, 0x500f2c3030ad8243, 0x9b910403aa10303, 0x88b121098a3010f4, 0x21003a910400ba21, 0xb2025001713040, 0x9ac104110c30208e, 0xe2500d2a24005bb6, 0x403f124003ed230], fw [0x50f24207fe25, 0x50d251050c2520, 0x50b251000c3020bd, 0x125208a42500b126, 0x430b41100144e205]]
def PTl6 : List ℕ := [fw [0x150615013c63002, 0x9104017f3200181, 0x262011a34000aeb5, 0x1b4e1001011040, 0x3cb4002cce43007, 0x5b2100f7b0400130, 0x5622100dea21, 0x22bb50012923100, 0xe5643012822400e4, 0x621038b72400a2b3, 0x686500256b400, 0x8c7400333753000, 0xd0000160b4000de6, 0x420041a500007602, 0x3b4a40003e62100, 0xd6510107b500311, 0xe310058b410417e0, 0x4000a00000f81050, 0xf710102e6104037, 0x6305023133200070, 0xa940003b3100, 0x1da4100da65200, 0x2000032972301f4, 0xb3000c470203b3a5, 0xd865400021000, 0x41d62000f210502e, 0x110502eca4000871, 0x1fc104], fw [0x21a104018c26304, 0x4710001a17210218, 0x10401d2603042926, 0x2000003b55000, 0x366710000e312046, 0x920400f863500a42, 0x3000f565200c3501, 0x2b1205003625000, 0xf3614001d00001c3, 0x223038410402d626, 0x10011261046ab500, 0x48100042c250018, 0x6720001b00003e41, 0xd122400f2615, 0x1071040030b5000, 0xdcf2000f16400212, 0x104021110402ab22, 0x1007b702003c6240, 0x293253001800001f, 0xea300017000009e2, 0x6000ee65100cb323, 0x8f604036422600, 0x5a220011d3400129, 0x2030362226001500, 0x126201041050, 0x24d1020103104039, 0x3360027e65401832, 0x210151615032f404], fw [0xcea21010934001, 0x2062000290000264, 0x1040106642026310, 0x5001310000082210, 0x27000006cb40037, 0xb226026010501ac7, 0x1403ea10000e0242, 0x1b602003624002, 0xa125301046350277, 0x1000025000003a71, 0x501036240032b500, 0x2036120277204005, 0xba5002a6403015d3, 0x23002400001b2650, 0x14024202b0a4101, 0x1710402452030101, 0x61401a17040262b5, 0x23000009f3030, 0x16241003eb31015, 0x4100029172102037, 0x14015ba400183206, 0x3df614038810301, 0xd2605037523200b1, 0x61200dc40100b061, 0x4025b10302e51000, 0x1424101d2712000, 0xe331013c23102591, 0x5035fb500002b51], fw [0x1ec7510396a5001, 0x2e60401793500188, 0xb4000c9613031610, 0x2015aa10028e1020, 0x15b241045cb3000c, 0x35000086b4101df6, 0x4011765400dc400, 0x32000041da4002, 0xfd650044eb5003b6, 0x6100002a2101e275, 0x200a94040311f030, 0x2e832100f7402031, 0x1102009862100300, 0x474f02002f000, 0x2b50012310100, 0x2e000002d000034a, 0x60401aa605025d70, 0x5000db400027b400, 0xa20026a105012, 0x21040366b3001eca, 0x4000c3613010b620, 0x3f320302aa26301, 0x3d605029d621005b, 0xb5000eb504002b00, 0xb0b5002201030, 0x2a6e40021f103003, 0xf203001c30302792, 0x3014a3200107654], fw [0xc2100022f65002, 0x89105039c2030035, 0x26301f575301e522, 0x1032710100430000, 0x1331010407a50021, 0xfe030131105006c6, 0x1400a3b3000a3b50, 0x41000012365100, 0x40000002121200b5, 0x33000ae100020361, 0x500c2621035fb400, 0x3f0000122654008, 0x67100368713012e1, 0x103517120366720, 0x3e00003b6b4002, 0x7e10501a6332003d, 0x3c000003b00, 0x38410100212410, 0x3cb72001cd30600c, 0xe605035f75102bdb, 0x40003a00000c4602, 0x17a40041525002, 0xf422300e55030171, 0xa30045cb40014232, 0x102b222101762310, 0x2a27040036000011, 0xb24102ac65402dd2, 0x600053221022e104], fw [0x22f6400124f2000, 0x437020151b2000c0, 0x36002c4653007d63, 0x5010bb5000520000, 0x1cc7040089b40035, 0x1614004fb4001123, 0x130133e4000d4b40, 0x2be65200f210002, 0xed20502bd65203b6, 0xa4000ebf40004f00, 0x1b910000e26310, 0x3361020068250017, 0x5605029110201723, 0x50015d3400104612, 0x16b230037772302, 0xa22500040f4300b0, 0xb21004d000013c10, 0x100ae60300392620, 0x4a604008461001c, 0xc721032f1020230b, 0x3101b9b500024b20, 0x1aa7030055a5003, 0xde604007162302b8, 0x653002f101012eb0, 0x300063010264e200, 0x102300213712038, 0x9100013510400f75, 0x1001432000d9621], fw [0x1e271301f5a4200, 0x5623000eca210351, 0x6040148610007233, 0x351a5000d8b410, 0x6171301eb74000f, 0x7f02013c631032f6, 0x40004410301e0b30, 0xa8b310061b5100, 0x27b30000922001d9, 0xa400213605012450, 0x40052a51025b1020, 0x11d32300f761301a, 0xc71203be10300453, 0x300c022000f4613, 0x2b8a50046960400, 0xa023002591010086, 0x60200a8a4001f4a4, 0x10080b50005b0000, 0x134223006b203021, 0x3603032ff1301e0b, 0x500351a510059000, 0x3c100003cb2102, 0xd625101772520131, 0x6150148104007232, 0x3014710100ee2500, 0x4626100c4350007, 0x3a52006b26002ac1, 0x1eca420143105], fw [0x62a52014f61402, 0xb8a40016e60300c3, 0xe13006c0000264f4, 0x5810200602310, 0x6a000014c612016, 0x2103026b101026a1, 0x3021260302b0b50, 0xa9f320158b1500, 0xa9e300179a400083, 0x24002e5e40010662, 0x3014862403dfa210, 0x2fd250014763100c, 0x8240026810400452, 0x3038261300e5404, 0x2ac10501e2a4000, 0x680000000a30004f, 0xa500313705008126, 0x14463001eb7200, 0x44d712018624200f, 0x75000151b3002641, 0x2015b10101e9724, 0x2631030084b3000, 0x27030151a300071, 0x605046360300c022, 0x1004b10202e32520, 0x260102015810300d, 0x4a500072250026b7, 0x4007c70500dc404], fw [0xe46040028a0502, 0xbe105002470402bd, 0x10500c3f430260b5, 0x27e10204715000, 0x8000003d1206017, 0xda030171103007e0, 0x2062102e5f43, 0x249e03007c00003, 0xc8b40009c740007b, 0x1ea260007a00, 0x188603019da500, 0x18a2101fc714009, 0x2321044622101be6, 0x402b8105015b641, 0x8cb50016e10100, 0xf8100016432100a9, 0xe410094100019424, 0x2041750000e2b400, 0x1c1b3003df104007, 0x6000007500003aaa, 0x4000730000071000, 0xc4b310101a5003, 0x5110300737240124, 0x4000405713044eb4, 0x4bb4002e56430, 0x32fe410148b30018, 0xd2420073b520120a, 0x32005e3230133504], fw [0x44e710008f70401, 0x16120366a40029d, 0xa4002911040230b4, 0x100c3f040133f020, 0x15810000d7b21012, 0x661300b4621012e7, 0x2100deb400044623, 0xf4b5100b523100, 0xfd36002f9651029d, 0xb30004bb20041da3, 0x3ea10400006120, 0x49820301e5206001, 0x9203002d10000323, 0x30006a704002e704, 0x1335010444b4003, 0x2ff0302a9b300086, 0x75603008500, 0x17510502891010, 0x117a320084602004, 0x50000c5a5001ed6, 0x5202881020040e40, 0x1b2b210482b5002, 0x39b02008200002c4, 0x105003db40010222, 0x144100006d3210, 0x16264302d8102009, 0xcb21016eb0401b86, 0x25003db5000c4710], fw [0x1ff313004472101, 0xb4e40014760401e9, 0x721022ba32040510, 0x2004370402a6f410, 0x1806120179642013, 0x361300dcf3200dce, 0x3002a6f40029d103, 0x1717500348a5003, 0xa654038210201ac, 0xb51035f35001a860, 0x4024fa300256a500, 0x12e61400ebe12000, 0x225000532100396b, 0x50040ab50021a724, 0x18610202de73200, 0x122620263a3002e6, 0xa50007a10103f671, 0x400aea4001fa7030, 0xe5e3100d8b30013, 0x5b50018010402746, 0x4100900000002704, 0x171643034ab5101, 0x44612001e20303aa, 0x6200082710020d70, 0x30085a5001f56500, 0x17d1030296a40022, 0xb100041f22000372, 0x1000ec6500191250], fw [0xa300002e232303, 0x4725000d8b31045c, 0xb5001ec2400301f3, 0x10b60400c3e040, 0x35305039671000d, 0x4624005563000a20, 0x311f410296a50, 0xa100003aaa3001, 0xfeb3001866420052, 0x65100eb50000ebf3, 0x201ac100003ea410, 0xedb5000bf260016, 0xcb4003f010000ce6, 0x31038461501abb30, 0x351b500336b5002, 0xf920301c76300133, 0x5000101b30031665, 0x3003f621013c6140, 0x2993030084702030, 0x1e3000e5f21017d6, 0x13007bb4002e5104, 0x3c625047110001, 0xb934000906210143, 0x100001db21012440, 0x30087a5000526100, 0x2a6101002e702008, 0xb3130122b4000f7e, 0x1301acb500311641], fw [0x405e4300f461000, 0x44305013432100ed, 0xa51040870400b700, 0x2b810204241030, 0xa5f4100b7640035, 0x6250002da300405f, 0x1301a210102e6640, 0x2b410400a9e4300, 0xa10000260100b0, 0x8c100018d64, 0x200563320335b050, 0x202b400032740003, 0x33000316b5001a01, 0x5028ab5002eb303, 0x14c6230058a5003, 0x4b26002f910001fc, 0x712000a72103ad30, 0x3002e6030000b200, 0xab50026474101c, 0x8100009d251019d1, 0x4004d63200e5500, 0x4b61200f7f4300, 0x76050030602009a, 0x223014761202af10, 0x40171b40035e3130, 0x3d37400366a30001, 0x36200396a30002e3, 0x1d12040390e10], fw [0x26a50007820500, 0xa9101004462500e0, 0x2400038260002134, 0x1363400296a310, 0xa710201fab5000e, 0x826000ad3210013a, 0x3001b210101a0615, 0x6a712013510000, 0x26b30004163200a6, 0x10001ed642006c71, 0xc400003582600, 0xf26240148a40015, 0x4a210044220019d6, 0x2400c20000051306, 0xe5f43035332302, 0xc4104004ba200106, 0x6030117b4201f5a5, 0x52a4100071000, 0x2be10302bd101015, 0xa50000aa4001a2b, 0x5046f6050374203, 0x37860500f7f0400, 0x1362101bd223024d, 0x3050062652015863, 0x4000ab100126b510, 0xb71301a8104037, 0x332302bd10002f91, 0x501e1321022fb30], fw [0xb06030061b4102, 0x1f50300716240012, 0x221020e20401e2b5, 0x1010762103ca2060, 0x1486200300a4000d, 0x400003aa610034a6, 0x34000d6230316105, 0x2a6f43000ab3000, 0xe8250006cb200017, 0xa2100c425100ec25, 0xf4b30006c6150, 0x1ac61301ec24201a, 0xb6510065303026c3, 0x5001b910200c5b30, 0x1f564000ce63002, 0x89753016e61300d7, 0x70300c02610124f4, 0x100bf26103111040, 0x2beb410002102022, 0xd23101a010000757, 0x21002072401a8654, 0x1aba30021a72101, 0x5930303dea0203fb, 0x32100edb30016761, 0x301dc212003b2500, 0x117721030a10501f, 0xd20300ebf020032b, 0x3001fc70401d2604], fw [0x2010000c032000, 0x41b12001db51013c, 0xb500024a3201c0b1, 0x40412b40021f5010, 0x133f420086a50025, 0x2f0201f825403073, 0x300bbb3002a9640, 0x35165202e510100, 0xff26000be36003be, 0x105014c72002e161, 0x3005961200dc0000, 0x24e72101f524203a, 0x322100b760300112, 0x21007a6210140221, 0xf4a20030a70300, 0xda0000133e130024, 0x60400353030107b4, 0xc510102607120, 0xc4b5100ca21200d, 0x700000d910001c21, 0x4030720303a8360, 0xc310203f661401, 0xc11030441103034d, 0x65000f7e0401c662, 0x6632502de1040, 0x2342210489100035, 0xf750045310001b26, 0x510068a400017b40], fw [0x1d2a32033db5000, 0x6a61402596520007, 0xa2101c32240252f0, 0x30225630004fb210, 0x136321016b34001d, 0x130401a423102216, 0x13002ea500166100, 0x148b50001e23100, 0x100045320502d6, 0x36001c164301c062, 0x103ce10300236310, 0x4db20004db21002, 0xd10200ed00000ec0, 0xa50004bb41, 0x1be61300e5e4200, 0x3a6130084a40003e, 0x30101ef2120090a3, 0x8963403471000, 0x1c334001d2104046, 0x860301b4f200382a, 0x510052b4103dcb50, 0x12661003c560303, 0x5665200753050027, 0x21000e4000004d10, 0x1fd2420264a300, 0x12120601b8605035, 0x7f02029d72000eda, 0x31006624000dce43], fw [0x6f260027ea3000, 0x7e10001e71010082, 0x7500232a4001b721, 0x3002772101756120, 0x1d265401e2104021, 0x5264016e72101dcb, 0x301cf6540101000, 0x98a210059b5003, 0x9920304631030055, 0x70403df103001810, 0x9461400ea2610, 0x167b4103ba26103d, 0xe1050447b4002f91, 0x401227030075625, 0x20f253017560301, 0x88a0303676030424, 0x7210051304002bb5, 0x201c763100ebf430, 0x116261008670200e, 0x6213002b100005ba, 0x400003310003ea21, 0x1dc101025324000, 0xcea30007522001db, 0x105003c721008272, 0x7101017a1000, 0xf861000a9500004, 0x403011126000702, 0x300208350021c250], fw [0x2ee620044fb5000, 0x51330034d1050038, 0x205030b104027926, 0x3a720030a1010, 0x383720021360400a, 0x7a05002f6500090a, 0x40031da1000afb40, 0x58b51002f62102, 0x68b3001e7b0401bd, 0x2250455205030730, 0x4027760503446030, 0xc3f100176360001, 0x9310034a10300f3b, 0x400055b510302103, 0x249e4003a126003, 0x110200ae7030274, 0x2510288a50001f21, 0x3040760401070000, 0xb47040126b30024, 0xd704017975000851, 0xa11000018101, 0x71201eb10401, 0xb603016c10001b8, 0x60303aab3003b960, 0x4007e61203263500, 0x349f30048235000a, 0x165201733600301f, 0x4200a9e420188a21], fw [0x2b43400135a4000, 0x3820400a1a42001d, 0x10103f51040073b1, 0x3026071402645020, 0x1642300027a31046, 0xde40003261201ec6, 0x4201eb6240054221, 0xba615027e65101, 0xc1a02011d330007f, 0x320004462401fa10, 0x400f032003d02230, 0x3511050313105023, 0xa3400412b5000306, 0x120002734014ca50, 0x15102004410004, 0x3560300587200041, 0x63401e26140494f0, 0x3024520500ad3140, 0x36230013d62103d, 0xf650000071300dce, 0x3100663210041604, 0x3b20401dca1203, 0xea1010366b5001a2, 0x61400b07210027b1, 0x3b62100e92320, 0x3ca262020030303e, 0xe70300eda5000f41, 0x2006d330004aa31], fw [0x292323021210500, 0xa9f4100207150167, 0x6100051232004a60, 0x50390e4003b5f300, 0x2f10001fa654010, 0xfa500150604021f1, 0x454b500237262, 0x1c6a42026310000, 0xad304019d65000ee, 0x7040471e24020b10, 0x5006c71301aa1000, 0xdc500003c60301f, 0x5642036d10200f7e, 0x42019db5000c4a40, 0x1c430300e470401, 0x536120013623003b, 0x60301c2a0201f321, 0x3025c61201506140, 0x1f22420264401036, 0xb1020471f1401b26, 0x401240000186b50, 0x349e20012300000, 0x7bb410293260007a, 0xb420455100012200, 0x120000035c7100, 0x1206510048605014, 0xcb5001c6a3101dca, 0x30356105024e625], fw [0x4e263038862000, 0xdaa1500edb41002b, 0x714016b2410086b5, 0x1000522000e5e410, 0x1ef2140027b5100a, 0xf61300f7f1000d71, 0x45a7300122100, 0x122b2101a110000, 0xb02200453a050259, 0x64200edb40013100, 0x15226003517040, 0x453605003c310003, 0xf60400c7a4000247, 0x1502257100352340, 0x62100000aa5004, 0x4fb4000dce4203c5, 0x2500390f4000dcf4, 0x1006aa5100ad2200, 0x3e10102afa50041, 0x2105044d70401feb, 0x50012e6520154a40, 0x1dca4200c761400, 0x4b613003ea510171, 0x340007c604003010, 0xb0a50019da300, 0x20ba32002b102017, 0xcb2100e540301c6b, 0x520180b3001f1360], fw [0x1d5623004a10001, 0x4800000b821303df, 0x250000c33001cc70, 0x30013101046d1000, 0x9321027ea5103f, 0x171000756240082b, 0x300075723006f205, 0x1430000167b3001, 0xdb10000edb210075, 0x10000e4a02046a70, 0x4007310001041000, 0x3ea7040398321003, 0xdb2001e0a30000d1, 0x302bea40022f630, 0x3d8260027622101, 0xc0b510211605000b, 0x10302ac652000a10, 0x2007ca2101dcb530, 0x1882030052241033, 0x9b42041910000aa2, 0x2300071030424102, 0x6a613021262500, 0x4472301dc6320130, 0xf42005026302a971, 0x1c762400021010, 0x757030260610009, 0x92030349f100357e, 0x32006ca100125102], fw [0x141260004371404, 0xab400036a30047d, 0x75001e061301b9b4, 0x2072000201040, 0x405f20044620600d, 0x7603003a61200ee6, 0x3102321030041712, 0x3b6040026a3000, 0xe3221029610000dc, 0xe0102a6501039610, 0x5008262103e52600, 0x8206031672101c, 0x3323001d10200ff2, 0x3001c6b31003e724, 0x1b705025db3103, 0xca252004db30001b, 0x1040040e41046960, 0x301510000055a300, 0x20034001dc61403a, 0xe710001810300013, 0x1007e6130017103, 0x94712013e26102, 0xa6e42026b100022b, 0x102034d103005b10, 0x1001510102413600, 0x175614007d100027, 0xe2100356a4000327, 0x3000d131601d4360], fw [0xc96200388b3000, 0x3c723023fb1300a9, 0x40301660000124e4, 0x23bb05001c2060, 0x6ca400029102015, 0x4a500166652006b2, 0x4000f3b500239b05, 0x1bd330004f72100, 0x281030007604035e, 0x304022b632002710, 0x20030a31007b6130, 0x2610202d0260004, 0xfa30007a62300e73, 0x5002510303ce652, 0x308b500171b5000, 0x2f60400c9a2102a6, 0x50302dea5203b2b5, 0x7a70300241040, 0x46ee0100f4a40015, 0xa610047e20604246, 0x300231010024a30, 0x1d632100e232403, 0x571030356103032f, 0xe0300f8615023b10, 0x103c865101e76130, 0x19c321023910102d, 0xe73400447150030a, 0x30009db410260b51], fw [0x2a92400124e3202, 0x1bb21043610003ff, 0xa500256104023235, 0x24d100011c3300, 0x14b303035cb41024, 0x9e410117a5100d97, 0x400321020424a50, 0x24d70501c165000, 0x7a10001d33510390, 0xe31018d740007f26, 0x201c7b320482b400, 0x40a72101b5b2101d, 0x132301bc23100301, 0x20044705002f103, 0x1d120300b070302, 0x2110001fea40024e, 0x1040058b20003f60, 0x30035323036b1040, 0x2d1010047302001, 0x870300a6a5002037, 0x1502143210367604, 0x232643023fe4100, 0xde60300d7a4001cc, 0x10002e6a40014e10, 0x30252e0202fd6040, 0x124e43036710400b, 0xb03002b10301df1, 0x12450001dcb42], fw [0x1e73520202a2101, 0xe26120043102046d, 0xe030098a50000775, 0x100a7605023ff200, 0xf0262024e654017, 0xc000025cb3000411, 0x400401020040e21, 0x8234002f9a2301, 0x25705025ca30010b, 0xa50003f104016d25, 0x26010300007400, 0x123a05004ba4101c, 0xa321003d10200cea, 0x3103f2251003c101, 0x3b10100b0a5202, 0xe06030133f100232, 0x72000e7263003a10, 0x302ea304003f7040, 0x349e1000afa5103c, 0xa205003f60100ceb, 0x5100c34040160103, 0x6271400d925000, 0x85b30025d105004b, 0x7100036102025b10, 0x4020b10000573200, 0x84a500082b50044, 0x1b500154b4003c51, 0x482750020db50], fw [0x309321033da4004, 0x4f350039010302f9, 0x25001fc705003f70, 0x50348a30004f1030, 0x36d64203c8105012, 0xc220025d61500446, 0x5002810000fd262, 0x32d2030027a5102, 0x3f504043c604025b, 0x654006d3310094b4, 0x34c720030b7240, 0x36b652004d104005, 0x8b30007571500c61, 0x73713004b103, 0xb0624004a10402, 0x6b1020030a4001ab, 0x62402b0a40010362, 0x25665400716040, 0x404010123621009, 0xf20300af6120260b, 0x200b110000d7b50, 0xb0100004810202, 0x2e10000aa2360091, 0x2520291703012262, 0x40339b5202ac6120, 0x9222300c5a5101f, 0x331200dce4101283, 0x1000b7500044104], fw [0x3a0104033530501, 0x3f650021860500d8, 0xa5103d0203026b63, 0x202f72400089a500, 0xa12420000710034, 0x760300e2a5002f32, 0x500301e100084714, 0x31150000e5f4000, 0x1b60402b8603005b, 0x10302ff3030313a1, 0x30058b5000756230, 0x17a10302e5501006, 0xc712000b71500236, 0x1000d61202dea02, 0xdc403009122004, 0x17403039610300c3, 0x1000431100001d74, 0x5810102656540, 0x3497410249504033, 0x6b40012e31302031, 0x26265402de731, 0x26061303ce10500, 0x7d71501757030014, 0x3210052713030ba5, 0x1001874101a27210, 0x188000030aa23034, 0x77530126a4000521, 0x20085b2101c4203], fw [0x31926302a9a3000, 0xc5b40006c10301c8, 0x6130000b40007430, 0x50265a4002961040, 0xd13040125604024, 0x9502001d710014e1, 0xf7404020d100, 0x327750015061000, 0x1f33003c9e300017, 0xa30007b7100000a5, 0x1004c202003f1000, 0x25ba4001b6321002, 0xfb500013220002f6, 0x301206320440230, 0x82b10006272401, 0x8c26100f56050017, 0x720002320500c562, 0x6210302e55030, 0x1ce22300eb403045, 0xd3030252f04023f4, 0x471f0301c6a51, 0x50206000061302, 0xa9b5002b222400c9, 0x1000127306001132, 0x3aab4000757050, 0x1f83210036a50004, 0xe43010d20301e9b, 0x40002710000e5402], fw [0x93320007d73000, 0x7d10402a6102033d, 0x62003a06510232a2, 0x10086b30007c1040, 0xd8620026d312007, 0xb103007a103042a7, 0x1300c2a210067206, 0x42220042a61403, 0x16b3000e210202dc, 0x231024c100002510, 0x2015361301c12500, 0x151614035cb51015, 0x61300ba101023b6, 0x14007920401c8605, 0x2dfb30007510400, 0xc120201dca5200d4, 0xa100186750007310, 0x4023961302163620, 0x483b4000be251046, 0x820301bc26003a4b, 0x3101b570300d9631, 0xda615023726000, 0x5f20600a9f40022f, 0xa4003b2102045d34, 0x157705001e2010, 0x19922301af26000f, 0x8714002510001e77, 0x32007ba41004ba10], fw [0x13ca50000d61300, 0x2bb0200a9e31032d, 0x240000d10200b171, 0x402ee652016b3310, 0xb10500c9102047, 0xf26002495010117b, 0x520086b50000a104, 0x1a8102000710500, 0xc230008910100c5, 0x61001b4f3000e824, 0x17133000f71000, 0xf0225008610100b, 0xbb50021260500851, 0x300001040388640, 0x16431301a110304, 0x3f100030b7230082, 0xb40024d63400f626, 0x482a4001c71000, 0x71a2101c2a5000f, 0x310003c865000821, 0x1032e2600179b40, 0xbe35001b500002, 0x3f50102f1b520249, 0x62300e7231015465, 0x2966340179b500, 0x3bb103008630202d, 0x62530080b3000801, 0x30075605007e103], fw [0x29a50010ab5000, 0xc37140165305014e, 0xa4001ae242001b10, 0x3016d1000131a400, 0x3c9f41012eb13002, 0xda420122721001b6, 0x5023a3030018104, 0x1710100ee65001, 0x24501002731000da, 0x6130068a50010421, 0x501d025001ad3300, 0x1510400ff23200d, 0x8a30004371200db2, 0x301046320040f31, 0x1036230160a5000, 0x2910002126040078, 0x30100f0221010b70, 0x30424604034da420, 0xf4612034ca41003, 0x93120013103031a1, 0x24a10001c0000, 0xde100003e72300, 0xfd225044f750008f, 0x10202b4b4002a664, 0x20158a210041b300, 0x239b12021ab40013, 0x1b4000b771303ce1, 0x1f56030014221], fw [0x29ef2003a061001, 0xcb22300271050055, 0xa3102e6240025d60, 0x50005212002f6020, 0x3ea5201f126100a, 0x1101002610400251, 0x50133b02015a251, 0x32fe40026d24000, 0x241020017b500159, 0x223043510001b860, 0x4033570400c3e120, 0x26f6340002602002, 0x3103015522300c97, 0x1500556040243362, 0x28ab40037630600, 0xdcf40047e205009d, 0x10102a6f010029b3, 0x3e62401d20000, 0x9c1020308b31035, 0x7a4200edb3100123, 0x2016b321007ba10, 0xea25300c3e4200, 0xc4b5000847120014, 0x2200122a50025533, 0x1024e61001576040, 0x3e7210415603017, 0xc100001d10400526, 0x1303d5623005b721], fw [0xafa300186b4004, 0xc10000a950401ec, 0x64003a4b41022ba5, 0x12560304462050, 0x2c934000d8b5000b, 0x1102003010400b01, 0x4026fa200002231, 0x2f10502c722101, 0x86a3001717400200, 0x323002e100002d10, 0x402fda50009a2060, 0x1d42630123605006, 0xb3030325b5103006, 0x30120634004fa20, 0x18e70400a910204, 0x47b50011f20403e7, 0x1030394500019861, 0x201ebb3000ff2530, 0xa810100a7103006, 0x2624003eb0100586, 0x1202f96030098100, 0x131a5001f626001, 0x4ca40002ba020213, 0xa020029105025870, 0x30367a53002d7210, 0x1335020482710001, 0x3721013c604004e3, 0x2301733250028105], fw [0x1317100225b4100, 0x4110300ebf0302e5, 0xb01013310000a5f2, 0x100c510200487040, 0xc41010113a3000a, 0x825001bea500188a, 0x5000ce100024f650, 0x3d104013c70400, 0x3b10200c31030249, 0xe2300c2103033da3, 0x1db102012e1000, 0x1b44030124f10003, 0xa102002fa5000a72, 0x501db703001b704, 0x1f262007610003, 0x8c3600036104020a, 0x31202e5102021ff0, 0x300a770400fc3210, 0x16b22102e5f4200d, 0xb30300e273403dd6, 0x41000a100031d651, 0x131a21001362402, 0x8d613016e25202e5, 0xe4300bb10200ba10, 0x20438f4000b77030, 0x2d932100c6a12014, 0x3623035a65100321, 0x401913230059702], fw [0x2a2612004f10404, 0x42610037523002ef, 0xb3200c4a50000430, 0xce104046c1000, 0x1f4a4001dcb12000, 0x4260017f220042ab, 0x50003f605000a101, 0x390a41010e30400, 0xe2724004b1050055, 0x10001b4e41004a10, 0x1030c3400080a400, 0xc9103011f223015, 0xa2100052720010a1, 0x22563401a1703, 0x481050198a5102, 0x52e31040a104000f, 0x33000b9206040661, 0x3023ff3201dfa500, 0x3c8250023fe3002f, 0x6303024950000441, 0x2025b63000f7714, 0x17ca400171b3001, 0xdca0200a5e410002, 0x65000f471400c4b4, 0x43105005bb210, 0x15171301b2a50036, 0x420601507120263b, 0x300263b500071725], fw [0x9d740024940001, 0x24f30005c104009c, 0x74101b2620023964, 0x5013433000dc1020, 0x2a5001ec603022, 0xeb500029a30005b1, 0x200162210017100, 0xa6b50015370400, 0x92230025cb400030, 0x25000da10300ec60, 0x30030b41010b7140, 0xd910101fe62000d, 0x810200591040252f, 0x21002db4300c3f14, 0xa2a5003b3a4100, 0x7820300e274001b5, 0x10000581050239b5, 0x2003a713007f3120, 0x20b000029e502007, 0x5b100104615023ff, 0x130252e040438e30, 0x144632005510502, 0xa6e0302a523000a7, 0x100000a310003f70, 0x30123604044e1050, 0x5210400d4103000, 0xd2510218604017f2, 0x1204151040232a30], fw [0x20b70303d660303, 0x61b510394f030124, 0xe3100a9740022f24, 0x24d62500691050, 0xe550403f0650026, 0xbb50004726200ee1, 0x402ff2240005312, 0xed103006810403, 0x16b210000340003a, 0x6140005262046910, 0x5019726202a96200, 0x205331003521301b, 0x86240117b0101592, 0x310094715015a632, 0x35aa510041b5004, 0x4ea3001552360086, 0x21202a9a4000e410, 0x400dc504026d3200, 0x1576030061104002, 0x320402f63400113b, 0x5000e21010308101, 0x158101028e10000, 0x90b4001c220403b2, 0x740048ab02022926, 0x100a2b4001feb400, 0x301e410394f0201a, 0x2a30022f25000f27, 0x300de1030007603], fw [0x2eca50007b10503, 0x94e43007a1050104, 0x1020356a50010310, 0x302fda2100022030, 0x1d3a4103dd610014, 0xd263025d63203786, 0x13025c6140316b40, 0x252f43025b10003, 0x5a6410150b500076, 0x10102b4740016e10, 0x7510200493210, 0xba750021c220025, 0x6632000d65300711, 0x501267140146223, 0x300a50030865100, 0xb613004532300c5, 0xb51000a6520002a3, 0x10198b5100076230, 0x3f5a50023fe13030, 0x1f1000d772300026, 0x510024b300071602, 0x137321008910000, 0xf810400f710300d9, 0x230007aa400000b5, 0xe33000f41030, 0x26fb5000f310201c, 0x773200eda4102116, 0x4014623000da215], fw [0x46a10000dcf0101, 0xdc31300382630266, 0x240001d652002136, 0xb771200e5e300, 0x46ee300190614010, 0xb10301762020069a, 0x5100137240082102, 0xda1010117b3103, 0xdf60401eba4000ed, 0x72103945020015a3, 0x1012e71300186530, 0x3ceb40010a101003, 0x2100001f35000a8b, 0x4000176230043a50, 0x3a530300bd20301, 0xb810001c031401f4, 0xb400262623002fa2, 0x1002410000b06230, 0x1565101c1a40008, 0x1020103b4000986, 0x4025bb5000b4100, 0x40563001bf33600, 0xe0221007e1010082, 0xa500000b30000532, 0x1bd336007c1010, 0x1f25200bd303032, 0x321024910001476, 0x200e5f320101b02], fw [0x311100019db2102, 0x3fe10022c30301c7, 0x231017f226011b22, 0x1006e26300901040, 0x266520167a50002, 0xd2420230620008f1, 0x3000d1010013625, 0x1c06240117b5100, 0xf560400f8704003b, 0xa50017d61203b5e3, 0x114330003ca500, 0x417f03029e400015, 0xe323002365103882, 0x400256b500173240, 0xa2b50022510100, 0xbaa3203351000023, 0xa050197220026f61, 0x5004fb5001171020, 0x1c7a51000260403c, 0x9a310018a4002966, 0x50003e20200d8b51, 0x6a603033570500, 0x2072103f0250022a, 0x2410113102003ca4, 0x441b3000f7f140, 0x3c5a420020624008, 0x7102008610500851, 0x500572210012201], fw [0x252e42012450301, 0x8e603004a7040040, 0xe200431605028a61, 0x201b5b5000021050, 0x151b500019303023, 0x910200c9a43016c7, 0x210098102010f712, 0x7c703000010502, 0x9ef310030652006a, 0xa5002fdb51026e26, 0x349e3101df6030, 0x1251030058320002, 0xd65103c465200697, 0x1401ba32102a6f03, 0xdc740014c72401, 0x241020419b40009d, 0x710029222100c710, 0x12061001231040, 0x9c7210106703027, 0xd2410144610002b6, 0x53013172000c4a51, 0x12010401a262403, 0x9836001193320094, 0x105001db32002062, 0x190a32023ff430, 0x3bb500147100012, 0x3704018ea5000edb, 0x5100b0b100104613], fw [0x28db30003d65200, 0x3c620003b6510029, 0x10100a510301ef32, 0x6012f10401beb320, 0x29ef2300a3102002, 0x9b500123205024c7, 0x400271010237221, 0x2c460401b440200, 0x47202012e104002b, 0xb4300a210500cc33, 0xa11040471e030, 0x1972210405f4003d, 0xd251012d104031f2, 0x3011e205002f704, 0x1c4304003665200, 0xda1002d4323012d, 0x712009ca5001c870, 0x50081240012c2210, 0x117a210186710000, 0xd10503d826300ce6, 0x2008f7050023604, 0xb101009470201, 0x5873503137030114, 0x32003b3a40000a10, 0x5027626000812630, 0x1c260400c6612000, 0x71020366a5000326, 0x52004040202dfb40], fw [0x2fa10002dfb5002, 0x637210007601004d, 0x634047d71000e833, 0x200c522001b02040, 0x249f40016e714038, 0x8b5000b7104004a6, 0x3401c6a520020102, 0xb41050405e2000, 0x82a30045260500ae, 0xb4002a6100004863, 0x200b310400b01020, 0x1a0704001d105013, 0xc60202f9a0300327, 0x20020a3130262b40, 0x469a0400af10101, 0xa210003c0303001b, 0x101012e603018326, 0x1008ca5001822130, 0x4363200ae102018, 0x1252040ab2101863, 0x40017d6040018105, 0x17102004165400, 0x4064201c2b420049, 0x3600040f21007d72, 0x50180b0200a81040, 0x15105003c725013, 0x3103003eb51003e6, 0x5301311030281260], fw [0x19825100c610400, 0xc510500c2b500034, 0x32000c41040000a4, 0x7aa21004f6200, 0x1eb34001af22102e, 0x650002810100c21, 0x50017b200055a21, 0x9cb40020532501, 0x7173000261050079, 0x223001031301b225, 0x12310000992630, 0x9121301fe610010, 0x11000101b4000556, 0x31005a3500024103, 0x41565002dfa5002, 0x4fa4003cd7230052, 0x65202ccf0403b364, 0x18c22302b0b400, 0xc03400027b50002, 0x31050144102021b1, 0xf272101e8263, 0x25d704008133002, 0x5e342003eb41004f, 0x6530329703000260, 0x3004360401797210, 0xe5e21013f101044, 0xbe30004310000bb1, 0x4002f2500040f42], fw [0x32735002ec63000, 0xeea31006265300ce, 0x102005bb3001b461, 0x3210501c27040, 0x34aa50004a705002, 0xa32101b2b500227a, 0x1502036320068a30, 0x61653015a10201, 0x46140277a050030, 0x10501c0a5201e072, 0x190610030e1000, 0x1f6263003e602015, 0x8104046df40015bb, 0x40002e105002d105, 0x85101040ca4000, 0xa5e2100e4a31044e, 0x72001dca53023fe4, 0x5bb4000827400, 0x221a03027e61000e, 0xe612005c65200113, 0x21031a7040122b50, 0x29ee2300c710500, 0x770502a6500005b, 0x6530153104002b10, 0x501511030329b500, 0x15010202ff323023, 0x822101dcb130000b, 0x100388a300058a41], fw [0x41105004010400, 0x210401592050307, 0x32302a3203025240, 0x30394e02003f1020, 0x61b1000d9103009, 0xa2102d4303003e1, 0x503ba2240000103, 0x3d105003c10202, 0x7ea10003b105016d, 0x6040411263043a35, 0x407603006a6530, 0xaeb21033fb5002d, 0xf740004fa4001c06, 0x230124730040c650, 0x1cc603012f70400, 0xa4331019f32301c0, 0x10100361050069b1, 0x419b50021b3240, 0x696230018a41014, 0x461302bdb5001963, 0x3012073002ef650, 0x351100007ea5001, 0xc7a5301507040058, 0xb310249f21005a32, 0xd410501ebb410, 0x2b3120062a13006, 0xe2530032a5002216, 0x1200a5e4201dcb02], fw [0xf1104005210500, 0x473030203b5200ee, 0x1050094a40029ef4, 0x3004f105007d7310, 0x806130252e4100c, 0x8263021726300b7b, 0x5001d5100004ba50, 0x7d634004d10300, 0x1310400b7b4003f9, 0x100005bb200394e4, 0x1004a103021b6340, 0x29e50003a021000e, 0x5104005210100e41, 0x200c625002b4b50, 0x48103005020303, 0x94103032562003b6, 0xb50026fb20007172, 0x40262b3000812530, 0x15b10001e9b21034, 0x5100024db0404556, 0x30449303000b104, 0x1c7634007365400, 0xf33100b12120117, 0xa02016e103004310, 0x30087704040c2500, 0x16c10300de104018, 0xd723003421200071, 0x401c710103cbb30], fw [0x24105010410301, 0x310200b03030107, 0xb30008f6120396b3, 0x8c732000d7130, 0x12d10203cdb52006, 0xa6040101101008c6, 0x3101e71000024a20, 0xb7a50032910000, 0x9135000ad2630062, 0x102005c105007eb5, 0xd52210059b400, 0x39464301bc24000b, 0x23210043b50005b1, 0x50202b500263b31, 0x20105046410000, 0xfd33001a27150059, 0x105001922300e5f3, 0x1003cb20017a1040, 0xf8103001d103018, 0x6a2100856230084b, 0x50008465302a9220, 0xf310102e5f0100, 0xdb5102cdb0201dc, 0x10000cd223017da5, 0x5510301c7b310, 0x46ef0103ca254001, 0x810200c3f0200826, 0x51001710400f2101], fw [0x2b926302b226000, 0x2f104006c10101d2, 0xa020190104006a10, 0x5000120102887100, 0x24f250002e103001, 0x7a50002d10303f26, 0x5100a0350018d101, 0xc026200a3b4004, 0xd25003dfa500368, 0x100015010001e622, 0x1010b10202e02500, 0x69102002b10401e, 0xbb4000e5e32003eb, 0x2100947140068105, 0x2ec631010a10401, 0x3f603007ea300094, 0x6120095321005a31, 0x2002910301782210, 0x1071050099223002, 0x8104006210500f3a, 0x4000271030218603, 0x80b400084b4003, 0x503600040e3100a8, 0xb5002c4603000933, 0x201a433103042030, 0x12820400b526203b, 0x365002ae26300611, 0x501633300186103], fw [0x1abb500175b0201, 0xdb7120070323007b, 0xa5002ef2500202b3, 0x7d10300582120, 0x203634025e335003, 0xa10403f225301507, 0x15019d10100a3651, 0x33610002c522301, 0x3c612002bb120394, 0xf040240263038bb2, 0x100a165100306500, 0x1c6b5103ab203029, 0xee3000e460500c5a, 0x4100d22210289703, 0x256a40016cb2101, 0x9871400761050494, 0xe0200a4360007310, 0x5002da4000711020, 0x2a9b400198102014, 0x461400e1212044a2, 0x301042100032101, 0xdf23201f623501, 0x17105003db30009d, 0x65100d46100107a5, 0x9c65200c5a310, 0x33f100015a730026, 0x26240231221026f7, 0x100023a040030101], fw [0x4a1050494e4003, 0x4665000422120058, 0xb40021ba53004810, 0x100b1a1200871050, 0x6032101a8103035, 0x6650030863201c7b, 0x200851020036650, 0x15a614005861000, 0xb165200841050044, 0x10502b41000089b5, 0x153604000e2120, 0x12eb21005ba30035, 0x6b50009db310336b, 0x5100431040273a30, 0x32f50000af65203, 0xb3240031ab5000ff, 0x24000da720007ea4, 0x8210500d96500, 0x1a210402df340000, 0xd61401a110400401, 0x3000d72001ea250, 0x45c7500018a3100, 0x3f105012061401f6, 0x232030062000aea5, 0x18b204003e1040, 0xa86510080101038, 0x100003d10302452, 0x23003c1040120103], fw [0x45220500c665300, 0x5810301b410100cd, 0x263006ca20021b63, 0x1042fb12029ef400, 0x1b97400232b5001e, 0x771204582600221a, 0x130094703012e624, 0x12f10502e5f0301, 0xf624001b21030131, 0xa300036640021b10, 0x2009010500551040, 0x23271001c0714021, 0x723103c8b5001d57, 0x240081231008f101, 0x1d3b51005210303, 0x486500405e300217, 0x2040225a5100c822, 0x30007704046df030, 0x12d10503be605008, 0xc10302fd100004f1, 0x10356a3000b0613, 0x10d223026e33201, 0xc26201dcb52004d, 0x10101ac10201ab10, 0x3000075200de1010, 0x4b1010040f4100c, 0x624000ba6320103b, 0x210059b0201e9723], fw [0x1be10401d570401, 0x44103022761500fb, 0x32101ec72301e7b5, 0x2006210401bd2500, 0x9c3400388610009, 0x533000ce6340130f, 0x3101c3303009d105, 0x45210001e771400, 0x9c10500a11020061, 0x10200486040388a4, 0x9810500d53210, 0x2a2630016da50048, 0x2a300059a40029db, 0x5000c9643029e100, 0x483b30044eb3000, 0xd52610085a40044b, 0x50304103030135b4, 0x33da50023f4030, 0x46f60401b450401b, 0x8103005c10301c7b, 0x101e7a020091330, 0x5b104025f10000, 0xc7613011a26300d9, 0xa5003b6a50016e62, 0x40483b50043fb500, 0x2a9a20005910300b, 0x1b42028da4001dc7, 0x13009410103f6100], fw [0x153603010461001, 0x54104029c26000d9, 0xa2101c810201c710, 0x40061a4101531050, 0x1dc73200a8105025, 0x2402006c10401501, 0x501b4f320044704, 0x19072000f560300, 0x5264101d3b3100e1, 0x3500366b40006a10, 0x4006cb10003ea310, 0x1c610300d765100a, 0x5104031f26000a31, 0x502a263103f2103, 0xe230001032001, 0xcd305029533501fc, 0x100021110003be60, 0x302a9a5000a21020, 0x1c210300a1105006, 0x9104001db4100e5f, 0x1003087040148b40, 0x24ea50012da5001, 0xf1330020ba420148, 0x102044b502013561, 0x2014710300681010, 0xa4100d4721033, 0x3621015a71003ceb, 0x50040ab3000d4623], fw [0xec651024023500, 0x7d10503f061400eb, 0x642019f33003b5e4, 0x1d3b41007b1010, 0xe5e4001d5103013, 0xe43046d50300ba1, 0x3004b7120344621, 0x3f0604032f10000, 0xd4a4000de621016c, 0xb50002e752022f23, 0x40b010086b400, 0xd12040099204013, 0x6220027d221027c3, 0x2101d310200d9202, 0x1624000e463400, 0xb4102023b1000283, 0x262046460400eca4, 0x2e550002953020, 0x15a10301d010201d, 0x832100c3e0301981, 0x8661002cc100, 0x3ba2100b110502, 0x391000107a300075, 0x105046de42007310, 0x3001b10000711030, 0xa2a4000af105013, 0xe32029da3002f11, 0xae10500de653], fw [0x8302012671200, 0xebf42013cb320015, 0x10000871040027a4, 0x100c610500f87150, 0x1d3a510315321008, 0x6103046d50100032, 0x2000f5712041db50, 0x31e350008410402, 0x27a10024d10103b3, 0x25000f8614022f62, 0x2942630249e020, 0x24a6130023605018, 0x662100f56130073a, 0x200f365200b8321, 0x12d703026272002, 0x45236046d500003b, 0x10000c5b5001e7b4, 0x203de603024a1020, 0x2491010377b40037, 0x81000147a5001dc1, 0x4011e20301db103, 0x1da10303f265303, 0xdcb4001266120162, 0x1040117a31019861, 0x40052a1000ac3230, 0x8010401c420600e, 0xe63402faa500482b, 0x3000ed653000d610], fw [0xd4102001922001, 0x24e10008f602038b, 0xb400390f10007421, 0x252e03020b6120, 0xdea500107623000, 0xb714014a22000f7e, 0x1200ce10300f4b40, 0x90102005c10000, 0x41302024eb40030e, 0xa500090b30008f10, 0x401ed10301036530, 0x173340017110402c, 0xcf01014362401e2a, 0x3000c91040027a40, 0x277a04010d21300, 0x27b41004da50008c, 0x10402a76040232b3, 0x10c25201d37100, 0x58a5101e710300f, 0xd22000e5e2000f02, 0x200117a410010212, 0x1e62060438f1003, 0x7770300d9604010f, 0x704024eb50020bb0, 0x2016c10201d12060, 0x72010227613005, 0xba3100891020396a, 0x40012025101e0103], fw [0x3ea02018610400, 0x90100013932101a4, 0x321002072500df35, 0xe210500323500, 0x26f102015860401d, 0xca3203b662001fe1, 0x104311050059752, 0xde1050103a5001, 0xfc102009d1030121, 0x26102b362402e410, 0x9c103005e3400, 0x3686250218621017, 0xd10003b6a3000981, 0x3007570401ff320, 0x33210018a5000, 0xd710500a865002ac, 0xa0300373500106a4, 0x2201023b6240, 0x10f65302c4a50042, 0xa10302c033101f41, 0x3034e260012e252, 0x11a22301b4f4000, 0xf7f120268b400452, 0xa050179104039675, 0x1c320301e7a520, 0x148a50010b653002, 0x46050030a4300c2a, 0x4002ba3310094103], fw [0xb1104009323001, 0xd0a5000f810101f8, 0x2600453604038061, 0x50190102000ab400, 0xf510102cc500003, 0xcb1003cbb4000af1, 0x30357e020068752, 0x85b5001b733000, 0xf31050084a3001db, 0xb12015310000ae10, 0x100f21020017b300, 0xa910300f1105039, 0x4e04042a65300a81, 0x201b4e2101be100, 0xa710400ee10303, 0x8c350008e302001e, 0x20400ed105043610, 0x300ec10500cb3400, 0x1c6740000932002c, 0xcf0200eb10400a61, 0x300a510100a9f43, 0xa31030043a5100, 0x3d100016422000df, 0x321021b724033db3, 0x9cb3000a21030, 0xa1103002e703049, 0x4e0300bf301037b2, 0x600e41030203104], fw [0x158705014d20300, 0x3c220005d223029e, 0xf300130f10003fa1, 0x300a9f100438e100, 0x59a410044725007, 0x17210103105003ca, 0x53004db50003c703, 0xba6140086a5102, 0x1ff400498a030218, 0x103022fa30005a21, 0x20084b020144b510, 0x284236023b71500d, 0x960200ba10401363, 0x200263b210198105, 0x1772600036b3003, 0x810000761020239, 0x7150078221008572, 0x101f222100b71030, 0x18da5001d3740016, 0xa232025ca40032ff, 0x40043fb40033c100, 0x41032300b410102, 0xe0a40044e3500103, 0xa400436b02037210, 0x1c260300052230, 0x144a5101e2b50021, 0x110300de640029e4, 0x3019422100b3102], fw [0x6ca500186b4100, 0x2ba1201d3a52036c, 0x30302e660300c910, 0x5009cb500090a500, 0xba7150052b51000, 0xb615010f1050130f, 0x41003c724000e202, 0x3cbb50000010202, 0x2110404316040021, 0x320013c654013361, 0x2004fb30026fa500, 0x12f1000164262013, 0xb652021f101026e2, 0x5000c71020293204, 0xb610010b10503, 0xf97040120101024d, 0x7350294235000762, 0x10135653015aa510, 0xa164200ce70403c, 0x9f01010a10501586, 0x5009233000c5103, 0x40ca31037f26002, 0x1f5000135a500249, 0xb02002d65201f4a5, 0x1007b602022e7210, 0x4232000c3104001, 0x3102007b71202d42, 0x300842120106105], fw [0xd810300d710400, 0x4e223017db500124, 0xf31028da50014cb4, 0xdcf43028ab300, 0x4bb10021fe40017, 0x1100012e10200a3a, 0x3000a810000dd221, 0x6ab500094a5001, 0xb410402a910103dc, 0x10000f4a50016ea5, 0x2022eb30022e1030, 0xfe330009da4102c, 0xdb50006cb50025cb, 0x5003d820303c8100, 0x22b101015bb5004, 0x12b3001486510147, 0x6520464605006aa0, 0x200d4104008f6050, 0x53220045ae3102f, 0x8336018db400029b, 0x4001c7b210144652, 0xea210016ca4100, 0xce1010230b10041d, 0xb400087753016b32, 0x212200348a400, 0x16d650029e102000, 0xb5101ac10100077, 0x300c9625002f703], fw [0x417e03006a71403, 0xee62300e510200e4, 0x105021fe430186b3, 0x24100222210, 0xe2104015b65202c, 0xc4030218a2100a9f, 0x42023b104014cb30, 0x5e24001ef32000, 0xa8a5000e5f420227, 0x2150368704021ff2, 0x3015360500a3a210, 0x15862401e7a53005, 0xd3300335b0401003, 0x31022620602a2650, 0x74306040561003, 0x3335005d22001b8, 0x10503d660500fd32, 0x1010471401ae2210, 0x41560400dc103005, 0x225100513320062b, 0x52022420602b3a52, 0x11a324015465102, 0x74720022771401ca, 0x220006262103c8b4, 0x100da10400502230, 0xb07040068100005, 0xd32301906150264e, 0x10029d7100090751], fw [0x24705007162100, 0xc571001fa100035f, 0xb30008d320000da5, 0x103ab26300f71040, 0x622520148a30003, 0xa10102be71000f51, 0x400f4104023b725, 0x24b31004050300, 0xf31030130104008d, 0x2120158621024d10, 0x4008c34001a26250, 0x16665300b0723007, 0x572500f2104006ca, 0x5200f110303d6604, 0x3b662401c210100, 0x87a2100447030249, 0x103035230303cdb5, 0xee10202c47030, 0x14eb41024810100e, 0xd10400ec102000e2, 0x3103cb740000c223, 0xeb10302e4b5001, 0xef340006730201be, 0x1010098751025610, 0xe30201c86040, 0xf8604024d30401b, 0x4f31006322000052, 0x6401e06120471e04], fw [0x21261003d35000, 0x71723033d6240106, 0x1010225b510327b3, 0x22fa500405f300, 0x13f105020d61200b, 0x375103a626000b46, 0x5003b650025c103, 0x2a2100025b10100, 0x1f25101031010252, 0x504007ab500030a5, 0x1f5621019d2500, 0x2d7e20004050200a, 0xe75300c4a41006c7, 0x1401d432100d9630, 0x25610101e7b0201, 0x3c10501abb400177, 0x250010f703006c61, 0x41710003b51000, 0x1676120017b1001b, 0x4e32025f60502eca, 0x3102271010189262, 0xbe212022bb4000, 0xb7a40031d6100044, 0x7240071302016d65, 0x4013510503807040, 0x1c20302ecb41044, 0xe75001c810501c71, 0x3007c60201d3720], fw [0x41db30021f40400, 0xe932103cdb300180, 0x65101561050388b4, 0x252f32003eb520, 0xc4750025a226015, 0x4105008f10000876, 0x40002621014eb50, 0x225750028873001, 0xe21010133e12008d, 0x31200ec703011310, 0x303aa000007f2120, 0x23b10201e0104016, 0x6102003a71002681, 0x3010f10402fda51, 0x3b2b300126a5001, 0xc765002f42030212, 0x71202d7e30010b10, 0x400a21000249f020, 0x2631020148105000, 0x2a0301b023103aab, 0x5002cce030071100, 0x147105001122003, 0x27b40009e22101f5, 0xa40002d642003e10, 0x22eb2100392120, 0xd4b500175613017, 0x46530087b5001441, 0x50117b410107101], fw [0x1862100deb5002, 0x4d60500581000125, 0x10402cce0401f510, 0x4016610500f4a300, 0x1fea50006a71301f, 0x410503786040002b, 0x2400b7a410037264, 0x44410003f9b5003, 0xb5e42002eb500348, 0x25002a972401d010, 0x16210500231000, 0xd10400e5f41007, 0xeb30046c60503b60, 0xa1030098723, 0x141221009421000, 0xc5a4000932120396, 0x3500068b30000210, 0x304896050032a400, 0x5e30301e0b4000a, 0x8a430030243009e3, 0x102663030089732, 0xd9a31000010101, 0x5b105018665301ed, 0x1040043b3101bd35, 0xdcf4203de6130, 0x11d25002e410301e, 0xc1040130e200036b, 0x400158102026f104], fw [0x2010101ba26204, 0x5c35000af7130131, 0xb30000a643004720, 0x4017110500092410, 0x42a704006962002d, 0xeb02004526302031, 0x303f0a50036d100, 0x29625000ae72102, 0x210403df10003f2, 0x10002f1b210198a3, 0x20043251001b1050, 0x22ea4001fe104000, 0x64102f020500757, 0x240107b20028a103, 0x44bf40016d10500, 0x171050050204001d, 0x610028b23101fc10, 0x100a372303373500, 0x2712260015103016, 0xca40029030302d63, 0x5000ebe02044d705, 0x186a4000c3e0201, 0xfa1050405e100144, 0x714025f604009471, 0x302ef10300373100, 0x285206021fe31012, 0x6104018da2100912, 0x6201b32630013105], fw [0x1b63500e326002, 0x9d101013d1010029, 0x104003fa03005625, 0x3001761500716250, 0x13c102008760300f, 0x17520130f4002111, 0x200c5b210096321, 0x27104013b10304, 0x82a50027e7300015, 0x6430071703001860, 0x200ebe4000251040, 0x1791050098603002, 0x41010020b0500766, 0x520405e400135101, 0x3da40010772000, 0x1934001751010013, 0x6350023104010e30, 0x30174105024f7410, 0x2a2604006a100014, 0xca300006201001f2, 0x2001a0634007c100, 0x1bc26302e5e0302, 0x9610101b4e3001f4, 0xb5002a971403cb34, 0x29b26001301020, 0x922101f732103d, 0xe605015d303019d6, 0x5100a2a30000d624], fw [0x1f5b41014c10400, 0xe5f3001fd2600032, 0x103002363403be60, 0x4010175202efa300, 0x71704002bb0400a, 0xa20402a91030372a, 0x5101aa6030388a50, 0xd8b40014810303, 0xd22401471040030, 0x1030229206038463, 0x20186105002f1020, 0x80612005e24201f, 0x8262008770302ec1, 0x2e1040104101, 0x3ba040027b2103, 0xe102007c621045a, 0xe1001f5250018010, 0x50041704038c3400, 0x1ac704004170202a, 0x21020218102009f2, 0x5000276100071101, 0xdaa10013f10300, 0xaa300463605000f, 0x230003663000f570, 0x4017cb50025c7520, 0x2b10101ac65200d, 0x8a4002ea203044ea, 0x4000592410327720], fw [0xf34001eca5004, 0x52604006a70302e5, 0xf40025ba31003f10, 0x100eea510444b500, 0x3e102006d23203e, 0xa705015b103022a2, 0x2100e4602003d101, 0x3c105006a21200, 0x3b10402ad304033d, 0x721018d34001b562, 0x30080a50004a7020, 0x133f40003a10502b, 0x932300446040027b, 0x2002b01030157104, 0xc126201dd26301, 0x26a30024e6200156, 0x1020252e21022110, 0x3022010500be2610, 0x2a96140029654012, 0x2723015410200e4a, 0x2100361030252a01, 0x89635006726100, 0x276540153102030c, 0x3030066350002664, 0x3004d70401501040, 0x25654044bf20000, 0xd7100258623014e1, 0x401077100024620], fw [0x3b6b30001932300, 0xec1000044b0501a0, 0x1030036643004d10, 0x200eda4000373210, 0x2c32060230104022, 0xf1040274613004b1, 0x4013d6030041b02, 0x19d105032f62300, 0x4a102012d70202b8, 0xa2100cf202004110, 0x426320027e7100, 0x1ae26000a3720006, 0xab51004f610013f6, 0x40009010100d7a23, 0x23c220004810403, 0x4a100009461500a5, 0x5010032643004bb5, 0x3b5403013d7030, 0x10f603004d71400c, 0x6650005d23000722, 0x62004b7130044101, 0x2d63300264f2004, 0x2a10000431010195, 0x230003aa3001be65, 0x40030643015f1040, 0x38230002f65202b, 0x41030041101002e6, 0x4006e252002c221], fw [0x344103004a61201, 0xd96530036b5002a9, 0x6100061620004865, 0x4007033003c9e010, 0x263101ac10500d, 0xa610021fe2300807, 0x20004462000ed610, 0x33f102019330302, 0xdc23002ae22100ec, 0xa43005910102cc10, 0x1004aa3000436510, 0x17110200f3713013, 0x1b500082b200179b, 0x3000581040041630, 0x179b2100ca31200, 0x82a4003172610106, 0xa4203b5e410080a3, 0x18532104081000, 0x17a7040084302005, 0x5102003d64100716, 0x1003b6240081254, 0xd714016c10403, 0xb5f4000327500029, 0xa4000af712003a62, 0x50311e0300dea400, 0x311e400494f40004, 0xf10204087050027a, 0x500264f300147630], fw [0xce6040030b4002, 0x4eb30041da500058, 0x654017d10402ca23, 0x600b223201163210, 0x26a40006810301b, 0x2603021632002df1, 0x302d75040252104, 0x207263041d61000, 0x922520265a500055, 0x652017c10400ea26, 0x3004ba4000e5f200, 0x76a240040f20003, 0x2b400062101017a1, 0x503cdb40024e105, 0x107a4003b730302, 0xa2b500017310009a, 0x20302e6a02017910, 0x3004f64200e21000, 0xce2300327b5000c, 0x24100b72400113b, 0x40021fe42033d610, 0x5722003fc26000, 0x6022002fd731004d, 0x65201751040396b4, 0x17410404033030, 0x2cc502004b65402d, 0xd332008b22103967, 0x400027a3000e2b50], fw [0x93400252f3100, 0x7f220006ca300076, 0x104007b71300c6a5, 0x7510100ff2630, 0x15920301fd240007, 0x3101039c25000711, 0x40277205010fb50, 0x1236030336a4001, 0xbe105002b712030d, 0x624000ab21015370, 0x5024964000206140, 0x7c60302ccf4301a, 0x532101f825201441, 0x1040ca500099221, 0x9725200bd20401, 0x67a20004050402e6, 0x103025b10501f524, 0xee630006a1020, 0x265b30009522301e, 0xd653002220102591, 0x400756040062b04, 0x182304022160402, 0xd7f3000f871201eb, 0x65303aaa5000cd20, 0x4018010300102200, 0x33db400059641026, 0x704013d604017a6, 0x30151712024ea40], fw [0x86104008510400, 0x7db050040e010040, 0x400004ba3002b120, 0x6018db3001aa7040, 0xd4620046c205005, 0xe20301d0650007ba, 0x3200ebe030198104, 0x82104002b61300, 0xba61001fe651006a, 0x6120001361029db4, 0xa824301fc6320, 0x10f6040080105029, 0xda210474e0200423, 0x120075b05004c302, 0x2f11010073b0300, 0x7e104024c703031a, 0x731007d101002370, 0x40160a510075a430, 0x417f02007c105000, 0xab2000b920402681, 0x20068643007b104, 0x7a1040167a3000, 0x4c240002461402d7, 0xf320030b51019da4, 0x2e1a1002dc2360, 0x106a5002ec102006, 0xcb30007bb50044be, 0x40010fa0200c5a30], fw [0x1feb21021261301, 0xa0b50004b6100162, 0x7500090103008062, 0x500eb50200d4a300, 0x1e271002fd62101f, 0x41010028102007e6, 0x14008f1050296a30, 0x1b4e20007c61500, 0x4ba51030010303b2, 0x3400260100007b65, 0x40014340007a6540, 0x69613047620600a, 0xfb51013ca3101d91, 0x501a01020086a12, 0x8cb4001ebb5001, 0x8635000687120221, 0x6050264f10021526, 0x3048822000e41000, 0x268b50023275000d, 0x4b300122220019d1, 0x3007eb4002fd104, 0x75620022170501, 0x2fb5000b7241001d, 0xa51007165400ecb4, 0x2f62300c66400, 0xeb5030018b40001, 0x13600000b41011c2, 0x2002741040250263], fw [0x151b4000cd26400, 0xce705027e6200198, 0x651009810401b4f4, 0x20260b120264e430, 0x8d220044bf3001e, 0xd105004461400eb1, 0x1ec10501eb105, 0x3b9603002ba5200, 0xc8224031110100f4, 0xb20024fa50004161, 0x4008762101282210, 0x471f0400fd23102f, 0xb2210249f0300866, 0x54021f4010350350, 0xf7e0201ac10400, 0x8565404622030151, 0xa400147a31003e62, 0x301e210502f72320, 0x28a10501a9603003, 0xd6120264e3200941, 0x4038010200c6241, 0xac20302a9b2100, 0xb460400c26030063, 0x3400082624004db3, 0x1007ba400311f400, 0x36a4001aa10501a, 0x910301a8101011f2, 0x630468a030277604], fw [0x415a50029d10500, 0xb060400a31040186, 0xa500265a30014872, 0x300a5f4200f57030, 0x232a50009465401f, 0x510500a210401bd3, 0x2301ce21000d5264, 0xee60401dd20400, 0x24b21018423002b0, 0x100049450002d532, 0x1021f64102e07430, 0x18db5002df741013, 0xda53015ba41031a1, 0x4046c604001e303, 0x50303000f31004, 0x69a50008e221000c, 0x310006d231031d21, 0x9064300716030, 0xf86130246262008, 0xf6350040f0100492, 0x20038862301b4102, 0x17175103f5a3003, 0xed32103115020204, 0x1000135a42013570, 0x3007d624008e2410, 0x156500045221046, 0x3604020310103161, 0x303841000236a50], fw [0x58a3100ad33100, 0xc6b50004bb30003d, 0x750013622101d060, 0x400d12210311e430, 0x9c10000f2605036, 0x1b100394e0300cb3, 0x30003c623023d262, 0xb410400bbb4001, 0xac61001577040055, 0xa4100e2340049860, 0x3000061000b11010, 0xb0101032f103017, 0xa604007ba3003726, 0x1300df2530351714, 0x7aa50004050101, 0xbe1020098624000c, 0x3330043b30008010, 0x21ff4103687030, 0x27e251025426301f, 0xe10500ae104045af, 0x10003cb5002cce31, 0x372b51012c32003, 0x3530401292210094, 0xb50033f72101fc10, 0x300a8103002e6020, 0x17c70300a7101029, 0xa203017975101fa1, 0x200a610400a5102], fw [0xeea50004636001, 0xe32300af6140389, 0x60302fa7120085b4, 0x1f32100a95010, 0x33a30400c410300a, 0xe62401c2a0401036, 0x3013c10001d2101, 0x14d223025d10000, 0xc31010212101003b, 0x704007b61000f870, 0x500c210403282320, 0xa86430173320041, 0x7f0400a7651033d1, 0x103a0a1002b0105, 0x293263009e25000, 0xa6654001860300a5, 0x6320111221007ba5, 0x100a362401462630, 0x3f5a4000ee251010, 0x4602046f10002a2a, 0x50033360300b1b04, 0x1c810300e420203, 0x202260016302044b, 0xe2000a265402ed20, 0x6006261301601000, 0x32f50201d732100b, 0xb10301c510202cb3, 0x3005523001fd341], fw [0x1e2103025ba5000, 0xc265400c9b050263, 0xb400017624006910, 0x1007d61400bba300, 0x7432102a520200a, 0x9f20010624200ce1, 0x5024e62303dfa51, 0x3b2b40029170402, 0xa12630482720017d, 0xa1301ad2300441b4, 0x2bd10401867400, 0x2396400179100044, 0xfb3000bb64302ac6, 0x200c91010075614, 0x122625022920500, 0xd9a0200de2400073, 0x614022eb40015425, 0x1da104029da500, 0x382310130502004, 0x4b2100c3b0400b76, 0x4101f1320022d230, 0xf2b210494f0200, 0xb46540027b310171, 0x350000b614032630, 0x30041b3100b36430, 0xb062001a7330025, 0x253033023600076, 0x24024db0502b4105], fw [0x396720035610201, 0xaa60402636520388, 0x71400c5a20031140, 0x4013162102606540, 0x148721044ea50018, 0xda42003234000137, 0x25044d10000de102, 0x37b221038132101, 0x162520175a520034, 0x3300174a02008235, 0xa9e1000da1020, 0xd9102035110200d, 0xeb41007170501a86, 0x5003d7200396340, 0xc2a5000d810400, 0x8461302cc1020020, 0x625025b63100ee10, 0x1ec10301eb1010, 0xaa2030259653027, 0xd2600232b40046ca, 0x501e910402ccf03, 0x10d21501ef31202, 0x4ea3000a5504008e, 0x240007a60302b862, 0x100c664100c35020, 0xc46430006221011, 0xa330021f10401b4f, 0x410186a420130501], fw [0x157, 0x7030104a15048960, 0x400e2b2400213120, 0x12260017a605008, 0x46120133e0201fa1, 0x10040f32035f103, 0x180a42012126400, 0x40e30026a65200eb, 0x101018810002ccf4, 0x10256b2100446030, 0xebf4101ba260008, 0x6a31007bb3001f51, 0x1021a703007d102, 0xebe42007b61201, 0x2fa50006c61202b2, 0x26100dca2100e410, 0x101c771400b46030, 0x11a22500c2b4000d, 0xaa3000ce62500e21, 0x300d8b1002d7104]]
def PTl7 : List ℕ := [fw [0x7f43001b74000, 0x15a300007e410010, 0xf310012102000b50, 0x2000ff23001de500, 0x10f10000be43000, 0xd50000025000015a, 0x200005500001db30, 0xcf30000140300, 0x36230000f500006, 0x6430000e40000ef1, 0xab21000ee100, 0x4b21001, 0x2605000f7030022f, 0x500045040005654, 0x3502000df2500, 0x61030006f53000f, 0xb5000254000006e5, 0x10018f20001aa500, 0x24f030006721000, 0xa50300126230011f, 0x400095030004502, 0x24e13000250400, 0xf1010023e420005, 0x1040010e10000a50, 0x40005f040018f400, 0x1ef500003505000, 0xf4000005e020019f, 0x20015f100001502], fw [0x85050014a4000, 0xa6510010f43000e, 0x502000cf20000ff5, 0x20014f4000054050, 0x11a21000ee43000, 0xae5000096420004e, 0x430001f400000e42, 0x114000003e2300, 0x2e4000075040002, 0xf32001bb40000a10, 0x10015b21000af210, 0x13e030000e54000, 0x403000ae2300086, 0x420009102000d501, 0x9f520002e4200, 0x9e53001b7100018, 0xe3000065030015a3, 0x1000c501000d5030, 0x1bf30000a703002, 0x2f03001ee5000081, 0x2000de540008f52, 0x91000008e5100, 0x176040004405000c, 0x502000ab50000550, 0x4000d70300034040, 0xb500001bf50000, 0xce43000d60400065, 0x5000f6040007103], fw [0x6f21000850000, 0x2f530002e100010, 0x400000d104000df2, 0x40002e130015b300, 0xde21000f501000, 0x1f4100156100014e, 0x20000b6430010e32, 0x20000001e3100, 0xfe240006e310005, 0xf320011f52000c10, 0x3000360300167240, 0xc4000001000000, 0xa5010002a200001e, 0x4000086210009502, 0x4f540006f3000, 0xb1030018e100005, 0xe42000bf530003f4, 0x20001f30001bf100, 0xbe50001be40001, 0xea50000a5020014e, 0x3000085020001f10, 0x25b50000af0400, 0x9505000a6030002, 0xf14001af10000460, 0x300064040001f320, 0xe5010010e40000, 0x75030004f1300111, 0x3f130002a50], fw [0x8f310005e5300, 0x115010021e030002, 0xe5100024040004b2, 0xfa50000e6430, 0x1af40001bb50000, 0xc5030006a400001e, 0x4300014020011503, 0x124000004b4000, 0x7e300007f21001b, 0x3400008e21001ae4, 0x14f200011e240, 0xd502000ea10002, 0x47050006f400019e, 0x2000b5030004f50, 0x1be200010f2000, 0x25f50000e1030006, 0xf430017102001370, 0x300161020007e310, 0xa4050003e50000, 0xa10000004000012f, 0x50013f500004f21, 0x9404002470400, 0x3f510005f540004, 0xe51000b505000d65, 0x40003e410000a500, 0xb30000c500001, 0x501000c643000ef, 0x200008404000f503], fw [0x8000000be3000, 0x7f420021b400002, 0x6100006e300005e0, 0x500054040009e400, 0x125030002613001, 0x4e500010632000af, 0x5100121000007000, 0x4a40000f62400, 0x46240012504000d, 0x4050009f420024f0, 0x5001df400012e150, 0xe503000c404001, 0x1020010f420010e, 0x410003f50000f104, 0x8f42000ff5400, 0x4e53000fe530024, 0xf040003e43000af4, 0x3000b40400157500, 0x1ee300006f52002, 0x2500000e4000004e, 0x250009f130004404, 0x27140006e4200, 0x3e5400034020002, 0xb400000602000ae1, 0x30002e1200221000, 0x1bb300005f03001, 0x16500002b30000d5, 0x40015a410009e23], fw [0x11505001540000, 0x1db40000ee310000, 0xe50000cf430001e2, 0x17f050000f300, 0x145020002a51000, 0x74030013503001de, 0x400001e10000bf43, 0x14400001162400, 0x3b40000ce400013, 0x504000df31000050, 0x4000af2400105020, 0xfa210013400000, 0xf504000ae5400001, 0x20009f51000cf21, 0x56040009e4100, 0x6e41000de41001e, 0xa3000111040011f5, 0x40019f40000e4040, 0xa300011e51000, 0x97030009b50000bf, 0x2000105040008a50, 0x2b10000ce3100, 0x8f53001ba400006, 0xe54000f505000640, 0x300251000025b400, 0x8e430005e52001, 0x1a0400126210025e, 0x30001ff040021f40], fw [0x13f510009b4000, 0x13e53000ff130011, 0x402000fe03001360, 0x30010f4000125020, 0x2e500010e21000, 0xc100000fe43001ab, 0x400000e02000df23, 0x1ff030016f4000, 0xde530008a40001a, 0xa40000ef43000570, 0x20016723000ae530, 0x1af200021e50001, 0xae20000040500126, 0x15000ce420004a50, 0x9e43000b25000, 0x2b200012e03000a, 0xe25000af10000bf5, 0x2000865000115040, 0xbe420025500002, 0x5f400009e540009f, 0x200014f300012105, 0x6b10001040300, 0x1ba200008e410012, 0xf250012e23000f40, 0x2000ef210011e040, 0x31000009e03000, 0xdf540008f500008e, 0x5400084020002612], fw [0x15505000610000, 0x2f43000d6050012, 0x4010001e410000e3, 0x3e030011e030, 0x11f310001f21000, 0xee2000145050016f, 0x30001e500000de51, 0x13505000240000, 0x3a210001f200002, 0xa300000f32000ce4, 0x10011e4100156430, 0xdf05000df04000, 0xde25000d40400015, 0x30002e200014a30, 0x10f320024e0400, 0xff2400146430016, 0x625000c403000010, 0x4000be40000de030, 0x4e030013620001, 0x5e400015103001a7, 0x130015f530008b40, 0x1a6100015e5100, 0x13e50000ee42000b, 0xe540012505000b40, 0x30006b500013b040, 0x14103000e000001, 0x4f530014e520014b, 0x4000147120013101], fw [0x191010002f4000, 0x340500165000017, 0x6510002e32001665, 0x4001af300004f400, 0xbb400000402001, 0xff500014404001e1, 0x2f300006101, 0x14b200007e4000, 0x12f430013f20001f, 0x603000af03001ef3, 0x240500171010, 0x174000016104001, 0x6f24000af5000164, 0x13b500001404, 0x82400012e5300, 0x950000135000013, 0x613000ee41000440, 0xef400011f240, 0x155030003e51000, 0x6e500014b510002b, 0x50000cf400014610, 0x3400000ff5100, 0x14a41001fe03001a, 0x6150014503000e40, 0x30025e40000fe210, 0x100000013501000, 0xb40000f6500014a, 0x200000e530002e53], fw [0x6e40000310400, 0x13f040011e500005, 0x70500001050002f4, 0x2000df0300037030, 0x14f12000de04000, 0x8101001840000054, 0x175010015e31, 0x195040013f4300, 0x16504000ae03001f, 0x60400021010014f5, 0xee400022e050, 0x14e32001ab20000, 0x11030007e10001aa, 0x200022e030003a40, 0x127050013e1300, 0x2260500185040004, 0x7030017502000362, 0x10010e3100165020, 0x226030004e13000, 0xfe230012f1500153, 0x500000f520003e13, 0x18f10000410000, 0x19e400010e430010, 0x4020013b210019b0, 0x30000652000fe520, 0xf4040011f53001, 0xfe0400154040004f, 0x20000f5000011e23], fw [0x12405000610400, 0x86030005f420000, 0x1000013e240015f4, 0x7f200000f400, 0xa500001b400000, 0xce3000130000003f, 0x40000ff03000ce20, 0x51050015f2000, 0x4e240003b41000f, 0xf500003e52001950, 0x4e4100184030, 0x3250001a504001, 0x74050015f430016b, 0x400003e210016405, 0x13e04001961200, 0xd100001bf200021, 0xf030014f430002e5, 0x400064000004f430, 0x217030013f21001, 0x1e210003f230015f, 0x500001e420002e43, 0x1a400000f62100, 0x195010002f100012, 0xf240014a500001e2, 0x100041050004e400, 0x5e320011f50001, 0x1e5200114040012e, 0x140015f210015710], fw [0x14e54001440300, 0x19f030004f230017, 0xe05001bb410007f3, 0x10013e520017f510, 0x1ae420013f10000, 0x3f530016f540004e, 0x5000046230000f42, 0x19f32000365300, 0x11f030016b300006, 0xe530002f52001b40, 0x40016e5000044030, 0x14b300003240001, 0x9e1200034030006e, 0x32000d1010018f21, 0x18e20000265200, 0x2f200017f430016, 0xf310005e04000fe0, 0x4000f623000c1010, 0x35000012e04001, 0x5f52001a4050015e, 0x100005e430006f31, 0x12e13000240200, 0x1b61200112500015, 0xe420017e130016e4, 0x100015000014f510, 0x14e100015e50000, 0x7f300012f030014e, 0x410012e210013f54], fw [0x136240006f5100, 0x16100000da210013, 0x2200009e52000665, 0x10000f540002e300, 0x12603000aa50001, 0x2e050018f4200094, 0x1b6100017f24, 0x133040009f0300, 0x1af540005f020016, 0xf230009f500018e3, 0x20017e540015a400, 0x16e530004102000, 0x8e5200180000006f, 0x1000057040017e03, 0x1bf32001be3000, 0x31050012f040005, 0x6020019e030008e2, 0x30015e410008e500, 0x10e300022e04001, 0xc4000007e43000ae, 0x40011204001be12, 0x5402001372100, 0x116210014e420002, 0x1050007e320009e5, 0x226040015e540, 0x84000015403001, 0xaf320013e2300027, 0x100001104001ab30], fw [0x1df310019f1000, 0x5020021f500017, 0xf040008f51000a40, 0x30021b500018e310, 0x24e050017e53001, 0xbf530016e51001e6, 0x50001be10001cf04, 0x500000940300, 0x8a21001be430008, 0x651001d4000000e4, 0x30018e430007f410, 0x1f1000018500001, 0x7f030017e2500174, 0x100041010006f50, 0x18e400016e2500, 0x1640400061050004, 0xf510003101000840, 0x10003f4100076410, 0x7f10001af13001, 0xae100002f50001ae, 0x5300116040011500, 0x5100001cf3200, 0x740100021030002, 0xf13000a704000110, 0x1001bb200001f310, 0x6b210012a21001, 0x9f43001f500001bf, 0x41001ce42000a400], fw [0x1d5000014b5000, 0x2f51000ba30000b, 0x6500003e400001f4, 0x30004f03001be420, 0x24100001e250000, 0xa1020006b300007e, 0x20000b4000021500, 0x4500000910500, 0x1be54001b500001e, 0xf430021100001a71, 0x1be500009f400, 0x8f40001ae52000, 0x6102001af50001cf, 0x530006f420008105, 0x1ce030016f5000, 0x1df420004f530006, 0x50000021000003f4, 0x30015e30001ae150, 0x8100001a404000, 0x1740001750000051, 0x3000af230007104, 0x5f53000fe5000, 0x1e4000015e200013, 0x6230009f53000a72, 0x10013100000a6230, 0x2f12001ae30001, 0x7a05000965300111, 0x10008e400013a52], fw [0x27120021e4000, 0x2503000ff04001e, 0xe400017e040009a4, 0x245000002e140, 0x86400015b20000, 0x1501001ff5400036, 0x50000a1040006b40, 0x1fe240001e3200, 0x1de300004721000a, 0xf540017605001ae5, 0x1c704000b1050, 0x91010009f41000, 0x6430014710001ce, 0x2001fe50000d400, 0x137040015b5000, 0x81030016a50001e, 0xf52001ce50001c40, 0x40008f430004f250, 0x7f40000d621000, 0x6f410000103001ee, 0x420000f530003f54, 0xe52001160300, 0x2a400000702001b, 0xa300003f03000710, 0x2000f603001df530, 0x14e400002713000, 0x3a42001f400000bf, 0x500005f52001de43], fw [0x1ea40000550300, 0x125000002b51001f, 0xe230016e400005e5, 0x4000c102000de050, 0x3640000cf42001, 0x6e30001fe52001f4, 0x10004b50000b102, 0x46250025e5000, 0xbf42000af530022, 0x4000003a500013f0, 0x30021f510009f430, 0x4503001ee41001, 0x8f300024e0300214, 0xb500002a10, 0x35030000a4000, 0x1d10000005030004, 0x5010000300001760, 0x30006f54000f2500, 0x1ee54000ef30001, 0xe40300035010015a, 0x500008f410004e54, 0x1de41001df5000, 0x15f300025b300003, 0xe42000ee30000250, 0x2001fa500015b400, 0xd1020019100000, 0x1400001de540005f, 0x5001df200000505], fw [0x1df30001ef4000, 0x4104000df510004, 0xf2400026140004e2, 0x300031020003f520, 0x22f040003e53000, 0x16320000e32000cf, 0x4100172050022e53, 0x24703000e10200, 0x82500003b500021, 0xe2300126040010f3, 0xef42000af250, 0x2104000ba40001, 0xdb50001ab500002f, 0x54001bf400022e25, 0x22404000bf4000, 0x2e520001e300009, 0xf5400011020021e5, 0x20025f3000065010, 0x214040001f42001, 0x5a51000d7050008b, 0x5000056050003602, 0x1ba50000f10000, 0x11a5000065020007, 0xa300008f540006e4, 0x30005502000d6030, 0x8f030003242000, 0x6a300000404000d1, 0x3001aa30000df53], fw [0xef41000ae510, 0xbf540000f43001, 0x8730000950100244, 0x23e540023400, 0x14f100009e4200, 0x850100025050008, 0xe0300046540016b5, 0x850300015040, 0x36420007501000, 0x8e420010e2000171, 0xf020007502]]
def PTl8 : List ℕ := [fw [0xe30000, 0xe4300004020000f, 0x410000e310000000, 0xf320000f1000, 0xe2000004030000, 0x5020000504000063, 0x200001020000f420, 0xe400000500000, 0x5010000e320000f, 0x430000f300000101, 0xf31000010400, 0xf4000006400000, 0x4000000e420000e2, 0x10000f2000001030, 0xe100000404000, 0xe410000f2100005, 0x300001000000401]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 247 (Sgen 247 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem z_3 : span (Z 3) 0 0 = true := rfl
theorem h_4_0_10 : span (Z 4) 10 0 = true := by decide +kernel
theorem z_4 : span (Z 4) 10 0 = true := h_4_0_10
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
theorem h_5_1284_12 : span (Z 5) 12 1284 = true := by decide +kernel
theorem h_5_1296_12 : span (Z 5) 12 1296 = true := by decide +kernel
theorem h_5_1308_12 : span (Z 5) 12 1308 = true := by decide +kernel
theorem h_5_1320_12 : span (Z 5) 12 1320 = true := by decide +kernel
theorem h_5_1332_12 : span (Z 5) 12 1332 = true := by decide +kernel
theorem h_5_1344_12 : span (Z 5) 12 1344 = true := by decide +kernel
theorem h_5_1356_12 : span (Z 5) 12 1356 = true := by decide +kernel
theorem h_5_1368_12 : span (Z 5) 12 1368 = true := by decide +kernel
theorem h_5_1380_12 : span (Z 5) 12 1380 = true := by decide +kernel
theorem h_5_1392_12 : span (Z 5) 12 1392 = true := by decide +kernel
theorem h_5_1404_12 : span (Z 5) 12 1404 = true := by decide +kernel
theorem h_5_1416_12 : span (Z 5) 12 1416 = true := by decide +kernel
theorem h_5_1428_12 : span (Z 5) 12 1428 = true := by decide +kernel
theorem h_5_1440_12 : span (Z 5) 12 1440 = true := by decide +kernel
theorem h_5_1452_12 : span (Z 5) 12 1452 = true := by decide +kernel
theorem h_5_1464_12 : span (Z 5) 12 1464 = true := by decide +kernel
theorem h_5_1476_12 : span (Z 5) 12 1476 = true := by decide +kernel
theorem h_5_1488_12 : span (Z 5) 12 1488 = true := by decide +kernel
theorem h_5_1500_12 : span (Z 5) 12 1500 = true := by decide +kernel
theorem h_5_1512_12 : span (Z 5) 12 1512 = true := by decide +kernel
theorem h_5_1524_12 : span (Z 5) 12 1524 = true := by decide +kernel
theorem h_5_1536_12 : span (Z 5) 12 1536 = true := by decide +kernel
theorem h_5_1548_12 : span (Z 5) 12 1548 = true := by decide +kernel
theorem h_5_1560_12 : span (Z 5) 12 1560 = true := by decide +kernel
theorem h_5_1572_12 : span (Z 5) 12 1572 = true := by decide +kernel
theorem h_5_1584_12 : span (Z 5) 12 1584 = true := by decide +kernel
theorem h_5_1596_12 : span (Z 5) 12 1596 = true := by decide +kernel
theorem h_5_1608_12 : span (Z 5) 12 1608 = true := by decide +kernel
theorem h_5_1620_12 : span (Z 5) 12 1620 = true := by decide +kernel
theorem h_5_1632_12 : span (Z 5) 12 1632 = true := by decide +kernel
theorem h_5_1644_12 : span (Z 5) 12 1644 = true := by decide +kernel
theorem h_5_1656_12 : span (Z 5) 12 1656 = true := by decide +kernel
theorem h_5_1668_12 : span (Z 5) 12 1668 = true := by decide +kernel
theorem h_5_1680_12 : span (Z 5) 12 1680 = true := by decide +kernel
theorem h_5_1692_12 : span (Z 5) 12 1692 = true := by decide +kernel
theorem h_5_1704_12 : span (Z 5) 12 1704 = true := by decide +kernel
theorem h_5_1716_12 : span (Z 5) 12 1716 = true := by decide +kernel
theorem h_5_1728_12 : span (Z 5) 12 1728 = true := by decide +kernel
theorem h_5_1740_12 : span (Z 5) 12 1740 = true := by decide +kernel
theorem h_5_1752_12 : span (Z 5) 12 1752 = true := by decide +kernel
theorem h_5_1764_12 : span (Z 5) 12 1764 = true := by decide +kernel
theorem h_5_1776_12 : span (Z 5) 12 1776 = true := by decide +kernel
theorem h_5_1788_12 : span (Z 5) 12 1788 = true := by decide +kernel
theorem h_5_1800_12 : span (Z 5) 12 1800 = true := by decide +kernel
theorem h_5_1812_12 : span (Z 5) 12 1812 = true := by decide +kernel
theorem h_5_1824_12 : span (Z 5) 12 1824 = true := by decide +kernel
theorem h_5_1836_12 : span (Z 5) 12 1836 = true := by decide +kernel
theorem h_5_1848_12 : span (Z 5) 12 1848 = true := by decide +kernel
theorem h_5_1860_12 : span (Z 5) 12 1860 = true := by decide +kernel
theorem h_5_1872_12 : span (Z 5) 12 1872 = true := by decide +kernel
theorem h_5_1884_12 : span (Z 5) 12 1884 = true := by decide +kernel
theorem h_5_1896_12 : span (Z 5) 12 1896 = true := by decide +kernel
theorem h_5_1908_12 : span (Z 5) 12 1908 = true := by decide +kernel
theorem h_5_1920_12 : span (Z 5) 12 1920 = true := by decide +kernel
theorem h_5_1932_12 : span (Z 5) 12 1932 = true := by decide +kernel
theorem h_5_1944_12 : span (Z 5) 12 1944 = true := by decide +kernel
theorem h_5_1956_12 : span (Z 5) 12 1956 = true := by decide +kernel
theorem h_5_1968_12 : span (Z 5) 12 1968 = true := by decide +kernel
theorem h_5_1980_12 : span (Z 5) 12 1980 = true := by decide +kernel
theorem h_5_1992_12 : span (Z 5) 12 1992 = true := by decide +kernel
theorem h_5_2004_12 : span (Z 5) 12 2004 = true := by decide +kernel
theorem h_5_2016_12 : span (Z 5) 12 2016 = true := by decide +kernel
theorem h_5_2028_12 : span (Z 5) 12 2028 = true := by decide +kernel
theorem h_5_2040_12 : span (Z 5) 12 2040 = true := by decide +kernel
theorem h_5_2052_12 : span (Z 5) 12 2052 = true := by decide +kernel
theorem h_5_2064_12 : span (Z 5) 12 2064 = true := by decide +kernel
theorem h_5_2076_12 : span (Z 5) 12 2076 = true := by decide +kernel
theorem h_5_2088_12 : span (Z 5) 12 2088 = true := by decide +kernel
theorem h_5_2100_12 : span (Z 5) 12 2100 = true := by decide +kernel
theorem h_5_2112_12 : span (Z 5) 12 2112 = true := by decide +kernel
theorem h_5_2124_12 : span (Z 5) 12 2124 = true := by decide +kernel
theorem h_5_2136_12 : span (Z 5) 12 2136 = true := by decide +kernel
theorem h_5_2148_12 : span (Z 5) 12 2148 = true := by decide +kernel
theorem h_5_2160_12 : span (Z 5) 12 2160 = true := by decide +kernel
theorem h_5_2172_12 : span (Z 5) 12 2172 = true := by decide +kernel
theorem h_5_2184_12 : span (Z 5) 12 2184 = true := by decide +kernel
theorem h_5_2196_12 : span (Z 5) 12 2196 = true := by decide +kernel
theorem h_5_2208_12 : span (Z 5) 12 2208 = true := by decide +kernel
theorem h_5_2220_12 : span (Z 5) 12 2220 = true := by decide +kernel
theorem h_5_2232_12 : span (Z 5) 12 2232 = true := by decide +kernel
theorem h_5_2244_7 : span (Z 5) 7 2244 = true := by decide +kernel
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
theorem j_5_1272_24 : span (Z 5) 24 1272 = true := @span_join (Z 5) 12 1272 12 h_5_1272_12 h_5_1284_12
theorem j_5_1296_24 : span (Z 5) 24 1296 = true := @span_join (Z 5) 12 1296 12 h_5_1296_12 h_5_1308_12
theorem j_5_1320_24 : span (Z 5) 24 1320 = true := @span_join (Z 5) 12 1320 12 h_5_1320_12 h_5_1332_12
theorem j_5_1344_24 : span (Z 5) 24 1344 = true := @span_join (Z 5) 12 1344 12 h_5_1344_12 h_5_1356_12
theorem j_5_1368_24 : span (Z 5) 24 1368 = true := @span_join (Z 5) 12 1368 12 h_5_1368_12 h_5_1380_12
theorem j_5_1392_24 : span (Z 5) 24 1392 = true := @span_join (Z 5) 12 1392 12 h_5_1392_12 h_5_1404_12
theorem j_5_1416_24 : span (Z 5) 24 1416 = true := @span_join (Z 5) 12 1416 12 h_5_1416_12 h_5_1428_12
theorem j_5_1440_24 : span (Z 5) 24 1440 = true := @span_join (Z 5) 12 1440 12 h_5_1440_12 h_5_1452_12
theorem j_5_1464_24 : span (Z 5) 24 1464 = true := @span_join (Z 5) 12 1464 12 h_5_1464_12 h_5_1476_12
theorem j_5_1488_24 : span (Z 5) 24 1488 = true := @span_join (Z 5) 12 1488 12 h_5_1488_12 h_5_1500_12
theorem j_5_1512_24 : span (Z 5) 24 1512 = true := @span_join (Z 5) 12 1512 12 h_5_1512_12 h_5_1524_12
theorem j_5_1536_24 : span (Z 5) 24 1536 = true := @span_join (Z 5) 12 1536 12 h_5_1536_12 h_5_1548_12
theorem j_5_1560_24 : span (Z 5) 24 1560 = true := @span_join (Z 5) 12 1560 12 h_5_1560_12 h_5_1572_12
theorem j_5_1584_24 : span (Z 5) 24 1584 = true := @span_join (Z 5) 12 1584 12 h_5_1584_12 h_5_1596_12
theorem j_5_1608_24 : span (Z 5) 24 1608 = true := @span_join (Z 5) 12 1608 12 h_5_1608_12 h_5_1620_12
theorem j_5_1632_24 : span (Z 5) 24 1632 = true := @span_join (Z 5) 12 1632 12 h_5_1632_12 h_5_1644_12
theorem j_5_1656_24 : span (Z 5) 24 1656 = true := @span_join (Z 5) 12 1656 12 h_5_1656_12 h_5_1668_12
theorem j_5_1680_24 : span (Z 5) 24 1680 = true := @span_join (Z 5) 12 1680 12 h_5_1680_12 h_5_1692_12
theorem j_5_1704_24 : span (Z 5) 24 1704 = true := @span_join (Z 5) 12 1704 12 h_5_1704_12 h_5_1716_12
theorem j_5_1728_24 : span (Z 5) 24 1728 = true := @span_join (Z 5) 12 1728 12 h_5_1728_12 h_5_1740_12
theorem j_5_1752_24 : span (Z 5) 24 1752 = true := @span_join (Z 5) 12 1752 12 h_5_1752_12 h_5_1764_12
theorem j_5_1776_24 : span (Z 5) 24 1776 = true := @span_join (Z 5) 12 1776 12 h_5_1776_12 h_5_1788_12
theorem j_5_1800_24 : span (Z 5) 24 1800 = true := @span_join (Z 5) 12 1800 12 h_5_1800_12 h_5_1812_12
theorem j_5_1824_24 : span (Z 5) 24 1824 = true := @span_join (Z 5) 12 1824 12 h_5_1824_12 h_5_1836_12
theorem j_5_1848_24 : span (Z 5) 24 1848 = true := @span_join (Z 5) 12 1848 12 h_5_1848_12 h_5_1860_12
theorem j_5_1872_24 : span (Z 5) 24 1872 = true := @span_join (Z 5) 12 1872 12 h_5_1872_12 h_5_1884_12
theorem j_5_1896_24 : span (Z 5) 24 1896 = true := @span_join (Z 5) 12 1896 12 h_5_1896_12 h_5_1908_12
theorem j_5_1920_24 : span (Z 5) 24 1920 = true := @span_join (Z 5) 12 1920 12 h_5_1920_12 h_5_1932_12
theorem j_5_1944_24 : span (Z 5) 24 1944 = true := @span_join (Z 5) 12 1944 12 h_5_1944_12 h_5_1956_12
theorem j_5_1968_24 : span (Z 5) 24 1968 = true := @span_join (Z 5) 12 1968 12 h_5_1968_12 h_5_1980_12
theorem j_5_1992_24 : span (Z 5) 24 1992 = true := @span_join (Z 5) 12 1992 12 h_5_1992_12 h_5_2004_12
theorem j_5_2016_24 : span (Z 5) 24 2016 = true := @span_join (Z 5) 12 2016 12 h_5_2016_12 h_5_2028_12
theorem j_5_2040_24 : span (Z 5) 24 2040 = true := @span_join (Z 5) 12 2040 12 h_5_2040_12 h_5_2052_12
theorem j_5_2064_24 : span (Z 5) 24 2064 = true := @span_join (Z 5) 12 2064 12 h_5_2064_12 h_5_2076_12
theorem j_5_2088_24 : span (Z 5) 24 2088 = true := @span_join (Z 5) 12 2088 12 h_5_2088_12 h_5_2100_12
theorem j_5_2112_24 : span (Z 5) 24 2112 = true := @span_join (Z 5) 12 2112 12 h_5_2112_12 h_5_2124_12
theorem j_5_2136_24 : span (Z 5) 24 2136 = true := @span_join (Z 5) 12 2136 12 h_5_2136_12 h_5_2148_12
theorem j_5_2160_24 : span (Z 5) 24 2160 = true := @span_join (Z 5) 12 2160 12 h_5_2160_12 h_5_2172_12
theorem j_5_2184_24 : span (Z 5) 24 2184 = true := @span_join (Z 5) 12 2184 12 h_5_2184_12 h_5_2196_12
theorem j_5_2208_24 : span (Z 5) 24 2208 = true := @span_join (Z 5) 12 2208 12 h_5_2208_12 h_5_2220_12
theorem j_5_2232_19 : span (Z 5) 19 2232 = true := @span_join (Z 5) 12 2232 7 h_5_2232_12 h_5_2244_7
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
theorem j_5_1248_48 : span (Z 5) 48 1248 = true := @span_join (Z 5) 24 1248 24 j_5_1248_24 j_5_1272_24
theorem j_5_1296_48 : span (Z 5) 48 1296 = true := @span_join (Z 5) 24 1296 24 j_5_1296_24 j_5_1320_24
theorem j_5_1344_48 : span (Z 5) 48 1344 = true := @span_join (Z 5) 24 1344 24 j_5_1344_24 j_5_1368_24
theorem j_5_1392_48 : span (Z 5) 48 1392 = true := @span_join (Z 5) 24 1392 24 j_5_1392_24 j_5_1416_24
theorem j_5_1440_48 : span (Z 5) 48 1440 = true := @span_join (Z 5) 24 1440 24 j_5_1440_24 j_5_1464_24
theorem j_5_1488_48 : span (Z 5) 48 1488 = true := @span_join (Z 5) 24 1488 24 j_5_1488_24 j_5_1512_24
theorem j_5_1536_48 : span (Z 5) 48 1536 = true := @span_join (Z 5) 24 1536 24 j_5_1536_24 j_5_1560_24
theorem j_5_1584_48 : span (Z 5) 48 1584 = true := @span_join (Z 5) 24 1584 24 j_5_1584_24 j_5_1608_24
theorem j_5_1632_48 : span (Z 5) 48 1632 = true := @span_join (Z 5) 24 1632 24 j_5_1632_24 j_5_1656_24
theorem j_5_1680_48 : span (Z 5) 48 1680 = true := @span_join (Z 5) 24 1680 24 j_5_1680_24 j_5_1704_24
theorem j_5_1728_48 : span (Z 5) 48 1728 = true := @span_join (Z 5) 24 1728 24 j_5_1728_24 j_5_1752_24
theorem j_5_1776_48 : span (Z 5) 48 1776 = true := @span_join (Z 5) 24 1776 24 j_5_1776_24 j_5_1800_24
theorem j_5_1824_48 : span (Z 5) 48 1824 = true := @span_join (Z 5) 24 1824 24 j_5_1824_24 j_5_1848_24
theorem j_5_1872_48 : span (Z 5) 48 1872 = true := @span_join (Z 5) 24 1872 24 j_5_1872_24 j_5_1896_24
theorem j_5_1920_48 : span (Z 5) 48 1920 = true := @span_join (Z 5) 24 1920 24 j_5_1920_24 j_5_1944_24
theorem j_5_1968_48 : span (Z 5) 48 1968 = true := @span_join (Z 5) 24 1968 24 j_5_1968_24 j_5_1992_24
theorem j_5_2016_48 : span (Z 5) 48 2016 = true := @span_join (Z 5) 24 2016 24 j_5_2016_24 j_5_2040_24
theorem j_5_2064_48 : span (Z 5) 48 2064 = true := @span_join (Z 5) 24 2064 24 j_5_2064_24 j_5_2088_24
theorem j_5_2112_48 : span (Z 5) 48 2112 = true := @span_join (Z 5) 24 2112 24 j_5_2112_24 j_5_2136_24
theorem j_5_2160_48 : span (Z 5) 48 2160 = true := @span_join (Z 5) 24 2160 24 j_5_2160_24 j_5_2184_24
theorem j_5_2208_43 : span (Z 5) 43 2208 = true := @span_join (Z 5) 24 2208 19 j_5_2208_24 j_5_2232_19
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
theorem j_5_1248_96 : span (Z 5) 96 1248 = true := @span_join (Z 5) 48 1248 48 j_5_1248_48 j_5_1296_48
theorem j_5_1344_96 : span (Z 5) 96 1344 = true := @span_join (Z 5) 48 1344 48 j_5_1344_48 j_5_1392_48
theorem j_5_1440_96 : span (Z 5) 96 1440 = true := @span_join (Z 5) 48 1440 48 j_5_1440_48 j_5_1488_48
theorem j_5_1536_96 : span (Z 5) 96 1536 = true := @span_join (Z 5) 48 1536 48 j_5_1536_48 j_5_1584_48
theorem j_5_1632_96 : span (Z 5) 96 1632 = true := @span_join (Z 5) 48 1632 48 j_5_1632_48 j_5_1680_48
theorem j_5_1728_96 : span (Z 5) 96 1728 = true := @span_join (Z 5) 48 1728 48 j_5_1728_48 j_5_1776_48
theorem j_5_1824_96 : span (Z 5) 96 1824 = true := @span_join (Z 5) 48 1824 48 j_5_1824_48 j_5_1872_48
theorem j_5_1920_96 : span (Z 5) 96 1920 = true := @span_join (Z 5) 48 1920 48 j_5_1920_48 j_5_1968_48
theorem j_5_2016_96 : span (Z 5) 96 2016 = true := @span_join (Z 5) 48 2016 48 j_5_2016_48 j_5_2064_48
theorem j_5_2112_96 : span (Z 5) 96 2112 = true := @span_join (Z 5) 48 2112 48 j_5_2112_48 j_5_2160_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_768_192 : span (Z 5) 192 768 = true := @span_join (Z 5) 96 768 96 j_5_768_96 j_5_864_96
theorem j_5_960_192 : span (Z 5) 192 960 = true := @span_join (Z 5) 96 960 96 j_5_960_96 j_5_1056_96
theorem j_5_1152_192 : span (Z 5) 192 1152 = true := @span_join (Z 5) 96 1152 96 j_5_1152_96 j_5_1248_96
theorem j_5_1344_192 : span (Z 5) 192 1344 = true := @span_join (Z 5) 96 1344 96 j_5_1344_96 j_5_1440_96
theorem j_5_1536_192 : span (Z 5) 192 1536 = true := @span_join (Z 5) 96 1536 96 j_5_1536_96 j_5_1632_96
theorem j_5_1728_192 : span (Z 5) 192 1728 = true := @span_join (Z 5) 96 1728 96 j_5_1728_96 j_5_1824_96
theorem j_5_1920_192 : span (Z 5) 192 1920 = true := @span_join (Z 5) 96 1920 96 j_5_1920_96 j_5_2016_96
theorem j_5_2112_139 : span (Z 5) 139 2112 = true := @span_join (Z 5) 96 2112 43 j_5_2112_96 j_5_2208_43
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_1152_384 : span (Z 5) 384 1152 = true := @span_join (Z 5) 192 1152 192 j_5_1152_192 j_5_1344_192
theorem j_5_1536_384 : span (Z 5) 384 1536 = true := @span_join (Z 5) 192 1536 192 j_5_1536_192 j_5_1728_192
theorem j_5_1920_331 : span (Z 5) 331 1920 = true := @span_join (Z 5) 192 1920 139 j_5_1920_192 j_5_2112_139
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_768 : span (Z 5) 768 768 = true := @span_join (Z 5) 384 768 384 j_5_768_384 j_5_1152_384
theorem j_5_1536_715 : span (Z 5) 715 1536 = true := @span_join (Z 5) 384 1536 331 j_5_1536_384 j_5_1920_331
theorem j_5_0_1536 : span (Z 5) 1536 0 = true := @span_join (Z 5) 768 0 768 j_5_0_768 j_5_768_768
theorem j_5_0_2251 : span (Z 5) 2251 0 = true := @span_join (Z 5) 1536 0 715 j_5_0_1536 j_5_1536_715
theorem z_5 : span (Z 5) 2251 0 = true := j_5_0_2251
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
theorem h_6_4560_12 : span (Z 6) 12 4560 = true := by decide +kernel
theorem h_6_4572_12 : span (Z 6) 12 4572 = true := by decide +kernel
theorem h_6_4584_12 : span (Z 6) 12 4584 = true := by decide +kernel
theorem h_6_4596_12 : span (Z 6) 12 4596 = true := by decide +kernel
theorem h_6_4608_12 : span (Z 6) 12 4608 = true := by decide +kernel
theorem h_6_4620_12 : span (Z 6) 12 4620 = true := by decide +kernel
theorem h_6_4632_12 : span (Z 6) 12 4632 = true := by decide +kernel
theorem h_6_4644_12 : span (Z 6) 12 4644 = true := by decide +kernel
theorem h_6_4656_12 : span (Z 6) 12 4656 = true := by decide +kernel
theorem h_6_4668_12 : span (Z 6) 12 4668 = true := by decide +kernel
theorem h_6_4680_12 : span (Z 6) 12 4680 = true := by decide +kernel
theorem h_6_4692_12 : span (Z 6) 12 4692 = true := by decide +kernel
theorem h_6_4704_12 : span (Z 6) 12 4704 = true := by decide +kernel
theorem h_6_4716_12 : span (Z 6) 12 4716 = true := by decide +kernel
theorem h_6_4728_12 : span (Z 6) 12 4728 = true := by decide +kernel
theorem h_6_4740_12 : span (Z 6) 12 4740 = true := by decide +kernel
theorem h_6_4752_12 : span (Z 6) 12 4752 = true := by decide +kernel
theorem h_6_4764_12 : span (Z 6) 12 4764 = true := by decide +kernel
theorem h_6_4776_12 : span (Z 6) 12 4776 = true := by decide +kernel
theorem h_6_4788_12 : span (Z 6) 12 4788 = true := by decide +kernel
theorem h_6_4800_12 : span (Z 6) 12 4800 = true := by decide +kernel
theorem h_6_4812_12 : span (Z 6) 12 4812 = true := by decide +kernel
theorem h_6_4824_12 : span (Z 6) 12 4824 = true := by decide +kernel
theorem h_6_4836_12 : span (Z 6) 12 4836 = true := by decide +kernel
theorem h_6_4848_12 : span (Z 6) 12 4848 = true := by decide +kernel
theorem h_6_4860_12 : span (Z 6) 12 4860 = true := by decide +kernel
theorem h_6_4872_12 : span (Z 6) 12 4872 = true := by decide +kernel
theorem h_6_4884_12 : span (Z 6) 12 4884 = true := by decide +kernel
theorem h_6_4896_12 : span (Z 6) 12 4896 = true := by decide +kernel
theorem h_6_4908_12 : span (Z 6) 12 4908 = true := by decide +kernel
theorem h_6_4920_12 : span (Z 6) 12 4920 = true := by decide +kernel
theorem h_6_4932_12 : span (Z 6) 12 4932 = true := by decide +kernel
theorem h_6_4944_12 : span (Z 6) 12 4944 = true := by decide +kernel
theorem h_6_4956_12 : span (Z 6) 12 4956 = true := by decide +kernel
theorem h_6_4968_12 : span (Z 6) 12 4968 = true := by decide +kernel
theorem h_6_4980_12 : span (Z 6) 12 4980 = true := by decide +kernel
theorem h_6_4992_12 : span (Z 6) 12 4992 = true := by decide +kernel
theorem h_6_5004_12 : span (Z 6) 12 5004 = true := by decide +kernel
theorem h_6_5016_12 : span (Z 6) 12 5016 = true := by decide +kernel
theorem h_6_5028_12 : span (Z 6) 12 5028 = true := by decide +kernel
theorem h_6_5040_12 : span (Z 6) 12 5040 = true := by decide +kernel
theorem h_6_5052_12 : span (Z 6) 12 5052 = true := by decide +kernel
theorem h_6_5064_12 : span (Z 6) 12 5064 = true := by decide +kernel
theorem h_6_5076_12 : span (Z 6) 12 5076 = true := by decide +kernel
theorem h_6_5088_12 : span (Z 6) 12 5088 = true := by decide +kernel
theorem h_6_5100_12 : span (Z 6) 12 5100 = true := by decide +kernel
theorem h_6_5112_12 : span (Z 6) 12 5112 = true := by decide +kernel
theorem h_6_5124_12 : span (Z 6) 12 5124 = true := by decide +kernel
theorem h_6_5136_12 : span (Z 6) 12 5136 = true := by decide +kernel
theorem h_6_5148_12 : span (Z 6) 12 5148 = true := by decide +kernel
theorem h_6_5160_12 : span (Z 6) 12 5160 = true := by decide +kernel
theorem h_6_5172_12 : span (Z 6) 12 5172 = true := by decide +kernel
theorem h_6_5184_12 : span (Z 6) 12 5184 = true := by decide +kernel
theorem h_6_5196_12 : span (Z 6) 12 5196 = true := by decide +kernel
theorem h_6_5208_12 : span (Z 6) 12 5208 = true := by decide +kernel
theorem h_6_5220_12 : span (Z 6) 12 5220 = true := by decide +kernel
theorem h_6_5232_12 : span (Z 6) 12 5232 = true := by decide +kernel
theorem h_6_5244_12 : span (Z 6) 12 5244 = true := by decide +kernel
theorem h_6_5256_12 : span (Z 6) 12 5256 = true := by decide +kernel
theorem h_6_5268_12 : span (Z 6) 12 5268 = true := by decide +kernel
theorem h_6_5280_12 : span (Z 6) 12 5280 = true := by decide +kernel
theorem h_6_5292_12 : span (Z 6) 12 5292 = true := by decide +kernel
theorem h_6_5304_12 : span (Z 6) 12 5304 = true := by decide +kernel
theorem h_6_5316_12 : span (Z 6) 12 5316 = true := by decide +kernel
theorem h_6_5328_12 : span (Z 6) 12 5328 = true := by decide +kernel
theorem h_6_5340_12 : span (Z 6) 12 5340 = true := by decide +kernel
theorem h_6_5352_12 : span (Z 6) 12 5352 = true := by decide +kernel
theorem h_6_5364_12 : span (Z 6) 12 5364 = true := by decide +kernel
theorem h_6_5376_12 : span (Z 6) 12 5376 = true := by decide +kernel
theorem h_6_5388_12 : span (Z 6) 12 5388 = true := by decide +kernel
theorem h_6_5400_12 : span (Z 6) 12 5400 = true := by decide +kernel
theorem h_6_5412_12 : span (Z 6) 12 5412 = true := by decide +kernel
theorem h_6_5424_12 : span (Z 6) 12 5424 = true := by decide +kernel
theorem h_6_5436_12 : span (Z 6) 12 5436 = true := by decide +kernel
theorem h_6_5448_12 : span (Z 6) 12 5448 = true := by decide +kernel
theorem h_6_5460_12 : span (Z 6) 12 5460 = true := by decide +kernel
theorem h_6_5472_12 : span (Z 6) 12 5472 = true := by decide +kernel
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
theorem j_6_4560_24 : span (Z 6) 24 4560 = true := @span_join (Z 6) 12 4560 12 h_6_4560_12 h_6_4572_12
theorem j_6_4584_24 : span (Z 6) 24 4584 = true := @span_join (Z 6) 12 4584 12 h_6_4584_12 h_6_4596_12
theorem j_6_4608_24 : span (Z 6) 24 4608 = true := @span_join (Z 6) 12 4608 12 h_6_4608_12 h_6_4620_12
theorem j_6_4632_24 : span (Z 6) 24 4632 = true := @span_join (Z 6) 12 4632 12 h_6_4632_12 h_6_4644_12
theorem j_6_4656_24 : span (Z 6) 24 4656 = true := @span_join (Z 6) 12 4656 12 h_6_4656_12 h_6_4668_12
theorem j_6_4680_24 : span (Z 6) 24 4680 = true := @span_join (Z 6) 12 4680 12 h_6_4680_12 h_6_4692_12
theorem j_6_4704_24 : span (Z 6) 24 4704 = true := @span_join (Z 6) 12 4704 12 h_6_4704_12 h_6_4716_12
theorem j_6_4728_24 : span (Z 6) 24 4728 = true := @span_join (Z 6) 12 4728 12 h_6_4728_12 h_6_4740_12
theorem j_6_4752_24 : span (Z 6) 24 4752 = true := @span_join (Z 6) 12 4752 12 h_6_4752_12 h_6_4764_12
theorem j_6_4776_24 : span (Z 6) 24 4776 = true := @span_join (Z 6) 12 4776 12 h_6_4776_12 h_6_4788_12
theorem j_6_4800_24 : span (Z 6) 24 4800 = true := @span_join (Z 6) 12 4800 12 h_6_4800_12 h_6_4812_12
theorem j_6_4824_24 : span (Z 6) 24 4824 = true := @span_join (Z 6) 12 4824 12 h_6_4824_12 h_6_4836_12
theorem j_6_4848_24 : span (Z 6) 24 4848 = true := @span_join (Z 6) 12 4848 12 h_6_4848_12 h_6_4860_12
theorem j_6_4872_24 : span (Z 6) 24 4872 = true := @span_join (Z 6) 12 4872 12 h_6_4872_12 h_6_4884_12
theorem j_6_4896_24 : span (Z 6) 24 4896 = true := @span_join (Z 6) 12 4896 12 h_6_4896_12 h_6_4908_12
theorem j_6_4920_24 : span (Z 6) 24 4920 = true := @span_join (Z 6) 12 4920 12 h_6_4920_12 h_6_4932_12
theorem j_6_4944_24 : span (Z 6) 24 4944 = true := @span_join (Z 6) 12 4944 12 h_6_4944_12 h_6_4956_12
theorem j_6_4968_24 : span (Z 6) 24 4968 = true := @span_join (Z 6) 12 4968 12 h_6_4968_12 h_6_4980_12
theorem j_6_4992_24 : span (Z 6) 24 4992 = true := @span_join (Z 6) 12 4992 12 h_6_4992_12 h_6_5004_12
theorem j_6_5016_24 : span (Z 6) 24 5016 = true := @span_join (Z 6) 12 5016 12 h_6_5016_12 h_6_5028_12
theorem j_6_5040_24 : span (Z 6) 24 5040 = true := @span_join (Z 6) 12 5040 12 h_6_5040_12 h_6_5052_12
theorem j_6_5064_24 : span (Z 6) 24 5064 = true := @span_join (Z 6) 12 5064 12 h_6_5064_12 h_6_5076_12
theorem j_6_5088_24 : span (Z 6) 24 5088 = true := @span_join (Z 6) 12 5088 12 h_6_5088_12 h_6_5100_12
theorem j_6_5112_24 : span (Z 6) 24 5112 = true := @span_join (Z 6) 12 5112 12 h_6_5112_12 h_6_5124_12
theorem j_6_5136_24 : span (Z 6) 24 5136 = true := @span_join (Z 6) 12 5136 12 h_6_5136_12 h_6_5148_12
theorem j_6_5160_24 : span (Z 6) 24 5160 = true := @span_join (Z 6) 12 5160 12 h_6_5160_12 h_6_5172_12
theorem j_6_5184_24 : span (Z 6) 24 5184 = true := @span_join (Z 6) 12 5184 12 h_6_5184_12 h_6_5196_12
theorem j_6_5208_24 : span (Z 6) 24 5208 = true := @span_join (Z 6) 12 5208 12 h_6_5208_12 h_6_5220_12
theorem j_6_5232_24 : span (Z 6) 24 5232 = true := @span_join (Z 6) 12 5232 12 h_6_5232_12 h_6_5244_12
theorem j_6_5256_24 : span (Z 6) 24 5256 = true := @span_join (Z 6) 12 5256 12 h_6_5256_12 h_6_5268_12
theorem j_6_5280_24 : span (Z 6) 24 5280 = true := @span_join (Z 6) 12 5280 12 h_6_5280_12 h_6_5292_12
theorem j_6_5304_24 : span (Z 6) 24 5304 = true := @span_join (Z 6) 12 5304 12 h_6_5304_12 h_6_5316_12
theorem j_6_5328_24 : span (Z 6) 24 5328 = true := @span_join (Z 6) 12 5328 12 h_6_5328_12 h_6_5340_12
theorem j_6_5352_24 : span (Z 6) 24 5352 = true := @span_join (Z 6) 12 5352 12 h_6_5352_12 h_6_5364_12
theorem j_6_5376_24 : span (Z 6) 24 5376 = true := @span_join (Z 6) 12 5376 12 h_6_5376_12 h_6_5388_12
theorem j_6_5400_24 : span (Z 6) 24 5400 = true := @span_join (Z 6) 12 5400 12 h_6_5400_12 h_6_5412_12
theorem j_6_5424_24 : span (Z 6) 24 5424 = true := @span_join (Z 6) 12 5424 12 h_6_5424_12 h_6_5436_12
theorem j_6_5448_24 : span (Z 6) 24 5448 = true := @span_join (Z 6) 12 5448 12 h_6_5448_12 h_6_5460_12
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
theorem j_6_4560_48 : span (Z 6) 48 4560 = true := @span_join (Z 6) 24 4560 24 j_6_4560_24 j_6_4584_24
theorem j_6_4608_48 : span (Z 6) 48 4608 = true := @span_join (Z 6) 24 4608 24 j_6_4608_24 j_6_4632_24
theorem j_6_4656_48 : span (Z 6) 48 4656 = true := @span_join (Z 6) 24 4656 24 j_6_4656_24 j_6_4680_24
theorem j_6_4704_48 : span (Z 6) 48 4704 = true := @span_join (Z 6) 24 4704 24 j_6_4704_24 j_6_4728_24
theorem j_6_4752_48 : span (Z 6) 48 4752 = true := @span_join (Z 6) 24 4752 24 j_6_4752_24 j_6_4776_24
theorem j_6_4800_48 : span (Z 6) 48 4800 = true := @span_join (Z 6) 24 4800 24 j_6_4800_24 j_6_4824_24
theorem j_6_4848_48 : span (Z 6) 48 4848 = true := @span_join (Z 6) 24 4848 24 j_6_4848_24 j_6_4872_24
theorem j_6_4896_48 : span (Z 6) 48 4896 = true := @span_join (Z 6) 24 4896 24 j_6_4896_24 j_6_4920_24
theorem j_6_4944_48 : span (Z 6) 48 4944 = true := @span_join (Z 6) 24 4944 24 j_6_4944_24 j_6_4968_24
theorem j_6_4992_48 : span (Z 6) 48 4992 = true := @span_join (Z 6) 24 4992 24 j_6_4992_24 j_6_5016_24
theorem j_6_5040_48 : span (Z 6) 48 5040 = true := @span_join (Z 6) 24 5040 24 j_6_5040_24 j_6_5064_24
theorem j_6_5088_48 : span (Z 6) 48 5088 = true := @span_join (Z 6) 24 5088 24 j_6_5088_24 j_6_5112_24
theorem j_6_5136_48 : span (Z 6) 48 5136 = true := @span_join (Z 6) 24 5136 24 j_6_5136_24 j_6_5160_24
theorem j_6_5184_48 : span (Z 6) 48 5184 = true := @span_join (Z 6) 24 5184 24 j_6_5184_24 j_6_5208_24
theorem j_6_5232_48 : span (Z 6) 48 5232 = true := @span_join (Z 6) 24 5232 24 j_6_5232_24 j_6_5256_24
theorem j_6_5280_48 : span (Z 6) 48 5280 = true := @span_join (Z 6) 24 5280 24 j_6_5280_24 j_6_5304_24
theorem j_6_5328_48 : span (Z 6) 48 5328 = true := @span_join (Z 6) 24 5328 24 j_6_5328_24 j_6_5352_24
theorem j_6_5376_48 : span (Z 6) 48 5376 = true := @span_join (Z 6) 24 5376 24 j_6_5376_24 j_6_5400_24
theorem j_6_5424_48 : span (Z 6) 48 5424 = true := @span_join (Z 6) 24 5424 24 j_6_5424_24 j_6_5448_24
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
theorem j_6_4512_96 : span (Z 6) 96 4512 = true := @span_join (Z 6) 48 4512 48 j_6_4512_48 j_6_4560_48
theorem j_6_4608_96 : span (Z 6) 96 4608 = true := @span_join (Z 6) 48 4608 48 j_6_4608_48 j_6_4656_48
theorem j_6_4704_96 : span (Z 6) 96 4704 = true := @span_join (Z 6) 48 4704 48 j_6_4704_48 j_6_4752_48
theorem j_6_4800_96 : span (Z 6) 96 4800 = true := @span_join (Z 6) 48 4800 48 j_6_4800_48 j_6_4848_48
theorem j_6_4896_96 : span (Z 6) 96 4896 = true := @span_join (Z 6) 48 4896 48 j_6_4896_48 j_6_4944_48
theorem j_6_4992_96 : span (Z 6) 96 4992 = true := @span_join (Z 6) 48 4992 48 j_6_4992_48 j_6_5040_48
theorem j_6_5088_96 : span (Z 6) 96 5088 = true := @span_join (Z 6) 48 5088 48 j_6_5088_48 j_6_5136_48
theorem j_6_5184_96 : span (Z 6) 96 5184 = true := @span_join (Z 6) 48 5184 48 j_6_5184_48 j_6_5232_48
theorem j_6_5280_96 : span (Z 6) 96 5280 = true := @span_join (Z 6) 48 5280 48 j_6_5280_48 j_6_5328_48
theorem j_6_5376_96 : span (Z 6) 96 5376 = true := @span_join (Z 6) 48 5376 48 j_6_5376_48 j_6_5424_48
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
theorem j_6_4416_192 : span (Z 6) 192 4416 = true := @span_join (Z 6) 96 4416 96 j_6_4416_96 j_6_4512_96
theorem j_6_4608_192 : span (Z 6) 192 4608 = true := @span_join (Z 6) 96 4608 96 j_6_4608_96 j_6_4704_96
theorem j_6_4800_192 : span (Z 6) 192 4800 = true := @span_join (Z 6) 96 4800 96 j_6_4800_96 j_6_4896_96
theorem j_6_4992_192 : span (Z 6) 192 4992 = true := @span_join (Z 6) 96 4992 96 j_6_4992_96 j_6_5088_96
theorem j_6_5184_192 : span (Z 6) 192 5184 = true := @span_join (Z 6) 96 5184 96 j_6_5184_96 j_6_5280_96
theorem j_6_5376_108 : span (Z 6) 108 5376 = true := @span_join (Z 6) 96 5376 12 j_6_5376_96 h_6_5472_12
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
theorem j_6_4224_384 : span (Z 6) 384 4224 = true := @span_join (Z 6) 192 4224 192 j_6_4224_192 j_6_4416_192
theorem j_6_4608_384 : span (Z 6) 384 4608 = true := @span_join (Z 6) 192 4608 192 j_6_4608_192 j_6_4800_192
theorem j_6_4992_384 : span (Z 6) 384 4992 = true := @span_join (Z 6) 192 4992 192 j_6_4992_192 j_6_5184_192
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_2304_768 : span (Z 6) 768 2304 = true := @span_join (Z 6) 384 2304 384 j_6_2304_384 j_6_2688_384
theorem j_6_3072_768 : span (Z 6) 768 3072 = true := @span_join (Z 6) 384 3072 384 j_6_3072_384 j_6_3456_384
theorem j_6_3840_768 : span (Z 6) 768 3840 = true := @span_join (Z 6) 384 3840 384 j_6_3840_384 j_6_4224_384
theorem j_6_4608_768 : span (Z 6) 768 4608 = true := @span_join (Z 6) 384 4608 384 j_6_4608_384 j_6_4992_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_1536 : span (Z 6) 1536 1536 = true := @span_join (Z 6) 768 1536 768 j_6_1536_768 j_6_2304_768
theorem j_6_3072_1536 : span (Z 6) 1536 3072 = true := @span_join (Z 6) 768 3072 768 j_6_3072_768 j_6_3840_768
theorem j_6_4608_876 : span (Z 6) 876 4608 = true := @span_join (Z 6) 768 4608 108 j_6_4608_768 j_6_5376_108
theorem j_6_0_3072 : span (Z 6) 3072 0 = true := @span_join (Z 6) 1536 0 1536 j_6_0_1536 j_6_1536_1536
theorem j_6_3072_2412 : span (Z 6) 2412 3072 = true := @span_join (Z 6) 1536 3072 876 j_6_3072_1536 j_6_4608_876
theorem j_6_0_5484 : span (Z 6) 5484 0 = true := @span_join (Z 6) 3072 0 2412 j_6_0_3072 j_6_3072_2412
theorem z_6 : span (Z 6) 5484 0 = true := j_6_0_5484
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
theorem h_7_1116_12 : span (Z 7) 12 1116 = true := by decide +kernel
theorem h_7_1128_12 : span (Z 7) 12 1128 = true := by decide +kernel
theorem h_7_1140_12 : span (Z 7) 12 1140 = true := by decide +kernel
theorem h_7_1152_12 : span (Z 7) 12 1152 = true := by decide +kernel
theorem h_7_1164_12 : span (Z 7) 12 1164 = true := by decide +kernel
theorem h_7_1176_1 : span (Z 7) 1 1176 = true := by decide +kernel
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
theorem j_7_1104_24 : span (Z 7) 24 1104 = true := @span_join (Z 7) 12 1104 12 h_7_1104_12 h_7_1116_12
theorem j_7_1128_24 : span (Z 7) 24 1128 = true := @span_join (Z 7) 12 1128 12 h_7_1128_12 h_7_1140_12
theorem j_7_1152_24 : span (Z 7) 24 1152 = true := @span_join (Z 7) 12 1152 12 h_7_1152_12 h_7_1164_12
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
theorem j_7_1104_48 : span (Z 7) 48 1104 = true := @span_join (Z 7) 24 1104 24 j_7_1104_24 j_7_1128_24
theorem j_7_1152_25 : span (Z 7) 25 1152 = true := @span_join (Z 7) 24 1152 1 j_7_1152_24 h_7_1176_1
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
theorem j_7_1056_96 : span (Z 7) 96 1056 = true := @span_join (Z 7) 48 1056 48 j_7_1056_48 j_7_1104_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_409 : span (Z 7) 409 768 = true := @span_join (Z 7) 384 768 25 j_7_768_384 j_7_1152_25
theorem j_7_0_1177 : span (Z 7) 1177 0 = true := @span_join (Z 7) 768 0 409 j_7_0_768 j_7_768_409
theorem z_7 : span (Z 7) 1177 0 = true := j_7_0_1177
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
theorem h_8_36_2 : span (Z 8) 2 36 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_14 : span (Z 8) 14 24 = true := @span_join (Z 8) 12 24 2 h_8_24_12 h_8_36_2
theorem j_8_0_38 : span (Z 8) 38 0 = true := @span_join (Z 8) 24 0 14 j_8_0_24 j_8_24_14
theorem z_8 : span (Z 8) 38 0 = true := j_8_0_38
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 5 fT t → 10 ≤ t := by
  refine prove_base 5 247 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (1 : ℕ).testBit i.val, by decide +kernel⟩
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
