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
def fT : BFn 5 := fun x => (4149698527 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 28, 29, 30, 31, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 28, 29, 30, 31, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 28, 29, 30, 31, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 28, 29, 30, 31, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 28, 29, 30, 31, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 28, 29, 30, 31, 0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 28, 29, 30, 31]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2908a954, 0x8454aa422a552115, 0x2a908a9548454aa4, 0x22a57fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff], fw [0x3252cd99, 0x2966cc94b3664a59, 0xb3252cd992966cc9, 0x4b367fffffffffff, 0xe000000fffffffff, 0xfffc000000000000], fw [0x3c630e1e, 0x31870f18c3878c61, 0xc3c630e1e31870f1, 0x8c380000003fffff, 0xfffffff0000007ff, 0xffffffffffffffff], fw [0x3f83f01f, 0xc1f80fe0fc07f07e, 0x3f83f01fc1f80fe, 0xfc07fffffc00000, 0x7ff, 0xfffffffffe000000], fw [0x3ffc001f, 0xfe000fff0007ff80, 0x3ffc001ffe000ff, 0xf0007fffffffffff, 0xfffffffffffff800, 0x0]]
def NN : ℕ → ℕ
  | 3 => 11
  | 4 => 1442
  | 5 => 9761
  | 6 => 9409
  | 7 => 1351
  | 8 => 41
  | 9 => 1
  | _ => 0
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff3c503bd, 0xe5b62bc4c92d84b0, 0xa705c5d0720043e3, 0x6c738a98582155a6, 0x528809ed4cae132a, 0x4c86b58e3ce2e5cc]]
def HTl4 : List ℕ := [fw [0xb2379560ad759f7, 0xacf03500aa6298d, 0xa451f490a2b282e, 0x9ed9e3509d9df17, 0x99d83080978a813, 0x943c2b90926df52, 0x8eb165308d176fe, 0x8be62cf08b34f6d, 0x89c5b57087cf123, 0x8624c7908487da7, 0x843b4130828ba2e, 0x7f4169c07f1efef, 0x7e9f09307e9e126, 0x77ea3cb06f8d2fd, 0x639c33e06354d32, 0x605f8e60603938c, 0x5eae4d605db66b6, 0x5d83f0d05b0f4a2, 0x592a3d1055ac8fc, 0x54a98bd0512ee36, 0x50072de04ce9ccf, 0x437a62004322cfc, 0x3ca970b03bbef9b, 0x393cccc035db586, 0x327f78402eccb7d, 0x2d5a3f202b8d308, 0x2ad99ef02a975ae, 0x294b3f1024ad92d, 0x2364a8d01dba01b, 0x1691bc8013732cd, 0xe4d1510033706f, 0x1bc460000786a3], fw [0x182b52f81798ee24, 0x1773b55c1765ddbe, 0x172b2cee1722f90a, 0x16cf0cce16c5db69, 0x16b1c3b6162e1bd5, 0x15c5223a15c4d1a0, 0x156a61161553ad96, 0x154e1b991545b992, 0x14faf1d014f1783e, 0x14eff8f514df8fad, 0x14d9cb411467ec8f, 0x141c02e314089fdb, 0x13eefb5213ebf4b2, 0x13d5311f13c0ac5a, 0x1304066012c3ec13, 0x128c4aff11b3a3fd, 0x119a7be11194d65b, 0x11855a3e106caebe, 0x1031242f1017e617, 0xfefceb70fd04d83, 0xfcbfdaa0facb3e1, 0xf8b28e20f71d49c, 0xf4d326a0e9612f1, 0xe53c0130e37641b, 0xddc07fc0dd1bae4, 0xd6c18c20d1c78f2, 0xd111f010d09568f, 0xcf745400c99dc9b, 0xc526eef0c43766a, 0xc21179b0c1455c2, 0xbc79d470b997581, 0xb3f96440b23ccde], fw [0x242374d5241d4f94, 0x2418aab624099076, 0x23a2f1ff23923596, 0x237dc31623301ed5, 0x230fbf352308b081, 0x22d991cb2258d6fa, 0x223a1ac12235c48c, 0x2223ba93221a7a20, 0x217570a92175008a, 0x2170e1fd2141f3df, 0x213fe21520c52d0f, 0x20c0d15f204fb11c, 0x20113309200745a7, 0x1fdbec031f7977d3, 0x1f678f3d1f5608b9, 0x1f4a76861e1edd51, 0x1e0b1e331e0a9347, 0x1de0101f1d7ea12d, 0x1d31d3e21d2cb2ef, 0x1d171fda1cc914bd, 0x1cc0a56d1c6f401d, 0x1c66e3871c62ae3c, 0x1c0cdcb41bd5f891, 0x1baeee7e1b2d2ff1, 0x1a8a72911a874d1c, 0x1a58cf311a2924ec, 0x19bb0adc19831cc5, 0x196a9cfb19674a8d, 0x193ecadd1937ee64, 0x191c29f618f70bf9, 0x18cd4a2c1875bfc6, 0x186bc7eb186b8b4e], fw [0x2d78594a2d6aeaf5, 0x2c9d07072c839c0b, 0x2c13a0a42be5be84, 0x2be4fb482bc6dbe7, 0x2bb785892b7ac818, 0x2b5b28412b3415ee, 0x2b2347042ab59418, 0x2a879e5e2a6ec394, 0x2a56f7972a3c8eb1, 0x2a20bf222a1c3762, 0x29f5c9d8299a138e, 0x297c7e1f293fd92f, 0x292f2f60292279f4, 0x29119af928c47e5f, 0x28b34ac828aa68cf, 0x28793f7c286d05c8, 0x2833f5d82832e83a, 0x27fead0127f6b727, 0x27d9515127d5304c, 0x27c7df6d27b57d81, 0x279f83922770fdf7, 0x2720b32e27118eb0, 0x26e78b6f26cff311, 0x268818a72672a8bc, 0x2655de1b264d7f2b, 0x26432dba2627eccd, 0x25cae83a25a01702, 0x257fb2e225708292, 0x256d621925660180, 0x255c2c322546795c, 0x24b6c512248fb6c0, 0x2489be8324535b46], fw [0x3a806ac33a3b3b37, 0x3a1514153a02f2fb, 0x39d82261398395e9, 0x395412c138c79cc9, 0x389aed973874f855, 0x37e09d2137c464de, 0x37aa0845377df306, 0x3731bef5362247a0, 0x35dd2b3d35cb348f, 0x35a3b210358b301d, 0x356ccbb535311ebb, 0x34b6046a3491c302, 0x34772e6b342ffa1e, 0x340309a833a9a331, 0x3383909e33360b28, 0x3327a29e32e2e94c, 0x32d4e94232c2afb4, 0x329b794a329778c8, 0x3201b63431eea862, 0x31d4450131acb79a, 0x3198920d318a3308, 0x314f07a430e25cb0, 0x30d938c230cde94a, 0x30c7ad6030bbf402, 0x308bf10d30353837, 0x2fba12432f707274, 0x2f6e668a2f6839d4, 0x2f60806d2f3b7d7c, 0x2f0763b32ef2bb09, 0x2ee454622e4b6924, 0x2e46ea942e282606, 0x2e178bde2dc26c09], fw [0x4636ea284630264c, 0x462d0c31458d6c30, 0x4571b4cc4552f863, 0x452b0be54518cfa8, 0x450e02c644d89ace, 0x44a3cb334488fd23, 0x43d447a74359a592, 0x433eddd54322647d, 0x4312178542865dac, 0x42490274423f7844, 0x423e958141f95641, 0x41d5bd5b419c2a11, 0x41455c3d4116c164, 0x411194d24105c83a, 0x40daca9340d2cb37, 0x40bd3cb0407fbb72, 0x4077a9b8404b60c9, 0x403877e53f719053, 0x3f61b0843f548620, 0x3f229de23eef0007, 0x3eb796df3e7598bf, 0x3d9505f63d682bbd, 0x3d09ae973ccb608d, 0x3c9254313c5e445e, 0x3c4a96ec3c28214d, 0x3c2288013c150229, 0x3bf240113bd5d6e8, 0x3bbe7e963b9d6432, 0x3b6eab6d3b46e9fa, 0x3b3bc29a3ae6e4c0, 0x3ac20aa63ab87130, 0x3ab475d33a9c5f8c], fw [0x516714b6515503fe, 0x5109d98550f69064, 0x50960bf450648059, 0x504664324fe56fbb, 0x4fd977624fc98bb3, 0x4f87c9814f7bdec3, 0x4f1021c74eb859df, 0x4eb62fe34e77029c, 0x4e6273fc4dd06366, 0x4d9984224ce2a40d, 0x4ca5abf34c7e9b8c, 0x4c6450144c296dfe, 0x4bdbc8004bba4fd4, 0x4b84d0f04b70270f, 0x4b51e0314afc423f, 0x4ae266f84a8ca2ae, 0x4a7e60da4a655503, 0x4a5c55374a4e0b86, 0x4a0ab96249eec2d3, 0x499c5b25499890bd, 0x497eb910496e978c, 0x494e1249493a9672, 0x492a0722491ed022, 0x4917d9d448c16bde, 0x48a46cdd487e2798, 0x486d24a9485d364f, 0x482af8ab4822a1a9, 0x4808b5ab47fc1e50, 0x47bdc69d479a9c54, 0x47516326474b362b, 0x47203ebf46a4333b, 0x468ea3a046413b88], fw [0x5d5830d05d55faa6, 0x5cb2e7325ca2a40c, 0x5c93c5525b70e406, 0x5b41b19e5b3ed9cf, 0x5b0a8a715aff461a, 0x5ae9fd465acece1e, 0x5ac23c605abce7ce, 0x5a6f9c595a5e4b4d, 0x5a270e5c59ec3e28, 0x59ddff7259a9ac03, 0x5979f59f596a5065, 0x591fe76058fa0dad, 0x58e88fe858d745ad, 0x584650585833512a, 0x581ed12c57fe35e7, 0x57b3d3dd577022b3, 0x5705310256fed973, 0x56a6eef656a122f7, 0x5640941d5605f3b4, 0x55ebad3955cce620, 0x55aecd3754f808dc, 0x54e1ff7a54670a45, 0x544b360a54160a95, 0x540aa40a53daeda6, 0x53d6376b53d2fa51, 0x5367294653593b78, 0x5330e565531818e8, 0x530d379552316f00, 0x5220c908521633fd, 0x520f127b51dd1e11, 0x51c42a7b51becd40, 0x51a2b98a518e937a], fw [0x69b6c3ee6880defa, 0x686a46ca684e4006, 0x682c23ff681cc7bc, 0x6808d4e567ff8298, 0x67ed215b6761e557, 0x66ea856466964c66, 0x667430dc6663b7ee, 0x66605ed966380543, 0x65b8dc4165612a59, 0x650f8f7764fc7b48, 0x64e7ba01647185a0, 0x64280e246417bc8d, 0x63fd083263ebf784, 0x63e5a74663c8ad89, 0x637eab436376dbcd, 0x6347e10462e7f93c, 0x62e4bb1a62defd44, 0x62dded2562ccda9e, 0x62533aa361f9ff6a, 0x61eca04d61a1041d, 0x618fb45361810998, 0x6174a9856171e301, 0x6160312b60bb5a11, 0x6083e7c8605cbd90, 0x5fda7f315fab42da, 0x5f9fd4c15f7667b5, 0x5f281ee25ef9821a, 0x5ef6eb815ee78e27, 0x5ee728245e8a5e06, 0x5e88f1a65e6b4096, 0x5e3c22955e1f170e, 0x5dcda5665d65ec6f], fw [0x7369456772fd5733, 0x72f3063172d4ee0d, 0x72d2762172c1435e, 0x72b42550724dfefe, 0x722de7467216d7cc, 0x71cc407171988e96, 0x719238d27176f7e5, 0x7146f8c07130deff, 0x7112081270f0a0f8, 0x70c6772070bfbe88, 0x70b5e7f270b50c98, 0x70958474704c1eb0, 0x702a336e7009ad7b, 0x6fe6b2876fa6babe, 0x6f8c6d656f6c5aac, 0x6f589b8e6f57cc0c, 0x6f4a94e16f3b86a7, 0x6f14d0466eca6378, 0x6ec0a6656e67b751, 0x6e4fd5926e29cafb, 0x6dfbad9a6de28f7d, 0x6dca3d6e6da19a18, 0x6d6e1d4e6d5f16cd, 0x6cebe44c6cafe99d, 0x6c2013606bdf0722, 0x6bc9415b6bbb8455, 0x6b39f6516b2a6162, 0x6b1bb5556ac882eb, 0x6aa4405b6a864bb7, 0x6a682e9d6a645352, 0x6a5273966a436a57, 0x6a1b503169c21366], fw [0x7fa0e9657f6c2452, 0x7f54bfdd7ed19b94, 0x7e9c23737e78333a, 0x7e5a30467dea8462, 0x7dd786ef7dd11966, 0x7db0b0cf7d790c2a, 0x7d6102567ce79d25, 0x7ce28dd07cc6fd4d, 0x7c70bfea7c3fb21e, 0x7c26cda17c1fa615, 0x7c16c2747c0aca2a, 0x7bfe00e67bca1e9c, 0x7bb794707b9b8e2d, 0x7b1a9f7e7ae6e2b3, 0x7abf85177aa2505b, 0x7a9ff9347a96cbed, 0x7a7fcb147a4ac63f, 0x7a22a09b796696f6, 0x78f7e77a7889145f, 0x7884445b784ec86d, 0x7814110a7809086d, 0x7790c41b7764e318, 0x774c0a91773d6b0a, 0x76c56595768d14dd, 0x76885f4376832106, 0x767d6fb176673d65, 0x761888537564c548, 0x753aaa22750b62a5, 0x74cb893774aa41d3, 0x748ee447747dcf0b, 0x747c3e2d74601f47, 0x73e310ed736db1fc], fw [0x89af621989368948, 0x89352b6788cbceb7, 0x88b1984f88735581, 0x881e6980881b3463, 0x880ab9c487d6f182, 0x87c55ea18795094d, 0x876cd3f287062d29, 0x86fdf60586ec6f4a, 0x86e5811d86d0eafd, 0x866963a6863d3711, 0x8633e25185eb6aa4, 0x85eb35b485c7ca7c, 0x854fb372854d655c, 0x8504c46484ac849c, 0x84617c898434cfa0, 0x841769ca84054c7b, 0x83f55a7b83d34535, 0x83bc190f83a83103, 0x836f5039835ecba7, 0x8345b19b832fa839, 0x831e958f82a90ea9, 0x828b97a48272cb3c, 0x82673b11824ce488, 0x8207aac681e88d56, 0x81df13ee81ab7a92, 0x812c365581222e6c, 0x81177ff480f60817, 0x80d9ce0b80c0d976, 0x80bb54bb809f3f91, 0x809173bf803a3dca, 0x7fecc3717fc006d5, 0x7fbc418a7fb88388], fw [0x93d20ffb93a833ac, 0x93a5d9a49385fef9, 0x934f34ba9330c542, 0x92e9a76c92d518cc, 0x92c1988192add963, 0x925d8f16925935a0, 0x91e1ca8991ba08b6, 0x91ab4002919b0130, 0x919708099185f540, 0x910da82c9107abd0, 0x90b546e490b52692, 0x90a2037b908d74db, 0x9080b148906e1297, 0x9049f84b901130f3, 0x8fac274a8f955e42, 0x8f28b1d68eeeb3d5, 0x8edaa98f8eadebd7, 0x8e96f2288e8a525f, 0x8e63755e8e4fb640, 0x8e4918c58e32e8bd, 0x8d7c23ac8d51fc4a, 0x8d3410ae8d049f6c, 0x8ce72aa38caa05d7, 0x8c9467558c6647e6, 0x8c42c2908befe808, 0x8bd02f3b8bb46b05, 0x8ba7893f8b7ccf58, 0x8b30d3828b10203a, 0x8aeea5548aec6cbd, 0x8acf0a9e8abf7a31, 0x8a525db58a4f95e3, 0x8a06a1f789bf9d9d], fw [0x9d239dc59ced3d3f, 0x9ce19f149c722615, 0x9bdeb7d79bc301c3, 0x9bbb2be59ba301e3, 0x9b67e2e39b5ff5c4, 0x9b58496a9b423755, 0x9ae22fd89ae0e9d0, 0x9ac1e85a9a9cf86d, 0x9a5bd3c79a5a1d68, 0x9a09a23a99d8a64d, 0x99d24c5a99c205c7, 0x9984713c996ac1bd, 0x994da6fd9913b5d7, 0x989c5cd7989a8be7, 0x98940f529892e4db, 0x9888af659818b278, 0x97b0fa5f97957a4c, 0x9779db1397787916, 0x9748452d9724fd39, 0x96f28e4c96d7ee4e, 0x96bf322796af2e81, 0x967953b09653fc44, 0x964fc2e196410b74, 0x96317210961ee446, 0x95d65bd895c1ae62, 0x959f411d957a3bb8, 0x9555775795502ac6, 0x94fac7d394efc423, 0x94b34d3494a3035a, 0x947d9dc5944ecb18, 0x940a4a6d94081ef0, 0x93e9ce1f93e820be], fw [0xa70a2d1aa6b684ce, 0xa6aeb2ffa6a00d5b, 0xa68a74bca66e9d3d, 0xa66256c2a6384c16, 0xa622978fa607606e, 0xa5f82ad4a5e487d1, 0xa52b034aa508ee04, 0xa50449c8a4e28556, 0xa4de8118a49b4ec8, 0xa495332fa48c5da2, 0xa47bcb90a4691124, 0xa441df56a43894a2, 0xa404c19fa3e570ac, 0xa3dd4a2da39ce3e0, 0xa39b8bc5a367ca11, 0xa310acf4a226c2eb, 0xa2078a7ca1cb84a9, 0xa18345a1a1482c43, 0xa13fc237a139bddf, 0xa12f95daa10405e4, 0xa0f138f2a0bdd994, 0xa09eb8fca05594ab, 0xa039136ca003ad3e, 0x9fee0caa9fd89544, 0x9fd094039f7ee040, 0x9f7cf64e9f6c50e3, 0x9f5553709f34e130, 0x9eca092b9eb514f3, 0x9ea2a74b9e425d6c, 0x9e1eb7089e036432, 0x9dbf4f3f9dab024e, 0x9d5d1bc19d2e8fb5], fw [0xb282eeeeb21c886d, 0xb215a795b2143ee8, 0xb1fd03e0b1e0c21e, 0xb1c33bf4b1aa7ea2, 0xb19def7eb117e0f2, 0xb11082a1b0fd5bcd, 0xb0ee7f5bb0841910, 0xb083495ab07d0ff2, 0xb048bc83b019061f, 0xafe9a52aafcc9af7, 0xafab67bfaf991e2d, 0xaf984e44af563161, 0xaef9040daee560d8, 0xaed261aaaeb2e8ce, 0xae90ead2ae6f8779, 0xae47b307ae3ba569, 0xad931c77ad5eb100, 0xad50aa53ad3a8f95, 0xad05aa3bacdf4754, 0xaca298d2ac88e6ff, 0xac7328cdac1e162a, 0xac0a6529abb9f73c, 0xababc8a8ab8b8207, 0xab70c8c2ab42ab61, 0xaab51b15a9e48cda, 0xa99215dea91cb07e, 0xa913c190a8fb0770, 0xa8bff095a8bfd988, 0xa8bcb405a8908451, 0xa87dc644a848aec4, 0xa7f4147ea7d238f7, 0xa771a452a75091f5], fw [0xbf2611b5beaa4c4d, 0xbddf1c96bdde1c2f, 0xbdd70101bd7cf25e, 0xbcfab5debc98f889, 0xbc694225bc2f98ae, 0xbc135aa7bc11c7eb, 0xbbf79129bbed3a7a, 0xbb9b8bc8bb7e1fcf, 0xbb3059cbbaf7ae96, 0xbaf5c5d6ba67be09, 0xba146ffcba0a8df1, 0xb99213aab98709bc, 0xb951c7f1b8e66a21, 0xb8d2c417b8ae21e5, 0xb8a6526fb88550cc, 0xb85dec03b7ecbdab, 0xb7c2ea00b7addc34, 0xb770e56fb73ee82f, 0xb6fbce10b6b27526, 0xb68b2026b685d395, 0xb681707bb6727615, 0xb66f93c8b66526d5, 0xb655372fb63ee541, 0xb5b64cd9b5b35e6a, 0xb595c634b573b093, 0xb56a5b49b5442328, 0xb5288cc2b4e3ce04, 0xb4db3315b48468d1, 0xb3f74150b38e7db3, 0xb34e8db0b347b404, 0xb2fb20b9b2e54dee, 0xb2e0e8d1b29c2a13], fw [0xcc06d40dcbe723d9, 0xcbdc21d1cbca85de, 0xcbc49e65cbc309ef, 0xcbaa7325cb96b407, 0xcb57d19bcb46f72e, 0xcb017fdbcaa2e35a, 0xca876deeca7d7294, 0xca496a5fca2b8faf, 0xca0855e7c9f9c765, 0xc9bf9126c8fcc96a, 0xc884e570c8160865, 0xc813cb30c7fd15b7, 0xc7e55c57c7a6b697, 0xc79482e6c77fcccc, 0xc7541d18c733710b, 0xc6a864cac6780f55, 0xc645cb3ec5f7ac0e, 0xc5e50841c5ddaf8e, 0xc551b78bc536e80c, 0xc4b8bf0cc4a74cfe, 0xc42c0fbcc3eb620c, 0xc39dd385c38af4cc, 0xc3684b3dc3650b1f, 0xc2fdf398c22f9ba5, 0xc1f6f4bac1f6125b, 0xc1f38263c1cc7ac9, 0xc1bfce2ec190eeb7, 0xc167936bc1073f1d, 0xc08b8e06c08b1e84, 0xc08afc3fc0659356, 0xc055d46ebff0133a, 0xbf37b57cbf261f2f], fw [0xd6cbda70d6cb6f03, 0xd6c3f6b5d696d0c4, 0xd679cbf7d660b914, 0xd5a4af6fd54391ac, 0xd527cb62d4f7f826, 0xd4ce7d83d4aa791c, 0xd4a7c37fd4a50a2e, 0xd48994e2d484367f, 0xd4747b8ad45b9f1a, 0xd4031af1d3f0e9d0, 0xd3deefa1d3d49de2, 0xd386ada5d33259f6, 0xd329df45d2e02771, 0xd2c98529d297288d, 0xd245a862d1fa6b73, 0xd1c82b32d1c4ffc7, 0xd1bc0951d1a49679, 0xd175541ed13a40cc, 0xd0f83b35d0bb64f3, 0xd0ba56a6d04bf116, 0xd044a1aad00032e8, 0xcfee5c1dcfe8e81a, 0xcfe5b0adcfa6e2ca, 0xcf5fa2fecf321f01, 0xcf01067dcee2dc0c, 0xced3fe24cea818ed, 0xce4c8b68cd7e3f0f, 0xcd223186cd1ab8e3, 0xcd021aacccfdd701, 0xccf32511ccd39ced, 0xcc910e50cc8665e1, 0xcc6c5051cc1ab90c], fw [0xe28646c7e273dc73, 0xe205e2f5e1c51be0, 0xe1932826e0f36a8e, 0xe0c3957be0a2bf59, 0xe06d5e4be0543bb3, 0xe04364f4df91619f, 0xdf8ce51ddf806618, 0xdf4097eddf07ec7a, 0xded1b405de645264, 0xde3419cdddf8c547, 0xdde63225dd680221, 0xdc9c5137dc8a7b24, 0xdc740d10dc4d1608, 0xdc2e6604dc239f2f, 0xdb06d2fedaa6a873, 0xda935da1da920ee2, 0xda8f9e8ada5e9697, 0xda4efd7dda29b4a7, 0xda289cdbda1c12f0, 0xda0f31dfda097374, 0xd9ece088d9e2f408, 0xd9dd6bd1d9dbfb3e, 0xd94d179fd93b8c11, 0xd9153ebbd8c16fe8, 0xd8a6bb46d88dd538, 0xd85fd4cbd853aa84, 0xd80e2387d8071dcd, 0xd7efb057d7c0b418, 0xd7a7cd36d7a53c97, 0xd73c49a9d71df9d5, 0xd6f21d0dd6f17f42, 0xd6f05369d6ecc91a], fw [0xee03ca78edc40db9, 0xedc33679edba2d37, 0xed5e42a7ed4efb97, 0xecf9a1f5eceed361, 0xecebeea4ece01bf4, 0xecd08290ec5afd28, 0xec48cee1ec010a85, 0xebbd16bdeb9ddf7f, 0xeb87cd69eb4a44ea, 0xeb2fd00deb0906fd, 0xeafd198cead05a28, 0xeab2ba9aea87313e, 0xea3ab5d9e9ac2a93, 0xe9996760e9817d0f, 0xe974294ce9613b76, 0xe94fc734e8edbdd7, 0xe8d27fcee8c9237b, 0xe8b5759be880db09, 0xe8550a8fe78211b2, 0xe7486dabe73ef4c7, 0xe7199785e70d2317, 0xe6d3ff07e6a11fdc, 0xe65c8ae5e634fe2a, 0xe61a0cd6e6015fc6, 0xe5935193e55c0371, 0xe548019ce4ffa45e, 0xe4d37c54e4be57d6, 0xe49cb215e3d3212e, 0xe3aaec6be33377d5, 0xe32a87c3e329b10b, 0xe2e48564e2b5023c, 0xe2ade0bae294ee37], fw [0xf8dd7605f831a1b9, 0xf7e11a5cf7d8ce5f, 0xf7d7f217f7665439, 0xf74ac536f7492af6, 0xf6f63b09f6f2cce7, 0xf67daf02f637ef54, 0xf621a4a7f5ed5036, 0xf5e2b08af5d3f1b0, 0xf5c2f522f5903295, 0xf528fc38f4f87301, 0xf4f2a0def4e05f16, 0xf4d99160f4b431ae, 0xf48f7ea1f4480568, 0xf4355fc8f3ccd15c, 0xf3c1ee6af37b5131, 0xf36ba8ddf36b963c, 0xf34fc820f2fdd401, 0xf2fd4aa0f2fc209f, 0xf2d69f2af2aafced, 0xf29e11bcf1caef20, 0xf18e433ff17a4a79, 0xf168dc82f12404ec, 0xf0fb8bcff0e11bd3, 0xf0a48b8ff0836028, 0xf04d5729f04cdc27, 0xf03d67bcf0315b7e, 0xf0263796f0067bc6, 0xef985059ef97d9a3, 0xef82d16eef67b58f, 0xef603b82ef27bfe5, 0xeecbc348eeb3e7de, 0xee178996ee04baae], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffbbc0feff2dd59b, 0xfefe0dbafedb8a35, 0xfe7780cafdefa275, 0xfde532e9fdd1fa06, 0xfd6b9385fd640ed3, 0xfd6040c8fd3bdd21, 0xfd29853cfc95b34c, 0xfc95426afc839851, 0xfc7c4850fc43efb3, 0xfc41c5b7fc17b2f0, 0xfc0eac7cfbfc2b0e, 0xfbd3165efbcee5af, 0xfba8e859fba7fe84, 0xfb2b6e22fb2519f6, 0xfb0821a4faf3544c, 0xfaf32d6cfac15b6d, 0xfac118a5fa027b9f]]
def HTl5 : List ℕ := [fw [0x1ed951101eb227b, 0x1e5da2b01e4a149, 0x1d9af2701d84387, 0x1d6c75401c85075, 0x1aa2418019410b2, 0x18f4b710181de51, 0x17630c6017317e4, 0x16c2e11016b2510, 0x1619d1d01583be9, 0x15353fd01459842, 0x13f1d5e0137eb8e, 0x13762bd012d8263, 0x1159f51010c93a3, 0x10254b7010116df, 0xef674100e4d151, 0xe3e5a000de6091, 0xc8bd2600c4af06, 0xc3912e00bed6ac, 0xb5a43000b52f1c, 0xb4098e00b29575, 0xab49c400a7acff, 0xa4907d00a20ee1, 0x9201e7008dd6d0, 0x7a30a7007972c9, 0x75dab3006f52ad, 0x69dd2e005b7a2c, 0x4ea7eb0048f2c0, 0x470a00003b6d3b, 0x399ca80030b28b, 0x26b37d001ce36d, 0x11e898000d4288, 0x356630000fac0], fw [0x38fe5db038abd7d, 0x372c0a103722fff, 0x36cbdf5036a2589, 0x368845e0360b7f5, 0x348bad003438b09, 0x33ff9fb033cd056, 0x32ef3ba032856d9, 0x32843360323adbe, 0x31f6d7c031de988, 0x31d6116031a8566, 0x319d4b603193ff7, 0x304e88402fd7b33, 0x2fb86d802f889ac, 0x2ec65f702ea280d, 0x2e9b2d202e2361f, 0x2d8e4db02d19567, 0x2c024fd02bfd795, 0x2ba482102b5272e, 0x2ad4b1802a8ce30, 0x2a6a20802a372a2, 0x2a332a4029d1027, 0x29a8b0a029a4066, 0x289e3700283999e, 0x283112c027c9770, 0x279041d026454f3, 0x24fd823024ad92d, 0x24919ac02487b9e, 0x2477c3e023f9872, 0x236a2820236525d, 0x229d52e021d84b2, 0x20d6d70020b1af1, 0x1fe43c401f7b45c], fw [0x52e24f1052cdc44, 0x526e049051eed32, 0x51e705b05130a4c, 0x5107b77050e3661, 0x5043e910501ec12, 0x4fc49e804fac032, 0x4f0037c04de7cf8, 0x4d5d45104d2eac5, 0x4d2558004c7c366, 0x4c6e9e104accb0e, 0x4917ff9048aca01, 0x480cb00047d9578, 0x47a106404777c0c, 0x46e56f4046a98b8, 0x4669fb50452d14f, 0x44789c604464570, 0x441918e0440a025, 0x43e2608043d8bff, 0x433caa804329007, 0x4265f8304232e43, 0x42145830403b0c4, 0x401725903fe403f, 0x3f1c80903eb1ef4, 0x3e49e6a03e203a4, 0x3e0562803dd7b31, 0x3d8e52a03d202ee, 0x3c23a0f03babbd5, 0x3b937d403b81d04, 0x3b121a003ad7625, 0x3ac288e03a9410e, 0x39d4a0503939b76, 0x393927203930786], fw [0x6ba7a1406abe9f4, 0x6a83b70069f42e6, 0x69af26106953062, 0x6852ff00677b95d, 0x66d67ec065f1bb4, 0x65eecf50654c853, 0x65425e0064e54e7, 0x64e4759064da14e, 0x649459e0649164a, 0x6392a160632455b, 0x62ebb32061ec431, 0x619eeff0613b4b4, 0x611ccef060f2518, 0x603938c0602f950, 0x5fce4cc05fa52f3, 0x5f983a605f902c4, 0x5f3cc7f05ef807a, 0x5ec4a0505e8da32, 0x5e8871f05df6f0e, 0x5d8255b05d27647, 0x5d0555405d02e9a, 0x5cb35a705c655b6, 0x5bcfc1d05b3f76f, 0x5b0f51605a96685, 0x5a47ba30599a748, 0x592615705914ec4, 0x5903bb2058fb9e6, 0x58474470574d1e6, 0x570b38e056e0f2d, 0x55b903005534bb2, 0x5451f2405402d9d, 0x53f9cfb053409e8], fw [0x851916208487da7, 0x84488bd084026c7, 0x83e4f9b08307e23, 0x827069b0820f159, 0x81a1a38081773a7, 0x80f44c3080c30cc, 0x809dfcc0804a00e, 0x8038b8307fd6adb, 0x7f6b8d307ef499b, 0x7e9e12607e7e334, 0x7e49ceb07e14b39, 0x7dfb7b307cc4395, 0x7c66fc007c28f00, 0x7bf66ee07b2c4f9, 0x7accdb507ac978f, 0x7a181bc079b3cf4, 0x79721c70783bdec, 0x7745b9f076ce8a0, 0x76c2420076424c4, 0x75b6eb1074aed60, 0x744c68d073d8fa1, 0x73b44a307360c0b, 0x7352e47072dee56, 0x728edf607202af2, 0x714b826071114ff, 0x7080f1b070319c5, 0x6fde4e806f9563c, 0x6f8ec4406f53255, 0x6ee193106e9d7b4, 0x6dc5fc106d36014, 0x6cebe6e06c13f52, 0x6bf2e5506bf1ffd], fw [0xa1421bf0a0baeaa, 0xa094b290a06dafa, 0x9ebcc0609eaff1f, 0x9e6df8c09e055f1, 0x9dbc50209d63f12, 0x9d402dd09cff2cc, 0x9cb61dd09ca3135, 0x9c0081a09bb828a, 0x9ba00f109b7cf53, 0x9abe91409a37112, 0x99e138e099204b5, 0x98f7c85098a4a8d, 0x97e4369097a1ab7, 0x97091e7095c5c17, 0x9556512094fb30c, 0x93bd52b093245af, 0x928db540926e800, 0x9211ac90918e38a, 0x916625f09092d82, 0x8f372dd08eea5d7, 0x8ecba5f08e97ee1, 0x8dd84fa08d0d1d1, 0x8cf38c208cdade9, 0x8c86e1808c2877a, 0x8c0f77b08c04127, 0x8bfd6e808aabe50, 0x8a4b6bd08a1c3cc, 0x8a12756089ec348, 0x89bc9d108973ffa, 0x895f8d8087e1358, 0x8765f2308732aab, 0x85e300a08585329], fw [0xc030e590bfff8e2, 0xbfb1cfb0bf11619, 0xbe1bfbb0bde525a, 0xbcfc3500bc42795, 0xbc3133b0bbf8f56, 0xbb648010bb3875d, 0xbb0e21a0bb0610c, 0xbaaab110ba3303c, 0xba0d1af0b989586, 0xb9705350b964e57, 0xb939f130b8c4292, 0xb82b81f0b813a4a, 0xb6e8bf10b6a8bef, 0xb69f45b0b5b3acb, 0xb588b380b56eba2, 0xb3d07f30b39b0e1, 0xb3913d70b34909b, 0xb3308570b2d5854, 0xb29216b0b209620, 0xb1f02100b1a8c50, 0xaf24ee20aee75bf, 0xae90d300ae4a071, 0xaceed9b0abb3627, 0xaa323990a9dd708, 0xa94e1bf0a92d577, 0xa8ddbd50a7e8167, 0xa748bb30a6b87f4, 0xa65cd400a55855f, 0xa53e8af0a5183bd, 0xa4b976a0a3f3951, 0xa30a8c50a308f8d, 0xa20040a0a182aff], fw [0xdc310b10dc15e99, 0xdbc6a170dbb5c79, 0xdb1984c0dac3bf0, 0xdabbf560da34d97, 0xd8721400d81700f, 0xd80b7c80d7f2b66, 0xd79677b0d7758a9, 0xd75464c0d671814, 0xd5053ac0d49ce34, 0xd4550380d3df1c0, 0xd3b81fc0d27f7d1, 0xd2572500d2418fe, 0xd1ffd2d0d193fb4, 0xd0dfebb0d0c245c, 0xd0ba0540d0a8393, 0xd01aa7f0cf3448a, 0xceae7800ce4a85b, 0xcd5e0f20cd1c535, 0xcc80e180cc62558, 0xcc13f480ca9276d, 0xc9a00590c9872ce, 0xc8ee1cf0c8be1c5, 0xc784cb60c76d27a, 0xc6fffae0c60b1c0, 0xc5e14d70c5bc5b0, 0xc5867500c579e26, 0xc50ef1a0c50302a, 0xc4791180c3a4e43, 0xc34f4d00c339e12, 0xc2978910c24e30c, 0xc202b2d0c108ce6, 0xc0f7e9b0c0a8b39], fw [0xf7e3e170f763c13, 0xf60e3a50f5f120f, 0xf5541540f539162, 0xf52c56b0f521846, 0xf50fe090f4d51e0, 0xf44c5a50f4207dc, 0xf2a9bee0f2a6f33, 0xf254f450f1efaef, 0xf1cf53b0f1b13a2, 0xf1297b70f0fb209, 0xf0f81250f04f25e, 0xefa24c40ee4a90e, 0xed88e760ed6da72, 0xed573390ed284c4, 0xecd76890ec6df32, 0xebeb36a0ebb3f21, 0xeb7a39f0eb3fb36, 0xeb04bb30eb03ac4, 0xe9a0f380e8d1962, 0xe8c88c80e87f468, 0xe85dd2e0e838866, 0xe787e9a0e6fbd9a, 0xe66ebac0e5dd3db, 0xe5cb3390e58e398, 0xe4cf29e0e4be836, 0xe41c6100e3a9a0f, 0xe32dd0e0e2a7e4a, 0xe19f5e90e176741, 0xe01b3bb0df678b8, 0xdde15810ddc9d59, 0xdca312d0dc8de3b, 0xdc63dfc0dc356c9], fw [0x1134016111253bae, 0x112032671106a21a, 0x11033c5710ff0817, 0x10f6713710f11f6a, 0x10e6de1510e2e3b7, 0x10e0f22c10d42cb9, 0x10bc8a2d10ab4c79, 0x10aa628710a08789, 0x109718d2108f5d18, 0x108997e31087e158, 0x1087844f10835c4a, 0x107b86031079b2c5, 0x1079110710723771, 0x107171ca1069aa3f, 0x104c67b7104ae80a, 0x1044b9d11042c5d2, 0x10428d53103e0857, 0x101a4b4c1010129d, 0x100ff8fa100f949c, 0x100ebe4c100ddcc9, 0x100cabce100afaba, 0x100a9f880ffff119, 0xffebb680ffdeb6e, 0xff83b580fe73a92, 0xfe1118c0fe03eb7, 0xfdf6bd60fd05dc6, 0xfcf20b70fce1bd1, 0xfc914000fc0a8e1, 0xfbb60af0faa950d, 0xfa0dfe40f93aaf8, 0xf91198d0f8ed297, 0xf7fd8410f7f3c76], fw [0x12f5a9a112e1956b, 0x12e16bef12dbd481, 0x12d0c25212c97888, 0x12c5b37c12c27222, 0x12b72fe71296ca03, 0x12928bfb1289f729, 0x1274047912674bae, 0x125524a3125509f5, 0x12524379124f9717, 0x124cfebc124149f6, 0x123fdf49123bd7f9, 0x123b912b12352e49, 0x12291ff4121da9d3, 0x121a3cc31218a587, 0x12151df51214df01, 0x1212d3cc120d6ac6, 0x1204b2e612009032, 0x11ef047411eb904e, 0x11d9881411c90d94, 0x11b4488711afeb87, 0x119ebd54119c14e3, 0x119b3553119a8ed7, 0x119a8c411194d65b, 0x1192cace1189abcd, 0x118359e91181d943, 0x117ef41111789467, 0x117600d6116e7ca3, 0x116e32c3116d6f87, 0x116a7113115e8689, 0x115b4a9c115ac256, 0x114f70e91146aeb2, 0x113f4cdb113e1e03], fw [0x1454ec5714509ffa, 0x144c56d7143e8358, 0x14374bff14361a04, 0x14337b72142e5e70, 0x1428f08d1417db4b, 0x13fe18e313fd52ac, 0x13fbec7813f8f125, 0x13f587dc13f376f7, 0x13f2f6d913e5d11d, 0x13e5303213de7d61, 0x13d5bef913d3dd63, 0x13d2568a13d17f1d, 0x13cf5ed313ce6307, 0x13cc212113cafdda, 0x13c7d50013c3e1e5, 0x13b3c07a13b09a45, 0x13ae9ee713a42821, 0x13a1f8c3139cda4b, 0x13984903138debf1, 0x1386399e137ba552, 0x137826f91373fd9a, 0x13718eff136cae35, 0x136504f31359d763, 0x1352d233134d9b81, 0x134c9e4a134ae048, 0x1334fe461333732f, 0x132c00d21327c1ce, 0x131db6841314d38f, 0x1314940e1313b3f7, 0x1310de4c130e2800, 0x130c4be213069666, 0x1300cd8912ff26f4], fw [0x15bc8dfd15bb558f, 0x15baff4115b45226, 0x15aca8e415a17b54, 0x15a03621159fc386, 0x159b19b2158329c2, 0x157923c41577c455, 0x1571d55e156f65bf, 0x156e330715640891, 0x155b58ed1553a69a, 0x1548667b15478970, 0x1540b38f153d62a5, 0x153b33041528f6d3, 0x151ca3c215149454, 0x15147035151344f9, 0x150902b015050c46, 0x14fbc43614f8e6b3, 0x14f3cd8914f363b3, 0x14e9a0eb14e67b28, 0x14de795714d9b012, 0x14d5f2d214d1d651, 0x14c87b7d14c3de12, 0x14c26f2614c233b4, 0x14b4d80c14a2ffb2, 0x14a1689d1499c6b6, 0x14936758148fd7f2, 0x148a59d1148218e6, 0x147fb3df14799694, 0x1478bd621475753d, 0x146bda19146b4bc5, 0x1467290514654dc4, 0x145a77bd145a3450, 0x1459d2a41458009e], fw [0x17d7dd5617d44277, 0x17d23e8617cf7bc3, 0x17ce0afb17c443c4, 0x17bf3f5817b7e641, 0x17b6595917ac5df5, 0x17988da7178b9ded, 0x178836d91773b55c, 0x177220b21770c90d, 0x17655711175cb940, 0x17526a0a173cbd1e, 0x173ca3fe173b5673, 0x17352bd9172b2cee, 0x172770661721064c, 0x1715f70b171508cf, 0x170550381704d1d3, 0x1702c0711700a282, 0x16fe036d16fda105, 0x16fbd0f816e3f3a1, 0x16d77be316d56ad2, 0x16cf0cce16c13a85, 0x16a9bebc16a915ab, 0x169f935416936567, 0x168e9ed51689cb4f, 0x16794b1a166733b2, 0x1661ad01165bf3b7, 0x1656b214164c81d2, 0x1645983c163b1ae8, 0x1630250316262152, 0x161ea4be1619230e, 0x161410c31611b6d2, 0x160b85d615f83e36, 0x15cdec4215c9f7ee], fw [0x19653e581961057d, 0x19502c4e194d22d0, 0x194c727f1945b2a7, 0x193f67d0193a2536, 0x19359a3119343ced, 0x1932166e1923af92, 0x191a6d9b190bb62e, 0x190a0548190929b6, 0x1905e3cd18fdca45, 0x18fc1cca18f88b55, 0x18f6a30b18f65a46, 0x18f1d6fb18f0b99c, 0x18ef555518ed8aff, 0x18e6e98c18e0d3e1, 0x18e0c01218d7dd89, 0x18d0d5d618cd4a2c, 0x18cb4c3a18ca645d, 0x18be7f6718b22295, 0x18aba64318a31e1b, 0x189ef35c1892608f, 0x1891e3d11888eefa, 0x1885fbdb1881da73, 0x18799c0518763bb4, 0x1875bfc618741831, 0x1869d4f9185d5d81, 0x1857385b183aecd1, 0x18374647182e6625, 0x182c862a18275acb, 0x1826b6b91825e8fd, 0x181fed07181b2ccc, 0x17ee9f1017de4c63, 0x17dce9a817d8c4e4], fw [0x1abf44c31abe283e, 0x1ab992fa1aaf0b4b, 0x1aa764221aa20ba8, 0x1a953bca1a926e2d, 0x1a8ee1591a8a71b1, 0x1a876ef71a7ef7d8, 0x1a790f8c1a6790f8, 0x1a6575691a547e75, 0x1a4f8c361a4323d0, 0x1a41d62d1a3c225a, 0x1a3872731a36d947, 0x1a3463051a2d2d2d, 0x1a241c101a2301f1, 0x1a1f81471a1c8627, 0x1a1ae94e1a1a3741, 0x1a18f1ec1a1858f2, 0x1a04f10519fa98a0, 0x19f882d319ede822, 0x19ecd6f919ea397b, 0x19e667e719e45796, 0x19d5342019cfeb4e, 0x19c23ef219c139dc, 0x19bfa7c219b86e5d, 0x19add01b199e0451, 0x199cde44199781b9, 0x198b7de7198b62d6, 0x198a68b21989dce1, 0x198447ef197e4cf3, 0x197d4212197c94ee, 0x1975db331971f06c, 0x197149ab196f1457, 0x196a9cfb19665d71], fw [0x1c4f87631c4f1890, 0x1c489f341c4026c4, 0x1c2a0a691c28f4ae, 0x1c1cb32d1c136d3e, 0x1c0cd7a61c070dfa, 0x1bfc06071bf42286, 0x1be43d071be2f02b, 0x1be1728e1bdaf6a5, 0x1bd747221bd1dc33, 0x1bc79e641bb934a5, 0x1baf1f311baeee7e, 0x1bac884c1baabbdf, 0x1b9632451b9567d5, 0x1b8b17db1b862f7e, 0x1b8306111b785eb6, 0x1b66d0a41b667bcd, 0x1b65fccc1b659f7c, 0x1b5cac461b535a1f, 0x1b4f5c781b4ee69e, 0x1b4e8ebf1b49baed, 0x1b470a6a1b41b40c, 0x1b402f461b3858dd, 0x1b3466e61b2e3c71, 0x1b2d2ff11b2c7b5a, 0x1b2c264f1b286403, 0x1b13a45c1b111ef2, 0x1b0556d51b01e9a1, 0x1afdfd931af4a83f, 0x1aec44d81ae92068, 0x1ae8a88f1adeb005, 0x1acd9fcc1ac80e40, 0x1ac77d171ac41007], fw [0x1e11cad81e091c42, 0x1e06111e1e04b53e, 0x1e0266e61e000e8d, 0x1dfd6c941dfbef9b, 0x1df8ebca1df661aa, 0x1de2cbce1de1b680, 0x1dd460831dd06c6b, 0x1dc4c8061dba9728, 0x1db6db691da4eeae, 0x1d9819041d968a8f, 0x1d8bff6a1d7ad2a7, 0x1d6713891d56e376, 0x1d546b581d4e568b, 0x1d4cd91d1d3feeb5, 0x1d3d4c871d354afb, 0x1d33e8c91d327c84, 0x1d2cf11e1d261e5c, 0x1d186d361d15ad5d, 0x1d0f21081d0dd31e, 0x1d0667451cfdd0c7, 0x1cf6af3c1cea0cb5, 0x1ce41efe1cdceca1, 0x1cd1edaa1ccb423c, 0x1cb5b2191c9f295b, 0x1c9ce8e31c9921ac, 0x1c887e901c876c37, 0x1c7e50201c7d06c6, 0x1c7c0c541c74d11e, 0x1c7342dc1c732e74, 0x1c6aa5e21c5d93c0, 0x1c5d47ec1c5ac70f, 0x1c56b3c91c51b766], fw [0x200b4f2c2008df02, 0x1ffcc80b1ff81423, 0x1ff7a7e21ff6eeb0, 0x1fe8abbe1fe69062, 0x1fe5c0d11fdd9d3d, 0x1fdb0d621fd065e3, 0x1fcad9901fb0976a, 0x1faf237c1fa2ce8f, 0x1f9f4d901f9c0f49, 0x1f95fa7c1f912dd3, 0x1f8beab61f8b673a, 0x1f85dbd41f8575e1, 0x1f7977d31f708d7b, 0x1f6a0f7b1f5efaa1, 0x1f5be7a01f53c6c4, 0x1f522dee1f4e9e91, 0x1f44743c1f2fe843, 0x1f2bc2ef1f2115d2, 0x1f16a2621f0d06b6, 0x1eee38eb1ee873c4, 0x1edaaf871ed5f210, 0x1ecf10281ec4aab7, 0x1ec384931ebc7974, 0x1eaa80771ea9b82d, 0x1ea6e6d71e9e57ba, 0x1e96bc811e949fbd, 0x1e91a5341e8626b7, 0x1e7c13061e617fa0, 0x1e616dd21e608cb0, 0x1e534b0f1e4d6276, 0x1e452d6a1e2be4f3, 0x1e2361d61e151832], fw [0x217a9a8b217626ba, 0x216f966f21528c3c, 0x214e415b21482d30, 0x2146f2d52140fb96, 0x2140d8902136a38f, 0x213643bc21320f0b, 0x2125d871211f579c, 0x211a1e1f21195740, 0x2111fb30210f6eb8, 0x210373bb2102f984, 0x20f71fac20f15c1e, 0x20f0b6ad20efa4da, 0x20e1e6eb20de8f9e, 0x20dc7c6b20d5557a, 0x20d165ff20cf5e39, 0x20cdc0cd20bffe04, 0x20b7126320a545e8, 0x20a35f0c20876f70, 0x208451e72082ec2b, 0x207fd02a2077ab5a, 0x20759afb206f58ff, 0x206b05c72060ae37, 0x2054da51204d0292, 0x204b991f204b3c79, 0x204a7ee5204a6eaf, 0x2041a4a020419247, 0x203d6bc5203b0590, 0x2036d85d20307aca, 0x202a6fbf2025b724, 0x2024d3cb2021c5b5, 0x201cbeae201833ef, 0x2018105c20151e6e], fw [0x23186035230f0510, 0x230aa04e23079eb8, 0x22f09ffc22e460ea, 0x22dc548022cc36a3, 0x22bb598722b3f2c7, 0x22b1d68722b08079, 0x22a8abe922a1332c, 0x229c7e422292e06a, 0x229222d62290833a, 0x228e4055228bb9a6, 0x2288d93a227e6bc7, 0x2273e76a226d5b15, 0x22600def2258d6fa, 0x2249866d2244cfb6, 0x223fd5822239c11b, 0x2238ed752231e6b9, 0x222e03d5222370b2, 0x221ac870221a7a20, 0x2219655122187c2e, 0x221809d422140960, 0x2211a018220ad8c1, 0x2206178a220135d2, 0x21ff8bea21f495e5, 0x21ef85eb21ecef95, 0x21e4408b21e142bf, 0x21d6d6b421d3addf, 0x21d30b2b21cd7fc5, 0x21ccc33121bb4537, 0x21ab70f821aafc40, 0x21a465ca219feae6, 0x2196c6452189f4c4, 0x21802db3217ab450], fw [0x251bb79325121bcb, 0x2506e1cd2502fd78, 0x24f453c124eae731, 0x24e5828a24e4bfd1, 0x24d988e324ce0565, 0x24c9a31c24b67e90, 0x24b3bc5324b33755, 0x24ab122124a68e52, 0x2494084024886976, 0x24777446246f2183, 0x2468b0db246818b1, 0x246111ef245bad51, 0x2459f817244c6c0e, 0x2440422924400b1e, 0x243ce03f243c39d6, 0x243a3a2c2436b7ad, 0x2434623c242c378f, 0x242434cd241fcc6d, 0x241931772418aab6, 0x2415d3a4240c9222, 0x2400eb8d23ff027a, 0x23f39f2323e84d62, 0x23c9022323c0ada6, 0x239a302d238d28fb, 0x238bc84c23799a55, 0x23691807235cebb1, 0x23599f212358729c, 0x2357050923549bb7, 0x23541c88233de225, 0x233d6022232fe463, 0x232ad32423289517, 0x231d7a3523198154], fw [0x26f82ae426e1889c, 0x26e17fd226cdd07c, 0x26c8b5cd26c7a731, 0x26c4208226c0173f, 0x26a75e8826a3b7fc, 0x269ebe95269a190e, 0x2695a8ba2694059f, 0x26931d7c268e3c79, 0x267260c4266c06b8, 0x266bd8be2666633f, 0x26633ed22661245a, 0x265b3f7626549601, 0x263f6775262d389c, 0x2612e4a426115bb3, 0x260e6ea9260a4d3b, 0x2604aa6b26001f0a, 0x26001df725f45949, 0x25f1cd4225e486ee, 0x25e3ca8325de99cb, 0x25d266d225c7f542, 0x25c2e1b225b95bfe, 0x25b8f1a025b7a662, 0x25b367ab25b16362, 0x25ad08bc25a71e18, 0x25a6c3b3259ae977, 0x259abc4b258fecd3, 0x258adba72588450e, 0x257f221e257d3295, 0x256f687425657e4e, 0x25581583254f1edc, 0x2544ca6f254030fc, 0x253150522525df98], fw [0x28b0ccfb28af328b, 0x28aad8bc28a91794, 0x28a2a67e289c39f2, 0x289bce85289bc5a6, 0x289a8bc42895142d, 0x28927f022890df47, 0x288c7efd2887f4d4, 0x28877081288066a8, 0x28758a2e286bfb32, 0x286bc4fe28598cb8, 0x28577f1c285700d3, 0x285532dd28547bb7, 0x28528d02284b9009, 0x2846cdbe2846bdce, 0x2836f8e32835ad20, 0x2832dc2728257b97, 0x28249378282195c9, 0x281a0ac328086376, 0x2807cec427f9f8fe, 0x27f95a6127f871d5, 0x27f3082827ece0c6, 0x27eca15527e2603c, 0x27d398be27d1b7d1, 0x27c4d68627ae9bd8, 0x279b00a52792e483, 0x278c55402788d384, 0x2787ad7e2760649f, 0x275983c72743daf8, 0x273ba36f272c4ba5, 0x272798d5270ff9aa, 0x270a3721270310ee, 0x26fccead26fc45b1], fw [0x2a56c3982a547119, 0x2a4f72b52a476056, 0x2a3c77e82a3aac19, 0x2a34f3942a2bd93e, 0x2a24c07e2a246dcf, 0x2a240a062a20bf22, 0x2a204ba52a203c1d, 0x2a1ceee52a1b3caf, 0x2a18fd052a171d0a, 0x2a13fdd42a127bf4, 0x2a11716229fb1d86, 0x29fac65029f8dd84, 0x29f3205529f202fd, 0x29e7a50529e61d20, 0x29cdeec029cc3d32, 0x29cb467029ca36b3, 0x29c9d12929ba1d17, 0x29b5e24929b1d5ee, 0x29a7ad29299a0ecd, 0x29864faf297df3de, 0x297c7134296f46b2, 0x2969ee382964d0a4, 0x29618731295a984d, 0x295745c829551f76, 0x294b0361294a10a3, 0x293458ad291a7626, 0x291a45ba2910a3c0, 0x28f6fbaf28f50fbd, 0x28eb5bed28e219d1, 0x28dd428428d56aec, 0x28cea70f28c75214, 0x28bc5da628b33cfc], fw [0x2bec068b2be75b38, 0x2be50d302be48a06, 0x2be281742be1d886, 0x2be081e92bdcac1d, 0x2bd8b78b2bcefc58, 0x2bc597cf2bc3339a, 0x2bbfecf32bbd400a, 0x2bb580702bb3c029, 0x2ba457e22b9cde61, 0x2b9a61412b974c93, 0x2b91b4942b8dd4d5, 0x2b8140392b73e403, 0x2b734ad52b7179b5, 0x2b6f5b062b61e9ab, 0x2b5dc60b2b5663dc, 0x2b4587fa2b3cb3ae, 0x2b2962552b1e77e3, 0x2b1745df2b15e06f, 0x2b0c13082b05420f, 0x2b04aa022b041f30, 0x2afe57b22afa290b, 0x2af0bb852aec575c, 0x2ae372762ae2c0b9, 0x2ad189512ac499b3, 0x2ab71d132a91cf6a, 0x2a91b2d72a8fa759, 0x2a8e61bf2a8e532f, 0x2a868f692a82d28f, 0x2a80a9f82a7d5111, 0x2a7845b82a769675, 0x2a69d9b62a673325, 0x2a6192a12a56f797], fw [0x2df358622df33ee4, 0x2debcfac2de5aa8e, 0x2ddedbd32dde7888, 0x2ddcbf972ddba262, 0x2dd0181f2dc8e42a, 0x2dc26c092dab15e8, 0x2d9e07cd2d96eebf, 0x2d9129ea2d84928f, 0x2d78594a2d778732, 0x2d69f0d42d5c2ee6, 0x2d538f842d3a15b2, 0x2d1978ce2d113e37, 0x2cffe3492cf1b866, 0x2ce1f47c2cd0e226, 0x2ccfe6252ccb447f, 0x2cc335c12cc1a62a, 0x2cbaa17c2cb70025, 0x2cb631e12cb031c2, 0x2cab07032caac927, 0x2ca8d5be2ca8b2fe, 0x2c9025c82c85f304, 0x2c841ae22c77d27a, 0x2c75d99b2c61b319, 0x2c5ba1c52c560976, 0x2c518baf2c42f077, 0x2c3c6aea2c3c5cbb, 0x2c39f6f32c2d6f7c, 0x2c2ca77a2c2bd098, 0x2c25eb662c21d697, 0x2c1717df2c142ff5, 0x2c0602322bff9c58, 0x2bf8fc5d2bee71c4], fw [0x2f9df12e2f97a23b, 0x2f82d97e2f7e340b, 0x2f7addf32f77ee7d, 0x2f77a3c02f773712, 0x2f702bb92f6306b3, 0x2f58e2282f57cd76, 0x2f5391b92f50e9bc, 0x2f37fd512f32a8ec, 0x2f2b7b7a2f28c419, 0x2f1da0da2f12e870, 0x2f1246282f122136, 0x2f094a1b2f02e820, 0x2efdfc112efc254c, 0x2eead9982ee489bc, 0x2edcaf322ed68688, 0x2ed50fe32ecbbed3, 0x2ebd7d8c2ea9f24e, 0x2ea744612ea13cce, 0x2e9e49dd2e9dad67, 0x2e8fe0be2e8f719e, 0x2e8dd3682e7717b0, 0x2e7673622e677ae4, 0x2e54f8162e4c3e79, 0x2e49e01d2e3d6f2e, 0x2e3416632e33fa45, 0x2e2ce11c2e28ed59, 0x2e26b05d2e1d36b2, 0x2e1a10e12e19882d, 0x2e175eb52e16a049, 0x2e08b1ed2e07384c, 0x2e0388c92e037a35, 0x2e0069432df3feb1], fw [0x316584f7315c2714, 0x3159ea19315865ca, 0x315844b0314c9836, 0x3145a1c93142c413, 0x3136f9fb313599e8, 0x3132abdd313116ac, 0x312f260d312dc2c1, 0x31224857312187af, 0x311cdae731171261, 0x31079ffc31052b21, 0x3102e61330f9c949, 0x30f89b4e30edde3a, 0x30e25cb030da5470, 0x30cb690d30c5c19b, 0x30bc2d4530b1c52e, 0x30a7f495309c4cb3, 0x308eba8b308715ec, 0x3080c67f30762168, 0x3070914a306adb37, 0x305fae3d305cde9a, 0x30536cf3304e5db6, 0x30481d7b3040fac6, 0x3031cc7730261c79, 0x3024638830174d19, 0x3014dc133010a7d0, 0x300a37e3300834bb, 0x2ff637ed2febee89, 0x2fd67fc52fcd0f0f, 0x2fc6b7462fc09ee6, 0x2fbc66bf2fb8993d, 0x2fb194c52fab18e4, 0x2fa6722e2fa618f5], fw [0x32f43dc032e9b778, 0x32e7581d32d395e4, 0x32c4eaa832c0ce90, 0x32be836332bdc559, 0x32b4900632a4de0e, 0x32a301a732a1fe17, 0x32998b2e329778c8, 0x327efc8032769e05, 0x3273588b326f3f9b, 0x326b184c3269ec4b, 0x3269aa303261c3b5, 0x325d089a325ba932, 0x325a9ae83258636b, 0x32584bc1324fa3c9, 0x324d318c32455d33, 0x32406e2f3236d454, 0x3233d4c0323023d0, 0x3227c72232207ea4, 0x3207584332070fcb, 0x32040ab032036694, 0x31fdff7b31fc585d, 0x31f2341131eaf4f0, 0x31e0f54831e08578, 0x31d87cf431d7abaf, 0x31cd4a1b31bfd8be, 0x31bc156731b2ce12, 0x31ab363c31a7754a, 0x319fd048319535c2, 0x3191a6e2317f3e30, 0x317e3f72317278c6, 0x3171bd18316b237b, 0x316b1f2b316ab977], fw [0x34b4e4e634b14e21, 0x34ab6cd834a347a0, 0x34989606349750d3, 0x3491c302348561be, 0x3482633f3482121c, 0x347cf43a3479040f, 0x346f6b13346931ab, 0x3468b93434643a40, 0x3462c0ea3447085b, 0x34433f0534420c30, 0x3440ce1e343f319f, 0x343ea4223434de3c, 0x34306823342e70ae, 0x3428993934178dc3, 0x34167bfa340dd188, 0x34082c5b340527d8, 0x3403106f33f957bf, 0x33f5c55e33efa15b, 0x33ec0d7533eae83b, 0x33ea624633e2cc30, 0x33cf17c933c312ee, 0x33b52d0233a96512, 0x3390f50a338d45ba, 0x33853fe6337d3dd9, 0x3373c3cf3371cc5d, 0x3369ec48335f9386, 0x3351926f3342531a, 0x33418c4b333e9a3c, 0x3338080d3335822b, 0x3325a8173321f861, 0x330fe5753308aa6d, 0x32f9acab32f53395], fw [0x36484db3363f6cfb, 0x363e03d536302de6, 0x362eddfe3623f17d, 0x3620acc13619386a, 0x3618d61f3616d15d, 0x360f0f34360b9ba1, 0x360aa29d35ec4fdc, 0x35eaa67135e92599, 0x35e8bbc335e7879f, 0x35e72bc335dd60bc, 0x35dd1f5335dc1cea, 0x35d3786635d0bd30, 0x35cce3d735cce034, 0x35ca0b0535bd2ef2, 0x35b97a7135b85537, 0x35ad327035ab6127, 0x3596454e35953fe6, 0x3592c06d358ed6d8, 0x35892d583577db2d, 0x35750bef3572c224, 0x356bc2d3356440f2, 0x3551fff2354d841a, 0x3548539f3541509c, 0x352f74d4351d3c04, 0x351c4ff63519d576, 0x35103dc035102cbc, 0x3504530234f9e741, 0x34f67c5834e97d86, 0x34e819ed34e39e94, 0x34e12f1f34dfef11, 0x34dee9a234d0c156, 0x34c222e534b6e991], fw [0x37b9d0b537b498bf, 0x37b2fa2f37afb592, 0x37aa084537a93d47, 0x37a6eb54379ea83c, 0x379714e83794f69b, 0x378a4a40377a9f6c, 0x3771df1537718f09, 0x3770eb09376cc1ca, 0x3766335c375d9707, 0x3757d0ad37554ea2, 0x37537a2c37511106, 0x37488b573747417f, 0x373d5fc137303a5b, 0x372667723725ef58, 0x3725b1533723e5dc, 0x3723a0dc3721c1bf, 0x37186547371707b9, 0x371056fb370282c1, 0x36f8f21236ef8d66, 0x36e7427236dd783d, 0x36d5def036cb5d29, 0x36ca2a4b36c95938, 0x36b745b036b2293e, 0x36b10b9036ac6f57, 0x36aab3cf36a3dbd6, 0x369c107a369656ee, 0x369071c236884bcc, 0x368252ed367f38c2, 0x367ef756367cb864, 0x36780c14366d1197, 0x366189b73654133f, 0x364ccff93648edc8], fw [0x39216b0b391ea628, 0x391d82e139169bf9, 0x3915f8533914ae7b, 0x39056a363904b3c3, 0x38f7b30838ef9d85, 0x38eb7fc738d5019f, 0x38cfefbd38cd4863, 0x38cba97b38bccfc7, 0x38b959a438966080, 0x3895abd438951f03, 0x3892a4e6389278e9, 0x3880077f387fa1a0, 0x387e09243873c819, 0x3870b2f438708a8a, 0x38705027386cf5e5, 0x3863f7b73860c61c, 0x385c088a38533f92, 0x385323c6385298da, 0x384e236038438d31, 0x38414eba383c1856, 0x383a3ef6383877e1, 0x38368282382ffdf0, 0x38293120381e9e26, 0x381c0b2538198455, 0x3818388338152b98, 0x380cd9f738081976, 0x37f69db937f5e368, 0x37f3377c37e7d44e, 0x37e1916937df678b, 0x37dc7c3037c4beda, 0x37c464de37c3a5e3, 0x37c0ea4437b9e33f], fw [0x3acac9943ac06423, 0x3abff64d3ab5192a, 0x3aac35643aa2df50, 0x3aa1cbd53a94eede, 0x3a887a2e3a85d51d, 0x3a6d92343a6a7b0d, 0x3a68602a3a63af16, 0x3a5e23b03a5bb581, 0x3a5b61ac3a59e724, 0x3a53aea73a537a9d, 0x3a51488e3a50c3de, 0x3a4c94c13a392373, 0x3a38cebe3a2bfa54, 0x3a270b7c3a1c925b, 0x3a167cb03a0839a4, 0x3a02f2fb3a00f509, 0x39ff0b8939fa9ef4, 0x39eee9f339dc9a8c, 0x39d2450a39c698f2, 0x39c61dc039be97c9, 0x39af94d039aefe65, 0x39aa85a539a8f7d6, 0x39a26e92399e7ed4, 0x399bee03398cd332, 0x398048c5397ff9f7, 0x397f54f7397eda0e, 0x397bb48e397080a4, 0x395eabaa395b6e90, 0x394a5b55394a2192, 0x3949f99c39465293, 0x3932ff4c393044e1, 0x392e0789392447df], fw [0x3c739e453c738b53, 0x3c5e20a13c5bd3dd, 0x3c5ba7ca3c57d53f, 0x3c4a96ec3c4898fa, 0x3c47f6ff3c46f2d6, 0x3c45f7713c370c1c, 0x3c36bc933c2c65ad, 0x3c2997363c28ca4d, 0x3c2288013c0e3ce3, 0x3c063bba3bfaaee5, 0x3bf61ed53bedc9ee, 0x3be4dec73be257d1, 0x3bcd37bc3bcaa698, 0x3bc9085c3bc816fc, 0x3bc79ac03bc67dff, 0x3bbe7e963bbb6125, 0x3bb95b073ba75220, 0x3ba4e84b3b9d6ed1, 0x3b9cbc323b9cb802, 0x3b9c8dbb3b9b1e38, 0x3b938abc3b8e67f3, 0x3b7da94d3b78cc9f, 0x3b7421783b6d116f, 0x3b6bebd03b684326, 0x3b5bdd123b56f83a, 0x3b4e01c13b3e685d, 0x3b3741763b2d222d, 0x3b29e7043b277c5b, 0x3b1e72783b13bf8f, 0x3b0001803af91532, 0x3aee23aa3aed3612, 0x3ae6e4c03adb577d], fw [0x3e4f32ca3e4d5151, 0x3e44f5383e363f5c, 0x3e30a8923e184832, 0x3e17756e3e13c340, 0x3e0fbaed3dfb3dff, 0x3de5836a3dd217e5, 0x3dcec4973dc97182, 0x3dc62ada3dc07090, 0x3dbbc5693db553af, 0x3d9e5db33d9739ab, 0x3d95a5b23d9513b8, 0x3d9026a13d8f0561, 0x3d86aa263d7e4c26, 0x3d74bf1c3d6c1349, 0x3d5b9f0a3d58eb4b, 0x3d56bf223d55a3fc, 0x3d53c91c3d50dff2, 0x3d4f19213d4c10cf, 0x3d447d283d43847e, 0x3d3c481c3d3bd204, 0x3d39432f3d34f152, 0x3d2f509a3d293889, 0x3d2936413d18317e, 0x3d10f16d3d0e8d4a, 0x3cffa7f83ce327a6, 0x3cda165c3cd87d38, 0x3cd6ca9e3ccd790e, 0x3cc141a83cbcc9b8, 0x3ca437753c9c4526, 0x3c9b52983c97288a, 0x3c8da5413c87c76f, 0x3c874db23c7b878e], fw [0x40479d1840455c0d, 0x4042e1f040357345, 0x4034f88440245513, 0x401c9e434011c9ca, 0x3ff404493ff2bfc5, 0x3fe876d03fe7d15f, 0x3fe6bf8c3fd9019d, 0x3fd51a303fbf719b, 0x3faf829b3f9fd0dc, 0x3f946d3b3f86ed6a, 0x3f7a06dd3f74b267, 0x3f6f0b2e3f548d5d, 0x3f5259143f4bf503, 0x3f49a8e13f498f44, 0x3f483a7b3f42b3d1, 0x3f3d7fde3f3a9a10, 0x3f37d7313f322042, 0x3f3021fd3f229de2, 0x3f218a713f1b8e28, 0x3f11869d3f075a93, 0x3f0269de3f025202, 0x3ef020e13eef21a8, 0x3eebdb663edb95df, 0x3ed373e23ecd5be7, 0x3eb70fe43eb38a84, 0x3eb07b763ea0aa28, 0x3e9837ae3e97dc00, 0x3e8ee6a03e8e52ae, 0x3e8502ee3e8281ec, 0x3e7e60843e6b7a68, 0x3e665b0a3e634ac5, 0x3e54fbd53e520e7b], fw [0x41db39ec41ced4f6, 0x41ce915b41cb3e4f, 0x41ca421341bd183f, 0x41b02c8341ad5429, 0x41ab43ca41a2a04b, 0x419c2a11419c1d33, 0x4193d5fa419398f4, 0x418dbc4741879dec, 0x4187195f418523cf, 0x41806f76417f8c22, 0x417e321d417bbfd9, 0x416475c7415be918, 0x41560647414cfb24, 0x414aae8b4140558f, 0x413dca87413bca7a, 0x4136fcb04129016b, 0x411ffe03411194d2, 0x410f2486410371c4, 0x40f81f6740f5d4bb, 0x40f477c440e5eb9a, 0x40e5944340daca93, 0x40ca25dd40c74e0e, 0x40c6ed5040c4a0c1, 0x40bf319640baae4f, 0x40b8248340b6cf96, 0x40afeaf440ac2bc1, 0x40aaaeae40950dff, 0x4091906f4087ba59, 0x4086f7c240844760, 0x407caf1b4075ce5a, 0x4071f99c4062becb, 0x404bed11404ab09f], fw [0x43be820943ba17e8, 0x43949f154393aa8d, 0x438e90c243839865, 0x437fad94437930b1, 0x4368d9b3435ba149, 0x435619a5434b9f19, 0x434487374340d1f5, 0x433b2e354323591e, 0x43233e304318c8c2, 0x4312336e430ff323, 0x430ef54c430df4fc, 0x430d5a98430c83f2, 0x4309377643031859, 0x42f714d042f26e62, 0x42ee60ae42e0a50f, 0x42da4af242d93460, 0x42d6d15b42d5782a, 0x42cbeb5142c21b41, 0x42c1450f42bb6a8a, 0x42b4bcd742b2fefe, 0x42a243a942a0db92, 0x428d166a42865dac, 0x4282e23a427fbc5b, 0x427aedcd4278a2f0, 0x427792e242656e22, 0x42623fe242613791, 0x42605825424a1981, 0x42442ea7423ce977, 0x423b5b7142257abf, 0x42181d9b41f66ba9, 0x41f1639741ef8a7a, 0x41ecb00841e64f1d], fw [0x458bb8d4458b648b, 0x457d1070457c0cda, 0x457758d24574bc69, 0x45697b764568fa1d, 0x4565c0bd4562f370, 0x45620d07455474f9, 0x454eb3ff453ea265, 0x453c085f453048c8, 0x4530224445284900, 0x451f1a414511f433, 0x4510d05845098cc7, 0x44ff28b844feaaf2, 0x44fab76944ecd47b, 0x44eb25dc44eabefc, 0x44e87f8344dc8ba4, 0x44cdaa2244ca862b, 0x44c6a1a044b09321, 0x44ae7e2d44aae9e7, 0x44a5d7ca44972583, 0x44848d684481f659, 0x447f5fc04475fb33, 0x4471d0b4445fb3dc, 0x44548acf445099a3, 0x444a17fd444699f3, 0x4441f627443af8cb, 0x44320a4444286b04, 0x4427c64b4426b83e, 0x4418384c441566aa, 0x44045d2043f875ac, 0x43f540dd43f2e7bb, 0x43eb589c43e2315b, 0x43c8d6aa43c5e5a5], fw [0x4722cd4c4720f77b, 0x47203ebf471f4838, 0x4715d77447115ecc, 0x47097dd746fa5740, 0x46f4aa7646f32871, 0x46f2c44546ec0c7a, 0x46e8a56a46deca92, 0x46dc6c8246d9027c, 0x46d4bdc446d06152, 0x46cd1f9246c21b76, 0x46c1aec846bc80d8, 0x46b521ad46afc2bc, 0x46aea4e646ae75ea, 0x46a8dd6846a51143, 0x469ab2374696b6d8, 0x4694b8d54684028a, 0x467e1cfe467c9d34, 0x467beb294679c4d0, 0x4676c1294674c8e4, 0x46687e3f46516062, 0x4646c7fd4643ce50, 0x4642c15446361576, 0x462d00db4607dbdb, 0x45fd7ddf45e749ac, 0x45e5a54845e531cf, 0x45e3167345c845f5, 0x45c6b59245c59b96, 0x45c298ea45beeb44, 0x45bd34ca45b8a6b0, 0x45b83d1245afda2a, 0x45a3dcb1459dc180, 0x459d30de459716d9], fw [0x48c7c43c48c28184, 0x48be651a48bd564d, 0x48baad8648a22ac0, 0x48a10a3848990453, 0x488d3bc94887aaeb, 0x4876362848706d7b, 0x486dbb77486dacaf, 0x486d2f5948666164, 0x4861f47548618a17, 0x4860126a48554edd, 0x4843296b48431304, 0x48410dd648402576, 0x483cd41f48357386, 0x482403a34815eb62, 0x480a719c48078b9e, 0x480677ce47ec2a6f, 0x47e5657147e4d4cf, 0x47e2769f47e0c69c, 0x47d4676447d35cc5, 0x47c7e1a547c754f8, 0x47c4a3e947c39897, 0x47c05edd47b91c2d, 0x47a8d98147a85624, 0x479a9c54478cf32b, 0x4787624847863718, 0x478399af4777ecb9, 0x477716854775148c, 0x4767b8d447566e1d, 0x4754f97f474e5a36, 0x4742a766473c3a4a, 0x473567464732c9cd, 0x4729785c4729724e], fw [0x4a6536ec4a649ec2, 0x4a4ff2c74a4f0027, 0x4a4a77864a45ac3d, 0x4a4379d34a3e723d, 0x4a3bdc854a397938, 0x4a33ce604a28e23b, 0x4a1c0b554a1a94df, 0x4a1259b54a0e99d7, 0x49fb2ed649f95fc2, 0x49f0253449e7d637, 0x49e10b6f49d9432c, 0x49ce350049c9d147, 0x49c63dd349bf28ae, 0x49b8780749b08263, 0x49affd5649a85199, 0x4996c3874994f81b, 0x4989af0c4982f7f2, 0x497f1b52497c2356, 0x49746bc3496db127, 0x4966458249615342, 0x49538b1a49518781, 0x495121c8494e0366, 0x494dde4a49491f8a, 0x4947e512494475a5, 0x493a68364939e092, 0x4938dd024933543d, 0x492e1aa4492c6a74, 0x4927be0149255dc2, 0x49241073491cf131, 0x4917b9d7490760a0, 0x490424c94901fbef, 0x48ecb53448d48a54], fw [0x4c6eb9474c65f8b6, 0x4c61d6074c4ecab8, 0x4c4099c24c2d36b9, 0x4c2055834c1ec0a5, 0x4c0de1c44c0ac397, 0x4c035f244bffece9, 0x4bfca51b4bee0540, 0x4bec53b34bec2c2d, 0x4be8d3184be10cff, 0x4bdaacf64bda2536, 0x4bd7646a4bd17ed3, 0x4bbb31fd4bb5e20f, 0x4bb3a9614bade973, 0x4b884d6b4b864f29, 0x4b85f6b74b80a49f, 0x4b75be954b6d4dbf, 0x4b6bee854b643083, 0x4b62045f4b60f3b0, 0x4b5db14d4b549b94, 0x4b5064ee4b4f0491, 0x4b4e1ff74b4d8daa, 0x4b4150804b1b850b, 0x4b0ea1dc4b0367de, 0x4afbfbf54af929ac, 0x4aee18824acfb79c, 0x4ac6292d4ab5b55e, 0x4aad63834aa59094, 0x4aa53cf24a9fb310, 0x4a95b2754a856276, 0x4a84ef874a7aa7d6, 0x4a71657d4a702e40, 0x4a6da4894a6ba794], fw [0x4e2201a84e14bb8c, 0x4e0953394e05d896, 0x4e043b0e4e0064cd, 0x4dffc41c4df5e072, 0x4df52b854df477a0, 0x4df2bb094debdab0, 0x4dd8ee884dd6b445, 0x4dcf001c4dccabcc, 0x4dc575214dbc2901, 0x4db4983e4db40a1c, 0x4db09f264dad1c53, 0x4da417e64da4088d, 0x4d9984224d985780, 0x4d9786b64d914924, 0x4d8f4f924d86717a, 0x4d7e10bb4d75959a, 0x4d741ad04d712db5, 0x4d6d8e144d644f9d, 0x4d6162644d5fe0ac, 0x4d58bad24d55ba94, 0x4d54d16a4d458d2f, 0x4d3b254b4d1ceed5, 0x4d175b8d4d0d1267, 0x4d047bb54cfabd33, 0x4cf579784cea5996, 0x4ce6e4ee4ce55873, 0x4cc53bde4cc5287e, 0x4cba81804cb2e9a6, 0x4cad667b4c95227f, 0x4c931eb64c922ecb, 0x4c908bb04c833342, 0x4c8014964c7ed0ac], fw [0x4f9f0d294f9694de, 0x4f92d9af4f8d3120, 0x4f832b784f82d5c0, 0x4f7e3a454f78f745, 0x4f74cf134f6c236a, 0x4f6682db4f65a5b4, 0x4f5bb90a4f58782a, 0x4f4e2b664f4a87a5, 0x4f4a12f74f456966, 0x4f4312414f3f382d, 0x4f3bf3074f2f1334, 0x4f2b88294f26a24e, 0x4f210e064f1c88ce, 0x4f18fadb4f0fcb41, 0x4f0c45c84f086750, 0x4f07927a4f045af5, 0x4ef601724eeda194, 0x4ee91ff24ee64a6c, 0x4ee1ef464ed9c895, 0x4ed95ee04ed078e5, 0x4ec6e7904ebddcdc, 0x4eafc30d4ead530c, 0x4eac3efc4ea9cacf, 0x4ea1a2774e90f3d1, 0x4e8f05134e89f6f3, 0x4e87bf014e86f78f, 0x4e789e7b4e77029c, 0x4e684b0f4e6611a5, 0x4e5f405b4e5a2aa3, 0x4e54052d4e41e673, 0x4e3d05d54e358c18, 0x4e2b33694e27eff3], fw [0x51126154510ced3c, 0x5100a54150fa991d, 0x50fa6e3850f8da93, 0x50f6108d50f4951e, 0x50f345a250f30e54, 0x50ef1b1650ed9993, 0x50ece64850e9f8ba, 0x50e9389c50e6fde4, 0x50df46ca50d9b2c4, 0x50d51b8e50c751ba, 0x50c4deba50c26a90, 0x50bfbea650b8bef5, 0x50b6f37050b49298, 0x507d7702507d3009, 0x507658e2506a4d33, 0x50675c2a5066ee59, 0x5063b936505d7f86, 0x505349a95050f72a, 0x5048e9c95048a164, 0x504752d85044f6c8, 0x503a5efa50337ea1, 0x502cb49a502a69ae, 0x500ebff6500e2d13, 0x4ffd6e564ff13edb, 0x4ff0b46d4ff0a2dc, 0x4fecc7914feb19d1, 0x4fe0d8364fdae7d5, 0x4fd345924fd335b0, 0x4fc388734fc22ca2, 0x4fbd8ee74fbd620c, 0x4fb6a3284fada861, 0x4fa3c4704fa25988], fw [0x52b530ce52ae49f4, 0x52a9bd40528c9ab9, 0x528b42df5285b8e8, 0x5284606c5274588b, 0x526bd8a8526106fa, 0x525e87f0523fde23, 0x523948155238e2cc, 0x52385ddc52346b82, 0x522f22bf52242484, 0x5220c908521abe17, 0x520c6a7151f9d84c, 0x51f62cfa51f2a97e, 0x51f27f2551e9fd79, 0x51d9322e51d58ff4, 0x51d2af5951c4635a, 0x51bed05d51bc7304, 0x51bc1a6c51b4e00b, 0x51b1855551aec3a9, 0x51ae26cc51a93468, 0x51a8879f519fc165, 0x519d2466519170b1, 0x517dc64a517c1246, 0x5173fd4f516fee54, 0x516f4eb6516ccd44, 0x516be1175167ccf1, 0x51677b61515b1931, 0x5158701e515503fe, 0x5151b59a51488ebe, 0x5132d4305128c03a, 0x51273e8251181cd6, 0x51177ff3511560ce, 0x511313905112d662], fw [0x54a6785f549ee0ce, 0x548e8dcb548c66cf, 0x548a5979546c5036, 0x5466f2ea546400f5, 0x54449ecc5443647b, 0x5439afb5542d601d, 0x542a27565429944a, 0x5423a117541b730a, 0x541b38aa54165397, 0x54160a9554140ca3, 0x54100a00540d4b1f, 0x540b22185404eb86, 0x5403be5d54000eda, 0x53f44c2f53f02b90, 0x53ee9c3653eb1628, 0x53e3b48453e355d7, 0x53d849d153cbb3c5, 0x53c9be3353c7be24, 0x53c56a3b53c34b36, 0x53b42e7553aaf2ca, 0x5397562753926eb5, 0x538ff435538c63e0, 0x53740eec53606225, 0x5334954a5330fd8f, 0x532f2063532a0e57, 0x531fb3eb531195f6, 0x5310b9125308cd66, 0x52fcb05352f674d8, 0x52f4ab7e52e78b0c, 0x52e18e0d52e04d00, 0x52dda7bb52d8dfa9, 0x52d332b652c01fdd], fw [0x56116224560cacde, 0x560a413f5607ee71, 0x560684295600502e, 0x55ec318955e8e006, 0x55e3f8c255d8ab03, 0x55d492ef55d0427d, 0x55ce44b055ccf9a2, 0x55c9952055c8d42e, 0x55c3741a55c1c934, 0x55beaa1655bd603e, 0x55bd24f755b8ecd0, 0x55b77af555b13a7d, 0x55b1218055aa82e4, 0x55a0e50c559c8631, 0x559817e55597ac95, 0x5590b832558eef8d, 0x55811f365578a180, 0x556f26c6556aeb50, 0x556175d7555504c3, 0x5550a887554b2720, 0x554a5e395540087a, 0x552f2efd55254a2a, 0x551ddef855193c4d, 0x5514e1a4550e8c81, 0x550c0630550a4e73, 0x5503d22f54fd1635, 0x54f9159854f77b53, 0x54f1f81354ee0ec3, 0x54e75fa954e10fcd, 0x54d6f5b454d229fc, 0x54c5e3b254c4424a, 0x54c3fe8954c3fae6], fw [0x57a7d39e579f4c0b, 0x5792a8e0578f647d, 0x578e2cf35778a8b8, 0x577022b3576fe3da, 0x5769b1f35767a53c, 0x576392c9575c21c7, 0x575610b7574ee139, 0x574a5a445746a071, 0x5734cc3b572271bf, 0x572102d5571ece68, 0x571e649257188349, 0x57177dd557120ad5, 0x570e2e2f5706f3ee, 0x56ff6c2456ff0a78, 0x56f9fa5156f37c5c, 0x56ead6d656dc83d3, 0x56da59c456d42fb6, 0x56c5c3fd56c4c795, 0x56c2ad4156baaf97, 0x56ba343a56b9533e, 0x56abd5b256aab4be, 0x56a28a8056a0b299, 0x569a7c515698e225, 0x5698d2c45673db6b, 0x56739d44566d3130, 0x5669d6185668ff64, 0x565877e4564eeb5f, 0x564b2055564832c7, 0x56465f40563d80d7, 0x563d303a563b9429, 0x563a45a45631ca1b, 0x5626377f561df8b3], fw [0x59437b70593b204d, 0x59321d75592221ac, 0x591e262e591bfb48, 0x591bd3a7591314e2, 0x5910d1ca590c6b86, 0x58fa0dad58f258af, 0x58f1b9a658efc8d1, 0x58eb3b7858d70d08, 0x58d65b4d58c8b934, 0x58c6aaa758bd8071, 0x58bd5ea458bbfe07, 0x58b8981858b80b34, 0x58a63ecf58a61917, 0x58a01bd5589d8e92, 0x58998d6558969ad5, 0x589038805885cb72, 0x5881ff3e587a071e, 0x58732416585d624c, 0x58598eab584c549c, 0x5849b79d58465058, 0x5833512a582c5abd, 0x582861965816ae99, 0x58149d93580fabb5, 0x580bc92d580090c1, 0x57f8de6e57f7dad1, 0x57f3e75657f2761c, 0x57f2647d57ef3caa, 0x57e8461b57e29a79, 0x57dd0b8957d8e230, 0x57d6d48057d3f309, 0x57d2e31757c61a91, 0x57b165be57ab8f2a], fw [0x5afb54765af0d097, 0x5aed39875ae26f29, 0x5ae024a55ade3ec6, 0x5adc75225ace2583, 0x5acd47675ab2069d, 0x5aa4e84a5aa4a809, 0x5a9aa6975a9619d9, 0x5a93d6e45a90a712, 0x5a8578305a797a4b, 0x5a65edb05a5e4b4d, 0x5a59cc555a53fd76, 0x5a4cdacd5a3bdbf6, 0x5a38d8645a32b612, 0x5a22aa1f5a1aa029, 0x5a1946bd5a18dd24, 0x5a0dbe825a0ada41, 0x5a04b26c5a00c243, 0x59ffc25059ff818b, 0x59f2556159f0427b, 0x59e8938659e749fd, 0x59e08e4759d461ea, 0x59cbb69659c21ecf, 0x59ba40a359b227d7, 0x59a9ac03599cbfe7, 0x5996852a59949137, 0x5993f7ca5990d128, 0x598e0bbd598c0990, 0x596b852c596aa375, 0x5968a6c65967f143, 0x5966725959660883, 0x595ac9c859591ad9, 0x5956eca45951075b], fw [0x5ca9eb175ca53a76, 0x5c93d0655c92dcff, 0x5c80abcc5c7f7399, 0x5c708dcf5c6eef41, 0x5c6dc1025c653405, 0x5c5550a65c4e540a, 0x5c4787065c40bd9c, 0x5c3e9b5c5c3a89e6, 0x5c373f7c5c17db39, 0x5c10d3825c0b9545, 0x5c05e3f05bfb0ad7, 0x5bfa45405bf932d5, 0x5bed350b5be4fc0e, 0x5be16a445bd8a2fb, 0x5bd79d615bd0c63e, 0x5bcf63115bc69116, 0x5bc41d335bb9f15a, 0x5bb600825ba465b0, 0x5b9859d65b97f73f, 0x5b915e505b8f467e, 0x5b8c1aa25b8acc86, 0x5b85b3695b802a1d, 0x5b7d3a845b760517, 0x5b69f7515b65fa61, 0x5b553b535b4dcdcd, 0x5b48387b5b471a13, 0x5b44d9b05b41b19e, 0x5b3fb3ac5b3891f6, 0x5b2ecbf35b2e26ce, 0x5b22d0265b21a3ea, 0x5b1e553e5b13ca35, 0x5b1033f85affe0fe], fw [0x5e88f1a65e846a78, 0x5e73f0125e6cd638, 0x5e6bf9765e53f58d, 0x5e50f71a5e4ab850, 0x5e44cef65e3c5c3d, 0x5e2f09ef5e257383, 0x5e1e8e515e14be94, 0x5e0d77c35e0cb89a, 0x5e0c9c145e0c736d, 0x5e0893375e082fc3, 0x5dfb53985de2f618, 0x5de223b65ddaeb01, 0x5dd902415dd8607a, 0x5dca4ac75db8eceb, 0x5db656c65db1305d, 0x5da371655da22a45, 0x5da1ab255d9d8b92, 0x5d96f10a5d969a82, 0x5d9654625d917cac, 0x5d8f52605d8e4606, 0x5d83e7d95d80dd3b, 0x5d7c49515d6cb4eb, 0x5d6b9f595d6947db, 0x5d5f67c55d5a1d18, 0x5d5830d05d33957a, 0x5d3057b45d2fa985, 0x5d273ded5d14eb58, 0x5d0f9fcb5ce5c578, 0x5cd265015ccd0e65, 0x5cc852d65cc5ede4, 0x5cc5df495cb78b42, 0x5cb5c1525cad91a1], fw [0x603cbd76603937c1, 0x6038ac0360379dc3, 0x60286d7360123bf2, 0x600cb75f60083f53, 0x60079b206002bc23, 0x5ffc1b4a5ffa8c76, 0x5ff90f825ff8d44e, 0x5feba0d65fe3b23d, 0x5fdeab575fdb627e, 0x5fd9209d5fcebaff, 0x5fcc77fe5fc30291, 0x5fbae5315fb9ba5f, 0x5fb7a70f5fb637f9, 0x5fb458dc5fb35e76, 0x5fb178ef5fac6c2b, 0x5faa105c5fa83e02, 0x5fa70bb65f9fd4c1, 0x5f9fc6935f9dd6cf, 0x5f8812125f7efba2, 0x5f77fba55f670d12, 0x5f3c9a205f30f63c, 0x5f2db6645f267867, 0x5f1b808b5f1b2c39, 0x5f1a08f25ef4c38b, 0x5ef186d85eee49e9, 0x5eed3ae05ed1d9fe, 0x5ed02fd75ecf8ea3, 0x5ecdca7a5ec63e83, 0x5ec559415ec0cf5e, 0x5ebe70725ebbe120, 0x5eb2b6f75e9de2b8, 0x5e9d27ff5e8f2af7], fw [0x61ebf04d61e77efe, 0x61e2707f61d04f12, 0x61ce134761cb0c21, 0x61baa5f661af41e0, 0x61ac27a661a610e0, 0x61a13f6e619f36b3, 0x619ed95a619de649, 0x619977dd618e6257, 0x618675256185e667, 0x61841c306178b591, 0x616844526162c2c8, 0x615c88d4615292db, 0x614c689e613763ce, 0x6129a83e6125c297, 0x6124026c611dfd22, 0x610da7dd6105025a, 0x6100f2ef60ff4805, 0x60fc4b7360eead58, 0x60e438ef60df3c92, 0x60dac50460c5ac0d, 0x60c3b85a60bc7c5e, 0x60b19f3b60b10989, 0x609f3504609e51e6, 0x609bb0d4609b997e, 0x609330d1608046d4, 0x607cd15e6073c613, 0x607144846069ffda, 0x6065dd3c6065a871, 0x60659f506063c510, 0x6061aa9460602ec9, 0x605cbd90605986b1, 0x6054175e603d9241], fw [0x63b4f752639a964a, 0x6398b74063975904, 0x639617dc63953b90, 0x638d3c36638b8b72, 0x637fc006637ad237, 0x6372f8a1636535d8, 0x63522a0d634896e0, 0x634659496341323e, 0x633406ad6325ec49, 0x631bf689631ad2cf, 0x6310650c63097171, 0x6301806962ef7b00, 0x62eeab3a62ee59cc, 0x62ee1cec62ed7b2e, 0x62e8181b62e7f93c, 0x62e11b3962c943bd, 0x62c69d3062c65e0f, 0x62b94fc962b7e6d0, 0x62b46fbb62961ca3, 0x62917543628c6d60, 0x628bc836628baf16, 0x6277428f62701164, 0x626ca57f626b020f, 0x626aa73c62686ca4, 0x625be5fa6257d7f8, 0x62545b50624fe568, 0x624334ce62413c8e, 0x623d7e276238dbe4, 0x6231228a622cd4a5, 0x62132f69620e1632, 0x62094e20620297be, 0x61fb9dcf61f8c9d4], fw [0x6545d8ff653a05ef, 0x65316efb65295da4, 0x652298e665129d10, 0x65116e5c64fc7b48, 0x64f4989164e86ea0, 0x64e7965a64e36655, 0x64da6e2664d6bece, 0x64d4115164d35307, 0x64d00eca64c9741c, 0x64c6ada064c2418b, 0x64be89fe64bd0d74, 0x64b4497064b01095, 0x64affb5264afb734, 0x64a389eb64998b24, 0x6494dc326494bdbf, 0x648fe687648ad8bf, 0x648a31df6488fd30, 0x6484b22c645a0fd3, 0x6458af99644e7191, 0x64457a5c6436cd67, 0x6435ab146430b828, 0x642f86ad642f6efb, 0x6426204d6414ce43, 0x64126866640f9f7a, 0x6401b8ff6400a779, 0x63f7c41063f4b45d, 0x63f32f2f63ed2cba, 0x63e850f163e1685b, 0x63e11edd63df9a35, 0x63d0e17f63ce6188, 0x63cbd62d63c8ad89, 0x63c56a5263ba2ef2], fw [0x669a027366961582, 0x668bf6fa668b427b, 0x6687a5fd66864b12, 0x6684eb5166810ff0, 0x6672830a66726880, 0x6667e11e66648d4f, 0x6647201d6646c0b1, 0x664476ed6643c8fa, 0x663f68016638194a, 0x662e7235662a04f1, 0x6629e47f6628694f, 0x6627b3d0661e4cf6, 0x66196caa66190068, 0x6616c3c9661662ea, 0x66156fe6660e4fdb, 0x6608ef7f6603aac2, 0x65fae00965f5090f, 0x65f23d3165f204ae, 0x65f0536c65f00f79, 0x65ecb3e965e867c1, 0x65d97cc965c73c5a, 0x65c4a89765c3f043, 0x65c2062165b83330, 0x65af301e65ac4804, 0x65a779af659c1246, 0x658c79d465891e7e, 0x65877d8b6583737b, 0x65818c54657facf6, 0x6572218f657075ff, 0x656b913f6564e195, 0x6551e159654de3bd, 0x65487b1465476b09], fw [0x68142dad68140be3, 0x681123c3680ce246, 0x680c4c8867fb3f7b, 0x67f8b96d67f47c65, 0x67e8c38a67e7b385, 0x67e66d6467e3cfe6, 0x67e3b63767d8b1bb, 0x67cb176c67c1a206, 0x67bf52c367bf42e7, 0x67b70baa67b4c4e9, 0x67aa22fd67a90130, 0x679e270e67995344, 0x67970e2467917f30, 0x67901f05678a4258, 0x6781a9e0677b206c, 0x677ab82e67710195, 0x67702e5d676bbe45, 0x676843b667678ef3, 0x6767882d67675ccf, 0x6758a4c967586f29, 0x67464078673f9809, 0x672eebdb672aa9a0, 0x672a2ce46722048e, 0x67197ebd6716a97c, 0x6715d2c4671413e7, 0x6710836967097e39, 0x67018c4e66ede32c, 0x66dc802366dbef81, 0x66d9b7eb66c126d2, 0x66b69b2066b4aa94, 0x66b4543b66ab2147, 0x66aaa2ab66a5323a], fw [0x6a1ab5d26a0ea671, 0x6a06f6b469f1c6ee, 0x69e4a3c569d1b3e1, 0x69cfcf1469c8e167, 0x69c231dc69bd43df, 0x69b6c3ee69afddef, 0x69a10742698dc0ba, 0x6988d7d46980a3f4, 0x695bb9746958275a, 0x6957a2096956e227, 0x695045cc6948252a, 0x69448d4e69415cdb, 0x6930a54269186aac, 0x69132607691314f9, 0x6912efe868ff9e6a, 0x68fe357668fb8c6b, 0x68f538de68efcf65, 0x68e73fe668deefc9, 0x68d8a1a268bdd175, 0x68af850f68aa798f, 0x68a89eac68a709ce, 0x68a4f77b689f6c4b, 0x689d61a3689a8b79, 0x687feffd686f57c1, 0x685e67ba685cfd04, 0x685cde366859570e, 0x684de39e684c93d9, 0x683e115b68396f88, 0x683457da6833bbd3, 0x683182e868295662, 0x682916fc6828bc4d, 0x681bf9ca6814a048], fw [0x6b88ea8c6b8456a2, 0x6b8020556b7ff033, 0x6b7f557e6b765554, 0x6b74e2206b73dee3, 0x6b68149d6b6367be, 0x6b617fa66b592c1b, 0x6b526e606b4c6ef2, 0x6b48c7f46b45f9c8, 0x6b3afc786b37b6d6, 0x6b2ca8556b268cbc, 0x6b1365466b05b93e, 0x6b04fc766aff32ad, 0x6afa6ab16af944d0, 0x6ae9b4636ae50594, 0x6ade89a36ade3ddb, 0x6addded76ada9ece, 0x6ad827b16ad5d99b, 0x6acab7746ac882eb, 0x6ac5e2fe6abdcea3, 0x6ab9c63b6ab680d7, 0x6ab42e826aa83c75, 0x6aa32cad6aa1debe, 0x6a9da9a96a96fc11, 0x6a90d0226a8201b2, 0x6a8113796a7d8de1, 0x6a7d33626a78b8c2, 0x6a76ca396a7690e8, 0x6a7372bf6a6cd947, 0x6a6309376a580e62, 0x6a4f94576a48ac9e, 0x6a461f436a377edc, 0x6a2e90556a2556d4], fw [0x6cf548316cf13087, 0x6cebe44c6ce9e65a, 0x6ce3afa06cdea002, 0x6cd9df906cd16f57, 0x6cc9a5a36cc67dc3, 0x6cc531d26cbea187, 0x6cbe34d96cb1a7be, 0x6cae68486cab2af7, 0x6ca197546c973848, 0x6c9082186c8ea168, 0x6c89f72d6c866a44, 0x6c8075d16c7bf755, 0x6c75b1886c74e389, 0x6c6f38b96c6df55c, 0x6c6cfcc26c68ce9b, 0x6c64819b6c5bd7be, 0x6c595f3c6c564bc0, 0x6c423b4e6c421de9, 0x6c4147dd6c412c48, 0x6c36a9196c34977b, 0x6c2b87836c236a48, 0x6c14d52d6c126e78, 0x6c0e763f6bfa696d, 0x6bf8b2166bee81bc, 0x6bd6990d6bc6f83f, 0x6bc5ab506bc0dca6, 0x6bbe15776bbc5690, 0x6bb3d1f76ba68095, 0x6ba4577e6b9e965b, 0x6b9a47916b97e9bd, 0x6b9653576b93140e, 0x6b8f2a9c6b8c313f], fw [0x6e70d29f6e6e816d, 0x6e5e10286e5442f6, 0x6e5215e46e50ec45, 0x6e4fbe536e3f9915, 0x6e20f2736e1e3cfe, 0x6e10158d6e0eb4d9, 0x6e03caf46e02fddf, 0x6df2d2bd6de24229, 0x6de1eb826ddcaff2, 0x6dda3ca16dd0e347, 0x6dc7c4466dbb8825, 0x6db61e336db4194f, 0x6daf2ed96dacd0fb, 0x6da9e0386da6ddbf, 0x6d9d2ef06d932e03, 0x6d92aa7d6d87f88d, 0x6d861fc56d858919, 0x6d81c8c56d7f4dfb, 0x6d78eaf86d71492a, 0x6d711b576d6f1a63, 0x6d6870696d60ab5f, 0x6d604b056d5f65c1, 0x6d5913686d514555, 0x6d4d5d2f6d4b810b, 0x6d49737f6d44ba93, 0x6d44a7716d442a5e, 0x6d34c7096d342d64, 0x6d2ed99e6d2d2c01, 0x6d25e1cc6d1f0aa5, 0x6d1d7d8c6d1bce49, 0x6d0ab90d6d031e85, 0x6cfd8f6e6cfb7db6], fw [0x6ff2622e6fed2c3e, 0x6fe55d626fdad1f4, 0x6fdaa4856fd6617c, 0x6fc9196e6fc8f8ec, 0x6fc5bb6b6fc4ed0c, 0x6fb99d916faa8379, 0x6fa6babe6fa51b1d, 0x6f9ace646f8fca1c, 0x6f8f16366f838b2f, 0x6f828a146f744abb, 0x6f7203476f6c5aac, 0x6f5eb42b6f5c9eb3, 0x6f5b69b56f589b8e, 0x6f54fd7f6f4e0d92, 0x6f4a89776f4a645b, 0x6f4811dc6f4657d1, 0x6f3666a36f244412, 0x6f18ee076f0e7b20, 0x6f0458c46efe8200, 0x6ef860126ef67831, 0x6ef60c396ef47288, 0x6ee93b456ee2d255, 0x6edf10096ed82609, 0x6ecafc6a6ebd9fa6, 0x6eb727286eae6e6a, 0x6ea37baf6ea1032d, 0x6e9edc536e9d4dc9, 0x6e97722e6e8daf90, 0x6e89c1da6e885425, 0x6e844bd26e841bd4, 0x6e7c3b6c6e79f072, 0x6e7352f76e70df6b], fw [0x7183b56b717e9298, 0x7176f7e5716f4310, 0x7163f31c7161a853, 0x715d79c1715a375e, 0x714f2a22714d3695, 0x7149d75071437a4f, 0x7143646171330b3c, 0x712ffd7e7128fcf0, 0x7112c1e1710956c6, 0x7105439770f68e69, 0x70f0a0f870f06094, 0x70e9288a70e7fc2c, 0x70e50fe070e1182b, 0x70df60c470d17fd1, 0x70cf656870cc3dad, 0x70cb554a70c47f24, 0x70be91c770b8d447, 0x70b5fce270b50c98, 0x70b485b970b38db6, 0x70afb62370ad6407, 0x70a5417e709f7fed, 0x7098947970989036, 0x708899b0707ee6f5, 0x707b0d377079d180, 0x7078b28f7077650a, 0x707719937074e0fc, 0x70617b7a705d240b, 0x704d75747047ee70, 0x703b3b877033b2cc, 0x7029c7ae7024e022, 0x7023586f70171af0, 0x700c7b806ff6d2ca], fw [0x7342134073405226, 0x73356f65732f3a5d, 0x732daa26732cb3d1, 0x73244744732368d1, 0x73220c1a731bed91, 0x7313e19e73129fe1, 0x730a72ca730a1e36, 0x73049d4273007838, 0x72f5e59172f4792c, 0x72e7d73572e72e24, 0x72e64eab72e26ef5, 0x72da708972cd1b2e, 0x72cae80472bc84ed, 0x72af6fb772a9ec8c, 0x72a68d5972a01e5e, 0x729f11a2728d13ab, 0x7281a942727fb953, 0x727b56bd726f9ee2, 0x726b90e47266d840, 0x7266a9fd725503c0, 0x724b50c9723969f5, 0x7234e8437223aa75, 0x721cdb94720a64a3, 0x720749a871f71644, 0x71f26a9f71eebc25, 0x71e442e871d94c7d, 0x71d9322b71d3e37e, 0x71cf340371bfd418, 0x71b7051671b02f72, 0x71a64ef071a1e1ab, 0x71a02d16719e049d, 0x719238d27191eee7], fw [0x7504ed617500e106, 0x74fd9edb74fca759, 0x74f176dd74ecc6c9, 0x74e5a60374d90c94, 0x74cd3d8c74ccfef6, 0x74ccc28a74bec5ee, 0x74bea87174bb7b9e, 0x74ac901774a650e0, 0x7497ee6d74902cc4, 0x748ee447748c73fb, 0x74840e917481c6ab, 0x74772814746c7e9e, 0x74631dce7441e9ec, 0x7438fde074366016, 0x7432592274293677, 0x74247604741d7d37, 0x741c64dc7415f5cf, 0x741056ff740b8657, 0x7401e87f73fc4a2d, 0x73f29d7f73f1b196, 0x73edd99473ead99d, 0x73e726d773d82a7f, 0x73d4102a73c63689, 0x73c1fb3273bb5cfc, 0x73b6f1c273ae3188, 0x73aaade373a36f8a, 0x7395bfbc7395ba56, 0x738472127370a0e1, 0x736ceee673694567, 0x736520d473616519, 0x735c66bd73565112, 0x73540b987350bf44], fw [0x767d83237679fd13, 0x76655b69765d99c0, 0x76532a4876498c70, 0x7646fab176417cd9, 0x763d9ad1763cc14c, 0x7636539776357be1, 0x7633a0d576327d8e, 0x762d8d807626efbf, 0x7624071b76222097, 0x761aee9b76170e54, 0x7615e91a76092587, 0x75f9ebc675f9eaf6, 0x75f686d675f06d21, 0x75e90a3375e78aee, 0x75e661ac75e1d88e, 0x75dd5e4775dca99b, 0x75ce094875c1d3e9, 0x75aa480675a3b1b1, 0x759e4f5c759b30f0, 0x7589b73175842bcb, 0x75836f37757fb189, 0x757ac056756beb35, 0x756308ec75622bc5, 0x7560821c7554fe3b, 0x755051d175446335, 0x75444284753f9852, 0x753f4c98753bb1b0, 0x7537339475349b89, 0x75307c77752ed215, 0x752d3330751eec5a, 0x750b62a5750994c6, 0x750964b375060a54], fw [0x77fa614177e97361, 0x77e44dc977e1a9df, 0x77d8334f77d3804e, 0x77d1604677ca2993, 0x77bfb47e77b6772f, 0x77b5ae8077ab49ba, 0x77aaacdd77a5ba79, 0x77a028e5779b5806, 0x779aced177932250, 0x7791afdf77906c9e, 0x7787ff957786f089, 0x7784142c777fd8e8, 0x777b4bf47778a365, 0x776a3ec8776772ea, 0x776544337750faf1, 0x7750a95d774aa684, 0x774750d57744d655, 0x77436f4e77427cf5, 0x772af44a7727c2a3, 0x7720b3ef7714a2e7, 0x7713804077136142, 0x7711559b770e9f73, 0x770aeff076fd4681, 0x76f11b2f76edebb1, 0x76ed23c476e96c59, 0x76e1899976d32400, 0x76c9803f76c6acaa, 0x76c3ed3176c164cb, 0x76b1b53d76a600a8, 0x76a3d8f276996efb, 0x769823a57696f646, 0x768dc1c976832106], fw [0x793945f2793511c8, 0x7934c7b579311b5b, 0x7930a7eb792dd12e, 0x792d83a0792d24f1, 0x792998df791f8c21, 0x791c2a5479176f0c, 0x7911ebb2790f8149, 0x7904d93478fde746, 0x78f620b878e6caeb, 0x78e4a9dd78e494ba, 0x78dec29778d565ba, 0x78d1c3a378cc2c90, 0x78bd8dd378b93981, 0x78b71a5478b0e4c8, 0x7898df88788d3109, 0x788920ca7877941b, 0x78706460786a6dda, 0x7869c488786822e2, 0x7868013b785eb245, 0x785d8d0b7852983d, 0x784af01f784a6914, 0x7848220d7844fcc7, 0x7843d6fe78405964, 0x783e73bf783a1013, 0x78364da27828a824, 0x7827d1d2782108a4, 0x781f8b07781b25b6, 0x781358f5781236aa, 0x78122ca2780b25ca, 0x780b07cd7809086d, 0x78088e2477ff14c1, 0x77fcfb8d77fcaf35], fw [0x7abd70577abc6c87, 0x7ab211cb7aa29cd1, 0x7a94222f7a916388, 0x7a8e74ea7a8b7aef, 0x7a81b4047a810be6, 0x7a7bbce07a79243f, 0x7a7063ff7a62cc8b, 0x7a62c9a77a59d093, 0x7a56ca637a3bc173, 0x7a3940ad7a335f77, 0x7a2b87217a2b7799, 0x7a2305ff7a2284c4, 0x7a20e4477a1fd740, 0x7a17f91b7a0dc660, 0x7a0c92487a0c9011, 0x7a0a95b77a065b08, 0x7a0629da79f8afa1, 0x79e79c3979e30727, 0x79de7cb679d89ed9, 0x79d73f5779c32deb, 0x79b2b57979af16db, 0x79aeab6e79ace824, 0x7992beac798ef4c6, 0x798cdc01798c7a46, 0x798886007984031f, 0x797b65007977e12f, 0x79738c367972425e, 0x797094fd795da71f, 0x795abebd79564364, 0x795293e179516851, 0x7941acac794187ad, 0x793ef1147939eee3], fw [0x7c60628d7c59c05c, 0x7c5997417c543639, 0x7c4b84887c47a666, 0x7c436ecf7c2ca8eb, 0x7c2757147c1817f8, 0x7c1038be7c0cb941, 0x7c0932ef7bfae00e, 0x7bf11e9f7bed33ba, 0x7be566177bd83720, 0x7bd62dac7bd57cb5, 0x7bd29b9d7bd0b6c9, 0x7bcd3c157bcc7b8b, 0x7bc97fb37bc4f018, 0x7bbcf76c7bbb3027, 0x7bb9e64f7bb220d6, 0x7bb012487babe9b2, 0x7ba708f57ba4ac53, 0x7b9d3f797b9a0019, 0x7b9961857b990c42, 0x7b82839c7b7928a8, 0x7b7527917b715372, 0x7b5ed0177b5864a8, 0x7b51701b7b49d513, 0x7b36e6ef7b2be011, 0x7b29921e7b28cbbf, 0x7b2374487b1ec67a, 0x7b1b59357b15c25e, 0x7b102ceb7b0da6a2, 0x7b0b12927b06d484, 0x7b02aff77afa91ed, 0x7af36a137ae7d0a6, 0x7ad4d4fa7acfbdad], fw [0x7e2d651c7e286a10, 0x7e2300267e1c09df, 0x7e1b591a7e164d6b, 0x7e1246eb7e1123a4, 0x7e023efc7df51a61, 0x7df33cb47ded4e29, 0x7dea84627dd653d2, 0x7dbd42aa7db8f763, 0x7db216fc7da27717, 0x7da126b77da00899, 0x7d9a92867d91ae66, 0x7d8383267d7d8fb9, 0x7d78b0997d7898fd, 0x7d6525ac7d62fc57, 0x7d57dc9d7d5296c8, 0x7d4aa8377d497357, 0x7d3acb227d351717, 0x7d2f74977d25f2b8, 0x7d1ba8327d12ca08, 0x7d12bdd77d11197d, 0x7d0bd9467d0379ff, 0x7d02bd567d00ed55, 0x7cfa58a57cf68062, 0x7ce79d257ce1e984, 0x7cd2d2be7cd01cf3, 0x7ccb2dbf7cc360d1, 0x7cc0c8307cb34034, 0x7cad71787c9d039a, 0x7c9752ea7c8cbbcc, 0x7c8c29257c8c16f2, 0x7c83b6057c7faac0, 0x7c6888387c63cf9d], fw [0x80355e75802de770, 0x80256cac8022028f, 0x80170cb28010eb3f, 0x8003d4a98001b945, 0x7fface357fef72a6, 0x7fee620b7fe44806, 0x7fe291a77fe27c9e, 0x7fd0e7fb7fc5f5f2, 0x7fbd555b7fb89aee, 0x7fa708cf7f94203d, 0x7f92cb867f911748, 0x7f8a6c6d7f869fe9, 0x7f732baf7f611a8c, 0x7f5f1b627f543720, 0x7f4b32107f48b8c7, 0x7f4480db7f42a90e, 0x7f2a45bc7f24a1b3, 0x7f1e764a7f1ac976, 0x7f1a19907f155804, 0x7f06db9a7ef4435d, 0x7eef45907ee9d7a2, 0x7ee6c4627edf7605, 0x7edf4f257ed00bec, 0x7ece88187ecc8c75, 0x7ebfe3667eb1ffe3, 0x7eab738e7ea51d28, 0x7e9e26687e9a1e7c, 0x7e9a14a37e978255, 0x7e8042157e70e3c5, 0x7e6f16577e6c979e, 0x7e416af67e397e95, 0x7e38c2907e33fd17], fw [0x8200fa2b81fd7a30, 0x81f790e881f57803, 0x81f325cb81e7fcdd, 0x81dbc42e81ce43da, 0x81cd4c4f81c1b358, 0x81b9c09c81b37535, 0x81aef4fb81a9eaea, 0x81a11105819dc303, 0x819bdb11819a0c0d, 0x81920b01818d3755, 0x8187529781868b5d, 0x8182e2e8817164eb, 0x81672c16815868f7, 0x8156c0c88154c811, 0x814b76028145e1fc, 0x8143a02481437f7d, 0x814028fa8135b777, 0x81335f8c812b7622, 0x812ac3a78115a6f5, 0x810870ee80fc670f, 0x80fa6c3f80f05722, 0x80efe48680eadd89, 0x80e488f680d83870, 0x80caab9480caa6bd, 0x80afaa2880ae8cae, 0x80a8646c809d176c, 0x8093faf680816423, 0x80785230806b5b0e, 0x806aa4178067a90b, 0x8060c8e1805345fa, 0x80441573803c9f0a, 0x803a3dca80363e3f], fw [0x83c6d0d883c67f80, 0x83bf5b3f83bba979, 0x83b9722c83ab6422, 0x83a932fc83a72b47, 0x83a39034839a1e32, 0x83920443838bd871, 0x838b236e838acc17, 0x838669f883860283, 0x837d634c8366cb59, 0x835380ea834fca4b, 0x834cc05b834c88d3, 0x8347ab368343bf01, 0x8341b62a832fa839, 0x832e72a3832c2f96, 0x830cf4c282ec5894, 0x82e4fb7182e1d075, 0x82dcd70e82d898c6, 0x82d1437582cd397a, 0x82c9947682bff621, 0x82b703f482b2bc2d, 0x82ac120482a8e1d3, 0x829b63ce829a913d, 0x8298cdaf827bf9aa, 0x827ab4e08275b17e, 0x827429928265eabf, 0x8262bafa82610e4c, 0x825c6877825c0342, 0x8254596d823b216d, 0x822c57e8821bee28, 0x82195c84820d133b, 0x820846598207aacc, 0x8207aac68205e4c6], fw [0x8561499185610983, 0x855b4ee385590842, 0x85553d7c8554a5b5, 0x854e59fd854e07a9, 0x8529746685214006, 0x85162830851583e2, 0x850ac60d85056a8d, 0x8502ad1084fa601e, 0x84f1ec4c84ec45ee, 0x84e9fe3e84e75e78, 0x84d0977b84cf368d, 0x84cf050f84ce600f, 0x84ccb5e884becc11, 0x84bd556f84bc1253, 0x84baf68384b99219, 0x84ac167a84a605c2, 0x84a48df784861129, 0x847874d784707623, 0x8467f27e8467d845, 0x8462abf1845943d0, 0x84507b9e844d3ba5, 0x84487b6184415507, 0x843fbfe7843d8932, 0x8439bc4d84368a4e, 0x843442e5842af93f, 0x842aeb7c841391d9, 0x83fec98183f54521, 0x83f3a85783e1affe, 0x83df239e83dea9c7, 0x83d4c61583cad1ab, 0x83ca6db983c8c396, 0x83c71e1283c70e42], fw [0x86d97f0c86d8ed31, 0x86d8a46786d36edd, 0x86d0d8a986d0a082, 0x86c2321e86c0eb08, 0x86b01a4b86af7c36, 0x8699bba386981f8f, 0x868c7a23867ccce5, 0x867a906186728f6d, 0x866e78fc866ddb92, 0x8662d8f78662227f, 0x8660e94f865d0b23, 0x8656ade28651bb2c, 0x864ed07a8643392b, 0x863d79f286319aa0, 0x862d4a0b86226c41, 0x861146ee860ec203, 0x8603fd838601afe1, 0x85fae92585f0d6ed, 0x85eb6aa485e6cfd6, 0x85e5ef8f85c8fe0f, 0x85c7c1cf85bdbbd1, 0x85bab6b685b76b42, 0x85b6708285b5f672, 0x85b42d2085ae6f4a, 0x85ac723485a8f23c, 0x85a2367685a0ef37, 0x859c4ca485983ea7, 0x858d3034858c217d, 0x858af0bd8587530e, 0x857a54ca857684c4, 0x85761694857184a3, 0x856f8816856cb792], fw [0x88e579ab88e36db4, 0x88ce3e4188bd57ef, 0x88babe8388ba204f, 0x88b825e888a4af14, 0x8897db25888add1c, 0x88885ae888884e47, 0x888084d7885e9b9c, 0x8854c9a188545e09, 0x8851eb58884f420c, 0x884e1d8a88485272, 0x8833a04088309c5f, 0x882fdfe7882f7c02, 0x88224844881e9a62, 0x881e4eb08818f6d2, 0x8812a30887f213f8, 0x87dadb0987c1ee41, 0x87b72c0787b6b8bf, 0x87ae6b0187abf330, 0x87a8114f87970217, 0x8796b4798795fdee, 0x8795094d87947c55, 0x87930fa487926626, 0x878cc7f0877fee80, 0x876ae67f8753f8e8, 0x8747c5e48742c27b, 0x8733e9df87326f79, 0x872a6fd587287863, 0x8725b8488720984e, 0x871a0bed87101536, 0x870fa1ca870bb9e0, 0x86f5358c86f1bc38, 0x86f15e6186e0bf00], fw [0x8a66f5578a6268cb, 0x8a608f728a58295a, 0x8a4898b78a445980, 0x8a3e94198a3d147a, 0x8a3353788a2ed188, 0x8a2eb81a8a2c563a, 0x8a28e5b78a23c307, 0x8a227efa8a2001e7, 0x8a14d1e18a0bfbb7, 0x8a08e4f38a064a3b, 0x8a043fcf89f60ef2, 0x89efb54089dda4ee, 0x89dc204689d78b61, 0x89d5c70d89d4f675, 0x89d496eb89c8c2b4, 0x89bc501089960e83, 0x8994c45b8990816e, 0x8980b303897a67c2, 0x896de4eb896d5c39, 0x8968d9b08967534a, 0x8965be6c894a4917, 0x8946eab0893e42af, 0x893c5fab893ab6b9, 0x893933db8933ed62, 0x893218c7892cb3a4, 0x892b81998925581f, 0x89219b38892122fd, 0x89200cf5891e5b34, 0x891c3da089187c9a, 0x88ffbea388f7be3c, 0x88f03e5088ec9492, 0x88e9de0b88e6396f], fw [0x8c12e8fb8c065be5, 0x8c0144cc8bf8a08f, 0x8bf3bf1e8beb7836, 0x8bd602da8bd35278, 0x8bcbd79e8bc1c466, 0x8bc19fca8bc0c055, 0x8bbe62f28bbc4c84, 0x8bb5bc398bb1dd54, 0x8bacd02e8ba15880, 0x8b98b2068b9482af, 0x8b91ed088b8e52fa, 0x8b88ffe58b8468a6, 0x8b84039c8b80d7cc, 0x8b809f138b707cbb, 0x8b6cfc108b6bf1b1, 0x8b67f4ed8b58c81d, 0x8b505ea18b478e16, 0x8b4762948b430652, 0x8b3ceaa08b3309d9, 0x8b22a2358b1db20c, 0x8b0e7cb38b00ea4a, 0x8ae4f4b18ad846eb, 0x8ad82ab18acc94db, 0x8ac7a9b98abdfdff, 0x8abb100f8ab8cd70, 0x8ab48bdb8ab12c5d, 0x8ab044818a98fec3, 0x8a9424438a916243, 0x8a8c8af68a8995bf, 0x8a7bd7d08a7b7154, 0x8a7af2bd8a761680, 0x8a6d19798a6af995], fw [0x8da7752f8da32491, 0x8d9802928d9271af, 0x8d8ede138d8c6678, 0x8d8bf48f8d881287, 0x8d833de58d75776c, 0x8d6d7f598d64c9c7, 0x8d552ada8d501136, 0x8d429b148d420408, 0x8d37a0a38d3410ae, 0x8d2fe46d8d2cdc10, 0x8d2b71ec8d242a8b, 0x8d21e59c8d1bab7c, 0x8d12dc5d8d095905, 0x8d00920e8cfdfc61, 0x8cfa18918cf7bc4b, 0x8cdcca518cd90634, 0x8cd42ee78cd03dd1, 0x8ccddda28cb75ae8, 0x8cb7443d8cb519ef, 0x8cb321318ca22bcd, 0x8c9e1d5d8c99b308, 0x8c9467558c8bfd71, 0x8c887d0b8c7f133f, 0x8c7a306e8c79ebc8, 0x8c7717c48c770e7c, 0x8c7548438c7476fb, 0x8c7052c48c6f091b, 0x8c57e0f88c366f27, 0x8c349f5b8c345066, 0x8c2fd5c78c2e8db9, 0x8c2e27328c2a741f, 0x8c1cfc7e8c1955a2], fw [0x8f7311648f6f008c, 0x8f6c5a4d8f6bce7c, 0x8f6099438f55ca5a, 0x8f557f838f536838, 0x8f4bb6738f390b81, 0x8f32d0f88f2e4322, 0x8f28537a8f233e3f, 0x8f1a8a1d8f17e1c2, 0x8f177f8f8f14f0bd, 0x8f1258c18f0f9b0a, 0x8f02faca8efefed9, 0x8efc31a48efc1a7f, 0x8ef72c388ee0e646, 0x8ed994778ed0749e, 0x8ec7cdf28ec37bab, 0x8ec321798ebcb751, 0x8ebb25048eaa4254, 0x8ea524bd8e9eaac7, 0x8e8cf4ab8e8478f4, 0x8e837baf8e82a70a, 0x8e81d9368e7aa5e1, 0x8e4b9ae48e452844, 0x8e3ae8268e346abb, 0x8e3041e48e25dc73, 0x8e1f0c308e1af669, 0x8e18f8908e126f69, 0x8e1126598e0f885f, 0x8e0968578e00111d, 0x8dff89768df2e77e, 0x8df1d9148de17b96, 0x8de055f78dd0e805, 0x8db14afa8daf373e], fw [0x917f74a191793b90, 0x9175ef4f917513d6, 0x9172716f91706a45, 0x916eb350916d8d4d, 0x9159fcb291466f7b, 0x91426b7b91343ce7, 0x912eb18191263266, 0x9113f6469107abd0, 0x90f2fd5f90f2caab, 0x90eca74f90e7f719, 0x90e1afa390dac3ec, 0x90da992f90d067c6, 0x90cb1fa090c61bfc, 0x90c13d1590b0b493, 0x90ae534290a74a24, 0x90a2037b908c0a2c, 0x9086460e90842514, 0x90665dc290557cf2, 0x9054947390528dda, 0x904bbe67904644d4, 0x9043562a90420d7b, 0x9034dab79033f4f9, 0x9032cef39030d975, 0x902d23d59027b0cc, 0x9022479a901ded5f, 0x900a0fd98ff89b87, 0x8ff0d8f58fedda56, 0x8fec761d8fd39880, 0x8fcf0b1b8fc4e8e9, 0x8fc3585f8fbfd3fc, 0x8fad790e8f8c9ba5, 0x8f8ba17b8f7d2a05], fw [0x92e1dc8f92dace55, 0x92d518cc92d506d7, 0x92d3a4c392d16111, 0x92ce8a3b92c303d4, 0x92c25d7e92bad0dd, 0x92b9826a92ab2a10, 0x92a54c3a928e1e7a, 0x9287c9d792815ea5, 0x927c939e92787d66, 0x92703503926b5352, 0x9267bb9392631c31, 0x925c4c7f925bdf6b, 0x92556a8d9252d1d1, 0x924ee3b49246c29f, 0x92423389923fe1c7, 0x923d140992392df2, 0x92387ce692350c8a, 0x922e36fa9228634c, 0x92280d949211f44c, 0x92115b3e920afc50, 0x92097fc791fdaffe, 0x91fd29a291fb9d0c, 0x91f4122691d4b8d4, 0x91d4547691ce8cd1, 0x91ccef5191c829b0, 0x91beff9991becbb6, 0x91b77acc91b00572, 0x91a68a6991a5591c, 0x91a48c2491a0e5d8, 0x919724499192d968, 0x9185f5409185709d, 0x91828ade918267e4], fw [0x944e9bf5944c4464, 0x9447bc409434b632, 0x941ece88941d8004, 0x94163c8d9414868a, 0x94118162941024ad, 0x9409ab0894084021, 0x940090d394005105, 0x93fc081393f98df6, 0x93f7fbb893ef58ce, 0x93e820be93dec83a, 0x93d3648c93ce5e7f, 0x93c419a893c30cc3, 0x93c0401493bcb7c7, 0x93b80e3693a66649, 0x939d6b929396429f, 0x93942aec93921e1c, 0x938f308e938dfee6, 0x938c76eb93847e9e, 0x937a83a593787688, 0x936e52d4936da168, 0x936c898e9364f67a, 0x935d3170934e33e7, 0x9347734a9345f990, 0x9322aed6932267dd, 0x931fcb3d931b90b6, 0x93185e2e9312cd50, 0x930af401930a7968, 0x9305a6a792fe2cdb, 0x92fd312192fb61e9, 0x92ee2cc492e9a76c, 0x92e8cc4892e7a97a, 0x92e7253f92e1f44f], fw [0x961c1a289617042b, 0x960eb563960c8d4f, 0x960bbd999609093c, 0x9608821c960838d4, 0x95ff83e595ee4c15, 0x95e0870b95dc26c5, 0x95cd0a7a95b53c1c, 0x95b4008195a1e827, 0x9591875195869d95, 0x958584d4958580fc, 0x95853d619577fcdb, 0x95721969956557b1, 0x9560021f95550f36, 0x9551fcd0954e4d4d, 0x954a44fa954382af, 0x9533dbfe95299840, 0x952964099527c5ba, 0x951f52a89501265b, 0x94fd594c94f9be20, 0x94d9d84994d478f9, 0x94cfb91294c480e5, 0x94b3b99094b02f29, 0x94aecb6d94a83b51, 0x94a27f0394a273d3, 0x949d0e7e9499e4e6, 0x948c3bd99484da36, 0x9481784c9480d1e3, 0x947f4dd2947c0fb0, 0x9470d4cc946adf02, 0x945f8110945ddcea, 0x945ab944945a6bb1, 0x945a239e9456bd29], fw [0x97b18e8d97acce0e, 0x97a4fcac97a22e79, 0x979e1bd4979cb327, 0x979be886979a5d6b, 0x9797ca3a97955d7a, 0x9793fc60978d6a64, 0x978994c29785aa4e, 0x97803b7c978005a2, 0x977df6ee977b3c7f, 0x97787916975e1be1, 0x975ce9aa974bb033, 0x974b4b1b974391f8, 0x973de148972f914d, 0x9726c8a497260842, 0x9724fd399723c0e5, 0x97075e9b96f8f78f, 0x96e4616d96d67f4b, 0x96d2bbdc96c503ca, 0x96bf322796b67823, 0x96b55a5896b282f3, 0x96b00dc796a37082, 0x96a1c78f96975115, 0x96829757967d6d70, 0x9676f39a966751e2, 0x966523f59662b233, 0x965de07e9657c89e, 0x9655da2c96549529, 0x964fc2e1964ee548, 0x964834c4964673e9, 0x96410b74963f0d82, 0x9634ac3196317210, 0x96282b44961f5036], fw [0x99546d86994d6ca3, 0x994ce1b7993cd837, 0x993618ef992d0861, 0x992c055e99195b4e, 0x98fcfe4998f86cb1, 0x98f09e3c98e2e7f3, 0x98e2d4bc98def506, 0x98d98fea98d701ef, 0x98d5410398cc8ce1, 0x98cb8eb098cab031, 0x98c038cd989c391a, 0x989024c1988e17da, 0x9888af659886b173, 0x9884a6fa988394f8, 0x98802f2d987e2f53, 0x987a6e759875edd8, 0x986dc22d98662937, 0x9865bcf698635e51, 0x98607c3998565954, 0x984d62de984d5e16, 0x984c8da9984c66d1, 0x9849ae939838c75e, 0x9837ce5e9835f006, 0x9832ef5098249e52, 0x9820308698173268, 0x980ef9a19808bf11, 0x9806adab9801166b, 0x97ec4b1597df98b2, 0x97dad07b97d92b42, 0x97d8166697d58519, 0x97cbba1497c31e26, 0x97c152d397bfa0cc], fw [0x9aff11e19afc24d2, 0x9af69f2e9af2cf88, 0x9ae30c139ae01e54, 0x9ad5f43e9ac6c17d, 0x9ac31b679abb2e82, 0x9ab23ace9ab10101, 0x9aa9ddad9aa62aae, 0x9aa1633e9a9de56a, 0x9a94747e9a940ac2, 0x9a91f83b9a8fae82, 0x9a8b69ca9a8a5589, 0x9a8094a29a7a9341, 0x9a77557b9a6ec10b, 0x9a6c42439a638762, 0x9a5ed6599a593ef6, 0x9a58d4c09a569d92, 0x9a51ed419a48ba5c, 0x9a44a4329a3e6011, 0x9a369b0a9a21276c, 0x9a1f4bcf9a1a3d89, 0x9a0e69369a0cdd10, 0x9a080c689a01d55f, 0x99fa7a5699f5d7a3, 0x99e5f30b99de82cd, 0x99de0b3299cf7890, 0x99cb2c4a99c7a993, 0x99b143ee99af4f4e, 0x99a92c7d99a733f4, 0x999bddd59999b783, 0x9993297c9978ceb6, 0x997844e0996afbd1, 0x99674eba995c4f42], fw [0x9cc332bb9cc166d8, 0x9cbef96c9cbad0cf, 0x9cb3e6d39cb01215, 0x9ca37ff89c937c57, 0x9c84b5c89c738bbe, 0x9c6f3b239c65a2a1, 0x9c648f5b9c623120, 0x9c61e17a9c591d17, 0x9c53d71f9c4fb059, 0x9c49a80b9c497950, 0x9c4326389c423cb3, 0x9c3ae9659c3608fc, 0x9c2719819c1774ac, 0x9c1394659c11b02f, 0x9c07cd259c069607, 0x9c00e2349bfaea54, 0x9bf0981d9bed9b14, 0x9bec1f8c9bde5e9f, 0x9bddab6e9bdbd632, 0x9bd5ca0b9bd4eb39, 0x9bcc97689bc4e5ef, 0x9bbcd3819bb7e2e2, 0x9bb027ae9ba28ca1, 0x9ba1de269b9c1177, 0x9b9b80d59b97f4e1, 0x9b8cca019b8a08cb, 0x9b8800e89b84a199, 0x9b78b2899b654f62, 0x9b4cd7e29b4c48b0, 0x9b4b50eb9b406a7b, 0x9b3ec1189b3bd2a9, 0x9b33cdca9b154961], fw [0x9e5577269e480f2d, 0x9e428e459e3b9b8d, 0x9e3696249e319501, 0x9e2cf08f9e25461f, 0x9e22539a9e1eaf48, 0x9e1be2f29e1b4ac8, 0x9e0856619dfedf23, 0x9df30a369de66042, 0x9dd55dd79dbe87ef, 0x9db629d29db0942b, 0x9da72c909da6d13a, 0x9da106aa9d8ff636, 0x9d83769a9d81ebcb, 0x9d77d2059d68e1e6, 0x9d6671c09d5efd9f, 0x9d5d15be9d4de7ee, 0x9d4b5e3f9d470c6f, 0x9d418a3d9d402af0, 0x9d3e431f9d3a9354, 0x9d3650739d2fdd42, 0x9d2f88aa9d2ab004, 0x9d26c28c9d240413, 0x9d172ebe9d123985, 0x9d1006519d0d7008, 0x9d0b25849d0a3720, 0x9d0833879d07cdce, 0x9d0776019cff3989, 0x9cf959ae9cf1143c, 0x9ce4e8649ce2b65d, 0x9cdd077c9cd898ac, 0x9cd699339ccfdfde, 0x9ccfa8e89cc7f3ad], fw [0x9fed195f9fea69be, 0x9fe974d59fe8aa9b, 0x9fe74ad89fe6481e, 0x9fdd696a9fdc3dbd, 0x9fd1c3069fcd2b24, 0x9fc19b619fb1ffd6, 0x9f9ce43b9f9c8b08, 0x9f97b9059f930230, 0x9f8bc5b49f859544, 0x9f7890db9f69e39f, 0x9f6966779f664895, 0x9f65c3459f61efae, 0x9f5d1abe9f5a2d30, 0x9f5513f99f52c975, 0x9f4f7b409f4f19f2, 0x9f3ce2819f39a605, 0x9f3507409f34e130, 0x9f28c37a9f264ac0, 0x9f24ab6d9f18b065, 0x9f174cd99f05b097, 0x9f0130759eed647f, 0x9ee179cd9ee0c231, 0x9ed59ea99ed03b55, 0x9eca66369ec91858, 0x9eba13e49eb21abf, 0x9eaab4409ea6382d, 0x9ea036ff9e9b7b10, 0x9e99f0209e8831fa, 0x9e7cd5339e799933, 0x9e741a2c9e7038aa, 0x9e7012599e6bbaf1, 0x9e6a7bd79e5b3856], fw [0xa1a9fc81a1a782fc, 0xa19fcd3ca19bcee6, 0xa19a3c2aa18f9a8e, 0xa18d87dfa175aeb9, 0xa1653c6ca15ed0d2, 0xa157ab5ea154a58d, 0xa14eb785a14e32bc, 0xa13fc99aa138dd6b, 0xa12bd5baa1297eae, 0xa128aa85a1286622, 0xa12539cba11d6bb4, 0xa11b4c8ba11889ff, 0xa117df46a111a445, 0xa10a4f7da106940e, 0xa0f25831a0eff024, 0xa0e19411a0dc7e4a, 0xa0c83ca6a0c55e8c, 0xa0bb1bd5a0b9f668, 0xa0b53671a0b11ce9, 0xa0a7d49da09c5a1a, 0xa09306dfa092f5c3, 0xa092a348a07e3a15, 0xa07be7e4a07a666f, 0xa075f94fa06fcfd5, 0xa06cea10a060a1c9, 0xa05b61d1a05650c5, 0xa05548f1a04ecff0, 0xa0487e30a0476219, 0xa04434cda03ab606, 0xa02815eca01cb932, 0xa0160605a00536f3, 0xa002e1199fee84d2], fw [0xa366906ea355fe26, 0xa353b0f1a342f26e, 0xa33d0c16a338c15f, 0xa3375133a325637b, 0xa31b4b9da314dfa0, 0xa30d9f8ea30c40d9, 0xa305669da2f6deb6, 0xa2ee7776a2e0e0f0, 0xa2de6f95a2d8cab0, 0xa2d52baba2cb6350, 0xa2cb1e04a2c83395, 0xa2c7b3d0a2c0d936, 0xa2b773c6a2b69e94, 0xa2ac3905a2a2be07, 0xa293d8fba2832a1d, 0xa27ec48fa27d9396, 0xa2666f13a25f35d5, 0xa257131ea255425d, 0xa253da8aa25229e2, 0xa24c612ea2479fd7, 0xa245f454a2442288, 0xa240f06aa23f21d0, 0xa2258d55a223bdc1, 0xa21ef715a214cf15, 0xa20aff05a2093f52, 0xa1f7661fa1f73fe7, 0xa1f6b4fba1ee1511, 0xa1edf2a3a1ec9059, 0xa1de9bf9a1d07157, 0xa1c39941a1ba9021, 0xa1b97d7da1b80ced, 0xa1b710d3a1b4f72c], fw [0xa561223ea53da768, 0xa536ad17a5347250, 0xa52e1593a52381af, 0xa521dcf3a51cdc69, 0xa51c568ea5169fa1, 0xa50fda62a508ee04, 0xa4f118e6a4e7f19f, 0xa4e524d5a4de0592, 0xa4dd5197a4c53e6e, 0xa4b4a967a4ae85f4, 0xa4a06880a4a00cee, 0xa49e56f5a4869688, 0xa481f783a481c2b1, 0xa480b963a46d3146, 0xa46a9721a463f663, 0xa45e67a0a4548f6f, 0xa4526995a445225b, 0xa442d808a44260db, 0xa432c08ca430dd2b, 0xa42a9f76a42290f3, 0xa4188ff0a4127fdd, 0xa407a330a406cccf, 0xa3f1a072a3f12885, 0xa3ef26eda3ecb73f, 0xa3ded1ffa3cdfef4, 0xa3c80db7a3c57ac1, 0xa3be4490a3bb8dec, 0xa3a74ee2a3a427e4, 0xa39e39e3a3988330, 0xa396bd27a3948fd9, 0xa389caf5a37536aa, 0xa37379aba36790d5], fw [0xa781f7cea77f68f9, 0xa77e869aa77e574a, 0xa77c1641a769e4ca, 0xa7697222a75abceb, 0xa7565b3ea754ef08, 0xa75091f5a74dbef8, 0xa74aee53a748426d, 0xa73bb374a731874f, 0xa72749b8a71c4089, 0xa71962f6a718b1a8, 0xa7096af9a6eb7bfc, 0xa6e98adda6def0c3, 0xa6d4be81a6c966a2, 0xa6c6d006a6bd6e5a, 0xa6b90269a6b8c04f, 0xa6ab9a54a6986703, 0xa697bff2a6974393, 0xa68d18a0a68a74bc, 0xa683b078a677a309, 0xa668898aa66501d3, 0xa65c728ca65a23ce, 0xa62baafaa62b0491, 0xa621e640a61533f6, 0xa61392c3a60fdc47, 0xa5ef9c73a5ef8ed2, 0xa5ee0795a5e66a12, 0xa5e65576a5e487d1, 0xa5d93dd0a5c3ad84, 0xa5ba3bcfa5ae6713, 0xa5a0a97fa588fae8, 0xa5788779a56c331d, 0xa5637046a5616b90], fw [0xa9312ecea92cddd1, 0xa91cb07ea91999ac, 0xa917a054a9093ff1, 0xa904ba79a90340f7, 0xa8fa02e8a8e6cff2, 0xa8e5db03a8e19bff, 0xa8dd511ea8db1fe4, 0xa8d8878aa8d62226, 0xa8cfe853a8cb5469, 0xa8baa7baa8b08cb8, 0xa897bbd3a8943d02, 0xa8915d74a885cc4b, 0xa88352b9a87eb49d, 0xa87a83e3a86b4f32, 0xa85e6dfca8578b23, 0xa84cb183a8440147, 0xa84163c9a8326ecf, 0xa82cd4efa82a6c2c, 0xa8183dafa80f974c, 0xa80f9689a80e9600, 0xa809994ca804cc6a, 0xa801209ea800b24c, 0xa7f917f6a7f26772, 0xa7f08044a7e2e1dc, 0xa7c40f30a7ba6a63, 0xa7b80fe4a7b4714e, 0xa7b3d70ea7a45bbe, 0xa79e48c4a79bc9c6, 0xa79a4914a799b451, 0xa796921ea7968ad7, 0xa79620c0a78ff325, 0xa78f13b3a78da674], fw [0xaae78e3daae19338, 0xaada2bcaaad57a6e, 0xaacd1d8caaca6d2a, 0xaac80f6caac61f9f, 0xaab8b17faab6182a, 0xaab51b15aab2c0e4, 0xaab1a820aaa12bc7, 0xaa9cf33aaa8ccbd0, 0xaa8ba538aa8907ba, 0xaa7e3098aa7b1e4e, 0xaa7885f9aa74fae8, 0xaa743a5baa663d96, 0xaa612a68aa5eca70, 0xaa55c9e1aa519cf2, 0xaa513ed7aa450172, 0xaa41334baa3c45f8, 0xaa3adc79aa300ec9, 0xaa2a494aaa22a789, 0xaa16afd5aa1017ea, 0xaa0d7b8aaa0ac445, 0xaa03b29aaa03b0a7, 0xa9f42cdda9de360f, 0xa9d89630a9d08bee, 0xa9c4e0d2a9bbe150, 0xa9bb0a98a9b27c33, 0xa9b042c2a9ace1c8, 0xa9a7553ea9a5b90d, 0xa99d5e56a99d47d4, 0xa9883d38a983a5a8, 0xa973d64ba96a343b, 0xa9638dbca95bd2f4, 0xa9408230a937627b], fw [0xac81be6aac79633a, 0xac656130ac61e029, 0xac599134ac5333f3, 0xac4b568bac4936b7, 0xac410b17ac310e3f, 0xac2eaacaac29d01c, 0xac2316f7ac22d82f, 0xac2212ffac1f09ee, 0xac15cde8ac152289, 0xac0a6529ac065c03, 0xac008394abfb7a85, 0xabed5cfeabe98058, 0xabe0cdb8abe01af1, 0xabd22798abcf51ec, 0xabcbf002abcb4999, 0xabc57182abc561df, 0xabbf525dabb73cc7, 0xabb30bc8abaf8a74, 0xabaca825ababc8a8, 0xaba9cab6aba6846d, 0xab9d7548ab8f8e36, 0xab8776ceab7a0b80, 0xab74ac7bab70c8c2, 0xab6f6e9fab6e7f11, 0xab676d76ab6623cd, 0xab5d1fabab57ad2a, 0xab523322ab4cb980, 0xab2bba0dab293ff0, 0xab27afbbab1dc617, 0xab1aa8f6ab18c5a1, 0xab096707ab03825a, 0xaaf89552aaf73cd6], fw [0xae3fd60cae3c1e85, 0xae345dddae302651, 0xae27faf0ae1ba284, 0xae1819bcae1737b2, 0xae13a86dae0efc74, 0xae0e0ab7adf6778c, 0xaddf9240adcf892a, 0xadb47905adab81d3, 0xadaaf112ada87941, 0xada034e0ad9c3f6f, 0xad995cfead986dd8, 0xad94e1cdad931c77, 0xad91da4ead90a8dc, 0xad8eec37ad8d8f66, 0xad791989ad77bccf, 0xad70eca9ad6dd096, 0xad683671ad570505, 0xad4ff553ad405d18, 0xad3581dfad2aa33e, 0xad21cfbbad21a24c, 0xad1d1e5fad1cf725, 0xad12111bad08410b, 0xacf6d76eacf45932, 0xacf42d31acede472, 0xaceb69d7ace8cf82, 0xacdd4051acd33d54, 0xaccb1504acc3178c, 0xacc282faacc060ae, 0xacbbe54aacb77b36, 0xacb0a013aca865ac, 0xaca59bdaac968a83, 0xac88e6ffac830f41], fw [0xb01c87f8b018964f, 0xb005e6d3b0056b04, 0xb000f298affe2945, 0xaff9e68aaff29503, 0xaff21973afe120c1, 0xafe11f12afd41172, 0xafd1de9eafd11cfc, 0xafc2414bafb69ca9, 0xafa413acafa1491e, 0xaf9fb887af91692f, 0xaf8e4967af88e774, 0xaf860f17af7681ea, 0xaf752b65af75260a, 0xaf63d95baf5c5933, 0xaf541343af46cf28, 0xaf3ac8c0af35b9ec, 0xaf307373af2939b5, 0xaf28904daf1fa686, 0xaf1e2149af1ae145, 0xaf0d163eaefc7036, 0xaeef7462aee8938a, 0xaee72dd6aee6641c, 0xaecab332aec5eb65, 0xaebfbdfeaeb850fb, 0xaeb6a660aea76530, 0xaea13525ae9edccc, 0xae9a27a4ae96d0ab, 0xae853da9ae832c33, 0xae785998ae77608e, 0xae732923ae6d65fd, 0xae6c48bcae514fb2, 0xae4d0d22ae4a82ea], fw [0xb214996eb2143ee8, 0xb20eda20b205a638, 0xb1f4c490b1f0a264, 0xb1e99421b1e0c21e, 0xb1d3a31eb1c33bf4, 0xb1c1564eb1be25db, 0xb1b2169ab1ae8dbd, 0xb18e7319b18112c0, 0xb17e8124b17d5ddd, 0xb170343eb16f9818, 0xb16d02ccb16877c2, 0xb1649610b1647afe, 0xb152fa1db14d12a4, 0xb14828b2b1464425, 0xb144f20cb1441427, 0xb12fc317b12f8fea, 0xb12360f1b1232026, 0xb11ff3e1b11f2846, 0xb1052165b103951e, 0xb0f4cab0b0e6558b, 0xb0e1405fb0d09b53, 0xb0cd7e8db0ccbab2, 0xb0b7d7c4b0b52c0c, 0xb0b3ecadb0accf02, 0xb0a72024b098c7ea, 0xb0967621b08d16be, 0xb089f41ab08928bb, 0xb0891107b08779fd, 0xb077c82eb06fbdbf, 0xb062651ab05b986a, 0xb0595123b036a172, 0xb02b5799b02ac0ed], fw [0xb3f499a6b3e5bf24, 0xb3e205f5b3db0d94, 0xb3d4ffa7b3cc7694, 0xb3c0a2eab3ad0765, 0xb3942930b38fcca3, 0xb38a1619b3887aa0, 0xb3849898b3719137, 0xb370b59ab36b04e2, 0xb35e0c1bb35c9428, 0xb3541977b34e8db0, 0xb34ca221b343877d, 0xb33c3b83b331053d, 0xb3281b5fb3210b53, 0xb31003a5b30a61a3, 0xb306b34eb300ff8a, 0xb2ff2b92b2f7970b, 0xb2f5d0d1b2eec415, 0xb2e24396b2d0b4f8, 0xb2d07616b2b51d70, 0xb2b3d279b2a3e6e6, 0xb2a32d22b29fbb23, 0xb2975abbb2926412, 0xb28938ceb288c6b4, 0xb2864b40b284114c, 0xb27b9950b26d3e75, 0xb25c112cb24d8ac4, 0xb2442e80b23a661c, 0xb2356051b232f538, 0xb22f4f58b22f390c, 0xb22d1d0db228c303, 0xb223823eb21f55d7, 0xb21b75ddb219828f], fw [0xb5bd8886b5b35e6a, 0xb5af2220b5a5b00c, 0xb59b6f96b5990d06, 0xb58f6b48b588a727, 0xb583cb78b58193e9, 0xb57461ecb56e24ec, 0xb562237db55f2623, 0xb55a3b3cb5520594, 0xb543c0c5b53f4f76, 0xb53a9476b5359192, 0xb5307128b52f5709, 0xb52eac87b52a67ac, 0xb5288cc2b51d5b3a, 0xb50b09f6b50979b2, 0xb500325db4f8b7b5, 0xb4f5e8e3b4f3b461, 0xb4e8173db4d3c51f, 0xb4c7b804b4c5c8b8, 0xb4c44f8fb4bfa12c, 0xb4ba9340b4b858b9, 0xb4b3cf14b4abc0c6, 0xb4a6c865b4a09045, 0xb4969ee7b49691c3, 0xb492ff12b489d146, 0xb4897abcb48468d1, 0xb480c829b47a6460, 0xb47812c1b46b504b, 0xb46a0496b45d3687, 0xb4557fd1b4524584, 0xb44b86c4b449b13f, 0xb439f52ab430f0cc, 0xb414ecf9b404330a], fw [0xb747bd2eb746972d, 0xb746068bb7447d90, 0xb73d8cd4b7348e81, 0xb72d0ab8b7222cdc, 0xb717b622b70e85cc, 0xb700cd06b6ff42e6, 0xb6f327deb6e9a950, 0xb6e21915b6de35b4, 0xb6d790f6b6cebf8b, 0xb6ccdac5b6c2ef4c, 0xb6c2b50bb6c10af6, 0xb6bcf991b6a51045, 0xb69dcee4b697e4ce, 0xb697d553b693fb89, 0xb68d9223b68b600a, 0xb689386ab682cc1f, 0xb680af74b67f08b1, 0xb6764cadb674cef5, 0xb670fad0b66b3e11, 0xb66a6e7bb65f2cc3, 0xb65e74aeb658b185, 0xb65403ecb64bd6fb, 0xb647bf1bb642cae5, 0xb642743cb63ee541, 0xb639fd77b629a9e6, 0xb626bd6ab622eccd, 0xb6224c58b61763f4, 0xb6170c25b616f177, 0xb614ee16b6141a85, 0xb60d2167b60b0756, 0xb60448e0b5f8ca20, 0xb5e3f804b5d01e91], fw [0xb8d2c417b8d23a66, 0xb8c0266fb8bec445, 0xb8bace35b8b81cf9, 0xb8b25384b8ae21e5, 0xb8a6189fb8a5a761, 0xb8a2261eb89b99f2, 0xb88a668db888656c, 0xb882ba02b87de4b6, 0xb878d50eb86bb0b8, 0xb8689bb0b866bc9b, 0xb8655685b85e4efb, 0xb858d290b8555c9f, 0xb851f09eb84de6f0, 0xb84b69c5b8493a5c, 0xb8367048b824e95d, 0xb819ea89b80d7b8a, 0xb806aa6cb7fc2662, 0xb7fa360fb7f9afb3, 0xb7ec571ab7e36d60, 0xb7dffb66b7d4a2a1, 0xb7d26b04b7cdab0d, 0xb7cb7a49b7c7859d, 0xb7bb85aab7ae7016, 0xb7a412dab7a1df2d, 0xb79947a6b796aeb1, 0xb7943e0cb78b82fb, 0xb7873f73b77e2bd2, 0xb778859eb7727560, 0xb770daf8b76fb252, 0xb7699142b763e045, 0xb751af1db7513874, 0xb74efaa1b7483407], fw [0xba99948fba8f0f93, 0xba806c65ba7937af, 0xba74b2faba72c9aa, 0xba6b5a43ba64ec52, 0xba5ca6caba56f1c2, 0xba4fde53ba4d1be2, 0xba32ed5bba2d7e6d, 0xba28f417ba2408a2, 0xba1ddb39ba1c4ce8, 0xba1c20a0ba123aaf, 0xba0e6954ba0ceb37, 0xba0caabeba025c00, 0xb9f61407b9ed3a8e, 0xb9e7af50b9e042be, 0xb9e0286cb9d50983, 0xb9d326ecb9cdeb23, 0xb9ccd950b9c4fbe1, 0xb9bfca2db9b75643, 0xb9b24934b9a62431, 0xb99d7299b98ea42d, 0xb98b8f30b988fcfc, 0xb97d3d11b97751d1, 0xb971adf3b96e702d, 0xb961ab08b955f10b, 0xb94db844b94b5731, 0xb941ddd5b93c567a, 0xb9314d41b91f34e7, 0xb91b8d9bb9183a06, 0xb90ede00b90a933d, 0xb8fc0d84b8fadfa1, 0xb8f73a53b8dcfd26, 0xb8d835c4b8d75466], fw [0xbc382336bc34cb2a, 0xbc21a1b3bc1f4503, 0xbc1d1903bc1cc3d0, 0xbc138a3cbc06cdf4, 0xbc024036bc00739a, 0xbbf45072bbe56296, 0xbbb6141ebbb4352f, 0xbbb38e5bbbb08692, 0xbbaa28aebb8add9a, 0xbb89cc8ebb87236b, 0xbb83fa6bbb81c372, 0xbb79b2b8bb73aedf, 0xbb726387bb6f1380, 0xbb6db7b0bb6490e0, 0xbb58fc2cbb5359f0, 0xbb4e82e1bb4d856f, 0xbb4cf46dbb4ad35e, 0xbb46cb0bbb409402, 0xbb32b08fbb2ed5fd, 0xbb2064d9bb1de0a9, 0xbb1bd8b9bb11cbca, 0xbb0f1b2fbb094f8b, 0xbb02953bbafa0b2d, 0xbaf7ae96baf5c5d6, 0xbaf3c7e4baf0cf70, 0xbae8247ebade95a1, 0xbada4026bad95ef5, 0xbad6f051bad5ec9f, 0xbad1485dbacdbe4f, 0xbab196aabab10824, 0xbab03fa1bab0364d, 0xbaa4c162baa07e7a], fw [0xbe2088f8be1c1a9c, 0xbe106c57be0f0476, 0xbe00a7efbdfd9c7c, 0xbde8a09abde8490a, 0xbddfbedbbddc1ec3, 0xbdda4074bdce1c3b, 0xbdb18f75bdb108ed, 0xbda1127cbd995b5e, 0xbd971ba2bd7cf25e, 0xbd63cf91bd5dce69, 0xbd596fbbbd584a96, 0xbd4cbeb4bd414edb, 0xbd352602bd2db0d6, 0xbd2981e8bd1f88ab, 0xbd1bb814bd041394, 0xbcf781b3bcf57da0, 0xbcef2202bce59714, 0xbce17306bce0af28, 0xbcdd4d7dbcdbd77c, 0xbcd9e990bcd91440, 0xbcd729cabcd54c8c, 0xbccd9db0bccbab54, 0xbcc7cb4fbcc4bde8, 0xbcb2fe34bca66e14, 0xbc9b4898bc98e268, 0xbc94c50fbc922fd7, 0xbc7a914cbc79f9a9, 0xbc79f381bc788d49, 0xbc76c47cbc663115, 0xbc544eafbc4dd961, 0xbc4c6af4bc4816aa, 0xbc42f9fabc38a4ef], fw [0xbfda164ebfd771bc, 0xbfc0c41dbfbcaf45, 0xbfb228e6bfb1111a, 0xbfaaa04abfa05eae, 0xbf9eb725bf91e7b3, 0xbf7554c7bf65e010, 0xbf6404c2bf5ce99f, 0xbf530a29bf50f397, 0xbf4cff5dbf490d34, 0xbf481700bf399bf9, 0xbf330baebf329f00, 0xbf2a8ae9bf298e72, 0xbf2611b5bf1e93c8, 0xbf1541a1bf04dd92, 0xbef5ff49beee62dc, 0xbee8a321bee3545b, 0xbee11cd1bed6e4ce, 0xbed615fbbed58bde, 0xbebc43c9beb32d32, 0xbeac02e0bea591da, 0xbe9ff1aabe9f66be, 0xbe9db2fabe9bf402, 0xbe922ae4be901d53, 0xbe8a9debbe812d0b, 0xbe7cb53ebe7bd1a2, 0xbe7273e9be6d63a4, 0xbe62af48be624307, 0xbe56be86be5465f5, 0xbe5455afbe5147e2, 0xbe49e427be4634a4, 0xbe4318d7be36e24d, 0xbe2f67cabe2ea9d4], fw [0xc1c277b9c1bece82, 0xc1b9a9e5c1ad8401, 0xc1ac136ec1aba21e, 0xc1a18495c19a1488, 0xc1989788c190e8a7, 0xc18486f9c184634a, 0xc18127aac1771a3b, 0xc170acaec153db3a, 0xc14b2f35c13ea493, 0xc13dd923c13cba29, 0xc1348815c13053db, 0xc128fb0bc12579e9, 0xc11da4c0c111cf72, 0xc10f5888c10be9c7, 0xc1025e9cc1005a04, 0xc0fe2c01c0f6aaab, 0xc0f61ef6c0e4bdb7, 0xc0df876ec0dc8dd2, 0xc0daa621c0d42992, 0xc0d27a4fc0cdff00, 0xc0b4033cc0abf437, 0xc097987dc0922c3a, 0xc08f473dc08abcc8, 0xc080b8fcc08051a9, 0xc07e75e5c074e0df, 0xc070c4fdc045406d, 0xc03c2e6dc03ae480, 0xc02f1cb2c01bd1e0, 0xc00ef9f8c00a86b6, 0xc0090665c0029b2c, 0xbffc62b4bfe70ad6, 0xbfe23389bfde61c5], fw [0xc38318e7c382576e, 0xc3813986c37db082, 0xc36ea664c364f019, 0xc3644bf8c363b8e7, 0xc362984fc35db207, 0xc3475762c340a7d4, 0xc339f2bac333f80e, 0xc3269bf7c30ebf96, 0xc30cfa5dc304b998, 0xc300633ec2f26cb4, 0xc2ef33fdc2e34ab3, 0xc2e19d22c2e15c76, 0xc2df3c6ec2d98d8d, 0xc2d42dfbc2d31f44, 0xc2ca3918c2b88512, 0xc2b81dbfc2aa9214, 0xc2a00609c2965bed, 0xc29458aec288ed5e, 0xc2856c15c285495e, 0xc273de03c26b4a13, 0xc2681d6ac2628d2f, 0xc25d25f7c25cb439, 0xc259c789c257120f, 0xc2505d30c2406de0, 0xc23d8395c231acab, 0xc22e6be5c22acc62, 0xc2277ea5c225eeab, 0xc2166b78c2128b1b, 0xc2045336c1f6451b, 0xc1f38263c1edcc75, 0xc1d67175c1d58a47, 0xc1cc7ac9c1c967a6], fw [0xc539a4e4c5383018, 0xc52ce83ac52a05ea, 0xc521317ec515595c, 0xc508da57c505d628, 0xc50399a5c4fded12, 0xc4fdb686c4fd0215, 0xc4fbe9eec4f1e9ee, 0xc4e9b742c4ddffde, 0xc4dd0e37c4db3ec2, 0xc4d3e2b2c4c6ec47, 0xc4bfbaf0c4b8484c, 0xc4aff54dc4a3bd8a, 0xc4a1c9b9c4980121, 0xc49060b9c48ec3ab, 0xc48ccbcdc4819a6f, 0xc4727053c46d929c, 0xc46bdd26c466d4c6, 0xc44f3c3cc4470200, 0xc43e0e2cc4343e3f, 0xc4334738c432f962, 0xc430cd24c42924fc, 0xc4273bc4c4249999, 0xc4179e49c4136b30, 0xc40c5631c403ba4e, 0xc3dff817c3dbf76b, 0xc3d9ed68c3d1e3e8, 0xc3cf97a9c3cdeffb, 0xc3cc0885c3c39449, 0xc3bdd94ec3bc5920, 0xc3a90f80c3a77563, 0xc3a3de71c39ff9c6, 0xc39dd385c39c0968], fw [0xc6fbe71cc6f9cf1d, 0xc6f7ccfec6f0d42c, 0xc6ec860ec6dbc222, 0xc6d22303c6d0e012, 0xc6ccdedbc6cb5a0e, 0xc6cb301bc6bd33b3, 0xc6bb4948c6a570e0, 0xc69e3c02c698e02b, 0xc694db0fc68dacd0, 0xc6889decc6870dd7, 0xc684c126c67c4df7, 0xc67aeb29c6727f60, 0xc6712a86c66c55e6, 0xc6661bbdc660e06a, 0xc65f43c4c64c09ba, 0xc6444708c640bade, 0xc63aa0b0c6373c17, 0xc6306c7fc62b99f8, 0xc6193f43c60ed7d7, 0xc60c3f7fc60a247d, 0xc601fccfc601bd04, 0xc5f5d28ac5f02bc5, 0xc5e2ce2fc5dedee8, 0xc5dcaff2c5d9ef7b, 0xc5d3879ac5d1274a, 0xc5cbd933c5c47241, 0xc5bf2f28c5985b61, 0xc58f81b5c58e5e45, 0xc5884bc5c57acb2a, 0xc574e25fc57293e0, 0xc56a0ceac559a0cf, 0xc5517c6cc53c1360], fw [0xc89b7065c896c600, 0xc89101cac88a945a, 0xc883aafcc880ec5e, 0xc86d9d42c86cf9a3, 0xc85686bdc855efc2, 0xc8538a6bc8538083, 0xc851c86ec846d8ca, 0xc83d767bc83ba7e1, 0xc835ceaac8284980, 0xc824f27dc8160865, 0xc8053fc1c7fc50b2, 0xc7fad550c7f89f2f, 0xc7f47d46c7e920db, 0xc7e9166ac7de4a45, 0xc7db220ac7d77313, 0xc7d69b86c7d60236, 0xc7d46bd0c7c73895, 0xc7c70305c7c26f1b, 0xc7bd40c5c7ac4be4, 0xc7a65f91c7a33c3c, 0xc7a185a3c798b06d, 0xc793ac1fc79260d2, 0xc79086d9c78cdd89, 0xc77fccccc775cf4f, 0xc7754b2dc761c27d, 0xc75a102ac758073c, 0xc74b3d96c745c746, 0xc73053e1c7277068, 0xc7274ce7c724f95c, 0xc71b9c65c71b86a3, 0xc7077c33c70496eb, 0xc6ff47a4c6fe3939], fw [0xca20ed7fca1f1704, 0xca1ac86bca14e0c9, 0xca0a9838c9f87e53, 0xc9eae974c9e92994, 0xc9e8c7dbc9e1b678, 0xc9d967eac9d5576f, 0xc9d33e6ac9b07751, 0xc9ad32dcc9abb741, 0xc9a4c26cc99f88b8, 0xc982bfeac9805fc6, 0xc977f7d2c96fd2db, 0xc96ef03ec96ba52b, 0xc968ab35c965bd72, 0xc95dd680c95951d6, 0xc94e49c1c940fc9b, 0xc93f3c46c93ef377, 0xc9365b1bc93360aa, 0xc9264096c921c819, 0xc917d1aec9172d99, 0xc9144940c90e12f3, 0xc90b6ca0c906e992, 0xc904963cc902187e, 0xc8faee8ac8fa247a, 0xc8f35dadc8ee673a, 0xc8da974ec8d550c1, 0xc8d203e7c8c7bbb1, 0xc8c7a415c8c73a3f, 0xc8c4bc82c8bd5f47, 0xc8b78d0cc8b3f9d7, 0xc8b2fc02c8af0dc6, 0xc8a6e7b5c8a42c2d, 0xc89f8d99c89c5209], fw [0xcc050af6cc035eed, 0xcbf86d46cbec2284, 0xcbe89bf2cbe750ef, 0xcbe64e19cbe4ff24, 0xcbcf6493cbcde295, 0xcbcaeb58cbc3d68a, 0xcbc0a28dcbbcc41f, 0xcbbaa85dcbb5c801, 0xcbaa7325cba931dc, 0xcba8c789cba6b05d, 0xcba58582cb9fa90d, 0xcb9b117dcb96b407, 0xcb958040cb867b02, 0xcb7dff0ccb722f68, 0xcb65b798cb5ff657, 0xcb566f2bcb54cc05, 0xcb49cfe1cb42713d, 0xcb3416f8cb332a6e, 0xcb20eacecb0c6073, 0xcae98057cae477b0, 0xcadb7fefcada8ba3, 0xcad7fa14cad71635, 0xcacb4eedcaca17f1, 0xcac9c3c8cac66c9e, 0xcac505a6cabc8c34, 0xcab01d1ecaa2e35a, 0xca9d0d34ca9cee91, 0xca8901cfca81f1b6, 0xca7d729bca654709, 0xca527037ca512b04, 0xca4d4923ca4c2eb9, 0xca3d708bca252654], fw [0xcd8a2c85cd887cd9, 0xcd7e3f0fcd7b6300, 0xcd6b548ecd6a5cc3, 0xcd66b72acd631778, 0xcd5ab940cd4a4509, 0xcd4497cecd43264c, 0xcd3a33fdcd28907e, 0xcd274103cd23dc27, 0xcd1e2f20cd190d93, 0xcd1706f8cd1628d6, 0xcd0cef6acd0ceae3, 0xcd0a85f1cd03fb88, 0xccffe516ccfd612e, 0xccfcaa40ccf5eeb6, 0xccf32511cce8932d, 0xcce610eecce42fa6, 0xccdc2d3cccdb76d4, 0xccd0e1eaccca7997, 0xccad8d92cca94d4b, 0xcca20bc4cc94ed14, 0xcc910e50cc8d69aa, 0xcc8c11c0cc8592c8, 0xcc85375acc840c56, 0xcc833369cc79cebf, 0xcc6a7a30cc6a494c, 0xcc6187e4cc5c7346, 0xcc5a724fcc56fbaf, 0xcc52c6c9cc4e52de, 0xcc2de2b4cc29941b, 0xcc210bdbcc155e4b, 0xcc143911cc0ec35d, 0xcc08b540cc071165], fw [0xcefff544cef5fd7a, 0xcee9afb5cede2210, 0xcedcf25fced9d72f, 0xced92d61ced83b73, 0xced78885ced50d9b, 0xced0762acece0168, 0xcecc6e64cebd808a, 0xceba53c9ceb7fca2, 0xceb7d8f6cea977b6, 0xce9a388fce8793c7, 0xce844447ce8292f9, 0xce7b3aaece78c462, 0xce7333d5ce68bdd1, 0xce6890f6ce5efc7d, 0xce5af40dce573f80, 0xce550fa3ce4ef934, 0xce47f0f6ce3de9da, 0xce38600ace3653f7, 0xce2ef4e0ce2bc138, 0xce278e25ce268afd, 0xce11fbf7ce0d7669, 0xce0d2cc1cdfda6af, 0xcdfd6762cdf05cb3, 0xcde30b51cde23327, 0xcde2239fcde1a66d, 0xcde01a3acddf9ea4, 0xcddd7ececddd2431, 0xcddb27c0cdd89866, 0xcdd5d7c0cdcd3a74, 0xcdc5da42cdb55790, 0xcdad5b89cda1ae7f, 0xcd984fd7cd8f4adf], fw [0xd09db1d8d0917b3c, 0xd0858dcbd07ece79, 0xd07b985fd0734353, 0xd06f6c2bd0642ed7, 0xd05f9274d05b95b0, 0xd05071c8d0462da6, 0xd0405a05d03b2ed9, 0xd037a983d02d618a, 0xd00c5903d00ae23f, 0xd00a019bd00545eb, 0xcffe526ccffccb3a, 0xcff2a8efcfef56fe, 0xcfe94dc0cfe7d2e8, 0xcfd51c41cfd3d835, 0xcfc6d10ccfc213d5, 0xcfbae3dfcfb5491a, 0xcfb31366cfad0ba0, 0xcfab075fcfa3debe, 0xcf965952cf865171, 0xcf802bb9cf742719, 0xcf71dc2dcf709255, 0xcf6aea89cf62be0d, 0xcf5a060acf585905, 0xcf529f58cf48acf2, 0xcf3a5259cf2db4df, 0xcf2bd397cf2a9b23, 0xcf28b2e0cf274193, 0xcf26223ecf23d12d, 0xcf1885dbcf158a98, 0xcf14c7e4cf09f14e, 0xcf09007dcf083d72, 0xcf057358cf01067d], fw [0xd1ef6e96d1ead4db, 0xd1e97ccad1e8d8b9, 0xd1e37167d1d14320, 0xd1cbd7fdd1c8b43d, 0xd1c87613d1c7cfaa, 0xd1c2b606d1c015eb, 0xd1b58d0cd1b53fe4, 0xd1b37c7dd1a7a41f, 0xd1a67e39d1a16978, 0xd198e101d191ffa1, 0xd18e85e0d182e28d, 0xd16fa369d16f65f3, 0xd168b37fd167e899, 0xd1605cd8d15c4cac, 0xd158e10ad155f419, 0xd150f07ad1503c84, 0xd14eb933d14e3f1e, 0xd147ad3fd1479935, 0xd1458afcd141ad51, 0xd13a40ccd137c9a3, 0xd12ed67fd12dfba9, 0xd12a8b6fd12653be, 0xd125c601d11fddb5, 0xd10be725d107bb70, 0xd0fcc0ead0f7fbd3, 0xd0f2075dd0f11ba7, 0xd0e664ecd0e3e3de, 0xd0cec5c1d0c46221, 0xd0c2a5b0d0c088f5, 0xd0b802ddd0ad9a5a, 0xd0ad2c68d0a718c9, 0xd0a5a86fd0a597c4], fw [0xd3f0e5cad3ec0a7b, 0xd3e8f26dd3d80a43, 0xd3cedd49d3ce8517, 0xd3cbe6b7d3cade9f, 0xd3c7f111d3c59916, 0xd3bd3f21d3b11d81, 0xd3a27889d395e30f, 0xd38d2eedd38c3eb7, 0xd380050bd377d717, 0xd3759f9ad373eb35, 0xd36cc34bd369bcb9, 0xd36979afd3664dfd, 0xd35fd8b0d3538b16, 0xd34c7b64d3474651, 0xd340d220d33eb92b, 0xd33a79e2d33603ab, 0xd332133bd31c58eb, 0xd3103fabd30798b8, 0xd3040773d30205aa, 0xd2fc437bd2fafe48, 0xd2ea6f9bd2e5bf91, 0xd2dbd308d2d7d36a, 0xd2c8fb2ed2c44f10, 0xd2a9c89cd2a25197, 0xd2953869d285b148, 0xd2821634d27f9552, 0xd27d2845d2621f94, 0xd260ce17d24e95b0, 0xd2477f72d23d9128, 0xd21f4818d20a003d, 0xd205816fd1fdc7d9, 0xd1fab757d1f52952], fw [0xd58ef005d57fcff6, 0xd57ab52ed57862b4, 0xd578075cd56c6dea, 0xd553366ad547dc66, 0xd543a21fd535f4e0, 0xd5343931d5343876, 0xd52d06add527cb62, 0xd5269679d52521ff, 0xd520c498d51e0e96, 0xd511a31ad50b45ad, 0xd50a4509d5064ca9, 0xd505cf34d5026442, 0xd50007b6d4f8e17d, 0xd4f7c5add4f4935f, 0xd4ebfa73d4e8c808, 0xd4e8afc1d4e5199b, 0xd4e3b3e7d4db64a2, 0xd4d8dce4d4d802da, 0xd4c9b7a1d4c73943, 0xd4c585bcd4bc440f, 0xd48c1595d487a91d, 0xd484367fd47ef679, 0xd47e14c7d479f0a8, 0xd46d6184d46bfb0f, 0xd466c09dd45b6aa9, 0xd456a204d4543787, 0xd44aa6fcd448d02b, 0xd43c5c1dd43484c3, 0xd43278ccd4307caa, 0xd425e3e8d42195bf, 0xd41faeb3d4157b2c, 0xd413eb24d4114251], fw [0xd701a776d6fa8500, 0xd6f1b80ad6f150c1, 0xd6ec7da6d6e61d88, 0xd6e4e04ad6e2db9c, 0xd6e1eff8d6e0b54a, 0xd6d0dd7fd6cbda70, 0xd6cb6f03d6c8feb7, 0xd6c4e5c5d6c3309c, 0xd6b73cb8d6b71b17, 0xd6b5bf2ed6ac792b, 0xd6a73aa6d6954dfb, 0xd684000ed6817e4d, 0xd673b4fed6699f9a, 0xd6699012d667d5ec, 0xd65f9056d65afaf7, 0xd6561a25d6527c43, 0xd6466e7dd644002e, 0xd634a786d62cffce, 0xd62b91b2d6200394, 0xd61a4aedd6138aa8, 0xd6103463d60ceabc, 0xd60bd467d5ff363e, 0xd5fb342fd5f7473e, 0xd5f66c9bd5f4ec23, 0xd5f02219d5ee9f84, 0xd5e5bca8d5d55066, 0xd5aef349d5aeabd5, 0xd5ae3ceed5adf033, 0xd5acdc72d5a58484, 0xd5a25101d5a1ab90, 0xd5a099bdd598d736, 0xd5936498d592dbce], fw [0xd885bedfd88494de, 0xd8840a67d8832c2a, 0xd8740175d87335a3, 0xd86d9e16d86d545a, 0xd8652f22d8614310, 0xd8593855d853aa84, 0xd83aeb91d838f887, 0xd833712cd82bd569, 0xd8289747d82867f3, 0xd8272229d81d5c63, 0xd81ce8bad8194f80, 0xd8144625d810b6cb, 0xd80dbf44d80727a4, 0xd8022c49d801adef, 0xd7fbcdc0d7f8010d, 0xd7f66bedd7ed2875, 0xd7db0889d7cecdc5, 0xd7cd81efd7c2591f, 0xd7bbca21d7b74121, 0xd79dde8dd79d8799, 0xd78f2b2cd78833f4, 0xd77d98d1d77bdc67, 0xd774ff68d75c1781, 0xd75566fdd7534afa, 0xd74d7325d74a0833, 0xd747aba7d742ca36, 0xd741cf74d741781d, 0xd741300ed73cae89, 0xd735ab51d72c4928, 0xd721e972d71fa6cb, 0xd71e4ff8d71d0719, 0xd717f9b6d702beb8], fw [0xda3939f1da33c65a, 0xda332b78da2ec13e, 0xda2cb5d1da2bb2e5, 0xda2b962eda289cdb, 0xda22a426da0a6815, 0xda00fc59d9ece088, 0xd9e7a929d9e24535, 0xd9dabda1d9d7ceed, 0xd9d74a70d9bdd407, 0xd9bd9033d9b87aa5, 0xd9b1952bd9a782f3, 0xd99aeeebd990af41, 0xd97a0798d9790f7e, 0xd9784d66d9741148, 0xd96e1748d96ad926, 0xd96568cad95a922c, 0xd959c0abd9572768, 0xd952f8aad950d650, 0xd94a62a9d938c194, 0xd923e5bad91cc7d2, 0xd91a361bd917f597, 0xd90c89b6d903c570, 0xd8fee0a9d8fd859b, 0xd8f68b24d8f41d1c, 0xd8e5571fd8df2386, 0xd8dee132d8d4f99d, 0xd8ca419ed8c4880a, 0xd8c33aa1d8c16fe8, 0xd8b95916d8b8ed6c, 0xd8b863dad8ac4d29, 0xd8a23ed0d89c7c33, 0xd89bdd83d89a2034], fw [0xdc152714dc0574b3, 0xdc009874dbf91fe1, 0xdbf86a04dbf55031, 0xdbecec26dbeb18a2, 0xdbdec464dbdbbd71, 0xdbc884e6dbc4b862, 0xdbb7caeadbb51efe, 0xdbaa18e6dba2361d, 0xdba018e3db958d24, 0xdb924f99db8ce6c1, 0xdb871708db817610, 0xdb81527ddb80741d, 0xdb6dd80ddb6b24c9, 0xdb59d018db4c31c2, 0xdb4b6961db3adca7, 0xdb2430b5db2355a7, 0xdb1ccda1db19193b, 0xdb10fb0ddb0aa4ee, 0xdb05ffc3db0490c9, 0xdafdfbdfdafcb86e, 0xdaf9f79cdaf5cfda, 0xdaf152b6dad59ace, 0xdabb3a7fdabad994, 0xdab91e1adab41316, 0xdaa7a144daa4d3d1, 0xda92caa9da8d44ab, 0xda865757da7d4e3a, 0xda7b151dda77970e, 0xda6b5aeada668aa7, 0xda62059fda5c6b53, 0xda5205e2da4ecb95, 0xda463750da3bd08a], fw [0xdda604a0dda564ff, 0xdda1b9bfdd9c50d0, 0xdd95cdb7dd92e08a, 0xdd8af3fcdd73cff0, 0xdd698e9bdd662edc, 0xdd661753dd606656, 0xdd5adaf0dd4e352e, 0xdd4c34badd431d3e, 0xdd404a40dd31bdbc, 0xdd2dfcffdd28f602, 0xdd2727a8dd1dff50, 0xdd1d4ea0dd14d873, 0xdd13a066dd0d8786, 0xdd0d6349dd08bf36, 0xdd061f28dd00f51d, 0xdcfc2604dcec3ab1, 0xdcebb857dce91595, 0xdce62f61dcd7cf03, 0xdcd33975dcbf755d, 0xdcb66aa9dcadd283, 0xdca6ec8cdc8acd8d, 0xdc871388dc868b16, 0xdc7eb749dc7eaf48, 0xdc7b4126dc6d80e1, 0xdc570685dc53520d, 0xdc508a6ddc43125c, 0xdc418922dc3fd1be, 0xdc3efa4ddc3d4a23, 0xdc3c8607dc2ad75f, 0xdc26638edc239f2f, 0xdc1f72dedc1f6695, 0xdc1ba267dc162b22], fw [0xdf3e63e6df2e45f4, 0xdf2e3de3df2dd352, 0xdf2a2aa8df2847ec, 0xdf278b58df23a816, 0xdf13f561df0fe943, 0xdf07b87bdf07194e, 0xdf05c467df0565fc, 0xdf04702bdeff4648, 0xdefe0e9adee6fa4c, 0xdee139f1decf4f72, 0xdec3834cdebcac80, 0xdea90982dea1bafc, 0xde9d3effde9a80f0, 0xde967e62de878ba7, 0xde69d299de65ea44, 0xde64c6d2de64697b, 0xde58a20cde4d91d5, 0xde4a6d01de49bf5a, 0xde48abbbde480e49, 0xde29d96dde256a41, 0xde232a8fde21d0e9, 0xde203b95de0c5c53, 0xde0a14e9ddffbea9, 0xddfab640ddf86dc3, 0xddeee95fddeaf396, 0xdde694faddd9f38a, 0xddd81567ddd60738, 0xddd3c6c9ddcb7de7, 0xddca2126ddca08f1, 0xddc91a01ddbe66e9, 0xddbbccbbddbb96ee, 0xddb2e7eeddafa278], fw [0xe170628ae16f9e0a, 0xe167e360e1578d34, 0xe15759eee1449dc2, 0xe140c2d6e1320ea5, 0xe1315c98e122d283, 0xe11ceaeae10cbaca, 0xe0f6a054e0ee4ca9, 0xe0c2a83fe0c20945, 0xe0c18f7ae0ba429c, 0xe0ad8e35e0a5aa93, 0xe08fb23ae08ec5c0, 0xe088a9dae07dd27e, 0xe07ba1abe07a5dde, 0xe077d4c6e0650a44, 0xe0507ce1e04c6464, 0xe0498ce4e03ec9b8, 0xe03d6f10e025b521, 0xe01d68e9e0178eb8, 0xe016d562e0005eb6, 0xdff9c1f2dff74669, 0xdfeda891dfe5a750, 0xdfe01d6cdfd836ab, 0xdfcc6e73dfc99501, 0xdfc8233cdfb77159, 0xdfa1b068dfa16938, 0xdfa033e4df92edb3, 0xdf8aefdedf89fe7e, 0xdf87ee31df81d77a, 0xdf7b4289df7577ae, 0xdf6c8b1cdf587d1c, 0xdf51c36bdf4b0d3b, 0xdf49522adf48990e], fw [0xe34f0356e33709d6, 0xe3276845e3109c9c, 0xe30370e3e30099a5, 0xe2f407c4e2e5a3ce, 0xe2e48564e2e30d35, 0xe2d3afdbe2d1d29d, 0xe2cb05c4e2c94215, 0xe2c45160e2c16cf8, 0xe2bf8540e2b5023c, 0xe2ae62dbe2abf40b, 0xe2a433c7e29f43bb, 0xe29d7d61e29c1af3, 0xe28151a4e276a495, 0xe2767fbae275135a, 0xe27262f8e26a7f76, 0xe261a9f4e25bd0c3, 0xe24efcb0e24802a7, 0xe2427f65e23b24fa, 0xe233fa66e22d1c10, 0xe226b4b1e2072782, 0xe205da48e1fbd44a, 0xe1f933e9e1f59135, 0xe1e4c523e1e1593f, 0xe1dc8879e1d1a26f, 0xe1cc63f2e1ca39f6, 0xe1c7d25fe1c29fb5, 0xe1c0145de1b42f0d, 0xe1a2ad49e19e6302, 0xe19a9bb1e199675c, 0xe19720bbe18c4be9, 0xe188125ce17a7d1a, 0xe1773b31e17638c9], fw [0xe4bc4b98e4ba06e9, 0xe4b649dae4b3315e, 0xe4afb343e4a57849, 0xe4a55c7fe4a217eb, 0xe4a0ae9ae49cb215, 0xe49c77bbe49beccf, 0xe4916ff2e49003d1, 0xe48f4034e48d6a75, 0xe48b627fe48a6a14, 0xe48681f9e47f6677, 0xe478b718e46d947b, 0xe45b4728e4576299, 0xe454fda7e4534497, 0xe450bb81e42b2fe5, 0xe418f382e4126121, 0xe3fff509e3ff3064, 0xe3fb1a14e3f4e135, 0xe3f4d138e3ee7909, 0xe3d51a90e3ce95bd, 0xe3c9798de3c6a0e5, 0xe3bf84f6e3be06f9, 0xe3bd7adbe3ba3efe, 0xe3af8751e3ad61b0, 0xe3a9b8e1e3a765ee, 0xe3a6eafce3a6052b, 0xe3a35da3e3a0b1ae, 0xe39ae91fe390082e, 0xe38dc477e3755f5b, 0xe3740bd1e36fbb67, 0xe36e726fe36c3846, 0xe3601a54e35654bd, 0xe3532cf6e35231b1], fw [0xe66a88a0e6609773, 0xe6546904e64fe61a, 0xe647ceb3e6303313, 0xe62f296ce61bbcea, 0xe612f885e612a155, 0xe60aac3ce6068843, 0xe6039ab5e5fe6a35, 0xe5f8e8c5e5f89ed7, 0xe5f75a21e5f24bcb, 0xe5f087c9e5ef76c6, 0xe5e8559fe5e68ecb, 0xe5e62040e5e0388c, 0xe5deb99ae5db2ecf, 0xe5d960a1e5d7ac1f, 0xe5c80744e5becb7c, 0xe5b8803be5b45c04, 0xe5b2a3f1e5a4389a, 0xe593af4ae58ffadd, 0xe577b7b8e574d2ea, 0xe57205dbe5699a12, 0xe549856ee541446c, 0xe5413651e53e9003, 0xe53d2863e537619b, 0xe5363066e532e6ce, 0xe52d164ae52c9b55, 0xe528003be50d3861, 0xe500b13be4ffb209, 0xe4ff0dabe4fa1b09, 0xe4f9125ee4eae8ed, 0xe4d5586be4d37c54, 0xe4d10c08e4c8f595, 0xe4c67361e4c58461], fw [0xe82e32bce82274bc, 0xe8219b5ee820225e, 0xe81ae12be8116af1, 0xe8065a12e801d18d, 0xe7ea5286e7e929e6, 0xe7e8fcf0e7d81938, 0xe7d6e293e7c2811f, 0xe7bfe401e7bebec7, 0xe7bddd12e7b6fd0b, 0xe7b51236e7a8282f, 0xe79f5b7de79e0267, 0xe78a977ae7850a85, 0xe779b8c9e77363cd, 0xe76eba3ce76d32bf, 0xe76a7b1ae748e320, 0xe748ca22e745dc94, 0xe73b2aa4e71ba280, 0xe716432ae71178a5, 0xe70d7f04e70bde99, 0xe70b8fcbe6fc1678, 0xe6fb0096e6f2a507, 0xe6ef44d6e6e118b3, 0xe6e10aa4e6d913e3, 0xe6d61fc4e6d23cbc, 0xe6d20e05e6d1daa5, 0xe6ca0ed9e6c3daa1, 0xe6c19c1fe6be2055, 0xe6b3cf02e6a2eb19, 0xe693583ee6907147, 0xe688a092e67e16b0, 0xe675d4a3e674bb2c, 0xe670cda1e66dd8e7], fw [0xea16f692ea134387, 0xea1025b8ea037b25, 0xe9fe78fde9fd9d4a, 0xe9f8497de9ecacab, 0xe9e2e5c0e9d87d7c, 0xe9cc8deae9c1219f, 0xe9c01a5ae9bee4da, 0xe9be87cfe9b40b88, 0xe9ae0ef7e9a3fb74, 0xe9986d16e9922402, 0xe98526c4e980b38d, 0xe9801c81e97fd8a4, 0xe96af489e96ad3af, 0xe9563f55e948d893, 0xe94463d5e9307e1f, 0xe92de91de92b62f8, 0xe926ed1ae91631b6, 0xe911f46fe8fbb12b, 0xe8f55cb6e8f1d0e5, 0xe8f02682e8edac02, 0xe8e89cfce8e04446, 0xe8de2333e8d98e1c, 0xe8d27fcee8b77520, 0xe8b57cd8e8b5759b, 0xe8b5141be8b50b23, 0xe8b4a3d0e8b3c59d, 0xe8b3b4aee895f971, 0xe89002b2e88f91a4, 0xe863739de86060d8, 0xe85e182ce856abd9, 0xe85037d2e8414742, 0xe83e3a9de8369776], fw [0xeb70e971eb6dd55a, 0xeb650969eb63daf0, 0xeb58da7feb560e80, 0xeb535f2deb4e070b, 0xeb426732eb3974d6, 0xeb296e4beb2900f7, 0xeb23ac51eb203dc7, 0xeb1c61e3eb1b180b, 0xeb10a341eb05db88, 0xeb028201eb025c39, 0xeafd198ceafb1b9a, 0xeafa3dfeeaf9e2ab, 0xeae63d53eae33d36, 0xeae12fc5ead7db3e, 0xead7a6a3ead6594d, 0xead30cf7ead215f0, 0xeacf1a52eac731ef, 0xeac1785eeabc5e53, 0xeab4ce5deaa0439b, 0xea9e4fcaea9b6270, 0xea96a546ea905e68, 0xea900b2fea7dd8ba, 0xea7c8af1ea7519be, 0xea70c478ea6bffb2, 0xea6a18adea692ef9, 0xea5919feea590ee2, 0xea571109ea4cd668, 0xea4c808dea4ad8b7, 0xea4833bbea3a943d, 0xea344b87ea3060b2, 0xea2fcd49ea2b0892, 0xea2a75b2ea1e1ca6], fw [0xed217f6ded1a291f, 0xed19722fed11c124, 0xed0fc5cced071805, 0xed043475ed040244, 0xeceefd68ece74544, 0xece5f7f5ece32b32, 0xece01bf4eccbb05e, 0xeccb07b9ecc7b62c, 0xecbc23d1ecb85dd2, 0xecac12c0eca4a334, 0xec9e2479ec90a653, 0xec816ea3ec814737, 0xec7c9dd1ec7bb14a, 0xec77713aec6db097, 0xec641242ec60af5d, 0xec55bd63ec44c3e0, 0xec3d583eec3c13ba, 0xec36b400ec21f9ec, 0xec1845b3ec17f95f, 0xec103a49ec08c590, 0xec088746ebfe3556, 0xebfdec75ebf8758e, 0xebed85baebec9c0c, 0xebe12f3eebc9b9f4, 0xebc86d82ebbdc16c, 0xebb567f5ebb4c2b6, 0xebb2679debb1beb3, 0xebb1425eeb9eaf3d, 0xeb9e772deb8ede8a, 0xeb8e6d20eb8c07c6, 0xeb86d3d3eb868b6b, 0xeb7b5ba4eb716870], fw [0xeeab93d7ee90620f, 0xee804c02ee65dc07, 0xee50b136ee504ec7, 0xee4b2084ee46d709, 0xee45dc72ee40c5be, 0xee3f7c26ee3ebe2c, 0xee346dacee24cf91, 0xee1aebdfee1a5805, 0xee0d4998ee0ca54a, 0xee0c5f08ee05655d, 0xee04baaeee030dbd, 0xee01c5d2edfc6b0f, 0xedfa0b8eedf6f0e1, 0xedf670c3edf31111, 0xede5a6ecedd7574d, 0xedd2d8bdedd0f1e1, 0xedce77c4edcc284d, 0xedc40db9edc38916, 0xedc0a357edbf12dc, 0xeda9bdb9eda2e5a2, 0xed9db271ed9c74aa, 0xed99f44ced991e05, 0xed98152bed970318, 0xed932da0ed9165db, 0xed9140aded8c7609, 0xed88208aed7e5599, 0xed7c8ad6ed7a040f, 0xed777784ed7264cd, 0xed725560ed56dff4, 0xed564c1ded4ff180, 0xed4e5a32ed46b31f, 0xed3dcbb9ed233ac4], fw [0xf02e9dc7f02c51ec, 0xf01c9cf8f0056648, 0xeffe588defe7a7af, 0xefe20c83efcfc47b, 0xefce7dd3efcc175f, 0xefc85c35efc546a6, 0xefb9ed16efb7a3a7, 0xefb68f01efb5f464, 0xefb5630fefafecc2, 0xefae6d31efa4f53e, 0xef9f1a2bef9c99de, 0xef9c0ec9ef9376c0, 0xef8aebf7ef867b23, 0xef7afd66ef754f48, 0xef704cd8ef67827b, 0xef625351ef5ed2d7, 0xef55d7e7ef53a1c8, 0xef515c27ef4b035a, 0xef45e3c1ef442d79, 0xef405bfdef3bc257, 0xef3b499aef336393, 0xef27bfe5ef25c1f3, 0xef1aa0e5ef14a3f9, 0xef1446f4ef100779, 0xef0f752cef0a9904, 0xef036fa3ef011c4d, 0xeef8ed3eeef74773, 0xeef27eafeef24904, 0xeed8005feed5503b, 0xeed19c6feecc36f3, 0xeec441c2eec29284, 0xeeb3e7deeeaf538c], fw [0xf211e45cf20c21a0, 0xf205673ff2019107, 0xf1f218faf1ed422a, 0xf1d7bc61f1d6a30e, 0xf1ce9757f1cbeaa4, 0xf1c305bcf1b24e12, 0xf1af797ff1a5d579, 0xf18f656ef18e9d3b, 0xf18bb700f184c107, 0xf17e1083f1683823, 0xf15a3f02f14ff508, 0xf1485e2bf13a22a0, 0xf138bc52f136c321, 0xf12feed3f12f7596, 0xf11bfd6ef11bb0e5, 0xf119a3c1f10f1584, 0xf10dd18bf10540ad, 0xf0fde6d9f0fd0ccd, 0xf0fb8bcff0f98ddd, 0xf0e15c0af0d80600, 0xf0cde839f0c80a7e, 0xf0c6b257f0c4b46f, 0xf0c2f2aff0c1d18a, 0xf0ad7ff8f0aca32f, 0xf0ac4118f09b0c1b, 0xf09866dcf098082a, 0xf0910bb0f07cc088, 0xf07c119df06e8a4a, 0xf06bac74f05d3d00, 0xf0550638f04db115, 0xf048de9bf0431a9b, 0xf03ea94cf03e94d2], fw [0xf36f8fe3f36ba8dd, 0xf369aaebf363cf5f, 0xf360f4abf35e09ec, 0xf356aec1f355fe38, 0xf353450ff3524ca4, 0xf3492c91f343edc0, 0xf342e1baf3359058, 0xf332450af32e608f, 0xf32e408df329937e, 0xf31da08cf31cf49b, 0xf3150361f310d455, 0xf309757bf3018c9c, 0xf300f1faf2fd4aa0, 0xf2f550e5f2ec552a, 0xf2e889d0f2e52bd8, 0xf2e19d75f2e15437, 0xf2e00acdf2dd65bc, 0xf2db5773f2bdce23, 0xf2baaab9f2b6852c, 0xf2b59c7ff2a8d48d, 0xf299933bf2955dbb, 0xf291cac9f28e3b63, 0xf28abe8cf2869949, 0xf2864d3df2809267, 0xf27fc45ef27fb97a, 0xf2790f02f27749e0, 0xf27654d0f2716573, 0xf26e267ef24dc67d, 0xf243a6cff23bf746, 0xf2370561f223787b, 0xf22366f1f2234643, 0xf22127ddf2200070], fw [0xf57842f1f575adea, 0xf5736cd7f56ff3bf, 0xf56f85f1f5622b29, 0xf55471e4f55208a9, 0xf52eb4c6f52bdded, 0xf519d5caf5157f1e, 0xf51498dcf5139d1c, 0xf5114df5f509c9da, 0xf5077809f504056e, 0xf501874bf5007315, 0xf4fc7b55f4fbece0, 0xf4ee157bf4e92604, 0xf4e3e472f4e13453, 0xf4d74850f4ce3d3a, 0xf4bd0ce4f4b298d4, 0xf4aade0cf4a69c2a, 0xf49e3a72f49c486a, 0xf4984017f48aa622, 0xf47da979f47bfd7d, 0xf478daf2f470a26e, 0xf46b0ae2f45ce387, 0xf453c591f4384064, 0xf434e61bf432da08, 0xf430a717f41e872b, 0xf41db12bf4118660, 0xf409b2d2f3fea3fd, 0xf3fbfcbdf3e09abd, 0xf3dc344df3d2d43b, 0xf3d25dd1f3ccd15c, 0xf3c5b8dcf3a17e3b, 0xf39cd049f398c16a, 0xf38c496df37fb74d], fw [0xf6f946fbf6f72faa, 0xf6f3b81cf6ea4433, 0xf6e44327f6d94d81, 0xf6d56794f6c4c827, 0xf6be9c1ff6bdb4f9, 0xf6b69300f6a23482, 0xf69ceed2f6951b9b, 0xf68c2feef687c632, 0xf68080b0f67f863e, 0xf6784b08f676a85e, 0xf674b383f6706ab8, 0xf6700abff66fc964, 0xf66e1fccf6660a99, 0xf657edccf64c81af, 0xf647a06af64647ee, 0xf643a0aef642b3b7, 0xf63fedd8f63ec659, 0xf639e4e8f6352baa, 0xf6316459f630b4a7, 0xf6240b84f61f8dea, 0xf616e728f610bfa6, 0xf608df14f6087ca3, 0xf606fb2af601cbfc, 0xf5f9514bf5f10a41, 0xf5e0655bf5de708f, 0xf5dac10cf5d75513, 0xf5cb172ff5b8147c, 0xf5b65d59f5b466a7, 0xf5b2cf91f5b2af93, 0xf5af9977f5abbb5a, 0xf5a05a51f59e5558, 0xf599f095f5890407], fw [0xf8c2ce41f8b3df95, 0xf8b1d2a7f8a1d1a4, 0xf8918d52f88791c9, 0xf88254b9f8813eb1, 0xf87d6f5cf879ae56, 0xf86531faf8601856, 0xf85ad439f81bb805, 0xf819eeabf806864e, 0xf805e0d0f7fc6d9a, 0xf7f860aff7f73d68, 0xf7f4a6f2f7efb705, 0xf7ec0ed8f7eb7bcc, 0xf7d90018f7d7f217, 0xf7d60d5af7d5f425, 0xf7d3e655f7d1a160, 0xf7c32851f7b4e74e, 0xf7aecc57f7a84c78, 0xf7a367dbf79def89, 0xf79b980ef79a0479, 0xf797bd39f797a9b0, 0xf79396e5f78c1e26, 0xf78a2943f787b6a1, 0xf78256fcf76bec04, 0xf76a5055f764d900, 0xf7598efcf755671b, 0xf753d92af75332de, 0xf752af2df74f1bfa, 0xf7441f46f73c1837, 0xf73b88dff735f66e, 0xf7344fb4f722f01b, 0xf7185dc3f717924b, 0xf7166305f709e12f], fw [0xfa3e7f7afa3defcd, 0xfa284135fa280678, 0xfa1b9d21fa1b8a46, 0xfa0ec916fa0bbbaf, 0xfa0afc45f9fbd978, 0xf9fb1b45f9f67048, 0xf9f5e43af9ed6bdb, 0xf9e81f01f9c764b0, 0xf9bf587af9bf3eeb, 0xf9ba81aaf9b1f446, 0xf9ada392f9a540b4, 0xf99d1618f99b2e37, 0xf9997466f9965f65, 0xf994a7bdf991d443, 0xf98ee124f983b0b6, 0xf9796277f97468ec, 0xf96da123f96d8965, 0xf969050af96642ca, 0xf95da559f950e6fc, 0xf94dcbbbf94928a8, 0xf9492094f947ee26, 0xf94306b8f93d5202, 0xf92300ddf9214626, 0xf920f172f9133515, 0xf9112ce1f90e05d1, 0xf90badbaf901effc, 0xf9008d84f8f7afd9, 0xf8f78459f8f2c4cf, 0xf8ec827df8e7fa70, 0xf8d3d3dff8d28a12, 0xf8d23a9ef8ce8df5, 0xf8c824a1f8c2d9ff], fw [0xfbd928abfbd68515, 0xfbd5da56fbd19337, 0xfbd0f9affbd03d1b, 0xfbc87378fbc1fe79, 0xfbbdb5f7fbbd6c74, 0xfbbbd6d4fbb6900f, 0xfbb4616bfbab795a, 0xfb993773fb83a79d, 0xfb77ab1efb75fdf9, 0xfb735119fb6bf71a, 0xfb51bb45fb4d45da, 0xfb4a6cbffb475df2, 0xfb44527afb3fbe90, 0xfb3f53cafb2f9e61, 0xfb299f22fb298cbe, 0xfb2519f6fb231c8a, 0xfb168d90fb0c41c6, 0xfb0b9b0efb0730d1, 0xfb02d2bafb025545, 0xfafa9996faf43097, 0xfaf3412afaf31ec4, 0xfaf2d550faed0ffb, 0xfae560d5fae53558, 0xfae450a6fad6d108, 0xfad68fd3face2dcc, 0xfabf2eecfabf225d, 0xfab18749faa89450, 0xfaa06702fa958416, 0xfa8f3e64fa8b6a87, 0xfa85922efa793691, 0xfa657b62fa535f19, 0xfa532815fa4eb663], fw [0xfd92be06fd7de213, 0xfd7d143ffd7c2825, 0xfd740f59fd728d56, 0xfd6b9385fd6a9a13, 0xfd5bec86fd4df112, 0xfd49f936fd46b636, 0xfd4187b3fd41283f, 0xfd365413fd2a8251, 0xfd2517c3fd21625e, 0xfd20f41ffd1e6f83, 0xfd147fc7fd127efa, 0xfd000f5ffcf9344e, 0xfcef3562fcee51f8, 0xfcee3e1bfce7dad4, 0xfce46fa1fcbc58c2, 0xfcb3a128fcb0b01f, 0xfcad22fafcab6d44, 0xfca312c1fc965a54, 0xfc95c9b2fc93fd24, 0xfc8ce869fc857a92, 0xfc81e5b1fc7d3fa5, 0xfc781cc1fc744b13, 0xfc727006fc71a2f7, 0xfc633038fc578108, 0xfc52a036fc43e6c0, 0xfc434f6cfc3a37f0, 0xfc3560a3fc304b77, 0xfc22692afc1c89a5, 0xfc0b439dfc06e2dc, 0xfc0032befbf3c66e, 0xfbf2ffd5fbf08f05, 0xfbe3beb0fbdd4a13], fw [0xff34ca3cff295982, 0xff21fa40ff1f317d, 0xff1593a5ff108115, 0xff0bb007ff0b90ff, 0xfeff49f3fef31135, 0xfeefbec7feee611b, 0xfecd0038fec73f17, 0xfec09ccbfebfc0b2, 0xfebf3deefeb7363d, 0xfeab346cfea11a17, 0xfe9f299efe9e3a43, 0xfe9d4e4efe9abd0f, 0xfe898536fe7f8033, 0xfe79137efe752cb7, 0xfe6fe4acfe6a2427, 0xfe668f8bfe63a5ce, 0xfe59467cfe593805, 0xfe55be66fe540c6a, 0xfe52e78efe43bc13, 0xfe42513efe3fb3c0, 0xfe357e98fe31ced3, 0xfe2f03a5fe2eda27, 0xfe24ee04fe21124c, 0xfe101769fe038224, 0xfdfe3400fdf2f1fe, 0xfdeb5d19fde9155a, 0xfddb2e3ffddac4a6, 0xfdd42785fdd1fa06, 0xfdcfa0d5fdcac070, 0xfdc42790fdb5de79, 0xfdb519acfdb3c732, 0xfdafe879fd9daa17], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff974, 0xfffd826affef6476, 0xffe7446dffdc525c, 0xffd5b9aeffd0dda9, 0xffc7ffefffc03649, 0xffbb0dd9ffba1644, 0xffb72f9affb247da, 0xffa653ebffa40904, 0xff9366bdff8e5591, 0xff8bbef8ff8042e6, 0xff771e10ff717890, 0xff709759ff6b1e02, 0xff6a64e9ff664d32, 0xff637bf4ff60156f, 0xff5ad912ff591f26, 0xff57d418ff4e0224, 0xff437f16ff42119f]]
def HTl6 : List ℕ := [fw [0x18015df017d258b, 0x16cb10a016b646a, 0x169e6cd015c0e74, 0x1569812015353fd, 0x146c34c01441c10, 0x14142e9013cf0d7, 0x13762bd01374a6e, 0x13438dd0123cbf8, 0x12138d0011b9650, 0x1172eaa01036d4a, 0x1018f650100d2f5, 0x100485600fc0ae3, 0xfb3cbe00eb40c7, 0xe6ebf600e52085, 0xdcc7b800dbce5e, 0xda866d00cf7ea9, 0xcd8f6100cd5eda, 0xbe5b6a00bb25c8, 0xb5a43000ab49c4, 0xaa612f00a89d0b, 0x9b12b400973e11, 0x8dcb14008da7ca, 0x7d1c7e007972c9, 0x7194a70071689d, 0x6bcc79006bc2db, 0x656d95005aa6ed, 0x54a9f1004ff156, 0x461e840037a641, 0x377f8a00283e24, 0x1359690012e5f0, 0x6d1140001da31, 0x183cb000085d3], fw [0x33cd0560338e4e6, 0x338d744033753c9, 0x334da800331e531, 0x32d62ed03254b7b, 0x323adbe032193b4, 0x32140dc031a8566, 0x318ebe803136e29, 0x30ce11b030c160b, 0x305006c02fd7b33, 0x2e4b8e402dc10b9, 0x2dbdfe902d2e61b, 0x2cce77902bdbf3a, 0x2ba23da02a4838a, 0x2a3a6ae029e219c, 0x2979547028510f0, 0x283999e0283112c, 0x27f237b027c527a, 0x27b9c990279ab38, 0x270b842026806bd, 0x265228e025b3810, 0x25970890253b67b, 0x24fd823024cbab2, 0x24b06dd024ab494, 0x23e452c0232b9c5, 0x22e10b0022b9cce, 0x1ff998a01fd455d, 0x1f99cb301f8c489, 0x1df5b4e01d84387, 0x1d78ccf01d60a45, 0x1d1137301c2758b, 0x1bcded601b27ea8, 0x1b1ba0301954be5], fw [0x568e4cd055e4798, 0x558da220558a8d9, 0x54d4a6305451f24, 0x5432132053c77b9, 0x53b64640527c1cf, 0x50483f305043e91, 0x503b02e0501ec12, 0x4f901ba04e1cac2, 0x4e193cb04df4982, 0x4cf7dad04c5eff6, 0x4c14f2904afaaae, 0x4a1147a0498ee94, 0x47e9288046685cb, 0x4625b6a0449bf76, 0x44915d704464570, 0x444edb304334fe2, 0x4322c6c042f5b16, 0x426ff3f04265f83, 0x41f30c0041ba7a0, 0x41ade630416367f, 0x3dbd3ec03dbbf4e, 0x3d605ba03d5d6b5, 0x3d3406a03c4c97c, 0x3babbd503b89f84, 0x3b2fa2103aa489c, 0x3a9d77703a806a4, 0x3a639fb039fe6d7, 0x394b290038d297d, 0x3822976037ed5e9, 0x37d981f036b6fe9, 0x36b400d0360e8d7, 0x35ed29b0348bad0], fw [0x713b5f6070da450, 0x6ff9dcf06fdb04a, 0x6fb2fc106f66d3a, 0x6ec7bd306ec1f65, 0x6e5405e06d8abeb, 0x6d11d2a06cdf22e, 0x6cd20e306c8f8c7, 0x6a7415a06a1cb7f, 0x69b225e069a6f6f, 0x6852ff0067eb998, 0x67c57150679d05d, 0x6705c0d065f8c40, 0x65e96b00655ce28, 0x649adfc0649164a, 0x645f20d0611bf8c, 0x60b606a0607d957, 0x5f6da5005f3cc7f, 0x5f1ec8d05edddec, 0x5ed1be405e92276, 0x5e6b21a05dc5681, 0x5dc00f205d2e2ee, 0x5ca18df05c9cd67, 0x5c8b1d605b3f76f, 0x5b2e3fe05aa39f4, 0x5a372b6059a77cf, 0x598b4200597fdfc, 0x5966a0c0593ee2a, 0x58aa0db05878023, 0x584744705827655, 0x580886205807b35, 0x5743eee05719376, 0x56f04a1056cef6c], fw [0x8b3988f08af5386, 0x8a9012908a73031, 0x8a0d474089bc9d1, 0x899451e08921019, 0x88215fc087d9706, 0x878a36208774613, 0x87235810862f177, 0x854263f084d3b0d, 0x84488bd0840c14e, 0x83f909c08307e23, 0x82e26c00822ac07, 0x81da931081c367d, 0x81a1a3808171af8, 0x80ff3e807fc8855, 0x7f14a3307e9e126, 0x7e81e1e07e14b39, 0x7df1fd007d32e76, 0x7cf241407c2e64d, 0x7b9663907b68f72, 0x7b61d9807abe4f1, 0x7a07e13079c7d9f, 0x79785db079721c7, 0x78d6fdc07880029, 0x7860fbb07760f8e, 0x77563d4076c2420, 0x7668c400761519d, 0x759a8bf075846dd, 0x74d067707482923, 0x743437407418345, 0x73943930737486c, 0x72b30ca07291c29, 0x7226516071e8fd7], fw [0xa61fd220a594beb, 0xa53e8af0a527bb6, 0xa5183bd0a4efab0, 0xa4e44380a3d4f1f, 0xa2fb4f40a299bab, 0xa2044000a1c7c7f, 0xa1bf9040a141cf7, 0xa0a8a3e09fe9499, 0x9eb162d09eaff1f, 0x9e9862e09e42190, 0x9e26c5609dd1878, 0x9d451f809ca3135, 0x9bfe69609bae541, 0x9b4abce09a7f983, 0x9a3711209a14cb0, 0x99ceb02098bd72e, 0x97951ed0970c01a, 0x97091e7096e93f5, 0x96930980962ca49, 0x9617738095c5c17, 0x95c2c87095a3cbd, 0x9554841095297e9, 0x94fb30c094db51a, 0x9446d05092f9f0c, 0x922a46c0916625f, 0x915961f090dec56, 0x90bb7d408f4b252, 0x8f490f808e4d481, 0x8e2136008d2e4d7, 0x8d1db1808c8519a, 0x8bff9d408bcb934, 0x8bc52ba08bb81a7], fw [0xcc625580cba5ffa, 0xcba4eda0cb00d14, 0xcafdbc20c8ea02d, 0xc73408c0c69f411, 0xc68fd580c6880db, 0xc5bc5b00c522e2f, 0xc50ef1a0c496dd0, 0xc2c2c3b0c16980e, 0xc14f3d10c1311bb, 0xc0e59850c0c57e9, 0xc0abc1b0c030e59, 0xbf83b3a0be5ae80, 0xbd3bc980bc67389, 0xbba60a50bb9d028, 0xba3866e0b8da9a2, 0xb8c10f60b8b6284, 0xb8561000b76af88, 0xb6e8bf10b66fe14, 0xb656fb80b5f03af, 0xb5891680b570838, 0xb5587d60b4c5e4e, 0xb43cf3f0b3ec1b2, 0xb2fd2e30b2ee434, 0xb2bcf8d0b29216b, 0xb26c47f0b16918e, 0xb129df00b123d57, 0xb11da010b01acc3, 0xafbc3830af29cc7, 0xae157450aad0cc1, 0xaa7f9870a9bca30, 0xa86aee40a83e723, 0xa66b21a0a64e64b], fw [0xe4cb12b0e444b13, 0xe38cdff0e37a6ca, 0xe2a7de40e24e3f5, 0xe1d886c0e1af341, 0xe1a5f730e176741, 0xe06d1730e053e01, 0xdfd1f520df82bdf, 0xdf46f710deefca4, 0xdecd8eb0de5ee96, 0xde3e9be0dda7ff6, 0xdd98e0f0dd7ab2b, 0xdd54d930dd400f3, 0xdc841ff0dc6c967, 0xdbeddb10dbe503f, 0xdbaa7080db1984c, 0xda588900d9069db, 0xd8673a00d80e614, 0xd80b7c80d7eb9d6, 0xd77c8de0d755505, 0xd740dd50d73737e, 0xd7199160d6dc60f, 0xd61b3970d5c0cfd, 0xd597df20d58d9ed, 0xd5585890d455038, 0xd3e58900d297a47, 0xd1c86d50d1b0381, 0xd14c97f0d12e314, 0xd0f3dc60d0c2eae, 0xd0b1e5d0d08b568, 0xcf500990cf07e20, 0xced29b40cebe05c, 0xcdbca910cce52d5], fw [0xfc1dc6d0fbf6ccf, 0xfb56a000fb3963d, 0xfa86e3d0fa3b0ee, 0xfa34de90fa2b28b, 0xf9ed9a10f97d593, 0xf9743460f943e7a, 0xf928ec20f853866, 0xf7b94940f62bbc4, 0xf610d120f5fce79, 0xf52c56b0f4c4bf9, 0xf49503a0f45b191, 0xf3d43430f3c805a, 0xf3a6dbe0f39b3d5, 0xf33844d0f31483b, 0xf3021680f2a6f33, 0xf29cf3d0f19168e, 0xf1642d20f0fb209, 0xf0ec3ee0f037685, 0xef16bf70ef04d60, 0xee76b6a0edd93b5, 0xed2abba0ecda761, 0xec784eb0ebcccec, 0xeb776570eb6aa22, 0xeb3fb360eb0a149, 0xeadb3a00ea2b9f9, 0xea0ad940e9dfd32, 0xe95cc810e8c88c8, 0xe7d83fc0e7757bc, 0xe73d02c0e73597b, 0xe7031990e6e44c6, 0xe5c97c20e59298a, 0xe55fd760e508f91], fw [0x111fb26410fbbf14, 0x10f5579110f31c34, 0x10f0872d10edeec8, 0x10ea5dea10e7b66e, 0x10e5a12310e4f46a, 0x10dde3dc10dcd452, 0x10dbd11310d42cb9, 0x10d2632010d22ec7, 0x10d20c2c10c527ed, 0x10bb937610ba3bc8, 0x10ab00b110a73dde, 0x10a4823610a14efc, 0x10a08789109fba1e, 0x108f0a50108d1e41, 0x108962cf10885afe, 0x1087f37010864796, 0x1083ffa510826436, 0x107911071076bd43, 0x106c111c106b34f8, 0x1063397d104d14c0, 0x103f915210399ea2, 0x1037badc1033686a, 0x102eb809102c96ef, 0x10288d511023c7b5, 0x1020721f101c6e9c, 0x100aca2610091e37, 0x100741cf0fff0ab4, 0xff6daac0ff2accf, 0xff24df50ff1fbe1, 0xfdf6bd60fd56916, 0xfd553160fcdbc6e, 0xfc914000fc4ec27], fw [0x130c4be213006f71, 0x12fda44312eee1cf, 0x12e60a2912dbdcc1, 0x12d6ae4112d3efee, 0x12cf976112c94449, 0x12c4065312ba3e5f, 0x12a2d9d112a0f1f0, 0x129e433a1294b8b1, 0x128099ac127f5ecd, 0x1279372112740479, 0x126a68bb1261f443, 0x125b1c4a12524379, 0x123fdf49123f27f5, 0x123e00f3123b912b, 0x1237fff21232d819, 0x1228c496121e43d0, 0x1200d06e11f81f86, 0x11f3631111df7984, 0x11dee73711cc77b0, 0x11c3ebb811bc8ce0, 0x11b255ed11a7726a, 0x11a2706e11a0635a, 0x119bf74a119b3553, 0x119937611196e39e, 0x11914474118d5582, 0x1189abcd1187026a, 0x1184244b118359e9, 0x11815bf7116fcf77, 0x11690f4b1168f628, 0x1166534d11522834, 0x11414c9311215319, 0x11203267111fc0d2], fw [0x148d0c3e1472ac2c, 0x147046cd14654dc4, 0x145d8422145a77bd, 0x14475e4a14425824, 0x143b72a314384306, 0x1432668d142b1b59, 0x1423fb7c141a9e9f, 0x14178f78141647a7, 0x1407c8dd13ff8bef, 0x13fee7a113fe18e3, 0x13f9f9de13f9d981, 0x13f75dfd13f63192, 0x13f376f713f17905, 0x13eba40e13eb0a18, 0x13ea145f13e8c2c5, 0x13e51bb013e333cf, 0x13de878f13d34b99, 0x13cc7ed813cafdda, 0x13c8ffe813b16198, 0x13a56ea613a1f8c3, 0x138c420a137d9268, 0x137bcca1137ba552, 0x1375300e1373fd9a, 0x137123b3136efff4, 0x136b067513696b8f, 0x13691e941368f70a, 0x1366515c1355e8b0, 0x1352d233134b0d86, 0x134ae048133d41a3, 0x132610df13247843, 0x131d1ef01319aeb7, 0x1316938d130ff42c], fw [0x168762811682b8f0, 0x167b6b5c16770a2b, 0x166a60141662dcc4, 0x164f2958164ea49d, 0x164e35da163fe296, 0x163f01ee163b1ae8, 0x16391cf616326c72, 0x163066b616262152, 0x16218c10161aef8a, 0x1619230e16112819, 0x160b85d6160a0543, 0x16093abe160569dc, 0x15f9058915f71e09, 0x15ed129715ea15f3, 0x15e552d915e3b4a3, 0x15d6d1f515cf00fa, 0x15c3a59115b9110a, 0x15b4522615b10f80, 0x15a4927515a17b54, 0x15a036211593dc9f, 0x158d0791158ad0fc, 0x156f65bf1559af06, 0x1547897015432820, 0x153d9889152c563e, 0x1520167a1512541f, 0x1501521a14f3cd89, 0x14f2b84e14f06525, 0x14df1f1814dc05f8, 0x14d5191a14c85ab8, 0x14b6e63e14af9bf0, 0x14aac94b14a99d2f, 0x14a2c03b148fc05d], fw [0x184b4aab1848d858, 0x1842dee21841833e, 0x1841405b182f6f6c, 0x1824030b1820d7eb, 0x181fed0718120e80, 0x1811f75d1809a1bd, 0x180556dc17f7b3da, 0x17f21e6f17eef90c, 0x17ee9f1017e0d7aa, 0x17d4427717d23e86, 0x17cf894f17cdd172, 0x17b5da3317a8ca31, 0x17a6ba5b17a51ea3, 0x17a31207179dc64d, 0x179b253b178bf2aa, 0x178673ba1773692f, 0x17696987176900c6, 0x1762ca2d1761499b, 0x175d16ac175a748d, 0x1758ab47174bfb81, 0x174b7c9d173e611a, 0x172a0051171daa01, 0x171913d41707b26f, 0x16f3936a16f26d3c, 0x16d8db3616ce1608, 0x16c13a8516bf6e3a, 0x16bd9e6416baabf4, 0x16b9327316b79a4c, 0x16ae5f6016ad4002, 0x16a9d3a516a972f4, 0x16a6f29616974bc9, 0x168be1ea1687ac86], fw [0x1a1f81471a1a3741, 0x1a1099b11a0dd753, 0x19f9853819f882d3, 0x19f61b7919f190f6, 0x19e3273e19c99b31, 0x19c23ef219b10d78, 0x19ab818c19a534eb, 0x199e0451199645c7, 0x1992ce9d198d8696, 0x1986050b198447ef, 0x197e399d197874df, 0x1971a68d1971a2b5, 0x197159d5194c727f, 0x1940d62b193f67d0, 0x193666b31932166e, 0x19316c51192fa468, 0x192764f519220485, 0x191f1f1e1915b9f9, 0x1912df7e1900d664, 0x18fcf65e18f0b99c, 0x18ebe62518e553e6, 0x18dfc39b18d0de24, 0x18cd4a2c18b7ea44, 0x18b5dc2018b45e83, 0x18b2229518abab66, 0x18a6c71e18a4cf40, 0x189e7f59189aed26, 0x1890a58818878687, 0x1884030b1883d8b2, 0x187e46dd187cb1ff, 0x18785d92186cf39c, 0x1866528818587612], fw [0x1bb989161ba14a5e, 0x1b8f65691b8922e2, 0x1b7d253c1b7ca422, 0x1b7a24c71b7626a5, 0x1b7318571b730553, 0x1b69a8761b66c30f, 0x1b535a1f1b41eeb0, 0x1b41b40c1b3f73db, 0x1b2864031b263704, 0x1b204e6b1b1eb98d, 0x1b174b171b14117b, 0x1b111ef21b10c2b9, 0x1b009ac01af4ff40, 0x1af3f5c01af34f57, 0x1aef0a5c1ae4e24e, 0x1ad887a61ad66f96, 0x1ad5dc631acfbf12, 0x1acd9fcc1acce925, 0x1ac5baae1abaedd7, 0x1ab8feaf1ab7e913, 0x1ab5b7c31aa76422, 0x1aa6faf41aa5b043, 0x1aa566301aa4883c, 0x1a96ad7e1a8de948, 0x1a8459591a77daa3, 0x1a708e2c1a6790f8, 0x1a675de11a599b4e, 0x1a5145ae1a40b6e2, 0x1a3ed2a51a39c260, 0x1a30d6781a2d2d2d, 0x1a2bbbdf1a2b2f3b, 0x1a2773ce1a2227f0], fw [0x1d31b8651d304118, 0x1d2981131d12be7f, 0x1d0f21081d08377f, 0x1cfd5bb41cfa58f1, 0x1cfa53541cf8fd50, 0x1cf6af3c1ceef4f0, 0x1ceea1c61ce05804, 0x1cdcbff51cd976be, 0x1cd706321cd1edaa, 0x1ccbb4da1cc9b85c, 0x1cc162bc1cc0c5c1, 0x1cc017fb1cbf83a8, 0x1cb8ae9a1cb7a32a, 0x1cb7910c1cb1bf42, 0x1cac151b1ca11f47, 0x1c9eab951c98efd1, 0x1c8d75c81c8980c4, 0x1c885ad31c816651, 0x1c7f0ac31c7d06c6, 0x1c74d11e1c72d32c, 0x1c6e91111c6aa5e2, 0x1c5322c11c48d482, 0x1c46c4891c4026c4, 0x1c397fcf1c35d04c, 0x1c2db41e1c2484b9, 0x1c1804201c0dfe69, 0x1c07ad011c052ca3, 0x1c014a8c1bf4e0ca, 0x1bef76861be28d47, 0x1bdc16451bd54438, 0x1bd4f1bd1bd4c326, 0x1bd2c3da1bc6f234], fw [0x1ec4aab71ec2acc5, 0x1eb2828c1eaf3d20, 0x1eacbc1e1eaa6496, 0x1ea5a1221ea51ae1, 0x1ea164261ea10542, 0x1e9f10381e9e57ba, 0x1e92b0131e92407b, 0x1e8d28021e87b57b, 0x1e8001741e778b83, 0x1e7281f01e6b274e, 0x1e62fc591e5d75de, 0x1e5ae2c41e556e5a, 0x1e4544061e450ecb, 0x1e177a201e067d63, 0x1e0250591df8fec9, 0x1df357991df2b8f0, 0x1de946c61de93a5b, 0x1de8e1c71de67583, 0x1dda77c71dd81934, 0x1dc84a6b1dc44813, 0x1dc2b3351daa1444, 0x1da9e3d91da71265, 0x1da1f8941d9f87bc, 0x1d9f4d271d968a8f, 0x1d954e361d8ea0f7, 0x1d8842c91d85d93c, 0x1d7e57a71d738d10, 0x1d6eb75a1d6843ba, 0x1d67dbca1d660c36, 0x1d64f06f1d5f1f38, 0x1d5370731d4d3319, 0x1d438c6b1d327c84], fw [0x204b9a30204b3c79, 0x204381642042f604, 0x203b05902039079e, 0x202e1974202a6fbf, 0x2022b8ab201e02da, 0x2012b102200e5b49, 0x200d207b200b4f2c, 0x1fff54621ff761d6, 0x1ff60e501fee1b4c, 0x1fee15b61fe2eecb, 0x1fe0058c1fdd3cac, 0x1fd5d03e1fd50900, 0x1fcbc25b1fc9dfb9, 0x1faf7fbb1fad692d, 0x1face5961fa98431, 0x1fa4f52e1fa4049b, 0x1f9fb7bd1f9ef0ef, 0x1f95fa7c1f8b673a, 0x1f89857d1f896948, 0x1f7dbb0b1f7c9505, 0x1f75b6f11f64d442, 0x1f5d7fd71f54ce52, 0x1f4bc4a31f42b8d0, 0x1f3f0a551f3772a4, 0x1f2c8c341f2bc2ef, 0x1f1a5b131f14e17d, 0x1f14240a1f1358cb, 0x1f03e9d31efdae14, 0x1ef8f4e31ef73f20, 0x1ee64f861ed8346c, 0x1ed7381e1ecf1028, 0x1ecd12361ecc196a], fw [0x21d10d3921cd7fc5, 0x21cd762c21ccc331, 0x21cb81d321c59a9c, 0x21b4d9ec21b13e8c, 0x21aaa9a8219c7243, 0x218eaff921763e2d, 0x2169897021612c86, 0x21531ad721508b3b, 0x21500eff214e415b, 0x2146f2d5213ee311, 0x213683b821360196, 0x212dabf62128b887, 0x2125e31021252c41, 0x211bfefb211025cc, 0x21071b6621032e8f, 0x210140de20f4600f, 0x20f430af20f37a47, 0x20f15c1e20f0b765, 0x20f0b6ad20efc6a4, 0x20efa4da20eda6e8, 0x20e1e6eb20ded162, 0x20d6760020c6dc9c, 0x20bbcaa120b888ad, 0x20b25b4320ae8192, 0x20aaa04a20aa36b1, 0x20a3550b20a0088c, 0x209ccde6209c33ce, 0x2086d0932078f2d2, 0x206cf7ca206a2a54, 0x2067d3952063cbbc, 0x205fad772054da51, 0x204e8f45204e2154], fw [0x23429e96233ea2bc, 0x233e25b1233bf7ee, 0x232da85c231e19f1, 0x230f051023084d95, 0x2307dc7b23065da5, 0x23036e9222fd335b, 0x22f6258322e41349, 0x22e0b8d022d5b680, 0x22ccf16722c5edb0, 0x22c0be4b22bf408d, 0x22be3bac22b1aa80, 0x22b197b422b15805, 0x22b007f722acd2c6, 0x22a40cef229c7e42, 0x229a805022970189, 0x2293a46a2292e06a, 0x2290833a228e8548, 0x228611d9226d5b15, 0x22628a9b2255ed4d, 0x2245706e22380963, 0x2235bf3d2231e6b9, 0x222fe8c7222dca71, 0x222a605622293f4e, 0x22254caa22211736, 0x221f9cc9221d742f, 0x221a7a202219c4ac, 0x221809d4221183aa, 0x21ff861a21fb0ec4, 0x21faca8c21f49d22, 0x21ef562721e694e0, 0x21e009fe21dccbdc, 0x21d30b2b21d190f8], fw [0x2507b4282506e47e, 0x2506e1cd25027b1c, 0x250147da24f62509, 0x24df79cf24dd0a16, 0x24cdb5ca24cb5dca, 0x24bfccbb24bc10cc, 0x24b1804524a9feb0, 0x24a93a462490a637, 0x248ac64124828fe8, 0x247f68d0247f177c, 0x247ec501247795e7, 0x247694e02472d750, 0x24709565246cf09b, 0x2464a91124640a1e, 0x245f4135245be821, 0x24585d78244b0490, 0x2446f7d9244289ea, 0x2442727e2440379e, 0x243c39d624322cc1, 0x2427adef24246fcd, 0x241934e92417f85f, 0x240d772d240c8f51, 0x23ebbf0423bf15c9, 0x23bde4bf23ba9ade, 0x23b91cd123b869db, 0x23b8500723af0cf7, 0x239c377f239a302d, 0x23982f2c2390a4b4, 0x237a4b422379ceed, 0x2377c6c523771f05, 0x2376a3f1236eac17, 0x23599f212348e4cf], fw [0x2708e3b527057337, 0x2702730e26f890f4, 0x26f4edfa26c9a304, 0x26c63ec626c4ec69, 0x26c0f82b26b11f11, 0x269b63f526999b04, 0x269798c5268be603, 0x268a2ddb26894bde, 0x2685ea79267260c4, 0x266e5fd9266deeae, 0x266bd8be266a04d3, 0x2660d169265db8e4, 0x2655d7b7264f618f, 0x263f43d52632160d, 0x262203b0261a04ae, 0x260fdf7a260f6c01, 0x260a5de12602d84e, 0x25fba22325f76621, 0x25e79be525da145c, 0x25d30e4b25bea2ad, 0x25be47e225bde784, 0x25a91a4f25a3328c, 0x259da88e25925e8a, 0x258b7ebb258adba7, 0x2588450e257ed7ae, 0x2570eb0f2566ecc0, 0x2566429125656af7, 0x255580e42553482b, 0x254ff5a7254d12ba, 0x2537e02225315052, 0x252bd14e2524fb1a, 0x2511411d2508623c], fw [0x295854d62955f6e2, 0x294df853292b1bb6, 0x291f20ae291dc6ed, 0x291c1ecc291329b8, 0x2911d79f29089c1c, 0x290821d32901a4f0, 0x2900cb7b28fccda3, 0x28f50fbd28f4bb94, 0x28eb5bed28e13ef5, 0x28d7750c28d56aec, 0x28d4135828d1d114, 0x28cad25028c0842d, 0x28b36dde28b33b1e, 0x28b2dc40289aa7ad, 0x289867622878d88b, 0x2871987028669c61, 0x286636e12861a89f, 0x285952ff2856b8da, 0x28545f90283d8133, 0x283925e3283298fb, 0x282f3fd6282ee555, 0x28298e47281a0ac3, 0x28180cd1280cb0d1, 0x2801172f27fea196, 0x27e2603c27d795f7, 0x27d2905627c4d686, 0x27bb7a6527ba8bc4, 0x279f25c3279e9bd7, 0x27965be7277e424e, 0x276371ee273dc8fa, 0x2737dc00272b148a, 0x271d62a3270f63dd], fw [0x2b3cb3ae2b384e69, 0x2b2363de2b0ae6db, 0x2b0a49c22b048119, 0x2af0bb852ae4f374, 0x2ae372762adfaeba, 0x2adf4bc82ad79db5, 0x2acf402b2ac4e709, 0x2ac4618f2ac0c888, 0x2aad69b42aa9acec, 0x2aa4e2082aa36213, 0x2a9a26392a90dac6, 0x2a832ba82a7d5111, 0x2a7b531f2a769675, 0x2a61f4fb2a58512e, 0x2a56c3982a464587, 0x2a4395252a3aac19, 0x2a39c5152a2ae0b7, 0x2a23b9312a1f99c2, 0x2a14fa3f2a0fef79, 0x2a04a6f02a022fb5, 0x29ff60ed29eae6e4, 0x29dcff0e29d90de2, 0x29d86ec929d773a8, 0x29d28bcb29cf5bb3, 0x29cf0e3229c6f812, 0x29bd87f729b9af03, 0x29b4e07129b265ee, 0x29a65d8829a4ac55, 0x2997d369299138a1, 0x297d6c70297b5bfa, 0x297a1e30296f46b2, 0x296f2cea2968bb86], fw [0x2cdf01612cdecf96, 0x2ccb1ba52cac234e, 0x2ca8e0c92c9d0f88, 0x2c961f202c8f7a20, 0x2c8b39162c816906, 0x2c7c53e92c7b9cb0, 0x2c78dd262c6a8e30, 0x2c68251f2c64e0c1, 0x2c64ba5b2c5de349, 0x2c5ba1c52c59a3d3, 0x2c5770eb2c5261fe, 0x2c4a8fb52c378c9e, 0x2c2d85822c297902, 0x2c218da72c1f2b17, 0x2c1696d22c168de5, 0x2c045f682c0307ff, 0x2c02390f2bfc373c, 0x2bfbd9882be308e0, 0x2bde80912bd8dc92, 0x2bc56d872bba16a3, 0x2bb2879d2bb030e9, 0x2bad03722ba515dc, 0x2b9ff8c72b9c8db7, 0x2b90501a2b8dd4d5, 0x2b87eb7f2b7c06f4, 0x2b74bfe22b6e3e66, 0x2b6e19872b6c6083, 0x2b656ade2b61e9ab, 0x2b5de7512b5acda9, 0x2b58b6bf2b4f29d1, 0x2b495f572b447194, 0x2b3fe9032b3e76ca], fw [0x2ed107412ecf6ae8, 0x2ecce9e42ecbbed3, 0x2ec9c0e12ec3105d, 0x2ec119432ebd7d8c, 0x2eb93f452eb807b8, 0x2eb68ee32eb43125, 0x2eac84b22ea5873a, 0x2ea13cce2e9dad67, 0x2e7a1d172e767362, 0x2e7529732e50ac50, 0x2e43db2d2e2e194a, 0x2e2aacd12e2a9eff, 0x2e2926602e283404, 0x2e1a2f422e16a049, 0x2e0d5d842e0c79f9, 0x2df6e5fe2df47542, 0x2df33ee42defd260, 0x2de886a92de870d1, 0x2de6fd852dcbcf06, 0x2dc3aae52dbf21b0, 0x2dbc62f62db19182, 0x2d9e07cd2d974ed7, 0x2d94a3dd2d72959f, 0x2d6fc7612d6aeade, 0x2d5cdba32d53b274, 0x2d4d18282d3fc985, 0x2d261c402d15676a, 0x2d13f1ad2d0beb40, 0x2d05bb652d03c972, 0x2cfd5a922cf5e6dc, 0x2cf1b8662cef62b0, 0x2cef499f2ce59e31], fw [0x30d6943630d601e9, 0x30ce6e1c30c09424, 0x309ee35530985041, 0x3096154b308e43b4, 0x308c076830863d0e, 0x3084703430819deb, 0x30759bcc3072bf9d, 0x3070914a306f30fa, 0x306df2ab306abf8e, 0x3061f7a330574378, 0x30481d7b303eaf00, 0x3037ed3d3035d7c2, 0x302e2e9530246388, 0x301acc833006c5a1, 0x30069e0430038249, 0x30035b2230031c15, 0x2fe7c9192fe79c3e, 0x2fe78c722fe6a223, 0x2fdcbbd52fd56f02, 0x2fc6b7462fb88f2c, 0x2fb7cf4a2fb76b52, 0x2fb1567a2fad1d5a, 0x2faa530c2fa47f94, 0x2f9877902f8db985, 0x2f8c17202f662d39, 0x2f58e2282f573b6e, 0x2f4b06992f34b914, 0x2f30c5d82f309074, 0x2f1da0da2f1c943c, 0x2f14a8632f12e870, 0x2f094a1b2ef13863, 0x2ee74f472ed8b998], fw [0x323023d0322e8415, 0x322c03bb32297346, 0x32246d9b321b92f5, 0x3217c6d0321179e2, 0x32040ab03203cdfc, 0x320260c931ffca26, 0x31ff733b31fb1e2d, 0x31f7aed031f4c14b, 0x31ed0e7231ea85a8, 0x31e1253431d53927, 0x31c90e0131c8b564, 0x31c7a5eb31c6b213, 0x31c0d67131bfd8be, 0x31bf387831bbaae3, 0x31bb05e231b10ed6, 0x31965af93192aa8a, 0x318e702f318e2570, 0x318bd3633182aa50, 0x317f3e30317bff68, 0x3176797f31703d0a, 0x315d0e623159b269, 0x313e5b43313cea9e, 0x31380f36313599e8, 0x3133f3c631339bf6, 0x3130b2293128559e, 0x312566bc3124a86a, 0x3118f89031171261, 0x310ec368310e6af6, 0x30fe32d430f88a9a, 0x30e783f730e2f927, 0x30dc022d30d8d92d, 0x30d778d030d6dbf4], fw [0x34289939341987eb, 0x3418622934177952, 0x34126b32340ebee1, 0x340a497934032650, 0x33e64c7f33d61420, 0x33c9cf7733b3fb99, 0x33add0b033a201f1, 0x3390c78e338d45ba, 0x33848e8f337d3dd9, 0x337b3fe733744eef, 0x336ff98f336bb525, 0x3369ec483369c6de, 0x3357745b3355200b, 0x3353bbc1335224b7, 0x334fa459334705ea, 0x33460fdb3338080d, 0x33360a1b332d04fd, 0x3327ecb63321f861, 0x331fbbee330bc83f, 0x32f6025332ee26a8, 0x32e12f1132c3998a, 0x32be414732bdc559, 0x32bd3fbd32ba0178, 0x32b6d4eb329f6f3e, 0x329688b732967ceb, 0x328e4a82328ceff4, 0x328c66663285104e, 0x3281db94327a6117, 0x327093b232638247, 0x3261c2cd325bfdcc, 0x325b3a6f325a9ae8, 0x32584bc13230895e], fw [0x366c064c3667bb09, 0x366227033659602e, 0x3648edc836413334, 0x363a860e360f4962, 0x3605a44836034e5a, 0x35e987ee35e7ba39, 0x35d4cba335cce3d7, 0x35bbf2e035b8118d, 0x35b79e9235a4b1d9, 0x35a2f0e7359fd3fa, 0x359c72d4359b5fb2, 0x3592808d3585cc15, 0x3581be7735716f00, 0x355aa408354e62e8, 0x354d841a3545d64b, 0x3539c95435361ca0, 0x3534453d35298724, 0x35278168350b49ff, 0x34fa0edb34f4b8d4, 0x34f36dbd34f18a1b, 0x34e42d4934e12f1f, 0x34e0ec6934e08ecd, 0x34c241d034b78773, 0x34b3fc6834b25380, 0x34b14e2134af25cb, 0x34a9824534a16f1a, 0x34983f803497aacf, 0x3481dc58347ecb81, 0x347cf43a3470640a, 0x3463e9e734626ffa, 0x34591dd33453f0d8, 0x344572dc3433227c], fw [0x384ca35238335ff8, 0x383170773830f6f5, 0x382f5e2a38152b98, 0x380cd4ab38010eb2, 0x37f054c337efe922, 0x37e5a97d37d71384, 0x37d47e4c37c57a9d, 0x37c1bc5437b912f1, 0x37af191c37ac98c3, 0x378c8c6d37869bfb, 0x378573b33782d42d, 0x37804ae9377ea139, 0x377b1dbd377af364, 0x3762d95e375e0433, 0x3757d0ad3756f9a5, 0x3754f62f374f25e5, 0x373b5cb4373aab5a, 0x37369ee7373503e1, 0x372598a5371d9e0d, 0x371b337c3719e4f0, 0x36fc718e36f9f771, 0x36f8f21236f8bd7a, 0x36f8629336effe2f, 0x36ee7c5136e968a5, 0x36e8587436e3044c, 0x36dd783d36d5def0, 0x36d3e0fe36bb486f, 0x36a6df55369ff432, 0x369dd50d3690a4c7, 0x368d64eb36830d5c, 0x3682e27736806219, 0x36780c1436755a87], fw [0x39f43cb439ea6a09, 0x39c6c8f239c223f4, 0x39c0017f39b8930e, 0x39b26b7e39b20889, 0x39ad8d5639ac1556, 0x39a8e06e399e7ed4, 0x399c80e2398fbb2b, 0x39836c79397930c2, 0x397887b1396db5a2, 0x396a147f3963a236, 0x3962d76d395cfdd4, 0x39503263394e33d9, 0x39486060394467d0, 0x39310c96392b712f, 0x392447df391d82e1, 0x391c92e1391b84ef, 0x390b8a263904b72b, 0x38f9152038f454a0, 0x38f42af538f24330, 0x38ee122138eb7fc7, 0x38e4e66638e4dee0, 0x38dc3e1b38c9ae14, 0x38c429a338bbf096, 0x38b6343a38b07148, 0x38a9736538a8282a, 0x389d928d389ac94b, 0x389174eb387d1fbd, 0x38708a8a38705ac6, 0x386fa3f7386a8bb8, 0x386a024c38661bfa, 0x38614b57385a0da1, 0x38533f92384e64a6], fw [0x3b8731bc3b7f7585, 0x3b7e7ce23b7b6831, 0x3b74a5c83b71705d, 0x3b7154453b6f3236, 0x3b6d61b03b6bebd0, 0x3b69edde3b665fc2, 0x3b615cd33b5a00c3, 0x3b57eee33b4a3d73, 0x3b2d10b43b1583c7, 0x3b1360c23b039487, 0x3b01269e3b00dda1, 0x3afdd82b3addcdbf, 0x3ad2489e3ac4e0c9, 0x3abae1443aaeb34f, 0x3aa74f5c3aa18d85, 0x3a9b20153a989b50, 0x3a95589e3a94eede, 0x3a9274423a8c466e, 0x3a85dc5a3a840687, 0x3a6c89e73a6b6f46, 0x3a68602a3a63af16, 0x3a61b1243a4f594d, 0x3a4a02413a37f8b4, 0x3a34c9173a302019, 0x3a2e8aff3a2d4d6e, 0x3a270b7c3a1f1af4, 0x3a17bee43a17691d, 0x3a1162e83a0e28a9, 0x3a0bdb4d3a08378e, 0x3a044eee3a02f2fb, 0x39fce34239fc2236, 0x39fa9ef439f8a102], fw [0x3d647c643d5f48bf, 0x3d5dcfac3d488192, 0x3d464b2c3d4212c4, 0x3d39d9fd3d2a8f10, 0x3d1af9203d188ee0, 0x3d1410a03d085f3a, 0x3cf40eaa3cf22632, 0x3ceef34d3cedaa42, 0x3cd755783ccd790e, 0x3cc0bec13cbb62c5, 0x3cb770553cb61d2a, 0x3cb4dfba3cb1d87e, 0x3caae5fe3ca6d8d1, 0x3ca659b63c94a5bb, 0x3c734b153c5f62d5, 0x3c5e20a13c594ee7, 0x3c4a96ec3c4898fa, 0x3c3ddb7e3c3328fd, 0x3c296e643c0e3ce3, 0x3c0c3ef13c0b8a7a, 0x3c063bba3c002ccb, 0x3bfbf7fb3bf99d43, 0x3bf476663bf11c05, 0x3bd8b7413bd79a7d, 0x3bd53df73bc98f32, 0x3bc76bee3bc67dff, 0x3bc02ba23bb1ccea, 0x3bb045e73bad74bb, 0x3ba65fd73ba11886, 0x3b9f190c3b9cbc32, 0x3b9abe403b92b57e, 0x3b9062b03b903493], fw [0x3ef97c6f3ef93338, 0x3ef53d3b3eee7cc2, 0x3eebdb663edcf129, 0x3edc49ac3edc0dd3, 0x3edb19243ed9a7cd, 0x3ed97b9a3ed5308b, 0x3ed4d3803eb26231, 0x3eb0e4943ea69a6d, 0x3ea1fdaa3e9837ae, 0x3e9579393e8281ec, 0x3e7e60843e7b314c, 0x3e7accee3e78a7da, 0x3e64d9db3e5f8147, 0x3e59531e3e535b6b, 0x3e48c8833e486425, 0x3e47d0bc3e343fdd, 0x3e2eb30e3e23c57f, 0x3e167c703e0fbaed, 0x3e0d378b3e0a737d, 0x3df9bce73ddf4c97, 0x3dd65db93dd4c8db, 0x3dcec4973dcc6477, 0x3dca6fdd3dc30c22, 0x3dc12b3c3dc07090, 0x3dbbc5693db8d78f, 0x3da550423da1a4b4, 0x3d9f22d83d9d0403, 0x3d99cbf43d981ff4, 0x3d97dc173d95a5b2, 0x3d8943373d7e7d51, 0x3d7bf6113d7aea5b, 0x3d6d1ad73d647d8d], fw [0x40c827eb40b23dd4, 0x40a6c97d40a6387f, 0x40a10e4d40953a24, 0x40893c684086f7c2, 0x407e519040769fc8, 0x407460b44070ed4c, 0x406696824062e635, 0x4042e1f0403f3db5, 0x403e386340391cfa, 0x402d5c89402d1c48, 0x4024c6a840241a75, 0x400dec6f4008e589, 0x3ff0382e3fe6bf8c, 0x3fe0722b3fc62142, 0x3fb4bec83fb4a1b1, 0x3fac20553fa3cab5, 0x3fa235d73fa1bafc, 0x3f9ed7463f9632c1, 0x3f7da8ee3f784a5b, 0x3f7345243f6393df, 0x3f6109403f6032d1, 0x3f570cab3f542ad5, 0x3f50b2993f4ce927, 0x3f47b4723f444789, 0x3f42b4e23f3af631, 0x3f3220423f2cb5bb, 0x3f2a39153f253426, 0x3f24d0f83f218e76, 0x3f203f7d3f1f2f2d, 0x3f1ef9693f1e8a96, 0x3f1ad1c63f11e61e, 0x3f0dd6bf3f05fbb7], fw [0x425ae32a423fff81, 0x423d13a14237dc1f, 0x423605e04235aabe, 0x422b59a642257abf, 0x422304064220096e, 0x421c8e7c421b9e51, 0x421b4845420caab1, 0x4208ba844207e7d8, 0x41fa894441f68b48, 0x41f0a8f041dfec5b, 0x41ce915b41ca8aa3, 0x41c617f441bb5ca7, 0x41ba014e41b471ea, 0x41b3117641a793e0, 0x41a74a4041a023fd, 0x419ad7e1419398f4, 0x418beb7a41879dec, 0x4186b43c418523cf, 0x41792a334171bee6, 0x416f9e68416dcdcf, 0x41662e87415a3208, 0x4159bc71414eb242, 0x4137f67d412cd9ef, 0x4129016b4127c93f, 0x412776c44122bd15, 0x411f9640411cd47c, 0x4114b40641148ee1, 0x41089e5c40f81f67, 0x40ddaf9240db43bb, 0x40d95c7240d42744, 0x40d0acba40ca25dd, 0x40c96f3640c84736], fw [0x44634242445fbfc2, 0x445f93e9445b1e0e, 0x4456acbf4450331b, 0x444e9c374444997c, 0x4444555f4433f204, 0x44314a1444285026, 0x44274b664414525c, 0x440ee946440c1586, 0x43f7730743f46db5, 0x43f2e7bb43c670a4, 0x43c6146643c4d07c, 0x43c0ce2443bad939, 0x43a60673439d2509, 0x4394e7ac43949f15, 0x439431af43932316, 0x43857cd0436f9d6a, 0x43624b4d43617680, 0x435eca97433f2be2, 0x433a19444339732d, 0x433519e343210063, 0x431ec8a14318eb88, 0x431850ab4312336e, 0x430feb274304bd90, 0x42f9e1c542ef56bc, 0x42e2210242e0a50f, 0x42dd19c042dcde15, 0x42dac7d042d93460, 0x42cbeb5142c78629, 0x42bc09b942b8cbf3, 0x42b8913d42b400c5, 0x42a865824282c61f, 0x42656e22425e5c61], fw [0x465160624649ef30, 0x46397dc84625e315, 0x4616ee1b460b8590, 0x4607375a4606d4cb, 0x4605459d46010699, 0x45fde92145ee4c66, 0x45e7462245e531cf, 0x45e243c145dc8b9d, 0x45cf257b45c93ce2, 0x45c6068045c531b5, 0x45c1204245af95a7, 0x45a9ef3e45a2bd53, 0x459dc180459ab031, 0x458b3062458300b5, 0x4581bd354581488d, 0x45781def45723d02, 0x4556943b454ec694, 0x454ddd2845466135, 0x4545012e453eac38, 0x453bd2b545284900, 0x45264b0e45098cc7, 0x45078640450204c2, 0x45006fe444ff6a9d, 0x44fc093844f9a121, 0x44f80b8044f2e2b8, 0x44eddf6a44e8edd5, 0x44e87f8344d9d4fd, 0x44ba20b944b56294, 0x44b1df4944b00b9d, 0x44aeeca644a75359, 0x44848d684479fb17, 0x446f08014467ad5f], fw [0x482c23fd4829e7b2, 0x4823f86a481e90e2, 0x4816a7704815eb62, 0x4814e19f48142355, 0x47ffb6ce47f519be, 0x47ebdc3847e80b44, 0x47e5657147e4d4cf, 0x47da459c47d859a7, 0x47d4ab3747d35cc5, 0x47cc15a147cc135d, 0x47bbb96247a02e88, 0x47904ada47804f78, 0x477e673b477921b5, 0x476ff33d476ae4be, 0x4769d23b4758c351, 0x47506db1474d93cb, 0x474bbb4047495fda, 0x4748029a47402b00, 0x4732c9cd473083f5, 0x472eb10d4729b3ad, 0x47265a88471f4838, 0x471a9eab471a3f4c, 0x4716d696470e5aa6, 0x46f91c1646eef74a, 0x46de8e6d46d9027c, 0x46d1343346cf6c6c, 0x46cc7c3246c04fb4, 0x46ab8c5d469e9cbc, 0x469125104687bdb8, 0x467b3d8e467578e3, 0x46750f174672c2ae, 0x46723e5a46543f23], fw [0x49b7e33a49ae948c, 0x49ae6d2849a85199, 0x49831ac8497a7ffe, 0x4979f0c1497654fe, 0x49739e4749732a02, 0x496f31ec496e309b, 0x4969713049638ae5, 0x4956d5c7495121c8, 0x493f2993493d6039, 0x493a683649387dff, 0x49386a44492954ba, 0x492905ba49290217, 0x49265ad74925c69d, 0x4908f6ca4908b58f, 0x490424c948fb049d, 0x48efa9fe48ecb534, 0x48e80ba748c9a67d, 0x48c6233d48c61a9e, 0x48be5cbb48b9efef, 0x48af103048ac8e08, 0x48ac88a548a958d7, 0x4899045348970661, 0x4889554c487eea52, 0x487dbe37487aa5b6, 0x487a66a14876ce0b, 0x4874f1e34874aedb, 0x4870f2ec48706d7b, 0x48618a17485e920c, 0x4858e2ac4852f67f, 0x484e78bc4848e402, 0x4848aa8a4847953e, 0x483b5df548357386], fw [0x4b6182b34b60f3b0, 0x4b60901a4b5e271f, 0x4b5ce2e84b4f0491, 0x4b1c73284b0dc72e, 0x4b0caed64b082135, 0x4b0367de4af0b8a4, 0x4ae93fac4ae62d33, 0x4adc85924ad5b86c, 0x4ac8cc124ac7e3db, 0x4ac6292d4ac5103f, 0x4ac445fd4ac40215, 0x4abc52cc4ab896dd, 0x4ab5150d4aae6ba5, 0x4aa1c60a4a9f97c1, 0x4a9a12c94a971379, 0x4a9663494a931f34, 0x4a886e2b4a84ef87, 0x4a7f15f94a70e2df, 0x4a6ba7944a649ec2, 0x4a62e2654a5c8590, 0x4a5bc7464a57f14b, 0x4a51e85b4a4b4ef2, 0x4a4a0dd84a48aa10, 0x4a3f94994a3cbdaf, 0x4a38c5a14a1f40d4, 0x4a1c0b554a0a0cdc, 0x49f5718249f4b6f3, 0x49f0253449e6315d, 0x49e123d849dfa7ce, 0x49ded59149dae1ff, 0x49d6e5d049d6c96c, 0x49cb854f49c79cea], fw [0x4d2284604d21c783, 0x4d1d9da64d19f36f, 0x4d175b8d4d0de9d2, 0x4d0be9ee4d0394ab, 0x4cf37c0c4cf0b7f5, 0x4ce9c1be4cd8c593, 0x4cc53bde4cc1727a, 0x4cbe25a04cb1afc3, 0x4ca068fe4c904e01, 0x4c8c1ce14c7653a3, 0x4c684ffe4c67de73, 0x4c551ddd4c3f0f5f, 0x4c32fa834c286f12, 0x4c1e89c14c1b33bf, 0x4c18bbee4c146b39, 0x4c0de1c44c0be3d2, 0x4c009d7a4bff2ee4, 0x4bed018e4be10cff, 0x4bcf945c4bc223ef, 0x4bc08d894bbb4238, 0x4bbacdf34bb6e674, 0x4bb6d5dd4bb324be, 0x4bae90d44bae59d7, 0x4bade9734b9f3808, 0x4b9a5a6f4b924ecf, 0x4b8f5df54b8c7817, 0x4b89a06c4b7eff8e, 0x4b7ea4914b7ca892, 0x4b75be954b752828, 0x4b71926f4b6fce7e, 0x4b6f6de44b6bee85, 0x4b699fb74b61f108], fw [0x4ef095914eeb4d33, 0x4eeb2c5c4ee76121, 0x4ed9c8954ed8ba0b, 0x4ed7b9554ecb8f27, 0x4ec4de674ebe3c69, 0x4eb28e574eaff3ef, 0x4eafc30d4eae8604, 0x4ea90edd4ea87be9, 0x4e9b9a464e8f0513, 0x4e709ecc4e6c9881, 0x4e684b0f4e64c63f, 0x4e645ca64e4645b4, 0x4e44541f4e2fbe39, 0x4e2d6bba4e27eff3, 0x4e25c6224e22ffb8, 0x4e22bd644e13dceb, 0x4e0c7c5b4e0750af, 0x4e06ea244e05c025, 0x4de6dbf94de66d26, 0x4dd70b2d4dd41c08, 0x4dcd5a2d4dc6859a, 0x4dbccc194db80076, 0x4db711d54da90b54, 0x4da6e4974da5fc99, 0x4d9ca1ec4d98972b, 0x4d9786b64d8d91f1, 0x4d8baaea4d868f19, 0x4d7399a84d7137c9, 0x4d6ee1a34d6c4425, 0x4d69c2914d62df63, 0x4d56a6c94d53c521, 0x4d47c7024d33d58d], fw [0x50df46ca50db25ab, 0x50b43c7250a40bb2, 0x50916ce250902034, 0x50900df4507d3009, 0x507687a65075e8e5, 0x5066fde25066d35e, 0x5060dbb25054d73f, 0x505349a950514bb7, 0x5050f72a50410cc3, 0x502e111750234710, 0x5020714f501f7050, 0x5011805050012d01, 0x4ffeb5c64ffbe6fe, 0x4ff54d864ff3331e, 0x4fd8ba6f4fd6762d, 0x4fd4bdab4fd138bb, 0x4fcc10464fc35180, 0x4fc0c8e54fba044e, 0x4fb47a024fb16682, 0x4fb0af984facc446, 0x4fa90f124f9694de, 0x4f9553954f905286, 0x4f8f6af34f8d3120, 0x4f8bcac64f82d5c0, 0x4f7e7ec24f7a2064, 0x4f78a2144f6ef6e7, 0x4f6bb2fb4f654197, 0x4f64ff434f5f97ce, 0x4f466dd24f3c4344, 0x4f3017614f27a1c7, 0x4f2788da4f1e99d3, 0x4f0c340a4ef953b4], fw [0x5287dbbf5283f1f5, 0x527ba941527a9216, 0x5274588b52725a99, 0x526714415264ab30, 0x5249d2465248333d, 0x524715c65241e207, 0x523de8fb523cd375, 0x523b2a7d5238e2cc, 0x523412af522a0b93, 0x522303bf5217a7ba, 0x51f9605f51f8bd4d, 0x51f85f9951f4db45, 0x51ee7be751e9fd79, 0x51d24fd351ce4ec8, 0x51c82a5951c2937b, 0x51c1c45551bc7304, 0x51b3b35f51ae26cc, 0x51adef9d51ac28da, 0x51a481e951a0685d, 0x519fb855519f7792, 0x51997d4251812655, 0x517dc64a51768612, 0x51642fd8515dd5a8, 0x514689b65145e568, 0x514599e05140f7a5, 0x51205dfc511b884d, 0x511560ce510ccae1, 0x510c9baa51089494, 0x51082bd35107700d, 0x510529be50fd565f, 0x50fba71c50ebdbfd, 0x50e982e750e8cbf9], fw [0x5471af845470cfa8, 0x5470c453546e06da, 0x5468d9b55460f62e, 0x5453c575545370a9, 0x54412f1e5440613e, 0x543f9b67543d596a, 0x5436e2a954335b43, 0x54226ee154174812, 0x54160a955415f2b9, 0x540c9013540767e9, 0x5406e34a5403be5d, 0x53f1b34653f070bb, 0x53e11b3153c56a3b, 0x53bff9ee53b96790, 0x53b88637539889cc, 0x5397291853900077, 0x5384e993537d0365, 0x536c4d72536ab668, 0x5363e0a7535ea18c, 0x535c5c555356949a, 0x53503885534627c3, 0x533891c85332c591, 0x5323b37a53201fc3, 0x531d0732531848d4, 0x530871515304d55a, 0x5303103752f9bd69, 0x52f5b0dd52f52236, 0x52e02d0252d8a03e, 0x52cd2ed252c91418, 0x52c3683452a8a95f, 0x529c118f528c9ab9, 0x528ac01f5288b0b4], fw [0x56404a54563d80d7, 0x563cf9f85635d846, 0x5635cf81562570de, 0x5616a4ed56116224, 0x56101c8f5600085a, 0x55f1122355e4bc95, 0x55e2b80d55d422f2, 0x55ccf9a255c544a4, 0x55c3afc655c0e2fa, 0x55bb1a3455b742e9, 0x55b3f16355b048b9, 0x55a93c6855960754, 0x55958ee45594efbf, 0x558b1b5255874558, 0x5585c4ed557f9738, 0x557c6ec255738adc, 0x556318c45559555a, 0x5559230b55516d2b, 0x554e2faa5541f69f, 0x552f2efd552cc602, 0x55254a2a55235d10, 0x5520ba67551a5825, 0x55193c4d55191a4d, 0x55173e5b550bff6e, 0x54eae4e354e8e2a3, 0x54e5b5d054e10fcd, 0x54cddab054cc0cfc, 0x54a9c07554a947d5, 0x54a1eccd549c0f20, 0x549a0b9954937fe3, 0x54927a64547ce6c7, 0x547622c454750770], fw [0x5811b7d658044ed7, 0x580090c157fee6da, 0x57f8de6e57f61fd1, 0x57f0373857e3b076, 0x57e1599357ddab45, 0x57c42bfc57bedd7e, 0x57bd5c8257baa6d0, 0x57b8087057b78bf3, 0x57b22082578cd550, 0x5785ca9557822033, 0x5776d9b7576ddce4, 0x575a50e75754d3c4, 0x5752edee5742e6e9, 0x5735b9505730691c, 0x572678dc57221bef, 0x571ece68571a731d, 0x57157ea1570f2332, 0x570be289570706d7, 0x56ff6c2456ff4df3, 0x56fd238656fc6164, 0x56f7b74f56f3ba71, 0x56ee276356e1e71d, 0x56e0aa7756d49e0e, 0x56c54e8656c2c211, 0x56bd7ffe56a806b4, 0x569b6966568b864c, 0x56868ac15685755a, 0x56772d71566afec2, 0x566a78bc5659f410, 0x5657d9a75657c7b2, 0x5653c989564e414d, 0x564d818556414886], fw [0x59f4f2dd59eac487, 0x59dccf6559db7272, 0x59bc934a59ba40a3, 0x59b6672859ab6967, 0x59aac6eb599e6a0e, 0x5992f9fe598880b4, 0x5984f8ef5979fc0e, 0x5969900459667259, 0x5964746759642915, 0x595fe3c85959aa85, 0x594eaac8594c2a6a, 0x593b204d5937273b, 0x592f1366592be3c9, 0x59298b0e59239b72, 0x59205aea591c41ff, 0x590c6b8658f666c2, 0x58f6026458f493a8, 0x58f258af58f1b9a6, 0x58eaacb958cc0f66, 0x58cb3b3658c57ed6, 0x58bde3a458b35afc, 0x58b2a2b358a66c3b, 0x589b14205888ec77, 0x587ced6b5878007d, 0x5877fb2f58732416, 0x586b4477585e48de, 0x585daee858598eab, 0x5857c0805855eedb, 0x58535c435852e256, 0x584c8cef583b31b1, 0x583b0c9258282748, 0x58149d9358129fa1], fw [0x5b45e5c45b453ffd, 0x5b41b19e5b3de05d, 0x5b2f9ff45b2cbb94, 0x5b26c39b5b21fef3, 0x5b2012895b1d9566, 0x5b1a85205b18b82f, 0x5b0392b35afed529, 0x5af680235af3ae5a, 0x5aee102c5ae8f65b, 0x5ae6a6b95ae024a5, 0x5add14de5ad942c0, 0x5accd7035acb6abd, 0x5ac6b4fb5ab74654, 0x5ab2a6595aaed991, 0x5aae125b5aa35e71, 0x5aa2bbef5a9430e0, 0x5a93d6e45a920905, 0x5a8d04005a869389, 0x5a83cce95a82b083, 0x5a797a4b5a777c59, 0x5a6c294e5a55c153, 0x5a471cb05a43efdd, 0x5a438e3b5a32fae2, 0x5a307c635a3021e7, 0x5a2948c15a20c93f, 0x5a1eaf325a181ddf, 0x5a14e83a5a125661, 0x5a1187145a0dbe82, 0x5a0d74f05a0d5bdf, 0x5a06816f5a00dda0, 0x59ffac6159faaf39, 0x59f8415059f7b16a], fw [0x5cdbb5d15cd76315, 0x5cd265015cd0670f, 0x5ccd786b5ccbe38d, 0x5cc11b565cb66357, 0x5cb53e8d5cb36889, 0x5cad91a15ca724fa, 0x5c9b80875c98bf66, 0x5c8923ee5c7e51db, 0x5c765ff05c71e098, 0x5c6ddf295c5b983f, 0x5c5274ad5c51720f, 0x5c4ff1245c4c6170, 0x5c4ae79a5c428336, 0x5c3d09785c251a40, 0x5c2486175c24482c, 0x5c16a0be5c15b6d7, 0x5c1489ac5c13cf3c, 0x5c0bcf735c0b9545, 0x5c0067de5bf9645c, 0x5bf6b5bd5bedcfa8, 0x5beb2c015be60dff, 0x5bd8a2fb5bd73470, 0x5bd5677e5bd4dc3c, 0x5bbec7d65bba233b, 0x5ba7d9c15ba362da, 0x5b95bea75b8d341d, 0x5b8c5f0d5b8a85b0, 0x5b8a00465b85d01a, 0x5b7dc3215b787568, 0x5b6e58f85b6d7dbb, 0x5b5cc9fb5b572a19, 0x5b567d875b4c83ff], fw [0x5e879f765e7e94f7, 0x5e736f805e6d1e1c, 0x5e6ce0d75e6cd638, 0x5e6c2a085e63b8c7, 0x5e5693b25e3a92bf, 0x5e333f785e2c252d, 0x5e24be125e15a548, 0x5e14be945e05f3bd, 0x5dfb8b8f5df09721, 0x5dee42805deb19af, 0x5dd902415dd385f8, 0x5dd3645e5dd0964c, 0x5dcc4b3d5dc200ae, 0x5dc136445db656c6, 0x5db11c635da97ce3, 0x5da7ff465da399f5, 0x5d99185c5d917cac, 0x5d9102635d90cd6c, 0x5d8967f85d85844e, 0x5d83f57e5d71e7a0, 0x5d6cb4eb5d6947db, 0x5d678fff5d6749e9, 0x5d57f8b65d45e264, 0x5d3fee8e5d3eeb6e, 0x5d3cf8095d395537, 0x5d3135615d2fa985, 0x5d2703535d1ef69f, 0x5d1cb09c5d1a241e, 0x5d0b97f85cfd0cf0, 0x5cf980e85cf67d82, 0x5cecf7eb5ceb0262, 0x5ce5eeb65ce2b696], fw [0x5ff8a8475ff50fcd, 0x5ff4c9a65fefe131, 0x5feb3de65fe877fc, 0x5fe7dda55fd9209d, 0x5fc7e2915fc5f40a, 0x5fbff60e5fbc8790, 0x5fbae5315fb4a69f, 0x5fb458dc5fb25aea, 0x5fb0da1b5fa95886, 0x5fa70bb65fa63ca4, 0x5f9fd4c15f8a2017, 0x5f82121f5f7e7152, 0x5f77fba55f7477f4, 0x5f6b7b665f669a90, 0x5f64e8475f5b41f7, 0x5f4ce6895f4ba22a, 0x5f42bcfc5f3c0d06, 0x5f3adbfb5f37057e, 0x5f2d92a75f1b2c39, 0x5f1a08f25f180b00, 0x5f15afb55f14bf39, 0x5f1462565ef59b31, 0x5eea1d985ee332fc, 0x5edf441b5edd7085, 0x5ed8460c5ec26322, 0x5ec1bc875ebd3bf4, 0x5eb876a75eb55c74, 0x5eb44aa95eac14c7, 0x5ea425e95ea33b07, 0x5e9b9a7a5e9ae567, 0x5e9a189e5e995089, 0x5e970cc65e8f2af7], fw [0x61afabef61a7ee74, 0x61a2e5e8619b9f1d, 0x618bf999617f0243, 0x6174fc45616df66e, 0x616db9af616d8a56, 0x61685217615ea1eb, 0x6154efca615474f4, 0x614361f16139f731, 0x61345df16132bccb, 0x612a1f8461250b70, 0x612427ca61228701, 0x61221dc7611a1eb8, 0x611517bb611048b6, 0x610817bf610119f1, 0x61001a9860fdba31, 0x60f4e0ef60f48427, 0x60e9c8a360d9e45a, 0x60d101e960ca679d, 0x60c5e9cc60c53b05, 0x60c49dc560bd415a, 0x60b935ad60b4da56, 0x60b280f960a28c62, 0x609bdbbc609b997e, 0x608d723e6083062c, 0x6074af80607044e5, 0x605d4939605c64ff, 0x6054175e6049b7ba, 0x6044e0c660417bff, 0x602bf377602b1110, 0x6019d7c76013ef2e, 0x600dc7f86008c1d6, 0x5ffbe9495ff8d44e], fw [0x6369017763610275, 0x635ec811635a0b4a, 0x6358acd56353b966, 0x6353568f634896e0, 0x6345b6e963454060, 0x63372ef46336fe5d, 0x632aeb56630603f8, 0x6304e54b62f091e4, 0x62eab0b662ea3053, 0x62e3373d62d3428f, 0x62d31c0562c92f36, 0x62c1f12362bf9fde, 0x62be183162b7e8d6, 0x62afc79762a48c36, 0x62a41c71629a75e2, 0x62968983628bc836, 0x6286a2a962836e2e, 0x6270e70662701164, 0x62674d4f625f58f4, 0x625b46fd625634b2, 0x62545b5062497084, 0x62493c6f623e64ed, 0x6231934b622a7c32, 0x622577d9622331cf, 0x62163f6262149d64, 0x621343c8620ca97c, 0x620a0c1662083d8b, 0x61f87e0c61f0fc77, 0x61e2349b61e129ea, 0x61e0da7b61d3f8c7, 0x61d1c40861c61543, 0x61bd297e61b31175], fw [0x652743dc6512ad61, 0x650f1428650922d8, 0x650743cf64f3c8f4, 0x64f2e91864e2c20d, 0x64dcab5f64dc9893, 0x64dc58e464d3a64f, 0x64d3530764d0b31a, 0x64caa8c864bbd394, 0x64b4497064b01095, 0x64af1c4064ad42fe, 0x64ad15f264a77ec4, 0x64a5b11e64a109f0, 0x649c4d296494bdbf, 0x648ad8bf647ed9c7, 0x646d09ea64646b25, 0x6463f67f6453e3ab, 0x6453515e644fe17c, 0x644b71de644857a5, 0x644463f6642f7154, 0x6429891d642237ee, 0x641bdc916415eedc, 0x6415e7eb6414ce43, 0x641302f664103ec6, 0x63ff004763f91f74, 0x63f7d64c63f7c410, 0x63f78a9663e5e3ab, 0x63e3ac5e63d2e3ca, 0x63c9e37c63c45864, 0x63b81c1963b55da0, 0x63a654e3639e0f67, 0x638c559d637b982d, 0x636df9336369c1b8], fw [0x67243c846723fcd5, 0x6716e9656715ab94, 0x670c086966fd6366, 0x66f5777d66e5281e, 0x66db244966cbc956, 0x66c1b91466b84ce4, 0x669815c466961582, 0x668fa9f066821d85, 0x667dfe3166771545, 0x667351c8667325d9, 0x666d735d666c0775, 0x66631c93665f36f7, 0x6652f1b6664b64b7, 0x6642f6506640e8ff, 0x663f6801663d6a0f, 0x663725f066360ad3, 0x662331c1660e4fdb, 0x65f5d3fb65e611fc, 0x65d97cc965cb445f, 0x65beb27e65a8a666, 0x65a050c6659b5d57, 0x6598e26a6596258a, 0x6595933d6590bd6a, 0x658c49b5658c1662, 0x658a2d8465858915, 0x658356ab6580f5d6, 0x65762abb65733bbe, 0x656b913f656ae849, 0x655e1e70654c04cf, 0x654b932665452691, 0x65440188653a05ef, 0x6536dd7b652f7d0e], fw [0x688c076d687f4c30, 0x687c258a686d6fb0, 0x686ad5b2686a44b4, 0x6861cae468617cbe, 0x685cde366859b634, 0x685742976855adb9, 0x684b7ee0684aeeb4, 0x68315612682579a7, 0x68202b306815a25b, 0x68143c1968143028, 0x680dfed3680b7a65, 0x6805153b67feed49, 0x67fab9b167f680cf, 0x67f02a5f67edc267, 0x67e4dcb667e1c75f, 0x67de730b67da6f3b, 0x67d8260367d2f4c8, 0x67cd595867cb176c, 0x67c9d76267ba36cc, 0x67b6875f67b637f5, 0x67b593a767a25014, 0x67a0c06567953395, 0x67901f0567867d20, 0x6784b1a367832ade, 0x6781a9e0677fabee, 0x677af686677af265, 0x677902756778587a, 0x676bbe4567672275, 0x6759963367586f29, 0x6756b81967403aea, 0x673fc53c6737e6c2, 0x6729854467244f50], fw [0x6a1b24826a0f4bf5, 0x6a04e1e069fec30e, 0x69f5adf469f1c6ee, 0x69efc8fc69e91878, 0x69e712bc69d99190, 0x69d8090a69d03904, 0x69cc5a4569c29a77, 0x69c2308c69befe8d, 0x69b36d7e69afb18f, 0x69aaed3569a4a1f4, 0x69a3be9d69974415, 0x698fc7c3698202e1, 0x6976bc21696b9805, 0x696ae7c16967bb86, 0x6966d76369668538, 0x695ec322695e2794, 0x695d3a546958275a, 0x6952e1f86941e66b, 0x6934a7306933d861, 0x6931e4bb692c0473, 0x69294c8469229271, 0x691acb35690da7e6, 0x68e4522d68e12538, 0x68d83e8a68d74de1, 0x68c3937f68c17b2a, 0x68c17a2468b6e6e2, 0x68b5174e68b44cbd, 0x68b36c1568b2951a, 0x68b1153a68b0eb58, 0x68af850f68ad871d, 0x68a6d69968a4d0dd, 0x689d61a368919a02], fw [0x6bbe60126bbc02e2, 0x6baea2d86badd146, 0x6b9a47916b98499f, 0x6b9736426b8a2420, 0x6b89a9466b8768b3, 0x6b83024f6b80f7c1, 0x6b75d6c16b75408b, 0x6b73dee36b6e63ce, 0x6b5d66616b5c2b93, 0x6b54a76c6b3ee4c1, 0x6b37b6d66b2ca855, 0x6b15a4736b0fc74d, 0x6b0f84f96b0e65d4, 0x6b0873906b0275eb, 0x6b0264e36afe8ad3, 0x6afbf0ae6af8ff6d, 0x6af8dd766af88f49, 0x6af842d96aea116c, 0x6aea0f036ae83831, 0x6ae505946ae3c322, 0x6ae307a26adb668f, 0x6ad514af6ad1ca91, 0x6ac87c876ac1c626, 0x6ac119196ab52e1e, 0x6ab1e8a56aa91942, 0x6aa5ab866aa3d993, 0x6aa3d96a6a9da9a9, 0x6a95d2e96a811379, 0x6a77f8626a72727d, 0x6a5e30746a5c6531, 0x6a590bba6a57aacc, 0x6a4cb92c6a411f8d], fw [0x6da75b836da70ea1, 0x6d908f9d6d8c599a, 0x6d87f88d6d85cd45, 0x6d7cd5896d6cd546, 0x6d68fa846d67b97e, 0x6d634f486d571642, 0x6d4e64bd6d4a19dc, 0x6d3cb1116d2f57fe, 0x6d25e1cc6d23b99c, 0x6d1f28b86d1d7d8c, 0x6d1bce496d19d057, 0x6ceccc1d6ceb7d5b, 0x6ce17e6f6cdea002, 0x6cd93d796cce0575, 0x6ccc65ff6ccb36ba, 0x6cc9a5a36cc5afd5, 0x6cc531d26cbea187, 0x6cbe34d96cb7826a, 0x6cb5bb956cb4c545, 0x6cb2afe96cae2c87, 0x6ca197546c9c92c5, 0x6c9be4e16c973848, 0x6c8dfe776c851ec9, 0x6c821b2a6c77c39f, 0x6c599afe6c56267e, 0x6c5382726c3e328d, 0x6c3a84b86c2b8783, 0x6c13e7ab6c0304a0, 0x6bfd8caa6bfa6f32, 0x6bf64fd16befe0c4, 0x6beb7e586bde52b2, 0x6bc7fdea6bbf6bdb], fw [0x6f4a645b6f421bf4, 0x6f23fc896f137e16, 0x6f12a8c06f092742, 0x6f01dfef6efcc4fa, 0x6efca8bf6ef5d078, 0x6eea7bac6eea651b, 0x6ee93b456ee73d53, 0x6ee51a926edf8085, 0x6ed3704a6ece7970, 0x6ecdf71d6ec78ce8, 0x6ec70eb96ec32af8, 0x6ebdb72f6ebbc5b9, 0x6eba0f166ead9a17, 0x6ea881346e9b8e54, 0x6e89c1da6e80770d, 0x6e7b70636e7a4448, 0x6e7199dd6e6dedea, 0x6e6be1f36e5e1028, 0x6e5c5c496e5c1236, 0x6e5850046e56b280, 0x6e5568bd6e5479e1, 0x6e5322ca6e455eee, 0x6e45309b6e422f05, 0x6e409a276e3f9915, 0x6e3b055f6e326175, 0x6e12ed9e6e10cf27, 0x6e1047546e041f90, 0x6e03cf906e02fddf, 0x6df575376df06e66, 0x6de1eb826ddfed90, 0x6dc89bb26dc7c446, 0x6dc0f0246da882db], fw [0x70f7523870f0562e, 0x70eef8b970e26d15, 0x70d5010470d30f1d, 0x70cf4ceb70cde5e2, 0x70cde2c670cc3dad, 0x70b7d21770b407ba, 0x709f6fa5709f00bf, 0x709c1dd27099227e, 0x7098903670950a34, 0x709097f4708db238, 0x707cc80c70746650, 0x7071787b706d905c, 0x70686b487046723e, 0x70453021704421ce, 0x7041ffaa703d001a, 0x703c1aaa7039a09c, 0x7038b8c07038b23a, 0x703812577034b69b, 0x7022d5b9701f8d26, 0x7016871c70140975, 0x7011ac2570108baf, 0x7009cec77003e593, 0x6ffe8abf6ffd697a, 0x6ffcf7ef6fea0e2e, 0x6fd138136fceacfe, 0x6fccf4976fc2ea6e, 0x6fb6c9e86fb5dbad, 0x6faaf3396fa6efdb, 0x6f9dd3f96f9608ae, 0x6f949a846f71c5db, 0x6f684dd76f630bed, 0x6f5d0b2a6f4e0d92], fw [0x72c1162a72c00457, 0x72b5504f72b24668, 0x72afc06d72af6fb7, 0x72ac9eca72908e07, 0x728cd4127282e786, 0x7280a8bd727b56bd, 0x726c6dbb725eda7e, 0x725b541372583043, 0x724b50c9723b9570, 0x7228e505721cdb94, 0x720b650d72070d98, 0x7200ea9471ff8c03, 0x71facf3c71f8c703, 0x71eacc1c71e906b7, 0x71e0553771e05394, 0x71df3d4771ddfaf1, 0x71d543be71c7faa2, 0x71bd139a71b02f72, 0x71acc51071ab011d, 0x7199b22371919466, 0x718eec7c718e6793, 0x7187c2f2718436e4, 0x71823c4d717eef6b, 0x717af4197173a308, 0x7172ecc5716b40f5, 0x716659f9716625c8, 0x715e7719715d79c1, 0x715bc6b7715968f9, 0x7157e7da714f2a22, 0x71458a6b71345c70, 0x71330b3c710ddfe4, 0x7100dede70ffe6fb], fw [0x74654f52746208b6, 0x74614c507460e2b7, 0x745a011174504231, 0x744932127437ffb9, 0x742acb057427e224, 0x74247604742280e5, 0x7422781274164880, 0x7410dc6a741056ff, 0x740ef21e7409026c, 0x7403a74574024636, 0x73f8890f73f1b196, 0x73ead99d73ea7a46, 0x73e8695173e6cd7c, 0x73e4c57a73ccc939, 0x73c9e03e73c63689, 0x73c38d2673be651e, 0x73b8391873b37153, 0x73aa6bbd73a8ba12, 0x73a36aa873a2b0ba, 0x7396d926738a1802, 0x738830fb73786e19, 0x7370a0e1736ea2ef, 0x73695c227368ca36, 0x73662bc1735f0162, 0x735c3d2073555c48, 0x7342134073403183, 0x7339a2427338e490, 0x732c2288732b98d0, 0x73276b53731f0a71, 0x7313e19e7311e3ac, 0x7300783872cca1a5, 0x72ca04d172c1bb9b], fw [0x75bd4ef675bc6938, 0x75b30ce375b1baca, 0x75b1001375aabbd9, 0x759d40e675978ebc, 0x7593a91975928418, 0x758f13277589b731, 0x7587b93f7587216d, 0x75810fc67577d8b9, 0x756a8faa756308ec, 0x75610afa75531e49, 0x754ea6fd7548483b, 0x7539b42e752ed215, 0x7529fe9e751415ba, 0x7513b088750b62a5, 0x7508ba1b7504ed61, 0x7500e10674fb9419, 0x74f9f34474f442bb, 0x74ecad9c74e5a603, 0x74e2128e74e1acf1, 0x74df648d74ddf3c2, 0x74dd7cac74dd645e, 0x74d42ab274ce2128, 0x74ccfef674c17dca, 0x74bf255374ab0c15, 0x74aa296474a650e0, 0x74a501fa749f6444, 0x749acd007491de56, 0x74902cc4748e60e5, 0x748d69537485edd1, 0x7484a5e3747a5db2, 0x74743329747088f6, 0x746cddbf746b6f7d], fw [0x7770ecb0776fc8d7, 0x776cddb577645771, 0x7762b7487760b5e9, 0x775ccba577556390, 0x774edb32774860f6, 0x77421ff1773879b1, 0x77364764773055d0, 0x771e704b7715b537, 0x7714a2e777111ce3, 0x770921bb770240b0, 0x7701afcf7700b053, 0x76ff90d576fcf60e, 0x76f6018c76eefb33, 0x76ecf1f776e96c59, 0x76e270f176e15ac2, 0x76d4c5f776ced2c6, 0x76c3f6a976b035fc, 0x76aea6a576acd189, 0x769c18167679fd13, 0x76726ef6766a8a32, 0x765d99c076576975, 0x76532a4876460743, 0x7639fd4c7632bc4e, 0x76327d8e76307f9c, 0x762daab276269f1b, 0x760c9953760a87aa, 0x7607e66776023adb, 0x75f6612675eed201, 0x75ec6b4375de3ab3, 0x75dd5e4775db0219, 0x75d4203575c90cad, 0x75c82fb075c5a9aa], fw [0x7942f5c2793e6572, 0x7934c7b5792d83a0, 0x791d98c6791ada1e, 0x791673257910f2a8, 0x790e052b790b9a9a, 0x79027e6c7900eac7, 0x78fe980278fe1cbe, 0x78fd9c2178f6c713, 0x78f236ee78ed90e7, 0x78de89df78d6cd54, 0x78d6a82678d565ba, 0x78ce81fe78c66d7b, 0x78c2488f78bd3b6f, 0x78bba38f78ba5ef3, 0x78b679fd78ace403, 0x78a919a1789f6780, 0x7898217d788920ca, 0x788461d07876c7db, 0x7876a10378658ca9, 0x785eb245785d8d0b, 0x7855391f784c65aa, 0x7847523d7843451c, 0x7842c041783e6818, 0x7832b209782b43d0, 0x78239ca17820a5c0, 0x7809d2e477f73e7b, 0x77de59f577cad4d9, 0x77caa7c877c92d0f, 0x77be369277bcce58, 0x77b11dcc77aaacdd, 0x77a8aeeb77a52c69, 0x778f587c777588c6], fw [0x7b13c46c7afb1a02, 0x7af475007aed42b2, 0x7ae568b47adfc56e, 0x7ad131087ac82fd0, 0x7ac60fe37ac56f3a, 0x7ac1e8227ac13325, 0x7abe44f47abbbb6a, 0x7ab313787ab211cb, 0x7aa646867aa29cd1, 0x7a958c977a8b7aef, 0x7a89108b7a82dac6, 0x7a81b4047a77a431, 0x7a6e7fd97a60fd1a, 0x7a4cf5247a40d9e1, 0x7a38a3687a30af90, 0x7a2c0f917a2ae812, 0x7a1ade887a16047d, 0x7a14b0187a1278ca, 0x7a102d3d79ee9427, 0x79df9cc379b23321, 0x79afda2a79a5f443, 0x79a5beb379a27f12, 0x799cb4a0799c10f2, 0x799536037993b425, 0x79921f47798ef4c6, 0x798c7a4679890512, 0x79801da2797a26c4, 0x7974f3e8797094fd, 0x796bbbfa7969cd19, 0x79673c79795f151a, 0x795bd8cb79564364, 0x795293e179439580], fw [0x7c9a1c1a7c97eafb, 0x7c920f6a7c8fd2da, 0x7c8e21127c83d602, 0x7c7fbd417c745d81, 0x7c73b3827c6d6134, 0x7c6d606a7c688838, 0x7c5b301b7c598bde, 0x7c5436397c4d7809, 0x7c47a6667c46f5f2, 0x7c3d0a977c3a980d, 0x7c2f84917c272315, 0x7c1854a57c12ed76, 0x7c0b0b967c061064, 0x7bff313d7bf0597b, 0x7bed98347bea8ef8, 0x7be5ebdc7be21d14, 0x7be142a67bdd0968, 0x7bd0a9037bd02540, 0x7bc97fb37bc781c1, 0x7bc22f137bc1cab5, 0x7bbb30277bb9e64f, 0x7bb9e2f47bb35feb, 0x7b9a31ed7b990c42, 0x7b92cf5b7b923114, 0x7b90f65b7b83cb69, 0x7b7d06437b796a69, 0x7b7527917b595ce4, 0x7b56720e7b55a91c, 0x7b42024c7b3f3c77, 0x7b35ad3b7b2fb80a, 0x7b2f8a587b294c13, 0x7b2344387b15c25e], fw [0x7e5324707e4df63a, 0x7e4c8d3c7e3dd548, 0x7e3cc3ec7e394a51, 0x7e38c2907e3426ac, 0x7e33b1047e2c0142, 0x7e24ad597e189900, 0x7e1462ee7e11d305, 0x7e1123a47e0f25b2, 0x7dedc7447ddccdc9, 0x7dd9d5057dd501e8, 0x7dc565ed7dbdc97e, 0x7dbb638f7db8f763, 0x7db745157db72f32, 0x7daea6937d9fa6a7, 0x7d9e15ff7d913350, 0x7d8937d17d874ff0, 0x7d7fed4b7d778072, 0x7d775bfb7d6bad09, 0x7d6344ba7d601918, 0x7d59c2dc7d367f4f, 0x7d3249287d2f7497, 0x7d2cef2d7d27b3d0, 0x7d10623e7d0f2296, 0x7d0eff1d7d0d132b, 0x7d0305637cfbd404, 0x7cf680627cdee688, 0x7cdd30887cd65f22, 0x7cd4a53a7cd472f3, 0x7cc11b027cc0c830, 0x7cbf48227cbaafae, 0x7caeeffa7ca8bd81, 0x7ca8a10b7c9b289c], fw [0x8039e7f480355e75, 0x802f7125802f2aca, 0x8029d77d8025439f, 0x802471ba801cc532, 0x801b35438014a3f0, 0x8003078080015e98, 0x7fffc9ba7ff76556, 0x7ff7354a7ff63b14, 0x7fe74a987fde29ad, 0x7fd729897fcc44d6, 0x7fc32cde7fb4e1cf, 0x7fb4a0c07faef41e, 0x7fa99bab7fa09c7a, 0x7f9be62f7f911748, 0x7f8f19567f8a499e, 0x7f7e4be27f7bcdc8, 0x7f73e0897f6e674a, 0x7f6cc1797f667f71, 0x7f63ccd77f50ab80, 0x7f4be3197f2f546c, 0x7f2938617f222bc2, 0x7f1d4af07f1c16e4, 0x7f150a2f7f1179af, 0x7f015a837efd507d, 0x7ef3528a7eefc2f9, 0x7ee18bd67ed18d96, 0x7ed0725f7ec8d295, 0x7ec38d1b7ebca711, 0x7eab738e7ea12fcf, 0x7e94b6097e857288, 0x7e6ec7067e63f849, 0x7e5db5427e553e46], fw [0x81ea55b981e158d7, 0x81e14b0581e09089, 0x81d1ed8f81d0db48, 0x81ce43da81cb9a77, 0x81c325ff81a45fd2, 0x819bdb11819931ae, 0x818a6b6c817edfbf, 0x8170dc52816a03cc, 0x81644a71815525e7, 0x81493ac48143d50f, 0x814273928140ab40, 0x81405721814018f3, 0x8138d79e812a5265, 0x812941a581206920, 0x81153e40810d15d8, 0x810ca8428108a426, 0x80ef991180ef98be, 0x80ee873e80ee0057, 0x80edc3a180e55607, 0x80dbe57380db571b, 0x80da225e80d2bbb8, 0x80c8deba80c54ae2, 0x80c5167780c07a18, 0x80bd2ff580b528a5, 0x80af2c6a80a7b20a, 0x809f16f8809d9087, 0x809c1e50808e9969, 0x808c5e218080e420, 0x80719c4b806d0a27, 0x806663108051c7b4, 0x804f35bc804b8fa6, 0x8046d2df8043a2c1], fw [0x834f9dad834b461b, 0x8349c77c8346fc2e, 0x83441d7e8340c787, 0x833fb94b833fb4e5, 0x8332a248832fcc9f, 0x832c2f96832a31a4, 0x83261e9c83238964, 0x830cba68830c2f7c, 0x83081e0982f51369, 0x82eee5ff82e771de, 0x82e589fd82df5b3e, 0x82db978582da82d4, 0x82d345af82c9fe7c, 0x82c82d2482bff621, 0x82af36cb82ae1d5d, 0x82ac8b8882ac7852, 0x82a8fec1829b60a6, 0x8299fa86828f659e, 0x828edd4482897007, 0x828616ee8285a9ff, 0x826d5ca3826b2a9c, 0x826a3e94825c3340, 0x825c066582581d27, 0x825486ee824fc787, 0x8249028982476dab, 0x8240f0c7823f0947, 0x823c5b128230c91d, 0x822e3ad8822bd579, 0x822355da82110fbd, 0x8207585681fbfffd, 0x81f790e881f6980f, 0x81f5ea6d81f4c305], fw [0x854d9d568539bc8b, 0x8531bb62852e6b9f, 0x852b3f1285297466, 0x8524ff47851ae9a0, 0x851a3b908518b2e5, 0x851734788512413c, 0x8508678a84f1fda7, 0x84df01a484ce600f, 0x84c83bda84bd556f, 0x84b4deda84b1e285, 0x84b0d0ba84adc6fe, 0x84a2ee3c849fc118, 0x84976b78848e3095, 0x848e24d68485e409, 0x84824e24847ca3c7, 0x8479f8848474941f, 0x8470762384692b72, 0x845f531f845e12e8, 0x84507b9e844efc47, 0x84415507843d6602, 0x843ac99f842eac6c, 0x8428ab3e8420b3ee, 0x84140f9b8403f1f7, 0x8402255884020d72, 0x83fc43a383f98ea7, 0x83e1affe83ce193d, 0x83c8741583b9c9f8, 0x83b9c81b83b2c56a, 0x839cbfc58393dfd2, 0x838b236e838acc17, 0x8380eeb583807b8f, 0x8367e20b835b2b9a], fw [0x870d591786f76293, 0x86f56aef86f10a38, 0x86e7a88c86e74511, 0x86dd19cc86d5d486, 0x86cd87fa86c1255a, 0x86aba94486a774d1, 0x86a5dff3869a1884, 0x86981f8f8696219d, 0x8692c3bc8686acbe, 0x8685668a8681ad9e, 0x867ce42386750c08, 0x86539ef88650b0e5, 0x864dd2cb864a7e47, 0x861b6a02861b1787, 0x86186ed386186adc, 0x860ec20385f8f8b6, 0x85f815d485f40c46, 0x85f0d6ed85e463b6, 0x85d9b6c585ce72d6, 0x85caf4f785c825e8, 0x85b76b4285b659a9, 0x85b56d5085b42d20, 0x85ab6d5185a8f23c, 0x85a033aa859e7a44, 0x859c4ca4859a4eb2, 0x8593a09785939e2e, 0x85919872858758d6, 0x858326e985803266, 0x857c214685761694, 0x85653077855e7ff3, 0x855da537855b46dd, 0x855a3745854e4453], fw [0x8943d3de89431782, 0x8925110a892122fd, 0x891b3eb289187c9a, 0x89123f3488fc8251, 0x88f976f788e736c7, 0x88c9518f88c0733d, 0x88be773488bc7d9e, 0x88bc25ef88a9d88e, 0x88a82d2a88a63e6d, 0x88a4af1488a00ff6, 0x8894b518888add1c, 0x88884e478876ebb5, 0x88620820885d9fea, 0x885885f7884f1efc, 0x88194d45880fc9d9, 0x87e8b84387e7aa14, 0x87e534c787d28702, 0x87ce689387cc96c7, 0x87b72c0787b4866f, 0x87b3206a87ae0194, 0x87ac320087a9e02c, 0x87a0c0cc879d7ce8, 0x879d435487974124, 0x8795fdee8793fffc, 0x8790e9f4878e1392, 0x878cc026878a58b7, 0x878418528780b42d, 0x877666e2876ea879, 0x8758e596874e5d49, 0x873b3a958733e9df, 0x8731ebed8726a595, 0x8720addb871de397], fw [0x8af4a75c8aede25e, 0x8ae7b3e78ae4c4ed, 0x8aded9fd8ade8ba0, 0x8ad077ae8acc9fee, 0x8ac1a7b48abf189c, 0x8abdb7498ab31d94, 0x8ab0a3778aae17db, 0x8aabf5ee8aab1d75, 0x8a9162438a8c8af6, 0x8a798d258a756e85, 0x8a61cc7c8a60f136, 0x8a5481138a4db2ad, 0x8a45bb538a40ea07, 0x8a3a03398a2d80d8, 0x8a2d7d188a260f2e, 0x8a258fe08a239f0f, 0x8a227efa89ffc805, 0x89ff8b0d89fba0a9, 0x89f7168089f66d0e, 0x89f5a58589f30b60, 0x89efb54089efa9fb, 0x89e90fff89dc2046, 0x89daddd489d74385, 0x89d179b189cb4c47, 0x89c6cd1c89bacd0a, 0x89b2776a899af41c, 0x8983c6418974a440, 0x896e61988967534a, 0x8967463e89658788, 0x895b92a58951854e, 0x894fdaa5894a4917, 0x89492c9389459f8a], fw [0x8ccb877c8cc01ebd, 0x8cb5d1dc8cb5a9d4, 0x8cb321318cac62db, 0x8cabf89c8ca9333e, 0x8c96d46f8c92bff1, 0x8c764fd18c740e76, 0x8c73f03b8c6f091b, 0x8c5e8d708c4608b6, 0x8c45e2998c41348e, 0x8c3eba718c349f5b, 0x8c340e938c32ebcd, 0x8c2443b48c1fb7d2, 0x8c1d4a958c19cc70, 0x8c17cd488c13284f, 0x8c12e8fb8c0c24b7, 0x8bf76af98bf38e76, 0x8be98c8f8be60a30, 0x8be2980d8bd74194, 0x8bd602da8bd404e8, 0x8bd352788bd0be9f, 0x8bcafe718bbfb3c2, 0x8ba576bd8b9ee6ad, 0x8b98b9438b978d51, 0x8b9316ce8b91ed08, 0x8b8fef168b8d437b, 0x8b8a322e8b84039c, 0x8b6fbef78b6ede51, 0x8b6cfc108b50fa67, 0x8b4c21c38b4b2b18, 0x8b4762948b414a03, 0x8b22cf848b198564, 0x8b0f33728b03c9e0], fw [0x8e6b7e0b8e6a103e, 0x8e675bc38e602ced, 0x8e5dfb628e53c8a8, 0x8e3900f78e3495c9, 0x8e2e801e8e2912b0, 0x8e25dc738e1e5cd0, 0x8e1cb1418e1af669, 0x8e18f8778e112659, 0x8e0968578dfc56d0, 0x8df925b78deb751d, 0x8dea48788de494ca, 0x8de055f78ddaecce, 0x8dd918738dd69b37, 0x8dc61a948dbe0ee2, 0x8dbc14808dbae30e, 0x8db14afa8db00d10, 0x8dac05048da4a174, 0x8d9758658d8bf48f, 0x8d7adbb18d77feae, 0x8d7242528d6d1baf, 0x8d62656b8d6083da, 0x8d552ada8d4c836f, 0x8d3c4b4d8d3949b7, 0x8d38c3b68d38bf6e, 0x8d3085c58d26bd03, 0x8d2579cf8d1eff16, 0x8d1e67638d1bd684, 0x8d1bb9838d198373, 0x8d1867648d055dce, 0x8cf54f368ce7b89c, 0x8cdecf7d8cd90634, 0x8cd42ee78cd230f5], fw [0x90a7c90390a59f53, 0x90a31d35909ce840, 0x908ff608907c4301, 0x90722d0e906a0777, 0x9060eadb905591cb, 0x905563fe9050c701, 0x905083ab904b627d, 0x903316cf9032518e, 0x902290bf90211fdc, 0x90160edb900bd206, 0x900482248ffc453c, 0x8ffafc8d8fe72235, 0x8fe01a6a8fdf1f4d, 0x8fdee0698fd39880, 0x8fd19a8e8fbcebb9, 0x8fb321a68fb04949, 0x8f9338848f90d00d, 0x8f8f4b308f76d7a8, 0x8f7438ba8f66052f, 0x8f635d748f5aada5, 0x8f5368388f52a5c4, 0x8f4ac0cd8f4a7998, 0x8f4677668f3fdaea, 0x8f26736e8f25d295, 0x8f17e1c28f151f7e, 0x8f10b1778ee62458, 0x8ecdb90e8ebdf3c2, 0x8eba408d8eb48431, 0x8eafbf5b8ea524bd, 0x8ea213728ea20deb, 0x8e8eecba8e888d7e, 0x8e84fb418e748a87], fw [0x923b9749923a8b69, 0x923178f492290bd8, 0x92280d9492260fa2, 0x92208a7c921d7020, 0x92115b3e920afc50, 0x920a32a99202fb3f, 0x91fe7cc291fdaffe, 0x91fc296f91f71125, 0x91f2d7fb91f21315, 0x91e8046991cbf793, 0x91c6de3d91c483fb, 0x91b9aa269199404d, 0x9196f0f99195fb29, 0x9192f4bd9192d968, 0x91917d4691846787, 0x9183eec4917ea5eb, 0x9172b566916de696, 0x916c5da0916bcc8a, 0x9160f32e9150b3d3, 0x914de5c19147c69c, 0x91416b0a91351c64, 0x91343ce791323ef5, 0x9126cc5891254ebb, 0x90ff2d9890fedc6d, 0x90fec1b190fda3ff, 0x90fd20ba90f6f350, 0x90e6977d90e211f6, 0x90e0216990e0048a, 0x90df663e90dac3ec, 0x90d7093490d37cc8, 0x90be4c3790bc3ae3, 0x90b1b42f90ac21f8], fw [0x93b80e3693b06f2f, 0x93a5a7d193a508ec, 0x93a2ba43939ed76e, 0x939c1cac93980853, 0x9397273c93921e1c, 0x93913ea3938f308e, 0x938d294e9388dfab, 0x93847e9e938280ac, 0x937cd60d937ccd48, 0x937c203d937a9a67, 0x93789ca2936b323e, 0x9364f67a9362cc5b, 0x9357fd699355834c, 0x934800299343b22e, 0x9335f1929326a7fb, 0x932267dd9321d13d, 0x932069eb931b90b6, 0x931b20b9931a4e8d, 0x930afe6f9300310e, 0x92f960e892f505e0, 0x92e9a76c92e8cadb, 0x92db6e1192d5369c, 0x92c4de6b92c194ed, 0x92b0287592aa168b, 0x92a0e9c4929a855a, 0x92986af292952d71, 0x9292f5b2927f4bad, 0x927ca1709279f57f, 0x92787d6692690e37, 0x9267909a92673638, 0x9264a04e9257573f, 0x9248d4ed9242a07e], fw [0x95634b2d956310b6, 0x954349b39542bab8, 0x95429780952fd639, 0x952cfb6495299840, 0x952811d29520fca8, 0x95202315951f799e, 0x951cda8d950dd829, 0x95048c5494fd9fa4, 0x94fba0cc94e88db5, 0x94e292eb94d9691b, 0x94d3a57694d38082, 0x94b5c0fe94b57ebb, 0x94a993dd94a81ac5, 0x949d0e7e94941c83, 0x948ef7839480d1e3, 0x947e3f519473bead, 0x94720ea9946fb962, 0x946af56f946993f8, 0x9468e9da9465fe02, 0x945ce48594545682, 0x944e049e944058b8, 0x943eb516942ee786, 0x942b0cba941fdc24, 0x941913ef940e1f3a, 0x940a9e8d940055a1, 0x9400510593ffd4cd, 0x93f83ccc93f00bda, 0x93ed945a93eadd1c, 0x93dec83a93da98ae, 0x93ce225793c492c4, 0x93be66fa93bcd21c, 0x93bcb7c793b88a24], fw [0x97638e88975b8631, 0x974bbb46974bb033, 0x973b419e9738bffe, 0x9731c24e972f914d, 0x972c6a3997252272, 0x9714dd2c9713e382, 0x970bc87096fd64ef, 0x96f8a87d96f5f6a6, 0x96e9f10396dc0cd7, 0x96d4c15496d092b0, 0x96b8df0096b282f3, 0x96b08dcb96a1c78f, 0x969fc99d969efab6, 0x9695a88f96938a1b, 0x9682ebb7967efb10, 0x9676c8fb9670ec61, 0x966f3d4396678015, 0x966523f5966235f4, 0x966010839654ece5, 0x964834c496412ba9, 0x96410b749635384b, 0x962f946396158afd, 0x96130d2d960e3236, 0x9604b37696003c6d, 0x95eb5f9795ead959, 0x95e40ca995d6f697, 0x95d51bad95c5a9c8, 0x95c5579795c34738, 0x95c2032595bbaf8c, 0x95a48dce959a5a0a, 0x956e4bec956dfaf7, 0x956b5302956989a8], fw [0x9978b504996ea6dc, 0x99636171995b8773, 0x994db60d992a3662, 0x992984599928a899, 0x991c65459916122d, 0x9905c59d9903294a, 0x98fcfe4998ec094c, 0x98e7a24398e3cdc3, 0x98def50698c86a59, 0x98b71bea98b6ab08, 0x98b0763998aec227, 0x98a60013989c391a, 0x9895eaea988e17da, 0x988aced79888af65, 0x9886b173987f0bc3, 0x98773854986dc162, 0x986c26099869cdd8, 0x9866b7a3985dae88, 0x984270b19837a75d, 0x9835f00698277fee, 0x981fcefa981e5965, 0x9812342597ff23d1, 0x97d906cc97d68577, 0x97d0170b97c2da5b, 0x97c1bd5997be783e, 0x97b179a597ab19bb, 0x979cb3279797b4d9, 0x97953b7997907192, 0x978e1a77978c5b09, 0x978aeda49789a21c, 0x9784087f97777a2a, 0x976e0b489767c706], fw [0x9b17df879b175626, 0x9b0e352e9b05f801, 0x9b043fd19b012a83, 0x9af81a2a9aea97bc, 0x9ae79a629ada79d3, 0x9ac7c3b59ac69c9a, 0x9abd14b19abbff65, 0x9abb2e829ab8e567, 0x9ab2dbeb9aa5a350, 0x9a9ce93b9a94747e, 0x9a8ccc529a7e5d22, 0x9a7a93419a76e3c3, 0x9a6a80729a6963d0, 0x9a62800e9a5ed659, 0x9a569d929a4cc3ce, 0x9a4c753e9a489b38, 0x9a48156b9a46c7c2, 0x9a45b8239a31e994, 0x9a3001b39a27cb80, 0x9a231ff79a131c12, 0x9a0cdd109a05110b, 0x99f9815899e28cd2, 0x99db80c599d0aa1e, 0x99cbac7099c7a993, 0x99c2696999b7d459, 0x99b1055199aff764, 0x99a7774399a32a22, 0x99a19938999d6138, 0x9994d21699935f37, 0x999337a3998be53a, 0x99889997998588df, 0x997ec951997deecd], fw [0x9cbef96c9c96fa0b, 0x9c929ff19c874dfc, 0x9c778ecf9c72c5a5, 0x9c721d8f9c6334ab, 0x9c630bfa9c625d68, 0x9c61e17a9c5dfbc1, 0x9c5ba5b09c5449a0, 0x9c53ef869c4fb059, 0x9c4f4c269c497950, 0x9c48a45f9c46cfed, 0x9c2a30c39c1d7c77, 0x9c111f7a9c0ab6d3, 0x9c0960e99c077cf0, 0x9c049e5c9bff5690, 0x9bfec0ec9bf75fa7, 0x9bec6ad29be79429, 0x9be29d7e9be125c4, 0x9bdac0c49bd44b3a, 0x9bd096c09bd0335a, 0x9bcdce559bcd594c, 0x9bc592be9bbb6451, 0x9bb662d49bab610c, 0x9ba51c709b9fd833, 0x9b9f65b69b9bd307, 0x9b9b9e969b97f4e1, 0x9b8eb2309b8cbd1f, 0x9b8541559b7d1fb6, 0x9b7924229b77bfa1, 0x9b7225ec9b6cfced, 0x9b6ace349b3bf3cb, 0x9b3bd2a99b3894f3, 0x9b23e3d59b1cbf00], fw [0x9e1dec719e17d74b, 0x9e12dacc9e12734c, 0x9e06b8f69e0658f5, 0x9e047aa69df369b5, 0x9df30eb89df112b9, 0x9dde41419dd65b2f, 0x9dc155d49db2ffbf, 0x9dacfb219da50ce9, 0x9da376479da1b27a, 0x9d984a819d8bde8d, 0x9d83769a9d823155, 0x9d7e48f09d720ed7, 0x9d7040dc9d6e7d00, 0x9d6c56279d6963c6, 0x9d65e1b89d5aa0d3, 0x9d4896459d461e12, 0x9d418a3d9d3c4e02, 0x9d32cd759d323bad, 0x9d31532d9d30bcf3, 0x9d2f3e539d2f3e05, 0x9d2d01049d2ab004, 0x9d29d6089d21bbe5, 0x9d1eaf399d13f73a, 0x9d0fd1469d0fb3b2, 0x9d0b25849d09ea74, 0x9d0433b59cf7d7e2, 0x9cf392239cf20581, 0x9ceaa54d9cea2bfc, 0x9ce83c0f9ce7f68f, 0x9cd9acb39cd559bb, 0x9cd0316d9cc60113, 0x9cc4c91e9cc32d88], fw [0x9fb3925e9fa244c4, 0x9f903a369f8f88ab, 0x9f8334979f8253f9, 0x9f8054159f77398f, 0x9f7572859f725132, 0x9f7179f99f6db6e5, 0x9f6c75a09f66532a, 0x9f5b9b2b9f5a2d30, 0x9f5971549f52c975, 0x9f50cb839f4f19f2, 0x9f48cdfa9f47b17b, 0x9f3f7bd39f3ce1cc, 0x9f3221ca9f25e6d8, 0x9f24ab6d9f1d55c6, 0x9f189d0e9f174cd9, 0x9f0ad1799f05b150, 0x9f04b8289f008708, 0x9efec0299efa2232, 0x9ef8794a9ef6e46c, 0x9eea1f479ee7bb0a, 0x9ee4519e9ede654a, 0x9edccc129eb9c180, 0x9eb7b67e9ea9e1e2, 0x9ea59fb29e9bed91, 0x9e7e8fe19e7af203, 0x9e72fed29e6753ec, 0x9e5dafab9e5b3856, 0x9e5aaea59e4e1742, 0x9e44ed519e44bbf5, 0x9e3aaeb09e369624, 0x9e35695f9e2f381a, 0x9e2e1ba09e2b31b7], fw [0xa166f45ba15d909d, 0xa155f307a155e2f5, 0xa153353da1401d3b, 0xa13e885da13a52f8, 0xa13623f9a12c6326, 0xa12c1069a1286622, 0xa125558aa12515d5, 0xa1245e16a122aa47, 0xa1181d76a117df46, 0xa10c0a9fa0f3dc46, 0xa0eff024a0ed051f, 0xa0e37b62a0e19411, 0xa0e05f4da0c90841, 0xa0c295f4a0c01acb, 0xa0b9f668a0aa2812, 0xa091c3caa07e3a15, 0xa07dfc24a07c3c23, 0xa074f064a071e91d, 0xa06cea10a06847d2, 0xa0613544a05f6490, 0xa05e60dea048862f, 0xa04880b9a046fa07, 0xa03c94aea03a0ae9, 0xa034c0e8a03012d7, 0xa01bd753a010cada, 0x9ffd27399ffb4b8e, 0x9ffb3de99ff981fd, 0x9feb1a389fe22fdd, 0x9fd656b09fd535c7, 0x9fcabe709fc82f48, 0x9fc612ad9fc3cacb, 0x9fc159f19fb7e4cd], fw [0xa32275fba31f8506, 0xa315e72ea305b045, 0xa2f51a74a2f187f3, 0xa2f1245ba2e5c04b, 0xa2e4368ca2de6f95, 0xa2dc71a3a2d4ecbf, 0xa2d12b4ba2c7b3d0, 0xa2c02b6fa2b9a5e5, 0xa2b773c6a2b68818, 0xa2afa647a2a95bff, 0xa2a75368a296a22b, 0xa291f201a278988d, 0xa2779641a270e392, 0xa26e0b53a269e745, 0xa2692367a2669ff5, 0xa2644bbba25e2e4a, 0xa25611efa24d8f86, 0xa246750da237eb2e, 0xa228e429a225d0a9, 0xa223a926a21d394e, 0xa21aa416a219713a, 0xa21806a7a214cf15, 0xa20fcb2da2093f52, 0xa204bcada1ff38bb, 0xa1d9abbea1d7950d, 0xa1d72c9ca1c1192e, 0xa1c09775a1ba09da, 0xa1ad12fea193f066, 0xa18f556ca18f4233, 0xa18ac80ea1898ecd, 0xa17cc4b1a17965d2, 0xa16dd6d5a16dbddb], fw [0xa5059d01a50578f4, 0xa4fe1ce4a4fd35bc, 0xa4fc916ea4f1a845, 0xa4e55ddea4db7e68, 0xa4daefbda4c18a62, 0xa4b05bbda4ae85f4, 0xa4a70807a49db5e0, 0xa4976de6a46d3146, 0xa46b4d17a4696ef4, 0xa45f590da45cfa36, 0xa45c942aa44fd584, 0xa4414041a4369063, 0xa42d33aca42b0cde, 0xa4243a17a418ec10, 0xa408a3d8a407fe1a, 0xa40445e1a401adcb, 0xa3f66981a3f642b7, 0xa3f4b6efa3f1a072, 0xa3d7629da3cbd7c0, 0xa3bf568ca3bc06d3, 0xa3ba4f8fa3b561cc, 0xa3ae49a2a3ad66fa, 0xa3a8fd37a3a4f9f3, 0xa39778b5a3905a4f, 0xa38e862aa38cd281, 0xa381f6e9a37e8649, 0xa37d32bea37c6d99, 0xa3748139a368331a, 0xa3681288a364d721, 0xa35caf2fa34663a0, 0xa3380bf8a3375133, 0xa33745dca32fc7cc], fw [0xa78da674a78c1490, 0xa755528da754ef08, 0xa745c0d5a73e5a67, 0xa7310526a71a44ad, 0xa7107947a70cd789, 0xa7092e53a706e48b, 0xa6f7ffaea6f6888b, 0xa6f5a9a7a6ef3dce, 0xa6e99bcaa6e84836, 0xa6dc4f79a6d4be81, 0xa6d28328a6c87634, 0xa6c64d62a6bf1d57, 0xa6bf1541a6bcfc54, 0xa6b2bcf8a6a4381b, 0xa69df83ba6974393, 0xa688e432a6699038, 0xa664dae2a65b292d, 0xa65a23cea6529dcb, 0xa639556da62f692e, 0xa61dc047a6139dd6, 0xa607646fa5fde4a9, 0xa5ec85a1a5e66a12, 0xa5e31cf8a5e166e9, 0xa5deaad7a5dc66c8, 0xa5c4a2aca5c358bf, 0xa5ac2826a59bb7ca, 0xa59ad8b4a592faf5, 0xa58ff167a57bb69e, 0xa57853d9a56728f7, 0xa560922ca55d8b1f, 0xa55b2defa53805ca, 0xa52bda7da5272b64], fw [0xa954aa5fa9464d8d, 0xa944cd5fa93d4d98, 0xa93b0a38a9368373, 0xa935a6d2a934e0b2, 0xa9312ecea92c52b0, 0xa9285972a92453f6, 0xa9145529a9111906, 0xa91028fda904a045, 0xa8ecc037a8dfd884, 0xa8dd511ea8cfe853, 0xa8cb5469a8c5aa97, 0xa8c510d3a8c4d3f2, 0xa8c42b57a8c40929, 0xa8c266f9a8bc0e99, 0xa897e6b7a896bfd0, 0xa8923e52a882b902, 0xa88029f4a87eb49d, 0xa87cb6aba8763a91, 0xa867b0ada85ca23a, 0xa85b41c7a855865c, 0xa852ad57a8516259, 0xa8479870a845889a, 0xa8416b06a83a73dd, 0xa82ac0e9a8285b8a, 0xa8266e2da81c4534, 0xa813b3baa804cc6a, 0xa7f15f3aa7e3b733, 0xa7e1c1a1a7d9d96c, 0xa7bff16aa7baaa9f, 0xa7b3d70ea7b340a1, 0xa7a2d804a79855e0, 0xa796921ea7908fe6], fw [0xab25dc5fab25a5ed, 0xab215d5eab1dc617, 0xab16d284ab13ba89, 0xab1217d2ab0bf547, 0xab0b7fcaab0999f4, 0xab033f69aafd569e, 0xaad9f0abaad2b305, 0xaacd1d8caacc2aa7, 0xaac50b91aac2b82c, 0xaab6182aaab3c8e5, 0xaaaa4d0faa916a8f, 0xaa8ba538aa8907ba, 0xaa85349eaa845e2d, 0xaa735101aa64c643, 0xaa63b301aa5f09e7, 0xaa5c56f1aa52156c, 0xaa50e781aa3c45f8, 0xaa2bf61aaa29ee28, 0xaa0d7b8aa9fae492, 0xa9f5ec83a9f1bfc4, 0xa9ef0798a9e4fd10, 0xa9de360fa9dc381d, 0xa9d842e3a9d142fb, 0xa9cd50f3a9c95449, 0xa9c71926a9c0ebb4, 0xa9bbe150a9afb003, 0xa9996413a9992a70, 0xa9959a6ea994ca70, 0xa992e567a99151d5, 0xa98dada2a96b3bc9, 0xa969584fa96261a7, 0xa95bd2f4a9580be8], fw [0xad0556cead02d670, 0xacfccb70acf1f100, 0xacede472acd2ee05, 0xaccecc66acaec18a, 0xacad6d9baca9b34e, 0xaca531afaca3fae2, 0xac9fa88bac93d2aa, 0xac93a4f4ac888e6e, 0xac8135e1ac7d00fb, 0xac7aeb96ac79486b, 0xac741688ac719219, 0xac581ce6ac502509, 0xac4b568bac49d9c8, 0xac3f987dac39f167, 0xac29d01cac1d4f4e, 0xac199f3cac14f4e4, 0xac13a8ddac11122b, 0xac0f8216ac08100b, 0xabfc708babf99ec5, 0xabed5cfeabeae685, 0xabde1dffabcf51ec, 0xabcb4999abc90274, 0xabc447b5abc314ef, 0xabc09491abbfba72, 0xabb606a2abb592e0, 0xabb2dfbaababc8a8, 0xab9df535ab90ac26, 0xab8377c0ab6e37f9, 0xab5c9343ab57ccee, 0xab4ce680ab45cc14, 0xab36d1d6ab314fcc, 0xab2b1669ab293ff0], fw [0xaebecf5aaebc7b44, 0xaea4bc32aea2c47e, 0xaea13525ae887265, 0xae7df11eae658597, 0xae5aae2bae5a7826, 0xae5a64f4ae55fb6a, 0xae53daacae4fae7e, 0xae4adce6ae3d7b68, 0xae302651ae23e4a4, 0xae22fcc8ae1f3a3f, 0xae0c6d59ae075e63, 0xadedca10adde6401, 0xaddbfeaaadcbe8b1, 0xadc30813adbd2d75, 0xadb65867adb4aa25, 0xadabfb38adabf8a0, 0xadaaf112ada90278, 0xada87941ada79cb7, 0xad9ab1dbad8eec37, 0xad8d7005ad8ccd0f, 0xad8c40eaad840982, 0xad809e63ad7d3a3e, 0xad6d6df9ad627a53, 0xad6172f1ad5f0fc5, 0xad5e7675ad5abf09, 0xad567ad6ad4ae35a, 0xad47fbc6ad41412a, 0xad404debad2d4360, 0xad243ddead2343b8, 0xad1d1e5fad12111b, 0xad0c3496ad09df28, 0xad089b07ad06676e], fw [0xb08f5d17b08b537b, 0xb0891107b08779fd, 0xb0871315b083eed1, 0xb080699cb07e0638, 0xb071f496b06cd383, 0xb068b282b063f42e, 0xb05f8a74b05934c5, 0xb0522c0db0450073, 0xb03649b9b02b5799, 0xb01fbe32b0199130, 0xb0120d1ab0043554, 0xb0023588affc4e16, 0xaff826baaff39c91, 0xaff29503afed5713, 0xafe59610afe51e11, 0xafddf6abafd41172, 0xafbc631bafb6a5ad, 0xafa961beaf9cba05, 0xaf776310af728bfa, 0xaf6ae7a9af6a2ab7, 0xaf63d95baf61db69, 0xaf5f6c89af5f0f1c, 0xaf5a58ddaf4e0b5f, 0xaf46cf28af44d136, 0xaf446f61af3f0216, 0xaf35b9ecaf307373, 0xaf2e6afaaf2752fe, 0xaf1ae145af16da25, 0xaf0d5211af08d405, 0xaefab05caeed1a7f, 0xaee953afaee6641c, 0xaed6be8faecab332], fw [0xb1e9be7bb1e44042, 0xb1e1cac7b1df7a16, 0xb1df6feeb1db04b7, 0xb1d3f4d0b1d1de51, 0xb1c933cbb1c8d4d8, 0xb1c314dbb1be25db, 0xb1bc39d3b1b656f3, 0xb1abac3bb1a7c7a3, 0xb1a1fcceb1a1c9f0, 0xb19de4f8b1973ff8, 0xb18f85a4b18e7319, 0xb18c7527b1882841, 0xb184b859b17d5ddd, 0xb17c8e8ab17791fb, 0xb1776b33b1743681, 0xb170343eb16877c2, 0xb168581cb1647afe, 0xb15b248fb1485b22, 0xb1441427b13bb246, 0xb13b67adb12ce0ce, 0xb11f2846b11df47f, 0xb11565fab10f676d, 0xb10e82c5b106734b, 0xb0f69a94b0ee2bd7, 0xb0ed1d36b0eb8bb6, 0xb0ea686fb0e44721, 0xb0e14afeb0e0942f, 0xb0c7bc2cb0c76043, 0xb0bc970eb0bb9ead, 0xb0b3ecadb0ad2988, 0xb0abd3d3b09c9abc, 0xb09777ddb094dc8f], fw [0xb37bd2cdb37484bf, 0xb36b04e2b3659870, 0xb3641031b35e0c1b, 0xb35d09ebb355aeb3, 0xb34e4e81b34b779e, 0xb33831d8b335cfc8, 0xb3332fa7b32b9d7a, 0xb326d4ccb321ffe0, 0xb31d4696b3143fd1, 0xb312c830b2f1b9a0, 0xb2ee1f5fb2e9dd6c, 0xb2e838dcb2e5cde8, 0xb2e47653b2e43ead, 0xb2d0b4f8b2ceb706, 0xb2cc98b0b2ca019e, 0xb2c80d8db2b9b002, 0xb2b5e626b2a47180, 0xb29f7b37b28f4602, 0xb2885955b27b9950, 0xb2786809b2738215, 0xb2705370b26f22ad, 0xb26e5b8bb26d126e, 0xb264a17bb263b99f, 0xb25b1381b253de0b, 0xb250c4a4b249d979, 0xb23e0fd1b23b4082, 0xb23540fdb2300b49, 0xb228c303b22476db, 0xb222d60eb219c2f9, 0xb219828fb2150f0d, 0xb2123b6bb205a638, 0xb1fd949db1f2ee6f], fw [0xb524365cb523fba1, 0xb5231bafb51ecd91, 0xb5181eb1b511a58f, 0xb50b20fab50a27df, 0xb5059ed4b4e2aa69, 0xb4d735ffb4c5c739, 0xb4b6c69eb4b2cf14, 0xb4b1e34fb4ac456c, 0xb4ab5d90b4aa7b93, 0xb4a84ef9b49dbead, 0xb49174bcb4897abc, 0xb4771823b473810f, 0xb46ce833b466964f, 0xb465669eb461a1a0, 0xb45cb2feb45a2b68, 0xb458ea69b451fce4, 0xb44bcff1b4462e2f, 0xb43a7f6ab4296eb8, 0xb42808a4b417500f, 0xb415ccfbb410853c, 0xb41078c9b400449d, 0xb3ff1e37b3f10535, 0xb3e1bd16b3e171c1, 0xb3db05ffb3d621be, 0xb3d601fcb3ca9b34, 0xb3c8df1bb3bc9545, 0xb3b7cc18b3b7691f, 0xb3b43577b3af544d, 0xb3ac9321b391f2f3, 0xb38a12e2b3887aa0, 0xb3849898b383c3ef, 0xb382249cb3809c61], fw [0xb6902fafb68fb21a, 0xb68c7c19b6853529, 0xb684a8edb66e94dc, 0xb6639cf2b65ee1b8, 0xb65d70ecb65b383c, 0xb655cbe4b6502906, 0xb64bd6fbb648fd34, 0xb647e88eb6474df1, 0xb644851fb642812e, 0xb63b7564b63496fd, 0xb62f82e7b629c7c7, 0xb629a9e6b61da5ed, 0xb61a9b2cb60c56f3, 0xb60a1faab6043936, 0xb5f47fa1b5f276cf, 0xb5eca316b5e9b481, 0xb5e3a846b5e37389, 0xb5e12301b5d716a4, 0xb5d56c9cb5d01e91, 0xb5ce209fb5cc8b33, 0xb5c7ad62b5c212d0, 0xb5be144eb5b939c1, 0xb5b2848db5a7a87d, 0xb5a5b00cb5a521e9, 0xb5a3b21ab588700e, 0xb5794f72b575b883, 0xb56e8e5fb569bd7b, 0xb55e9a7ab55c3f39, 0xb55991eeb55740df, 0xb554bed8b5520594, 0xb5496f79b54848c8, 0xb53dbd59b52c52fd], fw [0xb868c57bb86674ff, 0xb86525c3b862b828, 0xb852a225b84cc34f, 0xb832819ab822e770, 0xb81d108db81c64cc, 0xb814baedb8137ff7, 0xb80fc77eb80e46f9, 0xb808e260b8068d82, 0xb7fa360fb7eaf13b, 0xb7e1262ab7bcb527, 0xb7b63037b7b54182, 0xb7afaa78b7abd9d4, 0xb7a9dc46b7a25916, 0xb7a1df2db79e97b6, 0xb78bc1b2b7898fd0, 0xb7824f57b773491a, 0xb7727560b76c09a6, 0xb76b18bdb763e045, 0xb75fe583b75751d1, 0xb7488a2ab73db423, 0xb73d8cd4b73bf0bc, 0xb73bae68b7351de6, 0xb730185eb722653d, 0xb717bddfb717ae7b, 0xb70d6b2ab70a656c, 0xb6f343eeb6e15549, 0xb6e12893b6de35b4, 0xb6d0217eb6d002d9, 0xb6c44ba3b6c1fc58, 0xb6bb9151b6ae3a40, 0xb6ac8c97b6aa9196, 0xb6a3b284b6905031], fw [0xba1489d4ba101d5c, 0xba0caabeba04f7d3, 0xb9f61407b9ef34dc, 0xb9e63ba7b9d326ec, 0xb9c40fdeb9bcf902, 0xb9baed0bb9b88309, 0xb9b6ac17b9b1f6b4, 0xb9a8fef8b9a822f2, 0xb9a22de2b9a089a5, 0xb99def6bb99866fc, 0xb98ea42db98ca63b, 0xb981619ab97cc1d7, 0xb9772078b975ba29, 0xb972440cb9722f9f, 0xb96554bdb95f526c, 0xb952095db942b6c9, 0xb941ddd5b93c1dc2, 0xb937a1dcb9314d41, 0xb91f34e7b91e574e, 0xb918c124b917f2d6, 0xb917a6cab90b0f2b, 0xb90a933db9095db8, 0xb9091b64b9004b56, 0xb8eec23cb8e62914, 0xb8e29e0cb8dee91f, 0xb8d7f422b8d786ba, 0xb8cc7902b8c0266f, 0xb8bceda2b8ae4499, 0xb89d6fd5b8978e8c, 0xb88f6954b88a79e9, 0xb8837287b87de4b6, 0xb875e403b86e33d0], fw [0xbbc2139abbb9d390, 0xbbb62a7cbbb6141e, 0xbbb405f1bbb08692, 0xbbad2cd5bba95ef9, 0xbba64ee2bba2bf2c, 0xbba13d5fbb8f355c, 0xbb8ed209bb83c1b3, 0xbb7fbb7dbb7a9c30, 0xbb766bf4bb5f96c7, 0xbb4bb808bb481130, 0xbb423052bb3d4d6d, 0xbb3550b1bb2ac540, 0xbb298175bb2886d7, 0xbb214b75bb1bffaf, 0xbb12f3b3bb0d641f, 0xbaf5c5d6baf4b570, 0xbaf45d0cbaf3b657, 0xbaed496ebaed496b, 0xbae6d3dabae6a46e, 0xbae513c6badafb56, 0xbadaa8dbbad96659, 0xbacd956bbabcad70, 0xbab57aecbab03fa1, 0xba9a1759ba99948f, 0xba846022ba8155bc, 0xba78651aba785caf, 0xba7307a1ba6ef8ea, 0xba6dc120ba63d8e1, 0xba5e8ae4ba52252b, 0xba44e30dba317018, 0xba227b62ba1de44f, 0xba1d8488ba19c899], fw [0xbd37182fbd354dc4, 0xbd34ed5fbd2e59cb, 0xbd2e485fbd2b8a9f, 0xbd2652ccbd25fbd8, 0xbd184391bd106993, 0xbd084e81bd02bdad, 0xbcfbf102bcfa0c35, 0xbcf1b631bce66f8c, 0xbcdd72abbcdc03a9, 0xbcd14765bccd9db0, 0xbccbb82bbcc549a9, 0xbcc12353bcb56511, 0xbcb2fe34bcb10042, 0xbcad7d38bca96d3e, 0xbca8f17bbc8df9e7, 0xbc82f93fbc81cdbb, 0xbc8018f7bc7c20df, 0xbc6d1baabc6bc354, 0xbc692989bc678455, 0xbc63a447bc5ebc05, 0xbc5e7b5dbc544eaf, 0xbc5172f6bc4bb695, 0xbc3fb0f7bc3f6146, 0xbc3833c1bc37049e, 0xbc35f836bc344d80, 0xbc2faee5bc2bf7e0, 0xbc241c32bc138a3c, 0xbbff3d39bbfc55ee, 0xbbfa8b38bbf91e06, 0xbbf17fbdbbe82d96, 0xbbe2051cbbd3f602, 0xbbcae81fbbc2266b], fw [0xbe85fd9ebe7cb53e, 0xbe7b91d4be73e7c7, 0xbe7273e9be71f6d1, 0xbe6894abbe6797c5, 0xbe6766e7be675571, 0xbe65f3bebe5d6ddc, 0xbe5a8570be5a51bd, 0xbe5968c7be52b5dd, 0xbe524193be4e2d90, 0xbe49e427be3ed2d5, 0xbe36e24dbe369685, 0xbe34c168be29f8db, 0xbe26a9dfbe24f072, 0xbe2451c2be192391, 0xbe11ce82be1125ab, 0xbe0d216abe0c7ea6, 0xbdfd9c7cbdfba9e2, 0xbdeda361bde9b74f, 0xbde86ff1bde4e3d3, 0xbdde2720bddc910f, 0xbddc1ec3bdcd592b, 0xbdcafe21bdc68b02, 0xbdbf18ddbdbbac6c, 0xbdb42325bdb0dc32, 0xbd9cba64bd9c8e2b, 0xbd963383bd903d96, 0xbd8aa088bd79467d, 0xbd6cf970bd6aa70e, 0xbd671c6dbd5ca258, 0xbd596fbbbd51012f, 0xbd4ff5acbd3cf2f4, 0xbd3bdefdbd3bd6a7], fw [0xc00e306bc00560f2, 0xbffefab0bff25d6e, 0xbff13fb0bfe83620, 0xbfd9eba2bfbe8403, 0xbfb9b0a6bfb7357d, 0xbfb45a6abfb438b0, 0xbfb33b40bfb24aff, 0xbfa782d9bfa57cbb, 0xbf9823c3bf891968, 0xbf841e5cbf820ef0, 0xbf815821bf7bf707, 0xbf7554c7bf6b2ced, 0xbf6331e0bf60f955, 0xbf5fe782bf5dfd36, 0xbf580d84bf5464da, 0xbf522993bf50f397, 0xbf4a3c1ebf40be68, 0xbf3ca066bf3a2375, 0xbf2e0642bf28cb56, 0xbf2671fabf250fd4, 0xbf18eb56bf1541a1, 0xbf1343afbf12983e, 0xbef8cb14beec2dc6, 0xbee234eabee0a9d7, 0xbed94a8fbec77931, 0xbec67353bec51cf9, 0xbebb7f21beb921f1, 0xbeb536d9beb29cb4, 0xbeb0f1debeaeff7f, 0xbeab4838bea79f8e, 0xbe95914fbe8f0104, 0xbe8a9debbe8754e8], fw [0xc2045336c200e562, 0xc1ff4114c1fc5e12, 0xc1fbdca1c1c845fd, 0xc1c5be62c1b6861b, 0xc1b0e3c5c1ae2ab7, 0xc1a7e71dc1a6cea7, 0xc1a17563c1989788, 0xc18a31edc1890cb3, 0xc18486f9c181c766, 0xc17f47b8c175aa33, 0xc1756065c16738a3, 0xc162e263c159f2e1, 0xc14d2ca1c1403f29, 0xc13d933dc1398b01, 0xc133818fc11ac3d8, 0xc111cf72c10dd660, 0xc10cc0eac10c744c, 0xc100c5e2c0fa4a97, 0xc0ebc9acc0df4226, 0xc0d62c85c0d4a601, 0xc0d27a4fc0cd61d7, 0xc0c9d2e4c0c63810, 0xc0b99ac2c0a22961, 0xc0996f4cc08abcc8, 0xc086701ec080e89e, 0xc073ff1cc067a942, 0xc0670683c04eaa54, 0xc048fb4fc045406d, 0xc0434dd3c03d05d9, 0xc0393c60c03737ed, 0xc035beb9c02e6fa5, 0xc02c87c4c01d41a1], fw [0xc3d49884c3d2e140, 0xc3d1a0ffc3cdd320, 0xc3b6fa97c3adde80, 0xc3ab9ecec3a192fa, 0xc394d092c38a06b5, 0xc3808eefc3775d9e, 0xc3772475c367c704, 0xc364dde9c36267c9, 0xc3619f3fc36089a6, 0xc35c7f3fc3552477, 0xc349f96ec33816b7, 0xc32dd93ec324c50f, 0xc31e41f6c3123f62, 0xc31087f9c30ebf96, 0xc30dac25c30d8ca5, 0xc306f259c304b998, 0xc2f693f7c2f53ff6, 0xc2f37c47c2e6f221, 0xc2df3c6ec2db435c, 0xc2d69d19c2d31f44, 0xc2c7b793c2c79313, 0xc2ba746ec2ba32a9, 0xc2b99a48c2b16a41, 0xc2a00609c29c9d2a, 0xc29c14a5c28c1da4, 0xc27bfaf9c270bb1c, 0xc26ea3a0c269a30d, 0xc260475dc25a7c0e, 0xc22b2faac2286d8e, 0xc2246861c21c1750, 0xc20eff55c20c14c3, 0xc20904abc2072b88], fw [0xc560aaeac55e6825, 0xc559a0cfc550977b, 0xc54cc72ec547fbd8, 0xc52ea7dbc529ec3b, 0xc528dbb7c521317e, 0xc515231fc51272bd, 0xc51014ffc50e91d7, 0xc50ca884c504f82e, 0xc5013e39c4fdb686, 0xc4fb463ac4f4ff5b, 0xc4ec51b9c4e6afcf, 0xc4e4411bc4e2a36c, 0xc4ddffdec4da37aa, 0xc4d95223c4d78c67, 0xc4d0d7b5c4cb8eab, 0xc4c6ec47c4c48bea, 0xc4bad6bec4b69301, 0xc4b64791c4b29ee7, 0xc4a2f14ac4993c10, 0xc4985d82c487ba87, 0xc46f6e8bc46578e2, 0xc45e43a9c453c4e4, 0xc452c9d8c44d54ff, 0xc44bf78bc44bb63a, 0xc4414206c438536e, 0xc425b33ec4241793, 0xc422f52fc40fffe6, 0xc40a659cc404a13e, 0xc3fbdc27c3fb1e4f, 0xc3f887b6c3ee7298, 0xc3ecddbac3e47930, 0xc3e1164bc3d9019b], fw [0xc75a16aec752f224, 0xc74e3c55c74b3d96, 0xc745ad94c7453c6f, 0xc7428b4fc73edd01, 0xc73ca34cc735fb6a, 0xc7336869c73053b0, 0xc721db9bc71f3058, 0xc71b86a3c7196c21, 0xc7040ab3c6ff3192, 0xc6fc14d7c6e3de14, 0xc6e00173c6dbc222, 0xc6d54cdec6cfb0d2, 0xc6ba82e4c6b61241, 0xc698e02bc69884c4, 0xc6906e67c68fdc1a, 0xc67aeb29c676b05d, 0xc6727f60c66dabe9, 0xc66c55e6c65af43f, 0xc656781ac6438018, 0xc63e4a65c63cdb87, 0xc6373c17c623b64f, 0xc602d21dc6004905, 0xc5fc9b22c5f4d581, 0xc5ddc649c5c21113, 0xc5baf6aac5b0186f, 0xc5a3df15c5a002f7, 0xc59f49a1c597e569, 0xc5969606c59407e0, 0xc5884bc5c58294eb, 0xc57fbaa8c574c85b, 0xc573bfa0c56e5c5a, 0xc56d2a84c5650f95], fw [0xc8ffd04fc8edaa6c, 0xc8e6d91dc8d550c1, 0xc8c8cfa8c8c7a415, 0xc8c7838cc8c70640, 0xc8bf6621c8b9cbd6, 0xc8b3f9d7c8b1fbe5, 0xc8afdc84c8a6e7b5, 0xc8a02a8dc89b0942, 0xc8963413c89428b2, 0xc8931f8ac88be522, 0xc88abccac88061b3, 0xc87d73bbc8686c35, 0xc85bae00c8599977, 0xc851c86ec84bd590, 0xc84a5c90c842fb1e, 0xc840be0dc83d767b, 0xc834684ac82df93d, 0xc828cc42c825f1a0, 0xc8256a3ac82389c5, 0xc81e171bc8178ebd, 0xc815f74bc804b7a4, 0xc802dd0bc7f2f3b5, 0xc7ea1e33c7df895a, 0xc7db220ac7d6f336, 0xc7d56d26c7c26f1b, 0xc7bf7a9ac7bc6c4c, 0xc7bc2b85c7b8f23c, 0xc7b5904fc7adbdc4, 0xc7a9748ac79d7982, 0xc7808c44c77d2442, 0xc77a515dc775cf4f, 0xc7655265c7601896], fw [0xcb42c52bcb3b1830, 0xcb3015bacb231090, 0xcb22f35ecb0c6073, 0xcb0c0f96cb08af67, 0xcb05c3dacb052732, 0xcafead2dcaf67a18, 0xcaeff6d1cae3e7f8, 0xcae36155cae15b99, 0xcace3ba5cac9b8ab, 0xcac0df78cabfcdc1, 0xcab58a89cab01026, 0xca9e077aca9be470, 0xca89257aca882648, 0xca65e684ca598047, 0xca4f41e8ca4ee7a0, 0xca4c5b95ca3dfc74, 0xca1f1704ca1d1912, 0xca0f4417ca04b2e7, 0xca012b57c9fe177d, 0xc9f5629cc9ec7bfa, 0xc9e9f2edc9e92994, 0xc9e358a1c9af1931, 0xc9a167c1c98ce060, 0xc97fb8b3c97d8be2, 0xc97b0c5ac978f3aa, 0xc967b32bc967ac19, 0xc962a8bec960de1d, 0xc94a551fc9487fe5, 0xc942e9b1c93e0121, 0xc929e7a4c91d93ea, 0xc91c0b17c9187b2c, 0xc908bb10c900cea9], fw [0xcd2f4977cd2ac242, 0xcd1ab0adcd117f76, 0xcd103227cd098c7f, 0xccf51178ccea99b4, 0xcce6b60acce621db, 0xccd3d935ccd0c96b, 0xccb64bbfccb12ec4, 0xcca90833cc94ed14, 0xcc8e4c74cc848ab7, 0xcc79cebfcc77b915, 0xcc72fc4ecc70bc32, 0xcc63818ccc6187e4, 0xcc5bda6ccc5a4ee4, 0xcc57af3ecc4e29a7, 0xcc4d2e05cc4c341e, 0xcc1bcc7dcc0b6970, 0xcc0512ebcbfc7a90, 0xcbf6bd22cbf64d26, 0xcbec2284cbe963b4, 0xcbe90bb2cbe5084b, 0xcbd042f2cbcecf7e, 0xcbce9853cbbc05e3, 0xcbb75fe9cbb45206, 0xcbb393b4cbb0c59d, 0xcba7de4fcba53904, 0xcba3621fcb9b1594, 0xcb9929f5cb97b9cb, 0xcb78fc08cb68b5c0, 0xcb68accbcb651fb9, 0xcb63af08cb61fb0e, 0xcb5ff657cb5f5443, 0xcb473fbbcb463f91], fw [0xcee81da9cee2eaea, 0xcedfacc8cede2210, 0xced9d72fced88c79, 0xced7d93dced50d9b, 0xcecc6e64cec7cc4c, 0xcebdc0d0ceb86023, 0xceb1d36ece9127ad, 0xce8ec463ce882bd9, 0xce7b3aaece793cbc, 0xce75f673ce736554, 0xce62025bce5fedf4, 0xce5cf688ce5cf28c, 0xce5b4208ce5af40d, 0xce54f40ece452611, 0xce441e81ce40694a, 0xce3df117ce3de9da, 0xce38e7b5ce36f9ee, 0xce36993ace3634dc, 0xce2ef4e0ce2250c7, 0xce2213dcce19af46, 0xce0cb9f8cdfb4a5a, 0xcde8d517cde0cde6, 0xcdd3f7ebcdcd5bc4, 0xcdc6aedccdad5b89, 0xcd99df30cd94ff17, 0xcd8de382cd8a2c85, 0xcd7bfb46cd6cd4af, 0xcd6c4262cd696bbf, 0xcd537e63cd4d74f6, 0xcd3cd7ebcd39fffe, 0xcd387b6acd365249, 0xcd34cd95cd323271], fw [0xd0c0f763d0bfe8d5, 0xd0a06678d0991780, 0xd093dc8ed08e4fc7, 0xd0858dcbd0838fd9, 0xd07f406ad07c7c86, 0xd069f4b8d062f258, 0xd062316bd0614c54, 0xd0574a0dd0301b66, 0xd02c75b2d00c29f7, 0xd00a019bcff938b7, 0xcfef80d8cfebb766, 0xcfe8a5f6cfe18321, 0xcfda26f4cfd51c41, 0xcfc39f37cfbdb0f2, 0xcfa8d786cfa5dc90, 0xcfa4443acfa13afe, 0xcf9a870acf8a33b3, 0xcf875509cf84cc65, 0xcf802bb9cf79d662, 0xcf790d27cf7876bb, 0xcf776f8acf7520ea, 0xcf6be2bacf6b0ed6, 0xcf6674a6cf585905, 0xcf565b13cf519aaf, 0xcf513070cf42974b, 0xcf3a41abcf39af5e, 0xcf33b249cf2db4df, 0xcf2725c6cf23d12d, 0xcf2127cacf158a98, 0xcf0c5522cf023a91, 0xceffd414cef368c8, 0xceed60e4cee953c2], fw [0xd2753cf6d26b9f71, 0xd2661707d257dbd5, 0xd254249dd24b620f, 0xd225730cd2191a92, 0xd2105056d1fff2a2, 0xd1fc2b39d1fab757, 0xd1ed8081d1ec8681, 0xd1e9239cd1e3e9b2, 0xd1e280d4d1db595f, 0xd1d50a3bd1cc5d19, 0xd1cbef3bd1cbd7fd, 0xd1cbcd72d1c87613, 0xd1c7cfaad1c67821, 0xd1c5d1b8d1bf283f, 0xd1bdc1e1d1b606d1, 0xd1ae5097d1a84ab5, 0xd1a16978d1a06d9e, 0xd18a6ba1d186a995, 0xd18660b4d18439bf, 0xd17a6dc2d169a37d, 0xd16176c5d15a9512, 0xd15a6af8d159afc8, 0xd1522e33d145f7bd, 0xd144dc86d1420c37, 0xd13e6aabd1394fb6, 0xd132f5c4d12746ff, 0xd125c601d123c80f, 0xd11e366cd11599f6, 0xd10effaad10564c1, 0xd10417a4d103cfe3, 0xd0e3312dd0e2abaf, 0xd0e08986d0cadd90], fw [0xd4235868d421c2a8, 0xd414e1b2d408c041, 0xd3fd98d6d3efff38, 0xd3e28789d3d8c306, 0xd3d196bdd3cede69, 0xd3ce50b1d3ca73d4, 0xd3c7326bd3c44dae, 0xd3bdc6c2d3bce1eb, 0xd3b9b386d3b81cce, 0xd3b5b54ad3b11338, 0xd3ade150d3aaa3af, 0xd3a3601ed3a2cc44, 0xd39ea357d39df69e, 0xd399ca15d395e30f, 0xd393e51dd38f5350, 0xd38d3499d38d2eed, 0xd38b2eddd3895320, 0xd3849e12d37a6ad1, 0xd3759f9ad36e44bd, 0xd36c3a8ed369f40a, 0xd35aac7cd353cdb0, 0xd3538b16d347dabe, 0xd332cce4d31e6db8, 0xd31df45ed31ba1df, 0xd3168f5cd312c402, 0xd310155ed30bd7a7, 0xd3079feed2fe7da7, 0xd2fafe48d2f9c83a, 0xd2f20b48d2ed36e2, 0xd2b76722d2a9fe90, 0xd29fc2c3d29860b0, 0xd27fc867d27771a7], fw [0xd5dd7a77d5cc27c3, 0xd5c71d8bd5b33e39, 0xd5b20f7bd5b1cd27, 0xd5ac9673d5a099bd, 0xd59da709d597f38b, 0xd5936498d5890e51, 0xd5889995d57c8830, 0xd56874a3d566ccc1, 0xd55b952dd558eef8, 0xd557456ed5548b9e, 0xd54dbae5d5462198, 0xd54017e6d53f0340, 0xd53e68a3d53d5a7a, 0xd5386101d5381b17, 0xd537ade4d5269679, 0xd524dca5d523624a, 0xd5136036d509d822, 0xd5038d81d50371a5, 0xd5018282d4fc8f13, 0xd4fb53e8d4fa1426, 0xd4ebfa73d4e74716, 0xd4e5199bd4df0e57, 0xd4c73943d4bd6cb0, 0xd4bbd7d2d4b93070, 0xd4b3736ed4a31524, 0xd4987bb8d497e96b, 0xd4964146d490559e, 0xd48e318fd472e23c, 0xd470079dd46a5494, 0xd460749ed44d3563, 0xd44870ffd44574dc, 0xd43c5c1dd43278cc], fw [0xd76b4a71d764c3c9, 0xd76030a0d75566fd, 0xd74d7325d747aba7, 0xd7467611d742ca36, 0xd741781dd737edbe, 0xd7372795d734e7ff, 0xd7264cacd7246358, 0xd7142b3fd70bd59f, 0xd6ffea80d6f9d3e3, 0xd6e6b420d6e2db9c, 0xd6e0cd32d6e07f9a, 0xd6df1edcd6da356a, 0xd6ce6912d6cc6eb4, 0xd6c62e2cd6c31f50, 0xd6c2788dd6beca0f, 0xd6b91d1fd6b7e9d5, 0xd6b1fcb6d6ada996, 0xd69ebf8cd69789c3, 0xd69014f0d68eae9a, 0xd687d98cd685810c, 0xd6856e40d6852e91, 0xd684000ed682021c, 0xd680aa82d67d8675, 0xd671da9cd6708220, 0xd6607a3fd65b9e8b, 0xd64d28aed63c5605, 0xd6315ff2d6233dab, 0xd61de834d6138aa8, 0xd60b32f4d60485dc, 0xd5ffae8fd5fe19b1, 0xd5f4e5b6d5e6f679, 0xd5e24eaed5dea0d9], fw [0xd8f80422d8f41d1c, 0xd8f21f2ad8eb6ea6, 0xd8e968ead8e6637d, 0xd8de19c7d8d8a2d2, 0xd8d5c2c3d8c59b59, 0xd8b70021d8b207bd, 0xd8a614cbd8994894, 0xd88ab6dfd88a3421, 0xd885bedfd873ac02, 0xd87335a3d8732695, 0xd86ae19cd86a11b4, 0xd8688e8bd8687f0c, 0xd85edd4ed8566d1e, 0xd84c8a32d838ff88, 0xd8387f9dd8382513, 0xd82bd569d81f1db7, 0xd816490ad815b5fe, 0xd80f0d88d80ec17c, 0xd80d488fd8022c49, 0xd8018341d800b22a, 0xd8002e57d7fbdb92, 0xd7f9d9b2d7ed2875, 0xd7e3e702d7df2180, 0xd7dc9481d7db0889, 0xd7d33ca0d7c55ae9, 0xd7b46375d7abba82, 0xd7a98f41d7a44db4, 0xd79653e1d7962b95, 0xd7948a87d7912286, 0xd78dc589d787cabf, 0xd77d98d1d77b9adf, 0xd77951b9d7700272], fw [0xdac1d554dabad994, 0xdaac16f5daa701a4, 0xdaa0b3f6da99d01b, 0xda843400da7d4e3a, 0xda7adc65da750e91, 0xda6f3cc5da668aa7, 0xda5fbc8fda5d226a, 0xda59c105da5823db, 0xda56b179da552118, 0xda5205e2da4ecb95, 0xda4d491bda463750, 0xda131a61da125933, 0xda0cfedada05541b, 0xd9fff18bd9e9791d, 0xd9ddf7d2d9dc2e78, 0xd9da64dfd9d5effd, 0xd9b91b56d9aec1da, 0xd9adeae8d9ab6f70, 0xd9a4ffa4d9a39ca9, 0xd99b7053d99b0fbc, 0xd981e545d97eaaad, 0xd96e1748d96d40ea, 0xd96a1665d969d516, 0xd9665d6bd9656fdd, 0xd95a922cd951a33e, 0xd951952ad928238b, 0xd923cc33d91de57e, 0xd918363bd9103618, 0xd90c89b6d9082b8c, 0xd9053186d904495c, 0xd8ff1828d8fee0a9, 0xd8fc48c5d8f806e5], fw [0xdcd75d2cdcd6f1c4, 0xdcd55b5ddccf9103, 0xdcc5b90fdcbf755d, 0xdcaffe46dcab4b98, 0xdc9e029adc9b0f31, 0xdc829d65dc81bb3a, 0xdc72e51bdc72d1f5, 0xdc6e20f2dc5cea73, 0xdc4de785dc4caf17, 0xdc47105edc3f073f, 0xdc37fb75dc311d0e, 0xdc256311dc1f72de, 0xdc00bf47dbfd169d, 0xdbf74d05dbf2de77, 0xdbe2d538dbd9f1af, 0xdbd7163bdbcebc2d, 0xdbc86217dbc014bd, 0xdbbd0364dbbb749f, 0xdbb9d898dbb5bfd2, 0xdbac7fc3dbab7d15, 0xdba2361ddba0382b, 0xdb82a353db751967, 0xdb723e94db702af4, 0xdb6d4565db5fc952, 0xdb538d3cdb45f58a, 0xdb4088bbdb3cdae6, 0xdb3b22bedb367bf8, 0xdb309016db243960, 0xdb1f103adb14a4c2, 0xdafa428fdaf359de, 0xdae8dc17dadf4848, 0xdadb2088dac38923], fw [0xde2a7929de29d96d, 0xde1cf775de179d3c, 0xde100608de0ecbd3, 0xde0c5c53de09b2f0, 0xde056871de04fed8, 0xde01ada2ddf961aa, 0xddd9f38addcebbd0, 0xddcd44aeddc31a68, 0xddb990ffddb5b42a, 0xddac518bddab808e, 0xddaacf5adda66257, 0xdda55ea5dda262ea, 0xdda11708dd9eded5, 0xdd9e498bdd9e48ae, 0xdd95cdb7dd9233d8, 0xdd8a29dedd88e19b, 0xdd8847c3dd783407, 0xdd782b44dd73f00b, 0xdd6ee9d3dd624c85, 0xdd606656dd5e6864, 0xdd546319dd4c34ba, 0xdd47bfdfdd442500, 0xdd431d3edd3b3593, 0xdd2bdc1add2bd0ad, 0xdd29cd6edd1c338e, 0xdd129d82dd102ae0, 0xdd0a47e2dd09e819, 0xdd087a56dcf61ccd, 0xdcf2c494dcf0eb20, 0xdce62f61dce38dde, 0xdce1740cdce034b9, 0xdcdddb5adcd86937], fw [0xdfd1cdcfdfcd4737, 0xdfc9e1bcdfb65de8, 0xdfb5091adfb0b574, 0xdfa685f3dfa1e526, 0xdf9d0fb6df994413, 0xdf90a39ddf908764, 0xdf8f63d0df87ee31, 0xdf83f51fdf81aa77, 0xdf783c56df768794, 0xdf73ff75df706956, 0xdf6c8b1cdf6c4bd1, 0xdf5c540cdf48990e, 0xdf43ef81df415d07, 0xdf3e63e6df3a6885, 0xdf2dd352df2bd560, 0xdf2b3bb9df258a57, 0xdf23a276df1aa303, 0xdf18edb8df0c24f5, 0xdf07953cdf07194e, 0xdf051b5cdf02f55d, 0xdefe0e9adef73a6a, 0xdee97820ded63ffa, 0xdebcac80deba75e6, 0xdeab751cdea77455, 0xdea48e64de9421f9, 0xde90c9bdde8cfedf, 0xde8380aede7ff898, 0xde79dd53de609c25, 0xde58239ade570234, 0xde5517e8de4f2836, 0xde4a6d01de3db77d, 0xde36c9ccde32d500], fw [0xe1825bcce17cba2f, 0xe17b7414e15dc904, 0xe15c66ace15a0776, 0xe1578d34e150e7b7, 0xe14ba30de14b43a8, 0xe1462a36e139d37e, 0xe123c7b5e10abaa4, 0xe0fbc558e0fa4feb, 0xe0f2f753e0e8413f, 0xe0dbc5eae0d5ec6a, 0xe0d5b0cae0d23ebb, 0xe0d1e72ce0cf136a, 0xe0c832cfe0b25645, 0xe0ad8e35e0ac42d6, 0xe0a9b27ae0a3acf6, 0xe099f5c7e095bd67, 0xe092c6f7e09254cb, 0xe080e633e07d4a47, 0xe07bb569e078e218, 0xe075b11ee06cc4e5, 0xe06c7de2e0668da8, 0xe05bec0fe05b10f5, 0xe050edaae04d8075, 0xe04c6464e047a32b, 0xe033f290e028db41, 0xe0190b9be0165fc1, 0xe00bc28cdffff5a2, 0xdffd4f8edffc8b4e, 0xdffa4bc6dff7e094, 0xdff74669dfeb55e6, 0xdfea2c04dfde029b, 0xdfd663d8dfd2aa37], fw [0xe3a9868be3a4c69a, 0xe3988ba8e3945fb6, 0xe3805fcbe379cf6f, 0xe3732bd8e363a27e, 0xe35c9bc4e3595e9d, 0xe3567c1de349a7a9, 0xe33ed649e3385cb8, 0xe3339e40e32c83ea, 0xe32b11fae3261e56, 0xe31ec213e31b3245, 0xe31a097ae3191009, 0xe3049c64e301a133, 0xe30099a5e2f407c4, 0xe2e7017ce2e58d4a, 0xe2dba1b4e2d9f8bc, 0xe2cb2425e2bd6edc, 0xe2b68e04e29ab670, 0xe27f0391e275135a, 0xe26de752e24ca24f, 0xe24802a7e242a65a, 0xe230d391e2287df1, 0xe2278bcde21e07c9, 0xe2178906e20bb045, 0xe20a74aee1ee05ce, 0xe1e5d6eee1e4b3a7, 0xe1d29dfee1d1a26f, 0xe1cc5affe1c7b8c2, 0xe1bed464e1b99782, 0xe1b42f0de1b2311b, 0xe1a656d4e1a3f7fd, 0xe19d5211e199675c, 0xe1908a47e1827616], fw [0xe5630cd7e554de1b, 0xe54a6a02e549856e, 0xe5494524e548aa88, 0xe53d7eeae53d4479, 0xe53abc19e53a9aca, 0xe52a1d51e526db66, 0xe524929ce51f0605, 0xe5158dd0e51231cf, 0xe50cd519e5099ca3, 0xe4f9eccfe4f2c75a, 0xe4f1240ee4eec171, 0xe4eb5d14e4eae8ed, 0xe4d67663e4ca85de, 0xe4c8f595e4c1a30a, 0xe4ba06e9e4b1cdc1, 0xe4a40d9ae49c77bb, 0xe49beccfe4989121, 0xe4980269e495f747, 0xe4942446e476d55a, 0xe474e244e46e9a20, 0xe469ebd7e4686035, 0xe45b9d82e4557477, 0xe44da133e438b77d, 0xe4376210e42d1595, 0xe42c5bfde425c28d, 0xe40e0428e3f86d11, 0xe3f858ebe3ef03ca, 0xe3ec1a0de3e4f602, 0xe3db5bcde3cca139, 0xe3c78432e3bc9b01, 0xe3ba4312e3b825b8, 0xe3af8751e3ad6243], fw [0xe725f2cfe71fa1d8, 0xe71ca924e71c84ec, 0xe7110d31e70bde99, 0xe709e0a7e70946fb, 0xe6f2c609e6ed9a73, 0xe6e828d4e6e0b023, 0xe6dbc837e6d913e3, 0xe6d4c26ce6d1ccbf, 0xe6c26ec5e6bad971, 0xe6b386fee6b31f3d, 0xe6a5b62ee6a5446b, 0xe69b7a8be69701f3, 0xe68d3d79e689bfdb, 0xe6862e0ae6826ffd, 0xe6813131e67dd904, 0xe6788f14e66d6dfb, 0xe66a5377e6647601, 0xe6636443e6609773, 0xe6562face6513160, 0xe64f16f8e63c8543, 0xe63c071ce633bdfe, 0xe624932ce623ffeb, 0xe6164b0ae6134195, 0xe601e703e5f8e8c5, 0xe5deb99ae5d94a81, 0xe5d71c25e5d3a0b2, 0xe5cf7e3ae5bc70c6, 0xe5b83be2e5b64da6, 0xe5af27b7e5a8f474, 0xe598495ae595b6c2, 0xe593af4ae58f8ae0, 0xe58a07fde5684d84], fw [0xe9369373e9366bd5, 0xe9307e1fe924f7f2, 0xe924aa02e9110be6, 0xe90a12b6e8fe33af, 0xe8f818ebe8f5322f, 0xe8ddbdd7e8d4e16a, 0xe8cf8809e8cbff43, 0xe8ca7ccee8c03305, 0xe8b595d0e8b57cd8, 0xe8b41b33e8a14cd8, 0xe893e447e8877754, 0xe8872f73e8870903, 0xe883fb12e880fde6, 0xe87e491de8774a16, 0xe873ab83e872270c, 0xe86067dce8597760, 0xe8502b15e842cc81, 0xe83b2b89e8358372, 0xe82e85a0e82e32bc, 0xe82c34cae828d305, 0xe820ee72e8189441, 0xe813d436e8116af1, 0xe80ec431e80b8566, 0xe7fe846be7f5611c, 0xe7f2768ee7d8c77d, 0xe7cbbbe9e7c3e18b, 0xe7aab0c8e7a8282f, 0xe7a354b8e786b7fe, 0xe77ef425e77abb4a, 0xe767c9cee75f6874, 0xe746f51ee73b2aa4, 0xe7328339e72d53f2], fw [0xeb3974d6eb357e86, 0xeb31dabfeb2561c8, 0xeb22fc71eafd198c, 0xeaedd7d4eaeb519f, 0xead7a6a3eacd5dc6, 0xeac8a1d7eac81135, 0xeac7e698eab6dad8, 0xeab4ce5deaaf5483, 0xea9e4fcaea9c51d8, 0xea95c221ea95a154, 0xea934f99ea910b80, 0xea854893ea7ab5a1, 0xea6f13a6ea6c9897, 0xea689375ea5ac9ba, 0xea590ee2ea5710f0, 0xea53e5caea514fa7, 0xea4c5495ea4175f3, 0xea3fd7edea353f48, 0xea32e265ea2fcd49, 0xea2b3974ea16830f, 0xea0d13b9ea02849e, 0xe9ff57cbe9f6cb2e, 0xe9f21ab0e9ebe451, 0xe9eaf8a9e9dc312d, 0xe9d13658e9b807fc, 0xe9b79aa8e9a9b9bd, 0xe9a454e4e973aa86, 0xe971cf16e96dae08, 0xe9644d15e960c037, 0xe95a7728e9510610, 0xe950051ce9437647, 0xe943300fe936fe37], fw [0xed349ad3ed2ab183, 0xed27f22ded2005b5, 0xed1d201aed1a6c74, 0xed040244ed011e2d, 0xecff47bbece3e2eb, 0xece0530decdec9c4, 0xecd88db7ecd3114b, 0xecbf7d34ec98329b, 0xec8b8dffec8afaef, 0xec82d8b7ec7f165f, 0xec7be860ec77713a, 0xec757348ec4fd1cc, 0xec4af2beec3fac9a, 0xec3e6244ec381d3b, 0xec2f35d6ec2a330f, 0xec25ab6cec22d20f, 0xec2079deec13ce41, 0xec08c590ec07c95e, 0xec004f61ebe2f36e, 0xebe26121ebd6c921, 0xebd4e53eebcff19a, 0xebc19e50ebbfd5b1, 0xebab7477ebaaec54, 0xebaa5d35eb9a4129, 0xeb97a90deb90cf6c, 0xeb8c07c6eb86d3d3, 0xeb8574f8eb8415f2, 0xeb7c40b9eb7a2fc4, 0xeb761f4feb714e6c, 0xeb6ae26beb674220, 0xeb4ec9f0eb4a56a6, 0xeb44c67deb4199aa], fw [0xef27bfe5ef266db5, 0xef2238cfef15013d, 0xef13a498ef11e9ba, 0xef0a9904ef089b12, 0xeefd54baeee8ed97, 0xeee5bdfaeed7cb77, 0xeec441c2eec38c51, 0xeebab9e9eeb38f4d, 0xeeaec630eeab93d7, 0xeea9170feea77c70, 0xee9e9aeaee8f58e9, 0xee831dc5ee7be717, 0xee64f246ee58fafb, 0xee562223ee484b22, 0xee443016ee39fce5, 0xee3240f7ee255253, 0xee200fd6ee1e6d12, 0xee19d8cdee182f8a, 0xee06d786ee04b09c, 0xee02618bedff473e, 0xedf31868eded8e49, 0xede20179edda059c, 0xedd0f1e1edcff8c2, 0xedce77c4edcc79d2, 0xedb8f25dedafb049, 0xedacd83aeda5fa9b, 0xeda2e5a2ed85df15, 0xed821c76ed725560, 0xed70576eed6c8451, 0xed68545eed5ff4ca, 0xed52b48ced4a0b3d, 0xed3b3933ed350bc9], fw [0xf10af6fdf109ae84, 0xf0fb8bcff0fb333e, 0xf0f30029f0e7ac56, 0xf0e3af05f0df56b6, 0xf0d80600f0d6080e, 0xf0cda894f0cac1b6, 0xf0c57c2df0ac9637, 0xf0a693e2f08479dd, 0xf07e6994f0712085, 0xf06d4933f04db115, 0xf043aa61f0427bd8, 0xf03e94d2f03c96e0, 0xf033e0a0f030c7e8, 0xf023b206f0216548, 0xf0174ad1f016500f, 0xf00048b4effc7f73, 0xeffa97f3eff08c81, 0xefee08f2efe678fe, 0xefe0dcc9efdce95d, 0xefd4287defd27ae4, 0xefcfc47befb4896a, 0xefb33095efaecd0e, 0xefab9f42efa615b1, 0xef945058ef85a376, 0xef847a5bef7c3ec4, 0xef6c4209ef64393c, 0xef636f4bef61e2fd, 0xef586706ef58443f, 0xef55d7e7ef4f8972, 0xef4ba96aef487c54, 0xef454dcfef3bc257, 0xef32e014ef2f7a34], fw [0xf309b5b7f309757b, 0xf3060eaef304504e, 0xf2f8c59ff2e83ec3, 0xf2e1ad4bf2e0a7ef, 0xf2e00acdf2ccd101, 0xf2bec904f29e6710, 0xf28d931df28b0071, 0xf28abe8cf287529c, 0xf2864d3df284bb20, 0xf27654d0f2706d86, 0xf2694fc5f2615c2b, 0xf25f845ff25c4bb8, 0xf2529997f24e9992, 0xf24ac0d7f243c973, 0xf23d498df23d0df9, 0xf22c4ef4f226eff8, 0xf2253943f2183998, 0xf216aeebf214bcea, 0xf206bf84f204a45d, 0xf2019107f1f34333, 0xf1e925faf1e5e420, 0xf1d00552f1b3e5fa, 0xf1b24e12f1aa3445, 0xf1a89f67f1a03b03, 0xf19fe830f19c8870, 0xf1886d1cf14e5439, 0xf1436bd1f1428a93, 0xf141db04f1331f4b, 0xf130dc47f12a8cad, 0xf128baddf12328f2, 0xf11f796ff11a09d9, 0xf11057b8f10b2c59], fw [0xf4aade0cf4a8e01a, 0xf498134df4916332, 0xf490f628f489fb4e, 0xf484b1eaf479e4a1, 0xf4771625f4744ac4, 0xf46d4c5ff45d1538, 0xf457c819f455eac3, 0xf454bf98f453c591, 0xf4492e4cf447e085, 0xf4458146f43d3c4a, 0xf434e61bf430a717, 0xf41dff2cf4131441, 0xf410053ef409b2d2, 0xf403bf93f400f2d4, 0xf3f89d34f3f50ae0, 0xf3e52e92f3e157d2, 0xf3d99ecff3d25dd1, 0xf3cf7f79f3c5705a, 0xf3bcb955f3b48762, 0xf3b2f284f3b02e03, 0xf3aa7152f3a1c63e, 0xf3958cd2f38d3e8f, 0xf3897ef5f3836102, 0xf3733998f36e90d3, 0xf3649e60f3635714, 0xf361d977f358f0ca, 0xf3515275f346e63c, 0xf3466e1cf337001b, 0xf336860ff32bc1d1, 0xf3214a41f31cff30, 0xf31a9b4ff31933e3, 0xf3124731f30efc82], fw [0xf6784b08f6764d16, 0xf66b3748f65a0fa2, 0xf656f54df6569cab, 0xf64647eef63d90c3, 0xf63ce05df63b4b96, 0xf6321c47f62eb9b6, 0xf62a1f16f628fbc3, 0xf6238668f623705d, 0xf617236af60cbdf5, 0xf601cbfcf600081e, 0xf5f9514bf5e9d30a, 0xf5de8c53f5da552c, 0xf5d3b1f8f5cdc95f, 0xf5c553dff5b5f54b, 0xf5af9977f5ad72c6, 0xf58f1110f58e4113, 0xf58a2651f580af92, 0xf57d9eb1f57af1e6, 0xf57a1a6cf56fd71f, 0xf56faeccf56332b7, 0xf5603ff1f5460172, 0xf5459572f5329ea6, 0xf5283b9ef5255597, 0xf51a5f3ff5185f61, 0xf513db18f50f7732, 0xf507b0b0f4f6c941, 0xf4f53463f4f03298, 0xf4e78649f4ce3d3a, 0xf4cd39dff4ca7c16, 0xf4be67c1f4bda185, 0xf4ba46e1f4b51d80, 0xf4b40587f4adc37f], fw [0xf80ac71df806864e, 0xf8021783f7fc78b3, 0xf7f73d68f7f632da, 0xf7f53f76f7ecbe00, 0xf7e2b00cf7ddf1be, 0xf7dd7e2ff7db931e, 0xf7d7f217f7d6b501, 0xf7cf9816f7c85383, 0xf7b61e1df7aad6a8, 0xf7a044a4f79def89, 0xf79d533bf79c3abc, 0xf797a9abf78f913e, 0xf78dd2f8f78283c6, 0xf770fb95f7698620, 0xf764d900f761fc4e, 0xf75b879bf7571b23, 0xf756f109f755671b, 0xf752febcf74d86cd, 0xf7470655f745d914, 0xf741b5d4f7122007, 0xf70e2dcef701ead2, 0xf6f946fbf6f26eda, 0xf6ef454ef6ef20b9, 0xf6e673d2f6e366be, 0xf6dfb73ef6d3f8e9, 0xf6d34fd8f6c9d153, 0xf6c7c115f6bd9f94, 0xf6bc759bf6ba6bdf, 0xf6a21902f696316f, 0xf690efb2f68f1654, 0xf68bd4bdf68b3356, 0xf687d751f684e03b], fw [0xf9ba2afcf9b4a2df, 0xf9b490aff9b2f9a5, 0xf9b164c7f98ee124, 0xf984368bf97d987a, 0xf974f2cdf972dca1, 0xf96e4557f966f19b, 0xf96642caf956d741, 0xf950674df92effdf, 0xf92cba37f91dd4fd, 0xf91af3c9f918a242, 0xf916d2b5f90b0e0e, 0xf904198cf9009923, 0xf8ff911af8fd4e59, 0xf8fd2843f8fb03b8, 0xf8f78459f8f58667, 0xf8ecfd37f8e9bcf3, 0xf8e28683f8ddfa5f, 0xf8da5b81f8d6b6bb, 0xf8d5dcbdf8d51284, 0xf8d1f801f8ccacd5, 0xf8c824a1f8c6b944, 0xf8b4709af8b2db39, 0xf8b03608f88f5903, 0xf88791c9f87c4e78, 0xf879ae56f87841a8, 0xf8724ed0f871c307, 0xf86c2797f867a310, 0xf8667643f8613994, 0xf85e5caef858a052, 0xf85461e6f82a834b, 0xf8268f4af821f91d, 0xf81f3e3df8187d0e], fw [0xfb42a7a9fb397b80, 0xfb36a63ffb34a128, 0xfb30b516fb2f9e61, 0xfb295cfafb2837c0, 0xfb231c8afb2162b6, 0xfb211e98faf7d9f9, 0xfaf6f431faf31ec4, 0xfaee7537fae9a583, 0xfae1e015fad94578, 0xfabfda59fab9f2c1, 0xfaaf4701faae1a34, 0xfaa8dd85faa88d50, 0xfaa349b9faa047d0, 0xfa9f2b10fa9bb3e6, 0xfa988620fa8d8080, 0xfa86d79afa8226ee, 0xfa816f78fa7cf968, 0xfa7bd7edfa755792, 0xfa721525fa69a4d7, 0xfa64fb9cfa5ae421, 0xfa561859fa4f141a, 0xfa4aa7eefa49bb74, 0xfa48e5a3fa3f9038, 0xfa3e7f7afa31935e, 0xfa263295fa203c3e, 0xfa1e48b9fa1bdb92, 0xfa1af3b6fa0ec916, 0xfa082819f9f67048, 0xf9f3eec8f9ed6bdb, 0xf9df4d9cf9daee65, 0xf9d52be7f9cf3c45, 0xf9c764b0f9c222f2], fw [0xfcdac0d7fcc62fe0, 0xfcc51838fcbddbd0, 0xfcbb6282fcb3a128, 0xfcb01840fcaa2fa7, 0xfc9d7d09fc99950d, 0xfc990027fc93fd24, 0xfc8e3250fc8b34ab, 0xfc898bc3fc8677a7, 0xfc85013cfc7952bd, 0xfc7660cefc61826f, 0xfc578108fc5724fb, 0xfc544496fc52a036, 0xfc49d23dfc49aebf, 0xfc393927fc3711d3, 0xfc3560a3fc26996e, 0xfc20ee19fc1e6c51, 0xfc1d3e96fc1c89a5, 0xfc1bd9a1fc15eb08, 0xfc14fd94fc0d2a58, 0xfc0bacbbfc06e2dc, 0xfc01bf54fbfc34a0, 0xfbf82e55fbea0eca, 0xfbe682f5fbe16cef, 0xfbdcf793fbd68515, 0xfbd59515fbd48723, 0xfbd3ffd7fbce0c76, 0xfbbfa202fbb1b7bf, 0xfbae958cfbae5338, 0xfba718f8fba298e3, 0xfb9fec2dfb71b0d6, 0xfb53cb7ffb537c6d, 0xfb450237fb43c9c9], fw [0xfe55be66fe52e78e, 0xfe45ec68fe3fd246, 0xfe3be0a4fe2b27d9, 0xfe2749e1fe24ee04, 0xfe249b84fe241ee5, 0xfe1bb608fe1ba3c8, 0xfe0fefe6fe0d05fb, 0xfdfeafeefdfe3400, 0xfdfa2f99fdf2f1fe, 0xfde4d155fde06d13, 0xfdd8a5fbfdcf28db, 0xfdcc3715fdc88d7f, 0xfdc14ecdfdbe3fd5, 0xfdbc96bbfdba363b, 0xfdb6da5ffdb4fa64, 0xfdaf2af3fd9fb169, 0xfd9ba916fd8b6ee1, 0xfd8a4b9afd7cbc80, 0xfd7c2825fd74f1b5, 0xfd6786b4fd639078, 0xfd605190fd5cb6b1, 0xfd5489d4fd4c5eb9, 0xfd49f936fd3bc169, 0xfd34d22ffd2cd4d6, 0xfd274c50fd2193db, 0xfd20e969fd1eb736, 0xfd1e6f83fd1946a5, 0xfd0a1496fd06e87c, 0xfcf99f6dfcf3f99e, 0xfcf389b2fcf32352, 0xfcf0fae8fcee2594, 0xfcedcb4bfcdd18e0], fw [0xfff5088affe68404, 0xffd1d0bdffc62e1c, 0xffbf4d81ffbebc11, 0xffb5a167ffa8d4f8, 0xffa7f581ffa35d88, 0xff9c4471ff8b72e5, 0xff867093ff8621cd, 0xff7e6b56ff78d8be, 0xff7756a3ff7478c7, 0xff6d47afff6ccbd0, 0xff698bc0ff665b27, 0xff51abd9ff4e294f, 0xff34ca3cff250d14, 0xff1ee0eeff12511b, 0xff0e78f4ff0cbc29, 0xfefb9e39fefa64a6, 0xfef565bbfef31135, 0xfef21fa4feedb292, 0xfeed7ddcfee6b3a1, 0xfee48e9ffedfe852, 0xfedc51f3fed3f25a, 0xfed12fb4fec48f30, 0xfec0f6aefebfc0b2, 0xfeb6d141feac23cc, 0xfea10ca6fe942a68, 0xfe927982fe895f0b, 0xfe873cf0fe867e82, 0xfe85dadcfe849104, 0xfe7d853cfe792dd6, 0xfe779ca3fe76b774, 0xfe7381d2fe7368a1, 0xfe6a3940fe60f915], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffd826a]]
def HTl7 : List ℕ := [fw [0xae8064c0ab59cb3, 0xa6dcf570a0a8a3e, 0x9a14cb0099832b4, 0x915961f09141c17, 0x8e2136008af0e70, 0x88be2d108446b03, 0x7cf241407c5ea2c, 0x7b2d49507a07e13, 0x748292306ef8edd, 0x68726200679d05d, 0x62d128006159810, 0x5b2e3fe05847447, 0x5807b35056cef6c, 0x5451f2404d35f40, 0x4c14f2904b49e2f, 0x4a1147a049f1688, 0x49c9849046a2f80, 0x43a88f40426ff3f, 0x425014d0418e913, 0x36b6fe9035ed29b, 0x2bac7f102b1f552, 0x2979547027f237b, 0x27d890a02597089, 0x24326770210cf12, 0x20373cf01fd455d, 0x1fb476b01f99cb3, 0x1df5b4e01da1177, 0x1d14522016cb10a, 0x11e6ae1011b9650, 0xdbce5e00be5b6a, 0xa89d0b006bc2db, 0x54a9f10001da31], fw [0x17a6ba5b174fd262, 0x16f26d3c163f01ee, 0x163b1ae816391cf6, 0x16326c72163066b6, 0x15fcc3aa15f90589, 0x15ed129715b10f80, 0x15148b5f13fee7a1, 0x13ea145f13de878f, 0x13cc7ed813cc3c23, 0x13cafdda13c8ffe8, 0x135226e813247843, 0x131544a712d12564, 0x12cf97611294b8b1, 0x127f5ecd127288e3, 0x122e082e11f873a8, 0x11f270ec11df7984, 0x11dee73711a7726a, 0x118d5582118359e9, 0x1144e3ea11286d06, 0x10ea5dea10e94ad8, 0x10e5a12310d42cb9, 0x106822f9104d5b48, 0xfceb9c60fc9aba6, 0xf33844d0ed6843e, 0xeb0a1490e73d02c, 0xe5c97c20e55fd76, 0xdd54d930d73737e, 0xcf0d3690cce52d5, 0xcc5ab6a0cc0503f, 0xcb573480c8de776, 0xbed18360b8c10f6, 0xb5bc0080b2fb1ee], fw [0x2290833a2235bf3d, 0x2231e6b92230fde4, 0x221d742f221183aa, 0x21e694e021d30b2b, 0x21d10d39219c7243, 0x2195b87f21846c3a, 0x21520371213a4129, 0x2136019620f9e2d4, 0x20f5ecac20f4600f, 0x20efa4da20cecc20, 0x20aaa04a2076d921, 0x20662d1a204b9a30, 0x203b0590202e1974, 0x2010be901faf7fbb, 0x1f8b673a1f60d5d5, 0x1f17cdbf1f1358cb, 0x1ec4aab71dc44813, 0x1cfd5bb41cbf042a, 0x1c885ad31c816651, 0x1c74d11e1c72d32c, 0x1c5322c11c1cbb17, 0x1c15d92a1af34f57, 0x1ac3dda81abaedd7, 0x1aa764221aa56630, 0x1a599b4e1a5145ae, 0x1a39c2601a2d2d2d, 0x19b10d781986050b, 0x191689331915b9f9, 0x190d02ce1900d664, 0x18ffe30518878687, 0x1883d8b21838f6a6, 0x1816bec11813df9a], fw [0x32b6d4eb328fccc2, 0x32359263321179e2, 0x31f4c14b31f40852, 0x314c6e1f3128559e, 0x30fe32d430985041, 0x306193252fbc9bba, 0x2fb76b522fa47f94, 0x2f9aa6c62f6ea59c, 0x2f5f3dab2f3c3cd3, 0x2ecf6ae82ea5873a, 0x2e7a1d172e752973, 0x2e50ac502e2aacd1, 0x2e0c79f92dd11ec9, 0x2b9ff8c72b656ade, 0x2b5acda92b103354, 0x2a8ffa7f2a464587, 0x29d8a75a29d28bcb, 0x298fb84e291dc6ed, 0x29089c1c28e13ef5, 0x2878d88b28679356, 0x2861a89f282f3fd6, 0x27a0a6f72768609a, 0x273dc8fa273b85b5, 0x2735f7d1272c689c, 0x27000b9e26d9ba98, 0x268a2ddb25be47e2, 0x252c3ef424cdb5ca, 0x246cf09b2427adef, 0x23982f2c23823126, 0x2348e4cf231e19f1, 0x23036e9222f62583, 0x22ebabc5229c7e42], fw [0x3e47d0bc3da1a4b4, 0x3d4881923d13bc62, 0x3d027d023ceef34d, 0x3cecf55b3c8597c5, 0x3c5f62d53c532efc, 0x3c4a96ec3c1687de, 0x3bffa1b03bfc213a, 0x3be251843bc02ba2, 0x3bbb582b3b9cbc32, 0x3b79ed723b6bebd0, 0x3b1ec2e03b039487, 0x3afdd82b3ae7bb47, 0x3acd3dd23acb67dd, 0x3aa74f5c3a37f8b4, 0x3a34c91739fe9703, 0x39fa9ef4399e7ed4, 0x3962d76d39310c96, 0x391d82e1391b84ef, 0x385b92f4382f5e2a, 0x37c2e0bc37b912f1, 0x3776f0263762d95e, 0x3744875d36f9f771, 0x36d5def0369dd50d, 0x363f2f793627b4a5, 0x35fe5d2435b55584, 0x359b5fb2346ca788, 0x34591dd334571fe1, 0x340a9cb733d61420, 0x33b5132933848e8f, 0x33838344337d3dd9, 0x337b3fe7336ff98f, 0x336dfb9d33167856], fw [0x48990453484a6562, 0x4848aa8a48383bd6, 0x47cbe8f347a99331, 0x4780f24b474e8982, 0x46eef74a46b5cb47, 0x4654beb645dc8b9d, 0x45a9ef3e458819e3, 0x4528490045006fe4, 0x44d9d2e5446e2756, 0x4467ad5f442359a6, 0x43e8968643d457d9, 0x43c3a2b543c0ce24, 0x43bed0324384457c, 0x437d90c1430df88d, 0x430d6b7a42f9e1c5, 0x42f7e3d342dcde15, 0x42db8fc442b8913d, 0x429b2138422a923c, 0x41e39610419d42b4, 0x418beb7a41792a33, 0x41662e87414c9e46, 0x41416df8412e60a8, 0x4122bd15411cd47c, 0x40d6565540ca25dd, 0x40c6549c40b23dd4, 0x4093ebd3407460b4, 0x402d6a7f3fcb2b46, 0x3fc621423fac2055, 0x3f1e8a963ef97c6f, 0x3ef110383edc49ac, 0x3ed31b513eb26231, 0x3eb0e4943e7accee], fw [0x53cda4da53c4c1d6, 0x5350388553087151, 0x52ebf5cd5278fc88, 0x5267144152496b67, 0x5225096e520d9308, 0x51fee74d51f2259c, 0x5192428d5145e568, 0x5140f7a550ff88af, 0x50cb562e505349a9, 0x4ffeb5c64fd52d6b, 0x4fb166824f654197, 0x4f5aab1c4ef953b4, 0x4ef148eb4eaff3ef, 0x4dd41c084dcc9422, 0x4db711d54d527ee7, 0x4d13072b4d0be9ee, 0x4c904e014c1e89c1, 0x4c1a1af64bf0e110, 0x4bce57a84bbacdf3, 0x4bb8d0014b6233ad, 0x4b61f1084b28c505, 0x4b0dc72e4af014f4, 0x4aeb534b4ac7e3db, 0x4ac067b64abc52cc, 0x4ab896dd4a5bc746, 0x4a4f6b984a3cbdaf, 0x4a24c1684a074e06, 0x49f2589f49e9db12, 0x49aaac2d49974283, 0x49887f3949784364, 0x497654fe49732a02, 0x491a8fbc48d24a54], fw [0x5f2b94b55f248531, 0x5f1a08f25f180b00, 0x5f160d0e5edc8f28, 0x5ecb6a015e9eb252, 0x5e9a189e5e6c2a08, 0x5e66fe1e5e249d17, 0x5d892e035d82daeb, 0x5d3ce2d35d0a0737, 0x5cf67d825cf47f90, 0x5ceb02625ce5eeb6, 0x5cd265015cd0670f, 0x5bfae3355be60dff, 0x5b418a125aee102c, 0x5ae8fa8e5ae5f59c, 0x5ad2f2125aaed991, 0x5a9430e05a797a4b, 0x5a15dd925a06816f, 0x59ffac61598c425c, 0x59667259594eaac8, 0x594c2a6a59298b0e, 0x591c41ff58e775a1, 0x5888ec77585e48de, 0x5857c08058149d93, 0x5812708f57fee6da, 0x57ddab4557dc20f1, 0x57d0a2f257b78bf3, 0x5787e97757157ea1, 0x5700cd3b569b6966, 0x567173f755f75ebc, 0x55b3f16355a70c22, 0x557812e255404586, 0x55193c4d5471af84], fw [0x6b9a47916afe8ad3, 0x6afbf0ae6af88f49, 0x6ae505946ac7f1eb, 0x6ab1e8a56aa3d96a, 0x6a9fa8b76a4cb92c, 0x6a1fdfb769c29a77, 0x699382bf68d74de1, 0x68cc91bd68b5174e, 0x687f4c3067870362, 0x6781a9e067605462, 0x6756b81967244f50, 0x6723fcd56721fee3, 0x66d1af0366631c93, 0x663f680165bc301b, 0x65ace5f965a8a666, 0x65a6a87465a050c6, 0x659b5d5764af5e61, 0x649ff6de644fe17c, 0x6425e1a363d2e3ca, 0x63b55da0639eea88, 0x63851af663654208, 0x636102756304e54b, 0x62ea305362b7e8d6, 0x622c560c61fc27c1, 0x61f87e0c61f0fc77, 0x61d1c40861c61543, 0x61a2e5e8615565ea, 0x615474f461001a98, 0x602b11106013ef2e, 0x5ff8a8475fb458dc, 0x5f669a905f649c9e, 0x5f411c5c5f2d92a7], fw [0x7aa646867a7101f4, 0x79dccac179cc958c, 0x79aa61f878f3a67d, 0x78c13db478295e03, 0x77aaacdd77a8aeeb, 0x770921bb76726ef6, 0x76359d9676327d8e, 0x75f6518475b10013, 0x7589b7317508ba1b, 0x74d3ce0f74bdeded, 0x74bbe86574a501fa, 0x7460e2b774247604, 0x7402463673e8a12c, 0x73c9e03e73a36aa8, 0x738830fb737a1acf, 0x7313e19e72fb904f, 0x728cd41271acb7f3, 0x715e7719715968f9, 0x709c1dd2706948a2, 0x6faaf3396faa8f12, 0x6f6d1c4e6ee93b45, 0x6ed9f98d6ed18f01, 0x6e5e10286e58ba50, 0x6e5568bd6e45309b, 0x6e4332a96de1eb82, 0x6dc89bb26d7cd589, 0x6d4a19dc6d1bce49, 0x6cff07106ceb7d5b, 0x6ce97f696cc3aed4, 0x6cb5a3636c77c39f, 0x6c4999996c3743da, 0x6c21a52b6bfd8caa], fw [0x85b76b428549ce30, 0x8540590c84cc7d79, 0x84c7f01284b1e285, 0x849fc11884976b78, 0x848734688436ff68, 0x83807b8f837e7d9d, 0x833b73fe832c2f96, 0x8323896483081e09, 0x82cc84e682c9fe7c, 0x828e57158285a9ff, 0x8272a03b82490289, 0x82476dab82403772, 0x823f0947823105e1, 0x81f5ea6d81d2da8e, 0x81d1ed8f81adfc2e, 0x8187cacf8147e19d, 0x810db59480e49299, 0x805e487b8054f654, 0x800307807fe74a98, 0x7f9edf5c7ee3fbb2, 0x7ea12fcf7e6ec706, 0x7e254bc77e24ad59, 0x7e1123a47e0f25b2, 0x7e0d52637d849d7b, 0x7d77d7e97d705844, 0x7cdd30887cc432ef, 0x7cbf48227c9b7937, 0x7c7a8a0d7c73b382, 0x7c16a5047bed9834, 0x7bd0a9037bc97fb3, 0x7bc1cab57b55a91c, 0x7b15c25e7abcf1c4], fw [0x936edbf3932a898e, 0x932267dd931b20b9, 0x92986af292280d94, 0x9198b632913e7ae1, 0x91343ce7910c1218, 0x90d1c9d390b1b42f, 0x90a59f53906385e0, 0x8fd398808f720431, 0x8f635d748ef7eef6, 0x8ee9ccb78ebf52ca, 0x8e675bc38e56bbab, 0x8e53c8a88e1be1ef, 0x8e1af6698d6d9767, 0x8d3c4b4d8cec4dcc, 0x8cd534f38cd42ee7, 0x8cce35148c25616d, 0x8c1fb7d28c085831, 0x8be2980d8bd602da, 0x8b91ed088b8d437b, 0x8b03c9e08aede25e, 0x8ac6db5b8a60f136, 0x89f5a58589db2518, 0x8965878889447b12, 0x8912124988bc25ef, 0x887d8eb3885b3b56, 0x884b25ea880fc9d9, 0x876bbf2f8726a595, 0x86f56aef86f1a9f4, 0x86cd87fa86981f8f, 0x8674013a86361a9e, 0x86297d50861a72f5, 0x8613976585e463b6], fw [0x9f5b9b2b9f52c975, 0x9f3f7bd39edb2c10, 0x9eb9c1809ea59fb2, 0x9e9bed919e2f381a, 0x9e25e4149de2d0fd, 0x9dbe6bfc9d91569f, 0x9d8bde8d9d8b2d70, 0x9d720ed79d504e84, 0x9cf77f9d9cedd5b1, 0x9cde26ab9c88f65a, 0x9c7bb82d9c2a30c3, 0x9c0ee11f9bfa8e47, 0x9bc592be9b9293e9, 0x9b1a72549af81a2a, 0x99e5273d99b2ea56, 0x99935f379992b601, 0x995b8773991c6545, 0x98943ada9888af65, 0x984629ad97f891ef, 0x978e1a77978aeda4, 0x977a4ebb97777a2a, 0x976b46659767c706, 0x9700398096fd64ef, 0x96ec912596b4bf14, 0x96b08dcb9695a88f, 0x966cbb609635384b, 0x96130d2d959a5a0a, 0x95912da195722d7f, 0x956e4bec94e64d9b, 0x94d67f9e94ca4142, 0x94580037943eb516, 0x94325b4793847e9e], fw [0xaace6590aaaa4d0f, 0xaa281ffda9de360f, 0xa9ae0ac2a93f6ed6, 0xa93d4d98a933f587, 0xa87eb49da859124f, 0xa845889aa8438aa8, 0xa82ac0e9a7a48b8f, 0xa78450e0a745c0d5, 0xa70a3ba5a7092e53, 0xa6a4381ba688e432, 0xa6699038a621fd2a, 0xa5fde4a9a5b86bcb, 0xa57853d9a56728f7, 0xa52bda7da5118da7, 0xa4e081c3a4d34cf6, 0xa4b13f95a49db5e0, 0xa49bb7eea47ed6cc, 0xa46b4d17a4694f25, 0xa4198fd4a3bfb088, 0xa3ba4f8fa3115722, 0xa2f8c429a2d12b4b, 0xa29741e7a27a2a70, 0xa25611efa247c1a7, 0xa223a926a1b46c1f, 0xa18f556ca1401d3b, 0xa13e885da135a114, 0xa0c9b331a0c295f4, 0xa07e3a15a06d8805, 0xa069df5ba04f9df6, 0x9feb1a389fb7e4cd, 0x9fa244c49f903a36, 0x9f7179f99f66532a], fw [0xb511a58fb4eabdeb, 0xb4ba8fd0b4b6c69e, 0xb4ac456cb45cb2fe, 0xb3dd684db3c8dd89, 0xb39674c0b3808e74, 0xb37484bfb362f3be, 0xb35d09ebb335cfc8, 0xb321ffe0b2ee1a1f, 0xb2e43eadb2d0b4f8, 0xb2ceb706b2c80d8d, 0xb28f4602b26f2a49, 0xb25b1381b23cc180, 0xb23b4082b1a1fcce, 0xb18e7319b18c7527, 0xb17031efb13fd428, 0xb0fdf224b0ea686f, 0xb0e86a7db0ad2988, 0xb0891107b056afe4, 0xaffc4e16aff39c91, 0xaf6ae7a9af63d95b, 0xaf4e0b5faf46cf28, 0xaed4260eaec6dcff, 0xaebb61dfaea2c47e, 0xae25785ead8d7005, 0xad809e63ad4ae35a, 0xad057ab5acf1f100, 0xaceff30eaca3fae2, 0xac719219ac502509, 0xac14f4e4abe3687e, 0xabb9b057abb2dfba, 0xab57cceeab2c5354, 0xab1c7c1faaf9ea8b], fw [0xbfb45a6abfa6443e, 0xbf5fe782bf580d84, 0xbf2c750bbf2a0d8a, 0xbf18eb56bf16ed64, 0xbf1541a1bf12983e, 0xbebbdcd8beab4838, 0xbe98fb02be8754e8, 0xbe84bd04be6b0c6c, 0xbe40e946be3ea51f, 0xbdfba9e2bd8aa088, 0xbd2e485fbcf55fe6, 0xbcd14765bcc8eec6, 0xbcb56511bc1d18a9, 0xbbe82d96bb83c1b3, 0xbb5f96c7bb1bffaf, 0xbafa08dfbae513c6, 0xbac36569b9d5a9a2, 0xb9baed0bb9a22de2, 0xb98ea42db95f526c, 0xb952095db92b307f, 0xb917a6cab915a8d8, 0xb8d7f422b89d6fd5, 0xb81d108db78c5515, 0xb77905e3b770b043, 0xb723c888b6fb3aab, 0xb6f41b5ab6ebdd7f, 0xb6d002d9b6ae3a40, 0xb670faa1b65d70ec, 0xb647e88eb645ea9c, 0xb63aa444b61da5ed, 0xb616fd03b6043936, 0xb5d01e91b5a5b00c], fw [0xcd3fad90cd076864, 0xccea5fbfccc0eef8, 0xcc7cbca1cc57af3e, 0xcc5175facc40ffb3, 0xcbf6bd22cbe90bb2, 0xcb63af08cb57db6f, 0xca4c5b95c98ce060, 0xc97b0c5ac9790e68, 0xc8b3f9d7c8a73652, 0xc8a18448c842ce73, 0xc8256a3ac7cb1a99, 0xc7bfe304c7bc6c4c, 0xc78e0995c75a16ae, 0xc7502d01c73ca34c, 0xc73aa55ac7325814, 0xc721db9bc71f3058, 0xc6e91b33c6e00173, 0xc68b78d9c64933d0, 0xc6438018c5c48c7a, 0xc5a788cac57fbaa8, 0xc52ea7dbc51917dc, 0xc5013e39c4f4ff5b, 0xc4e4411bc4e109c9, 0xc4b64791c3ee7298, 0xc394d092c36267c9, 0xc1fbdca1c181c766, 0xc175aa33c14577a3, 0xc100c5e2c0b99ac2, 0xc0a78479c0a22961, 0xc0434dd3c02e6fa5, 0xc02c87c4c0159018, 0xbfe0981abfb99e02], fw [0xdae1c3a5da56b179, 0xda0cfedad9e02956, 0xd9ddf7d2d9dd33d7, 0xd9b91b56d966141b, 0xd928238bd9179204, 0xd904b65cd8f70512, 0xd8e6637dd8e30a68, 0xd8a50bbfd87cefd7, 0xd86ae19cd80ec17c, 0xd8022c49d7c55ae9, 0xd78dc589d73c5a39, 0xd69a0865d68bbdaa, 0xd684000ed667caf5, 0xd65335f5d5d31c06, 0xd5462198d50e17b5, 0xd509d822d5079c7f, 0xd4d6d52dd40f68c4, 0xd2c9607bd1e03c37, 0xd1c7cfaad125c601, 0xd10564c1d0858dcb, 0xd081bc8ad0614c54, 0xcfe18321cfc82d8e, 0xcfc39f37cfb2355b, 0xcf989846cf585905, 0xcf513070cee93476, 0xced9d72fce91bddb, 0xce8fa79fce8ec463, 0xce8578a8ce7b3aae, 0xce793cbcce441e81, 0xce4412ffce42208f, 0xce3df117cdd7126c, 0xcdcb40c0cdcad17c], fw [0xe90a12b6e8cdc46c, 0xe880ed48e873511b, 0xe820ee72e806d80d, 0xe7e36caae7c76d39, 0xe7aab0c8e7a354b8, 0xe6dbc837e6a40a8a, 0xe634d7cfe633bdfe, 0xe601e703e5dd1e2b, 0xe59bcda3e3f6e3d7, 0xe3e4f602e3a2afd3, 0xe2d9f8bce28f5cbb, 0xe275fed0e246500f, 0xe23110cce1fbe995, 0xe1f83d5ce1ee05ce, 0xe1e4b3a7e1e2b5b5, 0xe1b42f0de1a3f7fd, 0xe16a246de12576eb, 0xe0b66d4cdfe96cdb, 0xdfd22fb3dfc12837, 0xdfb5091adf9d0fb6, 0xdf8f63d0df2dd352, 0xdf22807cdf07953c, 0xdf07194edee4a35c, 0xdea48e64de940834, 0xde2a7929de100608, 0xdde6d0eddda66257, 0xdd8ecd3edd606656, 0xdd22a4d9dd21273c, 0xdc4caf17dc311d0e, 0xdc1448fcdc00bf47, 0xdbfec155dba8b004, 0xdba2361ddb5f35f5], fw [0xf628fbc3f627ce9b, 0xf61d70a8f5b50b29, 0xf4de5f62f4ba46e1, 0xf4aade0cf484b1ea, 0xf3897ef5f292f571, 0xf2759deef2433525, 0xf206cce8f1f34333, 0xf1f14541f1b3e5fa, 0xf19fe830f1710842, 0xf1456449f141d976, 0xf10fdb50f10ebcf3, 0xf0fb333ef0f9354c, 0xf0cac1b6f0c7c43b, 0xf0ac9637f079961d, 0xefe678feefcfb7c3, 0xefb62810efb463da, 0xefab9f42ef7c3ec4, 0xef738a67ef266db5, 0xeefd54baeec38c51, 0xee9e0a59ee64f246, 0xee394e3cedce77c4, 0xedc93588edc69b63, 0xedb8f25ded96ccbf, 0xed725560ec77713a, 0xeb6ae26beb2be6f0, 0xeb2561c8ea6a0805, 0xea590ee2ea2b109b, 0xea2162cee9fe825e, 0xe9eefa05e9eaf8a9, 0xe9e8fab7e9d233b0, 0xe9bc913ce9644d15, 0xe947d9a7e9382683], fw [0xff492595ff0cbc29, 0xfed12fb4fec2507d, 0xfe9b53b8fe873cf0, 0xfe68eaeffe2053d1, 0xfe1ba3c8fde55461, 0xfd9dd54ffd908846, 0xfd8a4b9afd884da8, 0xfd20e969fce9bdd5, 0xfcaa2fa7fc614f70, 0xfbfc34a0fbd68515, 0xfbae958cfbae5338, 0xfb9d3f80fb66c02a, 0xfb56315efb482add, 0xfb42a7a9fb40a9b7, 0xfb34a128fb231c8a, 0xfaf7d9f9fac9d90e, 0xfab9f2c1faae1a34, 0xfa49bb74fa1edabc, 0xfa15e817f91f1c39, 0xf91af3c9f9162052, 0xf8fb03b8f8f78459, 0xf8e9bcf3f881e0a7, 0xf87c4e78f871c307, 0xf85461e6f821f91d, 0xf7fc78b3f7f73d68, 0xf7c85383f7bc6d12, 0xf7aad6a8f7571b23, 0xf7157487f7122007, 0xf701ead2f6ffece0, 0xf6dfb73ef6784b08, 0xf6766302f66e155d, 0xf6540be8f63bac94], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffe9fc9c, 0xffd9b9e8ffc4b79c, 0xffb5a167ffa7f581, 0xff665b27ff4e294f]]
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd8a4b9a, 0xfb42a7a9f701ead2, 0xf1f34333e9eaf8a9, 0xe1e4b3a7dc00bf47, 0xce7b3aaec73ca34c, 0xbf18eb56b917a6ca, 0xb2d0b4f8b18e7319, 0xb0ea686facf1f100, 0xa845889aa49db5e0, 0xa46b4d177e1123a4, 0x6e45309b6ceb7d5b, 0x65a8a6665f2d92a7, 0x5f1a08f25f180b00, 0x5cf67d825cd26501, 0x4bbacdf343c0ce24, 0x42f9e1c53ceef34d, 0x391d82e134591dd3, 0x336ff98f21d30b2b, 0x1c74d11e1aa76422, 0x13cafdda04a1147a, 0x426ff3f01fd455d]]
def NB : ℕ → ℕ
  | 3 => 1
  | 4 => 23
  | 5 => 153
  | 6 => 148
  | 7 => 22
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 3 => 0x3ce2e5cc
  | 4 => fw [0xfa027b9f, 0xee04baaee294ee37, 0xd6ecc91acc1ab90c, 0xbf261f2fb29c2a13, 0xa75091f59d2e8fb5, 0x93e820be89bf9d9d, 0x7fb88388736db1fc, 0x69c213665d65ec6f, 0x518e937a46413b88, 0x3a9c5f8c2dc26c09, 0x24535b46186b8b4e, 0xb23ccde000786a3]
  | 5 => fw [0xff42119f, 0xfd9daa17fbdd4a13, 0xfa4eb663f8c2d9ff, 0xf709e12ff5890407, 0xf37fb74df2200070, 0xf03e94d2eeaf538c, 0xed233ac4eb716870, 0xea1e1ca6e8369776, 0xe66dd8e7e4c58461, 0xe35231b1e17638c9, 0xdf48990eddafa278, 0xdc162b22da3bd08a, 0xd89a2034d702beb8, 0xd592dbced4114251, 0xd1f52952d0a597c4, 0xcf01067dcd8f4adf, 0xcc071165ca252654, 0xc89c5209c6fe3939, 0xc53c1360c39c0968, 0xc1c967a6bfde61c5, 0xbe2ea9d4bc38a4ef, 0xbaa07e7ab8d75466, 0xb7483407b5d01e91, 0xb404330ab219828f, 0xb02ac0edae4a82ea, 0xac830f41aaf73cd6, 0xa937627ba78da674, 0xa5616b90a36790d5, 0xa1b4f72c9fee84d2, 0x9e5b38569cc7f3ad, 0x9b154961995c4f42, 0x97bfa0cc961f5036, 0x9456bd2992e1f44f, 0x918267e48f7d2a05, 0x8daf373e8c1955a2, 0x8a6af99588e6396f, 0x86e0bf00856cb792, 0x83c70e428205e4c6, 0x80363e3f7e33fd17, 0x7c63cf9d7acfbdad, 0x7939eee377fcaf35, 0x7683210675060a54, 0x7350bf447191eee7, 0x6ff6d2ca6e70df6b, 0x6cfb7db66b8c313f, 0x6a2556d46814a048, 0x66a5323a65476b09, 0x63ba2ef261f8c9d4, 0x603d92415e8f2af7, 0x5cad91a15affe0fe, 0x5951075b57ab8f2a, 0x561df8b354c3fae6, 0x52c01fdd5112d662, 0x4fa259884e27eff3, 0x4c7ed0ac4a6ba794, 0x48d48a544729724e, 0x459716d943c5e5a5, 0x41e64f1d404ab09f, 0x3e520e7b3c7b878e, 0x3adb577d392447df, 0x37b9e33f3648edc8, 0x34b6e99132f53395, 0x316ab9772fa618f5, 0x2df3feb12bee71c4, 0x2a56f79728b33cfc, 0x26fc45b12525df98, 0x23198154217ab450, 0x20151e6e1e151832, 0x1c51b7661ac41007, 0x19665d7117d8c4e4, 0x15c9f7ee1458009e, 0x12ff26f4113e1e03, 0xf7f3c760dc356c9, 0xc0a8b390a182aff, 0x858532906bf1ffd, 0x53409e803930786, 0x1f7b45c0000fac0]
  | 6 => fw [0xfffd826afe60f915, 0xfcdd18e0fb43c9c9, 0xf9c222f2f8187d0e, 0xf684e03bf4adc37f, 0xf30efc82f10b2c59, 0xef2f7a34ed350bc9, 0xeb4199aae936fe37, 0xe72d53f2e5684d84, 0xe3ad6243e1827616, 0xdfd2aa37de32d500, 0xdcd86937dac38923, 0xd8f806e5d7700272, 0xd5dea0d9d43278cc, 0xd27771a7d0cadd90, 0xcee953c2cd323271, 0xcb463f91c900cea9, 0xc7601896c5650f95, 0xc3d9019bc2072b88, 0xc01d41a1be8754e8, 0xbd3bd6a7bbc2266b, 0xba19c899b86e33d0, 0xb6905031b52c52fd, 0xb3809c61b1f2ee6f, 0xb094dc8faecab332, 0xad06676eab293ff0, 0xa9580be8a7908fe6, 0xa5272b64a32fc7cc, 0xa16dbddb9fb7e4cd, 0x9e2b31b79cc32d88, 0x9b1cbf00997deecd, 0x9767c706956989a8, 0x93b88a249242a07e, 0x90ac21f88e748a87, 0x8cd230f58b03c9e0, 0x89459f8a871de397, 0x854e4453835b2b9a, 0x81f4c3058043a2c1, 0x7e553e467c9b289c, 0x7b15c25e79439580, 0x777588c675c5a9aa, 0x746b6f7d72c1bb9b, 0x70ffe6fb6f4e0d92, 0x6da882db6bbf6bdb, 0x6a411f8d68919a02, 0x67244f50652f7d0e, 0x6369c1b861b31175, 0x5ff8d44e5e8f2af7, 0x5ce2b6965b4c83ff, 0x59f7b16a58129fa1, 0x5641488654750770, 0x5288b0b450e8cbf9, 0x4ef953b44d33d58d, 0x4b61f10849c79cea, 0x4835738646543f23, 0x4467ad5f425e5c61, 0x40c847363f05fbb7, 0x3d647d8d3b903493, 0x39f8a102384e64a6, 0x36755a873433227c, 0x3230895e30d6dbf4, 0x2ed8b9982ce59e31, 0x2b3e76ca2968bb86, 0x270f63dd2508623c, 0x2348e4cf21d190f8, 0x204e21541ecc196a, 0x1d327c841bc6f234, 0x1a2227f018587612, 0x1687ac86148fc05d, 0x130ff42c111fc0d2, 0xfc4ec270e508f91, 0xcce52d50a64e64b, 0x8bb81a7071e8fd7, 0x56cef6c0348bad0, 0x1954be5000085d3]
  | 7 => fw [0xff4e294ff63bac94, 0xe9382683db5f35f5, 0xcdcad17cbfb99e02, 0xb5a5b00caaf9ea8b, 0x9f66532a93847e9e, 0x85e463b67abcf1c4, 0x6bfd8caa5f2d92a7, 0x5471af8448d24a54, 0x3e7accee33167856, 0x229c7e421813df9a, 0xb2fb1ee0001da31]
  | 8 => 0x1fd455d
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl3 : List ℕ := [fw [0x169202006722, 0x3013d330005d3210, 0x393203005d301017, 0x3302013521302a42, 0x302a3203020c210]]
def PTl4 : List ℕ := [fw [0x1013341014e20315, 0x5f243215b23006b5, 0x63008612030a0f20, 0x30df821308efb311, 0x5342420b1622404c, 0xd2420022b321f196, 0x1010fc24009b5100, 0xd633401ff463006, 0x1a310013e0001505, 0x2320803204043222, 0x109961021d6d2400, 0xaa24002ee2300f7, 0x4341095c1011f956, 0x300c0a10300e5000, 0x28341085024106, 0x34102146f24108b5, 0x2041495212221a24, 0x1221323114822431, 0x47b2420587302146, 0x5241035e2030d042, 0x4314522430b9f204, 0xb8a10307de22308, 0xe1102152c240110b, 0x2240865332070420, 0x4004c00014222421, 0x2312240c9f2311a8, 0x2203002200009d63, 0x12141b62013c9242], fw [0xf42030ea210303, 0x720001c2a2130368, 0x2e2213035900, 0x9ba33117302420, 0xfc3243170b241117, 0xc203169b10109cf2, 0x13029d231149d241, 0x168910219802030c, 0x2d10016f8240246e, 0x2430f912430b4c23, 0x3053400d4d3300, 0x7372400f89234087, 0x3340e9c22409742, 0x3121c2213199b241, 0x166e24202920000b, 0xe62410edd2420292, 0x7211563242194322, 0x10ec923209eb2030, 0x7276121db6341024, 0xc3400eb423217de1, 0x315e22420a7d101, 0x95c1001aac10008, 0xdd234086d2300993, 0x240101a2310d1810, 0x307271021afe1000, 0xdce34008ae21410a, 0x921215f323107822, 0x30a4b21422f8241], fw [0x16d24100a124300, 0x3f210009b2410a7d, 0x63218fc241012b30, 0x4163c22304ba2300, 0xe463140bff203005, 0x1231004e24118d32, 0x420fb51010098321, 0x10b24118bf21301, 0xa232003124305c2, 0x202002323100ef24, 0x100d924300082410, 0xca243034e24000b, 0x623200b324100b22, 0x4100b02320bec242, 0x81243008023200, 0x792230f2a341005d, 0x214005c2211dac10, 0x99e100004b2320, 0x402430371231003, 0xe2410afa23421813, 0x400029243001b241, 0x1d1421307d92030a, 0xd932306ac203034e, 0x24109f921400c123, 0x105c2410e542400, 0x6d2410a8720318e, 0x434000c620103910, 0xb842311c27231], fw [0x2c121302043031a, 0x4a24303df2400296, 0x2430289232028824, 0x101bc22301bb2430, 0x27b2140634100027, 0x3241132c213025e2, 0x13025c2210cfd214, 0x24d23219f520403, 0xed23409a12400181, 0x2410d03234022a24, 0x10cfa214021f2320, 0xcc72140161231020, 0xf2420155241020b2, 0x4302072420146231, 0x14124201fc23201, 0xf72310138232004c, 0xb10017021301ef24, 0x3012924101ea2230, 0x22223101182310c9, 0x723101d124201cd2, 0x3201c22230067330, 0x1ba24100f821400, 0xf724201b2232126e, 0x2020dff1011fe420, 0x306346021da82400, 0xcb241019424200c, 0x7241018423401802, 0x31198f24000a8243], fw [0xac22403f122307, 0x2710000322200c23, 0x22003d124303c822, 0x403a924304812410, 0x4792310f27224035, 0x963201be21004592, 0x3209d4712000b214, 0x41e232172520403, 0x41231040d24214a8, 0x203032f2320d1763, 0x3e221403112230, 0x30223103cd24102e, 0xa24216d0221039d2, 0x430cf91010cf9a10, 0x2792310b4c24002, 0xb9234038522303c2, 0x2130763342036e23, 0x1036923103662320, 0xb5b340035b22104e, 0xd213034f24308ef7, 0x301ad72430e10203, 0x1a781010e0924103, 0x67203032024313b1, 0x24300373131aab23, 0x213ad241030e2310, 0x22f22303d733102e, 0xa23202e723202e02, 0x31020d24302ce223], fw [0x5aa243114120405, 0xb531005942310656, 0x241058824211fa24, 0x1021c212015e2321, 0x6f52430576231057, 0x224116c924306062, 0x41054d24105fd242, 0x6734000fc24311, 0x7b2311d5c243007f, 0x2321cec3011c6e34, 0x109b500004fd2140, 0x4f822100fc20305b, 0x241012da2105a92, 0x1302c03130fb5100, 0x59f22304d724209, 0xb5731125e21404ab, 0x224161724301e032, 0x56d231008c2411, 0x312230541241053, 0xb213046124200162, 0x12051d241044d214, 0x2d210117b23000, 0x823108fe3300500, 0x2410fbe22404f923, 0x1042d24104eb2130, 0x4e2241028b220040, 0xc232040724115642, 0x410404224009b212], fw [0x37020207462320e, 0x762400ea82040bf8, 0x34205b5223116d10, 0x116ad101099eb320, 0x7d52320391100070, 0x24107bb23107ab2, 0x3100362400198302, 0x79a241118c20307, 0x84232076d2410372, 0x100063b342144321, 0x410b363006832410, 0x67c2130f0f240066, 0xd241072621400a32, 0x2100bf23112de242, 0x2503240123024006, 0x4924106452210639, 0x24204923421e7e23, 0x211f92141ae71001, 0x3d63006e2241061, 0x424103d734106dd2, 0x3111e120406d1241, 0x2aa21206af63000, 0x2a34105f124200ad, 0x330013022406b124, 0x306b022102302420, 0x9d30206dd24109a, 0x7242069823100f52, 0x2106852141145204], fw [0x821211e624109, 0xc723100e510214d2, 0x2030234231000b21, 0x99424111852410, 0x79d24104d8224117, 0xb240051e242013e1, 0x30d78341012d103, 0x356201096a23108, 0xa2241012c2020957, 0x2310d3f304088622, 0x1088024111d23020, 0x49e2040511231090, 0xd323096a24109272, 0x3206b51010458203, 0x903231000923120, 0x4621006fe24308e5, 0x24107fc23108d323, 0x1045e34008cb2411, 0x3862041380204003, 0x7223152e10001222, 0x2007a823107a0232, 0x889231000924108, 0x762410022102086f, 0x231078a223086d24, 0x30768231034c2210, 0x7612240d65240075, 0xb2410f9c24101c02, 0x310d19202081e241], fw [0x1392410b7d2230b, 0x752340b722430b16, 0x2231b563410b6424, 0x3185b20301a83120, 0xb4e24110482410b3, 0x82430b332210b302, 0x410b2f2410727101, 0xa4d2310a3e22306, 0xaf610007b2100a2c, 0x2310eef3410ae424, 0x10d31202152e1010, 0x643214187624100f, 0xe21011c722316802, 0x430640a0200d5210, 0x43e23209e72140a, 0xb024109e5241042c, 0x21305a5213028124, 0x36810020462140, 0x21024000a330409b, 0x42410a7324209972, 0x420c0e2130075210, 0xa362310f0f20300, 0x51212063410301be, 0x2410a1824104ef22, 0x1013e10113a61001, 0x38163100312320c9, 0xb20416a31001aacb, 0x201f82040075214], fw [0x29b2100d2021318, 0x2f2130d1c2310c49, 0x2340d1923206a723, 0x2042a10019802400, 0xcfe24204111000ce, 0xd231016632102162, 0x10036622003f3243, 0x66323101e63120c, 0xca24107bf2140d11, 0x24302312100be924, 0x1044723116f92130, 0x1bc2130c9d24102b, 0x42100c9121402042, 0x1002aa2100fc7240, 0xbb72430bfc22103, 0x91101096d2030d26, 0x2410c642240c5f23, 0x10b85243043f2401, 0x69f2140368102041, 0x110303591020c462, 0x14024b22102b4212, 0xc19224012722105, 0x6f3410b3a3130b1e, 0x2320372103154021, 0x301f92130bd52310, 0xbd324106d63310bc, 0xd2310bca2340b012, 0x2301922410bb0243], fw [0xefc241076231407, 0x27602067c2030a1b, 0x203004e2310dfe23, 0x1001a2101bdf2410, 0x56920306372420ea, 0x9243220824004b32, 0x10042a10105aa203, 0x2fb204006d23109, 0x2520209b82240e74, 0x2311d011020e6f24, 0x301e033009ee2420, 0xe632410372623018, 0x3331017d31319322, 0x340e3b2310020331, 0x35022104c52130d, 0x69213022e2400526, 0x102001e3310df024, 0x11980242092e3400, 0x3512320a4121316a, 0xdb1002cc2230cf62, 0x410ef8610055a103, 0xdad24200a730204, 0x17242099e10304a7, 0x10000e5103188121, 0x3012b3100d6a2430, 0x4e32310234332186, 0x62040c7f2320c7b2, 0x420c6a23120e3240], fw [0x151c321077210010, 0x9023103c11031b8e, 0x230131820301c024, 0x108c423010622340, 0x1b724104ab204064, 0x52100f6723201972, 0x41091020305cd241, 0xe5a10101f24301, 0x8823404111020181, 0x23100203210f2324, 0x20b2a20201292210, 0xfde2310b3e2410ef, 0x224306b510001382, 0x4201312420ed5241, 0x90b31201252430c, 0x2e2410fa72230ca8, 0x3100118241072763, 0xe2331077f2340, 0xfa24100f823400f, 0x52410e992421f423, 0x4000af3010f60231, 0xd524105602400d, 0x753200e67241198f, 0x203004c10204e621, 0x302553130b671010, 0x77263100a8223006, 0x9301008d24300852, 0x411f9920301e6324], fw [0x115a24300ac22322, 0x6f2420371243036a, 0x2431002341004c10, 0x35824208ef1010, 0xdcf1010856240112, 0x7302034124105261, 0x303962421556210, 0x14e20402fe23202, 0xdf241031f2420311, 0x243091324102d423, 0x2030a24107a22210, 0x30224102fa24302f, 0x424302db24101993, 0x3002c8241109d231, 0x4a7103109221408, 0xef103055e30202ae, 0x24202aa241083b10, 0x107a224201092320, 0xe51010139301080, 0x1241111c22301702, 0x41023c224102d214, 0x6fc331086124010, 0x122321ba62240244, 0x2411010320022f24, 0x3017124010cd2320, 0x22724107b22030b2, 0x324210bc2241b722, 0x240ba724101f9221], fw [0x6b51030eda24104, 0xe1241055d31004b3, 0x23104b123212af24, 0x112a924113562311, 0xc2e10002d433106d, 0xe33207ef31008dd2, 0x3107d9341133d242, 0x133424103b12401c, 0xd8240047122321fc, 0x3020a54242125522, 0x104682230e43a120, 0x625203044d23412f, 0xd2230b5b3200b192, 0x41001730012ed223, 0x1319243022120404, 0x1f24203a01020413, 0x241040c242040423, 0x4040024103ca2100, 0x9ef24103f12431bd, 0x110203a824100142, 0x1200c12200372101, 0x36810301df20403, 0xcc24303591011196, 0x24308ec34003a524, 0x305eb34105183231, 0x17723201bb213038, 0xc231092524003562, 0x410401241037e241], fw [0xa46331012134002, 0x431214fc2040644, 0x243069d331079631, 0x206362420b332131, 0x1016210244221039, 0xe221038223105d33, 0x12242b2020603241, 0xbc922105f12320c, 0x2d103069920213e0, 0x21405e924300be34, 0x10b6710015dd2130, 0xf34341023c234037, 0xf24005cb243023c2, 0x3205c123105a5243, 0xb3e21303f830309, 0x84201042a63208f5, 0x2400580242057f24, 0x205261001b8e2310, 0x2263104b53410b7, 0xb30306fd3120c452, 0x31083e2040e24223, 0x12ad230000d34202, 0xcf240054a2421d01, 0x10002812300d9033, 0x49233217d73401, 0x30423202cf203051, 0x124101df2031b562, 0x4222fe202087b213], fw [0xfb242007521313, 0x38210009123207f0, 0x24207bd210008222, 0x10df324115ce2430, 0xaa2203177e22007c, 0x8243076e24115a32, 0x1307b324207b2243, 0x3123007a024216, 0x6924300912430f34, 0x33100872421e0723, 0x78a24315722410, 0x24c33007792320b5, 0xb3300f4333007682, 0x41075f243075d243, 0x13e10012041021d, 0xaf2310dce330152d, 0x2420124341071f24, 0x206f323215d42320, 0x70d24106e1232013, 0x221004c10106f92, 0x1301ce3410253202, 0x6dc2410cf91020b, 0xb6214067e24203e0, 0x20405d321407f932, 0x10c2d10106992321, 0xdc1001fc42240cf, 0x96200c0a10125c87, 0x2003922140630312], fw [0x13f210189b23209, 0xbc231162b221029d, 0x24302362320b6710, 0x301fd22300ba3421, 0x8422311040203041, 0x7221025a241151b2, 0x1305662411824243, 0xd60340000a22000, 0x92120ec21010e24, 0x2240f8f24004e033, 0x10b8a10100221001, 0x6ad6200041301018, 0xc2101f5324013a61, 0x10ef8101086a230, 0xf25240153e22104, 0xc424101a2243004c, 0x1031769241019124, 0x2019024205912041, 0x7602420843100049, 0x3231083b10200383, 0x1089323100f2302, 0x221030c0c2310c, 0xbd2420882243000b, 0x21308732421b1073, 0xf423201352420, 0x83424300bc231058, 0x4312081923216df2, 0x410109243080a243], fw [0x11b12230a9733203, 0x681010d1224005cc, 0x22104b5232031922, 0x10314210064c2310, 0x4a4241001f34102e, 0x621010cb23412041, 0x304872430b39313, 0xb76232019932311, 0xb32411a0924300e2, 0x24305e73010b3424, 0x108f520319192310, 0x17f3020b22243027, 0x223210dc10219c72, 0x41132734001a9302, 0x29210310a61020c, 0xe73120ae8242197d, 0x24214d334107fc22, 0x1010f3030bcc2031, 0x5e21300226210a8, 0xb24204d821400d83, 0x30098323190d214, 0x99d240119b24001, 0x1723002dc21017de, 0x1000a3d2420fdc10, 0x13f53301eb72200, 0x663200312232067, 0xe2320a0f243067e2, 0x3417e82341f42330], fw [0x22622000b72040c, 0xf7232053d231064e, 0x243015a2430d4c22, 0x3073a24003f32300, 0x72321407e33430d2, 0x2241060a22412d11, 0x110b02310227221, 0x5b24217b122005, 0xee2140d072420065, 0x3130043221077920, 0x208062240ec21030, 0x5bf2420025214007, 0xc22101d72040e273, 0x300002230ca7243, 0x8e11010ca124105, 0x8f340028b31011cc, 0x242072763202ca33, 0x1fe24000202300, 0xc0a100039f243055, 0x723203502311a322, 0x4200bd342158c240, 0x12d100048d2340c, 0x4024312041000ba4, 0x22100052400b8a10, 0xe510004352210, 0xa21213034721008c, 0x242033f210149d2, 0x10130f2411b56301], fw [0xe56320ec21020f, 0x1c24100983130ea2, 0x10011011020ee624, 0x3010434204752431, 0xc8f23107bc341020, 0x3232039110213fd2, 0x4201f32040640103, 0x1e222423c620402, 0x662400cee2410359, 0x10001af232002210, 0x10131220032a2400, 0x12c2040226231032, 0xa2301c9324112d16, 0x3100dc3010671220, 0x1512030df82430b, 0x8e2410fdc103012b, 0x30306cf2320deb24, 0x101c9240053f2320, 0x2fb214077210106c, 0x2430f66331011d2, 0x40d17a210510221, 0xdbc2410d8723100, 0x8d230046e2300da9, 0x24120c41000d7024, 0x100e122423822420, 0x6722430cb9241030, 0xf2400d7a24208453, 0x320d792421048231], fw [0x10a6101081a23204, 0x352140dc82141607, 0x2040705303080121, 0x310b02411c2f3400, 0x7f42100507203083, 0xb1030b2220310be2, 0x34097124214c2204, 0x96e232109f24205, 0x5a1021afe1020036, 0x20103b0204097533, 0x108124102993202, 0x4f42030bec3410f9, 0xa34010552410fbd2, 0x4017952140427243, 0x54b2140e2f24007, 0x5323210232420d17, 0x6320ec2100077210, 0x303342340f6f2420, 0xfe624118e43301d7, 0x62410fc4242074f2, 0x21689100146f210, 0x2e522405c533115, 0x7b2041aac6300230, 0x2200f98242080423, 0x10f6e2430aba2420, 0x4702040f502210f4, 0xf243001621004c72, 0x410f3f241032a242], fw [0x251241042a63012, 0xa922112a6242010c, 0x3000f8b341129124, 0x20cf9631060d2420, 0x83b100051a2310af, 0xd2311264241025b2, 0x42033722117de101, 0x710221002272000, 0x9620303916310ac7, 0x34005cc24306b510, 0x2022624006af1020, 0xd603301cc1100017, 0x21002022300aa02, 0x2108f82420505232, 0x1c2f31004f621308, 0xf0221203e24204ee, 0x2340a71341009332, 0x309e321305602410, 0x1a8220119024208a, 0x243000530011772, 0x4215151011f04241, 0x48a214116523200, 0x462040843101064f, 0x21400e5631014d21, 0x408c11031ede2310, 0x8c520210dc101005, 0x5201199334008a11, 0x304e02320971221], fw [0x193d1031d6c340, 0xa13240052663218, 0x9f24113792430559, 0x341026333000d521, 0x3026f223083e2140, 0xa4f330135a24112f, 0x3102134a24310df2, 0x4118742100d27241, 0x133e242133924113, 0x3724204a76300609, 0x234038a24007b910, 0x3132c24325852030, 0x2ab240131824306a, 0xfb3112843420b992, 0x430e36202207b231]]
def PTl5 : List ℕ := [fw [0x10c9640090d63105, 0xcf1010c412151226, 0x3510048000010630, 0x505cc10209452500, 0x8ae73100bc2030ba, 0xb2400af31010c252, 0x3414f610412e4100, 0x12c5241159910100, 0x3800018da104133b, 0x25218e1212003300, 0x12c70118fb1011, 0x1c525000b4a03046, 0xb31209a4631050d6, 0x2008e5251066b230, 0x132d2520dff35118, 0x5b731066c215001b, 0xd71a23026131, 0x40a23202001a0000, 0xcc8a1418bb103132, 0x62530adc10209653, 0x2400873130012000, 0x5ae10105ab10301, 0xb51020a6b2511317, 0x2130bfa25412b510, 0x10823100165f2041, 0xe347030989621054, 0xa6400abe10402522, 0x318da1020703231], fw [0x72a2030b3b10406, 0x210106f92211d90, 0xa40031d712132e10, 0x10a2e64300800000, 0xdabe210938641007, 0xf00006bb2150ddc3, 0x4106ba2140077000, 0x1cdc21210b422508, 0x9710200740001ad0, 0x6400b2b10402d8b3, 0x6e0000fa61020, 0x5f110309742500ab, 0xd213078f710080f3, 0x5005ec1030a9a100, 0xa1b631008d34100, 0xb26431e073020c51, 0x254015372005a620, 0x405eb34107032241, 0x74641094872114a, 0x9324058e20300610, 0x6000017f0223, 0x9b833209d661300, 0x5500015171020e1c, 0x6300b0d1040dada2, 0x100643510190a310, 0x80430408a922105d, 0x410100b4a4300b2a, 0x211a9cb411957640], fw [0xa2e62313ad74108, 0xdc10109192030a4a, 0x61200c235200c135, 0x1037b20200b40000, 0xb200004312210cd, 0x131318f625009786, 0x410951b32060f324, 0x315b300a6d62105, 0x7921208c61010a63, 0x6240756231062810, 0x2184a21006261011, 0x94e250084d7210e0, 0xc331050df3201d0a, 0x2107d225200a2000, 0x639102095e64106, 0x2010100ed6430a0e, 0x6130961250009c00, 0x74421513461021, 0xe1c34000e463207d, 0xa35009982501a8ab, 0x308ae1000951641, 0xb4d20409f32050a, 0xc210021852510c1e, 0x2040091000013930, 0x218fb63013932510, 0x2c910009ff613131, 0xa241154331405763, 0x21957104181a252], fw [0xe20b0209ad63106, 0x391000823b420637, 0x1000a6d63100ed00, 0x1be25003812150, 0x66d1010a636140ec, 0x33500cd72511b2ca, 0x2054421309a4621, 0x90d10000e400020, 0x8ca30191c2530b95, 0x10409a3250066935, 0x30c6c204028da401, 0xa7c25013d722315a, 0x8103066731207802, 0x400b46130a9b643, 0xde000093622509, 0x7a2500cc42530497, 0x2501860224138724, 0x12764321ca2201, 0x12123409946310b8, 0xb103026520500d20, 0x12c31001599102, 0xcc6204012064318, 0x8221506501020a40, 0x6420a9ea2100b520, 0x1098d2500a3a6230, 0x14c3231e7630501e, 0x520500b9201063f1, 0x1074622109bf250], fw [0x994a4108dc34201, 0x2f0000951100083b, 0x321012c00002d474, 0x1074625201270001, 0x98a205094810005c, 0x8331017b64202b92, 0x50b56100141f232, 0x69f1040f3e35001, 0x220000a6e33102d4, 0x63401200000a9e64, 0x3017d7130a9b6130, 0x9d664305f1612141, 0x42511a8533013bf2, 0x210695101075f214, 0x4b2301643a3102, 0xe7714085c341007b, 0x2101c952500dcb10, 0xa896410d032540, 0xbc21040ad164311a, 0x9a21036cb021bce2, 0x5015d6240048712, 0xcfa25106eb1000c, 0xf72230a7c6210926, 0x10004e5212146624, 0x55c240192f2510, 0xbb01030cfe20418b, 0x7223014e643079b2, 0x5024c3010747303], fw [0xd742520aff30301, 0xb3624127c24100a1, 0x332016e0001a5f10, 0x105372050e9ba310, 0xc171041011220146, 0x325316aba2101680, 0xa8d72004dba14, 0xe66100162310101, 0xf925001630001e74, 0x2250a0e64301d221, 0x20baf3400fc86320, 0x3f62050109210015, 0x80001d1530201522, 0x100adc6430632231, 0x16101030cb623403, 0x19723130a230014e, 0x144525321bae0, 0x1117ca4112142301, 0xa9b10003e0205187, 0xd21006bc10213df1, 0x315d5323006b204, 0x6b8101077f72014, 0x39214048e72006b1, 0x1010ccd34106b010, 0x3095e100013a0000, 0x24320504df2410ea, 0xf2200be61040c9b2, 0x40014235202fca10], fw [0xb3302026763021, 0x673401a041020496, 0x22100da24001f664, 0x314a02510b2b6320, 0x29d2041a9f103140, 0xd34016701030c5b1, 0x406aea43126e251, 0x2bfb3012e225007, 0x2933109693211478, 0x25105c5351071b10, 0x10844502019d0001, 0x62973101e26431d7, 0x73120ad1b1208322, 0x250b2e61208ac320, 0x1dd62317ff61306, 0x52310027b21000e9, 0x22001f6a20050de3, 0x70a1010b0d6130, 0xa406321b633041c2, 0xe2500a3a64303ac6, 0x30018a35007f1221, 0x186022105aa35007, 0x8520501bf632060d, 0x250019731201d633, 0x218ae350017d0000, 0x17b0000319731190, 0x6251177d20403ddb, 0x200af3642123f250], fw [0xd762300ab932301, 0xf835203c333001e2, 0x2257630011a24, 0x84d7200dd03020, 0x24164201dc22107f, 0x125203bab0307261, 0x123ca1000ab1250, 0x1486101049222500, 0xe33020a9e6230760, 0x10213ed203055c25, 0xc8e1040650a400, 0x1db351092d34004c, 0x27120df53500b263, 0x130ec6a3106f1620, 0xa2731316ab10314, 0x9c2510ddf252021e, 0x64301bf000075410, 0x10040252036f7401, 0xef8100000d230169, 0x610417c42041a8a1, 0x10ad02521cceb30, 0x74210301b500008, 0xb22401a1625101b3, 0x1534b010bc621, 0x40c112521fbc2050, 0x222a200dc82511b0, 0x721506aea4212cb2, 0x4016707320b33631], fw [0xaf36321a8a71202, 0x3e3510a882151257, 0x2310292624022d00, 0x13aab0107a31020, 0xa3b24001a82310e3, 0xc24311f1a3202220, 0x3bfa300e34243, 0x1a7d241084db3109, 0xca353021e00022e6, 0x63023db30200e471, 0x7961010b956311, 0x624b31117d1000f1, 0xe1001ae1e200cbf2, 0x50084d72302a9332, 0xb1b252021100007, 0x95341021d3500adc, 0x613244a30201b723, 0x21b0a103057d7310, 0x3e9a020cba634185, 0x92500ad162308402, 0x1512cb23006b5321, 0x1d41230064d21317, 0x9e250125f2051bcf, 0x2500fc26311a5c73, 0x1014f22108332340, 0x4732501887215175, 0x4a310e072431f2d1, 0xbb06141abd103], fw [0x78f62009b834202, 0x8100005efb4202c7, 0x6421086351156d25, 0x20e7c23201aa1000, 0x82c20407cd101006, 0x53100c19642077f6, 0x4011f1100015f303, 0xe6d2131228a210d, 0x151041b332510caf, 0x2501f1135007c110, 0x10b54205004b2400, 0xc56214089922100b, 0x920406231000b103, 0x4107c03500268330, 0xcb420509f734015, 0x3672111d61000770, 0x630053f204143d35, 0xbac215025a3501, 0xb1610202a8624071, 0x260302d4b41041ab, 0x210e52242062d221, 0x16350138c21402, 0x4500007b21010875, 0x225171b10401e121, 0xe5922320563500, 0x24c3410a443400bb, 0x6240bea6410742a, 0x2115702510330730], fw [0xb0a20514e325015, 0x29b0403162300523, 0x22019576300d7110, 0x401c12210edd2400, 0x7fc2040ba12500c1, 0x963202ac0000d641, 0x41afc1031598252, 0x1b310009cf2430a, 0xab32010bd35102a7, 0xb5063202a400, 0xdba25001d01000, 0x2fc642040320507f, 0xa1020eaf224202a2, 0x2101b12241d1d250, 0x7fb031b6d10303, 0x2b100016e10008c6, 0x624000d2041b5f10, 0x311562500c386420, 0xa9e101015d100031, 0x83300cd825115171, 0x10b3b613028d000, 0x1b73320cc121305, 0x442141f741001754, 0x1031a1d2031bea34, 0x1bc35000032040, 0xbea63107e3103081, 0xf32000cc21507133, 0x4004dd72013d7100], fw [0x204221031d7320b, 0xa12511828205220b, 0x6400a0f24104e121, 0x2132eb01084d6200, 0x7a360202ec000066, 0xb2401bc8102154e3, 0x400e6324102da323, 0x10d835110733200d, 0x2c2140ee62420623, 0x71302f5351021823, 0x32d63207913100, 0xb2ea4100b4b21000, 0xe2011a8e312032b6, 0x4318592040d5e100, 0xcd0224134b21002, 0xd800017fca230b7f, 0x631055d3520b8325, 0x2d40000416a210, 0x2d20000ee02320ed, 0x124311a625001c22, 0x40004b2502032710, 0x4b533102c700009, 0x582141a046121562, 0x1030823101013c23, 0x10e432400c042020, 0x1a520515f424000a, 0x2b02007922403fb2, 0x400cdf1000953204], fw [0xb78a3101224011b, 0xff101031d0001201, 0x2500225230009523, 0x1026b23023252511, 0x43a2151c201040f2, 0x9214187a33003150, 0xa3b24206c2250, 0x5a13520bc625114, 0x2620503130000879, 0x3510cfdf20157b34, 0x120d72020f1b2410, 0xe902411c1110106c, 0x71000d0a2310dcb1, 0x4123d2501154210, 0x9c1020d6ba3122, 0x7de3015cf3401b67, 0x22115a02210a2725, 0x31f781000bb32500, 0x83b32511e43410b5, 0xa4206f735001a82, 0x2106822400ba8324, 0xba73321abd10004, 0x662051be82512373, 0xf300c616131bff10, 0x305ad22508571020, 0xb7c350085610102f, 0xc000002721003e96, 0x2043b6200dad104], fw [0xdaf321036d00003, 0x6c00011f163201b0, 0x215154da3208ac32, 0x40a0621407112051, 0xcceb4023f3202012, 0x2f2108ce350036c3, 0x420f782431ff8352, 0x1cb1a141a5f60316, 0x832410e201040f6d, 0x2531c6110306b062, 0x320792040c913410, 0xe1c10309de224012, 0x24020a2e10120df1, 0x35c3511609251, 0x72422108ec73405, 0xf02050e232301b16, 0x1000db0240163124, 0x100de10203935030, 0xf512430eeb220227, 0xdf301d16a101c181, 0x109d52510ca1614, 0x4a834015786411c, 0x111030c9c63211f4, 0x710006b201157234, 0x1482200b7fa410, 0x32d000189f205089, 0xa102021e6100db81, 0xc8e621088c101], fw [0x54a7120e6e10308, 0xae6420300351007a, 0x2500e6610403a400, 0x241e603090d1011, 0x22862103a20000be, 0xf502111aa230fae2, 0x510012b31058f712, 0xdff3500bdf20504, 0x3ba3104bea030528, 0x2041d72205060935, 0x1025423008fb1010, 0xa172210acd24108a, 0x164303ef64303a33, 0x5114163400393000, 0x89e6230c386321b, 0x7421500556020bd4, 0x21517c935018da10, 0x10f3e3300f283500, 0x89764103dd64308e, 0xb10201eb20408c6a, 0x240fa62230d94203, 0xdeb25017b4a401a, 0xad2030cec6410538, 0x250106a3030b8b10, 0x21b6535000386211, 0xf18221037700016f, 0xb02036f0000c176, 0x2320bc2030269340], fw [0xe9e103235b33006, 0x4b3520007214004c, 0x21000a2b011fe720, 0x508dc6400c7e2500, 0x4252107aa20021, 0x5225000124103cc0, 0xafa2410def240, 0x10e210008d063002, 0xa4b4202a410113d5, 0x3401cce103168425, 0x2000a23009073150, 0xfcf25103bf000053, 0x9a1203af212020e3, 0x204fe100024b334, 0x75722113c725003, 0xba000007462114e7, 0x21409261011c3520, 0x2230860416b32230, 0x36321003b5000049, 0x52040c7b1010c5b6, 0x3114c521503b1000, 0x189e203117d62309, 0xd720401c833020b1, 0x2131124a4103ac00, 0xc5625103b82230, 0x64d21420683501ae, 0x1e300c2a2100fc42, 0x31032b2310d1c631], fw [0x1a57703004723500, 0x4524300253310042, 0x232008625100b4a0, 0x4168321000402410, 0x15720410182510ca, 0x96240c7b720003c2, 0x51003b2410411330, 0x41035108c02410d, 0x7a642100f252006f, 0x22300332430ec124, 0xc9c64216fa2531, 0x66e713095e101006, 0xc2240668350002a2, 0x3106602500a8a252, 0x105c10000b210000, 0x2425300222432320, 0x25004506430d4834, 0x55ba1200202340, 0x632510520a101c6, 0x76400dad63105c83, 0x41001b2410951101, 0xc8e63103ef00018, 0x4035203e90000015, 0x2510ca910100b123, 0x132430a7a2500, 0x112131a42210240, 0xb25003dd0000adc1, 0xa231056b204], fw [0xd9c32303632410d, 0x5250008821418fb, 0x1031ffa2500e1c64, 0x1078773122571000, 0x8623100832130b3, 0x31021d43102076c3, 0x41915310031db41, 0xf1a242007924109, 0xa410104500001080, 0x3240b6c252173b25, 0x21d3a100020ab040, 0x29022108ec62106a, 0x3121517f3000682, 0x420ada2520440000, 0xe1e251223fe0104, 0x5f34000642420063, 0x2210ef7104044535, 0x10b50b31005f2231, 0x2bd252048e64310e, 0x2a32026020200562, 0x5208a42020278214, 0xab0205184335019, 0x2c205048262010ce, 0xa320030313044634, 0x1000b20117182520, 0x68c30304160000aa, 0x1203160f2400398a, 0x3004746341e55a30], fw [0x4b20000c9c10121, 0x3aa1000c52430590, 0x100050d503000424, 0x200c1223132ea210, 0x5d92210b2021400b, 0xd21304a032008312, 0x40b781021d5b104, 0xb62410520a4002, 0xdf2041dde3411028, 0x250000731204fe61, 0x3101121200b22320, 0xb124309e634109b, 0xc304098a632170a2, 0x41014e1000989641, 0x8a53401d0820504, 0x3a3010a6f2021d43, 0x10309d610303c535, 0x118e10005252040, 0x4fca130153100001, 0xe310176d25200a12, 0x310ed3a41009f215, 0x9e243047400000, 0x9b24119c31030d15, 0x6321352641051920, 0x41cce102149a2341, 0xd5b1030096241009, 0x425122f010017552, 0x53115b20500c6205], fw [0x85f20305cc6210d, 0x192050e4e62404ee, 0x620a12005563, 0x21cbca3012c83401, 0xeb24103fd330025, 0x3030d7a6320d7f2, 0x50101822000f0243, 0xee2150c8aa0302, 0xa4b120e432031229, 0x302002e24102d933, 0xcb31004d70000, 0xdc32500a0e103106, 0x62200cba10000486, 0x130d716231754102, 0xf221110431405, 0x4aa1323636300edd, 0x2500008203078220, 0x40bd225209ad6400, 0xd6463111b320500d, 0xa25104c200020bf2, 0x401d70102028ab04, 0xb3a250003862000, 0xd5241000f2310e6e, 0x64100992231d7220, 0x303f7350000b2140, 0xa2510a0ea3000d, 0x24206122150539a, 0x1307b13041226341], fw [0x13b242018025200, 0x7b2420a631041e78, 0x20410bd3410a2731, 0x219bd10402e7b040, 0xfc8103006c25409d, 0x6603006a2541d5a2, 0x5100463020520000, 0xb8d252000d20101, 0x6c23102e02400019, 0x2201ded101006423, 0x200632410dad6210, 0x602310e5f21512f, 0x634100806421dc12, 0x100a401020003201, 0xb74231011824100, 0x7764302a42130a3a, 0x1030b7020400cf31, 0x11623100746240, 0xe6e6210338215015, 0xc2150112223006e6, 0x430e66632010f241, 0x87a2500f422140a, 0x2e103195b100002a, 0x3320204223014f25, 0x2078220514c52140, 0x1ba420fff7300b6, 0x3224115524019891, 0x40d942500061634], fw [0x9ca30014e74105, 0x7d0000fc425004d6, 0x21400de641046e24, 0x2047e203017f2540, 0x5cca200aad1040b7, 0x23112253040ec66, 0x3400d261206b8100, 0x1742430a9e10318, 0x403020a9b1030b85, 0x2030a9a1010012b3, 0x16c221016b2321, 0xd901030a9c341218, 0x52400f0563200ba6, 0x4210032411afcb30, 0x1156251016525304, 0x1a10213546140b41, 0x210019d242012774, 0x10a643131cf2a100, 0x4335003952500df, 0x131306c77121ded1, 0x3014f2420623703, 0xe932051a4c3500e, 0x9e62109903310147, 0x243055d342096b10, 0x862410d71a430, 0x1dd10100a2643046, 0xd35019bd74115bf2, 0x23009c6411bffb43], fw [0x1012140c1421401, 0xb82130df32250af3, 0x10201f9251190210, 0xaf63411fbb2500, 0xf424300f22431a9, 0xbb01185b7411ea27, 0x31541a320114642, 0x1e725109ea24101, 0x8d32105b8352010e, 0x64205cc74120ed25, 0x11b62311a4a1041, 0xd83010e4131401d, 0xc2240ae83520f056, 0x4204b62041046104, 0x17fc101054225012, 0x9434106692040ae2, 0x34105eca3002e710, 0x20a9b10000db2141, 0x1333400aa73250ef, 0x7621019e2400ad11, 0x30b8b73004d1220, 0x10e4e2010e110001, 0xc225003b11000590, 0x92200f3a63, 0x210361040a606300, 0xcfa3500158741233, 0x9a4000c124316a32, 0x21014230205a1332], fw [0x1e3472301fc24204, 0x4b2320c5420410aa, 0x104014c304063764, 0x21e9510201636410, 0x1f9241014224118a, 0xe2340c5123118ab2, 0x320704232187d251, 0x5eb32101f12210b, 0x2b1020c6730201b5, 0x741095a20320eb34, 0x474100023b2420, 0xf9d64101536410b9, 0x510000f120506286, 0x3422013101a9fb03, 0x70aa12109510403, 0x34100179b2041eb5, 0x10403a2b13053c35, 0x1012a2430e826430, 0x1262510c3a204018, 0x622001d42540aba6, 0x3105cc00009d0241, 0xb0d103013a62101, 0x1a24110e87230cd0, 0x231107a1041e9510, 0x30620a13012f6410, 0xae630401bc2410da, 0xbf300ad11010ec6b, 0x20742603106f102], fw [0x3ce21405632311f, 0x1010402d26210181, 0x2410180242108425, 0x10291215017a2310, 0x99c2320179214050, 0xdb3118eb25301906, 0x430072251023a225, 0xf9d63109f435002, 0x8922108642500ec6, 0x624068b2040d4835, 0xd64a0202312530, 0x9a02052013b030a1, 0xd3400abd24102da3, 0x300ff213002b231, 0x27f2321e7e30410, 0xe210410e11030223, 0x2410b56102021d23, 0x104be10001dd7200, 0x26e2401ba0b10027, 0x20504562141cac3, 0x5010ce1040218253, 0x17d6421eb510302, 0x14242086d215020e, 0x215060135104dbb3, 0x2020924000272200, 0x16e6430b3b10305e, 0xc0000b50a200e9e6, 0x410609341024c252], fw [0x669323028825309, 0xe02500a2b3501bd7, 0x100191e24001ab22, 0x51ea124206376130, 0x6673520520101183, 0xa35008ce21518c41, 0x31b1610305ab720, 0x560205126a2140f, 0xd064102802121f10, 0x10204682030b9510, 0x118a1251027e2341, 0x629b01061b205027, 0x92540fc8624049e2, 0x410b3250026e230, 0x64f35116ef25101, 0x22e300ef763102aa, 0x2321f01250019224, 0x1095c7300ca82140, 0x1aa6320639000018, 0xe2310637000025a2, 0x410189254220ba03, 0x18723418f924210, 0x9425104842040be6, 0x10011051040ba010, 0x186241024c2320, 0x44e2040493220024, 0xa24102472531a9f1, 0x1452040245232], fw [0x6c204033120514, 0xac35007ba23209d0, 0x2510e4eb10051124, 0x1123f23009c82030, 0xbe610202c7223021, 0x163201e724112943, 0x311cec2500be1240, 0x10e41001b3520307, 0x12b020c0c7120d0b, 0x2040bdc342021220, 0x506913510b786400, 0x5b032001c82140ee, 0x222006d9a2006c46, 0x431f4710301c2241, 0x4e220500806101e, 0x49b0212142400077, 0xa300f3a642018135, 0x201e261201be2140, 0x89424002e62310bb, 0xb10102352051ebe2, 0x5302db20506b0641, 0xca16211c6a31301, 0xd063201eb205012d, 0x25105417100a6360, 0x4002635002d52410, 0xf2a2500a9ea4004d, 0x822104c120501ee2, 0x1319222530f18240], fw [0x948620023f24107, 0x42604023b2320051, 0x32106292140f3c20, 0x500a1352025d6420, 0xc19621015810102a, 0xd20403082510f352, 0x515416320931b01, 0x17102310c1710301, 0x7a240009e3200228, 0x2431f78a30022523, 0x11b1932410956210, 0xc183511142250021, 0xd241011e22302456, 0x4202fb2420333215, 0x7221302f52320e, 0xd310003262401277, 0x341025f202061935, 0x32325102f02510, 0x2ee232020d221052, 0x7224068b2051bffa, 0x12022d6430ab2321, 0x1bf6100aca2400c, 0xca3002da2140f53, 0x20500ff24101fe24, 0x31f25350121a2410, 0x1271010bce3250be, 0xa10109c373218b92, 0x5006162150a3b250], fw [0x1bff104102f10002, 0x8b2431b8a304159b, 0x2500897b30034e21, 0x30afc350026b3300, 0x7102300da52311d8, 0xc6030348241142f3, 0x204c21021ff4251, 0x1d070102832410a, 0x3264002fc6310ad9, 0x2021b733040fd063, 0x10927203050db210, 0x75c6431095631033, 0x7232037625406083, 0x3102702412000340, 0xf22121c5625002, 0x6b21313252420327, 0x2530a2e61319df23, 0x10323241083d3400, 0x321213022da21025, 0xa2311270310005a3, 0x1405662040281643, 0xc3810206f035210, 0x7a6321086310024f, 0x2430d73204003360, 0x31cc720301681020, 0xaff3400737642010, 0x23040d2830202432, 0x311bc8103106f641], fw [0x3842430dea20408, 0xeb6130d7f2020de2, 0x2240b0d6030c7232, 0x400ff2101ee93400, 0x53d3401a5e204060, 0x2102079664303772, 0x23196e3500c8e101, 0x4cb221037225202, 0xd262302fc1010371, 0x224026f2150623b4, 0x110e162407420000, 0x36e24301b5101143, 0x43031046b03036a2, 0x14100a25111bf250, 0xac2b0203ad21205, 0xf110003a8251111a, 0x643024035200e033, 0x2bf64103612540, 0xc7b1030ac4205036, 0x251035f21303a32, 0x4218d120304fa202, 0x13c330039c24107, 0xf6204012f630096a, 0x2130a40a410ef625, 0x35425307f22040, 0x35221215b7221055, 0xb71202932430d233, 0x2003157401105613], fw [0x30925303c621414, 0xf6a3203c3242031a, 0x64102d8a4203be22, 0x4030424107953511, 0x2fc2210146210094, 0x8723063f10207b27, 0x320ca11000aca250, 0x116a6341432a400e, 0xf6240066d10014bd, 0x2501ab6251031364, 0x31fe310007c16240, 0xf3b33003b42410db, 0x2050cd534203b02, 0x3402f52421203340, 0xb3b6030e2a20503, 0xab2210c1760302f0, 0x241030c641063821, 0x201952500c993050, 0x7bbb2003aa2400e0, 0x72210d6a25102542, 0x101036631011e231, 0x1a5b25104b210001, 0x3d210007f60302d5, 0x2510d71100031020, 0x20ca910403d02210, 0x97c230146d341075, 0xc0000ca110409ff7, 0x12106d2500c9c102], fw [0x62a225044f24210, 0x9e252116a6141962, 0x3040e7a214050020, 0x2102820403fe2530, 0x7c03300445242103, 0x6a4121ed21003a66, 0x4117f0224030ca30, 0x1a571030c6161202, 0x2d64010272300c84, 0x3130d15102134a21, 0x205aa34003262300, 0x36220201b56420a7, 0x93310322241034d6, 0x410b1e2401f60340, 0x3ec2541aa925313, 0xdc224031e23113d5, 0x35000963200393f3, 0x2054b20213cb2430, 0x7dc2200490251021, 0x92201a8a74210c22, 0x50031425203d4231, 0x118e6420ba230303, 0x2d64107e3614106f, 0x6311838251156620, 0x31c87103030e2430, 0x4112510145203041, 0x24303cb24300893, 0x40040d25408fb712], fw [0xd64101028164012, 0xfe214072b2040267, 0x230038f6310b2473, 0x10dc62308813020, 0xd5e101043c2130b6, 0x124004372530857a, 0x200363243094f204, 0xea0214235b34007, 0xe3000047e2040e91, 0x22103a610111d764, 0x30b336211868a310, 0x35a241046e252024, 0xe251064c23506c7b, 0x41012250007e9321, 0xd834003776431f, 0xa2241015130402d4, 0xb3108017420be033, 0x35224200753210, 0x23f25305c5341035, 0x124120a710206bc1, 0x41124110dc101, 0x10aa632034e24304, 0xe2430afb720034a, 0x2540f97b30013a74, 0x34423109903410, 0x34323104e6303034, 0x2242098e714137b3, 0x2033c21305aa213], fw [0x131f1020623b2100, 0x532003a52210101, 0x221049023103a022, 0x401c322017527300, 0x3ba624039c221046, 0xa253018b3240a542, 0x304ba2040467241, 0x3b5641110562314, 0x8610003b164109c3, 0x101007f100013f24, 0x1b1c25204642420, 0xfcf350038a23202a, 0xc1010d7a10224bc3, 0x501105b02045e253, 0x19ff205080100000, 0x6e1001fce2400383, 0x25103a663102a8a3, 0x38124203702030, 0x94872003a46410c1, 0xe20303a264202676, 0x40049a2210453243, 0xd71103008a24004, 0x4f2320ea42240378, 0x241044b2510897a3, 0x37622403f16410, 0x3742530445232037, 0x213036f243017d1, 0x241a3010e1614], fw [0x146d3310db430518, 0x5b603088534103e0, 0x24110e722511f633, 0xab21504552140, 0x8ae643184a2151c0, 0xc250000431303d02, 0x4104fb2210d6b630, 0x6d125000b41021e, 0xb5100147f241017d, 0x6120a1332104a825, 0x3184334003f16311, 0xd3a3003c9243147, 0x824303c825103e96, 0x4203c423103c2241, 0x69f604009d22111, 0x3c2510db8101146b, 0x243089a61404e525, 0x3146625320ab2400, 0x43b6310dad1010ee, 0x22041124641001b1, 0xa210002b5203, 0x4d822422a535013, 0x30104088c642146a, 0x235048724103cc64, 0x31ad21010ed02241, 0x2d632020c625003f, 0x1101111a6230d356, 0x43055a35003c4641], fw [0x112fa300e1c10104, 0x1d2430d5e621058f, 0x6320e17103003821, 0x418243118e6320, 0x7fd2050dabf20000, 0xa22108eb61404f92, 0x43030f25004f8251, 0xdab63003b721300, 0x1a7020393e32021b, 0x350040d2240ece21, 0x519bda0108f43300, 0x408241042e64304f, 0x2310012b40024e2, 0x1204ed2231bb1253, 0x1b72240001bb3114, 0xa225304e7241000a, 0x22004002410b9220, 0x51330a30002f2041, 0x16a62400e473004e, 0x1213041a6340b542, 0x4006010004dc251, 0x20e125001f731404, 0xd523104d42310412, 0x634052322404d125, 0x20168b2007601000, 0x43b101112f7200ac, 0x53301d54205223b3, 0x4003e923204c4231], fw [0x7bbb41046e24108, 0x2921306d02500012, 0xa100e5410318d634, 0x2acb2105492310, 0x9316430a9ab2313b, 0xc102036c10200a53, 0x5004826410540231, 0x47f623080161217, 0x7a35000ed1000128, 0x30304de2020938a1, 0x30deb2401b166302, 0x2e23040060b3118d, 0xfa41044c231096a2, 0x51058f6040213341, 0x7a3b431a1025023, 0x2020401271000449, 0x253031362102c710, 0x44624313a91040, 0x10c2151629701096, 0x1240044321311051, 0xea12510122f30, 0x8017141a9ba3105, 0x1b24113552520dcb, 0x623051a231113621, 0x50ccd35114492300, 0xf552241f10100042, 0xb252045062120663, 0x401b5710102d4732], fw [0x117824004ee64309, 0x3100004c3243140c, 0x10204c124115ff30, 0x20e9e10107547120, 0x6f733004b524104d, 0xb63404d964204d76, 0x4204b1241140b351, 0x2a2420ba671009, 0x48741093434001df, 0x214115810005b824, 0x11bdb214037e2530, 0x960643085c351063, 0x1203077120502a53, 0x400e821030393f30, 0x20c110004bb6411e, 0x452501a332140493, 0x231096a2411c5120, 0x3183424004b26420, 0x48f231048d212056, 0xa231042a21005642, 0x5104882541973340, 0x8622050e6e10109, 0x486420293340036c, 0x702131fa3014ac33, 0x158100047c2140, 0x47b25300c6230098, 0xd240138125005532, 0x540f392250594252], fw [0x1018204140563109, 0x6b000131f6132247, 0x102158b224224210, 0x11589254131b6230, 0x5c22531c87242131, 0x9641071522003dd7, 0x2001b5100051f642, 0x4b0214095c00004, 0xf72140baf35005eb, 0x25307fd20404f524, 0x20ec61040e736420, 0x9a4643021634012c, 0x310105b925114f82, 0x500ac27320516642, 0x1962250fff22103, 0x15b2004e92510948, 0x7bba300d7825, 0x4e4251111c3500, 0x122a2100d622007e, 0x3603049931216022, 0x211263140441330, 0x3c530305a524102, 0x5d100079a21405d3, 0x2150ecb204020c21, 0x303ab25005a02520, 0x4d0251039031004c, 0xc24304ca2410fe42, 0x230dabe200118252], fw [0x50321204bc33104, 0xf321205512540f9a, 0x252011622105f525, 0x405f42411ae32050, 0x8b0230148610205e, 0xb243139b641154a3, 0x50199e2050901204, 0xec91000eb263001, 0x4232305e325109fb, 0x3210160205171ba2, 0x1000320315482501, 0x52c242134f642224, 0x210209f2a13098e0, 0x9f13320277231, 0xede325197410005, 0x3324104fca400fda, 0x2040ad1a300ec610, 0xf0510203793030, 0x7d0231047324010e, 0x4b31165a35006703, 0x210b3e3400408221, 0x25f212012530201, 0xba20506506310ef7, 0x1010856100145924, 0x1145c1041b5d3300, 0x33d230015f2501dd, 0x43400154251050c2, 0x1313c0220123d240], fw [0xa2e64218e620403, 0x83352063a213021d, 0x212042323105ae62, 0x10a4b31207c11000, 0x5ab6230f453051f4, 0x7a3206c41000a40a, 0x20058b2510943204, 0xb0b22100bb3200a, 0x3aa31139b63107bb, 0xb2102013501989a3, 0x20b9573006292511, 0xb1e2500910320092, 0xd35008252040a2ea, 0x301cf624216be350, 0x686225045425306, 0x6125120a76210194, 0x340061c22309c300, 0x59062300ee2200, 0xb825003a4b021ce, 0x42530267b3002a7a, 0x401076234060f231, 0xb5673003f730303, 0x1834005846410269, 0x3500a19330055d24, 0x107a3b030e826130, 0x4342400f3a102037, 0xe2300645235020a1, 0x148f1040d7a100], fw [0x21e521008932041a, 0x3321306ad24110eb, 0x203140c6410a7064, 0x3131963114a32500, 0x5c1243071210215b, 0xf253131c2520dcc2, 0x50670243028a100, 0x6a8251042e7200d, 0xb9220066925403fd, 0x350041a72000c230, 0x110e8a210d4c7300, 0x4a124110da214066, 0x721305b823106642, 0x131b6c21408df240, 0x1470101158924106, 0x61221065f2341637, 0x231162b213117824, 0x204c210320e06211, 0x1e7353051b330017, 0xa241095935005a42, 0x13239c3050b3ba32, 0x18a22005a024213, 0xa961201ce2500644, 0x243024623503af33, 0x145621200cc2130, 0x7bb74000ec250059, 0xa251021a35007ccb, 0x30a326412039205], fw [0x136163100873030c, 0x913211362313191e, 0x25006a8231168e23, 0x2006f2120e623501, 0xb3204189121001f, 0x83231f4710415411, 0x300472210602641, 0x2bf10306d624101, 0x22e02134f6321dc6, 0xa100fd010112e521, 0x5029022006f92200, 0x59f2210a9b64107a, 0x630222f0101217b3, 0x5002a222505f1643, 0xa3300003f023005, 0xd22510df825005d0, 0x241060c2020b7863, 0x2271240068d2311, 0x902631149710122f, 0xb2500f6aa3004ab3, 0x1005cc232068a254, 0x1330623021925110, 0xfe20409952101084, 0x214234b25005aea0, 0x30c3620313307200, 0x598205067d2541f1, 0x1011d48202057f2, 0x12131f6431507102], fw [0xc8e100020923005, 0xbd20509fd2040fc2, 0x6401395314151f25, 0x10d78240008b2210, 0x271340063f64106d, 0x523206222430dd27, 0x310a9c3511f6c740, 0x132322511d210003, 0xbb303114e22101b5, 0xb411cf2631037c30, 0x502e823507102310, 0xa2934018be20320b, 0xf2501f6c10406112, 0x430cd2250086e241, 0x16ae242070223122, 0xb710006092430247, 0x204062664116a925, 0x20f303410dfe2100, 0x5c035100ed60211f, 0x63400c3171402e71, 0xb5662106bd243, 0x4d23100db37200c, 0x293401fb634005ff, 0x24209c13501d6d60, 0x414f6a4202d4a010, 0xb482501fc82500ab, 0xa632041730309b83, 0x5206ad231013e214], fw [0x86e25107a3a1213, 0xd2251106f101072b, 0x2140393500066921, 0x4106c612076d2140, 0xe20731071d231148, 0x6643147e32005be3, 0x2306622430fac100, 0x68364201592031f, 0x21a3006612411650, 0x31002ab342163c35, 0xae23510afb7310, 0xad10000657243050, 0xb6310656241102b3, 0x350091601223ff30, 0x6266300d1b2500a, 0xd935107512420428, 0x3300ad4351070225, 0x104a1210034f2300, 0x6fe23113a96321d1, 0x66311663350057d1, 0x106f5241063d251, 0x28c34010361010a, 0xad0000b6b3050634, 0x2411530250073224, 0x216d324108c72030, 0x4af2400650632062, 0xd2410bab203139b6, 0x210a0f3500a9b000], fw [0x2025b0306c76430a, 0x382521507643050d, 0xe3206a8241073774, 0x10a6c35110aa1020, 0x3782250ac6304076, 0xc232100010014072, 0x53076724305ef102, 0x159f341079e23506, 0xb863108b8240116a, 0x10003ff2210ca963, 0x21989632075c2320, 0x6b164109763020e3, 0x3350008a20209932, 0x4101d22150377101, 0x1095101034b35007, 0x592511b8d3030ec9, 0x1010f52341075725, 0x1194564015416410, 0x6912420756251064, 0x212016630217322, 0x32074c231223d350, 0xe52250069f6140a, 0x1e24017547120159, 0x303028db2007c825, 0x107a1020f3e3400, 0x695621073a2510af, 0x6351114d30115793, 0x4113443101051314], fw [0x79d24108d42031c, 0x3c25203a32021083, 0x64003c410210c432, 0x411bf20309fb3031, 0x43b64107cb231076, 0x9731079724107952, 0x4203ba1010c97340, 0x7c8251153f6421a, 0x9f71306eb64306ce, 0x2410513341079124, 0x30801613078d2511, 0xd3821000af321078, 0xb254067520310e21, 0x3162310310e1104, 0xdca320132d34010, 0xdc10300b723116ef, 0x241099f3200637a0, 0x309e710013253430, 0x95e71306f922410d, 0x83410122e2110ce1, 0x30c171011fbd340, 0x6b724103bf63003, 0xa21010e0b2210902, 0x34006b1231052b21, 0x7b122309517130, 0x43ba200b35351028, 0x1a03140c63114c66, 0x2407e36200b24000], fw [0xd5e734027821316, 0x7010407c4234070c, 0x21401fa320147f25, 0x2175523009d92241, 0x3d13101b302500d5, 0x772407c025103092, 0x424252042129250, 0x4d760207bd2411c, 0x732521e8f25315fe, 0x3420df4250152961, 0x3070425107f92510, 0xe8230111a103000, 0x8304071b64103d12, 0x351a09240163c340, 0x202510007ec20300, 0x9020100b210110a2, 0x6400ca9a40243b24, 0x6f02430b153040, 0x7b1213071264307e, 0x92530ec1250070a6, 0x410660240071f225, 0xa8c22102ee34009, 0x432050a32b321105, 0x103089c203150761, 0x31ffc34009b02041, 0x4ec20506df231001, 0x2b1023cd30407a02, 0x310a7e2410ba6632], fw [0x34e20300a261303, 0x5320204102030426, 0x23204c4221037620, 0x4076e641237f2050, 0x960100140510015a, 0xa6410746231059d3, 0x200c19a200995215, 0x76064207ee24108, 0x9724008e0205108d, 0x61312a821007e825, 0x107e725207e62510, 0xba6000114d341073, 0x4241041a10001162, 0x30142420409e1204, 0x290225075464110, 0xe4f311ea27430014, 0x2132099103098eb0, 0x4019010007db2510, 0x724241039d304081, 0x8b3007d7242070c2, 0x40dabe01043c203, 0xb69205126623103, 0x21202154d634071c, 0x243071b231017435, 0xb2623007172410, 0xd64a0102d8b200a3, 0x310107c823107c72, 0x5103f0235153f632], fw [0x1106302089922503, 0xc33100b683500c0e, 0x352001b1041f2534, 0xa5820407a36420, 0x61a4101c3321007, 0x12131cc2a4108382, 0x5108362310879223, 0x7812421cac34008, 0x3424108332511142, 0x24015aa621049d64, 0x164e10002df2031, 0x1a23410ae1100144, 0x21031d782041aea2, 0x521533031d70100, 0x796621129f20517, 0xa9231003810103f4, 0x3040b23230000622, 0x154db120a9a1021, 0x18e102101e310108, 0x7210067225212b42, 0x2418e4310117c103, 0x1150315001b10300, 0x1a1031105a4212bc, 0x2151003251111a64, 0x10db43040315b400, 0xc19643075a232036, 0xfb430804254116a1, 0x407862050281620], fw [0x7772100e2072308, 0x8224208812410055, 0x10122dc340087b24, 0x3087925303f17100, 0x5425207cd64100e, 0x47200b092030c310, 0x220c2030a1e250, 0x130f204087025100, 0x50251024c2020080, 0x1030c7d64110e4e3, 0x1007f10321903030, 0x4c210004be10108b, 0x250007710116c46, 0x200b642400048104, 0x1cdf20505ca31407, 0xc163117231041847, 0x35008a724109af25, 0x107cf2150c8a6040, 0x7bb6430c1900008b, 0x3202171b10300463, 0x30207a2500527220, 0x3f2511a8a10001, 0x2c73117eb25004db, 0xa1200601031f3925, 0x2003310416ae2500, 0x49c1000608351052, 0xb212069724000551, 0x407b264107c4210], fw [0xbc5203171e2511e, 0xc923112f42140d66, 0x20400b4101050d10, 0x20d2933008b22320, 0x8096410bbe203154, 0xa34007e924308af2, 0x41001a1021005240, 0x4f222508a723116, 0x43100066e23201bf, 0xa32001210211d710, 0x23e520402d46300, 0x102420c5b000063, 0x33210303203007f1, 0x108a325106eb640, 0x77102173825007, 0xd2243007d2520da7, 0x62300a210209df20, 0x300012531af52500, 0x844f300ff724009c, 0xba2104d42251cc62, 0x25009e3400338214, 0x20092500a4b30300, 0xe47401c092420c48, 0x35007e362307c024, 0x1049e20304db1000, 0x77b230063c351007, 0x222100611021afab, 0x206487101529643], fw [0x393e3100c710404, 0x320400601020827, 0x2410bb0100178d25, 0x6c52030a8a2240, 0x662200823241082, 0x123202da32003242, 0x2002d473408e6251, 0x1b59250072522119, 0x89a0100e410104d7, 0x1010b7c34000b210, 0x3001b61008df2210, 0x8976300c95350061, 0x7341052e2150a7a2, 0x40af42251339310, 0x8da214158b3230c, 0x8e000016e6130a50, 0x22407f822115bcb0, 0x3080923108cf2310, 0xc1021000d210408c, 0xb251001720101df3, 0x1220152400661330, 0xc7101061f32318, 0x5025000a62500038, 0x103162c6310d8074, 0x7f9231009c1030, 0x73925007f8231063, 0x3340189824307f72, 0x5308b92310c98212], fw [0x11e253190625306, 0x9d351072663003da, 0x2140ada22412a234, 0x104c270306063400, 0x970253012c103092, 0xc241086621219e82, 0x50047b2030398630, 0x6061001cf20103, 0xc820501221030091, 0x10109eb3300b56b3, 0x100ed10300042201, 0x51e1001ff8312135, 0x52230315a4014a73, 0x5308522430897100, 0x15bc6310c1022000, 0xe4102134e2241ea3, 0x3040ba6b410cd535, 0x210d3620010e1031, 0x1333500914254073, 0xb350090f231024b2, 0x34090d241090a251, 0x8463200b9e1000c, 0x8a10022432500aad, 0xb02054e22515aa63, 0x100d210316ab1000, 0xd7253019820208f, 0xc24308566410c3f2, 0x200114a2108f5241], fw [0xecc2500b2324000, 0xd721300de10008a7, 0x22109702430b8020, 0x302d8b100ab12020, 0x8193401b61250016, 0xe6410e82a3013ed2, 0x4016810312d6350, 0x14f3340016310310, 0x88251099e2400020, 0x2510146251171b64, 0x10c782142339a300, 0x15d103053f230083, 0x721010f735001271, 0x308942410741641, 0xb920308432500d, 0x1f35209522310d80, 0xa12012010316c462, 0x30d18351094a2410, 0x14e10217ec102094, 0x925101232520d7aa, 0x2117f8340031d612, 0x87e241011410309, 0x4323108792430d0e, 0x3520876231087525, 0x113cf250002f2241, 0x466251010e1010d5, 0x661300a624007792, 0x50013a1030368350], fw [0x1221021de420502, 0xec1010a7e21009ae, 0x2310191253039340, 0x205f110109e62520, 0x315b1021673100f4, 0x934008e321408652, 0x10146f10013c7240, 0x12bc21009a521417, 0x1b640017b1020ac8, 0x240019d103183710, 0x4017a252099e2300, 0x53224096b73109d, 0x7205010e100078f7, 0x201a6fa3008d4241, 0x16e102019010200, 0x91b400ae72030997, 0x2510d5e000096074, 0x1130410308e72500, 0x1681040992241000, 0xa210066631006513, 0x2019632410163102, 0x98e213089523108, 0x44e300d4c000015d, 0x104065a34008b925, 0x11a33a14000a3100, 0x14e103017d103017, 0xb10308d5641097e2, 0x411734642041d214], fw [0x9ec234141a21408, 0x4da410280204041a, 0x62409e62420e1764, 0x1056a22001b31040, 0x1bfb4201e2100092, 0xb25100cc214006c2, 0x4106f62050120610, 0x398b30084a3030d, 0xb800004a2214014e, 0x73111d3350058a30, 0x200bc205039e2210, 0x925251006321009d, 0x9241138120306231, 0x20eee20520bc253, 0x8c3212006021213, 0x4f1020060b4109d9, 0x2200b23250005821, 0x186d10418691041, 0x86224122b5205091, 0x3241013f2410b462, 0x1300112010f71723, 0x9c2241117825018, 0x5e10401af2130127, 0x731012c10019a822, 0x4007e23401b31010, 0x5a3251021335109b, 0x724102faa21199f2, 0x5106da2050098221], fw [0xe72340a2525108, 0x4db4106db24101f6, 0x1030a6b214139b10, 0x105342030e863340, 0x17a3210a18242024, 0x5a21022210406d32, 0x320d592040a13231, 0xc462030a1224201, 0xf2252020024001e2, 0x103051225017b462, 0x19522240b642500, 0x1dd1030a542041dd, 0x435016171000e54a, 0x32022722020eb253, 0x20a1040f3aa2018, 0xa71040dad73009cb, 0x741045f350009835, 0x10dff3400cd62411, 0xded6030dfc34103b, 0xfb30036cb4217643, 0x3002fe20401d8251, 0x1de6100016874201, 0xbf1020211a200a44, 0x350229a3040f7162, 0xcc02300ce32040, 0x32ba43196334015f, 0x9240093824104bc3, 0x41007c21009ed252], fw [0x36220503ddb1002, 0x7322319021030245, 0x1031148303119f25, 0x138124002411020, 0x3b8304172361201b, 0xf1010791341014f2, 0x200f073050a5e231, 0x15c9350004024206, 0xb3400248253013e, 0x215022d1020c3c35, 0x33b03010c2140, 0xa4e2311751205025, 0xd10318da10009942, 0x3102221030525205, 0x105204021e10312, 0x77351098f2540adc, 0x62105be231136164, 0xa3925100282100, 0x37433008dca42047, 0xf6030a3621400331, 0x2111040e6e642, 0x18df1040c1822001, 0xc2120a30241020a, 0x1010220253024110, 0x1025da2119ad2500, 0xf2520506956401a5, 0x77130994641022a2, 0x140a8f2150393403], fw [0x262203008e2210c, 0xb220403ba604105c, 0xa0202c9a21214270, 0x10a9e243036a3050, 0x2ac10301562231a3, 0x3a130a992541a912, 0x54078f614011a301, 0x62372308ae63102, 0xa81010bda2320ae2, 0x22301f4251011521, 0x77a20201f22420, 0x15f240192510406e, 0x66400c31b04006f3, 0x1206e82210180220, 0xdcf21501542410a, 0x326200fe36030a87, 0x2510a832241fbc20, 0x401dd730124f2210, 0xfd631017ec6410a7, 0xf25203ac64000622, 0x21055a3400292103, 0x6aa215068d35200, 0x5a23120fc10007d1, 0x3410c17b0201a832, 0x17346320a337300, 0xc822040c1c2400a7, 0x12310ed421002672, 0x4020573501a5b240], fw [0xfe6240015f2310a, 0xe224307121000431, 0x224024f203172d20, 0x415f924202ec1040, 0x82e35202e71040ad, 0xd22309ba2210b0f2, 0x51090e253075c100, 0x5a3210ad92320a, 0xd622404b86130a1b, 0x64120e5720037764, 0xf9f73017893130, 0x53820405f1a0302d, 0x810318dd10000a72, 0x1002a810416ce330, 0x10e1604195b10202, 0x2724213ba6030f94, 0x73002d41040844e3, 0x2004810001422100, 0x2c91030e9f35000d, 0x3213010020511452, 0x51c24a43009a240, 0x188cf21192925006, 0x7c35009d7203140c, 0x1010eab3420948b0, 0x10ab625120713300, 0x9e62320097232194, 0x51020292104059e3, 0x1409ff64313e3301], fw [0xb0f2410fd825002, 0xfa10111612500efb, 0x3530a636340ef532, 0x1049d7120b082510, 0x22f2300928204031, 0x5103198e25018a76, 0x31096b1010a35223, 0xb01241028110102, 0xf425102ec10202e7, 0x10108b5205050de1, 0xafe2510cd62310, 0xa2b2130960101074, 0x1100008e3210af82, 0x51183e3400412604, 0x1dff25000d721003, 0x5c34013662100a4a, 0x64106aea0102d810, 0x4027b24106831000, 0x2671010c34340007, 0x41000d732031ea02, 0x52242100011a250, 0x125b24008b82500d, 0xd424002c910402c7, 0x1020e17a30144210, 0x401df30201962241, 0xbac2020ae8251092, 0xd303039810005af2, 0x150c1c2500a0c254], fw [0x2d410202d025107, 0x8f101021f23011b0, 0x100108db20032d10, 0x201a2303032b1030, 0xaad63410e473001f, 0x520214e624017ec6, 0x311074a30235b350, 0xa9a641018e23015, 0xc823403191020a7a, 0x241187a34007ee25, 0x97c2401f903400, 0x7da3030a6e25102a, 0xc102164eb310f203, 0x510313102075d235, 0x17e533001492200a, 0x8963102a71021921, 0x20504b810101e823, 0x30c10303852150, 0x3842250b252420a5, 0xe25100fe21002fd2, 0x13032b10203cc640, 0x63fa21074a24001, 0xed301185320200e8, 0x31300422200b1624, 0x1147e33004dda420, 0x3683400a6d641144, 0xd315094d241028d1, 0x201ba2030319103], fw [0x36c1030ad32410b, 0x8823119256230246, 0x23113526100b8425, 0x201163320ace2310, 0xb822510f9f731159, 0xdb21016d20311463, 0x310278215050d403, 0x10120401f821001, 0xb220202a12300190, 0x60318df6230ae164, 0x203a4a1205c73401, 0x5c6020656252002, 0xe32000381000faf6, 0x42158b3301311204, 0xd6250007f62404, 0x8c3400b6f2310e72, 0x241180c6311fd725, 0xac20502ec7200, 0xfdf21007a31000ff, 0xc240014c2200b6a2, 0x31021c2340fa1632, 0x9c3102103661017, 0xaa2120b682410684, 0x35009103500b6624, 0x30aa2241036f1040, 0x2d8740108da30036, 0xd1031b8623409593, 0x308813420d7aa40], fw [0x185e63115203500b, 0xbb2410bba2510012, 0xa20023f2100ac261, 0x2195b64303fb2020, 0x428340023b220019, 0x2232095f35104342, 0x31772b120004341, 0x18b23202a023218, 0x90250032125002f8, 0x3030522210027c20, 0x315071030bfc2100, 0x1cb25004da20521c, 0xda01023b34002cf2, 0x300ffc23003ba620, 0xd5eb24031972014, 0xfa2020fe36420be1, 0x251190262403b510, 0x3026a23501313320, 0xb773510ae824103b, 0x1103031510212033, 0x5003ac1030ae3254, 0x377102025621400, 0x1b10203a61040330, 0xa200af361203a410, 0x3006eb02202d2510, 0x7bb102007d2320ad, 0xa2410ad92420b8c2, 0x430196221083f250], fw [0x3e225102cd22000, 0x32310075623012f6, 0x3400efa204191430, 0x301bb2101aad2400, 0x2973200be22430be, 0x1221035825201b92, 0x1009c36410b1f241, 0x1c3030393e0205, 0x702500353250026b, 0x232153f10202a123, 0x1012250203ba1030, 0xb192140b9e7210b3, 0x36410ed92030d602, 0x5007d023001a9210, 0xb2e64103e91031c, 0x111000033a4303b5, 0x1020bcc253016861, 0x4186d63115291030, 0x3a3223034d1000b2, 0xb64207eb21502992, 0x31925613186c250, 0x204320307fc30402, 0xfa7030c052521658, 0x25001f2220033c25, 0x13d7a0302a22211, 0x51e10100c760300b, 0x331018a425003a61, 0x2001ba4101bf720], fw [0x16c020508d120501, 0x8f3020dbb2500012, 0x10303a5250034825, 0xb642410c1b2431, 0xc31205041ab310b6, 0x12430c192320b33a, 0x3001952040398101, 0x78d24002e823100, 0x91a210b786310c8a, 0xa240393101040121, 0x3038c2510319b100, 0x8441021105a4101e, 0x4301176434001d43, 0x50882231042e101, 0x6433122ad60418, 0xaf250000930309d0, 0x2310f4035102cf23, 0x102cd22309533130, 0x648634004433202a, 0x34203ef10318ea2, 0x50006061204be604, 0xbf52410bf325304, 0x126301699250195b, 0x61302c021500e832, 0x36f10102411000, 0x36c73203dd1030be, 0xd25202bc20508231, 0x3036d1001ca5a32], fw [0x3dd7300c5c24103, 0xe920205c33410ea2, 0x2101a2a204024223, 0x2098733001db3020, 0x45010300b2a32048, 0x21030fe925002392, 0x100bb06341095623, 0x474102162310005, 0x2061407bb7301046, 0x3410077610044010, 0x31736302168fb301, 0x5781010443250064, 0x8732034421402282, 0x21050b6120539702, 0x3bf1020c4021415, 0xaa10103bf2300038, 0x1040ba0631033821, 0x30c3c2430c802251, 0x5cf350003310202d, 0x5210042e1020f782, 0x20202d2130b7c241, 0x3b722106a62231b, 0xea3500b956411547, 0x64206e921410ee70, 0x307082500c2f2420, 0x41a1011aff224021, 0xeb4203ac10200863, 0x40001a1040412102], fw [0x29723213ad1000c, 0x9725319c3b010494, 0x212087c303165a34, 0xfd01001b912120, 0x9110200db310006, 0x71022d82400adf2, 0x230cd62510315710, 0x3986400c9123115, 0x9d6421597f3113c8, 0x720048e10321cd10, 0xeda320a7c6230, 0xbe664204bb102008, 0x1010cc025000e03, 0x410cbf2310404252, 0xe035004b210300, 0x62101af121002a1, 0x232060120201ef25, 0x4741040dcc2030, 0xf952310c7323109a, 0x13320264232049d1, 0x300c13410caf204, 0x3f3100190d61400, 0x60104206a2130ca7, 0x25110f9210059935, 0x1d920413fa2040, 0x24f30220692150b9, 0x5620048e10208c6a, 0x230ba02410a9f240], fw [0x6e70202ae20503, 0xe12501a04b010012, 0xb210a1930400c710, 0x21470b100ca33420, 0xe821204eb32003a, 0x12240c0e2410c0d2, 0x411a9b64200ba103, 0xd1824202be21005, 0xd101012fa010c34, 0x35009c2250197462, 0x10cbf25100b21040, 0x4fe10402e8232196, 0x66141ce32540120a, 0x310077a20195e632, 0x20e3120823b4102, 0xaf30204c210104be, 0x102132b35113d764, 0x4bb1030c386400, 0x20c3420d6732108e, 0xc1020f0422003442, 0x1004b210103b0251, 0x164373003782210f, 0xc93300541a140435, 0x1001105610143920, 0x507493300be12410, 0x8c6224022a3120ce, 0x625114c3341042a2, 0x41190db030420241], fw [0xd6925101be2300d, 0x1823203763040166, 0x330008e315219333, 0x1679330052a2520, 0x6843400d112511be, 0xf1040d9aa23002c2, 0x120c44252183e350, 0x3d123114432140d, 0xe2130c402540c61, 0x64303b02100d5422, 0x107493500c5b6410, 0x5252030d50251172, 0x310000ed104048e7, 0x30053e3101d5b100, 0x5411020bf525000, 0xe4103110a35105ef, 0x72002c2205000c22, 0x4fe10304fc1041, 0x106352162830416b, 0xe34002de2320e661, 0x1065622100de103, 0x1621324002c21418, 0x7734020257130e9f, 0x2140637a42021220, 0x40475253050df300, 0x37624102542410de, 0x834302d42310cde2, 0x5415e36231eed204], fw [0x17932030d5824105, 0x61250022d60314b0, 0x2402391713057125, 0x310d37101c241020, 0x19da020c2035104d, 0xe252005d201012f1, 0x30542240040c223, 0x803250005932001, 0x2c10404dd10106ca, 0x3500efb204062525, 0x123a824001271042, 0x33963003d435005f, 0x16030f01b340bd82, 0x5000ee3130590a31, 0x1d42251118d6410b, 0xefe3101201040d36, 0x25110af230032bb4, 0x202c632119863100, 0x40c2201d3f35007d, 0x23504c271316296, 0x300584a120632214, 0x1597e31031421016, 0x246230d2c234031d, 0xb311cd32230c5522, 0x4168a3211d2e2420, 0xa2a204195ea42017, 0xba21118ea211b9e3, 0x5204ae2520d1c231], fw [0x484205075024303, 0xf361018a71001985, 0x101016d204036423, 0x10dd025105932520, 0x59c2530158742059, 0x12520980350051e2, 0x210ca72410091703, 0xca323105ae1040d, 0x7c24316756301d7b, 0x3500478220015d10, 0x20ca023501581040, 0xb8c350050b100015, 0x310210e8a400d722, 0x410bc2102014e104, 0x155125011b063214, 0x912130d6e2410966, 0x35103dd7100b0f23, 0x21ea62050d692411, 0xce63200d68242042, 0x6231078f6230faa2, 0x318b335011a9632, 0x98e10004ddb420d, 0x6c2400b8b7310bef, 0xe320844f200eb020, 0x211b42410b956400, 0x456215056c2520d5, 0xe2310d5d25404f32, 0x51013a1040048604], fw [0x31f24106ae73101, 0x3d321039b210100f, 0x25005be22305d410, 0x3001aa4001353020, 0x8a72401a64250084, 0x4e31039524000193, 0x410dbb2240be6640, 0x5cf103011632405, 0x4a100084821506c3, 0x6310d7e34015c124, 0x105ab101078f7241, 0x5082401b816120ff, 0x22100d5764016ae2, 0x4004a22150617351, 0xf5b224054110020, 0x742050da52510def, 0x2510739204083822, 0x40da0254017b1040, 0x28160300b460400f, 0xe305053425005c13, 0x201852302018d310, 0x12396020dde25108, 0x17120938a02059b, 0x252000a250036e21, 0x9cb6400cb32410, 0x39520201bd3300dd, 0x42500ca022505901, 0x4008f2500435b31], fw [0xd5664201a33230b, 0x2204007a2400008, 0x21303d821018a763, 0x190974001bf1030, 0xe4121318763300f4, 0xe22013a97130bc26, 0x3110a9b430d6a213, 0x1b816421a9b61205, 0x6c32108892250602, 0x64205d4104112410, 0xd19214000a2401, 0x20333001b5104058, 0x8230006324001b31, 0x204b72040def241, 0x21d340087e22405, 0x7f24116e264114ff, 0x21005cf1021036b3, 0x36c61302c63100, 0xd5710009e520505f, 0x16400dde24105ec1, 0x4056c2421734102, 0x4e52032363a3218, 0xddb4124a7a100f95, 0x24100d9212056124, 0xaf31000a582031, 0xc903020d1c6410dd, 0x241013132407142, 0x310dcd231019d104], fw [0x126472012ab22016, 0xc4b1015657310702, 0x240107221501d435, 0x1002230006501010, 0xf952511f141000e6, 0xe100039823000442, 0x5105be253052e212, 0x18982250e332431f, 0x90350063f642172e, 0x62009ce250017d10, 0x10e3221413d53300, 0x1f61040639101182, 0xb720063710119373, 0x401239a0310ee100, 0x130d730002f23400, 0x2e23101833240d52, 0x21401e21040d4f25, 0x4052722503762500, 0x25a3301ce51040d1, 0xca30156510001213, 0x200e1c22101dd102, 0x75d2420d6b64101, 0xaf3141ab925004a0, 0x21008372120d6464, 0x10a8da0106012520, 0x5f322108ba22105e, 0x623117b9250000f2, 0x41000b254000a241], fw [0x272104075a24016, 0x1f2510c5b62001db, 0x3240a40101030c10, 0x2671030d1b2400, 0x6632200452312186, 0x631000331010c073, 0x50127d3510578312, 0x1d3a10205f32510e, 0x8023105f110202c7, 0xa23050731005ef10, 0x1084440012391000, 0x27e3100a0a252020, 0xc313007c251007b2, 0x52065010414a5250, 0x241104001210119, 0x45630066e213067c, 0x34005f1b0215f925, 0x88034006501000, 0x647250006a234195, 0xeb311bef631066d1, 0x40dd6213070a732, 0xd93213006425200, 0x63231180a221019d, 0x10006371020b6634, 0x10393501002f2300, 0x21e10400582411b0, 0x32521384a200d782, 0x41002c3120628104], fw [0xdb2540f9a20304, 0xc52100aad1000906, 0x3201084210022831, 0x4001210006a41030, 0x4ca350012cb0102a, 0x81021bffb03069f1, 0x302a71032120250, 0xa6301069122302, 0x733240ebc23406c4, 0x1010683a30001725, 0xdfc24308cf6210, 0x5a3241196e3400cc, 0x86140e176230bf73, 0x401b816320df7253, 0x6bc104068f21222, 0xdc35011ef10011f6, 0x350062610009cd34, 0x29210205823401, 0x7212100de8253028, 0xd103069725017ec1, 0x102f53410de1251, 0x4ef20302f034306, 0x8310306f22151304, 0xa3100f23400dd424, 0x200da25008a63030, 0x69f10223e325015c, 0x1251182820414a02, 0x40009c2410e99241], fw [0x132b34102fc10405, 0x6325102fa10203bf, 0x6400115251135d64, 0x30e6e63108103400, 0xe482540f9e621035, 0x134300e624305083, 0x12032b72010d7240, 0x6d91041e8325002, 0xb52050bef5010078, 0x21201722041f1464, 0x818a3209c72021, 0x960213084440300d, 0xf3110a8da3102583, 0x400f524100f4253, 0xf22531be110212, 0xf63510ef424306c4, 0x10300c92100a1722, 0x10a9b0302c71040, 0xe2b2311355220088, 0xd34006e610303223, 0x43042ea300a83250, 0x6b8102009110322, 0xdeb30032da210e1f, 0x25104eb35006b010, 0x106d91030a3a1001, 0xb5fb03050de3115e, 0x67310f202420737a, 0x100de241045c312], fw [0x124f24009d92230e, 0x8e2410df42400c17, 0x613072a25012a720, 0x3182b640014d2510, 0x9d12141517e10031, 0xd10306052140e9e6, 0x31031a10302a9314, 0x62a221071210106, 0x3225107252510142, 0x2510f42234074210, 0x100a210107411030, 0xb3d2250112241077, 0xa250079135116f82, 0x21191a2501c1b100, 0x73f1021ca221507, 0x3710306052120703, 0x2520377a230e8964, 0x113c8710052d2201, 0x9a82500c64304052, 0x9231185e10100a13, 0x420c59315012a253, 0x726102012624105, 0xf1b121fd610006eb, 0x10216af21206e522, 0x305b82101ce56231, 0xdca1040e512311be, 0x1631011a22106e42, 0x41c9d62302ba204], fw [0x13bc64103e9a0107, 0x5c10301cc3400b05, 0x31200336210edc64, 0x2018622123693500, 0x3cca131d3a643003, 0xa201012010218b73, 0x51018123102de324, 0x104734004df34101, 0x7a25101792540b56, 0xa210c74340175634, 0x3f110018a71010, 0xeab24301762530ba, 0x6200600340034d1, 0x307421040b97230, 0xb24b01028db211b, 0x32301403010b50, 0x220073f103072421, 0x3189a3411c246430, 0xe423500737102001, 0x9321074d2230ed52, 0x305022101edb250, 0x760103030b33017, 0x423501da72500334, 0x1011c1b614015f25, 0x3080524215e61000, 0x330103032d103072, 0x6103012e2101c1c2, 0x51139b643032b104], fw [0x3ac104084d62401, 0xbe234006ea120b7f, 0x10207377210fd124, 0x306ec33000bc2040, 0xc222105efa42011, 0x7240072a24018ce3, 0x4202134011c2203, 0x3981030f1e6421c, 0x24a2302f22500787, 0x102226e2040b6030, 0x407663400cf63500, 0x1ab215071b100072, 0x22410696215066f2, 0x340ee925107a3103, 0x32320202bf62101, 0x3124118806400ce2, 0x35001cb2400fad24, 0x10e882130fac2410, 0xf016210bf52400a4, 0x725106dc2040b2ea, 0x3201982510ef7641, 0x1f90242019225101, 0x323200654203018e, 0x2511e3a203018b25, 0x1076910208b22300, 0xb74205018922412e, 0xb230018721405aba, 0x30078710311c2205], fw [0x150760311d525201, 0xff22301fe2231b2c, 0xb2308c130400ed10, 0x11a8124219343400, 0x1f825107c1104057, 0x9330060a2130f6a6, 0x2301c32100769721, 0x10006030b9f35001, 0xdd7400b8ba011cbc, 0x6130184241002f22, 0x35630401e72210, 0x75b2511df121407f, 0xaa21100125303cc1, 0x2143ba130c6c203, 0x1de2520a7934103, 0xbf1030440a310add, 0x35001d32510e1a25, 0x202f62211c432250, 0x5ca231082120512f, 0x63501fd72510beff, 0x31190d1040f20232, 0x6bf225067134008, 0xea34114096430faf, 0x74000e021001c825, 0x414442031f983500, 0xb5a34001c225123c, 0x53501c3422511f53, 0x3019021040abeb02], fw [0x24a251108f22110, 0x942140637b410e4e, 0x620157135000f231, 0x20c23200032501, 0x46f64319741010fa, 0x1641039d314023b2, 0x520f9e6241b6bb41, 0x20cf302041210108, 0x231040c2e21500be, 0x3210f946410bc435, 0xf7d21400fd3101, 0x96610408b9250182, 0xc710004023203d73, 0x13195e1020cc8a32, 0x228253195b10301, 0x6b302060a2511aa6, 0x2240787721021d25, 0x10ab624007e31041, 0x1d33400809103171, 0xc3500f6324315bc7, 0x23077f100028db40, 0x1dca6120695b4101, 0x22403039b213101f, 0x25106e921507ca24, 0x201d430105f22210, 0x3ef10407772510cf, 0xd501057b3300a083, 0x2106b06030f71641], fw [0x135921002a763002, 0x8b253025425104ed, 0xa23003a250018c20, 0x3084225210c02400, 0x5bb2151af720308b, 0xd342028325101d13, 0x400fb82430986340, 0xb9134002812431d, 0xcc225039720411df, 0x3400989a42118a22, 0x83221213cb3500, 0x71a2150cd73500af, 0x42210c6321502111, 0x104fc100023a301, 0x1663001fd523403, 0x232501a642400fa7, 0x2420815220063d23, 0x208181020f662040, 0x3ab2030f9e214092, 0x33141dca632025a2, 0x5106943500a7b350, 0x2592541d1825301, 0xcc2420c61100043b, 0x1040635210043510, 0x30010252062d3230, 0x24f253122024017c, 0xd205003a204000d2, 0x50024c2420607215], fw [0x741b420bd820420, 0x9e33110062510c9d, 0x70301b0212088e25, 0x2018322002671020, 0x2ec710100124318a, 0xc25019402501e286, 0x4114f7a130732221, 0xeeb2520d4830308, 0x44e20080910019d5, 0x3051ab924002ac74, 0x10106303049d1041, 0x9c31000dab4010a3, 0x2100043d234143a2, 0x1011102040464341, 0xa0f340059934002, 0x88241180e205048e, 0x10419c030501d420, 0x3089a1030eca2500, 0x89710307552140f8, 0x835204093501f762, 0x400482102027b312, 0x539100002a2210c, 0x3e102069f1000151, 0x202066e212010a22, 0x190d62404741031, 0x9616400771204175, 0x1204029a25107df2, 0x4106652100436341], fw [0xef7620050b10311, 0x2341005c21508cf, 0x103153f6430435b0, 0x203142320435a310, 0x53225106f621003, 0xc22304fe101030e2, 0x53106c613030c241, 0x128205023825108, 0x6d2131547a1306fb, 0x22100492250ab922, 0x11a18334023a2040, 0x84d103153fa200ce, 0xb2051a04100105c6, 0x42084410104a9313, 0x2ec73002fd25110, 0x2d2231f59205104a, 0x64104dd1041d3aa2, 0x302f525210282240, 0x21e640028d101049, 0x9314049832401ad3, 0x50183f2040100204, 0x12a30203f22402, 0xe8241039b330117c, 0xa02082825115efa2, 0x1bd31009a72040, 0x89a1040823102101, 0x25304863411ce51, 0x4b81020441350], fw [0x1df125111a225203, 0x4d24111a0241021e, 0xa321228710034a23, 0x4098734007dc2240, 0x343241003e315034, 0x225208971011de66, 0x411abd730088e242, 0x4bc35102013401f, 0xe424005993411095, 0x641003a203182d73, 0x4762501c843401, 0x4aa0208ee103093, 0x8a1210732420dc72, 0x320a32a4108ec103, 0x11cba0102762511b, 0xcb221031974001cc, 0x3100f65251030823, 0x2032625013373020, 0x30631319143501e7, 0x3330049430508e32, 0x500096330051c104, 0x31e2511c2410000, 0xe0340071a21202bf, 0x1001134242090d10, 0x31a6510305832500, 0x3172211dbc64102f, 0xb231105c23208d51, 0x3105b24305ae103], fw [0x1836340179c10009, 0x4d2510378231080b, 0x2040374213192920, 0x41696a3004d71001, 0xabd10101df213019, 0x824010b724107472, 0x10055b7420931103, 0x7192050f4864003, 0x6d241034423202a7, 0x640066433010d364, 0x3089425003934000, 0xab214033e22111b, 0xf204055b10409452, 0x2310a02140735210, 0xd260303bfb4009, 0xa134201ea2401065, 0x205043d214035a22, 0x106d961403592520, 0x3d25005b8332098, 0x9723212530500d92, 0x10031f2510061101, 0x9b5340035225209, 0x27253021a34018b0, 0x2050dd134002fa10, 0x31a0831207b2b410, 0x54a10409fb304031, 0xd210090d10407b2b, 0x310d5e102034e253], fw [0x9811030a4970206, 0x1f3031ad2100112f, 0x64303ef100111224, 0x20c0f30302a4a321, 0x4b4240087e225097, 0x810305ab104211e3, 0x501106243037d250, 0x6d7305062610303, 0xa925103a8253096b, 0x10200e83501da610, 0x20be6610052d3050, 0x98e1040c1822408e, 0xe73103a325203a02, 0x340add340039c251, 0x17821000dd524115, 0x7931000923150302, 0x220053d350098110, 0x2110564310df2321, 0x1a5243095025211a, 0x3241038a25211a22, 0x420e1134004b8b30, 0xe0320095a25003, 0x832411ad33411e28, 0x6310357231050330, 0x4050231505003311, 0x5aa642031d10017f, 0x22051dff240036c7, 0x420823b32037d253], fw [0xa0e6401b2333509, 0xf2a12124f2500e8f, 0x20309d8102039810, 0x205cb30408b82031, 0xa6d3500856b410c6, 0xb34108c02510aa63, 0x5115e64113a3342, 0x9d610405d410203, 0x93102196010109cb, 0x10300c1301041610, 0x5cf104032b6410, 0x2f0323186910005c, 0xc10403e9242140c6, 0x4011fc2510931730, 0x1eb5a0409f433008, 0xa1a140e6fa4108a1, 0x214140f20315b435, 0x88c10004db6140, 0xdbc35103d0251098, 0xe1010989102036c1, 0x372240099c253, 0x3c9213008331219, 0x8e2031b161011ab8, 0x62303c8221039824, 0x1e64641039b2321, 0x5e662403c424103c, 0x22510105205043b2, 0x3120192512339640], fw [0x9e71020a0e10408, 0xdd2500aca2020fc9, 0x350035c3301f10a0, 0x404e630403223231, 0x4bd240012820413c, 0xf2040669313002b3, 0x32127d22306eb603, 0x42b21204272210e, 0xa135003bf10109d6, 0x101041d223116425, 0x20085220001a3000, 0x6c304096b721118, 0xd623013123106613, 0x5018ec2501536100, 0x1b360315b320511, 0x71330055d3021cb4, 0x2140676304005510, 0x41123105ef1030, 0xac6305041025310e, 0x4e3207a364101141, 0x11229214117c643, 0x64f321122421407, 0x1f224040825121e4, 0x35009e76400ba674, 0x95024204002510, 0x73330519fd24009c, 0xd3500adb350249c2, 0x101035243013c350], fw [0x8d5b4109b725202, 0xab030882251098e, 0x632034b3400a1610, 0x30012a40047c2540, 0x44c2320cdd21502c, 0x760309b225111792, 0x4064861405d0324, 0x4442320b1530509, 0xad1000a0e101046e, 0x251013825011df35, 0x2a710011a12040, 0x315a100f9831011a, 0xc710043d2420a321, 0x204eb2410776204, 0x6391030a3364106, 0x37104162d35119c9, 0x20512672541c8433, 0x1fba62311a32310, 0x351323069134111a, 0x121406207420e582, 0x504dd7210628103, 0x125c243032ba3205, 0x8525000e410006b1, 0x1001f74101044f25, 0x20a1b10206201040, 0x44c2512103a0103d, 0xd102098a10209891, 0x10443253167c204], fw [0xab5a120ec910300, 0xaf210067e30504cc, 0x22304ca231116124, 0x168a35112032320, 0x4c3253238e2500a4, 0x12130a891020a532, 0x13048f2321dbcb40, 0x9e772303a33010b, 0x43240012e22106ae, 0x6310ba6a3219b825, 0x72e250070a1030, 0xfa720316793501a5, 0xb2500e3f25009de2, 0x520a4d2511443215, 0x72f3400cb622409, 0xdf2501c033400440, 0x10011e62410e3425, 0x1237625001692510, 0x2d0214066d10204a, 0x24106ca3400a4f2, 0x500012a2105f2314, 0xa32101084624201, 0x2c74101ba20403fd, 0x34012a2242049622, 0x40da710016543401, 0x33d2500490242048, 0xf251094722504642, 0x10175635012d6241], fw [0x48603076010114, 0x9121500f9251049c, 0x1021734a2006bc10, 0x308a42120a9b1010, 0x6b810418a3100064, 0xe32419fd25000616, 0x320f011030a9e100, 0xa1673104f722416, 0x7c2050a9f2500443, 0x2040a89104026a23, 0x2d2a40011e2301, 0x9fe20506a410407c, 0xf21404882040a7c1, 0x204dd1020e6d252, 0xad025001cc23204, 0xe9221073f1000995, 0x2200aad102108823, 0x104e521300911000, 0x92922012e322304e, 0x4241028425302f72, 0x15185e100050de20, 0x4a92321a0920311, 0xb73500a7010306f0, 0x342069510400d025, 0xa6d1030a7cb421, 0x2d625104c2743139, 0x11000b5b24007261, 0x4d32510a9a642], fw [0x9be231076432003, 0xcc62002bc2030713, 0x350185b1000ad422, 0x3177733005512140, 0x844501147b22008e, 0xb10009d922501bfa, 0x4200746040b1b250, 0xa6010006e610412, 0xdd215075ca320114, 0x1001780230179b25, 0x1c1b62309d12150, 0x3552210770a30010, 0x2030a5a25304103, 0x1136f2510145205, 0x2562150eb22410a, 0xdf25303582200505, 0x32306cd742053525, 0x30aba1021c6e1020, 0x2462340563241219, 0xa10404b810011a62, 0x300e9ba0207d8313, 0x6cd10418f020210, 0xd3740028db300741, 0xa12065e324051d23, 0x412646410aad1010, 0x43d25106c41041c4, 0x920518d635006132, 0x5006c310303f2323], fw [0x14b4250174a3500b, 0x202510bbe2040020, 0x2101c201000ab024, 0x8d562307371041, 0x37a24103a2602043, 0x5a411cbc1030aa12, 0x40048931014d3203, 0x5002120b2c2310a, 0xa025112502211414, 0x33013732430584a0, 0x2051c100025d1011, 0x372243003870318e, 0x7210112f74005503, 0x1045930104eb330, 0x49921205732520a, 0x8d10304252201c6e, 0x10112982431e7334, 0xb2410314882100, 0x56c251056b251001, 0x3310017220523a13, 0x301c9f1030303253, 0xf33212287400b, 0x5063002d8a40099f, 0x3030b2ea12152f35, 0xa7c10110893041, 0x3c86320b2ba21073, 0x710003af213127d2, 0x430b66351027c204], fw [0x1183231238b2400a, 0xf124223102501db9, 0x2142175330096430, 0x207cda3120213500, 0x55021207c034013a, 0xb243011822016bc2, 0x1006aeb020f21215, 0x55532005b825113, 0xa625109f83300769, 0x1030b46252059230, 0x1118163003502510, 0x9403140ce3250238, 0xf1000086350075c1, 0x412df2310754732, 0x2cf23512da25106, 0xd73151ce510318dd, 0x74003ce22006d430, 0x406f734005a42530, 0x3aca3012d623108e, 0xe60312d025105a12, 0x5107541030579210, 0xac2101018e20211, 0x5e6300b501030a0a, 0x2420aba101059a24, 0x1135d7410b1c2310, 0x122f0103b1621213, 0xb251074110418ec2, 0x400594251123c341], fw [0xf63350123824103, 0xa9253064e34007b2, 0x1030060a311a1525, 0xe035123073500, 0xbc434002f721405f, 0x124313ed22405eb2, 0x23050d4010b24720, 0x82c2050f9222409, 0x3a31205e4250110a, 0x3400fff104058f10, 0xc2342171b1001, 0x268305225425105c, 0x324305dc2510844f, 0x210ba61012254210, 0x132224210e450205, 0x9a23104e22041c8b, 0x2500ba010418c5a1, 0x20b9e10307e93410, 0x5d02510b6f1030de, 0x420302c910114662, 0x5017a03500c3f251, 0x12631201ad31006, 0xc76030b882340589, 0x2211dd12240ed834, 0x8d3305130b2352, 0x1e9251165e304036, 0xb250077f10419233, 0x3005572120c9c100], fw [0x3dda3005b32520c, 0xf92500b7f1000699, 0x3401418303121f25, 0x229910014432420, 0x88230063f24110b, 0x934021d4204132e1, 0xad22230fde203, 0x1764350037822411, 0x9d350232e3141c97, 0x1020634251183762, 0x3062374309903011, 0x2c2305009ca21026, 0x710007e3101062d2, 0x510856a011190340, 0x229c23003c4b2113, 0x9164206262411422, 0x213038d340051c71, 0xae821307b27120, 0x1225011e262340bb, 0xb1040b5010115ef7, 0x20076c314066b341, 0xc302150bb010202, 0x8822106112531966, 0x63103bf24007c110, 0x204b862006092530, 0x47a2040ba61021e0, 0xa225028822405ff2, 0x520fbb100107d303], fw [0xeb22001e26130c, 0x9d204068724111e8, 0x35003bc2210d3f20, 0x406822530a32b421, 0x1e03400620100147, 0xe2310a20312217db, 0x13161b2400f06215, 0x166340027a32122, 0x6c10003af3130c0c, 0x10100dea21133734, 0x2042a2510a0e6100, 0x125321023b341066, 0xb253066922400a02, 0x3081810304ae224, 0x6672530b1f21300, 0x61a2106622530661, 0x2310fe535218af24, 0x22832001763510, 0x4d76120028304049, 0x62041e63235145b2, 0x410b753500603203, 0x6562510bea10317, 0xad205080110402d4, 0xb2101572500c0125, 0x3064f25301b82500, 0x97631209f823201b, 0xfb3221dd62301812, 0x12034a2250135340], fw [0xb22340034f23216, 0x38250006ea3106b7, 0x25106b525106b425, 0x11da724010ee1010, 0x18830206b124101f, 0x321318dda23029d2, 0x50bec2401efa621, 0x1a330106ad2511f, 0x3520403c33400b3d, 0x2210c7d10304cc24, 0x120d1000daf3231, 0x37b33206693031a4, 0x63400c5122312153, 0x4095222000f3220, 0x3f023110e4f3207, 0x4025010d3101018a, 0x3400080100061933, 0x6a1252231e2300, 0x69e2410bda243009, 0x73121de6101211e3, 0x400856102074a220, 0x1c012400a3a60300, 0x48a320dd9204177a, 0x340189964307d131, 0x608341084d1040, 0x69125204ee603061, 0xa25221dd6430a2d2, 0x2110a91001612341], fw [0xa8db4102b63301f, 0x1723404126100011, 0x2411cd734008df22, 0x69510316272320, 0xc4421306e5251051, 0xe202063963003a6a, 0x321e093141a85340, 0x6376400c2222314, 0x2c23211122050c5b, 0x100027a320009e31, 0x12541c7e2050, 0x48ea300c1425101b, 0xd340152023106d62, 0x51077f71300a1302, 0x8a11040c7d10104, 0x262350c7b10414d6, 0x24106ae232089e10, 0x2084624122f32501, 0x35a2500a1e20306c, 0xe251089e10101b53, 0x41089a1010687221, 0x122f020c9c10422, 0x5763106487140b2a, 0x3030663210142c64, 0x20b1f21008193500, 0x69c22114bd2310bf, 0xa251040c224063c3, 0x41116b221227df21], fw [0x147e25115442410d, 0xa76240183320034f, 0x25009a020203f1a3, 0x20857a4107342510, 0x19da320897b4008d, 0xb303067825007242, 0x5106c31001070220, 0x6ac2400ae323114, 0xd3500d582251520, 0x2510d15a21159135, 0x71b2410a8d6210, 0xbdc213003421008a, 0xf3421e3f314151a2, 0x530717251197b240, 0x19992501e3410006, 0x712410114a310978, 0x10010a1350169c25, 0x6ae10200baa210, 0x8cf10406db2100cd, 0xf1040704241017da, 0x320267a400151302, 0x2c254002a2430c, 0x3a25000262530579, 0x3120ad1b42002124, 0x204cc230160f2500, 0x202530f2d2030c9, 0xc10321852500d932, 0x50143b2410017252], fw [0x12fa121e646300d, 0x5e10419343500463, 0x2050bfe235001023, 0x206fa24007697410, 0xe472050bf92350b2, 0x721004d5245187a3, 0x50070a1002396202, 0x93110405a921323, 0x3b2200c9d1031d09, 0x350063a230091a34, 0x19746430e736400, 0x882310009310101, 0xb2501d51251002d2, 0x1018363500940210, 0x2a2320bb834109, 0x8ea13075a252024c, 0x351013e210198432, 0x9f32400042231, 0x20922018d8205047, 0xf640001730200b73, 0x3023643510239313, 0x1ba83500637a2100, 0x113010fe6250150b, 0x2040cec1041c8c25, 0x1117c1010bf02150, 0x7462412178221097, 0x8a3101ad34000b63, 0x4008fb1030cdf101], fw [0x2a46400dab1020f, 0xfa20200952210e5c, 0x25014b7204004a32, 0x7b224115f92431, 0x5bc221052e21400f, 0x302089a1000e8e2, 0x2400022011d35205, 0x940342099321009, 0xd8a31068d342038a, 0x340007d21011cf20, 0x5007b23108c82500, 0xebc3210d5e10300b, 0xe243095c74100ea3, 0x3096b10313e2240, 0xb7251238b2500d, 0x56103079c2500787, 0x7410d80103079525, 0x2095c1040b962501, 0xadf3020902350057, 0xf25114ca23214c72, 0x5402013300cc8102, 0x159524315657411a, 0x29100159423414e4, 0x6420acd240000022, 0x1076422105417141, 0x6b624004ddb20158, 0xd2530781252021a3, 0x2007592430359340], fw [0x86724009c31041a, 0x2962401aaa21078b, 0x21017b5214084631, 0x2050df2107e92230, 0xdb8102060a24100b, 0xd210032f3420a491, 0x24921040c42221, 0x110252034322509, 0xad1040393b020d35, 0x10300fd320162723, 0x12272201bef6030, 0x1883030db9252010, 0x125214f7a4214163, 0x500ba6b311520241, 0x7fa100078f7131b, 0x6b740001821216b3, 0x34000f3223054e22, 0x4036325113503400, 0xfd3500435101128, 0x520507c023122576, 0x2111de2230215220, 0x7be25007bc25404, 0xc42520db81040d0b, 0x250098a1030c4e20, 0x405ac2510a161000, 0xb8620509891040c1, 0x2210bc52500ba67, 0x2008fb100053a224], fw [0x6dc25016432310e, 0x102510085223158a, 0x2530a70a31163f25, 0x40245a310726a320, 0x82e23403472500ca, 0x1624163824205f1b, 0x13041a6320101223, 0x51ca32082425101, 0x542421a4c32005c3, 0x3231937350161063, 0x1210408972301, 0x56f30324592031ae, 0xa204077d24003223, 0x53014c223014b234, 0x21b03520a8910003, 0xa66320fbd351077f, 0x623077063110f125, 0x20a4aa310b5c2400, 0x8783300adb3401da, 0xc20413541000bf92, 0x3008312030345350, 0x431003153401e, 0x2924003a824107b2, 0x100009b235014621, 0x40211a4016542510, 0xdd2102054421509c, 0xb1040a5f34000112, 0x4007f82410128253], fw [0xe7310309c43040a, 0x3210404ed100014c, 0x230006110315d964, 0x10d392151f6aa101, 0x5ba24100551030e3, 0x81030dcb103018a2, 0x420598204010c210, 0x82f252086525404, 0x99252019123422e6, 0x632007b23003f163, 0x2003f2100dcbb300, 0x85a2531d706400a1, 0xb1030f122510c0c6, 0x100048101128f205, 0xd2c2510fc2a1202, 0xaca310a1a2040abe, 0x100100f20307f620, 0x304b02151801b231, 0x5a32540f19242012, 0x8231165a23115bc6, 0x4107a52400dab100, 0xdc21305901010e, 0x1c1021654231025d, 0xa0116522510da710, 0x30e3c23008822411, 0x7f320414706200e1, 0x7101003810219593, 0x501159b42008c223], fw [0x15f3231084d10009, 0x3433008a7251040a, 0x20201502530a7010, 0x401bf23209f83241, 0x6c12431fa86410a6, 0xd1020d4623204012, 0x2066a2500179223, 0x60521500911040e, 0x7725406932040a53, 0x30508c72500ad934, 0x1062810001b82510, 0xa6010303a334115d, 0x83030cb520515b8a, 0x4208652510894251, 0x180b20206f620401, 0xf83020080104186d, 0x71211472150e8910, 0x300771040bc82410, 0x1a82430074102227, 0x12500661340006e1, 0x40880253001e220, 0x142213081810015, 0xce23101a32420cfd, 0xf31249a3020c6522, 0x190101018e2401, 0x17c6030005340084, 0xf2320dd2721098ab, 0x21019c2311c1b621], fw [0x16330036fa4312, 0x4e20306b4253036d, 0xa31170b243191020, 0x400d210108e32540, 0x3f2353084222000d, 0x524216436410e1c1, 0xd852310ec8212, 0x81863115c620310, 0x46b4115d13501317, 0x205025e321020922, 0x1f722500ba1040, 0x1f4253020020508d, 0x425101f224308d12, 0x34000b20401ee252, 0xa9b104069325006, 0x3120511cb6031631, 0x6410eaf2520060a4, 0x1006731101f12050, 0xaf63210a8d1020a2, 0xb3400315a3001df2, 0x51160423108ba251, 0x8b9241195e62001, 0x8c31301d6350018a, 0x2210052210034b33, 0xe9125208561030, 0x5932102c9a4101c, 0xa25100a210401c52, 0x4218b8230009c104], fw [0x167625301a835005, 0x9f2200a4aa32010e, 0x104092825402e130, 0x2174624211de2250, 0xe882210925241174, 0x1253001aa301cbc6, 0x21024e21401de230, 0x1a6d3400ee821202, 0x482340919253023d, 0x3500edc1010ee425, 0x204eb3400e731020, 0xae11030ad1740091, 0x3251023f2340e6f1, 0x4113501648243, 0xf720404103410b, 0x3234205c322412b8, 0x340191b20508ee74, 0x11028323031a1000, 0x2212510ad110408a, 0x11000e6325100e41, 0x4021e24301bf221, 0x89e10008fa25103, 0x8d3501c2c2400da1, 0x20404ca3400ac710, 0x3009160302b33030, 0xa5020317122511e2, 0x9250000123002202, 0x3400de1040654204], fw [0x9722241caa73000, 0x1b64101872040153, 0x1040102220051c63, 0x20f71103050ba410, 0x792300f4ab43113, 0x423103e9a3201c52, 0x500f6a1040099221, 0xcc8101233923007, 0xb02501206b030221, 0x2100f33212013a10, 0x21c2b2500eb21000, 0x8ec10402a2220031, 0x3a310f292230f8a6, 0x3001f8213012f104, 0x493321169124301, 0x2c1020e2b2210459, 0x3510012610013322, 0x50d4922022b43410, 0x368330020c2100e2, 0x722100c234100336, 0x2302b83020ab6242, 0x111aa030b6fa3113, 0x76205093725216ab, 0x6411e49732044534, 0x10afb10309322240, 0xb9250026e220037, 0x620308b224101141, 0x4046b352092b231], fw [0x190104077b25301, 0xd925013802520b6f, 0x1040ce6252005561, 0x2048423117c02430, 0xc7b61300b1331037, 0x71000d6924217b92, 0x31099c2510282221, 0xb527320f1223115, 0x997230f9f1020048, 0x6430f9d1020f7110, 0x208bd30209942410, 0xa8d7210038a10017, 0xd104098f2140b521, 0x303b11020f6a101, 0x12287200eb2b4100, 0x806120afc3400983, 0x2510758252007fb2, 0x10ee42420f8a1030, 0xe3f24008cfa20016, 0xe104003364313b22, 0x2501193011ba8330, 0xc320217a12140f, 0x493100e342411b35, 0x20516dc302096b74, 0x101631040f4a1031, 0x3d4642010f2200b9, 0xd34302a9232024b2, 0x4020511000619340], fw [0x1000104032125107, 0x5521503cc1000f69, 0x203031f2431f0310, 0xbb010109bf3011, 0x1552500749310098, 0xa101009c63101bf1, 0x409cb7210122e01, 0xba61030f4e24203, 0x1e2210f4a10217e2, 0xa401cd73500c0ca1, 0x300523120ba01020, 0xc76230b9e10209c, 0xf25101ca35017526, 0x410fe31010fa3220, 0x113d30415223100a, 0x7b340072d2240284, 0x2430ca961400ba63, 0x209c925101aa1030, 0x594242007f6141d0, 0x124000b264200d72, 0x300b692030fa1102, 0x776230f9d10301, 0x52251015e22009b4, 0x2530ced2040e1c64, 0x21c6330172e6411, 0x7112140b0530302f, 0x22520f232420b013, 0x350f8a1010061624], fw [0x1ea25002ea24308, 0xa72500a23251001b, 0x63102111030a2123, 0x1131234013056140, 0xf9e1030c5ba21035, 0x92430beff1203582, 0x540a74340006a220, 0xa112510df930103, 0xefa120a0f2530fe9, 0x2400a0c2340f8a71, 0x207bb720000b2500, 0xc4035306db340031, 0x310111acb4123cf2, 0x320003500839303, 0x4e21003472510d, 0x1e204019da420c3e, 0xa3113bc7400f8225, 0x112067030a002540, 0x1e2101031d60200b, 0x26320313100071c2, 0x2419c4b030fe3102, 0xf1825001dd10417, 0x8264209fb2240ad1, 0x72009e7743066a20, 0x200ed64201123310, 0x1d0103032b2430bc, 0x210308422210bbb1, 0x30eb223101d5225], fw [0xa662420a0c22403, 0x45330025d10401ff, 0x31203ab204005564, 0x21046102007f1020, 0x15d621017a22009e, 0x82410a5f25401146, 0x320a497410347210, 0x153621098aa4003, 0x97254010e61204e2, 0x2031d0524020e5b2, 0x31835001dc2520, 0xbaa3040245104038, 0xd241038c253165f2, 0x500a482430a33740, 0x220b1000a462530a, 0x4125108922150fbb, 0x7310dba204030321, 0x3022f2400a7e2510, 0x13a64101bf620105, 0xc103098825108002, 0x510038610022d104, 0xed63207942240b, 0xd3313012f6310a2b, 0x253021e632179e24, 0x31046103183e2520, 0xaf33208672150a1, 0x6741088e2210a9bb, 0x203937120d90303], fw [0x19d64202a463210, 0xe4f2002a710402a4, 0x104024b23222f620, 0x5109c22303e22420, 0x15d6411fd6731162, 0x3640065725100992, 0x521754b4001e0220, 0x4b864103d42530d, 0xabf0108dca120a9c, 0x252002c215031f23, 0x1037d242035c3500, 0x236232107a103068, 0x525010a91030f692, 0x50111a10015f8304, 0x28d104001d20507, 0xdc2250efd2030c7d, 0x1001008232029834, 0x1029522105192030, 0x80632007f6340ce, 0xc1030ec1202017b6, 0x41007761305b8342, 0xc225028110403, 0xc33500c9da041447, 0x35006c821515e534, 0x823b310ff31010, 0x3af2510a60741032, 0x42520dab50003552, 0x1002671040060631], fw [0xc5922505c133012, 0x39a43078922310d3, 0x10200d731400d334, 0x100d26420c2c3051, 0x81f2140c9d1040a7, 0xc10002512030ae72, 0x5100c76130d0e342, 0x1eb5a0303b234002, 0xd2102105c2021046, 0x7210a7010006c764, 0xda7b30005d2050, 0xabe742016534101b, 0x3623021720104072, 0x4118d02520ada251, 0xad925204357020a, 0xd4252001a10000b4, 0x614017b6211e4973, 0xacd25303ff2421, 0x74e2501d3aa030a3, 0xab040ac8251080b2, 0x50ac22430268232, 0xe7a2150c7d10400, 0xad250036b24000c7, 0x100016e62300e825, 0x103f025205073400, 0x2ac1040a4a100012, 0xe321179033002183, 0x1300a26230163621], fw [0x1bf621018b3200b, 0x1d25413d62340193, 0x31403131040b1923, 0x4022722110c02500, 0x2592240d5ea310ed, 0x2330030d2410c6b3, 0x51095e62101b3643, 0x1f66420158b1209, 0x522210eb2641013c, 0x25100f72510cc810, 0x402752510393e300, 0x9ca4101aa642136, 0x9220084320308c32, 0x5111d125001e2642, 0x18ff24106a825204, 0xeea310afa25300b6, 0x3500ca032111ed30, 0x5193423102fa1040, 0xeb2520af6253095, 0x22100e9252017d6, 0x209282500acd250, 0xba8340029f23202, 0x6b3131ea43300245, 0xa200a8d100043125, 0x40d243420ea02150, 0x12d2100f1d25102e, 0xc10301f22210f71b, 0x41042522400e2252], fw [0x143f2500b9624019, 0xb7251014320202d4, 0x101020a6131aac21, 0x118810404283500, 0xb5c25304ac253059, 0xa2102d4b3208773, 0x401b57b0103f5224, 0xb562420b552530a, 0x32a1208672142492, 0x10006e662014e625, 0xb5024218902140, 0xdac312098f20401f, 0x6632049925115311, 0x241643013a631, 0x10cf250034c24005, 0x90a4100dea410fdb, 0x3520187203187a24, 0x201bc33019342411, 0x12b2201475a10033, 0x104112f101032d1, 0x4032b6320b35253, 0xdd9205193024305, 0x7da420b2e241112e, 0x252064f341047625, 0x1112a2500ba0b010, 0x31d104031a104031, 0x910416a1350223b3, 0x501b7f215010e632], fw [0x4d2330108721503, 0x931031529100085e, 0xa320c9db31192420, 0x5038f10322776231, 0x61d34008b6232118, 0xd101024563202926, 0x2111881030241623, 0x8b22310b5c25011, 0xae10216b33501182, 0x103017d632017b63, 0x104e525411ac1040, 0x3af2020b802510dd, 0x72120b7f24122c23, 0x30046b342006eb01, 0x4df22404de25403, 0x771040d56101022d, 0x62309c22400b0125, 0x2005230208c62231, 0xb5a25011072510d7, 0x620202226321d6d1, 0x36c1040599320, 0x21e630195e63000, 0x1ba1001636311169, 0x25118af23113df60, 0x41534b0418a92410, 0x15d6310db8a210b5, 0x2741055ba1302116, 0x4201536310a6e312], fw [0x8935002926410b, 0x53250028a6130bc6, 0x25400003200da710, 0x402c764301b3b410, 0x6dd2100344331170, 0x4204050733010aab, 0x1021eb12069e231, 0x249263003ba10215, 0x723500e5f2101495, 0x2521239a04001f20, 0x1002f25102221011, 0x1b01020012710091, 0x8225014720512c92, 0x41ad2b010098352, 0x960a31035f2420b, 0x521000b9e7410060, 0xa100687321019d63, 0x20b0435019096211, 0x1d2103031910105b, 0xc30402fc64103a41, 0x4008e32312e4631, 0x190623126623005, 0x7024002a862308cf, 0x6420cfc303013aa2, 0x114d62400f8a6101, 0x8ca33019b724113b, 0x4250001ab3003981, 0x416dc342135a204], fw [0x7f6205164310200, 0xd02011e5ba300e89, 0x10207f220502ad20, 0x51a2124201e33310, 0x36f1000187205236, 0x43100561241058d3, 0x240bc82511228103, 0x118273111f11020b, 0x68330076321401d0, 0x6420dd210403f110, 0x30398b40118e6400, 0x2fa62000ac2020be, 0x52531d1d20403e91, 0x40f512400a8d620, 0x11ea25002a864306, 0x8d3120be024202a4, 0x63008c7240038e23, 0x100b735011d71010, 0x3d1230120d10311e, 0xc2500bd625301b62, 0x121bd0b03171e210, 0xdb810304cf33011, 0xcb101053f2510b45, 0x3510f47210053d25, 0x304df24303cc1040, 0x3622030bc274201b, 0x36130bca2530d151, 0x3232400122100], fw [0x6204059e22516, 0xf334003ba1000222, 0x6420e1c104054b31, 0x2000123103346120, 0xf92120ba334002f, 0xc621006110002fa6, 0x1008d42120435104, 0x32d63103dc30207, 0x266411973241059c, 0x234042e104122810, 0x10e20b031dd02101, 0x98e24013cb340123, 0x8251164b20504fd2, 0x4302d47301294351, 0x10bd31002e76131a, 0x4925400d8350020a, 0x64306b1a31039310, 0xbc2100031a6310, 0x41a10311ac100101, 0x3205029331003b02, 0x141e556421a3f224, 0xc0e25109fc20404, 0xf32410412103118d, 0x603048c35002d264, 0x30b9620322f32400, 0x1ab2051b6120402c, 0x9642081f21211142, 0x502c7623074a250], fw [0x2852520e651040c, 0xc62030c752510016, 0x3400c722310c7124, 0x31186215153b2150, 0xd9a62312142500e2, 0x100010a25003346, 0x420120a100c0c102, 0x4821040dabf2104, 0x7f102032d6211efa, 0x6200db3a3113aa70, 0x1032b63112061010, 0x38c2120bb8240003, 0xf213126a25305c83, 0x51167b30307c2202, 0x25d63201a82410c, 0x582530c56254121c, 0x3040c55254031a62, 0x1009522300c83120, 0x4f720411c5204125, 0x92400393f1202522, 0x500e381040313623, 0xfa350019d10102, 0x4161305b325315f6, 0x34003e120214ff21, 0x5030c63104501021, 0xbcb204114721405a, 0x3243126410323391, 0x358221127ea20], fw [0x21cd640009021503, 0x776230b9f3400cae, 0x25414cd330238f60, 0x323631001b262140, 0x26520408dca320a7, 0x52531a0624212b52, 0x4003ce2210ec6621, 0x1a2961302fa10014, 0x3b71302a86130ca0, 0x245060122404c210, 0x40e28304007d2240, 0x28db10022da01007, 0x923104bb10400902, 0x50c3e1000163100, 0x1e5e20504b810402, 0xa8b410f7c2200683, 0xa2104602320ba673, 0x4463511abf2141, 0x9f124305f12030a5, 0xa22311ae72001012, 0x5300d210012ac252, 0xc862430c5825211, 0xa222302926310e65, 0x7401e55610028a64, 0x30e73104059e2540, 0x412100191e2300ee, 0x3212071ba310e6f1, 0x300542210a6f205], fw [0x19272520122f3114, 0xa32020ed3104063a, 0x241195b640131f10, 0x4051610402872150, 0xbef4030118240028, 0x120300b4204050b1, 0x413072531b11340, 0x633253172922503, 0xef64102e764303a6, 0x6210165351002021, 0x20e9a332126e2410, 0xcd62521a5f64301a, 0x83300281a430cd52, 0x5112c82120d5eb01, 0x13a52500cd02540c, 0xce25102d26130621, 0x2320e623400267a3, 0xbb210085e6320, 0x38f62102c963201a, 0x63521ffa2400eb21, 0x305ac23103cc623, 0x48125106a4a1204, 0x7e25010f620410b9, 0x350025720512c310, 0x30ba6a21044c3310, 0x60d25104dd10304d, 0xb10304d910409bb3, 0x40003e30104d7104], fw [0x4f82201e733500a, 0x7c62003ef631132e, 0x102062122103b233, 0x31d61008a11011, 0xb5c232018a24112b, 0x52300ed13320d242, 0x530670350073c331, 0x13541040d1f25113, 0x1f1010ec83130def, 0x25016f0b040d1b25, 0x204d825208d0a410, 0x664251030e201067, 0x2224166834004166, 0x4208b024003bd202, 0x923010d15a0104, 0x1261403cc613007b, 0x2200d0e25308aeb4, 0x30012b410cd02500, 0xa9bb4200fe3200ad, 0x525303be62404ba2, 0x5005e222103ba634, 0x5241040e7b30400, 0xc420405f821001d7, 0x32101c6351129820, 0x31cee2400d7e3200, 0xedc1030abb2510fc, 0x7203051c103036d1, 0x218371000116240], fw [0x58f1031d5224103, 0xca411bb6234042e, 0x623047463109b221, 0xd71243062b2511, 0x39110303ee3230cf, 0xd10000c620400043, 0x511abc254041a614, 0xfb20417fc10005, 0x232520123221051e, 0x25203f7340041262, 0x401bc34003482400, 0xc7e20312287300df, 0xf330076a33113541, 0x201a3250020a102, 0xd522241754b3005, 0x152520d4f234016c, 0x2401bcb202045064, 0x1171f25002f42010, 0xf1e731051821013e, 0xf621001a60219733, 0x5010d82020334632, 0x68525109cf21213, 0xdf6210d392320493, 0x221032b621055c23, 0xd352210f1e1030, 0xcc81000805221167, 0xf1001a8b24303f16, 0x211ab81000db8b01], fw [0x1346103051c64103, 0x4da41047464103a4, 0x631100134117e210, 0x1029733408d06210, 0x481030948b4206d, 0xb254039b3130cc86, 0x101b276410086320, 0x45521506fb22006, 0xd325313ba1010167, 0x2041f89310038f10, 0x4a931209df2040, 0x38f641041b312166, 0x1312144260400331, 0x31940240049d641, 0x5ab10213ad10208, 0x9a3114557302074, 0x20406c62310d9324, 0x30ccb241075ca212, 0x2e661004506310d8, 0xd253011f22400916, 0x2001b1010b0db02, 0x36f643025b35302, 0xd4100036d6310879, 0x321019e22006b335, 0xd782311a463300, 0x6be21402c7101048, 0x2621047f64305472, 0x1006632210590102], fw [0x4be624009532002, 0x8231305ef10404bb, 0x6310dfa234025424, 0x2071d2431b7b6210, 0xd9730304b2612001, 0x531204fe61200863, 0x3000283030149312, 0x7f104068021300, 0x1a64201225030077, 0x1030074104156564, 0xd88203036da411, 0xd52251070d22108d, 0xa204117db30006e1, 0x300126321801102, 0x11d33300f8f20503, 0xc4631072d22003be, 0x61405a234206fd25, 0x30b80250046d3400, 0xd561000061104006, 0x1010a7ca4202142, 0x5103b56310064341, 0x2a0343005510213, 0xd4103057db1212e4, 0x1010dc72510d0224, 0x115477130d662030, 0xfa11030f9f103233, 0x9240002e3240f9d1, 0x403a6100017a221], fw [0xc1321062810103, 0x13b0100583120b2e, 0x71204fe63204fc64, 0x104166320d742500, 0x75d25200b4104007, 0x2210006064200b21, 0x20e302530012a31, 0x5d52320e2b24108, 0xdd2040e9eb010dab, 0xf3104b260102fd34, 0x304ed62314213120, 0x6f1101072c305003, 0x8a211c8f25120656, 0x4303972050541a23, 0x10a271321bb20204, 0xd963200a21031399, 0x24213ef104009c10, 0x1074d2340012a410, 0xcb7210052063405c, 0x3221074934011efb, 0x112d72310b12340, 0x48b3320fe31040b, 0x3d22405be22116e2, 0x7200038643015c21, 0x41c2060303e96320, 0xc1e2501fde30407f, 0xaa410dfe25213ad6, 0x3001522140729243], fw [0x300341010e10202, 0x55205075d2210474, 0x6210c222531caf24, 0x196161203be1031, 0x8273040970351137, 0x521502d4b4217bc3, 0x400faf71001ee214, 0x13df1041c2b24003, 0x4822012532410fc6, 0x31513d710100ed10, 0x2146f1010dd03521, 0x82bb0106f171402b, 0x520403e9a42039c2, 0x4009e52030650103, 0x91621143210203, 0xd22050e6f631071b, 0x712077d2420e4c25, 0x100de10105206240, 0xb03050e9e10006c, 0xf22401f4214055b6, 0x41051c62100d2102, 0x1ec20407792040e, 0x4325116f4225042e, 0x613077224200c710, 0x301e32050398a401, 0xd43a3003c4a41047, 0x25007682510e352, 0x531352a1000ba102], fw [0x6c1224088d35006, 0xae10400a26030cfd, 0xf100e4524004bb62, 0x105906430cc82140, 0x58f614038a34108c, 0xd3301c1e2430091a, 0x4004b2632028f204, 0x150c20504b824103, 0xbaa010eb3254069f, 0x101013a1011c1723, 0x10cb52040c31a120, 0x75824200de630108, 0x5103141910003f31, 0x30e9b7411486104, 0x49d631012f10107, 0x522310104305080f, 0x3300e48224042422, 0x7f6040ca72251, 0xbb735005ab643230, 0x734001201010a636, 0x3000f63050772221, 0x8df250156625000, 0x6e60313bc730146f, 0x1030038a20068310, 0x4062722101141020, 0x6322321b4f250073, 0x6231048263100a2a, 0x421517e3010d8331], fw [0x9803400ed122118, 0x9d350012c64009e6, 0x3510f002510df620, 0x5114d33113bc7101, 0x88ca201293332021, 0x9210080f2510122f, 0x321bff1000d5b204, 0x550250190d10004, 0xfe64214691031c5b, 0x2410ef625115c330, 0x5017d102017b1012, 0xe235113d62350b6, 0x834007fc21409663, 0x4104ed64302a3204, 0xf1b250111ab0207, 0xf9254016e1030f1d, 0x24100b462423b525, 0x5ab61309b53501, 0x871a30079522306c, 0x3104010a2010d9c3, 0x3004db62405d4621, 0x16310108d330301, 0xee25115be20504d7, 0x632052c252066834, 0x1534100015d1010, 0x5cf64106b8103046, 0x1205025f2041c352, 0x42015310105cc642], fw [0x17f925006cf22101, 0xb310310b23510e6f, 0x64105ec6230e0c34, 0x1022d10011157300, 0x5c3324062863201a, 0xa10201aa60402912, 0x1400b82200c29350, 0x67322102f42140d, 0xcbb401e8b251160a, 0x205028922506ba25, 0x105be3240516b100, 0xefd2500be7251057, 0xe25005396410f2d2, 0x510f2c2521115103, 0x994a310f7163002, 0xdd2140926a420832, 0x24305d4641019d10, 0x2036fb4103e83420, 0xbb733107b3310070, 0x20405cf62102702, 0x400d7313041aa20, 0x84da0101901030a, 0x1d3500a6362017e2, 0xa0301c3221208520, 0x5050df2006eb1040, 0x51663206e610202b, 0xf221018a32006722, 0x200f0821315e0250], fw [0x2db2041f4fb2415, 0x17e200f5125001f6, 0x102071423218dc35, 0x43120301f83420, 0x281100066d621062, 0x864208002410dc06, 0x40f6b7410926a13, 0xa3263014d125201, 0xe210203c4b300748, 0x202032120306c710, 0x2155925214a02500, 0xc8f224075410400f, 0xd330043f32307572, 0x2501d0102025b250, 0x323020c162510a, 0x2721203c53400877, 0x35005d0320074210, 0x20f5a231151f2101, 0x6a43040f5625306d, 0x9a120ef92400c762, 0x14072f350095e102, 0x19661001599b4106, 0x2631042a21324b8, 0x20505573310fe725, 0x10ad31509ada310, 0xce825121dd100030, 0x5204112f10214a22, 0x520302221085b214], fw [0x185820402456200f, 0xbb7410ca722407a3, 0x10413ab203056d21, 0x511ac10302451020, 0x24c331024110307a, 0x6352066730200747, 0x31801b2005a7205, 0xce522406a464117, 0x4e204079610201b3, 0xa010beff2008c825, 0x107127120fb42411, 0x3a3302022d10301b, 0xf6311b1335007442, 0x20022210205ae641, 0x85f20415a810407, 0x93340195e6100b6c, 0x35109ffa230fde25, 0xcb30406506420, 0x353203021d330077, 0xf102054121402111, 0x207c522108ae243, 0x6eb10104b720300, 0x9e35011811030f8a, 0x7420122e32020a10, 0x311efa411be82410, 0xeb2a4104ed10102e, 0x6235046f313058f6, 0x24033c203116a103], fw [0x10012230f1235007, 0x6205045325011d2, 0x741200e210055b10, 0x69f6340f941020, 0x95630108a5330038, 0x12140281103112a2, 0x40ec6a320061604, 0xff82320c592350a, 0xff3500691301077f, 0x2210ff225211d210, 0x400b410006cd6411, 0x63020508fe23109b, 0x6302027210111cb1, 0x205d4631090e234, 0x15d5221021e1000f, 0xe53121cba3400800, 0x20106c4642033321, 0x405cf63112ec3132, 0xc164002a871005c, 0xc632025d10202d4b, 0x10541103021e101, 0x114a315089021006, 0xbc6320128201199a, 0x10008e7254011524, 0x206b864114a82050, 0x25a340043125102b, 0xfb4004d332006b06, 0x43180172015b0252], fw [0x6d964212281040e, 0x36240078220302bf, 0x10123b5240080110, 0x106ca3100e6f1010, 0x7b2a311206a400fc, 0x263209482420fa6a, 0x2313662150176341, 0x9442211ef521003, 0xe221318e9230123f, 0x202102b242102825, 0x40b0635222336430, 0x8cb21301ea23006c, 0x463206c3621084db, 0x102a81030b2a350, 0x93c203161010110, 0x1b252120610406b8, 0x6210eb2631236372, 0x24930117ec6041, 0x88ce10088a22406b, 0x61317ae25015d91, 0x31547613100a254, 0x1f012031abd64011, 0xf11041a1d2050c61, 0xb0205aea2116b820, 0x3029210102c7a211, 0xae1e1005ec643065, 0xf301028a1031d502, 0x4106f1a4306a4631], fw [0x84110203c223410, 0x732320421204041e, 0x2040012b20075463, 0x1065061206f17230, 0x5ea20512c3a32182, 0xb62105f1a43091e3, 0x42106a2530038640, 0x138d21407c421402, 0x8d6321b166401547, 0x2131ab120302f533, 0x10fc934023213200, 0x2e7103162725002a, 0x410002f035310467, 0x41021331004f0324, 0x352101db862310, 0x5c2420b32352105b, 0x25308f3340002320, 0x20281621206d2040, 0x20214040123503e, 0x20402d4a410d852, 0x350e73a301e96253, 0xe7f250104435007, 0xee2401610102003c, 0x220104c25302d210, 0x3189e25000242010, 0x20a60302c9102079, 0x821202c710302d2a, 0x30018625001de332], fw [0x1c8b240017a25003, 0x2d1011bea33002d4, 0x631104434012fd34, 0x2042524003db3301, 0x9f232018e250166, 0x1212193925211f46, 0x10109a2520626a41, 0x742643039730409, 0xac254031a10115cb, 0x621061d20515f310, 0x2106cb030809a210, 0xd0721211ac101133, 0x53010ed1320014a2, 0x50172b6030005350, 0x271302190b2140e, 0x432500313103085e, 0x1030b9335016f010, 0x72221010872320, 0x28da410801210108, 0x42520443203066d6, 0x41016e60303bfa40, 0x267b4003d321306, 0x7325216dc3520a9b, 0xa12030c101164310, 0x31264102084d1021, 0xd0d310036b23006f, 0xe225079610002a76, 0x32084410300d5252], fw [0x6cd63117d322504, 0x92224086f2100315, 0x64209f7241036d10, 0x102bf63116f01040, 0x6c461201a8251005, 0x3212133534220812, 0x10004e251047d204, 0x10f025206bc64208, 0x56a2110e920506b1, 0x63112112030a6310, 0x16ab102157f3400, 0x7443230e8825106a, 0xe632106120408402, 0x410afba2008a1102, 0x10df252132ea2315, 0x17f211281342089f, 0x103089e10415ef62, 0x1041821410cc2050, 0x644205246e100034, 0xd101035135309ca2, 0x54014b2410ab5a42, 0x69f624037772013, 0x1ba2309c62430897, 0xa400115252063fa4, 0x107966410f073031, 0x486b030a8da41028, 0xa603239520509bc2, 0x5109bb2140334102], fw [0x1067231089e24108, 0x9e64120dfb03098a, 0xb40031da40170525, 0x6a4a01172b6401, 0xb5f1000168732034, 0xd63003a410103a21, 0x204812141478241, 0x98f21311302410e, 0x582030afd30105ab, 0x7401128232110322, 0x1022f2500a232031, 0x124221008d35105f, 0x9304031da4107e36, 0x13084d62114da240, 0x2fe2200695a2101, 0x5873102e760304de, 0x2211c35203038f10, 0x1033063105a62500, 0x14e72117b92520dd, 0xf250023c202078f7, 0x230876a411ab6210, 0x12e473206d963206, 0x481040c3d204088d, 0x33008d0104188ce2, 0x14343050a9ba320, 0x79663105792431b1, 0x135003771030b50a, 0x3212e41031df4250], fw [0x21dd603205634003, 0x9863107fa6420b0d, 0xa320753331135461, 0x307da3401bd82040, 0x3ef10121b1100074, 0x731303e910207426, 0x1303f23431180250, 0xf01b31201525015, 0x296030cc02400606, 0x350189f20408c021, 0x308d5a210f932240, 0x742b411346104001, 0xab4000c235107e36, 0x43009532112c5324, 0x4ba20303dc35106, 0xcda01115c2521752, 0x10207d0302011822, 0x1149c24103cc1030, 0xe620500e1330071, 0xb631083a3311f962, 0x503c4101132e104, 0x3be1040a4f20400, 0x7b3210844f1003ba, 0x10406b1a411bfa23, 0x4e422509e82200, 0x4db21403b510103b, 0x110108fb10405002, 0x4172e1030b7fa31], fw [0x834641139110105, 0x1e22403776131eac, 0x20411b6251042e10, 0x308bb221071ba410, 0x7f7131a9cb3103b, 0xf63211ab25205152, 0x2411a62400186240, 0x3fa325096b10400, 0x531001073200247, 0x205034e313189031, 0x30d6620504161021, 0x79c10306643500a2, 0x52131c4d221015f2, 0x304121040446310, 0xa96254056a2210a, 0x95254064135010a2, 0x72304fb225012820, 0x30154213135d1000, 0x254250041134022d, 0xf34003ac64200932, 0x1003622400760632, 0x557204118272101, 0xb57310eb21010a1d, 0x330028da30094862, 0x31ec025118696401, 0x64c213086a230178, 0x210310ba25108976, 0x401bc810004dd731], fw [0x94862115174000a, 0x6a243030d251168d, 0x20409652210b0b22, 0x122e310ab73500, 0x62c3301455103115, 0xa34011ee25200b03, 0x40a6e212049c712, 0x13ad10303a26120d, 0x9a6420101323078d, 0x250085e6210f6ba3, 0x11631b4113ab2040, 0xa7c22103f3640082, 0x433101db30406c36, 0x4108576420f84253, 0x59b224179c1041a, 0xfc10002f0303089a, 0x61204501010adf23, 0x404593410beff101, 0xcba310098a10406f, 0x11030623a0313a9b, 0x311c925302a4610, 0x50d501084161308, 0x8c641082a2050591, 0x22400fe303065a35, 0x14d625006e61010, 0x4401010445331142, 0x31030de420404242, 0x1308576210127b12], fw [0x64220120c25008, 0xae6320074a430aa0, 0x241023e304008d30, 0x108eb612006ea320, 0xb20232116825001c, 0xe20201ca34000513, 0x231dc871311fd221, 0x8e02041f6424109, 0xd61020cfd4030f68, 0x3020477305122125, 0x21216102049d1010, 0x5df2151845341034, 0xa224049c1030a8db, 0x420393e12034c250, 0xdc01000fc025208, 0x9a6420bdb3320b16, 0x23513d710411ae10, 0x10b1235004673350, 0x345340008820413d, 0x41041212213088c6, 0x21121025402bb204, 0x1b7ba4001a83400f, 0x97b3202bf1021788, 0x3040a75223012a21, 0x120c25217c52310, 0xd576321201240048, 0x21010393f0212042, 0x5403ee31303ba614], fw [0x8eb64200593320c, 0x8f220195c31204fe, 0x10204fc101078f10, 0x3101125213df6031, 0x7102350be12500b6, 0xa2450219213161d3, 0x501a92203081d252, 0x125b25316cab411a, 0x4a03120610304ee, 0x10317b924204ed10, 0x3041a60417ff1030, 0x77f1010ad5213038, 0x2010a1b63008096, 0x3102a72400041313, 0x4b533407b2a4117, 0x624106fd3510b4b, 0x20409ff1040c7433, 0x4db10404dd6300, 0x4d910211ef103148, 0x6a4304d71020f493, 0x500fc2b421bcd310, 0x249e10007fa6320c, 0x9d704121a25103a0, 0x25012452520435a4, 0x2124a20200fd3400, 0xb3e35003bd25008f, 0xb631043620313526, 0x13146233004be104], fw [0x1df21211c730302, 0xec740128122104dd, 0x64116bc2510b2e21, 0x201f525020e22431, 0x74b21301f6101091, 0x31009266410d743, 0x511036b2110e2603, 0x647204085763202, 0xd873009fe2101dca, 0x100053910110cf20, 0x4129a25312982531, 0x8422231a192030b2, 0xa34020c624008432, 0x4009b2250dfe241, 0x4b8623034e25206, 0xe2240520104060c, 0x204051f102090d64, 0x11287251185b1020, 0x5d32140a362121d5, 0xe31011d7b0214363, 0x13183b2510834631, 0xbaa20059e31503, 0xb235013cc3150516, 0x1021683251053621, 0x42e1000b6c2530, 0x7362121bf33501bd, 0xc21202ac73122e66, 0x200a1b1040823641], fw [0x584101000533009, 0xa4641031973004be, 0x61406b0b020bd325, 0x105f5203017db030, 0x39c2500033624031, 0x57300a8d104089a6, 0x32050df100a90230, 0xcfdf120c6f3041b, 0x7f2140a8910314ef, 0x350174f34012da24, 0x1050b63004af2500, 0x88c6310b3f240003, 0xe3320fc2732091e3, 0x21d6b2310823610, 0xa7c1040f9a25001, 0xde210133d2400a27, 0x21017ff732110721, 0x4055b1011e936420, 0x8445000801602161, 0x640087663105dc3, 0x1207d51030934331, 0xed61207ff3200a, 0x6d1041a5f1001a9c, 0xa31077234304b8a4, 0x50d10006b01021, 0x6fc330185b10308f, 0x73340a6310316176, 0x240809a41054a101], fw [0xaba104, 0x1e32106a62040b, 0x93340054164010d5, 0x20308bb2520e8b22, 0x1099461204db6040, 0xa54250186d10001b, 0xe20421d420509593, 0x4007a53420391214, 0x58f104097863106, 0xc25003af3121397, 0x3021239642080110, 0x10673310cbaa312, 0x313205170b2031ce, 0xf30310473500d35a, 0x103be6041dc8b41]]
def PTl6 : List ℕ := [fw [0xd610202d0b0400, 0x800001426430141, 0x62302c6f01022f63, 0x3702040033a320, 0x2ccb5100d3102025, 0x1650029a25000486, 0x24012f2060019652, 0x370713000600000, 0x1864100ee235038e, 0x104013f63200a610, 0x4a0a40004ea040, 0x22203025830602d, 0xd73200d773000050, 0x2d6710019e105, 0x3b1710009fe2000, 0x400002e83040120, 0x100012c610030a10, 0x1000300001d2f300, 0x432a50017065300c, 0xd10200c5a5201355, 0x29bb30007d720, 0x33c250000200000, 0xbff32013e6140001, 0xb624012361, 0x500c3a5300146420, 0x2f0341017d620019, 0x710500bdf3200000, 0x13d62401e0502], fw [0x2862402ee20400, 0x2763101746430192, 0x1000015610014c62, 0x4002662405221000, 0x2550400dc104013, 0xe205003ba1304b32, 0x5010e22100db103, 0x30d34101ca24200, 0x4da51012cf42007b, 0xf2403ba703023be2, 0x402e9a3003762260, 0xd53040056e30019, 0x7b02001500001a51, 0x30263215012c100, 0x1400000d910102, 0x77f43000ba240137, 0x60401a310500d710, 0x1017064300120000, 0x20e630037325000d, 0x662301b52210130a, 0x50004b61300d6103, 0x398500033a64001, 0xcca50000d201000c, 0x4100000b00, 0x13720500a3f400, 0x4377030286a32016, 0xd643001321200d71, 0x203802500144621], fw [0xe410400e310300, 0x306410025f42038e, 0x62000250000025f3, 0x202ea34002045010, 0x1332200028f02005, 0xc7140042a52053e2, 0x30015050200a7e43, 0x4a1e30019b20301, 0x5c313046f704001c, 0xa0301ad105002020, 0x1020f610047ba500, 0x5773100b6a4000e, 0x103043830301d42, 0x42015962103c1f30, 0x2c651022720300, 0x1b201017f6310157, 0x65400d233103a9a3, 0x1aa1050048a130, 0x15362400de101015, 0x264201d960302d9b, 0x40135f2101aef40, 0x2f020401a810501, 0x5e74000df3600147, 0x1000112b410113e0, 0x20174b40003ca530, 0x2c650102c9723001, 0x9000002963401512, 0x12001800000ab340], fw [0x2caa0303e7a5102, 0x3c10100666240160, 0x73002a5a5003b210, 0x402b2e3100823230, 0x267a520183654003, 0xd32101f830300e06, 0x1201237140212624, 0x195653003765401, 0xe62140048b40009d, 0x713002c000030f73, 0x23f5000263a320, 0x1383040190613029, 0x62030048a52030f1, 0x300d7a50048f610, 0x1b2105017f62101, 0xb110501571000261, 0xe320083b30022736, 0x3015ea4003e4a430, 0x37603018c642024, 0xee4203a8260028d2, 0x5001630401bd730, 0xe5102004fa4000, 0xcda50016322300ad, 0xe4303b03210213a3, 0x2003362500280000, 0x28f230174721002, 0x7000003832104af2, 0x4302b72500026000], fw [0x9ff40023c10000, 0xea612024e50002d5, 0x103023b10001a065, 0x30225f3102bf4020, 0xeb10400ea10100c, 0x8b400071a5101736, 0x1400e91030043332, 0xea3300220a4302, 0x8926104d324200e8, 0x10300e5640031971, 0x10671202db7410, 0x19065300e710201d, 0xda3004ae25002dc2, 0x4200dc6240150100, 0x26ea31010120500, 0x33000003c63101bc, 0x105008eb3000abb5, 0x19e64300300000, 0xe9a30018c632000, 0xc230006a624044e2, 0x600399a4102d8752, 0x33ee2100a7a3001, 0xd0b31011a100003b, 0x6350044330006c60, 0x3002f000009e7430, 0x7be040383712026, 0x9a5201ca621023fe, 0x4003b7260010c303], fw [0x7661401b331204, 0xd063001bcb4002c6, 0x10001aee0303b725, 0x1a6634029e3210, 0x33434103a6610003, 0x71000076b12013e7, 0x4003c00003ad614, 0x31f710024e62004, 0xb1b4000f6a3000c7, 0xb020067a4303c410, 0x201c1104007c7120, 0xf3101023736100f, 0x2103043234000113, 0x3000622200276b51, 0xf7723024ee4000, 0x6c203006ca03018f, 0x60302c6403016b20, 0x502e274100087030, 0x3d5720023b40402d, 0x3a0303ad21003ada, 0x10004262402d7204, 0x1c010501de35000, 0x3900002e7e300115, 0x23500c0f30032110, 0x1034c32100370000, 0x4a641010c304001, 0x323002b1b5001976, 0x41010a2040428b30], fw [0x2e710201edb4000, 0xff102016c2300070, 0x6050013313011a61, 0x504d3b40004f6540, 0x1cc10502f1741003, 0xcb3102da35002acb, 0x50004e62103a6a15, 0x4d6430028e4100, 0xb1020066a520001, 0xa5003a6215007da4, 0x1027250003d31010, 0x1ca1050431b50004, 0xf61001b7231004b6, 0x15004200000d9b40, 0x15635102ea30301, 0xe824200e8a40009f, 0xf4103a1226033362, 0x1042b6030230a320, 0x1c8103006f71000d, 0x9a3202d3a5001a56, 0x54004a64204de340, 0x267a4104deb3000, 0x1910004a064001a3, 0x61400f71010261e4, 0x301aa6420531b500, 0x1a0b30007c63200f, 0x610301a86130277e, 0x2301a062301c5105], fw [0x350341008ea2002, 0x34b2102ab263021d, 0x32300d610002b972, 0x1019763101362360, 0x1db104006f71402a, 0x826301d910203e41, 0x20120f41008a613, 0x321704026e63004, 0x4702008f72100cc, 0xb5004f8b40004b00, 0x8bb5000102050, 0x1956430268f4001a, 0xb50008d715028d2, 0x401d76030338103, 0x34da4300f764001, 0x410101031020113, 0xf020190643010a30, 0x3004a000018f6540, 0x2d06040071a52028, 0x4f2401ad64303afa, 0x150499a3003af215, 0xedb5100d7b3001, 0xd462000e961300a4, 0xb30026e10001d410, 0x500e0a4003427400, 0x1d3105035c230008, 0x46120236a540012b, 0x3203e2a300048000], fw [0x1b9631046370300, 0x2b2030006b300261, 0xe10008d70501d5a5, 0x203eb103010d1030, 0x60654000b724014, 0x17210277e4201c14, 0x37a3420188206, 0x104f01005c40203, 0xa34000eb101033b, 0x710005d65400c0f3, 0x203d410203e41030, 0x1215040021b20006, 0x8323035430301e01, 0x403a66140344104, 0x94b50013d21402, 0xfa50202636320112, 0xa51002310102d364, 0x12050300643130, 0x726100340105033, 0xf10301de105028f3, 0x21033e104004f000, 0xfca02005962501, 0xb26430057643019c, 0x3210056643023f40, 0x3003b100004e0000, 0x45be300481e0401b, 0xe260004d00000331, 0x132200121f13], fw [0x3f410303f210400, 0x84a4003bf720034f, 0x10504a15000005a5, 0x70a0200570000, 0x3eb104020a251006, 0xa62500fc604004f2, 0x1000e7a310056f41, 0x3c9226024e40302, 0x492200383604012c, 0x503000bb0502d6a5, 0x11210200f73210, 0x34d105014770401a, 0x56240428b2102bff, 0x42021d26402a5b40, 0x1e1b3000bfe4100, 0xc24001a61000022, 0x20403005010001a2, 0x100666210014b500, 0x263a10000b725051, 0x9a03050b60300c3b, 0x2100e3b4000bde41, 0x261f30033636003, 0x65620029f2250106, 0x65201c0641011874, 0xf860302947250, 0x1d20402f7101003, 0x3b310028f03010f3, 0x5001d720301a0643], fw [0x1ae61301e8a5100, 0x8aa51024ef4100c8, 0xb500104f40015770, 0x400eca4100670000, 0xbde300028f04007, 0x4a2101ca643030c1, 0x102f14020066000, 0x1d2f40001c70403, 0x72321050473001ab, 0x61303f4104014d23, 0x5050b20304f03300, 0x15632100c7630014, 0xc21401abb41011a1, 0x401c865401aa632, 0x94a130214a5002, 0xf1f400060000001c, 0x70301c0631003134, 0x2011810301a86430, 0x4fb100071624026, 0xff10008e61204463, 0x5004443600070654, 0x127321005d00003, 0xf710103596200261, 0x403005c000006c62, 0x5040a20603ef2230, 0x29a52009d621013, 0x920401c56410012b, 0x4031434000c5b30], fw [0x2261000106b3001, 0xca6230204102018b, 0x353004e20403abb0, 0x30398e0401241030, 0x1231040479720018, 0x935304c5203035e2, 0x3001ee24001d5652, 0x2c97030426a0200, 0x72000012110301b1, 0x643025ca32007c63, 0x1c8624007b6240, 0x7a63501d4643021, 0x8224007100000786, 0x5301d36420316100, 0x7000000e120300, 0x6f0000002201006c, 0x76615000b62, 0x5012010101d06120, 0x27f6230239621031, 0x42530025f3003981, 0x65605022e224, 0x1cf653007465403, 0x12100024e501011f, 0x1030028502000c25, 0x1f710304212040, 0x3c100024ca21006, 0xa00001f610300237, 0x140025503011aa15], fw [0x23614020d10501, 0xe665200c27240226, 0x704004db52025c61, 0x301ff22302463230, 0x846140009303007, 0x6302007a00000790, 0x75b3002a7220, 0x1e1654027661304, 0x931000253f100272, 0x640004fb3101bd63, 0x100b661400760000, 0x261401001c604036, 0xc1050318b3001d56, 0x4201bdb430133350, 0x13010201d462302, 0x61a210074000031e, 0x7230051230012e10, 0x204f9e200083a300, 0xd7b21012c101009, 0xb605042b240004cb, 0x4000e7a4002ccb41, 0x150f3100de72301, 0x2910101db63102fa, 0x403023db5002de20, 0x601da65104f63600, 0x36610400b1721002, 0x8e43007d64301d76, 0x54015f2250428730], fw [0x7da3101e663201, 0x92b41003b60502be, 0x32100dab500104e4, 0x3040c10000a3b020, 0x12cf32005ce14008, 0xc50401a436202ddb, 0x2008d6200006634, 0x12c64201b9a5201, 0xe0621050f2320121, 0xf43047e605008fb5, 0x377e10007f0000, 0x13e104024af4101a, 0x3b0302131050112b, 0x5101b62060120f31, 0x8b6540123a3200, 0x56e320504e200161, 0x204008ea30040810, 0x1013d104040f1040, 0x8a61403dc615047, 0xe10000c7734025da, 0x40050f652007d000, 0x4a1f30008864301, 0xdb62101bdb12022d, 0xe010124651005cf4, 0x200dab30018ea400, 0x19560404f762101d, 0xa64101d9654048ca, 0x100060715007a610], fw [0x20f321040e25003, 0x9b70403d22060089, 0x25002d0305008662, 0x10481e03020a2600, 0x14910101e0100008, 0xb0000267a2001d2e, 0x4000bfa210421104, 0x38ea4203dbe2300, 0x8a000045a7120171, 0xf31024af10012560, 0x3021363002c6e430, 0x204640012cf3100b, 0xda2100f373001a83, 0x120263a200370603, 0x2fd5000113f4001, 0x25a020088000020f, 0xa41005eb30014610, 0x303f77120057b510, 0x253f410133321049, 0x3500013562101ca7, 0x2101421030141103, 0x15250024626402, 0xd3100013d1000209, 0xb4000f370200c862, 0x30026a20006aa300, 0x830000140103014, 0x62101ed65301c56, 0x31021910301bb340], fw [0x1892040120e0200, 0x4da0100baa1300ec, 0xb30009e6510281e4, 0xbdf3102e2e410, 0x3ddb04015710400f, 0xba40000524301d56, 0x3200152510184205, 0x2ef250015310401, 0x521020206a41018b, 0x323022610102a734, 0x1d363202fba300, 0x25ba500090a52009, 0x4000033c24101893, 0x1300c7730007bf01, 0x67b2101b030401, 0x5010101c1f410522, 0xe030010261038310, 0x300b9605009d6240, 0xe2400300e4000c, 0x7a12000d22102f1f, 0x4201cf643000d205, 0x2ec262014c10401, 0xcc64303ed3030171, 0x502006de32008e00, 0x8cf4101e1b210, 0x8d00002dbe41008, 0xc000029410201ea6, 0x1300893500071604], fw [0x20204020b61300, 0x1625302ddb520015, 0x22104d6f01009d00, 0x149a5204436320, 0x2faf430014223017, 0xff210359b510148a, 0x5102de20502ba604, 0x24b604006f21000, 0xa0621007be430098, 0xa5002ef6300141a5, 0x29762000a4a300, 0x1b204000730301b, 0xa313038e105009f5, 0x200dc7310027a04, 0x83a1000db72400, 0x102510059b200153, 0x100009f641000120, 0x1000d25104f42030, 0x2f32510097000019, 0x2a410121f2002d93, 0x5033e50100ff731, 0x146a510140a2101, 0x2ce32034310001da, 0x6200072b5302c010, 0x101f765403a46140, 0x1d861301ca72001d, 0x7614000270400bff, 0x31006fb5201f6654], fw [0x19301009ff4301, 0xe173000e061400ae, 0x65400a7f40005650, 0x40153b500121e210, 0x2a9b4001e8631012, 0x9250011032102146, 0x14003360400dc721, 0x434223021364202, 0xf1e41004da4200ab, 0x614008b725006e22, 0x30300f4202126510, 0x7a71500a750402d, 0xf604020370502814, 0x10075b31016c350, 0x159a50020672101, 0x4761400a6635046f, 0x71500ec10001d2f1, 0x9e00001e16040, 0x340100006122101e, 0x6642048af20030aa, 0x5100c8a52033e100, 0x349e10028370500, 0x26050207641020e, 0x64100fe321012ce4, 0x39bb5000a35040, 0x23010500eab02020, 0xd64200de72401e16, 0x1400f360201e0631], fw [0x6f613005cb0401, 0x2ee41043272000a7, 0x3f472000a600, 0x12140281f430, 0x104f23000663100b, 0xd5040234b4002303, 0x400056e310301221, 0x2a5b3000be63102, 0x2c26000e3a510174, 0x1030083b4000bb65, 0x40171e4000ca6030, 0xba63500a4000017, 0x31040225e400070a, 0x40344a2301ed643, 0x363400a3f4300, 0x7020400a30000040, 0x21300b762403b2a4, 0x3014e604009d7030, 0x516f4001d960500b, 0x6615000165402196, 0x2101dda210015640, 0x20d632017110100, 0xf3b30004ca40001f, 0x25400a0000017010, 0x3008e71500006230, 0x14770500e4732009, 0xff2301e0e0304463, 0x40044435000ad504], fw [0xd241022925004, 0x2920402256420228, 0x26003fdb51038ea3, 0x3dbe21008eb400, 0x6d5040015630001, 0x4653036c10000236, 0x4001f76240012653, 0x4b1b5001ca34104, 0x2125001577050204, 0x5000035253021a65, 0x3021f65300b43600, 0x1382050088b52021, 0x9651021133200adf, 0x4200c5643000e650, 0x721400b336000, 0x6241000c652026e, 0x251021970400ad00, 0x3a4103025c2410, 0x22c221000b634011, 0xa604021562403a41, 0x10443104005ce13, 0xab00001c735100, 0xdbb5001ed1000281, 0x5030015100034562, 0xc050400bf5040, 0x2662001e6a51000, 0x862300c3b4200c06, 0x3200a7f4102eb604], fw [0x140b41045721301, 0x3d101042874000ec, 0xa51001c623022d64, 0x201cc7040406b510, 0x2511050035223017, 0x1f21006de3102076, 0x20046f1000359621, 0x150e40002310002, 0xc6e42023fe020356, 0xa140205614031126, 0x3002f721011e7300, 0x2f1e3200bff4200c, 0x11c73003b21, 0x500e8620024e104, 0xbf00003ad73000, 0xca65400152410019, 0x634001865300bdf4, 0x202c0a51002a3020, 0xbd00003ad103024, 0xc105003122300d9b, 0x3000c965403f4620, 0xb7a50001f30301, 0xae20300ffb310030, 0x2120033b3002c6e0, 0x3024b10503ad1010, 0x36140366751001, 0x24100c862401476, 0x21000e22000e9724], fw [0xa2340007cb0203, 0x7774102b963000f6, 0x62400d365402a7a3, 0x200e4a5100ca0000, 0x17d6410190103018, 0xf104020f62000296, 0x5100f87140051b30, 0xd7720012a72103, 0x39a02020c6130039, 0x7210027654026962, 0x103bf10500ec7210, 0x55321002f624002, 0x6653018e10100a47, 0x15020db310277f40, 0xd3a21003d32302, 0x3064200ea7120025, 0x642014410000c800, 0xd032100f67140, 0x2676210209613007, 0xb5020170a5000bba, 0x5000e0a5100e9714, 0xa4a10002363001, 0x34221016010002b7, 0x3510225632002165, 0x2014522102caa500, 0x183104020da40028, 0xda0500cc62100867, 0x3003724300c5000], fw [0x21c613004425100, 0x33b500030a400108, 0xa0500a7e32003363, 0x400f3a1200db6120, 0x321b50046f71200d, 0xa6540030652021a6, 0x4300453020042623, 0x92a05009220502, 0x1964100a2330009f, 0x100014c101044fa0, 0x400fb61301ccb500, 0x3b2b40002f651003, 0x9624019e10300d76, 0x430230612025d105, 0x25c105002b26400, 0x75a5100a520400d6, 0x641022f65102c960, 0x301d970400cc0000, 0xd7b4203c7103021, 0x3632014c60400fc7, 0x1300d6b420142204, 0x39860402b2f4100, 0x2c6240404a02007b, 0xe410197101014320, 0x6018d33102346530, 0x210001e0f03019, 0x73400282b4001dda, 0x50019510302c6404], fw [0x8c400024d62004, 0xe960501487130269, 0x624000922300f2a5, 0x100e364202691050, 0x21a400171f42003, 0xc65401cd20501a81, 0x3008cb2301fe304, 0x3924100da00001, 0xf832302681040237, 0x340005f7040270a5, 0x267624009da500, 0x267105006061302b, 0xf401003b61200532, 0x120258321007b500, 0x65a05003521302, 0x20643023d643021f, 0x643002fa30026310, 0x3028a22500d60000, 0x2a5a510094713007, 0xb100007a10000396, 0x5101f76040238613, 0x5125001a510402, 0x55303026110402f1, 0xe4301a3104026840, 0x5237400413a300, 0x359a4202d6740007, 0x702004625102061, 0x100c262301a0103], fw [0x24e613022f64102, 0x4d651015972002fd, 0xe2404b1a3001d820, 0x3006fa1401d72040, 0x5525101c8615024, 0xc623010661200542, 0x2302bff4303e3101, 0x71a04036561002, 0x4b623006f6100301, 0x20604ea205004265, 0x104e920404e82050, 0x24a6320270105004, 0xd740011371300532, 0x52003d254022d632, 0x396e1302b110000, 0xbbb31044e25003c0, 0xf0200f6a52009d60, 0x301ad10301de7500, 0x22c262004e704050, 0xda50051570402296, 0x50005a2510214604, 0x212100026e61203, 0xc86040265b400177, 0xa300144650023074, 0x15973001cd2150, 0x479a20049410001e, 0x661200ca715024e6, 0x23004a74000f3612], fw [0x2a023601ba20404, 0x58f41009e603010d, 0xa320387100009f50, 0x403aa34000452530, 0x42a400499b30023, 0x4643040133001b91, 0x102f15000284e20, 0x1b520400ec64300, 0x6c205006ca050516, 0x500030c714022720, 0x600c0e2100ea6430, 0x2f10201cf61502c, 0x650203e710500e0b, 0x20029f2200096321, 0x3f2740046371305, 0x1eb3000e8624042b, 0x64000aba40004865, 0x1015131202136500, 0x2516430537a50045, 0x3713003962004771, 0x502326140302250, 0x530340039de0202, 0x8da04038d2040230, 0x63200fba51000920, 0x300592540232b210, 0x18610038b20400c, 0x5b5201b210301b11, 0x302daa3002bf503], fw [0x61205003225000, 0xf2b20007a215007a, 0xa150079a2400ad40, 0x5f204025d6410, 0x4d3b3000a3e13025, 0xc642008d60300ec0, 0x26163102fd621, 0x7f614007224200, 0xea00000e900002f1, 0x403048fa10008410, 0x5165102af2210, 0x1257140083b1000e, 0xa350045bf4100e70, 0x391020230a52, 0x78205009fe1303, 0xf210500bc22501f6, 0x100011f62401a860, 0x3023ff4001dbf210, 0xb9a0400b920403a, 0xc100031670300e63, 0x6002a1253004e654, 0xf261401bd10100, 0x4c623017fe420249, 0x3200140605003b70, 0x4009da2102366540, 0x786120318b40037, 0x3100018c24004f0b, 0x20017532101aba51], fw [0x60612005f63100, 0xc771200bf40001c8, 0x1040064320026e65, 0x403241000025e100, 0x195703005d613024, 0xd64100e9a4002831, 0x1007625302b7252, 0xc0503002f63004, 0x672004a0603012e, 0x730041710100c9a2, 0x4024c64300886100, 0xc922400ade32024, 0xef40028210201c1f, 0x4000bd400024b643, 0x2cca31006e32304, 0x36400086b4002e5, 0xa410167303028110, 0x4003625201ec6030, 0xf3000023962000f, 0xb61403b726400532, 0x4200bbb4003b1101, 0x7326100a7e3100, 0xf3350008361402fd, 0xe41033a100024464, 0x303c8a04012e7130, 0x51eb4002bff30029, 0xb3500051231017ff, 0x300071621021d363], fw [0x8a212012361200, 0xbba51024a5010302, 0x100006a613002030, 0x300fc000015e3500, 0x63221011e615026, 0xa64201d060502ab2, 0x4302572610052210, 0x523a30024130301, 0xcf1030008a500171, 0xf43013f713017d73, 0x6762401487030, 0x88241012d205026, 0x962301cc103034f6, 0x500384a4202fd404, 0x108612024134000, 0x6665301246210268, 0x61201c8a15003770, 0x4022de4002676230, 0x1045040270643010, 0x6653012910001046, 0x2303407150103634, 0x29e23200ed60303, 0x65a50008e61401ca, 0x1030253632003064, 0x207723005a2410, 0x403b5000da720026, 0x36240205713044f6, 0x302bd224015c312], fw [0x8b24102bab2102, 0xdbf21025d631025c, 0x63202d23300015b2, 0x101dd101036c6410, 0x1c7050103a5100b, 0xde10043b331006e2, 0x410104f410088231, 0x87231010321001, 0x30000479b20000e, 0xb30025350100c010, 0x421a2300c5a420, 0x4e10002cb25301d, 0xa10101d910401497, 0x3202f3a320090224, 0x90a24014872100, 0x6b251018c25001d7, 0x1040166323007265, 0x2007d74000716530, 0x6f65401cfa1502c, 0xa20300f6a4000633, 0x1300ff0000147735, 0x203704016b30500, 0x8121402fde0301d5, 0x1020365b3002b510, 0x146721013da510, 0x26e61401d410301a, 0xee4001d310204cd3, 0x5000ff35100bff03], fw [0x4fb51025c61200, 0xe86030256f3101ae, 0x1000263654006ab4, 0x19f72102fd4030, 0x26972101e8101000, 0xba25034410202616, 0x210278303020db40, 0x8650026772102, 0xc2252010f360014c, 0x6100067b1001d4a5, 0x10152634008ab010, 0x1186250491720000, 0x10002d324100a4b, 0x10017ff32007c654, 0x29e3500292a3100, 0x7861402fa4020158, 0x71503a6a10020450, 0x3004a65100756340, 0x3a62100197730048, 0xf720004fa5100313, 0x50029b1050113504, 0x8d214013ea4302, 0xb0b3004cc321029a, 0x105009e624009c20, 0x60026b40004a2410, 0x237150001b50035, 0x9721003622304d0f, 0x400413104014e713], fw [0x4862304f7a2100, 0x6c7040106715001c, 0xa040388251008865, 0x1027f654008cf400, 0x3c1f4000dcb21000, 0xf22601daa5003c0f, 0x3026e624005ea50, 0x1210000dc70404, 0x50f0200adf3103b4, 0x350013d714023735, 0x8465302dda020, 0x836130116000026, 0xa63202b034001597, 0x1000fbb400207b50, 0x2efa02033ee2402, 0xac102000b1000123, 0x6140377e41011f62, 0x5026964302463630, 0x114000009a253016, 0x7331026560302a71, 0x501ed103011e654, 0xaa221024ae4002, 0x686320113000011c, 0x624026764302a510, 0x5011a614007f6130, 0x39ea410095261042, 0x1105026561300ebb, 0x32021920403db501], fw [0xe4704009462002, 0xe9a500029b52009e, 0x753026f5010028e0, 0x4009262103886410, 0xe12050478220009, 0x164100906510027b, 0x5202bff400083a52, 0x13064301ed65101, 0x1ca510062320005e, 0xb50035b321013760, 0x3022e215008e6130, 0x7be0300cb321027, 0x4641008c641004a2, 0x12020fb50011c000, 0x30050302e623500, 0x9d723044f6040387, 0xa400071704035610, 0x1008822100ba6120, 0x403b400431103002, 0x3a1402da750012a6, 0x4301296340256e40, 0x2fd501008b62001, 0xf710401f93420300, 0xf43008a652028163, 0x103c040201f61040, 0xdeb500270623034, 0x9e430141b2102f14, 0x261a41005b253], fw [0x103714009b62102, 0x25400033ee430285, 0x72301c1f02033436, 0x12310103401010, 0x99641009865101e, 0x1100021d24002f02, 0x6401776130097613, 0x3aca50000c63002, 0x19a04004da210373, 0xa31013d65300fb70, 0x20157a130124a030, 0x197b300519640014, 0xc7140125000007a7, 0x140398e030212b21, 0x225f32002321501, 0x3e60404d373003e6, 0x20402a7b41034f63, 0x2d9b3102bf1040, 0xb720400b7a0402d, 0x726302056030099f, 0x40012300000af321, 0xb425102e322100, 0x8e243005da4000fc, 0xb5301d2e4104b7b5, 0x1d23602212310, 0x314a43008ab50008, 0xc231042ff3000b32, 0x51001c205001b232], fw [0x113e130207a5202, 0x9b632013d0000307, 0xa32029a643010860, 0x4009ff03030f6510, 0xe9b1404f8b50014, 0x8b40014d32102fae, 0x20000eb2000f3712, 0x4d8604040825202, 0x2d50302121010173, 0xa4303e464000bff4, 0x14664202d6b300, 0x349e32030d221014, 0x46540443100010bb, 0x51009b24103db403, 0x99221009824103, 0x1661200a3f420402, 0x26302b525002b426, 0x344a52031cf010, 0x125a1200b424100d, 0xbb3001d2f4200be6, 0x50030765002ca105, 0x4a61300b324104, 0x46a5004323500088, 0xb2000b22610092a5, 0x304b710001147150, 0xca613015e750009, 0x1a300090a40018e6, 0x30029b6420261e20], fw [0x146000044f60502, 0x7f703034940302ef, 0x230030b623006070, 0x2013e10001536530, 0xaa206032b303015, 0x263504d0500007f7, 0x100091e2000a4613, 0x9470300c073102, 0xb061300a364303eb, 0x250020f64300b8f4, 0x3c7b5004453030, 0x36e604007e223011, 0x4b300192734022ab, 0x5000962100000705, 0x473b3002d361301, 0xdab4000c723101db, 0xe42007670500c626, 0x3016da5100cb2610, 0x207a50028162102a, 0x7642023be40033e4, 0x4012470500c5231, 0x9f623021910101, 0x97602010db500097, 0x6030522500013710, 0x34db400104f300, 0xc42310015b41014, 0x9643043310004c72, 0x6301e26120373a04], fw [0xb7651014e00004, 0xc72530051b210227, 0x3530160653003e23, 0x602b2642020fa400, 0x410723014c000011, 0x3e120177a51008ea, 0x50022510202ba613, 0x2da1050160b5200, 0xeaa5000b165402ae, 0x651010c2050171e1, 0x170300f8b040, 0xad64202ac653003, 0x520302d910300da6, 0x12011de2100cb251, 0x20fa5000ab65202, 0x1f10300f7b50010a, 0x203026fe30019274, 0x47220500bfe400, 0x3c101033fb50017, 0x4a5202a562300eb7, 0x1000d6a030125102, 0xa8653010520400, 0xa7641020fa520130, 0xa4000a66140356a5, 0x10173a5200812630, 0x1d810004e5604014, 0x700000cda0301d71, 0x90723020da51], fw [0x24a40000c565101, 0xa5612024ef130010, 0x204007e30300b1a2, 0x302c664102206520, 0x16d6140106b12039, 0xdf030195a31008eb, 0x5002c061001d5731, 0xc3651008520302, 0xcc62000d4243015e, 0x33004dc650018fa4, 0x3034ab4000cc7230, 0x4c74000d2251037, 0xcf3001377120129a, 0x4003d370301d2720, 0xa221200bf64200, 0x75b50022d1020158, 0x24af3200f3a5, 0x45235001570000, 0xb42310000b41010, 0x4502045731400be6, 0x5400bd64200b3231, 0x4ab41015300002, 0xc0a100011230030a, 0xb5000bb63200ba61, 0x4041325100b96210, 0x170400fcb0302b, 0x1b40005cf0300ae2, 0x31035036104d8650], fw [0x1a8704001d20503, 0xdbf230204e2102e5, 0xa5100df26104d226, 0x20428721013d6040, 0x190a21047b100025, 0x640001dbf4002ef1, 0x50152b5004b5b31, 0xc640050a60302, 0xc66210130b510234, 0x10300ca6120008a2, 0x3012510212b300, 0x2535030174624042, 0xf1000204f4305237, 0x1001de72103a4b51, 0x1a8614034940100, 0x9771202c063200e1, 0x2410387a2102a5b4, 0x1045730400c86510, 0x116a5202eb10502b, 0xf63104e565002861, 0x2a2010523750, 0x314b50017164303, 0xda703005823100cc, 0x604005723100c224, 0x1001622100b42300, 0xa3e42004a61002c, 0xa6410104e3100df2, 0x3102bf610011a101], fw [0x17f632025ca5100, 0x2972101bb331008c, 0xe420232a5101dbf3, 0x201a8a3203495020, 0x17d64202dbf31020, 0x5100011a71402b26, 0x3202d0b0500b8e30, 0x153715002e24002, 0xb3262019ea4000a4, 0xa5003ac650010da4, 0x2fae100113b030, 0x3de2620349f4202a, 0xe64101c230400cd6, 0x52002b303008a703, 0x22df3202c532300, 0x8f70303796300523, 0xb5002ac643029410, 0x1710000171f410, 0x4c35000e123100c, 0xb2410046240023d1, 0x3011ea14050d630, 0x2a76320207b4000, 0x5f100052fb40011e, 0x2140022205024c60, 0x301d2f4300037140, 0x52bb3002a5643017, 0x761402f11040345b, 0x3000ffa51010ba41], fw [0x18ea5002d9b0501, 0x73703004423002e7, 0xf0203c425000dc65, 0x4018e65400c7a520, 0x18c643017e361015, 0xa230024e103026e2, 0x40060a4000da613, 0x4de74002fd10202, 0x4d1010062221020c, 0x10001dbf3002f361, 0x24c10302a7a520, 0x46820300d965100a, 0x4b50041372100d76, 0x5102b8641024b103, 0x14520300b6b3000, 0xc862002e2f310159, 0x33000c5b40018361, 0x5032623500d66530, 0xea24102da62300a, 0x52230019604038e6, 0x100338614011d503, 0x519100005c10000, 0xc650023661303f6, 0xb5002d361200a010, 0x47ea5302d96140, 0x3d222100e6251017, 0xf504031125301aa6, 0x10032aa500001603], fw [0x2dd730053e65000, 0xdf25100de241004c, 0xa30008cf21033621, 0x4018300000dc1000, 0x1820000125b0400d, 0x9a4001deb2102685, 0x303f120502c6631, 0x3b171400e065301, 0x410004d37400103, 0x100036ca3201aba5, 0x20153b1204096030, 0x6b23600d5330008, 0x532304773050321b, 0x510286b3000ea231, 0x110000de65103, 0x2d2630499a5001aa, 0x740013b20500a7f2, 0x17ff410051a400, 0x25535300c0101017, 0xff31009760503c0e, 0x4201deb40014cb52, 0x268f120146a3001, 0x4c100019061501a8, 0xa5102bf62100f324, 0x10006a5202511030, 0x26150201b1a32006, 0x510000e62210359a, 0x4103416030300104], fw [0x22df4300ff24203, 0x7365002c0a41007d, 0x6410344223031020, 0x5019500000eb6100, 0x28e13019735002e, 0xf641011ea10030c1, 0x300267210028f41, 0x2cc62300de63002, 0x6e25002bf4000012, 0xa520002a21019000, 0x18f00003f12600, 0x19a510056f4000c, 0xc10001aab4000e56, 0x52047c33100a2360, 0x88b3103b225004, 0x18a2100ea7400505, 0x250023f613029aa5, 0x59a50017c3010, 0x10661400e3653030, 0xa10503f6b40019f6, 0x4302f1f31018c000, 0x78a02030710500, 0xe024301be2050075, 0x61002eb631014425, 0xf025402ae1000, 0x2ca6310320221048, 0x6b5000a3f1200ef2, 0x5201cab51013d613], fw [0x2dbe3100e865303, 0x4c253022a1020261, 0x10104f0a20000810, 0xe7652014c6130, 0x530350010a20503c, 0x920603c820501c5a, 0x1002ef6310012610, 0x2caa40004a71004, 0xe3a20032e253014e, 0xa5201d06140204f4, 0x102f46510253f320, 0x1321300b8f20043, 0xc250031410503343, 0x4001032140103a14, 0x101204004726004, 0x21100036720300df, 0x22002eb62102a135, 0x200e410000021030, 0x171e32047630500f, 0x374002b8100000f2, 0x13050e102023fe03, 0x296a030359a3104, 0xf071201a56150251, 0xa5202ccb31036c61, 0x3040b60300e52320, 0xa3e40027250101d, 0x132101a362002566, 0x31015e7300197000], fw [0x72b3203af10101, 0xcfa3005117100510, 0x24000a3f030333a5, 0x30c71001632060, 0x62500ff74100f, 0xe21002fd64300f36, 0x510026a50010f231, 0xf265302dc63200, 0x254040396f100356, 0x21402e2e31026910, 0x3002910201d7a500, 0x1ae504017c240026, 0x810200d9b0201caa, 0x3101837210027102, 0x2f4641030a10005, 0x16e300267103024e, 0xe030147b15012460, 0x400ba60301146130, 0xed652002ca50026, 0x63630018a4103a61, 0x100e624102e3260, 0xec652004fb5005, 0x524004597230263, 0x1040149b500028f0, 0x100eb63400be6040, 0xea65101ab62400a, 0xde10009fe400486b, 0x4000e96530417a21], fw [0x300631024db5001, 0xa37030219100030f, 0x620018ca3003fdb4, 0x102fd61303271050, 0x10f25104b510001a, 0xef430253e4102815, 0x2014c20301ea714, 0x18e2300158b0500, 0x3cb51045e2620167, 0x20300f86530481f0, 0x204012200042b200, 0x29b75000f765100e, 0xb300027a31042fe, 0x4003141000300e30, 0x2aeb4003bd25002, 0xdbf1002a7b31004d, 0xb310026a10035b21, 0x50314b2103241030, 0x2a724104f0612027, 0xb50008d10000f32, 0x310006b20008c102, 0x23db40003c73002, 0xda7200121e040281, 0xf3101aa000000363, 0x20342b4003472210, 0x14cb020159750043, 0x5a3102d6720024ae, 0x41026e1040021a41], fw [0x2e2f410349f2001, 0x66100379a500104, 0x641010365200aeb4, 0x1037c50002e75020, 0xe7b4002e120601d, 0xeb50004872402b2f, 0x30043aa410108205, 0x418a3101c064303, 0xe65300612250268, 0xf320030a4100abb3, 0x50ee4301172540, 0x272100006433003c, 0xe4300c8a30024ae, 0x430027a200219205, 0x446a30011c21400, 0xff652011ca1402cb, 0x35201c23210403a4, 0x19923102b8b400, 0x225f21046c34001d, 0xa3102f1e310144b, 0x50018b203006f612, 0x2dbf41000361202, 0xeb64103b21000112, 0x25202d5100009db5, 0xfc6540004a050, 0x373b500377f31020, 0xea2002ea32400fb6, 0x5201dda400261f21], fw [0xe10202ee20601, 0x5ea51000c10300c2, 0xb21013da14000b10, 0x50171e3102412400, 0x27e35204cdb30004, 0x93310206b2100b17, 0x300021010070a03, 0x12024103c040403, 0x3f1050088b210047, 0x22100702030190a3, 0x30e64300081040, 0x47d34002a7a31000, 0xca210000104034d7, 0x21004cb300006104, 0x60713045310003, 0x7125102f46310499, 0xa4002f363201a671, 0x301d770400051000, 0xe0712037b330000, 0x410104b5a4105196, 0x5000031050318653, 0x162a21031665301, 0xb432301715040114, 0x75200de623000210, 0x50130a0200c47250, 0x1101022df21023, 0xa5001ee20300ff2, 0x320312653024ee41], fw [0x34f103030062101, 0xd960401401000014, 0x1020056f320012b4, 0x2036c24100121010, 0x281f400286101014, 0x86030327b40010f2, 0x4101d26430283102, 0x40a22103b434000, 0xfbb5001d0615000e, 0x103000c10403dc10, 0x1000b101009c2210, 0x112631010e25302f, 0x1f4100eb73001392, 0x502dab50034a102, 0x2f7501050ef0302, 0x8210300f2b3002a3, 0x7120071b41034910, 0x4011e75003792310, 0x8101032161401d, 0x7a03011d73000abb, 0x40011c7200015104, 0x2f0206031964103, 0x1864300a31000012, 0x104021d303013326, 0x10008b2103af6100, 0x2651000364253036, 0x5b21000510400596, 0x2301222240004104], fw [0x1c9313006672402, 0x30350003b6030028, 0x101001e223004b60, 0x402b422100261010, 0x1c101017fe21011, 0x3e3204aa32000061, 0x1dd6540091f30, 0x2f1e30014ca1401, 0x9b20402b2f420432, 0x7300214612008f60, 0x3002840403276430, 0x1db504002310404f, 0x760400c4a2400191, 0x201db6320146a40, 0x18101004f72100, 0xeba51005ce43044d, 0x602012a741013826, 0x4051962100463400, 0x1103020ca40021, 0x5721017db51005cf, 0x140044340028b103, 0x1837030019b3200, 0x18b5100336320104, 0xe400324614013325, 0x1005ce02017f5030, 0x597210056e21021, 0x9a05003060300151, 0x200ed65101d5654], fw [0x59704029a10300, 0xb67020417604002f, 0x104048c252002cb2, 0x101be22102f03630, 0x1256530000703049, 0x3f40032a61201dbf, 0x41002910400ec210, 0x1dbf310531b4001, 0x92b510307712006d, 0xe21007f714002810, 0x4002710101246230, 0x37a0500d1230002, 0x61040327623006df, 0x3200272500288653, 0x283a13035220301, 0x35f3000c42250281, 0xf21004ea210268e4, 0x103a9651038ea500, 0xff1010118a5000f, 0x86520171f1001d50, 0x3c60401cc604, 0x23102052b34002, 0xb25030021b30003b, 0x61301aeb41002110, 0x100f9262030a6430, 0x6b52015863502c, 0x5215003c732016c3, 0x3101d20000292101], fw [0x2b074000deb2101, 0x2c2310057a430343, 0x65303c0503004e70, 0x3001e26300202030, 0xdea50036b101042, 0x87500118b50002f1, 0x302bf5020092a04, 0x322600207b3002, 0xdcf3000922040030, 0xb510272e42033164, 0x300962500446b500, 0x130652048f730005, 0xc5020155320008ce, 0x400019b510058223, 0x120a420170b5001, 0x526301d91000048, 0x703024ef2100ed21, 0x10122303e71000, 0x51640031963101d, 0xa623003310102057, 0x4002c1010001713, 0x83714031464305, 0x1e75003661050030, 0x1030272f3101d761, 0x3012424300fc6120, 0x2bff31007d610017, 0xda50004f10101d2e, 0x10005424201aab21], fw [0x286b400086b5000, 0xb22000e1340016c, 0x2610120e30009ba0, 0x40001604002a2600, 0x28e03009b204031, 0x4a5301aa72100371, 0x402ac103000ca50, 0x54205001020600, 0x3c6500421a0401e7, 0x32301672040253e4, 0x22aa4201332210, 0x2a7102007071200f, 0xf64001e7223013f6, 0x4000f6620003b104, 0x31f63100cf32101, 0x7ff010349631019d, 0x32302a5103008e71, 0x4039c22401c8a100, 0x57030388241003, 0x62620133231039b6, 0x4007be31036e103, 0x148743050f60401, 0x21f04042fe42007b, 0xf430161205003910, 0x4000361501512200, 0x27f100026d331031, 0xe70303e465000301, 0x1003710103a3231], fw [0x461714018b22300, 0xdc1020174b2101f9, 0x362053e250012b23, 0x34ab300030b010, 0xc5b21030cb1003c, 0xf31023871401476, 0x2405192400417621, 0x379612014665303, 0x6db5000427030349, 0x621026ea04014463, 0x101bdb02008d6230, 0x481f03003c102041, 0x3340002cb5001127, 0x300120e3200a3f02, 0x45bf1002df25001, 0x70b51000f22403f4, 0xb500164253007db4, 0x10140623000b2240, 0x229204004c720022, 0x8205003b10502881, 0x1a0750013f652, 0x1edb500239a2100, 0xed61402b21020255, 0x20401eaa52034f65, 0x40197a500114a500, 0x6b2420156350000, 0xf221003821300066, 0x2001ebf4201d0100], fw [0x91f3203d3a3201, 0x59b40004c73003ed, 0x7030071703004a10, 0x302eb2500015b310, 0x4322101aba21028, 0x1e4302bf10100391, 0x152100015b51, 0x8ce31008d72504, 0xd01000141a410171, 0x23100f86240028e2, 0x302407240135e300, 0x118b21014c65401f, 0xca50016d612020b6, 0x150019732029a650, 0x25e3200bfe3100, 0x196140272e40000e, 0xb5001aeb21000820, 0x1000d30100222060, 0x403a500347332008, 0xa71300067240285b, 0x40044671000bde31, 0x4c7100014b4002, 0xa764101496510012, 0xa020114b50015e74, 0x101dd72501d07050, 0x1d2e32001d206016, 0xc2510033b20012ce, 0x3000c5b50022da20], fw [0x1d2e30005110301, 0xef7050230750004b, 0x1050124605034ab5, 0x281f0202196250, 0x1d4b5004cda30022, 0xa721033961301322, 0x300270a400019b01, 0x4abb30008920300, 0x4a102004f10300c0, 0xf200339b410396e1, 0x2b865302dc5030, 0x33aa40012225302b, 0x2f320021a10006f7, 0x3000a0604017e253, 0x3e7704039060300, 0x4d102004c104022d, 0xf300066720006c70, 0x3000932303656130, 0x26e6500302650039, 0xdf210060615004a2, 0x5100a7e200159651, 0x2b5650015863401, 0x5761400977030135, 0xe20004b103007273, 0x39060403566320, 0x91e210044223007, 0x6602023870401862, 0x1200b0203031cf31], fw [0x297b31000922000, 0x591010057101008c, 0x404005cf10016521, 0x4005610200442630, 0x34210000e0a20019, 0xea03029a1000206b, 0x50001a30204c0350, 0x177712005110203, 0xce2310272f320367, 0x6540123715017e24, 0x30113e4001542050, 0x87223008e730005, 0x640302a3100035a3, 0x21036e62404a0240, 0x365653012d22100, 0xf7b21009f603004f, 0x1040260260002c72, 0x100bb61002fd1000, 0xca40002c60400f, 0xd312024d624004e1, 0x100f2a20006fa10, 0x36c652002962100, 0x4d103004c101012e, 0xf4001e2b500099e2, 0x10005b5000276240, 0x677230024223016, 0x614010260301782, 0x230086a40024b614], fw [0x345b40004d73000, 0xa34020066104009e, 0xa500065101040362, 0x314b41022a6430, 0x42fe430182723015, 0xe42008e330053e6, 0x40037963402a5a41, 0x18c232047b20401, 0x9eb4103396040349, 0x400000460500c9a2, 0x3005910500571030, 0x4183410056103018, 0xa253005b26302961, 0x36e6540060103, 0x5f104008610101, 0x9920402d2332017d, 0x74002dfa21004a72, 0x57b53005e1030, 0x9ff01003ba03033, 0x9205020371301663, 0x13036d654016c241, 0x33ee40005c10401, 0x50e0203e2613036c, 0x642001122001d122, 0x60236a2102aeb500, 0x1d070200e9101031, 0x8b5002bff21026fe, 0x400088a4300e3a40], fw [0x42f40400a530302, 0x69b51040e60300b6, 0x71400a7e30014662, 0x2fa52006a1050, 0x4fa41024ba51026, 0x7b510007350019e2, 0x2301826240026b21, 0xf810000e122100, 0x7210300ca7130230, 0x641007cb50002421, 0x5222100701030, 0x64230003e235006, 0xf102006d102006c1, 0x4023b5000065102, 0x2df101047b25003, 0x8762101d25040197, 0x24102fae300072a2, 0x93100006b320, 0x2601006a104006, 0x1040022304009d1, 0x6fa4004efa03, 0x2f7f32037361200, 0x28e01050a6050050, 0x2600229a040253a2, 0x20a205005e1040, 0x4c026302aca41021, 0x1221005d104005c1, 0x103be224044de02], fw [0x19f741001133202, 0xdcf3100761040278, 0x304008d721011271, 0x7510104043020, 0x25bb300114b20034, 0xd10100c5a3001552, 0x120207b520074103, 0x17e22302a5b5004, 0xbd20300bfe3203b3, 0x105007b404037e61, 0x40205b510146b500, 0x6e2130019b31029, 0x6713036564302697, 0x24011a715005b250, 0x327b5003b110302, 0xacb3002303300129, 0xa500499a51008a71, 0x4026fe1000721040, 0x253f300025f31007, 0x104017f64102d06, 0x140057102006f103, 0x6d103006c10500, 0x5ce12032a704024d, 0xb4002fdf1301aea0, 0x300fc1000302a400, 0x6f2510014b10038, 0x461302e510101db5, 0x30359b310178213], fw [0x7f104017761200, 0x94723020fb52007c, 0x101007b104007a10, 0x50048b2100781030, 0xdba30020db5100f, 0xb100020cb51005ea, 0x4001383050192652, 0x190623007610502, 0xdcf32015d2530075, 0x10200c8723013630, 0x4017e22101e2b250, 0xa0a2101a6704007, 0x4104007d102007fa, 0x3004e9a0503de242, 0x1daa52021323001, 0x8e620036c63203c7, 0xb40018c652027071, 0x20282b30009e7030, 0x259a210390653008, 0xe6150033b21009f5, 0x120500019a604, 0x6325000a610201, 0xf020500a34040051, 0x10001a3623007c10, 0x20039a520277e400, 0x1eca04007b103007, 0xa1040042b2100781, 0x201ec20401dbe21], fw [0x24e50400bf40404, 0xad60401ecb35003c, 0x231003c734036c61, 0x2008810203676050, 0x4dd2620124a21024, 0xd625022c20500861, 0x202faa200269a31, 0x7f10503bfb4000, 0xc271300812230197, 0x23102632100150f3, 0x20267a3100243210, 0x7070304bba03001, 0x2b0202a7a50002cb, 0x2000841020229a50, 0x6c6040200a0400, 0x831040428b5002df, 0x6210390643000632, 0x2d5b4001ff2060, 0x2746240027a21005, 0x6e41003b705051e7, 0x30005771202f4101, 0x9a705007d10301, 0x2c5000282b500038, 0x2200192242044a10, 0x102f4340007e2630, 0x5426002bfe43028, 0x3605019765104216, 0x500099f430237321], fw [0xbea0401a661404, 0xcd7100377f10007d, 0x241006222500a871, 0x46df20007a6140, 0x25e420259615039, 0xb61400c2a520021b, 0x40008a1040092104, 0x2fd1030005a4300, 0x8660300286030042, 0x22000427210433a3, 0x20024310045e3500, 0x1b923103a3331008, 0xf101008810300376, 0x502c0210008e104, 0x261610037020501, 0x5935000861040461, 0x710023bf0300e3b2, 0x1008d105008c1030, 0x9ff2402fb101026, 0xfa2000bea3101b62, 0x5402dce31002f623, 0x1a6705021cb2100, 0x6122600841040083, 0x105011310003aa30, 0x301a0613003d2200, 0x8a1030379624019, 0xd241053d60502892, 0x6000c04040300f30], fw [0x1ae643040024200, 0x86a500493f010108, 0xa04007273203b564, 0x2009b104012e5000, 0x9a104004bb1303b, 0x3642009910200981, 0x4004b7120015a21, 0x118b4002b2e0103, 0x8762300971040014, 0xa230120f30012632, 0x28730301d4b400, 0x1abb3001ab653051, 0x71202d635003302, 0x50255363029bb40, 0x9210502b2f2100, 0xa4615004822001aa, 0x6520048721015eb2, 0x103f2b4000472410, 0x1821020070a05005, 0xf605000731003021, 0x2034db210070205, 0x42f5030377f4100, 0x97a32004ea50008f, 0x1020297b1002dbe1, 0x11a215024ef430, 0x8d1010027220024, 0xef23006de4101bd2, 0x410060714007d730], fw [0x75714008e10200, 0xc8b3000cda1300e4, 0x71201dd62303b563, 0x200ba61300081050, 0x8c10003b3632009, 0xd1040446b400083a, 0x500064220030e103, 0x2392210019b2101, 0x2cf3004096040006, 0x10500c0f4300e8b5, 0x516f3000037200, 0x3906230012b1203b, 0xc64201d8a0300051, 0x500ffb41038f613, 0x7be21009e10400, 0x9a10501d7a040274, 0xb40000410500cca2, 0x10390b4203c0f410, 0x286b500003102015, 0x500023972000ecb, 0x3101251000274a52, 0x33ef300432b3000, 0x210200c130500b1, 0x603000110200b8f4, 0x3009fe01030a1030, 0x3a76530166303004, 0xdb42012963000001, 0x5023736001a0350], fw [0x26e651001810403, 0x8a604009625103ff, 0x62000a7102039a65, 0x4040ba500008b200, 0x389603007bf02009, 0xf1010241223044aa, 0x1000baa03002f100, 0x44a21003ca65102, 0x15b31038a20500a7, 0x403020fa42026850, 0x40059b210029a410, 0x15105009270401d, 0xf3030014104020da, 0x4101dab500312a25, 0x90623019072003, 0x71350026173002a7, 0xa4003c4653052f10, 0x1d62520523b300, 0x31810300a0105031, 0x4a4001e261502141, 0x9e1010224232, 0xd2340031410300, 0x706040230730000c, 0x602031934000a3f1, 0x522200159a400, 0x1137020203100043, 0x2a4001d52520051a, 0x50009eb2101ba203], fw [0x83715017140000, 0xab1040012702028b, 0xb50001622401dea4, 0x268f4203cb6130, 0x2de22100a8210002, 0x3105006672304327, 0x4000b610401d2740, 0x27250403ca64100, 0xd030500211040320, 0x20400a7103027263, 0x201926300030a020, 0x37b3600067b5101a, 0xaa4101ef60301da2, 0x4102b2e3001ed624, 0x9b704009d74300, 0xb110101052050014, 0xb2000986040296a4, 0xca615001c1050, 0xc27230446330044, 0x434000fcb1200ae1, 0x300a410401d6242, 0xb6a30015522000, 0xa310101562320026, 0x61000a526301c1e0, 0x3050d640009b1030, 0xab1030099100009, 0x810301d524200191, 0x500a0101002ca14], fw [0xc510203b2b4200, 0xe3a42022df40010b, 0xb3004b1a4000b910, 0x401d070402f02030, 0x8b72402fdf4000b, 0x810200b710401ee2, 0x603ac61200c3103, 0xc2104008cb2001, 0xeaa2100b610503ac, 0xb410285a520204f4, 0x31cf210037a430, 0x291030537604031, 0xc631005833000257, 0x300065205009eb50, 0x2a761003a764300, 0xb1102002810203cc, 0x206002710303d965, 0x300b326203d97100, 0x39a300349f21002, 0x6102023f100014eb, 0x52026561200ae104, 0xb0304002510300, 0x2f6200015b5000a3, 0xe0200bb1010120b3, 0x10075a5001df2640, 0xba10201d5751009, 0xe71300e9b5100093, 0x400c040200e8703], fw [0x2b632103bc63205, 0x3d60400ac2230469, 0x33000ffa4101dbe4, 0xc7b4200c71030, 0x42925300ca103041, 0x4b3003c0e4100331, 0x2037360403ba654, 0x24e10001f525100, 0xa3020075b510030, 0x1040365b4000c510, 0x3009ba0501d06320, 0x43423600b2340009, 0xb2050014a40008bb, 0x2100c41030158100, 0xe9a50036d70301, 0x20f4200c21020042, 0x10005192500099e3, 0x1039b650012cb310, 0x3c0e0200c0102008, 0x8b51020361402413, 0x4200573200088b41, 0x2fcb41040b10500, 0xc7104006662000f6, 0x72401c1e2100a225, 0x103b262300be1010, 0x31f642040b204002, 0xc10500bb10403271, 0x300ba1050295220], fw [0x1f924301ba30303, 0x1ce210396b100253, 0xe1002ba614036133, 0x203f7f2002826540, 0xf6a50003b103001, 0x620400cd10402636, 0x1001d2e2001dd621, 0x281504050da4001, 0xf524103b3a4103c4, 0x64300be250035c23, 0x10075704009fe430, 0x1d623203eb61202b, 0x8b50023b50401cca, 0x21004a7130114713, 0xe9b40033b33000, 0xca104003910302d0, 0x70402bfe2001d523, 0x201db64101432050, 0x4abb400213b30003, 0x71050092605029bb, 0x5000cc10400b5263, 0x94b2101d865300, 0xb325202022160048, 0x100027836300a4a4, 0x2fde2101ff2360, 0x5237200076b0300c, 0xd20301fb20502967, 0x3033310301f9253], fw [0x8a71202c650000, 0xd3104004210203ec, 0x64100f6b40035374, 0x333a4002e2e400, 0x23fe2300d126204d, 0xc64002d9704004ea, 0x140268e130349610, 0x89253020724102, 0x40b500206253020f, 0xb400343a2502dbb1, 0x1a86120493e400, 0xe9b30038eb3100c, 0xd10300d9a1202f47, 0x30008ce430027604, 0x7c7040086b5201, 0x20e40027e3620006, 0x720031e100008371, 0x200d310301ab7400, 0x1e2614009e72100c, 0x3100008472001fe2, 0x6400c2100017da51, 0x34da41053e24003, 0xc31002856240216, 0x303028365400cc10, 0x101b9252003c1030, 0x11ea1303ca631033, 0xf101050d650011e2, 0x1300c072101f6704], fw [0x2fc73000da10400, 0xbc22600a66240048, 0x72304d0f01013c22, 0xcc7130099e420, 0x11461202dce30000, 0x125400b9a0502976, 0x430204630018ca50, 0xb920500de10401, 0xaee420192b320048, 0x1020113f1300d710, 0x30192a5103d96430, 0xe0a30024d70302a, 0x7620017c230024ba, 0x500040321012ce02, 0x230a3001ec62100, 0xb8e3103ea321008d, 0x220008d724033d64, 0x200bbb3000d62500, 0x152400403653003, 0x830501ae50002132, 0x50009e70400dc101, 0xa471400ffb5100, 0xdb104006061001a3, 0x30303c040000f7a4, 0x200da10201d2e210, 0x42ba500008704045, 0x1235015eb500281f, 0x41021c620008a301], fw [0xc572104ba23000, 0x36320043210501f5, 0x23102212320272b4, 0x102caa0203dbe030, 0x6c605001022102d, 0x5b5000e5103004f1, 0x50005300000d261, 0xd12520106a5300, 0xe4102004e10200ab, 0x720004d104029b64, 0x302041000137b420, 0x4c10503c1e30029, 0xa62403e064301f76, 0x3400de1020006102, 0xb53030204f2004, 0x5c22504a0a500076, 0x604013064004ad10, 0x4b10100072640, 0x6231008a60400b, 0xb71200daa3000deb, 0x52026eb32003d305, 0x2ea323048d35101, 0x2520200c37300015, 0xb300225f30004a10, 0x400dc1030272e210, 0x135e3100db10200e, 0x104041362001044, 0x400f6b300138213], fw [0xa7e42005610403, 0x3435001446400059, 0x60300dd223022326, 0x3044a61000ab7500, 0x2f4b3000c5a20011, 0x340402a9654008c5, 0xc7a320116102, 0x1624102f3a1000, 0x1910100a740002fd, 0xf41022ab40022822, 0x100dca5003b26500, 0x1aef230390605027, 0x7100027610002a36, 0x540121e430227264, 0x1a570400b960402, 0xd96150467e020256, 0xf1004542530121f1, 0x4036510300e96400, 0x120e3102cca3000e, 0x41030144a0200e31, 0x200b7b510433105, 0x269b310120f4300, 0xc9a250231220040b, 0x64300f6721034fa3, 0x10088a4000152310, 0xb4212005110401d, 0x5101011df2100472, 0x42007670204ab624], fw [0x3b361200e810402, 0x136520065105001f, 0x2100404732013540, 0x7263000bde200, 0x281e320057331006, 0xf620043e24001eda, 0x4000f66400133320, 0xf2a300104f4202, 0x2725400ed1040079, 0x10000601050150e3, 0x5f105014e7240, 0x1410102a1360012, 0xee3204d375003197, 0x30036e104005e105, 0x3e9740012ce3100, 0x5d105012ef130170, 0x10000e0102014f22, 0x302a774001cc6210, 0x1d9a0301b9624044, 0x675000e910402b06, 0x15020c653046f705, 0xca714036d10400, 0xe81010000621007a, 0x6150415642007d65, 0x100ade2000de1000, 0x2c9a2100cdb50033, 0x3a2104b1a5000591, 0x2005710403ec631], fw [0x268e12007110202, 0x37263021c6230231, 0x2420379104007010, 0x5046cb5000bbb510, 0x296603006d104006, 0xc102012140200772, 0x2000f610402d3a40, 0x118101006c10002, 0xb6030404641002c, 0x10003831000083b2, 0x31f730005cf020, 0x91e4100ee223021, 0x32320120f4000cd7, 0x4027fb210076703, 0x442250031e71300, 0x5fa0500677530190, 0xa50041765300ed10, 0x3006a10203ff6510, 0x2850302ba615002, 0x5e21041563202156, 0x540268500008ce41, 0x9eb20001f20300, 0x2b224009950003f2, 0x1000067105034eb4, 0x1002550202036040, 0x3fc63100e9102021, 0x465400ed25100e4a, 0x50006610200c9624], fw [0x10440302b5a5004, 0xa1f0202ef71200ea, 0x7300039251002c10, 0x3039a70304326410, 0x66a400237253007, 0x410500906240432b, 0x50001271300fc212, 0x12e404019e25000, 0xf7102006a10004af, 0x35102c9615039850, 0x10005a400099e410, 0x8cf20047420400f, 0xc1030004a4102e57, 0x300288b2100f9212, 0x12110000fb10304, 0x5f263002910000f8, 0x25200f6101042f64, 0x101c930400f7b520, 0x40b62301d5b4100b, 0xa100047020502725, 0x301181000016260, 0x40bb42016a20500, 0xf321201cc1000370, 0x6530398f43026ff3, 0x24af3000f81040, 0x83102021924103d, 0x935104d0f3000ac3, 0x3008930300f2104], fw [0x2f1e0200aa20501, 0x1df430319b300432, 0x621009fe230014a5, 0x10e20400006010, 0x106b130105223022, 0x7214038a6120467f, 0x201022500101263, 0x656040261f1003, 0xf7f32003d2640002, 0x6030296b51007d10, 0x403b2a4001504020, 0x108105022a65101b, 0x9b5202e2f200130a, 0x43042f631008ba41, 0x1d4a5000ee26304, 0x2833000187130433, 0x6420213b40009210, 0x300fc10100911000, 0x1146150090100014, 0x722100fb10401ae1, 0x2007c103038ea41, 0x7b102007a10304, 0xef60300791010078, 0x105047db5001f6b5, 0x40873002472250, 0x135403007a101007, 0x91020057b2000cca, 0x5000761010075105], fw [0x23662402d720304, 0xdca40048f2100205, 0x62301ab340008b10, 0x5041b632007c6040, 0x8a1010045263021, 0x4704031fb3003d22, 0x500d02400060b50, 0x23bf200113f1001, 0xde330013fa410349, 0xf300230232003024, 0x6f61400861050, 0xa7e410144b40002, 0x840102d664200255, 0x100841010417643, 0xe7a5001b523102, 0x32654053ea3004ef, 0x203020ba0202f3a2, 0xa3e4302306520, 0x3eba50013da53049, 0x961000f710000a93, 0x3102b520402b4205, 0x4db5103f4b3001, 0x8102002a2210255, 0x22400cc70300b232, 0x404a623004d1f100, 0x1d25010106103010, 0x4103010310400217, 0x12017ff2002d3641], fw [0x240651004a61204, 0x80252004d7500523, 0x73000d9b52011526, 0x3014ca03005db020, 0x34e7300190b40009, 0x47530114104025ba, 0x300171e210103610, 0x23f643011310101, 0x71f320237243000c, 0xa3002d6000009410, 0x501b6213030a7400, 0x281e31011f605031, 0x6b02011810400307, 0x120300f400106102, 0x135f32039b10401, 0xdbe20004a750039a, 0x10400dab52004624, 0x3023d65301ed3400, 0x23c63204d6e01023, 0xb6210150f3000822, 0x210090102022f621, 0x1e0f01008f10500, 0x8e105008d1020130, 0x100022fa50011410, 0x303981030190b300, 0x88b300152b40025, 0x5254011026201131, 0x30067713014e102], fw [0x2fcb31006010001, 0xa0a4004e56300450, 0x641012410400e0b5, 0x123102044de030, 0x266214005ce0303d, 0xbe04024c65301211, 0x4009d10200b1103, 0x43263100c7b5203, 0xa7103040d34200b7, 0x604025ba40025e25, 0x100e124201c86100, 0x16330301f7605031, 0x4740012010302e96, 0x5400a4a43019b206, 0x9b105011a10200, 0x53262011f1040099, 0x103009810200a3a1, 0x3031462401214010, 0xcc60300eab51009, 0x8100023660405263, 0x500033a51011d101, 0xeab41015c22005, 0x23a4005233400118, 0x1050120404042f62, 0x1045365200296300, 0x1dbe30005125102a, 0x620303c460301161, 0x403a234000c1220], fw [0x2a205005c50300, 0xe130202662640125, 0x10102e9000038eb4, 0x1013010100b9a410, 0x4b5b50009f104047, 0x3b5000b433000572, 0x1000b7a41012e103, 0x33a250011522304, 0x46740012310500b3, 0x3300105206012c10, 0x3048b224020b6050, 0x4cbf010191220030, 0xfa4000e061000565, 0x101211010114742, 0x34fa50012822304, 0x7310501137120104, 0xe21004d621012910, 0x2012ef1005407030, 0x4aa130120104012, 0xf32005a26101d2f, 0x210398f1300c8a50, 0x39ba32012226300, 0x9e105004e1030453, 0x63203d561500fc73, 0x4011f10501a0a300, 0x43363202a7b3000f, 0x3b5102df650008d3, 0x5011d10200f3b41], fw [0xbba40010d70300, 0xe3b30021730303c0, 0xf04028d60400e7b5, 0x1048e730007db510, 0xae10501a6712023, 0x8b3201e8652011c6, 0x1301e0f40046c100, 0x15761303c410301, 0x37104000c10001e2, 0x102008931300e962, 0xffb52006e2610, 0x13622301aef03011, 0xd72000ffb42013d1, 0x20166203028bb30, 0x239102005710000, 0xa61030130103037c, 0xf20006b241006330, 0x20433612012e1010, 0x190b500251a41007, 0xc100032772000e8b, 0x2102eb6500407320, 0x4972320114a4000, 0xa410500c0400010c, 0x20600c2a5000f361, 0x12910402552140, 0x140205012d261025, 0x9624047b1030281f, 0x10316a3200a0102], fw [0x1ec103014910201, 0x40104005d61200e9, 0x32100f6723004da3, 0x2030ab4004506310, 0x12c10200f2b50012, 0x1e03013f10100c01, 0x301632030302654, 0x7810003a461000, 0xca60503b3b510382, 0x33100cb34000ff62, 0x1004ba5300be1030, 0x403b300147105042, 0x63420104f20013fb, 0x5100c7b3200bb105, 0xba103014610101, 0xb332002d3b530126, 0x262005d703008b70, 0x300b9105053f2600, 0x84b30007223100b, 0x710200adf4001411, 0x2013d103000f225, 0x84a3000b610100, 0xb7100025960404d3, 0xb500486105005970, 0x300fa3210314a520, 0xb2250124101027, 0x822400ab730013f1, 0x3006d501012ee30], fw [0x493104052e26001, 0x1ea1503c1f2101ec, 0xa030056402012040, 0x2013b26301531020, 0x11e2150042a5001e, 0xc203001965000c81, 0x200fb21000fb712, 0x283100014910303, 0xc7a51007d7500195, 0xa21027a241000825, 0x14810200c77520, 0x3d9103007ca5001a, 0x5712001d235014e1, 0x3001c204007b501, 0x1b236026864201, 0xf21200f26100136, 0x21302e972500c710, 0x501a570501351010, 0x14c1020114714014, 0x71030056f2005311, 0x1461020072101, 0x17da42015040300, 0xc101001f3230067, 0x70400c4105045364, 0x2047d100004c3400, 0xbdf40014110402d, 0x6b5100c310400c21, 0x50403a3000f6610], fw [0x450e02034eb5100, 0x5ce4202a02030159, 0x1030012a51015e10, 0x300882510219b510, 0x1ab720008ce2000c, 0xc102015710202d6a, 0x30039b100018e650, 0x50ee40027e25300, 0xde10301531030515, 0xb500048a50000ba3, 0x1022f6250057a310, 0x1bdb420428340004, 0xfa3104bb60301501, 0x30453b500473643, 0x50c2030324a3100, 0xe3a500155262014e, 0x101045050002ca71, 0x2027d241005c4040, 0x1dab21006070300c, 0xa105014c103014d2, 0x6304cdb4000e9610, 0x398e2400ea60201, 0x3d251026e63401f4, 0x2320084a50015810, 0x50314b40045a6310, 0x15710500c9105011, 0x6623026625401706, 0x25002321403d5a15], fw [0x13b20600e9b5001, 0x4d223047932003e4, 0x10000067210297b4, 0x1031935000502050, 0x2f82310065a04008, 0xc50100c0f40001ca, 0x2101714030260250, 0x1f235000cf30601, 0x13e430031321011e, 0x61404bb203010db4, 0x27764102766520, 0xb6710006d402016, 0x10303e62050341a, 0x32019ea4200df350, 0x15e102015f26200, 0x8e21301487230453, 0x70404a0105027424, 0x10166223008c2410, 0x18a510284f20042, 0x1604019aa2101d5b, 0x5102daa400037705, 0xcd101002cb0304, 0x6e72301aee130272, 0xe30040c625013065, 0x15d2630142a040, 0x4fb3001ae400009, 0x1e3000823010015a, 0x32047b651012ce41], fw [0x190621015e72101, 0x77103009950104f7, 0x60300c87200496f2, 0x281e03011de410, 0x377e20007b403015, 0x9b30031f35001dc3, 0x3001ddb50020d100, 0x171103006822101, 0x7010402151030324, 0x61203f410103fe33, 0x9b221045af400, 0x51e35001d2e31009, 0x92410098251015eb, 0x40008d70302d3b40, 0x51a30006421201, 0xaab300028e2100da, 0x10501d122502fb23, 0x522e4000141000, 0x16d1040194250027, 0x825402a9b5000c8a, 0x4001aaa510072a43, 0x229100048664101, 0x2cf4001956030171, 0x1020023a320066a5, 0x6fa3200915010, 0x2bff20005ea3001e, 0xf02023fe410021a, 0x51018c6300099e30], fw [0x3dd70300eda3202, 0x4ca50004ca5002e2, 0xf3000e51040168b5, 0x353b30023ff130, 0x1782600150e4100e, 0x410100eaa3100ade, 0x31046d6310046323, 0x467500017710402, 0x97740049363102d6, 0xb4000a3e03029b23, 0x20030a5101c1f320, 0xe634002a3b52013, 0x5f200108204008b6, 0x23009e72300dbb40, 0x88640027e24300, 0xaba3002a1251009e, 0x100004aa100268e3, 0x16525302816410, 0xed7140121e24032, 0xa6310265a5202d67, 0x50003ca5102d6330, 0x2dab30029f26100, 0x3e23103c1f3200e0, 0x10100f6b50019322, 0x1027f62403656140, 0x15f2020174104048, 0x66310019714009d7, 0x5301ae4040012a42], fw [0x288204002c70403, 0xeb650000cb5001e0, 0xe40023be0300a350, 0x30213a4004996200, 0x40ca25049362100f, 0x8724021724001e27, 0x150481e0200f3330, 0xecb50028821400, 0x1963000eb620003f, 0x330032d221027671, 0x4037ce200149b400, 0x1bda0201a5715017, 0xd102050fa3101322, 0x2100f2a430182104, 0xe8b40025960503, 0xfc640028d61203c4, 0x60402df10000dba4, 0x88b400021a300, 0x3f7f12028b653009, 0xf50301dd7230104e, 0x41047362301bc102, 0x12ee4303f763200, 0x522610339603017d, 0xb520000624004db4, 0x102dcf10036e6210, 0x4737200288624015, 0x422102df20400787, 0x5041e6250207b21], fw [0x12361002eb10000, 0x15632018e10400ad, 0xe2101782500192b5, 0x30025f2100632600, 0x71603010361400a, 0xd50201241000001a, 0x401942210177742, 0x345654003070300, 0xb426100e810202eb, 0x2040025f40018926, 0x9140200f8a130, 0x1632050028e0200c, 0xa60400b3261000b6, 0x31015862400f7610, 0x2ae251019210401, 0xd5a51014f30302b7, 0x2530190104003c71, 0x401f02040025e430, 0x171610018210100a, 0x750101eca05014e6, 0x24046d5020150f40, 0x1ec205005b26001, 0x53713008c40301c4, 0x32104af350032a60, 0x4020fb21006ab500, 0x86200088a32013, 0xb41018e10300f7a, 0x400086a4202d0705], fw [0xc0500001c62100, 0x3121002d062500c0, 0x4010256e1001a010, 0x400bf50203f2b210, 0x2747230021b41023, 0xc65001aba3000bc2, 0x100162603023b640, 0xa235000bb21001, 0xff20500ff33100e0, 0x7100158725000160, 0x10433a5104171030, 0x171e4100c0741038, 0x633100bd50200c32, 0x5102d970500f2101, 0x4d721024ae1000, 0xffa02029b652034e, 0x6540284e40048662, 0x1017d1010086a210, 0x150f42051e74000b, 0x42320486b32005db, 0x52005b33001ef703, 0x192103039de4100, 0x31010083a400027, 0x650033b35000a410, 0x2003b60401231000, 0x1c1404030050000a, 0x3102016a2060018b, 0x4102f7f10037e715], fw [0x19210102a124100, 0xfb10100cab010240, 0x10300cb221000560, 0x20125b02012c5020, 0x4ca210230b5004d, 0x10401d2f310066b, 0x4001a6102031eb21, 0x43420302fb24002, 0x3714006222600e9, 0x31402a5653029f25, 0x100ca21203456100, 0x4622401a0102037, 0x3a50013024001892, 0x5000b910300b8100, 0x272f2000b710302, 0x8925003eb1000144, 0x240010450000bb10, 0xf7104004e6030, 0x13760501a072000f, 0x3710002363201426, 0x3008ea400184260, 0x38461402a220601, 0xe0e3100027030349, 0xf4000f610200fd32, 0x342b5003391000, 0x19e10201e0f2300e, 0xcb40048834200bbb, 0x5000576300102a12], fw [0x1aab310113f3200, 0x5cf0400a74020001, 0xa1402d6a4002c971, 0x3010610503656150, 0x1041020103103047, 0x532100a871300fc3, 0x130104e300379100, 0x7d25101a8b4201, 0x9d25302172030103, 0x101010f34001db40, 0x4021822101e8b520, 0x30b41048a502047, 0xa230036760401a61, 0x504b1610017c221, 0x14f220006b23500, 0xcc7530027a5002db, 0xf200071100014c60, 0x30121e2300596040, 0x428a5000ff104013, 0x550103cb71202f32, 0x1000007040286a52, 0x25e20044df0200, 0x4b6050120400041e, 0xa2501e2a200028e2, 0x4032110000ee2030, 0x48a500013e605002, 0x7630011263003e41, 0x1038eb5101a3101], fw [0x184235000662400, 0x8cf4301aaa3000bd, 0x40304c2634009fe0, 0x301b9104003cb320, 0x36e62502dfa03012, 0x10200f2710000ea, 0x20045050302b8241, 0x1e310044133001, 0x4070402b7243036d, 0x625007d631012565, 0x20370604022de300, 0x4b3206028d605044, 0xd50303c8a0500a7f, 0x30014060402b0a50, 0x159740045af0200, 0x2840202fb250008f, 0x70402f0213012ee4, 0x20006a4100ad5010, 0x254030450f41005, 0x6e420286b5201e04, 0x40078604004a101, 0x12c400021960502, 0xeb704011c61400ee, 0x20401c1f0301d7a5, 0x20030a5001ab1040, 0x493e30049650000f, 0xf72100b1a50037c7, 0x300062321044df12], fw [0x1c1102018eb2102, 0xc4221019e2400099, 0xf4201dbf43038fb1, 0x200b66120225f010, 0xc5a32014530201b, 0xd1040277f01013fb, 0x50037963101cf720, 0x1c1403052636004, 0xd1e1005233500056, 0xf3002a7b5001d460, 0x30173b2100016500, 0x2dfa500367100006, 0xde420496f32008cb, 0x210093260014b321, 0x45a503011410500, 0xe025302b0b500432, 0x750019b20500c773, 0x1003c63003472400, 0xb62300df24100d, 0xe251037365100bba, 0x4103676030066a30, 0x1bd103033360300, 0x7070502acb4000e9, 0x710035422304cda4, 0xc27210091f420, 0x11df100352213039, 0xa70500bf4030015a, 0x41013c32102e9623], fw [0x177b500319a5000, 0x3761201343010356, 0xa10034f100000260, 0x4025c100051e3300, 0xb3220005022104a, 0x1f42007be23026ea, 0x20182a5202eba50, 0x150400002361304, 0x4d10201c110302e9, 0x2410397a520204f1, 0x14270504d0e300, 0xb67120120f0201d, 0xd625013333002fde, 0x40011e1050067703, 0x370100011d10301, 0x1c10201446300028, 0x40302d3652024ee2, 0x1426040206b400, 0x2a0213011c101001, 0x131000df22104d6f, 0x400015b200025402, 0x151320020232104, 0x32b4004d06310345, 0xb210460205009626, 0x10000a310118a400, 0x37c50400e525202d, 0x624000ca41017c2, 0x60039da21011a105], fw [0xa2261052bb5001, 0x30104023c2140284, 0xf21031fa50030263, 0x100a7f4200285040, 0x253e30028450000e, 0xa7500467f3100e31, 0x12c1040025400, 0x4602600140a4300, 0xbf60200b170400cf, 0x23001a671500be20, 0x400ea251032c3030, 0x20e10201d0104012, 0xa10400d7a5201291, 0x30353b5201c8102, 0x3cb714005124001, 0xcc1040351b5101de, 0x34000766050522f0, 0x3037cf41033c2600, 0xe626101aa210037, 0xcf310365721004c6, 0x21039df31004fb40, 0x4aa51014110101, 0x8e2500349e2004de, 0xb400124105009ff2, 0x1406030516e400, 0x14262101de730038, 0x46150190a4003896, 0x402f425102d6653], fw [0x1da10400bdf4300, 0x56e43000310001e0, 0x10301d710202fdf0, 0x3044df3202f47500, 0x6f65100daa4200f, 0x3010268e4000ac2, 0x630234b500090b52, 0xc3721023660300, 0x4d62004bfb3001dd, 0x10300ee30100de72, 0x1013a104050d2300, 0xed61300f375003c, 0xb70401aa34000296, 0x5202fae40010d702, 0x18eb500171f3000, 0xc7a02001331202b5, 0xa04053036004d333, 0x2765202de2530, 0x1c173100f3251017, 0xa321034c23101da1, 0x20137105008cf23, 0x39a4101d010501, 0xef60501351020128, 0x32101d7101012731, 0x301cc10201cd2210, 0xa0a300140a0500f, 0xcb520018a30023ca, 0x1404c210002f4241], fw [0x14760400eda1401, 0xe6103000b621029b, 0x330014cb51025223, 0x5001326301461040, 0x1bd7310142605009, 0x8b5000cd60400f21, 0x201e110300eb714, 0x1e0102013821500, 0x76b020234b300213, 0x64003d470402faf3, 0x38a10001401050, 0x45af30010935001d, 0xe10301dd104039b6, 0x510389100005c400, 0xe9240013f10404, 0x5a6400413a5004bb, 0xa500251250000010, 0x10366b5001b52350, 0x432a300131240003, 0xb400366b5201e61, 0x400bff43033f650, 0x8d704006061400, 0x4bb12017150004e9, 0x604046d503039850, 0x20450f3102492250, 0x1e21050025a2100f, 0x7251021ca4003c1e, 0x2005d6140007225], fw [0x14523103c050000, 0x1221002f42310020, 0x224006fa5103ac63, 0x400d9a50033ba500, 0x3daa32023be31010, 0x450103d9a3101236, 0x5001e2640458f10, 0x35e232015010401, 0x8e6400124704002f, 0x6210320223023ff0, 0x30078603039c3600, 0x6de4300f6240044, 0x3b50007010001932, 0x5000ba70401d7250, 0x43e25002faf2000, 0xf710301e81040398, 0xf23033fb4001ef10, 0x301bc62300ba2030, 0x1a571401ed10404d, 0x6e4001ec10500072, 0x53001824101a3724, 0x5640400ff75104, 0xd825004d062103af, 0xa100072a4103af21, 0x2fc72001481040, 0x19e650045af3104a, 0xbb500347250009f6, 0x4003ad61000ff252], fw [0xa0a3101a510000, 0xdc604003962100d7, 0x72102031040051a3, 0x1045ae30010e2630, 0x46c101034726004d, 0xc250042d220048af, 0x31007861300c0e40, 0x1c0b5103c810003, 0x4fa51011732302dd, 0xb12000020101ad70, 0x3005f60400236120, 0x4e5250014f315044, 0x2260013f100042fe, 0x300171a310027231, 0x75632051610000, 0x836120170a43002c, 0x30302b635000c0e4, 0x100fc63202841020, 0x353b3200f8a24007, 0xcb31005db5001576, 0x4034a7500284f40, 0x159104023ff0200, 0x8601030d25303a2, 0x360005da50009c22, 0x3015710301de7310, 0x16c340004c33001e, 0xf10403e4a4100222, 0x64011f6030066b30], fw [0x362250003a22001, 0xcf213014f3050042, 0xa130113742003220, 0x404e3b3000006030, 0x121400024d724000, 0x5702002762002c96, 0x5004fb41007f615, 0x2031050209a3201, 0x2ef3000c5a4000a0, 0x605004da31025bb5, 0x272f300404b520, 0x1c5b51000321201b, 0x170300b6b5001e2a, 0x300047301024b714, 0x6040345b5002, 0x710200112320206, 0x10401e825204b770, 0x401d061003386100, 0x12612046f104020, 0x5101014f225007be, 0x24016210204cda50, 0x67b50024ef0300, 0xeba52000260204de, 0x6230088b5001c821, 0x40174a430067a500, 0x15e10400c4224002, 0xb215010f26103192, 0x41002a241013d614], fw [0x13e70300ba70504, 0xf0b30014c61401c1, 0xe42000f220017310, 0x2008db2100011050, 0x17e32101fe313023, 0xf404002161000001, 0x2040db520117210, 0x7a61301c150004, 0x6df30037ce300120, 0xe42017110401e0e0, 0x104b5b40020f1020, 0x5c40301bdb53017, 0x105002b25301d2f, 0x4101da7210413a40, 0x365a30003622101, 0x66324000720300c1, 0x306020b1040125b5, 0x2023b402017da410, 0x1ea624008361500c, 0x5720020710404073, 0x21045236002bfe40, 0x5cf12020610501, 0x5c2130113402042b, 0xa400056f1000b7b5, 0x20510203c15040, 0x1e050001ed101003, 0x241020525000f77, 0x210114712044de41], fw [0x3edb03012e40004, 0x81f040120501018c, 0xa32021210301e162, 0x4012ce42013ab500, 0x56503003d221017, 0x7101012422301a66, 0x40117303021a104, 0x4e7a42030d24302, 0xfc62003661000268, 0xf300183704044f20, 0x40008102005da420, 0x1521000326241011, 0xd40002432240398e, 0x41043e2600159b50, 0x3c1f410251a4001, 0xdd724046df3100fc, 0xa13003030103c1f3, 0x1000610303f27210, 0x30120501f5321011, 0xe72000dba50020e1, 0x5011d7400493f30, 0x11c750020d10302, 0x141020366a4203e7, 0xb5001737230025f2, 0x50e50000031030, 0x31f74000dd263020, 0xc25001c1e0204f81, 0xf2612008b624], fw [0xd0306019ea2302, 0xc10201e1721012c, 0x50104fc260051510, 0x226a32010ba310, 0x191030220104013, 0x3241001810501aab, 0x410334253021c104, 0x17f103005232101, 0x59a300204e4000ff, 0xa2102d6b50037c50, 0x3010c203017d1040, 0x1a8b02009f62002d, 0x100012a751021a1, 0x5050ef4003dd615, 0x327340018f70401, 0xf020603192310327, 0xb3003db500001510, 0x3004e6040135e210, 0x404a12002e24203e, 0x9b3000141050015a, 0x5002d43040012614, 0x16e306001210503, 0x2b25101215030028, 0x50001c8210034db5, 0x3f22300fd3300, 0x921000214103000, 0xe105009fe24000c1, 0x5018ea41000b103], fw [0x29a6040426b5202, 0x3f603046de420025, 0x1040212b5202d910, 0x120403b92310, 0x18e10500b8e43049, 0x91020056e200015a, 0x5100d9b420072a40, 0x1d1210011340300, 0xadf210229104003b, 0x20301d071202a7b4, 0x1e730303de3600, 0x6fa300023103003, 0xcb53005da3200216, 0x1300211050219604, 0x2f16300351a0401, 0x95605031f2310130, 0x250000d26003dbf0, 0x40216323000ea400, 0x48fa15004a21302a, 0x7a2002366210171f, 0x20008865000bfe02, 0x27060300dca5200, 0xf32101831010393, 0x32401c1603023bf2, 0x4046de30003d2100, 0x20f103009b100032, 0x1654012e502020c2, 0x400044265021c603], fw [0x71a31018130600, 0x57720031ce2000a3, 0x4000496632034c23, 0x200a661501943230, 0x4ffa400033704000, 0x65304deb5001f52, 0x10019e10401f1330, 0x28732300c630100, 0xb0204001b25003a8, 0x203048f710020772, 0x1002c10200eaa300, 0x3bd240032a65200a, 0x9330013db51022b1, 0x30135100007da10, 0x25ba210042b5200, 0x9fe41040ba510268, 0xe20014f323000160, 0x2018b34200203040, 0xc0e3000bff4100c, 0x7a42033b740022a2, 0x520450f1204d3340, 0xc0e430508b0201, 0x8f71301e0e43021c, 0xa5000bdf4101ec60, 0x4002910503502630, 0x1cd2060234721002, 0x710502b0b4000261, 0x50097100018f101], fw [0xc0e2001a510100, 0x9f4040277e310016, 0x3010271360023910, 0x5014010101a31020, 0x5a252017ff40020, 0xf721035c23200086, 0x53008ea430477100, 0x114a30005b23200, 0x5826300572430269, 0xa510121404023610, 0x501bb33003a42100, 0x3a4a10004fa3004c, 0x2615000665102321, 0x203336530258305, 0x33103015370401, 0xa010502131000005, 0x653045af120238a3, 0x2003061304e9a040, 0x24e6030030105000, 0x46530284e3002201, 0x201081000225e31, 0x3624014875300, 0x1565003502530077, 0x3210253710004b10, 0x2c6f400283a030, 0x26240177710004, 0xd1010001624020f7, 0x23030f6100020260], fw [0x3dc100006622102, 0x30b4002bfe3003db, 0x100024010400c7b5, 0x30426a12012e4030, 0x25962104cd750029, 0x4a23006421304a1f, 0x320023650020e621, 0x3b10103c7b5102, 0x94223022e22104a1, 0x642000564302a910, 0x219a02022e2600, 0x15651033f100000, 0x464300e9a5101a61, 0x303c47030014643, 0x23f64000b8e3200, 0xb91000426b0204ad, 0x103015810202c6f0, 0x3004b703022a2420, 0x25b7100459703000, 0x2614037226002aeb, 0x410473b400150501, 0x1b97240118a4100, 0xc5a500048603000e, 0x6400234102023c10, 0x4023ff2103342430, 0x643023b103034, 0xc331007fa5000492, 0x240095321034e750], fw [0x3ea21304b110200, 0xcd100001562000ad, 0xf3000c9614001462, 0x301cab4100946230, 0x421a50001c653001, 0x26130204e23003cb, 0x2101a73420519a50, 0x16626102b8b4101, 0x30a31040136000a6, 0xa3003f0321015010, 0x202b7221048ae420, 0x1e731300ad500027, 0x2404000e630000c6, 0x420052251023f102, 0x8a603015e75100, 0xe7b41000b614040b, 0x614009ba41033c22, 0x100bfe21001e2300, 0x572320098a4101a, 0xb102001965400186, 0x4303456230118721, 0x3f2b50000861300, 0xbde2100c0e32003c, 0x1050068223023e10, 0x40025e3102a3b030, 0x15d2610053220000, 0xc62104136100398e, 0x4300ab3500031240], fw [0x2d325000bea5004, 0xe23030066b520021, 0x61201b91050467f1, 0x2006324004b66030, 0x9e604009f403011, 0x3f430261e4001a83, 0x40350243008ba13, 0x159340001c61300, 0x48105007110100e9, 0x71300c562001c1f2, 0x103363400284e410, 0x29631041e620023, 0xbf40024c1020284f, 0x3400286230027634, 0xc040300d665001, 0xa870200266230236, 0x1030227204027740, 0x400f2b4000256320, 0x5b2400251102000, 0x6b24001861300bd5, 0xb43500272a32, 0x212724001b33000, 0xc9102031472100b3, 0x350037226100ca61, 0x4024e64000296230, 0x4210503ef203016, 0xc23104b162000216, 0x4200133200224236], fw [0x664100ad40200, 0x9ff21025c103037a, 0x2630081235017010, 0x103c150300056030, 0x389a240413740000, 0x46130177752009d6, 0x5000a07040005b40, 0x365402b972000, 0x3362401dbf200146, 0xb300418643003064, 0x2000265400a7f100, 0x477b05025b104012, 0x42050001614004d1, 0x5004c102034a350, 0x50a604045ae0204, 0xada50007e2310001, 0x2500027614019c31, 0x3027024000266430, 0x1cc101017c250052, 0x2f4000fc73201bd1, 0x5033a2400240100, 0x1e0e41006a72000, 0x84b50030f71000a3, 0xf3201af21304a1e3, 0x20404b0203836150, 0x23c714004a105002, 0x3620017150102511, 0x40408710002c654], fw [0x732240103b5102, 0x3c21500156410109, 0x32100a7f43003b63, 0x2003365404101000, 0x1d533100bd402001, 0x2643025c10402d67, 0x30001b2300071a50, 0x3a320008824300, 0x30612008726300ed, 0x10100d6a50025010, 0x23be41018e2400, 0x284f3000ab74003e, 0x9b21017d7500121f, 0x2402dca100213a50, 0x534303000361000, 0xe620000c632002f, 0x631015eb30000b65, 0x4017410100376530, 0x431704017e263040, 0x3610025b1010141b, 0x500171f40009f501, 0xcb36000d664000, 0x86430149a500076, 0x10004206030272f4, 0x30499b4000127120, 0x48920501a5605011, 0xdf41000462300511, 0x501da70300db720], fw [0x21632000a22103, 0xcd30300281000066, 0x10500f810200adf1, 0x1cf105000ea500, 0x1e6a3201ea621006, 0x5103005424100343, 0x2103702140042620, 0x4e3b20019326300, 0x3b65204e9100001c, 0x643019225201ca74, 0x100046040171e300, 0x141a5100ada3000a, 0x66120060101005f1, 0x3007d23100ad503, 0x516b31012ef4301, 0x252520006a310104, 0xe200021710005d10, 0x1003764300042050, 0x1e671402e9b40007, 0x670400adf4300a8a, 0x100396f2000a7503, 0x51630017f50000, 0x57631018c6400268, 0xf20003c634005710, 0x50001a5402561010, 0x277f4200c0501011, 0x3e4200bf4020437a, 0x52023ca150151330], fw [0x33a50008ab5100, 0x42641037c6410226, 0xb0200ada21006071, 0x20296a42021d3400, 0x2522360060210013, 0x9263007210502721, 0x1002a2620071105, 0x2c6e40022df0101, 0x166030150f02006f, 0x632023b400006f10, 0x50113f0300486200, 0x4201000071204026, 0x1e300193260042d3, 0x60032a1000028613, 0x59b50019d26103, 0x66a5000266130018, 0x71000c05020269b4, 0x100bf40100aba500, 0x962520272402000, 0x5102019775001c23, 0x500bf1000015a31, 0x6a101031c50001, 0xd4104011de400421, 0xa0300bd401036b62, 0x3040b60400c0f420, 0x1cf7500067102005, 0xdb40037225101972, 0x51003c62401d0101], fw [0x30aa50020710300, 0x4b65400eda5100c0, 0xf210124204038765, 0x30205103011aa320, 0x1a726300df32101d, 0xe740007c105023be, 0x23006ca210078101, 0x39c231019e10100, 0x51641000371500a4, 0xa200463704007510, 0x30519a2102dfa040, 0x3361401ed740003, 0x63201e610503836, 0x140093240004f652, 0x277103027610400, 0xcb400417100002f, 0x6410302a5000eb63, 0x500f120403a22510, 0x272102004c653043, 0x7624021635201021, 0x2e2e200137705, 0x3d3030281f0301, 0xde1040270101004b, 0x61401dd105013e60, 0x30272f4000ffb210, 0x2b2f0104aa321013, 0x6300435643019f7, 0x510486b300319b41], fw [0x46c7240388a1000, 0x5d6530261e3101ed, 0xa500238b52000371, 0xe7b5000e0a430, 0xe6350031323202e, 0xba04001336202faf, 0x4004777150342340, 0x51620032b32304, 0x28350005962400de, 0xa41046c740007860, 0x500566410206a530, 0x3b642007f10100a, 0x9232027926001ed1, 0x5027a263004f642, 0x3c710001ea10201, 0x1de31037e6240283, 0x2050279263007322, 0x265a42018c6500, 0x477705003964100a, 0x70503a224102fb6, 0x300129640004c613, 0xa5235009622100, 0x7d105003761303e9, 0xb310345a500174b5, 0xf6b210037b410, 0x104e4200b4320018, 0xca400300100053ea, 0x4001e810501aee23], fw [0x5d643021a10201, 0x47a21005c6130012, 0x3020276614002032, 0x3040324000f33400, 0x2031030459615047, 0xd740006a62302e7e, 0x40007f713042d221, 0xc201005331200, 0x72230499b50008b, 0x1020529205022123, 0x6765402f1f020, 0x372050039a51005, 0x965401fc10000576, 0x32003b6020284104, 0x1b7261008a10504, 0xf064202831030056, 0x63101e2b20006662, 0x3020da3200656540, 0x1f7101019ea5001e, 0x7304008863201f61, 0x10088105031cf20, 0x284f32033a65002, 0xca4200ea34000f8, 0xa520060652005f65, 0x103bd26000796520, 0x19273203bbb1200b, 0x32540084105027b2, 0x60005e65200dcb50], fw [0x18cb30002d35100, 0x8aa02008b721028d, 0x103004b634008b22, 0x292104006a6530, 0x28bb41051a303006, 0xb40027b25000a92, 0x3000ac2530088a41, 0x33bb3103dbf0302, 0x9b34000371020066, 0x613043d303006120, 0x6008722000656240, 0x5f2050102a50039, 0x8f0302c6f020104e, 0x2300941020409a50, 0x413b30029b73000, 0x48641008b60300c7, 0x25300e4b50027925, 0x28310400427230, 0x2061020070651044, 0x6a400232b50006d6, 0x41006c621028d104, 0x24303016526300, 0x60642005f6210025, 0xe3000ab330024c62, 0x1039721401f22320, 0x2041040025e41005, 0xe642010661300376, 0x4002236300a2241], fw [0x9e10201bd63202, 0x1410100f3a3101b9, 0xa2400bdf21029610, 0x2011263500006050, 0x1c140103a3321029, 0x6250010361300516, 0x3100a4b200190710, 0x121e20009472103, 0x35330007c6340186, 0x22000ff34101de10, 0x7b62100942200, 0x7a632029210503a, 0xc652007865400ba6, 0x5009d1050277e21, 0x1c1741019e64001, 0x1f60402f7e100076, 0x613016db02007565, 0x4004f63204311000, 0x491b510366a40007, 0x2642020e10403a32, 0x32007164300af223, 0x74652007064102, 0xd104006f634006d, 0x631006c65100b521, 0x30297102004c6430, 0x11de430097101004, 0xb624004db3201262, 0x20033ee3004cdb50], fw [0xeba5002f1e4000, 0x846130286a42031d, 0x33001ce23202c426, 0x4b1b3000a06150, 0x417605007671203c, 0xc20502e962000a01, 0x3014f313023fe43, 0xf3a300366a3000, 0xe7a41021c10500c7, 0x632011a632005961, 0x404b565000576100, 0x26ff31007c614007, 0xb641007a65200c8b, 0x520098a210056621, 0x7863400ca70300, 0x2b2130232100009f, 0x10202ba6200057b3, 0x1022731304ae2600, 0x76653050e100007, 0x562400e3a310504f, 0x2100d1253018ea30, 0x2191020261e4202, 0x5cb410074642023b, 0xe210113400050463, 0x1004bb0302e9b300, 0x4aa4100dab4000b, 0xff21036b62502dce, 0x100319b31018c100], fw [0x6a64302a826000, 0x8d624000673002a1, 0x21202c9621026762, 0xad1040516f310, 0x16d60302d030402b, 0xa605006761402b01, 0x400403530149100, 0xab105053760300, 0xffa3200377030066, 0x643011de32020e62, 0x292624008b6510, 0x3837040065614011, 0x4a2004d0e4002962, 0x400296723007bf04, 0x8a61200a861401, 0x86050206100007f, 0x65300a810501d240, 0xade4000a71040, 0x4af360035621000a, 0x610103c164102aa1, 0x3005d60302d6a42, 0x256501008864100, 0x60632005f64102fb, 0x64003bd242008665, 0x30051a5102a02230, 0xade30005e632031, 0xfb31046cb4000e7a, 0x51005c6430135e32], fw [0x1abb500026a4001, 0xe050100d921200c0, 0x1040027204023ea4, 0x300e324200bf1040, 0x23734102b5104033, 0xaa5002ba1040504e, 0x2101bda43008b641, 0x1e110201e426100, 0x270500bd104008a, 0x64201476030056e4, 0x48a4000706030, 0x516f320270b42043, 0x271000ba10102b01, 0x500ffa310072631, 0x12360404f9e4100, 0xfca120070631047d, 0xb4001de751005650, 0x6f62401912620, 0x155312006d621006, 0xc641009465100ec6, 0x1000086030088630, 0xd204008664300, 0xeaa1200bde40001e, 0x2350121e0100a6b5, 0x1dd22100bf5000, 0x21630602aa104006, 0x7604010a304008f6, 0x5400846430083653], fw [0x29624007b63100, 0x7a64200b7a210078, 0x62400e3101026140, 0xc810502a82530, 0x276210078b32007, 0x664300756140294a, 0x2502fc723001b206, 0x2942250075b2102, 0xe7a310324605001c, 0x605007463202ba10, 0x501e661301383030, 0xc76340523a50040, 0xba04023210303be2, 0x21024a1010177b40, 0x197a40009265100, 0x8d723009a6030345, 0xa400091631005910, 0x303c920500906410, 0x5165000c510503c, 0x820401c1402019d2, 0x63037ce4002d9304, 0x2da710003d22300, 0x8f62402fae320277, 0xe43017fe40015872, 0x40154206008d6140, 0x4ea206009d602024, 0x410204e920504e82, 0x602faf1302fb650], fw [0x4103013540200, 0x310400a750000a0, 0x6240147623002540, 0x1050d24001f52610, 0x1deb30000210400e, 0xd214007f643023d1, 0x2023c1050001104, 0x9a702028861300, 0x9f64302c610200ac, 0x204023b104023910, 0x40397703003d2030, 0x103013d61000f, 0xca420105203009a6, 0x530028f43004fa50, 0xe62520387a5000, 0x9765300b433100a7, 0xe400516e31020db5, 0x1ca72304f7a500, 0x4f1000253101037, 0x9604027064002c91, 0x402b56040251101, 0x479350040726101, 0x3d65100cf2200234, 0x10500c910100dd21, 0x302f471202c02510, 0x2ab2530023615002, 0x20502aa74201ed2, 0x230006b2102a8250], fw [0x16230302b5001, 0xcaa0100223030129, 0xb4000f822402c226, 0x2006431201536130, 0x15101001410300a, 0xe651031022102d01, 0x3002b3050012103, 0x11a613000c60101, 0x12a50008a63200ab, 0x612006320303eb65, 0x20006324000e1000, 0xc10202dab40025, 0x9a54000b10402d31, 0x302cd2600088620, 0x3e9625039335003, 0xf7f4000893510086, 0x62300ca712029462, 0x4006aa4000561000, 0x481f4100f1221007, 0x2710025531300081, 0x30232a50019e100, 0x2fa4040281e0200, 0x84623008364300c2, 0xb500261e4102d010, 0x500ee26400061010, 0x1333600014721025, 0xc65101abb4000051, 0x301e6a140028501], fw [0x1c103041824204, 0x8c71002cc61000d2, 0x22003f6b30012ca3, 0x103f665300ab6420, 0x6e35302da101033, 0x6350020c253005ce, 0x40116652002f724, 0xdb105054161000, 0x9464102c97530092, 0x60400a8613023260, 0x402dda1200787040, 0xba6340006650011, 0x730400a763100861, 0x1476050001a51, 0x1d5a21018360503, 0x7222600926410019, 0x1040018103009162, 0x100906310523b400, 0x51e3400125a4301e, 0x40302383040146a, 0x50034d100014ca51, 0xb6613018b34000, 0x8f6140076102008e, 0x643006832100c0f3, 0x10277f03008d6540, 0x365b50008c63100f, 0x92250157612008fb, 0x2101214030124a43], fw [0x1576050277e4102, 0xd126000291010091, 0x50002e51040121f0, 0x30023a1500dcb100, 0x2dd105008ea13003, 0x972400d430300281, 0x300271040121501, 0x9b60400e8a5004, 0x7ba040026103008c, 0xa4100ba6540113f1, 0x2002510202da1040, 0x9b64103c1630009, 0xa643009962100986, 0x4101dea5000c7651, 0x212102010523504, 0x523400097643001c, 0xa0500d7320010123, 0x502cd24002132520, 0xb6653012cf0200c, 0x5641028160301a8a, 0x5000c465101e6100, 0x2110202df10400, 0xb1624036e60500c2, 0x651005a250044df0, 0x30057b1201606130, 0x2dd104004423100a, 0xe64100ad63202e9b, 0x5002f1f300410603], fw [0x5fa04001f30404, 0x1874101f710000fb, 0xb510170b4002e7b4, 0x1008d103002f1010, 0x2836040259603003, 0xb50001260301ddb, 0x30050ee0301b5236, 0xc7631013fa3201, 0xa3704017fe3000c8, 0x610047b6500124a0, 0x50094603008b1000, 0x83a20050d25002e, 0x9a40000b60400c56, 0x31033e50002c6e41, 0xe3b5001e2a5001, 0x7fe43002c104002c, 0x62300c463103e360, 0x401bdb5200676030, 0x28d100025b72000c, 0xa65200c262000bfe, 0x300882400140705, 0x2296040014a5103, 0x91223008fa5000e3, 0x10500f6b52025b10, 0x2033ef400092a210, 0x4096530418232026, 0x4a0301c1f4200f92, 0x2002df1030142704], fw [0x23db30003b10200, 0x9a1020261f2000ed, 0x105004cb50004260, 0x300ab6320029a500, 0x28f1300ec105002, 0x6a300398f04016c3, 0x60017fe200115224, 0xeb10300ea10503, 0xf7e3002b962002cc, 0x723003910100a864, 0x3005c50002fa6300, 0xa762103f4b40003, 0x710300b6b4001efa, 0x31008371000e7105, 0x356610044673002, 0x44030261103036e, 0x100008035102db72, 0x103f7e400481e320, 0xca64200e3a3001a, 0x870300cd61202766, 0x1000941000043330, 0x1aef210033b1000, 0x3310402e710100a0, 0x654009ba21011022, 0x1051eb500099a410, 0x98a510187330003, 0x102010e22404212, 0x23000410200c8641], fw [0x15862502ec25201, 0xe0f4300bf63200f6, 0x10502bfe1001d4a4, 0x1d5a41034f6040, 0xc77320056f3100d, 0x96120025f1000751, 0x4df7030270104, 0x2fb1030078a0503, 0x8eb40011a61202a7, 0xa3000297240142a2, 0x100bd63200bb6120, 0xba62401d2a30017, 0xfe3202e710004af3, 0x4000bbb4102fa103, 0x2d3240008e71002, 0xf626000db61304b5, 0x6540418652024c60, 0x400da65300ebb510, 0xf31050142a5100b, 0x66430146b400029a, 0x300137a3200c0e31, 0x159a2102ae72300, 0x3c10400e9b2101bd, 0x73200b1614028440, 0x99f3002e51020, 0xcb30026630300b, 0x1b2100a350201c1e, 0x41006520400ae631], fw [0xb9a21000860401, 0x4e652042b653012d, 0x2150277102027610, 0x3017f40300e46140, 0x277e0300e364300c, 0x8631004630301cf2, 0x1402761010048101, 0x5c504015ea3102, 0x37223030210100fb, 0x1050443b4000c270, 0x302ff223023fe130, 0x1aaa3103c4a5001c, 0x2313038fb0300b03, 0x3008ce230428b40, 0x97704018360300, 0xdb623023622402e9, 0x61000c764102fb10, 0x40060a5000da6430, 0x37602043d323030, 0xab5100d232400565, 0x200b850002ef240, 0xbdb10005cf1300, 0xc464100d964100c5, 0xb3200c3631014110, 0x27f10300c26410, 0x23bf01003963000d, 0x7b20006f21400421, 0x100d6613028bb21], fw [0x3b4216026ea5001, 0x3d25302ccb420251, 0x10003f6740006d50, 0x2044df400026b500, 0x3b2a5004b6100003, 0xc6140124a040171e, 0x20020b7120007250, 0xe3623023620400, 0x4f1020251b500283, 0xa0501a3b2101a061, 0x2010810301b91020, 0x23f503033e402004, 0xe10403c0e0402926, 0x250144a50004c103, 0xc0f4100c3a5101, 0x36215010610102a2, 0x205006c204006ca0, 0x40433640006df310, 0xf7a410217313024, 0x251024ae3100ae1, 0x1342420094b40, 0x437723004b10402, 0x3b50102f62400058, 0x230008cb30012f26, 0x300ca632043e2420, 0x47b60400ff105017, 0xe3510014b2102f32, 0x410300f0200de620], fw [0x17fa0103c860500, 0xd963100fd2200072, 0xb510256242005910, 0x4024630300561010, 0x481e31024e503026, 0xe604025cb5100ade, 0x4104dc24000c7100, 0x7a214007aa1402, 0x30b300079a230365, 0xa40007bf410204f2, 0x30029b4003b31000, 0x25224103c4650043, 0x56520106210024f2, 0x610126252016b203, 0x10d105007e20304, 0x4672000c410000ec, 0x642012521200d522, 0x303b436000caa020, 0xea641031810200a, 0x4710027750001caa, 0x52000a2010256e31, 0xffa4200d9b3200, 0x7bf03023e1020529, 0x206048150401c8a3, 0x20413b500028f210, 0x577300118b30030, 0xa10201ecb3101e86, 0x4200cd6420051101], fw [0x156253033ef2400, 0x6a10301f423602fb, 0xa50020a261043233, 0x45971300e06430, 0x174100011a103021, 0x5704015522500671, 0x403cc2260066103, 0xde641013b25300, 0x65104028b721014d, 0x22100c3320013925, 0x302d3650017da300, 0x16da32028d105012, 0xee40029aa4300ed6, 0x3200f66230213a30, 0x28b102011610501, 0x18340032110200ec, 0x6320060102004ab5, 0x100dc61400eb6540, 0xea63100db64302a, 0x6303008c502005e1, 0x2044de4000da623, 0x2ebb51004da5203, 0xf2340005c10300e0, 0xb4000c9100017f40, 0x1007b50300271000, 0x479a50012b23200e, 0x764201121030008b, 0x5000f3641022de31], fw [0x261241003530303, 0xe620301d5b2100be, 0x10000dea51009022, 0x30090a230091f310, 0x8e7120123103052, 0x63400523330014d2, 0x10005424001eab52, 0x316b50012110200, 0x56f21004b1020042, 0xb400057a5000f861, 0x30458e1001ebf030, 0xe56320259103044, 0xf61300ff64203271, 0x1015d2340435a50, 0x17f50200d7a4200, 0x57a5100ed10002a7, 0xa4101a0b40007210, 0x2028bb4000f66130, 0x71103007010102a, 0xe10300c7352006f1, 0x4006d101006c101, 0xcb220023b40303, 0xbbb03017ff420516, 0x7300112732004724, 0x11223102921030, 0x30cb51005764203d, 0x2226041c22303211, 0x302921020436621], fw [0x1e610100a350001, 0x351030143302029b, 0x740026d26100e861, 0x300e5a5200982040, 0x98a0403e1226005, 0xa32100e7632007c7, 0x20026b300073240, 0xc3b3000c2b4004, 0xcd720005c603053e, 0x630007c104007b10, 0x1007a10200781040, 0x257360027510000e, 0x3721014a24202756, 0x403331020076103, 0xf3b02007510402, 0x73350009150201f8, 0x340022e205019562, 0x102f1e4201292400, 0x741020247330012, 0x910501692230234a, 0x41003622000e0a53, 0x173603010d60200, 0x8c5030197a30002f, 0xb52037ce2102dd63, 0x2005cf4303882100, 0xfb64200e7b3100f, 0x2712008eb20034f2, 0x5002713300510a32], fw [0x37c404033e10300, 0xc3b200086103013f, 0x10502fba40019131, 0x202daa5002c6a210, 0x2432400130b5002e, 0x2f100204e43004da, 0x410204a210083103, 0x12ca4100d9a3004, 0xd335000f36310142, 0x1000434213005d10, 0x2ca703013e1020, 0x2641020225e01042, 0xff400144a4001826, 0x2302c0a3202fae43, 0x28f240129a3101, 0xc863200ecb21013d, 0x632008ba4003ac25, 0x7343038eb300, 0x1cab420307603009, 0x95020157213007f1, 0x30072a5102a7104, 0x6df2103a832300, 0xed6420183a4304fc, 0x25000bdf30046372, 0x30072a530039b520, 0x3e7650010d643033, 0xe40302b734100363, 0x2100fd3130197a42], fw [0x91101009010100, 0xfcb13027750100a7, 0xf310000a2100cd60, 0x202a5a40008f6040, 0x657050317303008, 0xf10403c1f020349e, 0x30008e1030373204, 0xed610025bb4000, 0x4c750008d104026f, 0x101008c101032774, 0x23a312007bf310, 0x12e100008530402b, 0x9105011265203c0e, 0x302e750000a3f13, 0x4a920302fa61001, 0x4710204dc100011a, 0x654008b10101bd63, 0xbdf10008f1000, 0x6710002e8313014, 0x4103008a1020300e, 0x42007ca52006e321, 0x78a12014210201, 0x41105034310100f6, 0x6430246240011862, 0x30025e4001782520, 0xa47120075a31034, 0x104008130500881, 0x1030f61402b0a40], fw [0x99101009810104, 0xb6b31042f5000344, 0x10000971030135f1, 0xf7a5101591050, 0x446b30050ba0300a, 0xd401015810300b8f, 0x21013fb40012d260, 0x157101018b25401, 0xd9203022a63002c6, 0x104037cf40026140, 0x2001271401531010, 0x1521010124653023, 0xbf2303512500057b, 0x3001a3a4300bff02, 0x11a62400fcb4201, 0xc1e4001dd62400a7, 0x50200ff632024b60, 0x3014e105000b7150, 0x31670400adf32014, 0xc63201f7705014c1, 0x5002840001ddb40, 0x1186530012b5205, 0x2b7400094101034d, 0x104011f62300f020, 0x6031cf3000881000, 0xfc6340092101000, 0x1621016e23200ee2, 0x60056f4200fb632], fw [0x15371400a371200, 0x8cf3101c1501013d, 0x21000ffa52035c26, 0x13765303bfb500, 0x15b4001bda42004, 0xd720046d23101ada, 0x3200bf503010bb20, 0x3a40006df4201, 0x8310001d535100ba, 0x6040204e2404d810, 0x12365401601010, 0x13e61300bd503015, 0xe105027263000c46, 0x2503eb6040021b50, 0x435a40012161303, 0x6ea0200deb4002e2, 0xe10047220601e661, 0x10b6120345a300, 0x2b3430120641004, 0xa73000e7b3001b2a, 0x420269723052bb40, 0x10bb31008e65200, 0x8cf3002c1314002c, 0x703011f6530284e2, 0x10251a5000e12400, 0xbc3210319610004, 0xeb50009b10101296, 0x310267723009a103], fw [0x1376430435a3001, 0xa426300a410300a4, 0x61200a3103028e26, 0x2036e1010270a020, 0x1bc65203bfb30001, 0x2a3202bfa3001126, 0x42033ee41013e654, 0xc132102e2f2100, 0x99f20016d10500a0, 0x104009b653008d60, 0x4046230303522600, 0x2ef65000d1224000, 0xb620008c62000986, 0x2301ec1000102a40, 0x18f1000183b2101, 0x4661003e3605013d, 0x6540212721027560, 0x50160b30009e3040, 0x72b410066b5002c, 0x1304028450101002, 0x602882240091f21, 0x3f63400204f3003, 0x69105015a212006a, 0xb300240b31046362, 0x304d8a50031f6100, 0x129641010d603028, 0x726103e310000217, 0x1304366250071a21], fw [0x931300b110403, 0x5e2600200100018b, 0x303020462101d5a3, 0x201bda12014c2100, 0x30713032171400a, 0xe101029675300ad1, 0x202da10204dca50, 0x167250008ce3001, 0x8f7050000602003d, 0x30400ab10204e5a5, 0x27a30013d6340, 0x1c1503008bb40010, 0x6100023270401741, 0x500b11000129650, 0x20da50038760302, 0x8510302774030118, 0x643014465101b321, 0x2017310503aca400, 0xa810302fae42009, 0x9f21019125202f36, 0x5100a7101009da51, 0x1c1f430003a3203, 0xc1e400116613007b, 0xf23015e340014065, 0x300d620300a0a020, 0x2862104e5100034, 0xa15013f642053d6, 0x30340215006f101], fw [0x327b41023c71500, 0x5cf320288a040123, 0xb520121643015365, 0x40091e4002e51050, 0xb530503b023200b, 0xf102038370501d5a, 0x310113f420269603, 0x519a40008cf4201, 0x612310141b400120, 0x631008530300c310, 0x20025a2003906150, 0x1c0a10009d704014, 0x464100bd1020413b, 0x4000bb1020136203, 0x2f1f2102d634001, 0x1f643004fb2100ba, 0x1040142653014164, 0x3048622100e12600, 0x361300fcb0200b, 0x910102ba60302463, 0x400204e4100b8101, 0x14064300b710102, 0x38b02020e7200288, 0x703016db400021a2, 0x16f2200300e410, 0xc372000b6103006, 0xb24000b434000b16, 0x4024323502dd103], fw [0xa360302a725204, 0xaf2530457303018f, 0x70300c8101018310, 0x2012c63102044040, 0x2621050da30003, 0x830300a7f21014e6, 0x1400c4a2501b9224, 0x34c350021324002, 0x61f4201f93520302, 0x630014c6340338a5, 0x1023870301215000, 0x23be43033b610000, 0x654012962101121, 0x1000460301c1f31, 0xc7101003cb0200, 0x1a33200c561002e7, 0x1030002a430261f4, 0x32460401256430, 0xed6120262320004, 0xdb01017f10401192, 0x4038eb50023f400, 0x38861000c410100, 0x99e2001a3b52025c, 0x25101596410084b4, 0xc310100c21010, 0x3173400157634013, 0xdb02012464303406, 0x140123624053ea50], fw [0x16d61300dd20303, 0x30206045be10038e, 0x1030195102000e64, 0x30477704013a6120, 0x38ea40052fb5001e, 0xda4301e0f4200c36, 0x40008aa5000c2650, 0x124a23003cb0100, 0xb6602047e604018f, 0x10201adb5000bba3, 0x10091e4302f11030, 0x86510204e30036, 0x12360341a50005eb, 0x2000cb3500349e40, 0x1d9a53008825000, 0xc6221018c10501ca, 0xa3001596310026a5, 0x2035e23601aab500, 0x15861400ca10202e, 0xf1040157624018c2, 0x30025c6410120502, 0x132332000565402, 0x9a10102cc7200047, 0x34001e8a31038026, 0x15a4001536340, 0x1306120152652000, 0x465402e324101c8a, 0x4000b1a5101a8b51], 0x153312]
def PTl7 : List ℕ := [fw [0x1be420001e1400, 0x15e420027b04001e, 0xb500008400000d61, 0x30014e1400207230, 0x75030000e32001, 0x9e03001a60400074, 0x20e400022b30, 0xd623001ae1300, 0x2e100006e420015, 0xe54000bf04000b61, 0x3000b250000bb410, 0x25100001c102001, 0x4e510001a030002f, 0x5200020000002f42, 0x18e520017e5100, 0x1f2300010000001, 0xf530013404000cb0, 0x4001b103001b4000, 0x18f400001603000, 0x6e20000250500026, 0x410019e520000f50, 0x1502000000000, 0xf400021f100001, 0x6510024f050013e4, 0x2000fb400015e430, 0xc6130016402001, 0xf721001a1050003f, 0x430005f32001cf40], fw [0x191050007f4300, 0xa101000b6040010, 0x25000106500010a2, 0x10013b500025e030, 0x206250001604000, 0xf610001ae2300181, 0x4001cf30000f712, 0x171040002e1200, 0x30000003f410001, 0xe130014a50001e40, 0x2f40001de420, 0x14a400001704000, 0x25040008f1200015, 0x50012f04000aa50, 0x1703000340000, 0x8a5100036430007, 0xf310000e300016e4, 0x2001be530015a310, 0x3a100019e02002, 0xf400000504000ae, 0x400002b20000df04, 0x3e100006f3200, 0x81020001100001f, 0x6250007101001ae2, 0x4001de31001ef300, 0x18e510015404001, 0x7e530014f40001ce, 0x3100145000002e13], fw [0x1d730000b70400, 0x1d1030012e030012, 0x6030025b500006f4, 0x100002200006f310, 0x3504000ae53001, 0x85010017503001ee, 0x510004e320008f43, 0x14e50000065000, 0x1c103000af420022, 0xa40000df500014e4, 0x1b1040021a100, 0xba510007f42000, 0x65040006632000a5, 0x1f4000026705, 0xc3040009e4200, 0x9f310013f500005, 0xf410016404000023, 0x5f310014b510, 0xae30001ae03001, 0xde41000a4000004f, 0x4100002400010621, 0x3e32000550400, 0x16e43000e612001c, 0xe410022b40001ee5, 0x30017603001be520, 0x3f200008e53000, 0x8a4000045040008f, 0x410007e520002f10], fw [0x22730000be5000, 0x85050008643000a, 0xa400013e40000750, 0x500076420006e210, 0x27100000cf51001, 0xa404001d50100065, 0x3000bf240018f52, 0x204000017f5100, 0x7640001ce10001f, 0x105001c501000e50, 0x14b300021e100, 0x1b5020005400001, 0x3a40001ce2000194, 0x30027f030005503, 0x1a5030004e3100, 0xaf43000ee030002, 0xa400008a50001461, 0x2000c40000136130, 0x13b21000be54001, 0x8f20000f710001fe, 0x2300174010027e50, 0x1ae05000b40000, 0x15b400009f320019, 0x5020022b500012a2, 0x1001e10000026520, 0x20f500018100000, 0x162300136230003e, 0x310026e050009710], fw [0xaa30001df4200, 0x176500026500000a, 0xf510000b20000af4, 0x10018e540008b510, 0x17e540005221002, 0x5f40001f5030014f, 0x30001e4030015b30, 0x1bf530004a3000, 0x7f4000056410019, 0xe530022610002570, 0x30008e310024e040, 0xa505000a643000, 0x5f400024a050007e, 0x2300012050004641, 0x3f40001210100, 0x90000010101000d, 0x4000001a04001af2, 0x40003e400018e420, 0xb6210017e41000, 0x9504000963200201, 0x50008e100007e03, 0x1e5010015f4000, 0x1d4020008f520008, 0x8f42001ee4, 0x1705001b4030, 0x15a510007f51001, 0x2030010a030000b, 0x300007f410019f03], fw [0x223200022f2000, 0x15101000ff200008, 0xf10001fe400000e2, 0xf3200095030, 0x194050013e03000, 0x6e30001de3200135, 0x161000006e40, 0x1ae210019e5400, 0x8a410020501001e, 0xf53000cf23001be4, 0x3000c000000cf530, 0x8e32000ae32001, 0x8404000bf53000b0, 0xbf230013a51, 0x174040009e2000, 0x7e210008504001f, 0xf10000c502000a10, 0xc6510027b500, 0x2e300007504002, 0x4f030017a50001ea, 0x50000b5050006641, 0x18e43000b62400, 0x17e4200176400019, 0xe05001ae14001360, 0x30009e21000ef400, 0x131000026f04001, 0xf703001af030021f, 0x400004e200006f40], fw [0x403000df0300, 0x8652000ba21000c, 0xe130002f54000765, 0x1000de14000be430, 0x20f230001f25001, 0xfe51000c50500214, 0x2001d403001ee52, 0xb502000e71300, 0x1c4030000f540014, 0xa30001de10001b40, 0x40002a410015e300, 0xba500024605000, 0x2405001ce3200014, 0x2001be400002a50, 0x227100006f2000, 0xae31001ee23000d, 0xf53000d000000df2, 0x3001a40100215010, 0x405001df40000, 0x8f300015f3000156, 0x40000a504001a100, 0x1de43000fb2000, 0xce14001cf100002, 0xe3200204030002f1, 0x3001ff210001e430, 0xd505000be41000, 0x1f14001ce43000d6, 0x21001ae15001be54], fw [0x10f510020e2500, 0x3000000b400010, 0x400000fe10002240, 0x20002e42001fb500, 0x1fa500017e03000, 0x1e53001f4050014e, 0x30000d500000ff12, 0x3500000ff5200, 0x5e40000ef42000e, 0x106240000e4, 0xa651001fe540, 0x7650000bf50000, 0xde13000f400000e5, 0x4000c6240007240, 0x20e530009e1000, 0xfa20000d502001c, 0xa100003e210021f4, 0x200137210003f320, 0x224000022750000, 0x2b30000210100161, 0x10012e050012605, 0x1101000fe2000, 0x17f500004f30001e, 0xf200002103001fe2, 0x5000110400025000, 0x14010000103001, 0xae04000de04001ee, 0x2400097300000102], fw [0xeb03000640400, 0x1ce300012a040012, 0x204000f505000d65, 0x300146140022e500, 0x5f430000e50000, 0x3e300013f40000d6, 0x400185000022a30, 0x1a6130017f4000, 0x3103000bf030006, 0x40000176130007b4, 0x10f040022f520, 0x14a510003102001, 0x2e4300204050011e, 0x210010e430005404, 0x3403002340000, 0x2e53000fb300001, 0xe240004404002670, 0x3001ef50000fe430, 0x20e54000ee13001, 0x3b40001df10000c6, 0x23000ff300000e52, 0x5e21000b65300, 0x76030015723000f, 0x715000af40001461, 0x30002a100004e210, 0x16e400004f32000, 0x12030010a500010e, 0x5000124000000b50], fw [0x4e42002240400, 0x8e120023e540008, 0xf310007e310007f2, 0x30022e4300102040, 0x10a04000bb50000, 0x5e310027e0300172, 0x300245000008b30, 0x6102001fb4000, 0x13e230023e400024, 0x4000004400000274, 0x21a3000021040, 0x22e54000f613000, 0x6402000110500135, 0x400051000007f03, 0x2b100024e0300, 0x104000a640000d, 0x100000ff100006f4, 0x3000ce50000b5000, 0x51020022e42001, 0x4e1000041030012e, 0x410004f200000a30, 0x10e41002730400, 0x3e410021f300002, 0xb400004102001250, 0x5001150300105020, 0x2e520023f50000, 0x44030001e2300134, 0xfe42000ee12], fw [0x41000018e3000, 0x740200254000000, 0x402000fb50001365, 0x30005e410022f300, 0xce03000ab40001, 0xf03000be0300031, 0x40018a40000fa50, 0x8f500004e4100, 0xff500021e40000a, 0xe2100094040018a5, 0xaf3200055000, 0x8f540021e30002, 0x4e250018a52001af, 0x500025020007f54, 0x1503000fe5000, 0x14f1000234040022, 0xa200006f30000cf5, 0x50000181010, 0x9f21001e500001, 0x2621000025000106, 0x510023e430008405, 0x1e05001540000, 0x15b500024e51001d, 0xe300007405000af3, 0x5e420014e420, 0xf6120006e31000, 0xe6420018b50001ce, 0x4000223400014400], fw [0x7e530026e1500, 0x1204001e1010014, 0xb20000e100000cf2, 0x5000de4300061030, 0xdf14000bf52000, 0x3501000a1030025f, 0x2000097200002f53, 0x87120001f2400, 0x26400000a4030027, 0x7030008e42002010, 0x25e240006a210, 0x7e410015651000, 0xcf200027f0400091, 0x20000f52000b405, 0xef020015f5000, 0x1465200051030009, 0x101000b100000ca5, 0x9402000af540, 0x171000006e41002, 0x5e520018b30000ce, 0x43000cf14000ee40, 0xbe13002440500, 0xbf4100081030002, 0x40300027120009f4, 0x3000140400081010, 0x72500017e50000, 0xcf040008403000a4, 0x50024e540007103], fw [0xb603001220300, 0x5402001ff030006, 0x5010007703000f71, 0x3000d1040000e430, 0x7500000ce53002, 0x2e400021f20000d4, 0x100044020024f04, 0xbe23000ae5200, 0x2f500002e540008, 0xe52001eb400001e2, 0x500284000002a300, 0x7e51001ee50000, 0xcb500000e540027f, 0x200017a40000df52, 0x55010009e4100, 0x1a50000052410025, 0x500000de50000450, 0x10003e200002e430, 0x2a510027400000, 0x5e300001e540001a, 0x21000ae410008f40, 0xb104000340200, 0x22f40000c104000d, 0xa210004e30000cf1, 0x26f100008b410, 0xd4050000e42000, 0xb4040008e510020b, 0x30000af50000a240], fw [0xff15001a61500, 0x2400001da100001, 0x5010020e500025b4, 0x140000091030, 0x124020001602001, 0x4050020b400001e, 0x300005030005f42, 0xf53002670400, 0x3e42000a650001a, 0xa21000f500000e40, 0x4000de230004f420, 0x9f100026100000, 0xae510000400000c5, 0x12e310000a20, 0x10e310012f4300, 0x11f210010f430007, 0xe50000ce24000810, 0x40002404000be510, 0x71040001405000, 0xfe32000ee32000ff, 0x43000ef130022f50, 0xc704002010100, 0x16e200002e200002, 0xe41001de40000610, 0x4040014f200, 0x1e51001f100000, 0x7a210001621000c6, 0x30002b410012a03], fw [0xfa400025f5000, 0x2f2000026100018, 0xa420005e43000de5, 0x30015e310015f230, 0x13f540008610000, 0x15000007a030016f, 0x20000c105000fe40, 0x12104001110200, 0x10104001eb30001e, 0xa520014e32000b10, 0x20014f4300034040, 0x121030011101001, 0x1030008e2000085, 0x200124040001601, 0x10404000f10400, 0x224100075010024, 0x6040003e43000f10, 0x300242050005e320, 0xe1030013405000, 0xf4040015e50000ef, 0x100008e300008b50, 0x1e623001650000, 0x12f250011f430010, 0xf520018b520017b5, 0x1000a104001df200, 0xce23000de54000, 0xf615000da500013e, 0x13000be530013f21], fw [0x16530013e4300, 0x1410300006300012, 0xe230008f510011e4, 0x10010e530005a210, 0x21e200014404001, 0x4a20001ff500016e, 0x30000cf03001fe50, 0x7f530025e4000, 0x6e3200006400018, 0xb40000fe13000ee4, 0x30012e0400126040, 0x15f540009401001, 0x7a030020b50000d1, 0x20001e040005403, 0x14f51000a50100, 0x6e430012a050012, 0x2050002613000210, 0x50012e510000a400, 0x10e210001102001, 0x5a420008a310001f, 0x40013f200015405, 0x85000026f0500, 0xfe520001f03001e, 0x62400001050012f0, 0x3000ab5000106030, 0x10e030007403000, 0x3f30001440500094, 0x223300009740], fw [0x7e400008f2000, 0x14e5300275000014, 0xe20000f105000ce0, 0x40008e540009e310, 0x1a6230022b20000, 0x7e54000a63000071, 0x106040010e04, 0xa2500018e4000, 0xd5030015e41001c, 0xf200018e50000af5, 0x20009e400027e040, 0x26320012e21000, 0xa500010e510008e, 0x410016f30001fb21, 0x14e12000164300, 0xc4040007e430002, 0x710000b4010013e5, 0x100227200004f400, 0xfe120008710000, 0xee420015100001af, 0x400006200009f41, 0x16e210016f3200, 0x261200016130008, 0xb400018f50001df3, 0x15103000c5030, 0x141040006403000, 0x2642000c1000015f, 0x20000b503000a402], fw [0xbe520016f4000, 0x15a400002503000c, 0x703000f502000e50, 0x20001504001a6050, 0xae430026e03000, 0x2f120008a300001f, 0x50024e050001f13, 0x16050016e4100, 0x4631000ee020009, 0x4030000502000ce5, 0x4000df5400036210, 0x15e510000f30000, 0xbe210009e320014e, 0x520013104001ff40, 0xae54001550000, 0x840400074040016, 0x10300036310009e4, 0x300161020008e430, 0x146100016403000, 0xae420007a5000175, 0x7e420003641, 0x14b500018f3000, 0x2340000cf240002, 0xe400012105000d40, 0x4001110300101020, 0x101000015e53001, 0x500001a6030025f, 0x30013e53000bf51], fw [0x35020001e2100, 0x2f430013f100003, 0xf310001f54000de2, 0x1000ff13000c6040, 0xef430024603000, 0xe530007f5000164, 0x65000000f42, 0x22e300017f0300, 0x5f30000de52000f, 0xa3000135030002f3, 0x2001fe03000c4050, 0x1f430012403001, 0x4710000810000104, 0x30005a410009f20, 0xb402000de0300, 0xfe30000ce510000, 0xf20000f403000450, 0xe403000aa210, 0x5621000be24000, 0x1a0500072030017e, 0x400002102000de24, 0x1103001f62300, 0x22e1000151040027, 0xf5000046210014f5, 0x1ee3000141010, 0x8a200012501000, 0x1000010501000ce, 0x250022350000a404], fw [0x6f21001ef4000, 0x19f050013f03000f, 0xe150026615000410, 0x1000d6030009f300, 0x2e500018f54001, 0x7f540012e530011e, 0x310010e230005502, 0x3f21001940000, 0x25e500002f410015, 0x4030012f050010b5, 0x10f5000076210, 0x1f510027704001, 0x3f510004502000fe, 0x530014403000ae50, 0x25624001de2000, 0x22f1000137030004, 0xf310017a420000f4, 0x3000ef030013e500, 0x31010018405000, 0x8e400022a5000174, 0x50016104000a230, 0x25a52001550100, 0x241000020e300015, 0x251000d402001840, 0x12f230017e130, 0x11f410010f53001, 0x45020017400000b6, 0x500002e510015e40], fw [0xff400003f1000, 0x9f40001a4050018, 0xe41000b6230017e4, 0x30008e500014b400, 0x2f300012405001, 0x3e54000b60200104, 0x20005e200022e20, 0x4e400020f3000, 0x1910400061010002, 0xa20001a6210026f0, 0x3000f4050012e540, 0x125000011e32001, 0xe24001210000172, 0x400016501001a400, 0x191030009e3000, 0x5f21000be040019, 0x404000fe540005f2, 0x15f53000e4000, 0x56300007a40001, 0x3e410004f21000c1, 0x200181030002713, 0x22740001725000, 0x8b200014f530003, 0xf420002b500012e2, 0x500086120011e430, 0x10e520008b31000, 0x5101002050000184, 0x30026e040017402], fw [0x1f5000000505001, 0x4e130000643000a6, 0x21001a1040004e43]]
def PTl8 : List ℕ := [fw [0x4030000e320, 0xe430000e31000, 0xf41000040100005, 0x1030000e40, 0xe410000e3000, 0x10200001010000, 0x4020000f43000040, 0x40000e100000f210, 0x6400000e20000, 0x5030000e210000f, 0x4000000000000f30, 0x504000063200, 0xf320000e420000, 0xf310000f10000010, 0x5010000f200, 0x6100000620000, 0x630000010400005, 0x20000f420000400]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 175 (Sgen 175 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem z_2 : span (Z 2) 0 0 = true := rfl
theorem h_3_0_11 : span (Z 3) 11 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 11 0 = true := h_3_0_11
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
theorem h_4_276_12 : span (Z 4) 12 276 = true := by decide +kernel
theorem h_4_288_12 : span (Z 4) 12 288 = true := by decide +kernel
theorem h_4_300_12 : span (Z 4) 12 300 = true := by decide +kernel
theorem h_4_312_12 : span (Z 4) 12 312 = true := by decide +kernel
theorem h_4_324_12 : span (Z 4) 12 324 = true := by decide +kernel
theorem h_4_336_12 : span (Z 4) 12 336 = true := by decide +kernel
theorem h_4_348_12 : span (Z 4) 12 348 = true := by decide +kernel
theorem h_4_360_12 : span (Z 4) 12 360 = true := by decide +kernel
theorem h_4_372_12 : span (Z 4) 12 372 = true := by decide +kernel
theorem h_4_384_12 : span (Z 4) 12 384 = true := by decide +kernel
theorem h_4_396_12 : span (Z 4) 12 396 = true := by decide +kernel
theorem h_4_408_12 : span (Z 4) 12 408 = true := by decide +kernel
theorem h_4_420_12 : span (Z 4) 12 420 = true := by decide +kernel
theorem h_4_432_12 : span (Z 4) 12 432 = true := by decide +kernel
theorem h_4_444_12 : span (Z 4) 12 444 = true := by decide +kernel
theorem h_4_456_12 : span (Z 4) 12 456 = true := by decide +kernel
theorem h_4_468_12 : span (Z 4) 12 468 = true := by decide +kernel
theorem h_4_480_12 : span (Z 4) 12 480 = true := by decide +kernel
theorem h_4_492_12 : span (Z 4) 12 492 = true := by decide +kernel
theorem h_4_504_12 : span (Z 4) 12 504 = true := by decide +kernel
theorem h_4_516_12 : span (Z 4) 12 516 = true := by decide +kernel
theorem h_4_528_12 : span (Z 4) 12 528 = true := by decide +kernel
theorem h_4_540_12 : span (Z 4) 12 540 = true := by decide +kernel
theorem h_4_552_12 : span (Z 4) 12 552 = true := by decide +kernel
theorem h_4_564_12 : span (Z 4) 12 564 = true := by decide +kernel
theorem h_4_576_12 : span (Z 4) 12 576 = true := by decide +kernel
theorem h_4_588_12 : span (Z 4) 12 588 = true := by decide +kernel
theorem h_4_600_12 : span (Z 4) 12 600 = true := by decide +kernel
theorem h_4_612_12 : span (Z 4) 12 612 = true := by decide +kernel
theorem h_4_624_12 : span (Z 4) 12 624 = true := by decide +kernel
theorem h_4_636_12 : span (Z 4) 12 636 = true := by decide +kernel
theorem h_4_648_12 : span (Z 4) 12 648 = true := by decide +kernel
theorem h_4_660_12 : span (Z 4) 12 660 = true := by decide +kernel
theorem h_4_672_12 : span (Z 4) 12 672 = true := by decide +kernel
theorem h_4_684_12 : span (Z 4) 12 684 = true := by decide +kernel
theorem h_4_696_12 : span (Z 4) 12 696 = true := by decide +kernel
theorem h_4_708_12 : span (Z 4) 12 708 = true := by decide +kernel
theorem h_4_720_12 : span (Z 4) 12 720 = true := by decide +kernel
theorem h_4_732_12 : span (Z 4) 12 732 = true := by decide +kernel
theorem h_4_744_12 : span (Z 4) 12 744 = true := by decide +kernel
theorem h_4_756_12 : span (Z 4) 12 756 = true := by decide +kernel
theorem h_4_768_12 : span (Z 4) 12 768 = true := by decide +kernel
theorem h_4_780_12 : span (Z 4) 12 780 = true := by decide +kernel
theorem h_4_792_12 : span (Z 4) 12 792 = true := by decide +kernel
theorem h_4_804_12 : span (Z 4) 12 804 = true := by decide +kernel
theorem h_4_816_12 : span (Z 4) 12 816 = true := by decide +kernel
theorem h_4_828_12 : span (Z 4) 12 828 = true := by decide +kernel
theorem h_4_840_12 : span (Z 4) 12 840 = true := by decide +kernel
theorem h_4_852_12 : span (Z 4) 12 852 = true := by decide +kernel
theorem h_4_864_12 : span (Z 4) 12 864 = true := by decide +kernel
theorem h_4_876_12 : span (Z 4) 12 876 = true := by decide +kernel
theorem h_4_888_12 : span (Z 4) 12 888 = true := by decide +kernel
theorem h_4_900_12 : span (Z 4) 12 900 = true := by decide +kernel
theorem h_4_912_12 : span (Z 4) 12 912 = true := by decide +kernel
theorem h_4_924_12 : span (Z 4) 12 924 = true := by decide +kernel
theorem h_4_936_12 : span (Z 4) 12 936 = true := by decide +kernel
theorem h_4_948_12 : span (Z 4) 12 948 = true := by decide +kernel
theorem h_4_960_12 : span (Z 4) 12 960 = true := by decide +kernel
theorem h_4_972_12 : span (Z 4) 12 972 = true := by decide +kernel
theorem h_4_984_12 : span (Z 4) 12 984 = true := by decide +kernel
theorem h_4_996_12 : span (Z 4) 12 996 = true := by decide +kernel
theorem h_4_1008_12 : span (Z 4) 12 1008 = true := by decide +kernel
theorem h_4_1020_12 : span (Z 4) 12 1020 = true := by decide +kernel
theorem h_4_1032_12 : span (Z 4) 12 1032 = true := by decide +kernel
theorem h_4_1044_12 : span (Z 4) 12 1044 = true := by decide +kernel
theorem h_4_1056_12 : span (Z 4) 12 1056 = true := by decide +kernel
theorem h_4_1068_12 : span (Z 4) 12 1068 = true := by decide +kernel
theorem h_4_1080_12 : span (Z 4) 12 1080 = true := by decide +kernel
theorem h_4_1092_12 : span (Z 4) 12 1092 = true := by decide +kernel
theorem h_4_1104_12 : span (Z 4) 12 1104 = true := by decide +kernel
theorem h_4_1116_12 : span (Z 4) 12 1116 = true := by decide +kernel
theorem h_4_1128_12 : span (Z 4) 12 1128 = true := by decide +kernel
theorem h_4_1140_12 : span (Z 4) 12 1140 = true := by decide +kernel
theorem h_4_1152_12 : span (Z 4) 12 1152 = true := by decide +kernel
theorem h_4_1164_12 : span (Z 4) 12 1164 = true := by decide +kernel
theorem h_4_1176_12 : span (Z 4) 12 1176 = true := by decide +kernel
theorem h_4_1188_12 : span (Z 4) 12 1188 = true := by decide +kernel
theorem h_4_1200_12 : span (Z 4) 12 1200 = true := by decide +kernel
theorem h_4_1212_12 : span (Z 4) 12 1212 = true := by decide +kernel
theorem h_4_1224_12 : span (Z 4) 12 1224 = true := by decide +kernel
theorem h_4_1236_12 : span (Z 4) 12 1236 = true := by decide +kernel
theorem h_4_1248_12 : span (Z 4) 12 1248 = true := by decide +kernel
theorem h_4_1260_12 : span (Z 4) 12 1260 = true := by decide +kernel
theorem h_4_1272_12 : span (Z 4) 12 1272 = true := by decide +kernel
theorem h_4_1284_12 : span (Z 4) 12 1284 = true := by decide +kernel
theorem h_4_1296_12 : span (Z 4) 12 1296 = true := by decide +kernel
theorem h_4_1308_12 : span (Z 4) 12 1308 = true := by decide +kernel
theorem h_4_1320_12 : span (Z 4) 12 1320 = true := by decide +kernel
theorem h_4_1332_12 : span (Z 4) 12 1332 = true := by decide +kernel
theorem h_4_1344_12 : span (Z 4) 12 1344 = true := by decide +kernel
theorem h_4_1356_12 : span (Z 4) 12 1356 = true := by decide +kernel
theorem h_4_1368_12 : span (Z 4) 12 1368 = true := by decide +kernel
theorem h_4_1380_12 : span (Z 4) 12 1380 = true := by decide +kernel
theorem h_4_1392_12 : span (Z 4) 12 1392 = true := by decide +kernel
theorem h_4_1404_12 : span (Z 4) 12 1404 = true := by decide +kernel
theorem h_4_1416_12 : span (Z 4) 12 1416 = true := by decide +kernel
theorem h_4_1428_12 : span (Z 4) 12 1428 = true := by decide +kernel
theorem h_4_1440_2 : span (Z 4) 2 1440 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_24 : span (Z 4) 24 264 = true := @span_join (Z 4) 12 264 12 h_4_264_12 h_4_276_12
theorem j_4_288_24 : span (Z 4) 24 288 = true := @span_join (Z 4) 12 288 12 h_4_288_12 h_4_300_12
theorem j_4_312_24 : span (Z 4) 24 312 = true := @span_join (Z 4) 12 312 12 h_4_312_12 h_4_324_12
theorem j_4_336_24 : span (Z 4) 24 336 = true := @span_join (Z 4) 12 336 12 h_4_336_12 h_4_348_12
theorem j_4_360_24 : span (Z 4) 24 360 = true := @span_join (Z 4) 12 360 12 h_4_360_12 h_4_372_12
theorem j_4_384_24 : span (Z 4) 24 384 = true := @span_join (Z 4) 12 384 12 h_4_384_12 h_4_396_12
theorem j_4_408_24 : span (Z 4) 24 408 = true := @span_join (Z 4) 12 408 12 h_4_408_12 h_4_420_12
theorem j_4_432_24 : span (Z 4) 24 432 = true := @span_join (Z 4) 12 432 12 h_4_432_12 h_4_444_12
theorem j_4_456_24 : span (Z 4) 24 456 = true := @span_join (Z 4) 12 456 12 h_4_456_12 h_4_468_12
theorem j_4_480_24 : span (Z 4) 24 480 = true := @span_join (Z 4) 12 480 12 h_4_480_12 h_4_492_12
theorem j_4_504_24 : span (Z 4) 24 504 = true := @span_join (Z 4) 12 504 12 h_4_504_12 h_4_516_12
theorem j_4_528_24 : span (Z 4) 24 528 = true := @span_join (Z 4) 12 528 12 h_4_528_12 h_4_540_12
theorem j_4_552_24 : span (Z 4) 24 552 = true := @span_join (Z 4) 12 552 12 h_4_552_12 h_4_564_12
theorem j_4_576_24 : span (Z 4) 24 576 = true := @span_join (Z 4) 12 576 12 h_4_576_12 h_4_588_12
theorem j_4_600_24 : span (Z 4) 24 600 = true := @span_join (Z 4) 12 600 12 h_4_600_12 h_4_612_12
theorem j_4_624_24 : span (Z 4) 24 624 = true := @span_join (Z 4) 12 624 12 h_4_624_12 h_4_636_12
theorem j_4_648_24 : span (Z 4) 24 648 = true := @span_join (Z 4) 12 648 12 h_4_648_12 h_4_660_12
theorem j_4_672_24 : span (Z 4) 24 672 = true := @span_join (Z 4) 12 672 12 h_4_672_12 h_4_684_12
theorem j_4_696_24 : span (Z 4) 24 696 = true := @span_join (Z 4) 12 696 12 h_4_696_12 h_4_708_12
theorem j_4_720_24 : span (Z 4) 24 720 = true := @span_join (Z 4) 12 720 12 h_4_720_12 h_4_732_12
theorem j_4_744_24 : span (Z 4) 24 744 = true := @span_join (Z 4) 12 744 12 h_4_744_12 h_4_756_12
theorem j_4_768_24 : span (Z 4) 24 768 = true := @span_join (Z 4) 12 768 12 h_4_768_12 h_4_780_12
theorem j_4_792_24 : span (Z 4) 24 792 = true := @span_join (Z 4) 12 792 12 h_4_792_12 h_4_804_12
theorem j_4_816_24 : span (Z 4) 24 816 = true := @span_join (Z 4) 12 816 12 h_4_816_12 h_4_828_12
theorem j_4_840_24 : span (Z 4) 24 840 = true := @span_join (Z 4) 12 840 12 h_4_840_12 h_4_852_12
theorem j_4_864_24 : span (Z 4) 24 864 = true := @span_join (Z 4) 12 864 12 h_4_864_12 h_4_876_12
theorem j_4_888_24 : span (Z 4) 24 888 = true := @span_join (Z 4) 12 888 12 h_4_888_12 h_4_900_12
theorem j_4_912_24 : span (Z 4) 24 912 = true := @span_join (Z 4) 12 912 12 h_4_912_12 h_4_924_12
theorem j_4_936_24 : span (Z 4) 24 936 = true := @span_join (Z 4) 12 936 12 h_4_936_12 h_4_948_12
theorem j_4_960_24 : span (Z 4) 24 960 = true := @span_join (Z 4) 12 960 12 h_4_960_12 h_4_972_12
theorem j_4_984_24 : span (Z 4) 24 984 = true := @span_join (Z 4) 12 984 12 h_4_984_12 h_4_996_12
theorem j_4_1008_24 : span (Z 4) 24 1008 = true := @span_join (Z 4) 12 1008 12 h_4_1008_12 h_4_1020_12
theorem j_4_1032_24 : span (Z 4) 24 1032 = true := @span_join (Z 4) 12 1032 12 h_4_1032_12 h_4_1044_12
theorem j_4_1056_24 : span (Z 4) 24 1056 = true := @span_join (Z 4) 12 1056 12 h_4_1056_12 h_4_1068_12
theorem j_4_1080_24 : span (Z 4) 24 1080 = true := @span_join (Z 4) 12 1080 12 h_4_1080_12 h_4_1092_12
theorem j_4_1104_24 : span (Z 4) 24 1104 = true := @span_join (Z 4) 12 1104 12 h_4_1104_12 h_4_1116_12
theorem j_4_1128_24 : span (Z 4) 24 1128 = true := @span_join (Z 4) 12 1128 12 h_4_1128_12 h_4_1140_12
theorem j_4_1152_24 : span (Z 4) 24 1152 = true := @span_join (Z 4) 12 1152 12 h_4_1152_12 h_4_1164_12
theorem j_4_1176_24 : span (Z 4) 24 1176 = true := @span_join (Z 4) 12 1176 12 h_4_1176_12 h_4_1188_12
theorem j_4_1200_24 : span (Z 4) 24 1200 = true := @span_join (Z 4) 12 1200 12 h_4_1200_12 h_4_1212_12
theorem j_4_1224_24 : span (Z 4) 24 1224 = true := @span_join (Z 4) 12 1224 12 h_4_1224_12 h_4_1236_12
theorem j_4_1248_24 : span (Z 4) 24 1248 = true := @span_join (Z 4) 12 1248 12 h_4_1248_12 h_4_1260_12
theorem j_4_1272_24 : span (Z 4) 24 1272 = true := @span_join (Z 4) 12 1272 12 h_4_1272_12 h_4_1284_12
theorem j_4_1296_24 : span (Z 4) 24 1296 = true := @span_join (Z 4) 12 1296 12 h_4_1296_12 h_4_1308_12
theorem j_4_1320_24 : span (Z 4) 24 1320 = true := @span_join (Z 4) 12 1320 12 h_4_1320_12 h_4_1332_12
theorem j_4_1344_24 : span (Z 4) 24 1344 = true := @span_join (Z 4) 12 1344 12 h_4_1344_12 h_4_1356_12
theorem j_4_1368_24 : span (Z 4) 24 1368 = true := @span_join (Z 4) 12 1368 12 h_4_1368_12 h_4_1380_12
theorem j_4_1392_24 : span (Z 4) 24 1392 = true := @span_join (Z 4) 12 1392 12 h_4_1392_12 h_4_1404_12
theorem j_4_1416_24 : span (Z 4) 24 1416 = true := @span_join (Z 4) 12 1416 12 h_4_1416_12 h_4_1428_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_48 : span (Z 4) 48 336 = true := @span_join (Z 4) 24 336 24 j_4_336_24 j_4_360_24
theorem j_4_384_48 : span (Z 4) 48 384 = true := @span_join (Z 4) 24 384 24 j_4_384_24 j_4_408_24
theorem j_4_432_48 : span (Z 4) 48 432 = true := @span_join (Z 4) 24 432 24 j_4_432_24 j_4_456_24
theorem j_4_480_48 : span (Z 4) 48 480 = true := @span_join (Z 4) 24 480 24 j_4_480_24 j_4_504_24
theorem j_4_528_48 : span (Z 4) 48 528 = true := @span_join (Z 4) 24 528 24 j_4_528_24 j_4_552_24
theorem j_4_576_48 : span (Z 4) 48 576 = true := @span_join (Z 4) 24 576 24 j_4_576_24 j_4_600_24
theorem j_4_624_48 : span (Z 4) 48 624 = true := @span_join (Z 4) 24 624 24 j_4_624_24 j_4_648_24
theorem j_4_672_48 : span (Z 4) 48 672 = true := @span_join (Z 4) 24 672 24 j_4_672_24 j_4_696_24
theorem j_4_720_48 : span (Z 4) 48 720 = true := @span_join (Z 4) 24 720 24 j_4_720_24 j_4_744_24
theorem j_4_768_48 : span (Z 4) 48 768 = true := @span_join (Z 4) 24 768 24 j_4_768_24 j_4_792_24
theorem j_4_816_48 : span (Z 4) 48 816 = true := @span_join (Z 4) 24 816 24 j_4_816_24 j_4_840_24
theorem j_4_864_48 : span (Z 4) 48 864 = true := @span_join (Z 4) 24 864 24 j_4_864_24 j_4_888_24
theorem j_4_912_48 : span (Z 4) 48 912 = true := @span_join (Z 4) 24 912 24 j_4_912_24 j_4_936_24
theorem j_4_960_48 : span (Z 4) 48 960 = true := @span_join (Z 4) 24 960 24 j_4_960_24 j_4_984_24
theorem j_4_1008_48 : span (Z 4) 48 1008 = true := @span_join (Z 4) 24 1008 24 j_4_1008_24 j_4_1032_24
theorem j_4_1056_48 : span (Z 4) 48 1056 = true := @span_join (Z 4) 24 1056 24 j_4_1056_24 j_4_1080_24
theorem j_4_1104_48 : span (Z 4) 48 1104 = true := @span_join (Z 4) 24 1104 24 j_4_1104_24 j_4_1128_24
theorem j_4_1152_48 : span (Z 4) 48 1152 = true := @span_join (Z 4) 24 1152 24 j_4_1152_24 j_4_1176_24
theorem j_4_1200_48 : span (Z 4) 48 1200 = true := @span_join (Z 4) 24 1200 24 j_4_1200_24 j_4_1224_24
theorem j_4_1248_48 : span (Z 4) 48 1248 = true := @span_join (Z 4) 24 1248 24 j_4_1248_24 j_4_1272_24
theorem j_4_1296_48 : span (Z 4) 48 1296 = true := @span_join (Z 4) 24 1296 24 j_4_1296_24 j_4_1320_24
theorem j_4_1344_48 : span (Z 4) 48 1344 = true := @span_join (Z 4) 24 1344 24 j_4_1344_24 j_4_1368_24
theorem j_4_1392_48 : span (Z 4) 48 1392 = true := @span_join (Z 4) 24 1392 24 j_4_1392_24 j_4_1416_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_384_96 : span (Z 4) 96 384 = true := @span_join (Z 4) 48 384 48 j_4_384_48 j_4_432_48
theorem j_4_480_96 : span (Z 4) 96 480 = true := @span_join (Z 4) 48 480 48 j_4_480_48 j_4_528_48
theorem j_4_576_96 : span (Z 4) 96 576 = true := @span_join (Z 4) 48 576 48 j_4_576_48 j_4_624_48
theorem j_4_672_96 : span (Z 4) 96 672 = true := @span_join (Z 4) 48 672 48 j_4_672_48 j_4_720_48
theorem j_4_768_96 : span (Z 4) 96 768 = true := @span_join (Z 4) 48 768 48 j_4_768_48 j_4_816_48
theorem j_4_864_96 : span (Z 4) 96 864 = true := @span_join (Z 4) 48 864 48 j_4_864_48 j_4_912_48
theorem j_4_960_96 : span (Z 4) 96 960 = true := @span_join (Z 4) 48 960 48 j_4_960_48 j_4_1008_48
theorem j_4_1056_96 : span (Z 4) 96 1056 = true := @span_join (Z 4) 48 1056 48 j_4_1056_48 j_4_1104_48
theorem j_4_1152_96 : span (Z 4) 96 1152 = true := @span_join (Z 4) 48 1152 48 j_4_1152_48 j_4_1200_48
theorem j_4_1248_96 : span (Z 4) 96 1248 = true := @span_join (Z 4) 48 1248 48 j_4_1248_48 j_4_1296_48
theorem j_4_1344_96 : span (Z 4) 96 1344 = true := @span_join (Z 4) 48 1344 48 j_4_1344_48 j_4_1392_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_384_192 : span (Z 4) 192 384 = true := @span_join (Z 4) 96 384 96 j_4_384_96 j_4_480_96
theorem j_4_576_192 : span (Z 4) 192 576 = true := @span_join (Z 4) 96 576 96 j_4_576_96 j_4_672_96
theorem j_4_768_192 : span (Z 4) 192 768 = true := @span_join (Z 4) 96 768 96 j_4_768_96 j_4_864_96
theorem j_4_960_192 : span (Z 4) 192 960 = true := @span_join (Z 4) 96 960 96 j_4_960_96 j_4_1056_96
theorem j_4_1152_192 : span (Z 4) 192 1152 = true := @span_join (Z 4) 96 1152 96 j_4_1152_96 j_4_1248_96
theorem j_4_1344_98 : span (Z 4) 98 1344 = true := @span_join (Z 4) 96 1344 2 j_4_1344_96 h_4_1440_2
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_384_384 : span (Z 4) 384 384 = true := @span_join (Z 4) 192 384 192 j_4_384_192 j_4_576_192
theorem j_4_768_384 : span (Z 4) 384 768 = true := @span_join (Z 4) 192 768 192 j_4_768_192 j_4_960_192
theorem j_4_1152_290 : span (Z 4) 290 1152 = true := @span_join (Z 4) 192 1152 98 j_4_1152_192 j_4_1344_98
theorem j_4_0_768 : span (Z 4) 768 0 = true := @span_join (Z 4) 384 0 384 j_4_0_384 j_4_384_384
theorem j_4_768_674 : span (Z 4) 674 768 = true := @span_join (Z 4) 384 768 290 j_4_768_384 j_4_1152_290
theorem j_4_0_1442 : span (Z 4) 1442 0 = true := @span_join (Z 4) 768 0 674 j_4_0_768 j_4_768_674
theorem z_4 : span (Z 4) 1442 0 = true := j_4_0_1442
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
theorem h_5_2244_12 : span (Z 5) 12 2244 = true := by decide +kernel
theorem h_5_2256_12 : span (Z 5) 12 2256 = true := by decide +kernel
theorem h_5_2268_12 : span (Z 5) 12 2268 = true := by decide +kernel
theorem h_5_2280_12 : span (Z 5) 12 2280 = true := by decide +kernel
theorem h_5_2292_12 : span (Z 5) 12 2292 = true := by decide +kernel
theorem h_5_2304_12 : span (Z 5) 12 2304 = true := by decide +kernel
theorem h_5_2316_12 : span (Z 5) 12 2316 = true := by decide +kernel
theorem h_5_2328_12 : span (Z 5) 12 2328 = true := by decide +kernel
theorem h_5_2340_12 : span (Z 5) 12 2340 = true := by decide +kernel
theorem h_5_2352_12 : span (Z 5) 12 2352 = true := by decide +kernel
theorem h_5_2364_12 : span (Z 5) 12 2364 = true := by decide +kernel
theorem h_5_2376_12 : span (Z 5) 12 2376 = true := by decide +kernel
theorem h_5_2388_12 : span (Z 5) 12 2388 = true := by decide +kernel
theorem h_5_2400_12 : span (Z 5) 12 2400 = true := by decide +kernel
theorem h_5_2412_12 : span (Z 5) 12 2412 = true := by decide +kernel
theorem h_5_2424_12 : span (Z 5) 12 2424 = true := by decide +kernel
theorem h_5_2436_12 : span (Z 5) 12 2436 = true := by decide +kernel
theorem h_5_2448_12 : span (Z 5) 12 2448 = true := by decide +kernel
theorem h_5_2460_12 : span (Z 5) 12 2460 = true := by decide +kernel
theorem h_5_2472_12 : span (Z 5) 12 2472 = true := by decide +kernel
theorem h_5_2484_12 : span (Z 5) 12 2484 = true := by decide +kernel
theorem h_5_2496_12 : span (Z 5) 12 2496 = true := by decide +kernel
theorem h_5_2508_12 : span (Z 5) 12 2508 = true := by decide +kernel
theorem h_5_2520_12 : span (Z 5) 12 2520 = true := by decide +kernel
theorem h_5_2532_12 : span (Z 5) 12 2532 = true := by decide +kernel
theorem h_5_2544_12 : span (Z 5) 12 2544 = true := by decide +kernel
theorem h_5_2556_12 : span (Z 5) 12 2556 = true := by decide +kernel
theorem h_5_2568_12 : span (Z 5) 12 2568 = true := by decide +kernel
theorem h_5_2580_12 : span (Z 5) 12 2580 = true := by decide +kernel
theorem h_5_2592_12 : span (Z 5) 12 2592 = true := by decide +kernel
theorem h_5_2604_12 : span (Z 5) 12 2604 = true := by decide +kernel
theorem h_5_2616_12 : span (Z 5) 12 2616 = true := by decide +kernel
theorem h_5_2628_12 : span (Z 5) 12 2628 = true := by decide +kernel
theorem h_5_2640_12 : span (Z 5) 12 2640 = true := by decide +kernel
theorem h_5_2652_12 : span (Z 5) 12 2652 = true := by decide +kernel
theorem h_5_2664_12 : span (Z 5) 12 2664 = true := by decide +kernel
theorem h_5_2676_12 : span (Z 5) 12 2676 = true := by decide +kernel
theorem h_5_2688_12 : span (Z 5) 12 2688 = true := by decide +kernel
theorem h_5_2700_12 : span (Z 5) 12 2700 = true := by decide +kernel
theorem h_5_2712_12 : span (Z 5) 12 2712 = true := by decide +kernel
theorem h_5_2724_12 : span (Z 5) 12 2724 = true := by decide +kernel
theorem h_5_2736_12 : span (Z 5) 12 2736 = true := by decide +kernel
theorem h_5_2748_12 : span (Z 5) 12 2748 = true := by decide +kernel
theorem h_5_2760_12 : span (Z 5) 12 2760 = true := by decide +kernel
theorem h_5_2772_12 : span (Z 5) 12 2772 = true := by decide +kernel
theorem h_5_2784_12 : span (Z 5) 12 2784 = true := by decide +kernel
theorem h_5_2796_12 : span (Z 5) 12 2796 = true := by decide +kernel
theorem h_5_2808_12 : span (Z 5) 12 2808 = true := by decide +kernel
theorem h_5_2820_12 : span (Z 5) 12 2820 = true := by decide +kernel
theorem h_5_2832_12 : span (Z 5) 12 2832 = true := by decide +kernel
theorem h_5_2844_12 : span (Z 5) 12 2844 = true := by decide +kernel
theorem h_5_2856_12 : span (Z 5) 12 2856 = true := by decide +kernel
theorem h_5_2868_12 : span (Z 5) 12 2868 = true := by decide +kernel
theorem h_5_2880_12 : span (Z 5) 12 2880 = true := by decide +kernel
theorem h_5_2892_12 : span (Z 5) 12 2892 = true := by decide +kernel
theorem h_5_2904_12 : span (Z 5) 12 2904 = true := by decide +kernel
theorem h_5_2916_12 : span (Z 5) 12 2916 = true := by decide +kernel
theorem h_5_2928_12 : span (Z 5) 12 2928 = true := by decide +kernel
theorem h_5_2940_12 : span (Z 5) 12 2940 = true := by decide +kernel
theorem h_5_2952_12 : span (Z 5) 12 2952 = true := by decide +kernel
theorem h_5_2964_12 : span (Z 5) 12 2964 = true := by decide +kernel
theorem h_5_2976_12 : span (Z 5) 12 2976 = true := by decide +kernel
theorem h_5_2988_12 : span (Z 5) 12 2988 = true := by decide +kernel
theorem h_5_3000_12 : span (Z 5) 12 3000 = true := by decide +kernel
theorem h_5_3012_12 : span (Z 5) 12 3012 = true := by decide +kernel
theorem h_5_3024_12 : span (Z 5) 12 3024 = true := by decide +kernel
theorem h_5_3036_12 : span (Z 5) 12 3036 = true := by decide +kernel
theorem h_5_3048_12 : span (Z 5) 12 3048 = true := by decide +kernel
theorem h_5_3060_12 : span (Z 5) 12 3060 = true := by decide +kernel
theorem h_5_3072_12 : span (Z 5) 12 3072 = true := by decide +kernel
theorem h_5_3084_12 : span (Z 5) 12 3084 = true := by decide +kernel
theorem h_5_3096_12 : span (Z 5) 12 3096 = true := by decide +kernel
theorem h_5_3108_12 : span (Z 5) 12 3108 = true := by decide +kernel
theorem h_5_3120_12 : span (Z 5) 12 3120 = true := by decide +kernel
theorem h_5_3132_12 : span (Z 5) 12 3132 = true := by decide +kernel
theorem h_5_3144_12 : span (Z 5) 12 3144 = true := by decide +kernel
theorem h_5_3156_12 : span (Z 5) 12 3156 = true := by decide +kernel
theorem h_5_3168_12 : span (Z 5) 12 3168 = true := by decide +kernel
theorem h_5_3180_12 : span (Z 5) 12 3180 = true := by decide +kernel
theorem h_5_3192_12 : span (Z 5) 12 3192 = true := by decide +kernel
theorem h_5_3204_12 : span (Z 5) 12 3204 = true := by decide +kernel
theorem h_5_3216_12 : span (Z 5) 12 3216 = true := by decide +kernel
theorem h_5_3228_12 : span (Z 5) 12 3228 = true := by decide +kernel
theorem h_5_3240_12 : span (Z 5) 12 3240 = true := by decide +kernel
theorem h_5_3252_12 : span (Z 5) 12 3252 = true := by decide +kernel
theorem h_5_3264_12 : span (Z 5) 12 3264 = true := by decide +kernel
theorem h_5_3276_12 : span (Z 5) 12 3276 = true := by decide +kernel
theorem h_5_3288_12 : span (Z 5) 12 3288 = true := by decide +kernel
theorem h_5_3300_12 : span (Z 5) 12 3300 = true := by decide +kernel
theorem h_5_3312_12 : span (Z 5) 12 3312 = true := by decide +kernel
theorem h_5_3324_12 : span (Z 5) 12 3324 = true := by decide +kernel
theorem h_5_3336_12 : span (Z 5) 12 3336 = true := by decide +kernel
theorem h_5_3348_12 : span (Z 5) 12 3348 = true := by decide +kernel
theorem h_5_3360_12 : span (Z 5) 12 3360 = true := by decide +kernel
theorem h_5_3372_12 : span (Z 5) 12 3372 = true := by decide +kernel
theorem h_5_3384_12 : span (Z 5) 12 3384 = true := by decide +kernel
theorem h_5_3396_12 : span (Z 5) 12 3396 = true := by decide +kernel
theorem h_5_3408_12 : span (Z 5) 12 3408 = true := by decide +kernel
theorem h_5_3420_12 : span (Z 5) 12 3420 = true := by decide +kernel
theorem h_5_3432_12 : span (Z 5) 12 3432 = true := by decide +kernel
theorem h_5_3444_12 : span (Z 5) 12 3444 = true := by decide +kernel
theorem h_5_3456_12 : span (Z 5) 12 3456 = true := by decide +kernel
theorem h_5_3468_12 : span (Z 5) 12 3468 = true := by decide +kernel
theorem h_5_3480_12 : span (Z 5) 12 3480 = true := by decide +kernel
theorem h_5_3492_12 : span (Z 5) 12 3492 = true := by decide +kernel
theorem h_5_3504_12 : span (Z 5) 12 3504 = true := by decide +kernel
theorem h_5_3516_12 : span (Z 5) 12 3516 = true := by decide +kernel
theorem h_5_3528_12 : span (Z 5) 12 3528 = true := by decide +kernel
theorem h_5_3540_12 : span (Z 5) 12 3540 = true := by decide +kernel
theorem h_5_3552_12 : span (Z 5) 12 3552 = true := by decide +kernel
theorem h_5_3564_12 : span (Z 5) 12 3564 = true := by decide +kernel
theorem h_5_3576_12 : span (Z 5) 12 3576 = true := by decide +kernel
theorem h_5_3588_12 : span (Z 5) 12 3588 = true := by decide +kernel
theorem h_5_3600_12 : span (Z 5) 12 3600 = true := by decide +kernel
theorem h_5_3612_12 : span (Z 5) 12 3612 = true := by decide +kernel
theorem h_5_3624_12 : span (Z 5) 12 3624 = true := by decide +kernel
theorem h_5_3636_12 : span (Z 5) 12 3636 = true := by decide +kernel
theorem h_5_3648_12 : span (Z 5) 12 3648 = true := by decide +kernel
theorem h_5_3660_12 : span (Z 5) 12 3660 = true := by decide +kernel
theorem h_5_3672_12 : span (Z 5) 12 3672 = true := by decide +kernel
theorem h_5_3684_12 : span (Z 5) 12 3684 = true := by decide +kernel
theorem h_5_3696_12 : span (Z 5) 12 3696 = true := by decide +kernel
theorem h_5_3708_12 : span (Z 5) 12 3708 = true := by decide +kernel
theorem h_5_3720_12 : span (Z 5) 12 3720 = true := by decide +kernel
theorem h_5_3732_12 : span (Z 5) 12 3732 = true := by decide +kernel
theorem h_5_3744_12 : span (Z 5) 12 3744 = true := by decide +kernel
theorem h_5_3756_12 : span (Z 5) 12 3756 = true := by decide +kernel
theorem h_5_3768_12 : span (Z 5) 12 3768 = true := by decide +kernel
theorem h_5_3780_12 : span (Z 5) 12 3780 = true := by decide +kernel
theorem h_5_3792_12 : span (Z 5) 12 3792 = true := by decide +kernel
theorem h_5_3804_12 : span (Z 5) 12 3804 = true := by decide +kernel
theorem h_5_3816_12 : span (Z 5) 12 3816 = true := by decide +kernel
theorem h_5_3828_12 : span (Z 5) 12 3828 = true := by decide +kernel
theorem h_5_3840_12 : span (Z 5) 12 3840 = true := by decide +kernel
theorem h_5_3852_12 : span (Z 5) 12 3852 = true := by decide +kernel
theorem h_5_3864_12 : span (Z 5) 12 3864 = true := by decide +kernel
theorem h_5_3876_12 : span (Z 5) 12 3876 = true := by decide +kernel
theorem h_5_3888_12 : span (Z 5) 12 3888 = true := by decide +kernel
theorem h_5_3900_12 : span (Z 5) 12 3900 = true := by decide +kernel
theorem h_5_3912_12 : span (Z 5) 12 3912 = true := by decide +kernel
theorem h_5_3924_12 : span (Z 5) 12 3924 = true := by decide +kernel
theorem h_5_3936_12 : span (Z 5) 12 3936 = true := by decide +kernel
theorem h_5_3948_12 : span (Z 5) 12 3948 = true := by decide +kernel
theorem h_5_3960_12 : span (Z 5) 12 3960 = true := by decide +kernel
theorem h_5_3972_12 : span (Z 5) 12 3972 = true := by decide +kernel
theorem h_5_3984_12 : span (Z 5) 12 3984 = true := by decide +kernel
theorem h_5_3996_12 : span (Z 5) 12 3996 = true := by decide +kernel
theorem h_5_4008_12 : span (Z 5) 12 4008 = true := by decide +kernel
theorem h_5_4020_12 : span (Z 5) 12 4020 = true := by decide +kernel
theorem h_5_4032_12 : span (Z 5) 12 4032 = true := by decide +kernel
theorem h_5_4044_12 : span (Z 5) 12 4044 = true := by decide +kernel
theorem h_5_4056_12 : span (Z 5) 12 4056 = true := by decide +kernel
theorem h_5_4068_12 : span (Z 5) 12 4068 = true := by decide +kernel
theorem h_5_4080_12 : span (Z 5) 12 4080 = true := by decide +kernel
theorem h_5_4092_12 : span (Z 5) 12 4092 = true := by decide +kernel
theorem h_5_4104_12 : span (Z 5) 12 4104 = true := by decide +kernel
theorem h_5_4116_12 : span (Z 5) 12 4116 = true := by decide +kernel
theorem h_5_4128_12 : span (Z 5) 12 4128 = true := by decide +kernel
theorem h_5_4140_12 : span (Z 5) 12 4140 = true := by decide +kernel
theorem h_5_4152_12 : span (Z 5) 12 4152 = true := by decide +kernel
theorem h_5_4164_12 : span (Z 5) 12 4164 = true := by decide +kernel
theorem h_5_4176_12 : span (Z 5) 12 4176 = true := by decide +kernel
theorem h_5_4188_12 : span (Z 5) 12 4188 = true := by decide +kernel
theorem h_5_4200_12 : span (Z 5) 12 4200 = true := by decide +kernel
theorem h_5_4212_12 : span (Z 5) 12 4212 = true := by decide +kernel
theorem h_5_4224_12 : span (Z 5) 12 4224 = true := by decide +kernel
theorem h_5_4236_12 : span (Z 5) 12 4236 = true := by decide +kernel
theorem h_5_4248_12 : span (Z 5) 12 4248 = true := by decide +kernel
theorem h_5_4260_12 : span (Z 5) 12 4260 = true := by decide +kernel
theorem h_5_4272_12 : span (Z 5) 12 4272 = true := by decide +kernel
theorem h_5_4284_12 : span (Z 5) 12 4284 = true := by decide +kernel
theorem h_5_4296_12 : span (Z 5) 12 4296 = true := by decide +kernel
theorem h_5_4308_12 : span (Z 5) 12 4308 = true := by decide +kernel
theorem h_5_4320_12 : span (Z 5) 12 4320 = true := by decide +kernel
theorem h_5_4332_12 : span (Z 5) 12 4332 = true := by decide +kernel
theorem h_5_4344_12 : span (Z 5) 12 4344 = true := by decide +kernel
theorem h_5_4356_12 : span (Z 5) 12 4356 = true := by decide +kernel
theorem h_5_4368_12 : span (Z 5) 12 4368 = true := by decide +kernel
theorem h_5_4380_12 : span (Z 5) 12 4380 = true := by decide +kernel
theorem h_5_4392_12 : span (Z 5) 12 4392 = true := by decide +kernel
theorem h_5_4404_12 : span (Z 5) 12 4404 = true := by decide +kernel
theorem h_5_4416_12 : span (Z 5) 12 4416 = true := by decide +kernel
theorem h_5_4428_12 : span (Z 5) 12 4428 = true := by decide +kernel
theorem h_5_4440_12 : span (Z 5) 12 4440 = true := by decide +kernel
theorem h_5_4452_12 : span (Z 5) 12 4452 = true := by decide +kernel
theorem h_5_4464_12 : span (Z 5) 12 4464 = true := by decide +kernel
theorem h_5_4476_12 : span (Z 5) 12 4476 = true := by decide +kernel
theorem h_5_4488_12 : span (Z 5) 12 4488 = true := by decide +kernel
theorem h_5_4500_12 : span (Z 5) 12 4500 = true := by decide +kernel
theorem h_5_4512_12 : span (Z 5) 12 4512 = true := by decide +kernel
theorem h_5_4524_12 : span (Z 5) 12 4524 = true := by decide +kernel
theorem h_5_4536_12 : span (Z 5) 12 4536 = true := by decide +kernel
theorem h_5_4548_12 : span (Z 5) 12 4548 = true := by decide +kernel
theorem h_5_4560_12 : span (Z 5) 12 4560 = true := by decide +kernel
theorem h_5_4572_12 : span (Z 5) 12 4572 = true := by decide +kernel
theorem h_5_4584_12 : span (Z 5) 12 4584 = true := by decide +kernel
theorem h_5_4596_12 : span (Z 5) 12 4596 = true := by decide +kernel
theorem h_5_4608_12 : span (Z 5) 12 4608 = true := by decide +kernel
theorem h_5_4620_12 : span (Z 5) 12 4620 = true := by decide +kernel
theorem h_5_4632_12 : span (Z 5) 12 4632 = true := by decide +kernel
theorem h_5_4644_12 : span (Z 5) 12 4644 = true := by decide +kernel
theorem h_5_4656_12 : span (Z 5) 12 4656 = true := by decide +kernel
theorem h_5_4668_12 : span (Z 5) 12 4668 = true := by decide +kernel
theorem h_5_4680_12 : span (Z 5) 12 4680 = true := by decide +kernel
theorem h_5_4692_12 : span (Z 5) 12 4692 = true := by decide +kernel
theorem h_5_4704_12 : span (Z 5) 12 4704 = true := by decide +kernel
theorem h_5_4716_12 : span (Z 5) 12 4716 = true := by decide +kernel
theorem h_5_4728_12 : span (Z 5) 12 4728 = true := by decide +kernel
theorem h_5_4740_12 : span (Z 5) 12 4740 = true := by decide +kernel
theorem h_5_4752_12 : span (Z 5) 12 4752 = true := by decide +kernel
theorem h_5_4764_12 : span (Z 5) 12 4764 = true := by decide +kernel
theorem h_5_4776_12 : span (Z 5) 12 4776 = true := by decide +kernel
theorem h_5_4788_12 : span (Z 5) 12 4788 = true := by decide +kernel
theorem h_5_4800_12 : span (Z 5) 12 4800 = true := by decide +kernel
theorem h_5_4812_12 : span (Z 5) 12 4812 = true := by decide +kernel
theorem h_5_4824_12 : span (Z 5) 12 4824 = true := by decide +kernel
theorem h_5_4836_12 : span (Z 5) 12 4836 = true := by decide +kernel
theorem h_5_4848_12 : span (Z 5) 12 4848 = true := by decide +kernel
theorem h_5_4860_12 : span (Z 5) 12 4860 = true := by decide +kernel
theorem h_5_4872_12 : span (Z 5) 12 4872 = true := by decide +kernel
theorem h_5_4884_12 : span (Z 5) 12 4884 = true := by decide +kernel
theorem h_5_4896_12 : span (Z 5) 12 4896 = true := by decide +kernel
theorem h_5_4908_12 : span (Z 5) 12 4908 = true := by decide +kernel
theorem h_5_4920_12 : span (Z 5) 12 4920 = true := by decide +kernel
theorem h_5_4932_12 : span (Z 5) 12 4932 = true := by decide +kernel
theorem h_5_4944_12 : span (Z 5) 12 4944 = true := by decide +kernel
theorem h_5_4956_12 : span (Z 5) 12 4956 = true := by decide +kernel
theorem h_5_4968_12 : span (Z 5) 12 4968 = true := by decide +kernel
theorem h_5_4980_12 : span (Z 5) 12 4980 = true := by decide +kernel
theorem h_5_4992_12 : span (Z 5) 12 4992 = true := by decide +kernel
theorem h_5_5004_12 : span (Z 5) 12 5004 = true := by decide +kernel
theorem h_5_5016_12 : span (Z 5) 12 5016 = true := by decide +kernel
theorem h_5_5028_12 : span (Z 5) 12 5028 = true := by decide +kernel
theorem h_5_5040_12 : span (Z 5) 12 5040 = true := by decide +kernel
theorem h_5_5052_12 : span (Z 5) 12 5052 = true := by decide +kernel
theorem h_5_5064_12 : span (Z 5) 12 5064 = true := by decide +kernel
theorem h_5_5076_12 : span (Z 5) 12 5076 = true := by decide +kernel
theorem h_5_5088_12 : span (Z 5) 12 5088 = true := by decide +kernel
theorem h_5_5100_12 : span (Z 5) 12 5100 = true := by decide +kernel
theorem h_5_5112_12 : span (Z 5) 12 5112 = true := by decide +kernel
theorem h_5_5124_12 : span (Z 5) 12 5124 = true := by decide +kernel
theorem h_5_5136_12 : span (Z 5) 12 5136 = true := by decide +kernel
theorem h_5_5148_12 : span (Z 5) 12 5148 = true := by decide +kernel
theorem h_5_5160_12 : span (Z 5) 12 5160 = true := by decide +kernel
theorem h_5_5172_12 : span (Z 5) 12 5172 = true := by decide +kernel
theorem h_5_5184_12 : span (Z 5) 12 5184 = true := by decide +kernel
theorem h_5_5196_12 : span (Z 5) 12 5196 = true := by decide +kernel
theorem h_5_5208_12 : span (Z 5) 12 5208 = true := by decide +kernel
theorem h_5_5220_12 : span (Z 5) 12 5220 = true := by decide +kernel
theorem h_5_5232_12 : span (Z 5) 12 5232 = true := by decide +kernel
theorem h_5_5244_12 : span (Z 5) 12 5244 = true := by decide +kernel
theorem h_5_5256_12 : span (Z 5) 12 5256 = true := by decide +kernel
theorem h_5_5268_12 : span (Z 5) 12 5268 = true := by decide +kernel
theorem h_5_5280_12 : span (Z 5) 12 5280 = true := by decide +kernel
theorem h_5_5292_12 : span (Z 5) 12 5292 = true := by decide +kernel
theorem h_5_5304_12 : span (Z 5) 12 5304 = true := by decide +kernel
theorem h_5_5316_12 : span (Z 5) 12 5316 = true := by decide +kernel
theorem h_5_5328_12 : span (Z 5) 12 5328 = true := by decide +kernel
theorem h_5_5340_12 : span (Z 5) 12 5340 = true := by decide +kernel
theorem h_5_5352_12 : span (Z 5) 12 5352 = true := by decide +kernel
theorem h_5_5364_12 : span (Z 5) 12 5364 = true := by decide +kernel
theorem h_5_5376_12 : span (Z 5) 12 5376 = true := by decide +kernel
theorem h_5_5388_12 : span (Z 5) 12 5388 = true := by decide +kernel
theorem h_5_5400_12 : span (Z 5) 12 5400 = true := by decide +kernel
theorem h_5_5412_12 : span (Z 5) 12 5412 = true := by decide +kernel
theorem h_5_5424_12 : span (Z 5) 12 5424 = true := by decide +kernel
theorem h_5_5436_12 : span (Z 5) 12 5436 = true := by decide +kernel
theorem h_5_5448_12 : span (Z 5) 12 5448 = true := by decide +kernel
theorem h_5_5460_12 : span (Z 5) 12 5460 = true := by decide +kernel
theorem h_5_5472_12 : span (Z 5) 12 5472 = true := by decide +kernel
theorem h_5_5484_12 : span (Z 5) 12 5484 = true := by decide +kernel
theorem h_5_5496_12 : span (Z 5) 12 5496 = true := by decide +kernel
theorem h_5_5508_12 : span (Z 5) 12 5508 = true := by decide +kernel
theorem h_5_5520_12 : span (Z 5) 12 5520 = true := by decide +kernel
theorem h_5_5532_12 : span (Z 5) 12 5532 = true := by decide +kernel
theorem h_5_5544_12 : span (Z 5) 12 5544 = true := by decide +kernel
theorem h_5_5556_12 : span (Z 5) 12 5556 = true := by decide +kernel
theorem h_5_5568_12 : span (Z 5) 12 5568 = true := by decide +kernel
theorem h_5_5580_12 : span (Z 5) 12 5580 = true := by decide +kernel
theorem h_5_5592_12 : span (Z 5) 12 5592 = true := by decide +kernel
theorem h_5_5604_12 : span (Z 5) 12 5604 = true := by decide +kernel
theorem h_5_5616_12 : span (Z 5) 12 5616 = true := by decide +kernel
theorem h_5_5628_12 : span (Z 5) 12 5628 = true := by decide +kernel
theorem h_5_5640_12 : span (Z 5) 12 5640 = true := by decide +kernel
theorem h_5_5652_12 : span (Z 5) 12 5652 = true := by decide +kernel
theorem h_5_5664_12 : span (Z 5) 12 5664 = true := by decide +kernel
theorem h_5_5676_12 : span (Z 5) 12 5676 = true := by decide +kernel
theorem h_5_5688_12 : span (Z 5) 12 5688 = true := by decide +kernel
theorem h_5_5700_12 : span (Z 5) 12 5700 = true := by decide +kernel
theorem h_5_5712_12 : span (Z 5) 12 5712 = true := by decide +kernel
theorem h_5_5724_12 : span (Z 5) 12 5724 = true := by decide +kernel
theorem h_5_5736_12 : span (Z 5) 12 5736 = true := by decide +kernel
theorem h_5_5748_12 : span (Z 5) 12 5748 = true := by decide +kernel
theorem h_5_5760_12 : span (Z 5) 12 5760 = true := by decide +kernel
theorem h_5_5772_12 : span (Z 5) 12 5772 = true := by decide +kernel
theorem h_5_5784_12 : span (Z 5) 12 5784 = true := by decide +kernel
theorem h_5_5796_12 : span (Z 5) 12 5796 = true := by decide +kernel
theorem h_5_5808_12 : span (Z 5) 12 5808 = true := by decide +kernel
theorem h_5_5820_12 : span (Z 5) 12 5820 = true := by decide +kernel
theorem h_5_5832_12 : span (Z 5) 12 5832 = true := by decide +kernel
theorem h_5_5844_12 : span (Z 5) 12 5844 = true := by decide +kernel
theorem h_5_5856_12 : span (Z 5) 12 5856 = true := by decide +kernel
theorem h_5_5868_12 : span (Z 5) 12 5868 = true := by decide +kernel
theorem h_5_5880_12 : span (Z 5) 12 5880 = true := by decide +kernel
theorem h_5_5892_12 : span (Z 5) 12 5892 = true := by decide +kernel
theorem h_5_5904_12 : span (Z 5) 12 5904 = true := by decide +kernel
theorem h_5_5916_12 : span (Z 5) 12 5916 = true := by decide +kernel
theorem h_5_5928_12 : span (Z 5) 12 5928 = true := by decide +kernel
theorem h_5_5940_12 : span (Z 5) 12 5940 = true := by decide +kernel
theorem h_5_5952_12 : span (Z 5) 12 5952 = true := by decide +kernel
theorem h_5_5964_12 : span (Z 5) 12 5964 = true := by decide +kernel
theorem h_5_5976_12 : span (Z 5) 12 5976 = true := by decide +kernel
theorem h_5_5988_12 : span (Z 5) 12 5988 = true := by decide +kernel
theorem h_5_6000_12 : span (Z 5) 12 6000 = true := by decide +kernel
theorem h_5_6012_12 : span (Z 5) 12 6012 = true := by decide +kernel
theorem h_5_6024_12 : span (Z 5) 12 6024 = true := by decide +kernel
theorem h_5_6036_12 : span (Z 5) 12 6036 = true := by decide +kernel
theorem h_5_6048_12 : span (Z 5) 12 6048 = true := by decide +kernel
theorem h_5_6060_12 : span (Z 5) 12 6060 = true := by decide +kernel
theorem h_5_6072_12 : span (Z 5) 12 6072 = true := by decide +kernel
theorem h_5_6084_12 : span (Z 5) 12 6084 = true := by decide +kernel
theorem h_5_6096_12 : span (Z 5) 12 6096 = true := by decide +kernel
theorem h_5_6108_12 : span (Z 5) 12 6108 = true := by decide +kernel
theorem h_5_6120_12 : span (Z 5) 12 6120 = true := by decide +kernel
theorem h_5_6132_12 : span (Z 5) 12 6132 = true := by decide +kernel
theorem h_5_6144_12 : span (Z 5) 12 6144 = true := by decide +kernel
theorem h_5_6156_12 : span (Z 5) 12 6156 = true := by decide +kernel
theorem h_5_6168_12 : span (Z 5) 12 6168 = true := by decide +kernel
theorem h_5_6180_12 : span (Z 5) 12 6180 = true := by decide +kernel
theorem h_5_6192_12 : span (Z 5) 12 6192 = true := by decide +kernel
theorem h_5_6204_12 : span (Z 5) 12 6204 = true := by decide +kernel
theorem h_5_6216_12 : span (Z 5) 12 6216 = true := by decide +kernel
theorem h_5_6228_12 : span (Z 5) 12 6228 = true := by decide +kernel
theorem h_5_6240_12 : span (Z 5) 12 6240 = true := by decide +kernel
theorem h_5_6252_12 : span (Z 5) 12 6252 = true := by decide +kernel
theorem h_5_6264_12 : span (Z 5) 12 6264 = true := by decide +kernel
theorem h_5_6276_12 : span (Z 5) 12 6276 = true := by decide +kernel
theorem h_5_6288_12 : span (Z 5) 12 6288 = true := by decide +kernel
theorem h_5_6300_12 : span (Z 5) 12 6300 = true := by decide +kernel
theorem h_5_6312_12 : span (Z 5) 12 6312 = true := by decide +kernel
theorem h_5_6324_12 : span (Z 5) 12 6324 = true := by decide +kernel
theorem h_5_6336_12 : span (Z 5) 12 6336 = true := by decide +kernel
theorem h_5_6348_12 : span (Z 5) 12 6348 = true := by decide +kernel
theorem h_5_6360_12 : span (Z 5) 12 6360 = true := by decide +kernel
theorem h_5_6372_12 : span (Z 5) 12 6372 = true := by decide +kernel
theorem h_5_6384_12 : span (Z 5) 12 6384 = true := by decide +kernel
theorem h_5_6396_12 : span (Z 5) 12 6396 = true := by decide +kernel
theorem h_5_6408_12 : span (Z 5) 12 6408 = true := by decide +kernel
theorem h_5_6420_12 : span (Z 5) 12 6420 = true := by decide +kernel
theorem h_5_6432_12 : span (Z 5) 12 6432 = true := by decide +kernel
theorem h_5_6444_12 : span (Z 5) 12 6444 = true := by decide +kernel
theorem h_5_6456_12 : span (Z 5) 12 6456 = true := by decide +kernel
theorem h_5_6468_12 : span (Z 5) 12 6468 = true := by decide +kernel
theorem h_5_6480_12 : span (Z 5) 12 6480 = true := by decide +kernel
theorem h_5_6492_12 : span (Z 5) 12 6492 = true := by decide +kernel
theorem h_5_6504_12 : span (Z 5) 12 6504 = true := by decide +kernel
theorem h_5_6516_12 : span (Z 5) 12 6516 = true := by decide +kernel
theorem h_5_6528_12 : span (Z 5) 12 6528 = true := by decide +kernel
theorem h_5_6540_12 : span (Z 5) 12 6540 = true := by decide +kernel
theorem h_5_6552_12 : span (Z 5) 12 6552 = true := by decide +kernel
theorem h_5_6564_12 : span (Z 5) 12 6564 = true := by decide +kernel
theorem h_5_6576_12 : span (Z 5) 12 6576 = true := by decide +kernel
theorem h_5_6588_12 : span (Z 5) 12 6588 = true := by decide +kernel
theorem h_5_6600_12 : span (Z 5) 12 6600 = true := by decide +kernel
theorem h_5_6612_12 : span (Z 5) 12 6612 = true := by decide +kernel
theorem h_5_6624_12 : span (Z 5) 12 6624 = true := by decide +kernel
theorem h_5_6636_12 : span (Z 5) 12 6636 = true := by decide +kernel
theorem h_5_6648_12 : span (Z 5) 12 6648 = true := by decide +kernel
theorem h_5_6660_12 : span (Z 5) 12 6660 = true := by decide +kernel
theorem h_5_6672_12 : span (Z 5) 12 6672 = true := by decide +kernel
theorem h_5_6684_12 : span (Z 5) 12 6684 = true := by decide +kernel
theorem h_5_6696_12 : span (Z 5) 12 6696 = true := by decide +kernel
theorem h_5_6708_12 : span (Z 5) 12 6708 = true := by decide +kernel
theorem h_5_6720_12 : span (Z 5) 12 6720 = true := by decide +kernel
theorem h_5_6732_12 : span (Z 5) 12 6732 = true := by decide +kernel
theorem h_5_6744_12 : span (Z 5) 12 6744 = true := by decide +kernel
theorem h_5_6756_12 : span (Z 5) 12 6756 = true := by decide +kernel
theorem h_5_6768_12 : span (Z 5) 12 6768 = true := by decide +kernel
theorem h_5_6780_12 : span (Z 5) 12 6780 = true := by decide +kernel
theorem h_5_6792_12 : span (Z 5) 12 6792 = true := by decide +kernel
theorem h_5_6804_12 : span (Z 5) 12 6804 = true := by decide +kernel
theorem h_5_6816_12 : span (Z 5) 12 6816 = true := by decide +kernel
theorem h_5_6828_12 : span (Z 5) 12 6828 = true := by decide +kernel
theorem h_5_6840_12 : span (Z 5) 12 6840 = true := by decide +kernel
theorem h_5_6852_12 : span (Z 5) 12 6852 = true := by decide +kernel
theorem h_5_6864_12 : span (Z 5) 12 6864 = true := by decide +kernel
theorem h_5_6876_12 : span (Z 5) 12 6876 = true := by decide +kernel
theorem h_5_6888_12 : span (Z 5) 12 6888 = true := by decide +kernel
theorem h_5_6900_12 : span (Z 5) 12 6900 = true := by decide +kernel
theorem h_5_6912_12 : span (Z 5) 12 6912 = true := by decide +kernel
theorem h_5_6924_12 : span (Z 5) 12 6924 = true := by decide +kernel
theorem h_5_6936_12 : span (Z 5) 12 6936 = true := by decide +kernel
theorem h_5_6948_12 : span (Z 5) 12 6948 = true := by decide +kernel
theorem h_5_6960_12 : span (Z 5) 12 6960 = true := by decide +kernel
theorem h_5_6972_12 : span (Z 5) 12 6972 = true := by decide +kernel
theorem h_5_6984_12 : span (Z 5) 12 6984 = true := by decide +kernel
theorem h_5_6996_12 : span (Z 5) 12 6996 = true := by decide +kernel
theorem h_5_7008_12 : span (Z 5) 12 7008 = true := by decide +kernel
theorem h_5_7020_12 : span (Z 5) 12 7020 = true := by decide +kernel
theorem h_5_7032_12 : span (Z 5) 12 7032 = true := by decide +kernel
theorem h_5_7044_12 : span (Z 5) 12 7044 = true := by decide +kernel
theorem h_5_7056_12 : span (Z 5) 12 7056 = true := by decide +kernel
theorem h_5_7068_12 : span (Z 5) 12 7068 = true := by decide +kernel
theorem h_5_7080_12 : span (Z 5) 12 7080 = true := by decide +kernel
theorem h_5_7092_12 : span (Z 5) 12 7092 = true := by decide +kernel
theorem h_5_7104_12 : span (Z 5) 12 7104 = true := by decide +kernel
theorem h_5_7116_12 : span (Z 5) 12 7116 = true := by decide +kernel
theorem h_5_7128_12 : span (Z 5) 12 7128 = true := by decide +kernel
theorem h_5_7140_12 : span (Z 5) 12 7140 = true := by decide +kernel
theorem h_5_7152_12 : span (Z 5) 12 7152 = true := by decide +kernel
theorem h_5_7164_12 : span (Z 5) 12 7164 = true := by decide +kernel
theorem h_5_7176_12 : span (Z 5) 12 7176 = true := by decide +kernel
theorem h_5_7188_12 : span (Z 5) 12 7188 = true := by decide +kernel
theorem h_5_7200_12 : span (Z 5) 12 7200 = true := by decide +kernel
theorem h_5_7212_12 : span (Z 5) 12 7212 = true := by decide +kernel
theorem h_5_7224_12 : span (Z 5) 12 7224 = true := by decide +kernel
theorem h_5_7236_12 : span (Z 5) 12 7236 = true := by decide +kernel
theorem h_5_7248_12 : span (Z 5) 12 7248 = true := by decide +kernel
theorem h_5_7260_12 : span (Z 5) 12 7260 = true := by decide +kernel
theorem h_5_7272_12 : span (Z 5) 12 7272 = true := by decide +kernel
theorem h_5_7284_12 : span (Z 5) 12 7284 = true := by decide +kernel
theorem h_5_7296_12 : span (Z 5) 12 7296 = true := by decide +kernel
theorem h_5_7308_12 : span (Z 5) 12 7308 = true := by decide +kernel
theorem h_5_7320_12 : span (Z 5) 12 7320 = true := by decide +kernel
theorem h_5_7332_12 : span (Z 5) 12 7332 = true := by decide +kernel
theorem h_5_7344_12 : span (Z 5) 12 7344 = true := by decide +kernel
theorem h_5_7356_12 : span (Z 5) 12 7356 = true := by decide +kernel
theorem h_5_7368_12 : span (Z 5) 12 7368 = true := by decide +kernel
theorem h_5_7380_12 : span (Z 5) 12 7380 = true := by decide +kernel
theorem h_5_7392_12 : span (Z 5) 12 7392 = true := by decide +kernel
theorem h_5_7404_12 : span (Z 5) 12 7404 = true := by decide +kernel
theorem h_5_7416_12 : span (Z 5) 12 7416 = true := by decide +kernel
theorem h_5_7428_12 : span (Z 5) 12 7428 = true := by decide +kernel
theorem h_5_7440_12 : span (Z 5) 12 7440 = true := by decide +kernel
theorem h_5_7452_12 : span (Z 5) 12 7452 = true := by decide +kernel
theorem h_5_7464_12 : span (Z 5) 12 7464 = true := by decide +kernel
theorem h_5_7476_12 : span (Z 5) 12 7476 = true := by decide +kernel
theorem h_5_7488_12 : span (Z 5) 12 7488 = true := by decide +kernel
theorem h_5_7500_12 : span (Z 5) 12 7500 = true := by decide +kernel
theorem h_5_7512_12 : span (Z 5) 12 7512 = true := by decide +kernel
theorem h_5_7524_12 : span (Z 5) 12 7524 = true := by decide +kernel
theorem h_5_7536_12 : span (Z 5) 12 7536 = true := by decide +kernel
theorem h_5_7548_12 : span (Z 5) 12 7548 = true := by decide +kernel
theorem h_5_7560_12 : span (Z 5) 12 7560 = true := by decide +kernel
theorem h_5_7572_12 : span (Z 5) 12 7572 = true := by decide +kernel
theorem h_5_7584_12 : span (Z 5) 12 7584 = true := by decide +kernel
theorem h_5_7596_12 : span (Z 5) 12 7596 = true := by decide +kernel
theorem h_5_7608_12 : span (Z 5) 12 7608 = true := by decide +kernel
theorem h_5_7620_12 : span (Z 5) 12 7620 = true := by decide +kernel
theorem h_5_7632_12 : span (Z 5) 12 7632 = true := by decide +kernel
theorem h_5_7644_12 : span (Z 5) 12 7644 = true := by decide +kernel
theorem h_5_7656_12 : span (Z 5) 12 7656 = true := by decide +kernel
theorem h_5_7668_12 : span (Z 5) 12 7668 = true := by decide +kernel
theorem h_5_7680_12 : span (Z 5) 12 7680 = true := by decide +kernel
theorem h_5_7692_12 : span (Z 5) 12 7692 = true := by decide +kernel
theorem h_5_7704_12 : span (Z 5) 12 7704 = true := by decide +kernel
theorem h_5_7716_12 : span (Z 5) 12 7716 = true := by decide +kernel
theorem h_5_7728_12 : span (Z 5) 12 7728 = true := by decide +kernel
theorem h_5_7740_12 : span (Z 5) 12 7740 = true := by decide +kernel
theorem h_5_7752_12 : span (Z 5) 12 7752 = true := by decide +kernel
theorem h_5_7764_12 : span (Z 5) 12 7764 = true := by decide +kernel
theorem h_5_7776_12 : span (Z 5) 12 7776 = true := by decide +kernel
theorem h_5_7788_12 : span (Z 5) 12 7788 = true := by decide +kernel
theorem h_5_7800_12 : span (Z 5) 12 7800 = true := by decide +kernel
theorem h_5_7812_12 : span (Z 5) 12 7812 = true := by decide +kernel
theorem h_5_7824_12 : span (Z 5) 12 7824 = true := by decide +kernel
theorem h_5_7836_12 : span (Z 5) 12 7836 = true := by decide +kernel
theorem h_5_7848_12 : span (Z 5) 12 7848 = true := by decide +kernel
theorem h_5_7860_12 : span (Z 5) 12 7860 = true := by decide +kernel
theorem h_5_7872_12 : span (Z 5) 12 7872 = true := by decide +kernel
theorem h_5_7884_12 : span (Z 5) 12 7884 = true := by decide +kernel
theorem h_5_7896_12 : span (Z 5) 12 7896 = true := by decide +kernel
theorem h_5_7908_12 : span (Z 5) 12 7908 = true := by decide +kernel
theorem h_5_7920_12 : span (Z 5) 12 7920 = true := by decide +kernel
theorem h_5_7932_12 : span (Z 5) 12 7932 = true := by decide +kernel
theorem h_5_7944_12 : span (Z 5) 12 7944 = true := by decide +kernel
theorem h_5_7956_12 : span (Z 5) 12 7956 = true := by decide +kernel
theorem h_5_7968_12 : span (Z 5) 12 7968 = true := by decide +kernel
theorem h_5_7980_12 : span (Z 5) 12 7980 = true := by decide +kernel
theorem h_5_7992_12 : span (Z 5) 12 7992 = true := by decide +kernel
theorem h_5_8004_12 : span (Z 5) 12 8004 = true := by decide +kernel
theorem h_5_8016_12 : span (Z 5) 12 8016 = true := by decide +kernel
theorem h_5_8028_12 : span (Z 5) 12 8028 = true := by decide +kernel
theorem h_5_8040_12 : span (Z 5) 12 8040 = true := by decide +kernel
theorem h_5_8052_12 : span (Z 5) 12 8052 = true := by decide +kernel
theorem h_5_8064_12 : span (Z 5) 12 8064 = true := by decide +kernel
theorem h_5_8076_12 : span (Z 5) 12 8076 = true := by decide +kernel
theorem h_5_8088_12 : span (Z 5) 12 8088 = true := by decide +kernel
theorem h_5_8100_12 : span (Z 5) 12 8100 = true := by decide +kernel
theorem h_5_8112_12 : span (Z 5) 12 8112 = true := by decide +kernel
theorem h_5_8124_12 : span (Z 5) 12 8124 = true := by decide +kernel
theorem h_5_8136_12 : span (Z 5) 12 8136 = true := by decide +kernel
theorem h_5_8148_12 : span (Z 5) 12 8148 = true := by decide +kernel
theorem h_5_8160_12 : span (Z 5) 12 8160 = true := by decide +kernel
theorem h_5_8172_12 : span (Z 5) 12 8172 = true := by decide +kernel
theorem h_5_8184_12 : span (Z 5) 12 8184 = true := by decide +kernel
theorem h_5_8196_12 : span (Z 5) 12 8196 = true := by decide +kernel
theorem h_5_8208_12 : span (Z 5) 12 8208 = true := by decide +kernel
theorem h_5_8220_12 : span (Z 5) 12 8220 = true := by decide +kernel
theorem h_5_8232_12 : span (Z 5) 12 8232 = true := by decide +kernel
theorem h_5_8244_12 : span (Z 5) 12 8244 = true := by decide +kernel
theorem h_5_8256_12 : span (Z 5) 12 8256 = true := by decide +kernel
theorem h_5_8268_12 : span (Z 5) 12 8268 = true := by decide +kernel
theorem h_5_8280_12 : span (Z 5) 12 8280 = true := by decide +kernel
theorem h_5_8292_12 : span (Z 5) 12 8292 = true := by decide +kernel
theorem h_5_8304_12 : span (Z 5) 12 8304 = true := by decide +kernel
theorem h_5_8316_12 : span (Z 5) 12 8316 = true := by decide +kernel
theorem h_5_8328_12 : span (Z 5) 12 8328 = true := by decide +kernel
theorem h_5_8340_12 : span (Z 5) 12 8340 = true := by decide +kernel
theorem h_5_8352_12 : span (Z 5) 12 8352 = true := by decide +kernel
theorem h_5_8364_12 : span (Z 5) 12 8364 = true := by decide +kernel
theorem h_5_8376_12 : span (Z 5) 12 8376 = true := by decide +kernel
theorem h_5_8388_12 : span (Z 5) 12 8388 = true := by decide +kernel
theorem h_5_8400_12 : span (Z 5) 12 8400 = true := by decide +kernel
theorem h_5_8412_12 : span (Z 5) 12 8412 = true := by decide +kernel
theorem h_5_8424_12 : span (Z 5) 12 8424 = true := by decide +kernel
theorem h_5_8436_12 : span (Z 5) 12 8436 = true := by decide +kernel
theorem h_5_8448_12 : span (Z 5) 12 8448 = true := by decide +kernel
theorem h_5_8460_12 : span (Z 5) 12 8460 = true := by decide +kernel
theorem h_5_8472_12 : span (Z 5) 12 8472 = true := by decide +kernel
theorem h_5_8484_12 : span (Z 5) 12 8484 = true := by decide +kernel
theorem h_5_8496_12 : span (Z 5) 12 8496 = true := by decide +kernel
theorem h_5_8508_12 : span (Z 5) 12 8508 = true := by decide +kernel
theorem h_5_8520_12 : span (Z 5) 12 8520 = true := by decide +kernel
theorem h_5_8532_12 : span (Z 5) 12 8532 = true := by decide +kernel
theorem h_5_8544_12 : span (Z 5) 12 8544 = true := by decide +kernel
theorem h_5_8556_12 : span (Z 5) 12 8556 = true := by decide +kernel
theorem h_5_8568_12 : span (Z 5) 12 8568 = true := by decide +kernel
theorem h_5_8580_12 : span (Z 5) 12 8580 = true := by decide +kernel
theorem h_5_8592_12 : span (Z 5) 12 8592 = true := by decide +kernel
theorem h_5_8604_12 : span (Z 5) 12 8604 = true := by decide +kernel
theorem h_5_8616_12 : span (Z 5) 12 8616 = true := by decide +kernel
theorem h_5_8628_12 : span (Z 5) 12 8628 = true := by decide +kernel
theorem h_5_8640_12 : span (Z 5) 12 8640 = true := by decide +kernel
theorem h_5_8652_12 : span (Z 5) 12 8652 = true := by decide +kernel
theorem h_5_8664_12 : span (Z 5) 12 8664 = true := by decide +kernel
theorem h_5_8676_12 : span (Z 5) 12 8676 = true := by decide +kernel
theorem h_5_8688_12 : span (Z 5) 12 8688 = true := by decide +kernel
theorem h_5_8700_12 : span (Z 5) 12 8700 = true := by decide +kernel
theorem h_5_8712_12 : span (Z 5) 12 8712 = true := by decide +kernel
theorem h_5_8724_12 : span (Z 5) 12 8724 = true := by decide +kernel
theorem h_5_8736_12 : span (Z 5) 12 8736 = true := by decide +kernel
theorem h_5_8748_12 : span (Z 5) 12 8748 = true := by decide +kernel
theorem h_5_8760_12 : span (Z 5) 12 8760 = true := by decide +kernel
theorem h_5_8772_12 : span (Z 5) 12 8772 = true := by decide +kernel
theorem h_5_8784_12 : span (Z 5) 12 8784 = true := by decide +kernel
theorem h_5_8796_12 : span (Z 5) 12 8796 = true := by decide +kernel
theorem h_5_8808_12 : span (Z 5) 12 8808 = true := by decide +kernel
theorem h_5_8820_12 : span (Z 5) 12 8820 = true := by decide +kernel
theorem h_5_8832_12 : span (Z 5) 12 8832 = true := by decide +kernel
theorem h_5_8844_12 : span (Z 5) 12 8844 = true := by decide +kernel
theorem h_5_8856_12 : span (Z 5) 12 8856 = true := by decide +kernel
theorem h_5_8868_12 : span (Z 5) 12 8868 = true := by decide +kernel
theorem h_5_8880_12 : span (Z 5) 12 8880 = true := by decide +kernel
theorem h_5_8892_12 : span (Z 5) 12 8892 = true := by decide +kernel
theorem h_5_8904_12 : span (Z 5) 12 8904 = true := by decide +kernel
theorem h_5_8916_12 : span (Z 5) 12 8916 = true := by decide +kernel
theorem h_5_8928_12 : span (Z 5) 12 8928 = true := by decide +kernel
theorem h_5_8940_12 : span (Z 5) 12 8940 = true := by decide +kernel
theorem h_5_8952_12 : span (Z 5) 12 8952 = true := by decide +kernel
theorem h_5_8964_12 : span (Z 5) 12 8964 = true := by decide +kernel
theorem h_5_8976_12 : span (Z 5) 12 8976 = true := by decide +kernel
theorem h_5_8988_12 : span (Z 5) 12 8988 = true := by decide +kernel
theorem h_5_9000_12 : span (Z 5) 12 9000 = true := by decide +kernel
theorem h_5_9012_12 : span (Z 5) 12 9012 = true := by decide +kernel
theorem h_5_9024_12 : span (Z 5) 12 9024 = true := by decide +kernel
theorem h_5_9036_12 : span (Z 5) 12 9036 = true := by decide +kernel
theorem h_5_9048_12 : span (Z 5) 12 9048 = true := by decide +kernel
theorem h_5_9060_12 : span (Z 5) 12 9060 = true := by decide +kernel
theorem h_5_9072_12 : span (Z 5) 12 9072 = true := by decide +kernel
theorem h_5_9084_12 : span (Z 5) 12 9084 = true := by decide +kernel
theorem h_5_9096_12 : span (Z 5) 12 9096 = true := by decide +kernel
theorem h_5_9108_12 : span (Z 5) 12 9108 = true := by decide +kernel
theorem h_5_9120_12 : span (Z 5) 12 9120 = true := by decide +kernel
theorem h_5_9132_12 : span (Z 5) 12 9132 = true := by decide +kernel
theorem h_5_9144_12 : span (Z 5) 12 9144 = true := by decide +kernel
theorem h_5_9156_12 : span (Z 5) 12 9156 = true := by decide +kernel
theorem h_5_9168_12 : span (Z 5) 12 9168 = true := by decide +kernel
theorem h_5_9180_12 : span (Z 5) 12 9180 = true := by decide +kernel
theorem h_5_9192_12 : span (Z 5) 12 9192 = true := by decide +kernel
theorem h_5_9204_12 : span (Z 5) 12 9204 = true := by decide +kernel
theorem h_5_9216_12 : span (Z 5) 12 9216 = true := by decide +kernel
theorem h_5_9228_12 : span (Z 5) 12 9228 = true := by decide +kernel
theorem h_5_9240_12 : span (Z 5) 12 9240 = true := by decide +kernel
theorem h_5_9252_12 : span (Z 5) 12 9252 = true := by decide +kernel
theorem h_5_9264_12 : span (Z 5) 12 9264 = true := by decide +kernel
theorem h_5_9276_12 : span (Z 5) 12 9276 = true := by decide +kernel
theorem h_5_9288_12 : span (Z 5) 12 9288 = true := by decide +kernel
theorem h_5_9300_12 : span (Z 5) 12 9300 = true := by decide +kernel
theorem h_5_9312_12 : span (Z 5) 12 9312 = true := by decide +kernel
theorem h_5_9324_12 : span (Z 5) 12 9324 = true := by decide +kernel
theorem h_5_9336_12 : span (Z 5) 12 9336 = true := by decide +kernel
theorem h_5_9348_12 : span (Z 5) 12 9348 = true := by decide +kernel
theorem h_5_9360_12 : span (Z 5) 12 9360 = true := by decide +kernel
theorem h_5_9372_12 : span (Z 5) 12 9372 = true := by decide +kernel
theorem h_5_9384_12 : span (Z 5) 12 9384 = true := by decide +kernel
theorem h_5_9396_12 : span (Z 5) 12 9396 = true := by decide +kernel
theorem h_5_9408_12 : span (Z 5) 12 9408 = true := by decide +kernel
theorem h_5_9420_12 : span (Z 5) 12 9420 = true := by decide +kernel
theorem h_5_9432_12 : span (Z 5) 12 9432 = true := by decide +kernel
theorem h_5_9444_12 : span (Z 5) 12 9444 = true := by decide +kernel
theorem h_5_9456_12 : span (Z 5) 12 9456 = true := by decide +kernel
theorem h_5_9468_12 : span (Z 5) 12 9468 = true := by decide +kernel
theorem h_5_9480_12 : span (Z 5) 12 9480 = true := by decide +kernel
theorem h_5_9492_12 : span (Z 5) 12 9492 = true := by decide +kernel
theorem h_5_9504_12 : span (Z 5) 12 9504 = true := by decide +kernel
theorem h_5_9516_12 : span (Z 5) 12 9516 = true := by decide +kernel
theorem h_5_9528_12 : span (Z 5) 12 9528 = true := by decide +kernel
theorem h_5_9540_12 : span (Z 5) 12 9540 = true := by decide +kernel
theorem h_5_9552_12 : span (Z 5) 12 9552 = true := by decide +kernel
theorem h_5_9564_12 : span (Z 5) 12 9564 = true := by decide +kernel
theorem h_5_9576_12 : span (Z 5) 12 9576 = true := by decide +kernel
theorem h_5_9588_12 : span (Z 5) 12 9588 = true := by decide +kernel
theorem h_5_9600_12 : span (Z 5) 12 9600 = true := by decide +kernel
theorem h_5_9612_12 : span (Z 5) 12 9612 = true := by decide +kernel
theorem h_5_9624_12 : span (Z 5) 12 9624 = true := by decide +kernel
theorem h_5_9636_12 : span (Z 5) 12 9636 = true := by decide +kernel
theorem h_5_9648_12 : span (Z 5) 12 9648 = true := by decide +kernel
theorem h_5_9660_12 : span (Z 5) 12 9660 = true := by decide +kernel
theorem h_5_9672_12 : span (Z 5) 12 9672 = true := by decide +kernel
theorem h_5_9684_12 : span (Z 5) 12 9684 = true := by decide +kernel
theorem h_5_9696_12 : span (Z 5) 12 9696 = true := by decide +kernel
theorem h_5_9708_12 : span (Z 5) 12 9708 = true := by decide +kernel
theorem h_5_9720_12 : span (Z 5) 12 9720 = true := by decide +kernel
theorem h_5_9732_12 : span (Z 5) 12 9732 = true := by decide +kernel
theorem h_5_9744_12 : span (Z 5) 12 9744 = true := by decide +kernel
theorem h_5_9756_5 : span (Z 5) 5 9756 = true := by decide +kernel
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
theorem j_5_2232_24 : span (Z 5) 24 2232 = true := @span_join (Z 5) 12 2232 12 h_5_2232_12 h_5_2244_12
theorem j_5_2256_24 : span (Z 5) 24 2256 = true := @span_join (Z 5) 12 2256 12 h_5_2256_12 h_5_2268_12
theorem j_5_2280_24 : span (Z 5) 24 2280 = true := @span_join (Z 5) 12 2280 12 h_5_2280_12 h_5_2292_12
theorem j_5_2304_24 : span (Z 5) 24 2304 = true := @span_join (Z 5) 12 2304 12 h_5_2304_12 h_5_2316_12
theorem j_5_2328_24 : span (Z 5) 24 2328 = true := @span_join (Z 5) 12 2328 12 h_5_2328_12 h_5_2340_12
theorem j_5_2352_24 : span (Z 5) 24 2352 = true := @span_join (Z 5) 12 2352 12 h_5_2352_12 h_5_2364_12
theorem j_5_2376_24 : span (Z 5) 24 2376 = true := @span_join (Z 5) 12 2376 12 h_5_2376_12 h_5_2388_12
theorem j_5_2400_24 : span (Z 5) 24 2400 = true := @span_join (Z 5) 12 2400 12 h_5_2400_12 h_5_2412_12
theorem j_5_2424_24 : span (Z 5) 24 2424 = true := @span_join (Z 5) 12 2424 12 h_5_2424_12 h_5_2436_12
theorem j_5_2448_24 : span (Z 5) 24 2448 = true := @span_join (Z 5) 12 2448 12 h_5_2448_12 h_5_2460_12
theorem j_5_2472_24 : span (Z 5) 24 2472 = true := @span_join (Z 5) 12 2472 12 h_5_2472_12 h_5_2484_12
theorem j_5_2496_24 : span (Z 5) 24 2496 = true := @span_join (Z 5) 12 2496 12 h_5_2496_12 h_5_2508_12
theorem j_5_2520_24 : span (Z 5) 24 2520 = true := @span_join (Z 5) 12 2520 12 h_5_2520_12 h_5_2532_12
theorem j_5_2544_24 : span (Z 5) 24 2544 = true := @span_join (Z 5) 12 2544 12 h_5_2544_12 h_5_2556_12
theorem j_5_2568_24 : span (Z 5) 24 2568 = true := @span_join (Z 5) 12 2568 12 h_5_2568_12 h_5_2580_12
theorem j_5_2592_24 : span (Z 5) 24 2592 = true := @span_join (Z 5) 12 2592 12 h_5_2592_12 h_5_2604_12
theorem j_5_2616_24 : span (Z 5) 24 2616 = true := @span_join (Z 5) 12 2616 12 h_5_2616_12 h_5_2628_12
theorem j_5_2640_24 : span (Z 5) 24 2640 = true := @span_join (Z 5) 12 2640 12 h_5_2640_12 h_5_2652_12
theorem j_5_2664_24 : span (Z 5) 24 2664 = true := @span_join (Z 5) 12 2664 12 h_5_2664_12 h_5_2676_12
theorem j_5_2688_24 : span (Z 5) 24 2688 = true := @span_join (Z 5) 12 2688 12 h_5_2688_12 h_5_2700_12
theorem j_5_2712_24 : span (Z 5) 24 2712 = true := @span_join (Z 5) 12 2712 12 h_5_2712_12 h_5_2724_12
theorem j_5_2736_24 : span (Z 5) 24 2736 = true := @span_join (Z 5) 12 2736 12 h_5_2736_12 h_5_2748_12
theorem j_5_2760_24 : span (Z 5) 24 2760 = true := @span_join (Z 5) 12 2760 12 h_5_2760_12 h_5_2772_12
theorem j_5_2784_24 : span (Z 5) 24 2784 = true := @span_join (Z 5) 12 2784 12 h_5_2784_12 h_5_2796_12
theorem j_5_2808_24 : span (Z 5) 24 2808 = true := @span_join (Z 5) 12 2808 12 h_5_2808_12 h_5_2820_12
theorem j_5_2832_24 : span (Z 5) 24 2832 = true := @span_join (Z 5) 12 2832 12 h_5_2832_12 h_5_2844_12
theorem j_5_2856_24 : span (Z 5) 24 2856 = true := @span_join (Z 5) 12 2856 12 h_5_2856_12 h_5_2868_12
theorem j_5_2880_24 : span (Z 5) 24 2880 = true := @span_join (Z 5) 12 2880 12 h_5_2880_12 h_5_2892_12
theorem j_5_2904_24 : span (Z 5) 24 2904 = true := @span_join (Z 5) 12 2904 12 h_5_2904_12 h_5_2916_12
theorem j_5_2928_24 : span (Z 5) 24 2928 = true := @span_join (Z 5) 12 2928 12 h_5_2928_12 h_5_2940_12
theorem j_5_2952_24 : span (Z 5) 24 2952 = true := @span_join (Z 5) 12 2952 12 h_5_2952_12 h_5_2964_12
theorem j_5_2976_24 : span (Z 5) 24 2976 = true := @span_join (Z 5) 12 2976 12 h_5_2976_12 h_5_2988_12
theorem j_5_3000_24 : span (Z 5) 24 3000 = true := @span_join (Z 5) 12 3000 12 h_5_3000_12 h_5_3012_12
theorem j_5_3024_24 : span (Z 5) 24 3024 = true := @span_join (Z 5) 12 3024 12 h_5_3024_12 h_5_3036_12
theorem j_5_3048_24 : span (Z 5) 24 3048 = true := @span_join (Z 5) 12 3048 12 h_5_3048_12 h_5_3060_12
theorem j_5_3072_24 : span (Z 5) 24 3072 = true := @span_join (Z 5) 12 3072 12 h_5_3072_12 h_5_3084_12
theorem j_5_3096_24 : span (Z 5) 24 3096 = true := @span_join (Z 5) 12 3096 12 h_5_3096_12 h_5_3108_12
theorem j_5_3120_24 : span (Z 5) 24 3120 = true := @span_join (Z 5) 12 3120 12 h_5_3120_12 h_5_3132_12
theorem j_5_3144_24 : span (Z 5) 24 3144 = true := @span_join (Z 5) 12 3144 12 h_5_3144_12 h_5_3156_12
theorem j_5_3168_24 : span (Z 5) 24 3168 = true := @span_join (Z 5) 12 3168 12 h_5_3168_12 h_5_3180_12
theorem j_5_3192_24 : span (Z 5) 24 3192 = true := @span_join (Z 5) 12 3192 12 h_5_3192_12 h_5_3204_12
theorem j_5_3216_24 : span (Z 5) 24 3216 = true := @span_join (Z 5) 12 3216 12 h_5_3216_12 h_5_3228_12
theorem j_5_3240_24 : span (Z 5) 24 3240 = true := @span_join (Z 5) 12 3240 12 h_5_3240_12 h_5_3252_12
theorem j_5_3264_24 : span (Z 5) 24 3264 = true := @span_join (Z 5) 12 3264 12 h_5_3264_12 h_5_3276_12
theorem j_5_3288_24 : span (Z 5) 24 3288 = true := @span_join (Z 5) 12 3288 12 h_5_3288_12 h_5_3300_12
theorem j_5_3312_24 : span (Z 5) 24 3312 = true := @span_join (Z 5) 12 3312 12 h_5_3312_12 h_5_3324_12
theorem j_5_3336_24 : span (Z 5) 24 3336 = true := @span_join (Z 5) 12 3336 12 h_5_3336_12 h_5_3348_12
theorem j_5_3360_24 : span (Z 5) 24 3360 = true := @span_join (Z 5) 12 3360 12 h_5_3360_12 h_5_3372_12
theorem j_5_3384_24 : span (Z 5) 24 3384 = true := @span_join (Z 5) 12 3384 12 h_5_3384_12 h_5_3396_12
theorem j_5_3408_24 : span (Z 5) 24 3408 = true := @span_join (Z 5) 12 3408 12 h_5_3408_12 h_5_3420_12
theorem j_5_3432_24 : span (Z 5) 24 3432 = true := @span_join (Z 5) 12 3432 12 h_5_3432_12 h_5_3444_12
theorem j_5_3456_24 : span (Z 5) 24 3456 = true := @span_join (Z 5) 12 3456 12 h_5_3456_12 h_5_3468_12
theorem j_5_3480_24 : span (Z 5) 24 3480 = true := @span_join (Z 5) 12 3480 12 h_5_3480_12 h_5_3492_12
theorem j_5_3504_24 : span (Z 5) 24 3504 = true := @span_join (Z 5) 12 3504 12 h_5_3504_12 h_5_3516_12
theorem j_5_3528_24 : span (Z 5) 24 3528 = true := @span_join (Z 5) 12 3528 12 h_5_3528_12 h_5_3540_12
theorem j_5_3552_24 : span (Z 5) 24 3552 = true := @span_join (Z 5) 12 3552 12 h_5_3552_12 h_5_3564_12
theorem j_5_3576_24 : span (Z 5) 24 3576 = true := @span_join (Z 5) 12 3576 12 h_5_3576_12 h_5_3588_12
theorem j_5_3600_24 : span (Z 5) 24 3600 = true := @span_join (Z 5) 12 3600 12 h_5_3600_12 h_5_3612_12
theorem j_5_3624_24 : span (Z 5) 24 3624 = true := @span_join (Z 5) 12 3624 12 h_5_3624_12 h_5_3636_12
theorem j_5_3648_24 : span (Z 5) 24 3648 = true := @span_join (Z 5) 12 3648 12 h_5_3648_12 h_5_3660_12
theorem j_5_3672_24 : span (Z 5) 24 3672 = true := @span_join (Z 5) 12 3672 12 h_5_3672_12 h_5_3684_12
theorem j_5_3696_24 : span (Z 5) 24 3696 = true := @span_join (Z 5) 12 3696 12 h_5_3696_12 h_5_3708_12
theorem j_5_3720_24 : span (Z 5) 24 3720 = true := @span_join (Z 5) 12 3720 12 h_5_3720_12 h_5_3732_12
theorem j_5_3744_24 : span (Z 5) 24 3744 = true := @span_join (Z 5) 12 3744 12 h_5_3744_12 h_5_3756_12
theorem j_5_3768_24 : span (Z 5) 24 3768 = true := @span_join (Z 5) 12 3768 12 h_5_3768_12 h_5_3780_12
theorem j_5_3792_24 : span (Z 5) 24 3792 = true := @span_join (Z 5) 12 3792 12 h_5_3792_12 h_5_3804_12
theorem j_5_3816_24 : span (Z 5) 24 3816 = true := @span_join (Z 5) 12 3816 12 h_5_3816_12 h_5_3828_12
theorem j_5_3840_24 : span (Z 5) 24 3840 = true := @span_join (Z 5) 12 3840 12 h_5_3840_12 h_5_3852_12
theorem j_5_3864_24 : span (Z 5) 24 3864 = true := @span_join (Z 5) 12 3864 12 h_5_3864_12 h_5_3876_12
theorem j_5_3888_24 : span (Z 5) 24 3888 = true := @span_join (Z 5) 12 3888 12 h_5_3888_12 h_5_3900_12
theorem j_5_3912_24 : span (Z 5) 24 3912 = true := @span_join (Z 5) 12 3912 12 h_5_3912_12 h_5_3924_12
theorem j_5_3936_24 : span (Z 5) 24 3936 = true := @span_join (Z 5) 12 3936 12 h_5_3936_12 h_5_3948_12
theorem j_5_3960_24 : span (Z 5) 24 3960 = true := @span_join (Z 5) 12 3960 12 h_5_3960_12 h_5_3972_12
theorem j_5_3984_24 : span (Z 5) 24 3984 = true := @span_join (Z 5) 12 3984 12 h_5_3984_12 h_5_3996_12
theorem j_5_4008_24 : span (Z 5) 24 4008 = true := @span_join (Z 5) 12 4008 12 h_5_4008_12 h_5_4020_12
theorem j_5_4032_24 : span (Z 5) 24 4032 = true := @span_join (Z 5) 12 4032 12 h_5_4032_12 h_5_4044_12
theorem j_5_4056_24 : span (Z 5) 24 4056 = true := @span_join (Z 5) 12 4056 12 h_5_4056_12 h_5_4068_12
theorem j_5_4080_24 : span (Z 5) 24 4080 = true := @span_join (Z 5) 12 4080 12 h_5_4080_12 h_5_4092_12
theorem j_5_4104_24 : span (Z 5) 24 4104 = true := @span_join (Z 5) 12 4104 12 h_5_4104_12 h_5_4116_12
theorem j_5_4128_24 : span (Z 5) 24 4128 = true := @span_join (Z 5) 12 4128 12 h_5_4128_12 h_5_4140_12
theorem j_5_4152_24 : span (Z 5) 24 4152 = true := @span_join (Z 5) 12 4152 12 h_5_4152_12 h_5_4164_12
theorem j_5_4176_24 : span (Z 5) 24 4176 = true := @span_join (Z 5) 12 4176 12 h_5_4176_12 h_5_4188_12
theorem j_5_4200_24 : span (Z 5) 24 4200 = true := @span_join (Z 5) 12 4200 12 h_5_4200_12 h_5_4212_12
theorem j_5_4224_24 : span (Z 5) 24 4224 = true := @span_join (Z 5) 12 4224 12 h_5_4224_12 h_5_4236_12
theorem j_5_4248_24 : span (Z 5) 24 4248 = true := @span_join (Z 5) 12 4248 12 h_5_4248_12 h_5_4260_12
theorem j_5_4272_24 : span (Z 5) 24 4272 = true := @span_join (Z 5) 12 4272 12 h_5_4272_12 h_5_4284_12
theorem j_5_4296_24 : span (Z 5) 24 4296 = true := @span_join (Z 5) 12 4296 12 h_5_4296_12 h_5_4308_12
theorem j_5_4320_24 : span (Z 5) 24 4320 = true := @span_join (Z 5) 12 4320 12 h_5_4320_12 h_5_4332_12
theorem j_5_4344_24 : span (Z 5) 24 4344 = true := @span_join (Z 5) 12 4344 12 h_5_4344_12 h_5_4356_12
theorem j_5_4368_24 : span (Z 5) 24 4368 = true := @span_join (Z 5) 12 4368 12 h_5_4368_12 h_5_4380_12
theorem j_5_4392_24 : span (Z 5) 24 4392 = true := @span_join (Z 5) 12 4392 12 h_5_4392_12 h_5_4404_12
theorem j_5_4416_24 : span (Z 5) 24 4416 = true := @span_join (Z 5) 12 4416 12 h_5_4416_12 h_5_4428_12
theorem j_5_4440_24 : span (Z 5) 24 4440 = true := @span_join (Z 5) 12 4440 12 h_5_4440_12 h_5_4452_12
theorem j_5_4464_24 : span (Z 5) 24 4464 = true := @span_join (Z 5) 12 4464 12 h_5_4464_12 h_5_4476_12
theorem j_5_4488_24 : span (Z 5) 24 4488 = true := @span_join (Z 5) 12 4488 12 h_5_4488_12 h_5_4500_12
theorem j_5_4512_24 : span (Z 5) 24 4512 = true := @span_join (Z 5) 12 4512 12 h_5_4512_12 h_5_4524_12
theorem j_5_4536_24 : span (Z 5) 24 4536 = true := @span_join (Z 5) 12 4536 12 h_5_4536_12 h_5_4548_12
theorem j_5_4560_24 : span (Z 5) 24 4560 = true := @span_join (Z 5) 12 4560 12 h_5_4560_12 h_5_4572_12
theorem j_5_4584_24 : span (Z 5) 24 4584 = true := @span_join (Z 5) 12 4584 12 h_5_4584_12 h_5_4596_12
theorem j_5_4608_24 : span (Z 5) 24 4608 = true := @span_join (Z 5) 12 4608 12 h_5_4608_12 h_5_4620_12
theorem j_5_4632_24 : span (Z 5) 24 4632 = true := @span_join (Z 5) 12 4632 12 h_5_4632_12 h_5_4644_12
theorem j_5_4656_24 : span (Z 5) 24 4656 = true := @span_join (Z 5) 12 4656 12 h_5_4656_12 h_5_4668_12
theorem j_5_4680_24 : span (Z 5) 24 4680 = true := @span_join (Z 5) 12 4680 12 h_5_4680_12 h_5_4692_12
theorem j_5_4704_24 : span (Z 5) 24 4704 = true := @span_join (Z 5) 12 4704 12 h_5_4704_12 h_5_4716_12
theorem j_5_4728_24 : span (Z 5) 24 4728 = true := @span_join (Z 5) 12 4728 12 h_5_4728_12 h_5_4740_12
theorem j_5_4752_24 : span (Z 5) 24 4752 = true := @span_join (Z 5) 12 4752 12 h_5_4752_12 h_5_4764_12
theorem j_5_4776_24 : span (Z 5) 24 4776 = true := @span_join (Z 5) 12 4776 12 h_5_4776_12 h_5_4788_12
theorem j_5_4800_24 : span (Z 5) 24 4800 = true := @span_join (Z 5) 12 4800 12 h_5_4800_12 h_5_4812_12
theorem j_5_4824_24 : span (Z 5) 24 4824 = true := @span_join (Z 5) 12 4824 12 h_5_4824_12 h_5_4836_12
theorem j_5_4848_24 : span (Z 5) 24 4848 = true := @span_join (Z 5) 12 4848 12 h_5_4848_12 h_5_4860_12
theorem j_5_4872_24 : span (Z 5) 24 4872 = true := @span_join (Z 5) 12 4872 12 h_5_4872_12 h_5_4884_12
theorem j_5_4896_24 : span (Z 5) 24 4896 = true := @span_join (Z 5) 12 4896 12 h_5_4896_12 h_5_4908_12
theorem j_5_4920_24 : span (Z 5) 24 4920 = true := @span_join (Z 5) 12 4920 12 h_5_4920_12 h_5_4932_12
theorem j_5_4944_24 : span (Z 5) 24 4944 = true := @span_join (Z 5) 12 4944 12 h_5_4944_12 h_5_4956_12
theorem j_5_4968_24 : span (Z 5) 24 4968 = true := @span_join (Z 5) 12 4968 12 h_5_4968_12 h_5_4980_12
theorem j_5_4992_24 : span (Z 5) 24 4992 = true := @span_join (Z 5) 12 4992 12 h_5_4992_12 h_5_5004_12
theorem j_5_5016_24 : span (Z 5) 24 5016 = true := @span_join (Z 5) 12 5016 12 h_5_5016_12 h_5_5028_12
theorem j_5_5040_24 : span (Z 5) 24 5040 = true := @span_join (Z 5) 12 5040 12 h_5_5040_12 h_5_5052_12
theorem j_5_5064_24 : span (Z 5) 24 5064 = true := @span_join (Z 5) 12 5064 12 h_5_5064_12 h_5_5076_12
theorem j_5_5088_24 : span (Z 5) 24 5088 = true := @span_join (Z 5) 12 5088 12 h_5_5088_12 h_5_5100_12
theorem j_5_5112_24 : span (Z 5) 24 5112 = true := @span_join (Z 5) 12 5112 12 h_5_5112_12 h_5_5124_12
theorem j_5_5136_24 : span (Z 5) 24 5136 = true := @span_join (Z 5) 12 5136 12 h_5_5136_12 h_5_5148_12
theorem j_5_5160_24 : span (Z 5) 24 5160 = true := @span_join (Z 5) 12 5160 12 h_5_5160_12 h_5_5172_12
theorem j_5_5184_24 : span (Z 5) 24 5184 = true := @span_join (Z 5) 12 5184 12 h_5_5184_12 h_5_5196_12
theorem j_5_5208_24 : span (Z 5) 24 5208 = true := @span_join (Z 5) 12 5208 12 h_5_5208_12 h_5_5220_12
theorem j_5_5232_24 : span (Z 5) 24 5232 = true := @span_join (Z 5) 12 5232 12 h_5_5232_12 h_5_5244_12
theorem j_5_5256_24 : span (Z 5) 24 5256 = true := @span_join (Z 5) 12 5256 12 h_5_5256_12 h_5_5268_12
theorem j_5_5280_24 : span (Z 5) 24 5280 = true := @span_join (Z 5) 12 5280 12 h_5_5280_12 h_5_5292_12
theorem j_5_5304_24 : span (Z 5) 24 5304 = true := @span_join (Z 5) 12 5304 12 h_5_5304_12 h_5_5316_12
theorem j_5_5328_24 : span (Z 5) 24 5328 = true := @span_join (Z 5) 12 5328 12 h_5_5328_12 h_5_5340_12
theorem j_5_5352_24 : span (Z 5) 24 5352 = true := @span_join (Z 5) 12 5352 12 h_5_5352_12 h_5_5364_12
theorem j_5_5376_24 : span (Z 5) 24 5376 = true := @span_join (Z 5) 12 5376 12 h_5_5376_12 h_5_5388_12
theorem j_5_5400_24 : span (Z 5) 24 5400 = true := @span_join (Z 5) 12 5400 12 h_5_5400_12 h_5_5412_12
theorem j_5_5424_24 : span (Z 5) 24 5424 = true := @span_join (Z 5) 12 5424 12 h_5_5424_12 h_5_5436_12
theorem j_5_5448_24 : span (Z 5) 24 5448 = true := @span_join (Z 5) 12 5448 12 h_5_5448_12 h_5_5460_12
theorem j_5_5472_24 : span (Z 5) 24 5472 = true := @span_join (Z 5) 12 5472 12 h_5_5472_12 h_5_5484_12
theorem j_5_5496_24 : span (Z 5) 24 5496 = true := @span_join (Z 5) 12 5496 12 h_5_5496_12 h_5_5508_12
theorem j_5_5520_24 : span (Z 5) 24 5520 = true := @span_join (Z 5) 12 5520 12 h_5_5520_12 h_5_5532_12
theorem j_5_5544_24 : span (Z 5) 24 5544 = true := @span_join (Z 5) 12 5544 12 h_5_5544_12 h_5_5556_12
theorem j_5_5568_24 : span (Z 5) 24 5568 = true := @span_join (Z 5) 12 5568 12 h_5_5568_12 h_5_5580_12
theorem j_5_5592_24 : span (Z 5) 24 5592 = true := @span_join (Z 5) 12 5592 12 h_5_5592_12 h_5_5604_12
theorem j_5_5616_24 : span (Z 5) 24 5616 = true := @span_join (Z 5) 12 5616 12 h_5_5616_12 h_5_5628_12
theorem j_5_5640_24 : span (Z 5) 24 5640 = true := @span_join (Z 5) 12 5640 12 h_5_5640_12 h_5_5652_12
theorem j_5_5664_24 : span (Z 5) 24 5664 = true := @span_join (Z 5) 12 5664 12 h_5_5664_12 h_5_5676_12
theorem j_5_5688_24 : span (Z 5) 24 5688 = true := @span_join (Z 5) 12 5688 12 h_5_5688_12 h_5_5700_12
theorem j_5_5712_24 : span (Z 5) 24 5712 = true := @span_join (Z 5) 12 5712 12 h_5_5712_12 h_5_5724_12
theorem j_5_5736_24 : span (Z 5) 24 5736 = true := @span_join (Z 5) 12 5736 12 h_5_5736_12 h_5_5748_12
theorem j_5_5760_24 : span (Z 5) 24 5760 = true := @span_join (Z 5) 12 5760 12 h_5_5760_12 h_5_5772_12
theorem j_5_5784_24 : span (Z 5) 24 5784 = true := @span_join (Z 5) 12 5784 12 h_5_5784_12 h_5_5796_12
theorem j_5_5808_24 : span (Z 5) 24 5808 = true := @span_join (Z 5) 12 5808 12 h_5_5808_12 h_5_5820_12
theorem j_5_5832_24 : span (Z 5) 24 5832 = true := @span_join (Z 5) 12 5832 12 h_5_5832_12 h_5_5844_12
theorem j_5_5856_24 : span (Z 5) 24 5856 = true := @span_join (Z 5) 12 5856 12 h_5_5856_12 h_5_5868_12
theorem j_5_5880_24 : span (Z 5) 24 5880 = true := @span_join (Z 5) 12 5880 12 h_5_5880_12 h_5_5892_12
theorem j_5_5904_24 : span (Z 5) 24 5904 = true := @span_join (Z 5) 12 5904 12 h_5_5904_12 h_5_5916_12
theorem j_5_5928_24 : span (Z 5) 24 5928 = true := @span_join (Z 5) 12 5928 12 h_5_5928_12 h_5_5940_12
theorem j_5_5952_24 : span (Z 5) 24 5952 = true := @span_join (Z 5) 12 5952 12 h_5_5952_12 h_5_5964_12
theorem j_5_5976_24 : span (Z 5) 24 5976 = true := @span_join (Z 5) 12 5976 12 h_5_5976_12 h_5_5988_12
theorem j_5_6000_24 : span (Z 5) 24 6000 = true := @span_join (Z 5) 12 6000 12 h_5_6000_12 h_5_6012_12
theorem j_5_6024_24 : span (Z 5) 24 6024 = true := @span_join (Z 5) 12 6024 12 h_5_6024_12 h_5_6036_12
theorem j_5_6048_24 : span (Z 5) 24 6048 = true := @span_join (Z 5) 12 6048 12 h_5_6048_12 h_5_6060_12
theorem j_5_6072_24 : span (Z 5) 24 6072 = true := @span_join (Z 5) 12 6072 12 h_5_6072_12 h_5_6084_12
theorem j_5_6096_24 : span (Z 5) 24 6096 = true := @span_join (Z 5) 12 6096 12 h_5_6096_12 h_5_6108_12
theorem j_5_6120_24 : span (Z 5) 24 6120 = true := @span_join (Z 5) 12 6120 12 h_5_6120_12 h_5_6132_12
theorem j_5_6144_24 : span (Z 5) 24 6144 = true := @span_join (Z 5) 12 6144 12 h_5_6144_12 h_5_6156_12
theorem j_5_6168_24 : span (Z 5) 24 6168 = true := @span_join (Z 5) 12 6168 12 h_5_6168_12 h_5_6180_12
theorem j_5_6192_24 : span (Z 5) 24 6192 = true := @span_join (Z 5) 12 6192 12 h_5_6192_12 h_5_6204_12
theorem j_5_6216_24 : span (Z 5) 24 6216 = true := @span_join (Z 5) 12 6216 12 h_5_6216_12 h_5_6228_12
theorem j_5_6240_24 : span (Z 5) 24 6240 = true := @span_join (Z 5) 12 6240 12 h_5_6240_12 h_5_6252_12
theorem j_5_6264_24 : span (Z 5) 24 6264 = true := @span_join (Z 5) 12 6264 12 h_5_6264_12 h_5_6276_12
theorem j_5_6288_24 : span (Z 5) 24 6288 = true := @span_join (Z 5) 12 6288 12 h_5_6288_12 h_5_6300_12
theorem j_5_6312_24 : span (Z 5) 24 6312 = true := @span_join (Z 5) 12 6312 12 h_5_6312_12 h_5_6324_12
theorem j_5_6336_24 : span (Z 5) 24 6336 = true := @span_join (Z 5) 12 6336 12 h_5_6336_12 h_5_6348_12
theorem j_5_6360_24 : span (Z 5) 24 6360 = true := @span_join (Z 5) 12 6360 12 h_5_6360_12 h_5_6372_12
theorem j_5_6384_24 : span (Z 5) 24 6384 = true := @span_join (Z 5) 12 6384 12 h_5_6384_12 h_5_6396_12
theorem j_5_6408_24 : span (Z 5) 24 6408 = true := @span_join (Z 5) 12 6408 12 h_5_6408_12 h_5_6420_12
theorem j_5_6432_24 : span (Z 5) 24 6432 = true := @span_join (Z 5) 12 6432 12 h_5_6432_12 h_5_6444_12
theorem j_5_6456_24 : span (Z 5) 24 6456 = true := @span_join (Z 5) 12 6456 12 h_5_6456_12 h_5_6468_12
theorem j_5_6480_24 : span (Z 5) 24 6480 = true := @span_join (Z 5) 12 6480 12 h_5_6480_12 h_5_6492_12
theorem j_5_6504_24 : span (Z 5) 24 6504 = true := @span_join (Z 5) 12 6504 12 h_5_6504_12 h_5_6516_12
theorem j_5_6528_24 : span (Z 5) 24 6528 = true := @span_join (Z 5) 12 6528 12 h_5_6528_12 h_5_6540_12
theorem j_5_6552_24 : span (Z 5) 24 6552 = true := @span_join (Z 5) 12 6552 12 h_5_6552_12 h_5_6564_12
theorem j_5_6576_24 : span (Z 5) 24 6576 = true := @span_join (Z 5) 12 6576 12 h_5_6576_12 h_5_6588_12
theorem j_5_6600_24 : span (Z 5) 24 6600 = true := @span_join (Z 5) 12 6600 12 h_5_6600_12 h_5_6612_12
theorem j_5_6624_24 : span (Z 5) 24 6624 = true := @span_join (Z 5) 12 6624 12 h_5_6624_12 h_5_6636_12
theorem j_5_6648_24 : span (Z 5) 24 6648 = true := @span_join (Z 5) 12 6648 12 h_5_6648_12 h_5_6660_12
theorem j_5_6672_24 : span (Z 5) 24 6672 = true := @span_join (Z 5) 12 6672 12 h_5_6672_12 h_5_6684_12
theorem j_5_6696_24 : span (Z 5) 24 6696 = true := @span_join (Z 5) 12 6696 12 h_5_6696_12 h_5_6708_12
theorem j_5_6720_24 : span (Z 5) 24 6720 = true := @span_join (Z 5) 12 6720 12 h_5_6720_12 h_5_6732_12
theorem j_5_6744_24 : span (Z 5) 24 6744 = true := @span_join (Z 5) 12 6744 12 h_5_6744_12 h_5_6756_12
theorem j_5_6768_24 : span (Z 5) 24 6768 = true := @span_join (Z 5) 12 6768 12 h_5_6768_12 h_5_6780_12
theorem j_5_6792_24 : span (Z 5) 24 6792 = true := @span_join (Z 5) 12 6792 12 h_5_6792_12 h_5_6804_12
theorem j_5_6816_24 : span (Z 5) 24 6816 = true := @span_join (Z 5) 12 6816 12 h_5_6816_12 h_5_6828_12
theorem j_5_6840_24 : span (Z 5) 24 6840 = true := @span_join (Z 5) 12 6840 12 h_5_6840_12 h_5_6852_12
theorem j_5_6864_24 : span (Z 5) 24 6864 = true := @span_join (Z 5) 12 6864 12 h_5_6864_12 h_5_6876_12
theorem j_5_6888_24 : span (Z 5) 24 6888 = true := @span_join (Z 5) 12 6888 12 h_5_6888_12 h_5_6900_12
theorem j_5_6912_24 : span (Z 5) 24 6912 = true := @span_join (Z 5) 12 6912 12 h_5_6912_12 h_5_6924_12
theorem j_5_6936_24 : span (Z 5) 24 6936 = true := @span_join (Z 5) 12 6936 12 h_5_6936_12 h_5_6948_12
theorem j_5_6960_24 : span (Z 5) 24 6960 = true := @span_join (Z 5) 12 6960 12 h_5_6960_12 h_5_6972_12
theorem j_5_6984_24 : span (Z 5) 24 6984 = true := @span_join (Z 5) 12 6984 12 h_5_6984_12 h_5_6996_12
theorem j_5_7008_24 : span (Z 5) 24 7008 = true := @span_join (Z 5) 12 7008 12 h_5_7008_12 h_5_7020_12
theorem j_5_7032_24 : span (Z 5) 24 7032 = true := @span_join (Z 5) 12 7032 12 h_5_7032_12 h_5_7044_12
theorem j_5_7056_24 : span (Z 5) 24 7056 = true := @span_join (Z 5) 12 7056 12 h_5_7056_12 h_5_7068_12
theorem j_5_7080_24 : span (Z 5) 24 7080 = true := @span_join (Z 5) 12 7080 12 h_5_7080_12 h_5_7092_12
theorem j_5_7104_24 : span (Z 5) 24 7104 = true := @span_join (Z 5) 12 7104 12 h_5_7104_12 h_5_7116_12
theorem j_5_7128_24 : span (Z 5) 24 7128 = true := @span_join (Z 5) 12 7128 12 h_5_7128_12 h_5_7140_12
theorem j_5_7152_24 : span (Z 5) 24 7152 = true := @span_join (Z 5) 12 7152 12 h_5_7152_12 h_5_7164_12
theorem j_5_7176_24 : span (Z 5) 24 7176 = true := @span_join (Z 5) 12 7176 12 h_5_7176_12 h_5_7188_12
theorem j_5_7200_24 : span (Z 5) 24 7200 = true := @span_join (Z 5) 12 7200 12 h_5_7200_12 h_5_7212_12
theorem j_5_7224_24 : span (Z 5) 24 7224 = true := @span_join (Z 5) 12 7224 12 h_5_7224_12 h_5_7236_12
theorem j_5_7248_24 : span (Z 5) 24 7248 = true := @span_join (Z 5) 12 7248 12 h_5_7248_12 h_5_7260_12
theorem j_5_7272_24 : span (Z 5) 24 7272 = true := @span_join (Z 5) 12 7272 12 h_5_7272_12 h_5_7284_12
theorem j_5_7296_24 : span (Z 5) 24 7296 = true := @span_join (Z 5) 12 7296 12 h_5_7296_12 h_5_7308_12
theorem j_5_7320_24 : span (Z 5) 24 7320 = true := @span_join (Z 5) 12 7320 12 h_5_7320_12 h_5_7332_12
theorem j_5_7344_24 : span (Z 5) 24 7344 = true := @span_join (Z 5) 12 7344 12 h_5_7344_12 h_5_7356_12
theorem j_5_7368_24 : span (Z 5) 24 7368 = true := @span_join (Z 5) 12 7368 12 h_5_7368_12 h_5_7380_12
theorem j_5_7392_24 : span (Z 5) 24 7392 = true := @span_join (Z 5) 12 7392 12 h_5_7392_12 h_5_7404_12
theorem j_5_7416_24 : span (Z 5) 24 7416 = true := @span_join (Z 5) 12 7416 12 h_5_7416_12 h_5_7428_12
theorem j_5_7440_24 : span (Z 5) 24 7440 = true := @span_join (Z 5) 12 7440 12 h_5_7440_12 h_5_7452_12
theorem j_5_7464_24 : span (Z 5) 24 7464 = true := @span_join (Z 5) 12 7464 12 h_5_7464_12 h_5_7476_12
theorem j_5_7488_24 : span (Z 5) 24 7488 = true := @span_join (Z 5) 12 7488 12 h_5_7488_12 h_5_7500_12
theorem j_5_7512_24 : span (Z 5) 24 7512 = true := @span_join (Z 5) 12 7512 12 h_5_7512_12 h_5_7524_12
theorem j_5_7536_24 : span (Z 5) 24 7536 = true := @span_join (Z 5) 12 7536 12 h_5_7536_12 h_5_7548_12
theorem j_5_7560_24 : span (Z 5) 24 7560 = true := @span_join (Z 5) 12 7560 12 h_5_7560_12 h_5_7572_12
theorem j_5_7584_24 : span (Z 5) 24 7584 = true := @span_join (Z 5) 12 7584 12 h_5_7584_12 h_5_7596_12
theorem j_5_7608_24 : span (Z 5) 24 7608 = true := @span_join (Z 5) 12 7608 12 h_5_7608_12 h_5_7620_12
theorem j_5_7632_24 : span (Z 5) 24 7632 = true := @span_join (Z 5) 12 7632 12 h_5_7632_12 h_5_7644_12
theorem j_5_7656_24 : span (Z 5) 24 7656 = true := @span_join (Z 5) 12 7656 12 h_5_7656_12 h_5_7668_12
theorem j_5_7680_24 : span (Z 5) 24 7680 = true := @span_join (Z 5) 12 7680 12 h_5_7680_12 h_5_7692_12
theorem j_5_7704_24 : span (Z 5) 24 7704 = true := @span_join (Z 5) 12 7704 12 h_5_7704_12 h_5_7716_12
theorem j_5_7728_24 : span (Z 5) 24 7728 = true := @span_join (Z 5) 12 7728 12 h_5_7728_12 h_5_7740_12
theorem j_5_7752_24 : span (Z 5) 24 7752 = true := @span_join (Z 5) 12 7752 12 h_5_7752_12 h_5_7764_12
theorem j_5_7776_24 : span (Z 5) 24 7776 = true := @span_join (Z 5) 12 7776 12 h_5_7776_12 h_5_7788_12
theorem j_5_7800_24 : span (Z 5) 24 7800 = true := @span_join (Z 5) 12 7800 12 h_5_7800_12 h_5_7812_12
theorem j_5_7824_24 : span (Z 5) 24 7824 = true := @span_join (Z 5) 12 7824 12 h_5_7824_12 h_5_7836_12
theorem j_5_7848_24 : span (Z 5) 24 7848 = true := @span_join (Z 5) 12 7848 12 h_5_7848_12 h_5_7860_12
theorem j_5_7872_24 : span (Z 5) 24 7872 = true := @span_join (Z 5) 12 7872 12 h_5_7872_12 h_5_7884_12
theorem j_5_7896_24 : span (Z 5) 24 7896 = true := @span_join (Z 5) 12 7896 12 h_5_7896_12 h_5_7908_12
theorem j_5_7920_24 : span (Z 5) 24 7920 = true := @span_join (Z 5) 12 7920 12 h_5_7920_12 h_5_7932_12
theorem j_5_7944_24 : span (Z 5) 24 7944 = true := @span_join (Z 5) 12 7944 12 h_5_7944_12 h_5_7956_12
theorem j_5_7968_24 : span (Z 5) 24 7968 = true := @span_join (Z 5) 12 7968 12 h_5_7968_12 h_5_7980_12
theorem j_5_7992_24 : span (Z 5) 24 7992 = true := @span_join (Z 5) 12 7992 12 h_5_7992_12 h_5_8004_12
theorem j_5_8016_24 : span (Z 5) 24 8016 = true := @span_join (Z 5) 12 8016 12 h_5_8016_12 h_5_8028_12
theorem j_5_8040_24 : span (Z 5) 24 8040 = true := @span_join (Z 5) 12 8040 12 h_5_8040_12 h_5_8052_12
theorem j_5_8064_24 : span (Z 5) 24 8064 = true := @span_join (Z 5) 12 8064 12 h_5_8064_12 h_5_8076_12
theorem j_5_8088_24 : span (Z 5) 24 8088 = true := @span_join (Z 5) 12 8088 12 h_5_8088_12 h_5_8100_12
theorem j_5_8112_24 : span (Z 5) 24 8112 = true := @span_join (Z 5) 12 8112 12 h_5_8112_12 h_5_8124_12
theorem j_5_8136_24 : span (Z 5) 24 8136 = true := @span_join (Z 5) 12 8136 12 h_5_8136_12 h_5_8148_12
theorem j_5_8160_24 : span (Z 5) 24 8160 = true := @span_join (Z 5) 12 8160 12 h_5_8160_12 h_5_8172_12
theorem j_5_8184_24 : span (Z 5) 24 8184 = true := @span_join (Z 5) 12 8184 12 h_5_8184_12 h_5_8196_12
theorem j_5_8208_24 : span (Z 5) 24 8208 = true := @span_join (Z 5) 12 8208 12 h_5_8208_12 h_5_8220_12
theorem j_5_8232_24 : span (Z 5) 24 8232 = true := @span_join (Z 5) 12 8232 12 h_5_8232_12 h_5_8244_12
theorem j_5_8256_24 : span (Z 5) 24 8256 = true := @span_join (Z 5) 12 8256 12 h_5_8256_12 h_5_8268_12
theorem j_5_8280_24 : span (Z 5) 24 8280 = true := @span_join (Z 5) 12 8280 12 h_5_8280_12 h_5_8292_12
theorem j_5_8304_24 : span (Z 5) 24 8304 = true := @span_join (Z 5) 12 8304 12 h_5_8304_12 h_5_8316_12
theorem j_5_8328_24 : span (Z 5) 24 8328 = true := @span_join (Z 5) 12 8328 12 h_5_8328_12 h_5_8340_12
theorem j_5_8352_24 : span (Z 5) 24 8352 = true := @span_join (Z 5) 12 8352 12 h_5_8352_12 h_5_8364_12
theorem j_5_8376_24 : span (Z 5) 24 8376 = true := @span_join (Z 5) 12 8376 12 h_5_8376_12 h_5_8388_12
theorem j_5_8400_24 : span (Z 5) 24 8400 = true := @span_join (Z 5) 12 8400 12 h_5_8400_12 h_5_8412_12
theorem j_5_8424_24 : span (Z 5) 24 8424 = true := @span_join (Z 5) 12 8424 12 h_5_8424_12 h_5_8436_12
theorem j_5_8448_24 : span (Z 5) 24 8448 = true := @span_join (Z 5) 12 8448 12 h_5_8448_12 h_5_8460_12
theorem j_5_8472_24 : span (Z 5) 24 8472 = true := @span_join (Z 5) 12 8472 12 h_5_8472_12 h_5_8484_12
theorem j_5_8496_24 : span (Z 5) 24 8496 = true := @span_join (Z 5) 12 8496 12 h_5_8496_12 h_5_8508_12
theorem j_5_8520_24 : span (Z 5) 24 8520 = true := @span_join (Z 5) 12 8520 12 h_5_8520_12 h_5_8532_12
theorem j_5_8544_24 : span (Z 5) 24 8544 = true := @span_join (Z 5) 12 8544 12 h_5_8544_12 h_5_8556_12
theorem j_5_8568_24 : span (Z 5) 24 8568 = true := @span_join (Z 5) 12 8568 12 h_5_8568_12 h_5_8580_12
theorem j_5_8592_24 : span (Z 5) 24 8592 = true := @span_join (Z 5) 12 8592 12 h_5_8592_12 h_5_8604_12
theorem j_5_8616_24 : span (Z 5) 24 8616 = true := @span_join (Z 5) 12 8616 12 h_5_8616_12 h_5_8628_12
theorem j_5_8640_24 : span (Z 5) 24 8640 = true := @span_join (Z 5) 12 8640 12 h_5_8640_12 h_5_8652_12
theorem j_5_8664_24 : span (Z 5) 24 8664 = true := @span_join (Z 5) 12 8664 12 h_5_8664_12 h_5_8676_12
theorem j_5_8688_24 : span (Z 5) 24 8688 = true := @span_join (Z 5) 12 8688 12 h_5_8688_12 h_5_8700_12
theorem j_5_8712_24 : span (Z 5) 24 8712 = true := @span_join (Z 5) 12 8712 12 h_5_8712_12 h_5_8724_12
theorem j_5_8736_24 : span (Z 5) 24 8736 = true := @span_join (Z 5) 12 8736 12 h_5_8736_12 h_5_8748_12
theorem j_5_8760_24 : span (Z 5) 24 8760 = true := @span_join (Z 5) 12 8760 12 h_5_8760_12 h_5_8772_12
theorem j_5_8784_24 : span (Z 5) 24 8784 = true := @span_join (Z 5) 12 8784 12 h_5_8784_12 h_5_8796_12
theorem j_5_8808_24 : span (Z 5) 24 8808 = true := @span_join (Z 5) 12 8808 12 h_5_8808_12 h_5_8820_12
theorem j_5_8832_24 : span (Z 5) 24 8832 = true := @span_join (Z 5) 12 8832 12 h_5_8832_12 h_5_8844_12
theorem j_5_8856_24 : span (Z 5) 24 8856 = true := @span_join (Z 5) 12 8856 12 h_5_8856_12 h_5_8868_12
theorem j_5_8880_24 : span (Z 5) 24 8880 = true := @span_join (Z 5) 12 8880 12 h_5_8880_12 h_5_8892_12
theorem j_5_8904_24 : span (Z 5) 24 8904 = true := @span_join (Z 5) 12 8904 12 h_5_8904_12 h_5_8916_12
theorem j_5_8928_24 : span (Z 5) 24 8928 = true := @span_join (Z 5) 12 8928 12 h_5_8928_12 h_5_8940_12
theorem j_5_8952_24 : span (Z 5) 24 8952 = true := @span_join (Z 5) 12 8952 12 h_5_8952_12 h_5_8964_12
theorem j_5_8976_24 : span (Z 5) 24 8976 = true := @span_join (Z 5) 12 8976 12 h_5_8976_12 h_5_8988_12
theorem j_5_9000_24 : span (Z 5) 24 9000 = true := @span_join (Z 5) 12 9000 12 h_5_9000_12 h_5_9012_12
theorem j_5_9024_24 : span (Z 5) 24 9024 = true := @span_join (Z 5) 12 9024 12 h_5_9024_12 h_5_9036_12
theorem j_5_9048_24 : span (Z 5) 24 9048 = true := @span_join (Z 5) 12 9048 12 h_5_9048_12 h_5_9060_12
theorem j_5_9072_24 : span (Z 5) 24 9072 = true := @span_join (Z 5) 12 9072 12 h_5_9072_12 h_5_9084_12
theorem j_5_9096_24 : span (Z 5) 24 9096 = true := @span_join (Z 5) 12 9096 12 h_5_9096_12 h_5_9108_12
theorem j_5_9120_24 : span (Z 5) 24 9120 = true := @span_join (Z 5) 12 9120 12 h_5_9120_12 h_5_9132_12
theorem j_5_9144_24 : span (Z 5) 24 9144 = true := @span_join (Z 5) 12 9144 12 h_5_9144_12 h_5_9156_12
theorem j_5_9168_24 : span (Z 5) 24 9168 = true := @span_join (Z 5) 12 9168 12 h_5_9168_12 h_5_9180_12
theorem j_5_9192_24 : span (Z 5) 24 9192 = true := @span_join (Z 5) 12 9192 12 h_5_9192_12 h_5_9204_12
theorem j_5_9216_24 : span (Z 5) 24 9216 = true := @span_join (Z 5) 12 9216 12 h_5_9216_12 h_5_9228_12
theorem j_5_9240_24 : span (Z 5) 24 9240 = true := @span_join (Z 5) 12 9240 12 h_5_9240_12 h_5_9252_12
theorem j_5_9264_24 : span (Z 5) 24 9264 = true := @span_join (Z 5) 12 9264 12 h_5_9264_12 h_5_9276_12
theorem j_5_9288_24 : span (Z 5) 24 9288 = true := @span_join (Z 5) 12 9288 12 h_5_9288_12 h_5_9300_12
theorem j_5_9312_24 : span (Z 5) 24 9312 = true := @span_join (Z 5) 12 9312 12 h_5_9312_12 h_5_9324_12
theorem j_5_9336_24 : span (Z 5) 24 9336 = true := @span_join (Z 5) 12 9336 12 h_5_9336_12 h_5_9348_12
theorem j_5_9360_24 : span (Z 5) 24 9360 = true := @span_join (Z 5) 12 9360 12 h_5_9360_12 h_5_9372_12
theorem j_5_9384_24 : span (Z 5) 24 9384 = true := @span_join (Z 5) 12 9384 12 h_5_9384_12 h_5_9396_12
theorem j_5_9408_24 : span (Z 5) 24 9408 = true := @span_join (Z 5) 12 9408 12 h_5_9408_12 h_5_9420_12
theorem j_5_9432_24 : span (Z 5) 24 9432 = true := @span_join (Z 5) 12 9432 12 h_5_9432_12 h_5_9444_12
theorem j_5_9456_24 : span (Z 5) 24 9456 = true := @span_join (Z 5) 12 9456 12 h_5_9456_12 h_5_9468_12
theorem j_5_9480_24 : span (Z 5) 24 9480 = true := @span_join (Z 5) 12 9480 12 h_5_9480_12 h_5_9492_12
theorem j_5_9504_24 : span (Z 5) 24 9504 = true := @span_join (Z 5) 12 9504 12 h_5_9504_12 h_5_9516_12
theorem j_5_9528_24 : span (Z 5) 24 9528 = true := @span_join (Z 5) 12 9528 12 h_5_9528_12 h_5_9540_12
theorem j_5_9552_24 : span (Z 5) 24 9552 = true := @span_join (Z 5) 12 9552 12 h_5_9552_12 h_5_9564_12
theorem j_5_9576_24 : span (Z 5) 24 9576 = true := @span_join (Z 5) 12 9576 12 h_5_9576_12 h_5_9588_12
theorem j_5_9600_24 : span (Z 5) 24 9600 = true := @span_join (Z 5) 12 9600 12 h_5_9600_12 h_5_9612_12
theorem j_5_9624_24 : span (Z 5) 24 9624 = true := @span_join (Z 5) 12 9624 12 h_5_9624_12 h_5_9636_12
theorem j_5_9648_24 : span (Z 5) 24 9648 = true := @span_join (Z 5) 12 9648 12 h_5_9648_12 h_5_9660_12
theorem j_5_9672_24 : span (Z 5) 24 9672 = true := @span_join (Z 5) 12 9672 12 h_5_9672_12 h_5_9684_12
theorem j_5_9696_24 : span (Z 5) 24 9696 = true := @span_join (Z 5) 12 9696 12 h_5_9696_12 h_5_9708_12
theorem j_5_9720_24 : span (Z 5) 24 9720 = true := @span_join (Z 5) 12 9720 12 h_5_9720_12 h_5_9732_12
theorem j_5_9744_17 : span (Z 5) 17 9744 = true := @span_join (Z 5) 12 9744 5 h_5_9744_12 h_5_9756_5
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
theorem j_5_2208_48 : span (Z 5) 48 2208 = true := @span_join (Z 5) 24 2208 24 j_5_2208_24 j_5_2232_24
theorem j_5_2256_48 : span (Z 5) 48 2256 = true := @span_join (Z 5) 24 2256 24 j_5_2256_24 j_5_2280_24
theorem j_5_2304_48 : span (Z 5) 48 2304 = true := @span_join (Z 5) 24 2304 24 j_5_2304_24 j_5_2328_24
theorem j_5_2352_48 : span (Z 5) 48 2352 = true := @span_join (Z 5) 24 2352 24 j_5_2352_24 j_5_2376_24
theorem j_5_2400_48 : span (Z 5) 48 2400 = true := @span_join (Z 5) 24 2400 24 j_5_2400_24 j_5_2424_24
theorem j_5_2448_48 : span (Z 5) 48 2448 = true := @span_join (Z 5) 24 2448 24 j_5_2448_24 j_5_2472_24
theorem j_5_2496_48 : span (Z 5) 48 2496 = true := @span_join (Z 5) 24 2496 24 j_5_2496_24 j_5_2520_24
theorem j_5_2544_48 : span (Z 5) 48 2544 = true := @span_join (Z 5) 24 2544 24 j_5_2544_24 j_5_2568_24
theorem j_5_2592_48 : span (Z 5) 48 2592 = true := @span_join (Z 5) 24 2592 24 j_5_2592_24 j_5_2616_24
theorem j_5_2640_48 : span (Z 5) 48 2640 = true := @span_join (Z 5) 24 2640 24 j_5_2640_24 j_5_2664_24
theorem j_5_2688_48 : span (Z 5) 48 2688 = true := @span_join (Z 5) 24 2688 24 j_5_2688_24 j_5_2712_24
theorem j_5_2736_48 : span (Z 5) 48 2736 = true := @span_join (Z 5) 24 2736 24 j_5_2736_24 j_5_2760_24
theorem j_5_2784_48 : span (Z 5) 48 2784 = true := @span_join (Z 5) 24 2784 24 j_5_2784_24 j_5_2808_24
theorem j_5_2832_48 : span (Z 5) 48 2832 = true := @span_join (Z 5) 24 2832 24 j_5_2832_24 j_5_2856_24
theorem j_5_2880_48 : span (Z 5) 48 2880 = true := @span_join (Z 5) 24 2880 24 j_5_2880_24 j_5_2904_24
theorem j_5_2928_48 : span (Z 5) 48 2928 = true := @span_join (Z 5) 24 2928 24 j_5_2928_24 j_5_2952_24
theorem j_5_2976_48 : span (Z 5) 48 2976 = true := @span_join (Z 5) 24 2976 24 j_5_2976_24 j_5_3000_24
theorem j_5_3024_48 : span (Z 5) 48 3024 = true := @span_join (Z 5) 24 3024 24 j_5_3024_24 j_5_3048_24
theorem j_5_3072_48 : span (Z 5) 48 3072 = true := @span_join (Z 5) 24 3072 24 j_5_3072_24 j_5_3096_24
theorem j_5_3120_48 : span (Z 5) 48 3120 = true := @span_join (Z 5) 24 3120 24 j_5_3120_24 j_5_3144_24
theorem j_5_3168_48 : span (Z 5) 48 3168 = true := @span_join (Z 5) 24 3168 24 j_5_3168_24 j_5_3192_24
theorem j_5_3216_48 : span (Z 5) 48 3216 = true := @span_join (Z 5) 24 3216 24 j_5_3216_24 j_5_3240_24
theorem j_5_3264_48 : span (Z 5) 48 3264 = true := @span_join (Z 5) 24 3264 24 j_5_3264_24 j_5_3288_24
theorem j_5_3312_48 : span (Z 5) 48 3312 = true := @span_join (Z 5) 24 3312 24 j_5_3312_24 j_5_3336_24
theorem j_5_3360_48 : span (Z 5) 48 3360 = true := @span_join (Z 5) 24 3360 24 j_5_3360_24 j_5_3384_24
theorem j_5_3408_48 : span (Z 5) 48 3408 = true := @span_join (Z 5) 24 3408 24 j_5_3408_24 j_5_3432_24
theorem j_5_3456_48 : span (Z 5) 48 3456 = true := @span_join (Z 5) 24 3456 24 j_5_3456_24 j_5_3480_24
theorem j_5_3504_48 : span (Z 5) 48 3504 = true := @span_join (Z 5) 24 3504 24 j_5_3504_24 j_5_3528_24
theorem j_5_3552_48 : span (Z 5) 48 3552 = true := @span_join (Z 5) 24 3552 24 j_5_3552_24 j_5_3576_24
theorem j_5_3600_48 : span (Z 5) 48 3600 = true := @span_join (Z 5) 24 3600 24 j_5_3600_24 j_5_3624_24
theorem j_5_3648_48 : span (Z 5) 48 3648 = true := @span_join (Z 5) 24 3648 24 j_5_3648_24 j_5_3672_24
theorem j_5_3696_48 : span (Z 5) 48 3696 = true := @span_join (Z 5) 24 3696 24 j_5_3696_24 j_5_3720_24
theorem j_5_3744_48 : span (Z 5) 48 3744 = true := @span_join (Z 5) 24 3744 24 j_5_3744_24 j_5_3768_24
theorem j_5_3792_48 : span (Z 5) 48 3792 = true := @span_join (Z 5) 24 3792 24 j_5_3792_24 j_5_3816_24
theorem j_5_3840_48 : span (Z 5) 48 3840 = true := @span_join (Z 5) 24 3840 24 j_5_3840_24 j_5_3864_24
theorem j_5_3888_48 : span (Z 5) 48 3888 = true := @span_join (Z 5) 24 3888 24 j_5_3888_24 j_5_3912_24
theorem j_5_3936_48 : span (Z 5) 48 3936 = true := @span_join (Z 5) 24 3936 24 j_5_3936_24 j_5_3960_24
theorem j_5_3984_48 : span (Z 5) 48 3984 = true := @span_join (Z 5) 24 3984 24 j_5_3984_24 j_5_4008_24
theorem j_5_4032_48 : span (Z 5) 48 4032 = true := @span_join (Z 5) 24 4032 24 j_5_4032_24 j_5_4056_24
theorem j_5_4080_48 : span (Z 5) 48 4080 = true := @span_join (Z 5) 24 4080 24 j_5_4080_24 j_5_4104_24
theorem j_5_4128_48 : span (Z 5) 48 4128 = true := @span_join (Z 5) 24 4128 24 j_5_4128_24 j_5_4152_24
theorem j_5_4176_48 : span (Z 5) 48 4176 = true := @span_join (Z 5) 24 4176 24 j_5_4176_24 j_5_4200_24
theorem j_5_4224_48 : span (Z 5) 48 4224 = true := @span_join (Z 5) 24 4224 24 j_5_4224_24 j_5_4248_24
theorem j_5_4272_48 : span (Z 5) 48 4272 = true := @span_join (Z 5) 24 4272 24 j_5_4272_24 j_5_4296_24
theorem j_5_4320_48 : span (Z 5) 48 4320 = true := @span_join (Z 5) 24 4320 24 j_5_4320_24 j_5_4344_24
theorem j_5_4368_48 : span (Z 5) 48 4368 = true := @span_join (Z 5) 24 4368 24 j_5_4368_24 j_5_4392_24
theorem j_5_4416_48 : span (Z 5) 48 4416 = true := @span_join (Z 5) 24 4416 24 j_5_4416_24 j_5_4440_24
theorem j_5_4464_48 : span (Z 5) 48 4464 = true := @span_join (Z 5) 24 4464 24 j_5_4464_24 j_5_4488_24
theorem j_5_4512_48 : span (Z 5) 48 4512 = true := @span_join (Z 5) 24 4512 24 j_5_4512_24 j_5_4536_24
theorem j_5_4560_48 : span (Z 5) 48 4560 = true := @span_join (Z 5) 24 4560 24 j_5_4560_24 j_5_4584_24
theorem j_5_4608_48 : span (Z 5) 48 4608 = true := @span_join (Z 5) 24 4608 24 j_5_4608_24 j_5_4632_24
theorem j_5_4656_48 : span (Z 5) 48 4656 = true := @span_join (Z 5) 24 4656 24 j_5_4656_24 j_5_4680_24
theorem j_5_4704_48 : span (Z 5) 48 4704 = true := @span_join (Z 5) 24 4704 24 j_5_4704_24 j_5_4728_24
theorem j_5_4752_48 : span (Z 5) 48 4752 = true := @span_join (Z 5) 24 4752 24 j_5_4752_24 j_5_4776_24
theorem j_5_4800_48 : span (Z 5) 48 4800 = true := @span_join (Z 5) 24 4800 24 j_5_4800_24 j_5_4824_24
theorem j_5_4848_48 : span (Z 5) 48 4848 = true := @span_join (Z 5) 24 4848 24 j_5_4848_24 j_5_4872_24
theorem j_5_4896_48 : span (Z 5) 48 4896 = true := @span_join (Z 5) 24 4896 24 j_5_4896_24 j_5_4920_24
theorem j_5_4944_48 : span (Z 5) 48 4944 = true := @span_join (Z 5) 24 4944 24 j_5_4944_24 j_5_4968_24
theorem j_5_4992_48 : span (Z 5) 48 4992 = true := @span_join (Z 5) 24 4992 24 j_5_4992_24 j_5_5016_24
theorem j_5_5040_48 : span (Z 5) 48 5040 = true := @span_join (Z 5) 24 5040 24 j_5_5040_24 j_5_5064_24
theorem j_5_5088_48 : span (Z 5) 48 5088 = true := @span_join (Z 5) 24 5088 24 j_5_5088_24 j_5_5112_24
theorem j_5_5136_48 : span (Z 5) 48 5136 = true := @span_join (Z 5) 24 5136 24 j_5_5136_24 j_5_5160_24
theorem j_5_5184_48 : span (Z 5) 48 5184 = true := @span_join (Z 5) 24 5184 24 j_5_5184_24 j_5_5208_24
theorem j_5_5232_48 : span (Z 5) 48 5232 = true := @span_join (Z 5) 24 5232 24 j_5_5232_24 j_5_5256_24
theorem j_5_5280_48 : span (Z 5) 48 5280 = true := @span_join (Z 5) 24 5280 24 j_5_5280_24 j_5_5304_24
theorem j_5_5328_48 : span (Z 5) 48 5328 = true := @span_join (Z 5) 24 5328 24 j_5_5328_24 j_5_5352_24
theorem j_5_5376_48 : span (Z 5) 48 5376 = true := @span_join (Z 5) 24 5376 24 j_5_5376_24 j_5_5400_24
theorem j_5_5424_48 : span (Z 5) 48 5424 = true := @span_join (Z 5) 24 5424 24 j_5_5424_24 j_5_5448_24
theorem j_5_5472_48 : span (Z 5) 48 5472 = true := @span_join (Z 5) 24 5472 24 j_5_5472_24 j_5_5496_24
theorem j_5_5520_48 : span (Z 5) 48 5520 = true := @span_join (Z 5) 24 5520 24 j_5_5520_24 j_5_5544_24
theorem j_5_5568_48 : span (Z 5) 48 5568 = true := @span_join (Z 5) 24 5568 24 j_5_5568_24 j_5_5592_24
theorem j_5_5616_48 : span (Z 5) 48 5616 = true := @span_join (Z 5) 24 5616 24 j_5_5616_24 j_5_5640_24
theorem j_5_5664_48 : span (Z 5) 48 5664 = true := @span_join (Z 5) 24 5664 24 j_5_5664_24 j_5_5688_24
theorem j_5_5712_48 : span (Z 5) 48 5712 = true := @span_join (Z 5) 24 5712 24 j_5_5712_24 j_5_5736_24
theorem j_5_5760_48 : span (Z 5) 48 5760 = true := @span_join (Z 5) 24 5760 24 j_5_5760_24 j_5_5784_24
theorem j_5_5808_48 : span (Z 5) 48 5808 = true := @span_join (Z 5) 24 5808 24 j_5_5808_24 j_5_5832_24
theorem j_5_5856_48 : span (Z 5) 48 5856 = true := @span_join (Z 5) 24 5856 24 j_5_5856_24 j_5_5880_24
theorem j_5_5904_48 : span (Z 5) 48 5904 = true := @span_join (Z 5) 24 5904 24 j_5_5904_24 j_5_5928_24
theorem j_5_5952_48 : span (Z 5) 48 5952 = true := @span_join (Z 5) 24 5952 24 j_5_5952_24 j_5_5976_24
theorem j_5_6000_48 : span (Z 5) 48 6000 = true := @span_join (Z 5) 24 6000 24 j_5_6000_24 j_5_6024_24
theorem j_5_6048_48 : span (Z 5) 48 6048 = true := @span_join (Z 5) 24 6048 24 j_5_6048_24 j_5_6072_24
theorem j_5_6096_48 : span (Z 5) 48 6096 = true := @span_join (Z 5) 24 6096 24 j_5_6096_24 j_5_6120_24
theorem j_5_6144_48 : span (Z 5) 48 6144 = true := @span_join (Z 5) 24 6144 24 j_5_6144_24 j_5_6168_24
theorem j_5_6192_48 : span (Z 5) 48 6192 = true := @span_join (Z 5) 24 6192 24 j_5_6192_24 j_5_6216_24
theorem j_5_6240_48 : span (Z 5) 48 6240 = true := @span_join (Z 5) 24 6240 24 j_5_6240_24 j_5_6264_24
theorem j_5_6288_48 : span (Z 5) 48 6288 = true := @span_join (Z 5) 24 6288 24 j_5_6288_24 j_5_6312_24
theorem j_5_6336_48 : span (Z 5) 48 6336 = true := @span_join (Z 5) 24 6336 24 j_5_6336_24 j_5_6360_24
theorem j_5_6384_48 : span (Z 5) 48 6384 = true := @span_join (Z 5) 24 6384 24 j_5_6384_24 j_5_6408_24
theorem j_5_6432_48 : span (Z 5) 48 6432 = true := @span_join (Z 5) 24 6432 24 j_5_6432_24 j_5_6456_24
theorem j_5_6480_48 : span (Z 5) 48 6480 = true := @span_join (Z 5) 24 6480 24 j_5_6480_24 j_5_6504_24
theorem j_5_6528_48 : span (Z 5) 48 6528 = true := @span_join (Z 5) 24 6528 24 j_5_6528_24 j_5_6552_24
theorem j_5_6576_48 : span (Z 5) 48 6576 = true := @span_join (Z 5) 24 6576 24 j_5_6576_24 j_5_6600_24
theorem j_5_6624_48 : span (Z 5) 48 6624 = true := @span_join (Z 5) 24 6624 24 j_5_6624_24 j_5_6648_24
theorem j_5_6672_48 : span (Z 5) 48 6672 = true := @span_join (Z 5) 24 6672 24 j_5_6672_24 j_5_6696_24
theorem j_5_6720_48 : span (Z 5) 48 6720 = true := @span_join (Z 5) 24 6720 24 j_5_6720_24 j_5_6744_24
theorem j_5_6768_48 : span (Z 5) 48 6768 = true := @span_join (Z 5) 24 6768 24 j_5_6768_24 j_5_6792_24
theorem j_5_6816_48 : span (Z 5) 48 6816 = true := @span_join (Z 5) 24 6816 24 j_5_6816_24 j_5_6840_24
theorem j_5_6864_48 : span (Z 5) 48 6864 = true := @span_join (Z 5) 24 6864 24 j_5_6864_24 j_5_6888_24
theorem j_5_6912_48 : span (Z 5) 48 6912 = true := @span_join (Z 5) 24 6912 24 j_5_6912_24 j_5_6936_24
theorem j_5_6960_48 : span (Z 5) 48 6960 = true := @span_join (Z 5) 24 6960 24 j_5_6960_24 j_5_6984_24
theorem j_5_7008_48 : span (Z 5) 48 7008 = true := @span_join (Z 5) 24 7008 24 j_5_7008_24 j_5_7032_24
theorem j_5_7056_48 : span (Z 5) 48 7056 = true := @span_join (Z 5) 24 7056 24 j_5_7056_24 j_5_7080_24
theorem j_5_7104_48 : span (Z 5) 48 7104 = true := @span_join (Z 5) 24 7104 24 j_5_7104_24 j_5_7128_24
theorem j_5_7152_48 : span (Z 5) 48 7152 = true := @span_join (Z 5) 24 7152 24 j_5_7152_24 j_5_7176_24
theorem j_5_7200_48 : span (Z 5) 48 7200 = true := @span_join (Z 5) 24 7200 24 j_5_7200_24 j_5_7224_24
theorem j_5_7248_48 : span (Z 5) 48 7248 = true := @span_join (Z 5) 24 7248 24 j_5_7248_24 j_5_7272_24
theorem j_5_7296_48 : span (Z 5) 48 7296 = true := @span_join (Z 5) 24 7296 24 j_5_7296_24 j_5_7320_24
theorem j_5_7344_48 : span (Z 5) 48 7344 = true := @span_join (Z 5) 24 7344 24 j_5_7344_24 j_5_7368_24
theorem j_5_7392_48 : span (Z 5) 48 7392 = true := @span_join (Z 5) 24 7392 24 j_5_7392_24 j_5_7416_24
theorem j_5_7440_48 : span (Z 5) 48 7440 = true := @span_join (Z 5) 24 7440 24 j_5_7440_24 j_5_7464_24
theorem j_5_7488_48 : span (Z 5) 48 7488 = true := @span_join (Z 5) 24 7488 24 j_5_7488_24 j_5_7512_24
theorem j_5_7536_48 : span (Z 5) 48 7536 = true := @span_join (Z 5) 24 7536 24 j_5_7536_24 j_5_7560_24
theorem j_5_7584_48 : span (Z 5) 48 7584 = true := @span_join (Z 5) 24 7584 24 j_5_7584_24 j_5_7608_24
theorem j_5_7632_48 : span (Z 5) 48 7632 = true := @span_join (Z 5) 24 7632 24 j_5_7632_24 j_5_7656_24
theorem j_5_7680_48 : span (Z 5) 48 7680 = true := @span_join (Z 5) 24 7680 24 j_5_7680_24 j_5_7704_24
theorem j_5_7728_48 : span (Z 5) 48 7728 = true := @span_join (Z 5) 24 7728 24 j_5_7728_24 j_5_7752_24
theorem j_5_7776_48 : span (Z 5) 48 7776 = true := @span_join (Z 5) 24 7776 24 j_5_7776_24 j_5_7800_24
theorem j_5_7824_48 : span (Z 5) 48 7824 = true := @span_join (Z 5) 24 7824 24 j_5_7824_24 j_5_7848_24
theorem j_5_7872_48 : span (Z 5) 48 7872 = true := @span_join (Z 5) 24 7872 24 j_5_7872_24 j_5_7896_24
theorem j_5_7920_48 : span (Z 5) 48 7920 = true := @span_join (Z 5) 24 7920 24 j_5_7920_24 j_5_7944_24
theorem j_5_7968_48 : span (Z 5) 48 7968 = true := @span_join (Z 5) 24 7968 24 j_5_7968_24 j_5_7992_24
theorem j_5_8016_48 : span (Z 5) 48 8016 = true := @span_join (Z 5) 24 8016 24 j_5_8016_24 j_5_8040_24
theorem j_5_8064_48 : span (Z 5) 48 8064 = true := @span_join (Z 5) 24 8064 24 j_5_8064_24 j_5_8088_24
theorem j_5_8112_48 : span (Z 5) 48 8112 = true := @span_join (Z 5) 24 8112 24 j_5_8112_24 j_5_8136_24
theorem j_5_8160_48 : span (Z 5) 48 8160 = true := @span_join (Z 5) 24 8160 24 j_5_8160_24 j_5_8184_24
theorem j_5_8208_48 : span (Z 5) 48 8208 = true := @span_join (Z 5) 24 8208 24 j_5_8208_24 j_5_8232_24
theorem j_5_8256_48 : span (Z 5) 48 8256 = true := @span_join (Z 5) 24 8256 24 j_5_8256_24 j_5_8280_24
theorem j_5_8304_48 : span (Z 5) 48 8304 = true := @span_join (Z 5) 24 8304 24 j_5_8304_24 j_5_8328_24
theorem j_5_8352_48 : span (Z 5) 48 8352 = true := @span_join (Z 5) 24 8352 24 j_5_8352_24 j_5_8376_24
theorem j_5_8400_48 : span (Z 5) 48 8400 = true := @span_join (Z 5) 24 8400 24 j_5_8400_24 j_5_8424_24
theorem j_5_8448_48 : span (Z 5) 48 8448 = true := @span_join (Z 5) 24 8448 24 j_5_8448_24 j_5_8472_24
theorem j_5_8496_48 : span (Z 5) 48 8496 = true := @span_join (Z 5) 24 8496 24 j_5_8496_24 j_5_8520_24
theorem j_5_8544_48 : span (Z 5) 48 8544 = true := @span_join (Z 5) 24 8544 24 j_5_8544_24 j_5_8568_24
theorem j_5_8592_48 : span (Z 5) 48 8592 = true := @span_join (Z 5) 24 8592 24 j_5_8592_24 j_5_8616_24
theorem j_5_8640_48 : span (Z 5) 48 8640 = true := @span_join (Z 5) 24 8640 24 j_5_8640_24 j_5_8664_24
theorem j_5_8688_48 : span (Z 5) 48 8688 = true := @span_join (Z 5) 24 8688 24 j_5_8688_24 j_5_8712_24
theorem j_5_8736_48 : span (Z 5) 48 8736 = true := @span_join (Z 5) 24 8736 24 j_5_8736_24 j_5_8760_24
theorem j_5_8784_48 : span (Z 5) 48 8784 = true := @span_join (Z 5) 24 8784 24 j_5_8784_24 j_5_8808_24
theorem j_5_8832_48 : span (Z 5) 48 8832 = true := @span_join (Z 5) 24 8832 24 j_5_8832_24 j_5_8856_24
theorem j_5_8880_48 : span (Z 5) 48 8880 = true := @span_join (Z 5) 24 8880 24 j_5_8880_24 j_5_8904_24
theorem j_5_8928_48 : span (Z 5) 48 8928 = true := @span_join (Z 5) 24 8928 24 j_5_8928_24 j_5_8952_24
theorem j_5_8976_48 : span (Z 5) 48 8976 = true := @span_join (Z 5) 24 8976 24 j_5_8976_24 j_5_9000_24
theorem j_5_9024_48 : span (Z 5) 48 9024 = true := @span_join (Z 5) 24 9024 24 j_5_9024_24 j_5_9048_24
theorem j_5_9072_48 : span (Z 5) 48 9072 = true := @span_join (Z 5) 24 9072 24 j_5_9072_24 j_5_9096_24
theorem j_5_9120_48 : span (Z 5) 48 9120 = true := @span_join (Z 5) 24 9120 24 j_5_9120_24 j_5_9144_24
theorem j_5_9168_48 : span (Z 5) 48 9168 = true := @span_join (Z 5) 24 9168 24 j_5_9168_24 j_5_9192_24
theorem j_5_9216_48 : span (Z 5) 48 9216 = true := @span_join (Z 5) 24 9216 24 j_5_9216_24 j_5_9240_24
theorem j_5_9264_48 : span (Z 5) 48 9264 = true := @span_join (Z 5) 24 9264 24 j_5_9264_24 j_5_9288_24
theorem j_5_9312_48 : span (Z 5) 48 9312 = true := @span_join (Z 5) 24 9312 24 j_5_9312_24 j_5_9336_24
theorem j_5_9360_48 : span (Z 5) 48 9360 = true := @span_join (Z 5) 24 9360 24 j_5_9360_24 j_5_9384_24
theorem j_5_9408_48 : span (Z 5) 48 9408 = true := @span_join (Z 5) 24 9408 24 j_5_9408_24 j_5_9432_24
theorem j_5_9456_48 : span (Z 5) 48 9456 = true := @span_join (Z 5) 24 9456 24 j_5_9456_24 j_5_9480_24
theorem j_5_9504_48 : span (Z 5) 48 9504 = true := @span_join (Z 5) 24 9504 24 j_5_9504_24 j_5_9528_24
theorem j_5_9552_48 : span (Z 5) 48 9552 = true := @span_join (Z 5) 24 9552 24 j_5_9552_24 j_5_9576_24
theorem j_5_9600_48 : span (Z 5) 48 9600 = true := @span_join (Z 5) 24 9600 24 j_5_9600_24 j_5_9624_24
theorem j_5_9648_48 : span (Z 5) 48 9648 = true := @span_join (Z 5) 24 9648 24 j_5_9648_24 j_5_9672_24
theorem j_5_9696_48 : span (Z 5) 48 9696 = true := @span_join (Z 5) 24 9696 24 j_5_9696_24 j_5_9720_24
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
theorem j_5_2208_96 : span (Z 5) 96 2208 = true := @span_join (Z 5) 48 2208 48 j_5_2208_48 j_5_2256_48
theorem j_5_2304_96 : span (Z 5) 96 2304 = true := @span_join (Z 5) 48 2304 48 j_5_2304_48 j_5_2352_48
theorem j_5_2400_96 : span (Z 5) 96 2400 = true := @span_join (Z 5) 48 2400 48 j_5_2400_48 j_5_2448_48
theorem j_5_2496_96 : span (Z 5) 96 2496 = true := @span_join (Z 5) 48 2496 48 j_5_2496_48 j_5_2544_48
theorem j_5_2592_96 : span (Z 5) 96 2592 = true := @span_join (Z 5) 48 2592 48 j_5_2592_48 j_5_2640_48
theorem j_5_2688_96 : span (Z 5) 96 2688 = true := @span_join (Z 5) 48 2688 48 j_5_2688_48 j_5_2736_48
theorem j_5_2784_96 : span (Z 5) 96 2784 = true := @span_join (Z 5) 48 2784 48 j_5_2784_48 j_5_2832_48
theorem j_5_2880_96 : span (Z 5) 96 2880 = true := @span_join (Z 5) 48 2880 48 j_5_2880_48 j_5_2928_48
theorem j_5_2976_96 : span (Z 5) 96 2976 = true := @span_join (Z 5) 48 2976 48 j_5_2976_48 j_5_3024_48
theorem j_5_3072_96 : span (Z 5) 96 3072 = true := @span_join (Z 5) 48 3072 48 j_5_3072_48 j_5_3120_48
theorem j_5_3168_96 : span (Z 5) 96 3168 = true := @span_join (Z 5) 48 3168 48 j_5_3168_48 j_5_3216_48
theorem j_5_3264_96 : span (Z 5) 96 3264 = true := @span_join (Z 5) 48 3264 48 j_5_3264_48 j_5_3312_48
theorem j_5_3360_96 : span (Z 5) 96 3360 = true := @span_join (Z 5) 48 3360 48 j_5_3360_48 j_5_3408_48
theorem j_5_3456_96 : span (Z 5) 96 3456 = true := @span_join (Z 5) 48 3456 48 j_5_3456_48 j_5_3504_48
theorem j_5_3552_96 : span (Z 5) 96 3552 = true := @span_join (Z 5) 48 3552 48 j_5_3552_48 j_5_3600_48
theorem j_5_3648_96 : span (Z 5) 96 3648 = true := @span_join (Z 5) 48 3648 48 j_5_3648_48 j_5_3696_48
theorem j_5_3744_96 : span (Z 5) 96 3744 = true := @span_join (Z 5) 48 3744 48 j_5_3744_48 j_5_3792_48
theorem j_5_3840_96 : span (Z 5) 96 3840 = true := @span_join (Z 5) 48 3840 48 j_5_3840_48 j_5_3888_48
theorem j_5_3936_96 : span (Z 5) 96 3936 = true := @span_join (Z 5) 48 3936 48 j_5_3936_48 j_5_3984_48
theorem j_5_4032_96 : span (Z 5) 96 4032 = true := @span_join (Z 5) 48 4032 48 j_5_4032_48 j_5_4080_48
theorem j_5_4128_96 : span (Z 5) 96 4128 = true := @span_join (Z 5) 48 4128 48 j_5_4128_48 j_5_4176_48
theorem j_5_4224_96 : span (Z 5) 96 4224 = true := @span_join (Z 5) 48 4224 48 j_5_4224_48 j_5_4272_48
theorem j_5_4320_96 : span (Z 5) 96 4320 = true := @span_join (Z 5) 48 4320 48 j_5_4320_48 j_5_4368_48
theorem j_5_4416_96 : span (Z 5) 96 4416 = true := @span_join (Z 5) 48 4416 48 j_5_4416_48 j_5_4464_48
theorem j_5_4512_96 : span (Z 5) 96 4512 = true := @span_join (Z 5) 48 4512 48 j_5_4512_48 j_5_4560_48
theorem j_5_4608_96 : span (Z 5) 96 4608 = true := @span_join (Z 5) 48 4608 48 j_5_4608_48 j_5_4656_48
theorem j_5_4704_96 : span (Z 5) 96 4704 = true := @span_join (Z 5) 48 4704 48 j_5_4704_48 j_5_4752_48
theorem j_5_4800_96 : span (Z 5) 96 4800 = true := @span_join (Z 5) 48 4800 48 j_5_4800_48 j_5_4848_48
theorem j_5_4896_96 : span (Z 5) 96 4896 = true := @span_join (Z 5) 48 4896 48 j_5_4896_48 j_5_4944_48
theorem j_5_4992_96 : span (Z 5) 96 4992 = true := @span_join (Z 5) 48 4992 48 j_5_4992_48 j_5_5040_48
theorem j_5_5088_96 : span (Z 5) 96 5088 = true := @span_join (Z 5) 48 5088 48 j_5_5088_48 j_5_5136_48
theorem j_5_5184_96 : span (Z 5) 96 5184 = true := @span_join (Z 5) 48 5184 48 j_5_5184_48 j_5_5232_48
theorem j_5_5280_96 : span (Z 5) 96 5280 = true := @span_join (Z 5) 48 5280 48 j_5_5280_48 j_5_5328_48
theorem j_5_5376_96 : span (Z 5) 96 5376 = true := @span_join (Z 5) 48 5376 48 j_5_5376_48 j_5_5424_48
theorem j_5_5472_96 : span (Z 5) 96 5472 = true := @span_join (Z 5) 48 5472 48 j_5_5472_48 j_5_5520_48
theorem j_5_5568_96 : span (Z 5) 96 5568 = true := @span_join (Z 5) 48 5568 48 j_5_5568_48 j_5_5616_48
theorem j_5_5664_96 : span (Z 5) 96 5664 = true := @span_join (Z 5) 48 5664 48 j_5_5664_48 j_5_5712_48
theorem j_5_5760_96 : span (Z 5) 96 5760 = true := @span_join (Z 5) 48 5760 48 j_5_5760_48 j_5_5808_48
theorem j_5_5856_96 : span (Z 5) 96 5856 = true := @span_join (Z 5) 48 5856 48 j_5_5856_48 j_5_5904_48
theorem j_5_5952_96 : span (Z 5) 96 5952 = true := @span_join (Z 5) 48 5952 48 j_5_5952_48 j_5_6000_48
theorem j_5_6048_96 : span (Z 5) 96 6048 = true := @span_join (Z 5) 48 6048 48 j_5_6048_48 j_5_6096_48
theorem j_5_6144_96 : span (Z 5) 96 6144 = true := @span_join (Z 5) 48 6144 48 j_5_6144_48 j_5_6192_48
theorem j_5_6240_96 : span (Z 5) 96 6240 = true := @span_join (Z 5) 48 6240 48 j_5_6240_48 j_5_6288_48
theorem j_5_6336_96 : span (Z 5) 96 6336 = true := @span_join (Z 5) 48 6336 48 j_5_6336_48 j_5_6384_48
theorem j_5_6432_96 : span (Z 5) 96 6432 = true := @span_join (Z 5) 48 6432 48 j_5_6432_48 j_5_6480_48
theorem j_5_6528_96 : span (Z 5) 96 6528 = true := @span_join (Z 5) 48 6528 48 j_5_6528_48 j_5_6576_48
theorem j_5_6624_96 : span (Z 5) 96 6624 = true := @span_join (Z 5) 48 6624 48 j_5_6624_48 j_5_6672_48
theorem j_5_6720_96 : span (Z 5) 96 6720 = true := @span_join (Z 5) 48 6720 48 j_5_6720_48 j_5_6768_48
theorem j_5_6816_96 : span (Z 5) 96 6816 = true := @span_join (Z 5) 48 6816 48 j_5_6816_48 j_5_6864_48
theorem j_5_6912_96 : span (Z 5) 96 6912 = true := @span_join (Z 5) 48 6912 48 j_5_6912_48 j_5_6960_48
theorem j_5_7008_96 : span (Z 5) 96 7008 = true := @span_join (Z 5) 48 7008 48 j_5_7008_48 j_5_7056_48
theorem j_5_7104_96 : span (Z 5) 96 7104 = true := @span_join (Z 5) 48 7104 48 j_5_7104_48 j_5_7152_48
theorem j_5_7200_96 : span (Z 5) 96 7200 = true := @span_join (Z 5) 48 7200 48 j_5_7200_48 j_5_7248_48
theorem j_5_7296_96 : span (Z 5) 96 7296 = true := @span_join (Z 5) 48 7296 48 j_5_7296_48 j_5_7344_48
theorem j_5_7392_96 : span (Z 5) 96 7392 = true := @span_join (Z 5) 48 7392 48 j_5_7392_48 j_5_7440_48
theorem j_5_7488_96 : span (Z 5) 96 7488 = true := @span_join (Z 5) 48 7488 48 j_5_7488_48 j_5_7536_48
theorem j_5_7584_96 : span (Z 5) 96 7584 = true := @span_join (Z 5) 48 7584 48 j_5_7584_48 j_5_7632_48
theorem j_5_7680_96 : span (Z 5) 96 7680 = true := @span_join (Z 5) 48 7680 48 j_5_7680_48 j_5_7728_48
theorem j_5_7776_96 : span (Z 5) 96 7776 = true := @span_join (Z 5) 48 7776 48 j_5_7776_48 j_5_7824_48
theorem j_5_7872_96 : span (Z 5) 96 7872 = true := @span_join (Z 5) 48 7872 48 j_5_7872_48 j_5_7920_48
theorem j_5_7968_96 : span (Z 5) 96 7968 = true := @span_join (Z 5) 48 7968 48 j_5_7968_48 j_5_8016_48
theorem j_5_8064_96 : span (Z 5) 96 8064 = true := @span_join (Z 5) 48 8064 48 j_5_8064_48 j_5_8112_48
theorem j_5_8160_96 : span (Z 5) 96 8160 = true := @span_join (Z 5) 48 8160 48 j_5_8160_48 j_5_8208_48
theorem j_5_8256_96 : span (Z 5) 96 8256 = true := @span_join (Z 5) 48 8256 48 j_5_8256_48 j_5_8304_48
theorem j_5_8352_96 : span (Z 5) 96 8352 = true := @span_join (Z 5) 48 8352 48 j_5_8352_48 j_5_8400_48
theorem j_5_8448_96 : span (Z 5) 96 8448 = true := @span_join (Z 5) 48 8448 48 j_5_8448_48 j_5_8496_48
theorem j_5_8544_96 : span (Z 5) 96 8544 = true := @span_join (Z 5) 48 8544 48 j_5_8544_48 j_5_8592_48
theorem j_5_8640_96 : span (Z 5) 96 8640 = true := @span_join (Z 5) 48 8640 48 j_5_8640_48 j_5_8688_48
theorem j_5_8736_96 : span (Z 5) 96 8736 = true := @span_join (Z 5) 48 8736 48 j_5_8736_48 j_5_8784_48
theorem j_5_8832_96 : span (Z 5) 96 8832 = true := @span_join (Z 5) 48 8832 48 j_5_8832_48 j_5_8880_48
theorem j_5_8928_96 : span (Z 5) 96 8928 = true := @span_join (Z 5) 48 8928 48 j_5_8928_48 j_5_8976_48
theorem j_5_9024_96 : span (Z 5) 96 9024 = true := @span_join (Z 5) 48 9024 48 j_5_9024_48 j_5_9072_48
theorem j_5_9120_96 : span (Z 5) 96 9120 = true := @span_join (Z 5) 48 9120 48 j_5_9120_48 j_5_9168_48
theorem j_5_9216_96 : span (Z 5) 96 9216 = true := @span_join (Z 5) 48 9216 48 j_5_9216_48 j_5_9264_48
theorem j_5_9312_96 : span (Z 5) 96 9312 = true := @span_join (Z 5) 48 9312 48 j_5_9312_48 j_5_9360_48
theorem j_5_9408_96 : span (Z 5) 96 9408 = true := @span_join (Z 5) 48 9408 48 j_5_9408_48 j_5_9456_48
theorem j_5_9504_96 : span (Z 5) 96 9504 = true := @span_join (Z 5) 48 9504 48 j_5_9504_48 j_5_9552_48
theorem j_5_9600_96 : span (Z 5) 96 9600 = true := @span_join (Z 5) 48 9600 48 j_5_9600_48 j_5_9648_48
theorem j_5_9696_65 : span (Z 5) 65 9696 = true := @span_join (Z 5) 48 9696 17 j_5_9696_48 j_5_9744_17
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
theorem j_5_2112_192 : span (Z 5) 192 2112 = true := @span_join (Z 5) 96 2112 96 j_5_2112_96 j_5_2208_96
theorem j_5_2304_192 : span (Z 5) 192 2304 = true := @span_join (Z 5) 96 2304 96 j_5_2304_96 j_5_2400_96
theorem j_5_2496_192 : span (Z 5) 192 2496 = true := @span_join (Z 5) 96 2496 96 j_5_2496_96 j_5_2592_96
theorem j_5_2688_192 : span (Z 5) 192 2688 = true := @span_join (Z 5) 96 2688 96 j_5_2688_96 j_5_2784_96
theorem j_5_2880_192 : span (Z 5) 192 2880 = true := @span_join (Z 5) 96 2880 96 j_5_2880_96 j_5_2976_96
theorem j_5_3072_192 : span (Z 5) 192 3072 = true := @span_join (Z 5) 96 3072 96 j_5_3072_96 j_5_3168_96
theorem j_5_3264_192 : span (Z 5) 192 3264 = true := @span_join (Z 5) 96 3264 96 j_5_3264_96 j_5_3360_96
theorem j_5_3456_192 : span (Z 5) 192 3456 = true := @span_join (Z 5) 96 3456 96 j_5_3456_96 j_5_3552_96
theorem j_5_3648_192 : span (Z 5) 192 3648 = true := @span_join (Z 5) 96 3648 96 j_5_3648_96 j_5_3744_96
theorem j_5_3840_192 : span (Z 5) 192 3840 = true := @span_join (Z 5) 96 3840 96 j_5_3840_96 j_5_3936_96
theorem j_5_4032_192 : span (Z 5) 192 4032 = true := @span_join (Z 5) 96 4032 96 j_5_4032_96 j_5_4128_96
theorem j_5_4224_192 : span (Z 5) 192 4224 = true := @span_join (Z 5) 96 4224 96 j_5_4224_96 j_5_4320_96
theorem j_5_4416_192 : span (Z 5) 192 4416 = true := @span_join (Z 5) 96 4416 96 j_5_4416_96 j_5_4512_96
theorem j_5_4608_192 : span (Z 5) 192 4608 = true := @span_join (Z 5) 96 4608 96 j_5_4608_96 j_5_4704_96
theorem j_5_4800_192 : span (Z 5) 192 4800 = true := @span_join (Z 5) 96 4800 96 j_5_4800_96 j_5_4896_96
theorem j_5_4992_192 : span (Z 5) 192 4992 = true := @span_join (Z 5) 96 4992 96 j_5_4992_96 j_5_5088_96
theorem j_5_5184_192 : span (Z 5) 192 5184 = true := @span_join (Z 5) 96 5184 96 j_5_5184_96 j_5_5280_96
theorem j_5_5376_192 : span (Z 5) 192 5376 = true := @span_join (Z 5) 96 5376 96 j_5_5376_96 j_5_5472_96
theorem j_5_5568_192 : span (Z 5) 192 5568 = true := @span_join (Z 5) 96 5568 96 j_5_5568_96 j_5_5664_96
theorem j_5_5760_192 : span (Z 5) 192 5760 = true := @span_join (Z 5) 96 5760 96 j_5_5760_96 j_5_5856_96
theorem j_5_5952_192 : span (Z 5) 192 5952 = true := @span_join (Z 5) 96 5952 96 j_5_5952_96 j_5_6048_96
theorem j_5_6144_192 : span (Z 5) 192 6144 = true := @span_join (Z 5) 96 6144 96 j_5_6144_96 j_5_6240_96
theorem j_5_6336_192 : span (Z 5) 192 6336 = true := @span_join (Z 5) 96 6336 96 j_5_6336_96 j_5_6432_96
theorem j_5_6528_192 : span (Z 5) 192 6528 = true := @span_join (Z 5) 96 6528 96 j_5_6528_96 j_5_6624_96
theorem j_5_6720_192 : span (Z 5) 192 6720 = true := @span_join (Z 5) 96 6720 96 j_5_6720_96 j_5_6816_96
theorem j_5_6912_192 : span (Z 5) 192 6912 = true := @span_join (Z 5) 96 6912 96 j_5_6912_96 j_5_7008_96
theorem j_5_7104_192 : span (Z 5) 192 7104 = true := @span_join (Z 5) 96 7104 96 j_5_7104_96 j_5_7200_96
theorem j_5_7296_192 : span (Z 5) 192 7296 = true := @span_join (Z 5) 96 7296 96 j_5_7296_96 j_5_7392_96
theorem j_5_7488_192 : span (Z 5) 192 7488 = true := @span_join (Z 5) 96 7488 96 j_5_7488_96 j_5_7584_96
theorem j_5_7680_192 : span (Z 5) 192 7680 = true := @span_join (Z 5) 96 7680 96 j_5_7680_96 j_5_7776_96
theorem j_5_7872_192 : span (Z 5) 192 7872 = true := @span_join (Z 5) 96 7872 96 j_5_7872_96 j_5_7968_96
theorem j_5_8064_192 : span (Z 5) 192 8064 = true := @span_join (Z 5) 96 8064 96 j_5_8064_96 j_5_8160_96
theorem j_5_8256_192 : span (Z 5) 192 8256 = true := @span_join (Z 5) 96 8256 96 j_5_8256_96 j_5_8352_96
theorem j_5_8448_192 : span (Z 5) 192 8448 = true := @span_join (Z 5) 96 8448 96 j_5_8448_96 j_5_8544_96
theorem j_5_8640_192 : span (Z 5) 192 8640 = true := @span_join (Z 5) 96 8640 96 j_5_8640_96 j_5_8736_96
theorem j_5_8832_192 : span (Z 5) 192 8832 = true := @span_join (Z 5) 96 8832 96 j_5_8832_96 j_5_8928_96
theorem j_5_9024_192 : span (Z 5) 192 9024 = true := @span_join (Z 5) 96 9024 96 j_5_9024_96 j_5_9120_96
theorem j_5_9216_192 : span (Z 5) 192 9216 = true := @span_join (Z 5) 96 9216 96 j_5_9216_96 j_5_9312_96
theorem j_5_9408_192 : span (Z 5) 192 9408 = true := @span_join (Z 5) 96 9408 96 j_5_9408_96 j_5_9504_96
theorem j_5_9600_161 : span (Z 5) 161 9600 = true := @span_join (Z 5) 96 9600 65 j_5_9600_96 j_5_9696_65
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_1152_384 : span (Z 5) 384 1152 = true := @span_join (Z 5) 192 1152 192 j_5_1152_192 j_5_1344_192
theorem j_5_1536_384 : span (Z 5) 384 1536 = true := @span_join (Z 5) 192 1536 192 j_5_1536_192 j_5_1728_192
theorem j_5_1920_384 : span (Z 5) 384 1920 = true := @span_join (Z 5) 192 1920 192 j_5_1920_192 j_5_2112_192
theorem j_5_2304_384 : span (Z 5) 384 2304 = true := @span_join (Z 5) 192 2304 192 j_5_2304_192 j_5_2496_192
theorem j_5_2688_384 : span (Z 5) 384 2688 = true := @span_join (Z 5) 192 2688 192 j_5_2688_192 j_5_2880_192
theorem j_5_3072_384 : span (Z 5) 384 3072 = true := @span_join (Z 5) 192 3072 192 j_5_3072_192 j_5_3264_192
theorem j_5_3456_384 : span (Z 5) 384 3456 = true := @span_join (Z 5) 192 3456 192 j_5_3456_192 j_5_3648_192
theorem j_5_3840_384 : span (Z 5) 384 3840 = true := @span_join (Z 5) 192 3840 192 j_5_3840_192 j_5_4032_192
theorem j_5_4224_384 : span (Z 5) 384 4224 = true := @span_join (Z 5) 192 4224 192 j_5_4224_192 j_5_4416_192
theorem j_5_4608_384 : span (Z 5) 384 4608 = true := @span_join (Z 5) 192 4608 192 j_5_4608_192 j_5_4800_192
theorem j_5_4992_384 : span (Z 5) 384 4992 = true := @span_join (Z 5) 192 4992 192 j_5_4992_192 j_5_5184_192
theorem j_5_5376_384 : span (Z 5) 384 5376 = true := @span_join (Z 5) 192 5376 192 j_5_5376_192 j_5_5568_192
theorem j_5_5760_384 : span (Z 5) 384 5760 = true := @span_join (Z 5) 192 5760 192 j_5_5760_192 j_5_5952_192
theorem j_5_6144_384 : span (Z 5) 384 6144 = true := @span_join (Z 5) 192 6144 192 j_5_6144_192 j_5_6336_192
theorem j_5_6528_384 : span (Z 5) 384 6528 = true := @span_join (Z 5) 192 6528 192 j_5_6528_192 j_5_6720_192
theorem j_5_6912_384 : span (Z 5) 384 6912 = true := @span_join (Z 5) 192 6912 192 j_5_6912_192 j_5_7104_192
theorem j_5_7296_384 : span (Z 5) 384 7296 = true := @span_join (Z 5) 192 7296 192 j_5_7296_192 j_5_7488_192
theorem j_5_7680_384 : span (Z 5) 384 7680 = true := @span_join (Z 5) 192 7680 192 j_5_7680_192 j_5_7872_192
theorem j_5_8064_384 : span (Z 5) 384 8064 = true := @span_join (Z 5) 192 8064 192 j_5_8064_192 j_5_8256_192
theorem j_5_8448_384 : span (Z 5) 384 8448 = true := @span_join (Z 5) 192 8448 192 j_5_8448_192 j_5_8640_192
theorem j_5_8832_384 : span (Z 5) 384 8832 = true := @span_join (Z 5) 192 8832 192 j_5_8832_192 j_5_9024_192
theorem j_5_9216_384 : span (Z 5) 384 9216 = true := @span_join (Z 5) 192 9216 192 j_5_9216_192 j_5_9408_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_768 : span (Z 5) 768 768 = true := @span_join (Z 5) 384 768 384 j_5_768_384 j_5_1152_384
theorem j_5_1536_768 : span (Z 5) 768 1536 = true := @span_join (Z 5) 384 1536 384 j_5_1536_384 j_5_1920_384
theorem j_5_2304_768 : span (Z 5) 768 2304 = true := @span_join (Z 5) 384 2304 384 j_5_2304_384 j_5_2688_384
theorem j_5_3072_768 : span (Z 5) 768 3072 = true := @span_join (Z 5) 384 3072 384 j_5_3072_384 j_5_3456_384
theorem j_5_3840_768 : span (Z 5) 768 3840 = true := @span_join (Z 5) 384 3840 384 j_5_3840_384 j_5_4224_384
theorem j_5_4608_768 : span (Z 5) 768 4608 = true := @span_join (Z 5) 384 4608 384 j_5_4608_384 j_5_4992_384
theorem j_5_5376_768 : span (Z 5) 768 5376 = true := @span_join (Z 5) 384 5376 384 j_5_5376_384 j_5_5760_384
theorem j_5_6144_768 : span (Z 5) 768 6144 = true := @span_join (Z 5) 384 6144 384 j_5_6144_384 j_5_6528_384
theorem j_5_6912_768 : span (Z 5) 768 6912 = true := @span_join (Z 5) 384 6912 384 j_5_6912_384 j_5_7296_384
theorem j_5_7680_768 : span (Z 5) 768 7680 = true := @span_join (Z 5) 384 7680 384 j_5_7680_384 j_5_8064_384
theorem j_5_8448_768 : span (Z 5) 768 8448 = true := @span_join (Z 5) 384 8448 384 j_5_8448_384 j_5_8832_384
theorem j_5_9216_545 : span (Z 5) 545 9216 = true := @span_join (Z 5) 384 9216 161 j_5_9216_384 j_5_9600_161
theorem j_5_0_1536 : span (Z 5) 1536 0 = true := @span_join (Z 5) 768 0 768 j_5_0_768 j_5_768_768
theorem j_5_1536_1536 : span (Z 5) 1536 1536 = true := @span_join (Z 5) 768 1536 768 j_5_1536_768 j_5_2304_768
theorem j_5_3072_1536 : span (Z 5) 1536 3072 = true := @span_join (Z 5) 768 3072 768 j_5_3072_768 j_5_3840_768
theorem j_5_4608_1536 : span (Z 5) 1536 4608 = true := @span_join (Z 5) 768 4608 768 j_5_4608_768 j_5_5376_768
theorem j_5_6144_1536 : span (Z 5) 1536 6144 = true := @span_join (Z 5) 768 6144 768 j_5_6144_768 j_5_6912_768
theorem j_5_7680_1536 : span (Z 5) 1536 7680 = true := @span_join (Z 5) 768 7680 768 j_5_7680_768 j_5_8448_768
theorem j_5_0_3072 : span (Z 5) 3072 0 = true := @span_join (Z 5) 1536 0 1536 j_5_0_1536 j_5_1536_1536
theorem j_5_3072_3072 : span (Z 5) 3072 3072 = true := @span_join (Z 5) 1536 3072 1536 j_5_3072_1536 j_5_4608_1536
theorem j_5_6144_3072 : span (Z 5) 3072 6144 = true := @span_join (Z 5) 1536 6144 1536 j_5_6144_1536 j_5_7680_1536
theorem j_5_0_6144 : span (Z 5) 6144 0 = true := @span_join (Z 5) 3072 0 3072 j_5_0_3072 j_5_3072_3072
theorem j_5_6144_3617 : span (Z 5) 3617 6144 = true := @span_join (Z 5) 3072 6144 545 j_5_6144_3072 j_5_9216_545
theorem j_5_0_9761 : span (Z 5) 9761 0 = true := @span_join (Z 5) 6144 0 3617 j_5_0_6144 j_5_6144_3617
theorem z_5 : span (Z 5) 9761 0 = true := j_5_0_9761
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
theorem h_6_5484_12 : span (Z 6) 12 5484 = true := by decide +kernel
theorem h_6_5496_12 : span (Z 6) 12 5496 = true := by decide +kernel
theorem h_6_5508_12 : span (Z 6) 12 5508 = true := by decide +kernel
theorem h_6_5520_12 : span (Z 6) 12 5520 = true := by decide +kernel
theorem h_6_5532_12 : span (Z 6) 12 5532 = true := by decide +kernel
theorem h_6_5544_12 : span (Z 6) 12 5544 = true := by decide +kernel
theorem h_6_5556_12 : span (Z 6) 12 5556 = true := by decide +kernel
theorem h_6_5568_12 : span (Z 6) 12 5568 = true := by decide +kernel
theorem h_6_5580_12 : span (Z 6) 12 5580 = true := by decide +kernel
theorem h_6_5592_12 : span (Z 6) 12 5592 = true := by decide +kernel
theorem h_6_5604_12 : span (Z 6) 12 5604 = true := by decide +kernel
theorem h_6_5616_12 : span (Z 6) 12 5616 = true := by decide +kernel
theorem h_6_5628_12 : span (Z 6) 12 5628 = true := by decide +kernel
theorem h_6_5640_12 : span (Z 6) 12 5640 = true := by decide +kernel
theorem h_6_5652_12 : span (Z 6) 12 5652 = true := by decide +kernel
theorem h_6_5664_12 : span (Z 6) 12 5664 = true := by decide +kernel
theorem h_6_5676_12 : span (Z 6) 12 5676 = true := by decide +kernel
theorem h_6_5688_12 : span (Z 6) 12 5688 = true := by decide +kernel
theorem h_6_5700_12 : span (Z 6) 12 5700 = true := by decide +kernel
theorem h_6_5712_12 : span (Z 6) 12 5712 = true := by decide +kernel
theorem h_6_5724_12 : span (Z 6) 12 5724 = true := by decide +kernel
theorem h_6_5736_12 : span (Z 6) 12 5736 = true := by decide +kernel
theorem h_6_5748_12 : span (Z 6) 12 5748 = true := by decide +kernel
theorem h_6_5760_12 : span (Z 6) 12 5760 = true := by decide +kernel
theorem h_6_5772_12 : span (Z 6) 12 5772 = true := by decide +kernel
theorem h_6_5784_12 : span (Z 6) 12 5784 = true := by decide +kernel
theorem h_6_5796_12 : span (Z 6) 12 5796 = true := by decide +kernel
theorem h_6_5808_12 : span (Z 6) 12 5808 = true := by decide +kernel
theorem h_6_5820_12 : span (Z 6) 12 5820 = true := by decide +kernel
theorem h_6_5832_12 : span (Z 6) 12 5832 = true := by decide +kernel
theorem h_6_5844_12 : span (Z 6) 12 5844 = true := by decide +kernel
theorem h_6_5856_12 : span (Z 6) 12 5856 = true := by decide +kernel
theorem h_6_5868_12 : span (Z 6) 12 5868 = true := by decide +kernel
theorem h_6_5880_12 : span (Z 6) 12 5880 = true := by decide +kernel
theorem h_6_5892_12 : span (Z 6) 12 5892 = true := by decide +kernel
theorem h_6_5904_12 : span (Z 6) 12 5904 = true := by decide +kernel
theorem h_6_5916_12 : span (Z 6) 12 5916 = true := by decide +kernel
theorem h_6_5928_12 : span (Z 6) 12 5928 = true := by decide +kernel
theorem h_6_5940_12 : span (Z 6) 12 5940 = true := by decide +kernel
theorem h_6_5952_12 : span (Z 6) 12 5952 = true := by decide +kernel
theorem h_6_5964_12 : span (Z 6) 12 5964 = true := by decide +kernel
theorem h_6_5976_12 : span (Z 6) 12 5976 = true := by decide +kernel
theorem h_6_5988_12 : span (Z 6) 12 5988 = true := by decide +kernel
theorem h_6_6000_12 : span (Z 6) 12 6000 = true := by decide +kernel
theorem h_6_6012_12 : span (Z 6) 12 6012 = true := by decide +kernel
theorem h_6_6024_12 : span (Z 6) 12 6024 = true := by decide +kernel
theorem h_6_6036_12 : span (Z 6) 12 6036 = true := by decide +kernel
theorem h_6_6048_12 : span (Z 6) 12 6048 = true := by decide +kernel
theorem h_6_6060_12 : span (Z 6) 12 6060 = true := by decide +kernel
theorem h_6_6072_12 : span (Z 6) 12 6072 = true := by decide +kernel
theorem h_6_6084_12 : span (Z 6) 12 6084 = true := by decide +kernel
theorem h_6_6096_12 : span (Z 6) 12 6096 = true := by decide +kernel
theorem h_6_6108_12 : span (Z 6) 12 6108 = true := by decide +kernel
theorem h_6_6120_12 : span (Z 6) 12 6120 = true := by decide +kernel
theorem h_6_6132_12 : span (Z 6) 12 6132 = true := by decide +kernel
theorem h_6_6144_12 : span (Z 6) 12 6144 = true := by decide +kernel
theorem h_6_6156_12 : span (Z 6) 12 6156 = true := by decide +kernel
theorem h_6_6168_12 : span (Z 6) 12 6168 = true := by decide +kernel
theorem h_6_6180_12 : span (Z 6) 12 6180 = true := by decide +kernel
theorem h_6_6192_12 : span (Z 6) 12 6192 = true := by decide +kernel
theorem h_6_6204_12 : span (Z 6) 12 6204 = true := by decide +kernel
theorem h_6_6216_12 : span (Z 6) 12 6216 = true := by decide +kernel
theorem h_6_6228_12 : span (Z 6) 12 6228 = true := by decide +kernel
theorem h_6_6240_12 : span (Z 6) 12 6240 = true := by decide +kernel
theorem h_6_6252_12 : span (Z 6) 12 6252 = true := by decide +kernel
theorem h_6_6264_12 : span (Z 6) 12 6264 = true := by decide +kernel
theorem h_6_6276_12 : span (Z 6) 12 6276 = true := by decide +kernel
theorem h_6_6288_12 : span (Z 6) 12 6288 = true := by decide +kernel
theorem h_6_6300_12 : span (Z 6) 12 6300 = true := by decide +kernel
theorem h_6_6312_12 : span (Z 6) 12 6312 = true := by decide +kernel
theorem h_6_6324_12 : span (Z 6) 12 6324 = true := by decide +kernel
theorem h_6_6336_12 : span (Z 6) 12 6336 = true := by decide +kernel
theorem h_6_6348_12 : span (Z 6) 12 6348 = true := by decide +kernel
theorem h_6_6360_12 : span (Z 6) 12 6360 = true := by decide +kernel
theorem h_6_6372_12 : span (Z 6) 12 6372 = true := by decide +kernel
theorem h_6_6384_12 : span (Z 6) 12 6384 = true := by decide +kernel
theorem h_6_6396_12 : span (Z 6) 12 6396 = true := by decide +kernel
theorem h_6_6408_12 : span (Z 6) 12 6408 = true := by decide +kernel
theorem h_6_6420_12 : span (Z 6) 12 6420 = true := by decide +kernel
theorem h_6_6432_12 : span (Z 6) 12 6432 = true := by decide +kernel
theorem h_6_6444_12 : span (Z 6) 12 6444 = true := by decide +kernel
theorem h_6_6456_12 : span (Z 6) 12 6456 = true := by decide +kernel
theorem h_6_6468_12 : span (Z 6) 12 6468 = true := by decide +kernel
theorem h_6_6480_12 : span (Z 6) 12 6480 = true := by decide +kernel
theorem h_6_6492_12 : span (Z 6) 12 6492 = true := by decide +kernel
theorem h_6_6504_12 : span (Z 6) 12 6504 = true := by decide +kernel
theorem h_6_6516_12 : span (Z 6) 12 6516 = true := by decide +kernel
theorem h_6_6528_12 : span (Z 6) 12 6528 = true := by decide +kernel
theorem h_6_6540_12 : span (Z 6) 12 6540 = true := by decide +kernel
theorem h_6_6552_12 : span (Z 6) 12 6552 = true := by decide +kernel
theorem h_6_6564_12 : span (Z 6) 12 6564 = true := by decide +kernel
theorem h_6_6576_12 : span (Z 6) 12 6576 = true := by decide +kernel
theorem h_6_6588_12 : span (Z 6) 12 6588 = true := by decide +kernel
theorem h_6_6600_12 : span (Z 6) 12 6600 = true := by decide +kernel
theorem h_6_6612_12 : span (Z 6) 12 6612 = true := by decide +kernel
theorem h_6_6624_12 : span (Z 6) 12 6624 = true := by decide +kernel
theorem h_6_6636_12 : span (Z 6) 12 6636 = true := by decide +kernel
theorem h_6_6648_12 : span (Z 6) 12 6648 = true := by decide +kernel
theorem h_6_6660_12 : span (Z 6) 12 6660 = true := by decide +kernel
theorem h_6_6672_12 : span (Z 6) 12 6672 = true := by decide +kernel
theorem h_6_6684_12 : span (Z 6) 12 6684 = true := by decide +kernel
theorem h_6_6696_12 : span (Z 6) 12 6696 = true := by decide +kernel
theorem h_6_6708_12 : span (Z 6) 12 6708 = true := by decide +kernel
theorem h_6_6720_12 : span (Z 6) 12 6720 = true := by decide +kernel
theorem h_6_6732_12 : span (Z 6) 12 6732 = true := by decide +kernel
theorem h_6_6744_12 : span (Z 6) 12 6744 = true := by decide +kernel
theorem h_6_6756_12 : span (Z 6) 12 6756 = true := by decide +kernel
theorem h_6_6768_12 : span (Z 6) 12 6768 = true := by decide +kernel
theorem h_6_6780_12 : span (Z 6) 12 6780 = true := by decide +kernel
theorem h_6_6792_12 : span (Z 6) 12 6792 = true := by decide +kernel
theorem h_6_6804_12 : span (Z 6) 12 6804 = true := by decide +kernel
theorem h_6_6816_12 : span (Z 6) 12 6816 = true := by decide +kernel
theorem h_6_6828_12 : span (Z 6) 12 6828 = true := by decide +kernel
theorem h_6_6840_12 : span (Z 6) 12 6840 = true := by decide +kernel
theorem h_6_6852_12 : span (Z 6) 12 6852 = true := by decide +kernel
theorem h_6_6864_12 : span (Z 6) 12 6864 = true := by decide +kernel
theorem h_6_6876_12 : span (Z 6) 12 6876 = true := by decide +kernel
theorem h_6_6888_12 : span (Z 6) 12 6888 = true := by decide +kernel
theorem h_6_6900_12 : span (Z 6) 12 6900 = true := by decide +kernel
theorem h_6_6912_12 : span (Z 6) 12 6912 = true := by decide +kernel
theorem h_6_6924_12 : span (Z 6) 12 6924 = true := by decide +kernel
theorem h_6_6936_12 : span (Z 6) 12 6936 = true := by decide +kernel
theorem h_6_6948_12 : span (Z 6) 12 6948 = true := by decide +kernel
theorem h_6_6960_12 : span (Z 6) 12 6960 = true := by decide +kernel
theorem h_6_6972_12 : span (Z 6) 12 6972 = true := by decide +kernel
theorem h_6_6984_12 : span (Z 6) 12 6984 = true := by decide +kernel
theorem h_6_6996_12 : span (Z 6) 12 6996 = true := by decide +kernel
theorem h_6_7008_12 : span (Z 6) 12 7008 = true := by decide +kernel
theorem h_6_7020_12 : span (Z 6) 12 7020 = true := by decide +kernel
theorem h_6_7032_12 : span (Z 6) 12 7032 = true := by decide +kernel
theorem h_6_7044_12 : span (Z 6) 12 7044 = true := by decide +kernel
theorem h_6_7056_12 : span (Z 6) 12 7056 = true := by decide +kernel
theorem h_6_7068_12 : span (Z 6) 12 7068 = true := by decide +kernel
theorem h_6_7080_12 : span (Z 6) 12 7080 = true := by decide +kernel
theorem h_6_7092_12 : span (Z 6) 12 7092 = true := by decide +kernel
theorem h_6_7104_12 : span (Z 6) 12 7104 = true := by decide +kernel
theorem h_6_7116_12 : span (Z 6) 12 7116 = true := by decide +kernel
theorem h_6_7128_12 : span (Z 6) 12 7128 = true := by decide +kernel
theorem h_6_7140_12 : span (Z 6) 12 7140 = true := by decide +kernel
theorem h_6_7152_12 : span (Z 6) 12 7152 = true := by decide +kernel
theorem h_6_7164_12 : span (Z 6) 12 7164 = true := by decide +kernel
theorem h_6_7176_12 : span (Z 6) 12 7176 = true := by decide +kernel
theorem h_6_7188_12 : span (Z 6) 12 7188 = true := by decide +kernel
theorem h_6_7200_12 : span (Z 6) 12 7200 = true := by decide +kernel
theorem h_6_7212_12 : span (Z 6) 12 7212 = true := by decide +kernel
theorem h_6_7224_12 : span (Z 6) 12 7224 = true := by decide +kernel
theorem h_6_7236_12 : span (Z 6) 12 7236 = true := by decide +kernel
theorem h_6_7248_12 : span (Z 6) 12 7248 = true := by decide +kernel
theorem h_6_7260_12 : span (Z 6) 12 7260 = true := by decide +kernel
theorem h_6_7272_12 : span (Z 6) 12 7272 = true := by decide +kernel
theorem h_6_7284_12 : span (Z 6) 12 7284 = true := by decide +kernel
theorem h_6_7296_12 : span (Z 6) 12 7296 = true := by decide +kernel
theorem h_6_7308_12 : span (Z 6) 12 7308 = true := by decide +kernel
theorem h_6_7320_12 : span (Z 6) 12 7320 = true := by decide +kernel
theorem h_6_7332_12 : span (Z 6) 12 7332 = true := by decide +kernel
theorem h_6_7344_12 : span (Z 6) 12 7344 = true := by decide +kernel
theorem h_6_7356_12 : span (Z 6) 12 7356 = true := by decide +kernel
theorem h_6_7368_12 : span (Z 6) 12 7368 = true := by decide +kernel
theorem h_6_7380_12 : span (Z 6) 12 7380 = true := by decide +kernel
theorem h_6_7392_12 : span (Z 6) 12 7392 = true := by decide +kernel
theorem h_6_7404_12 : span (Z 6) 12 7404 = true := by decide +kernel
theorem h_6_7416_12 : span (Z 6) 12 7416 = true := by decide +kernel
theorem h_6_7428_12 : span (Z 6) 12 7428 = true := by decide +kernel
theorem h_6_7440_12 : span (Z 6) 12 7440 = true := by decide +kernel
theorem h_6_7452_12 : span (Z 6) 12 7452 = true := by decide +kernel
theorem h_6_7464_12 : span (Z 6) 12 7464 = true := by decide +kernel
theorem h_6_7476_12 : span (Z 6) 12 7476 = true := by decide +kernel
theorem h_6_7488_12 : span (Z 6) 12 7488 = true := by decide +kernel
theorem h_6_7500_12 : span (Z 6) 12 7500 = true := by decide +kernel
theorem h_6_7512_12 : span (Z 6) 12 7512 = true := by decide +kernel
theorem h_6_7524_12 : span (Z 6) 12 7524 = true := by decide +kernel
theorem h_6_7536_12 : span (Z 6) 12 7536 = true := by decide +kernel
theorem h_6_7548_12 : span (Z 6) 12 7548 = true := by decide +kernel
theorem h_6_7560_12 : span (Z 6) 12 7560 = true := by decide +kernel
theorem h_6_7572_12 : span (Z 6) 12 7572 = true := by decide +kernel
theorem h_6_7584_12 : span (Z 6) 12 7584 = true := by decide +kernel
theorem h_6_7596_12 : span (Z 6) 12 7596 = true := by decide +kernel
theorem h_6_7608_12 : span (Z 6) 12 7608 = true := by decide +kernel
theorem h_6_7620_12 : span (Z 6) 12 7620 = true := by decide +kernel
theorem h_6_7632_12 : span (Z 6) 12 7632 = true := by decide +kernel
theorem h_6_7644_12 : span (Z 6) 12 7644 = true := by decide +kernel
theorem h_6_7656_12 : span (Z 6) 12 7656 = true := by decide +kernel
theorem h_6_7668_12 : span (Z 6) 12 7668 = true := by decide +kernel
theorem h_6_7680_12 : span (Z 6) 12 7680 = true := by decide +kernel
theorem h_6_7692_12 : span (Z 6) 12 7692 = true := by decide +kernel
theorem h_6_7704_12 : span (Z 6) 12 7704 = true := by decide +kernel
theorem h_6_7716_12 : span (Z 6) 12 7716 = true := by decide +kernel
theorem h_6_7728_12 : span (Z 6) 12 7728 = true := by decide +kernel
theorem h_6_7740_12 : span (Z 6) 12 7740 = true := by decide +kernel
theorem h_6_7752_12 : span (Z 6) 12 7752 = true := by decide +kernel
theorem h_6_7764_12 : span (Z 6) 12 7764 = true := by decide +kernel
theorem h_6_7776_12 : span (Z 6) 12 7776 = true := by decide +kernel
theorem h_6_7788_12 : span (Z 6) 12 7788 = true := by decide +kernel
theorem h_6_7800_12 : span (Z 6) 12 7800 = true := by decide +kernel
theorem h_6_7812_12 : span (Z 6) 12 7812 = true := by decide +kernel
theorem h_6_7824_12 : span (Z 6) 12 7824 = true := by decide +kernel
theorem h_6_7836_12 : span (Z 6) 12 7836 = true := by decide +kernel
theorem h_6_7848_12 : span (Z 6) 12 7848 = true := by decide +kernel
theorem h_6_7860_12 : span (Z 6) 12 7860 = true := by decide +kernel
theorem h_6_7872_12 : span (Z 6) 12 7872 = true := by decide +kernel
theorem h_6_7884_12 : span (Z 6) 12 7884 = true := by decide +kernel
theorem h_6_7896_12 : span (Z 6) 12 7896 = true := by decide +kernel
theorem h_6_7908_12 : span (Z 6) 12 7908 = true := by decide +kernel
theorem h_6_7920_12 : span (Z 6) 12 7920 = true := by decide +kernel
theorem h_6_7932_12 : span (Z 6) 12 7932 = true := by decide +kernel
theorem h_6_7944_12 : span (Z 6) 12 7944 = true := by decide +kernel
theorem h_6_7956_12 : span (Z 6) 12 7956 = true := by decide +kernel
theorem h_6_7968_12 : span (Z 6) 12 7968 = true := by decide +kernel
theorem h_6_7980_12 : span (Z 6) 12 7980 = true := by decide +kernel
theorem h_6_7992_12 : span (Z 6) 12 7992 = true := by decide +kernel
theorem h_6_8004_12 : span (Z 6) 12 8004 = true := by decide +kernel
theorem h_6_8016_12 : span (Z 6) 12 8016 = true := by decide +kernel
theorem h_6_8028_12 : span (Z 6) 12 8028 = true := by decide +kernel
theorem h_6_8040_12 : span (Z 6) 12 8040 = true := by decide +kernel
theorem h_6_8052_12 : span (Z 6) 12 8052 = true := by decide +kernel
theorem h_6_8064_12 : span (Z 6) 12 8064 = true := by decide +kernel
theorem h_6_8076_12 : span (Z 6) 12 8076 = true := by decide +kernel
theorem h_6_8088_12 : span (Z 6) 12 8088 = true := by decide +kernel
theorem h_6_8100_12 : span (Z 6) 12 8100 = true := by decide +kernel
theorem h_6_8112_12 : span (Z 6) 12 8112 = true := by decide +kernel
theorem h_6_8124_12 : span (Z 6) 12 8124 = true := by decide +kernel
theorem h_6_8136_12 : span (Z 6) 12 8136 = true := by decide +kernel
theorem h_6_8148_12 : span (Z 6) 12 8148 = true := by decide +kernel
theorem h_6_8160_12 : span (Z 6) 12 8160 = true := by decide +kernel
theorem h_6_8172_12 : span (Z 6) 12 8172 = true := by decide +kernel
theorem h_6_8184_12 : span (Z 6) 12 8184 = true := by decide +kernel
theorem h_6_8196_12 : span (Z 6) 12 8196 = true := by decide +kernel
theorem h_6_8208_12 : span (Z 6) 12 8208 = true := by decide +kernel
theorem h_6_8220_12 : span (Z 6) 12 8220 = true := by decide +kernel
theorem h_6_8232_12 : span (Z 6) 12 8232 = true := by decide +kernel
theorem h_6_8244_12 : span (Z 6) 12 8244 = true := by decide +kernel
theorem h_6_8256_12 : span (Z 6) 12 8256 = true := by decide +kernel
theorem h_6_8268_12 : span (Z 6) 12 8268 = true := by decide +kernel
theorem h_6_8280_12 : span (Z 6) 12 8280 = true := by decide +kernel
theorem h_6_8292_12 : span (Z 6) 12 8292 = true := by decide +kernel
theorem h_6_8304_12 : span (Z 6) 12 8304 = true := by decide +kernel
theorem h_6_8316_12 : span (Z 6) 12 8316 = true := by decide +kernel
theorem h_6_8328_12 : span (Z 6) 12 8328 = true := by decide +kernel
theorem h_6_8340_12 : span (Z 6) 12 8340 = true := by decide +kernel
theorem h_6_8352_12 : span (Z 6) 12 8352 = true := by decide +kernel
theorem h_6_8364_12 : span (Z 6) 12 8364 = true := by decide +kernel
theorem h_6_8376_12 : span (Z 6) 12 8376 = true := by decide +kernel
theorem h_6_8388_12 : span (Z 6) 12 8388 = true := by decide +kernel
theorem h_6_8400_12 : span (Z 6) 12 8400 = true := by decide +kernel
theorem h_6_8412_12 : span (Z 6) 12 8412 = true := by decide +kernel
theorem h_6_8424_12 : span (Z 6) 12 8424 = true := by decide +kernel
theorem h_6_8436_12 : span (Z 6) 12 8436 = true := by decide +kernel
theorem h_6_8448_12 : span (Z 6) 12 8448 = true := by decide +kernel
theorem h_6_8460_12 : span (Z 6) 12 8460 = true := by decide +kernel
theorem h_6_8472_12 : span (Z 6) 12 8472 = true := by decide +kernel
theorem h_6_8484_12 : span (Z 6) 12 8484 = true := by decide +kernel
theorem h_6_8496_12 : span (Z 6) 12 8496 = true := by decide +kernel
theorem h_6_8508_12 : span (Z 6) 12 8508 = true := by decide +kernel
theorem h_6_8520_12 : span (Z 6) 12 8520 = true := by decide +kernel
theorem h_6_8532_12 : span (Z 6) 12 8532 = true := by decide +kernel
theorem h_6_8544_12 : span (Z 6) 12 8544 = true := by decide +kernel
theorem h_6_8556_12 : span (Z 6) 12 8556 = true := by decide +kernel
theorem h_6_8568_12 : span (Z 6) 12 8568 = true := by decide +kernel
theorem h_6_8580_12 : span (Z 6) 12 8580 = true := by decide +kernel
theorem h_6_8592_12 : span (Z 6) 12 8592 = true := by decide +kernel
theorem h_6_8604_12 : span (Z 6) 12 8604 = true := by decide +kernel
theorem h_6_8616_12 : span (Z 6) 12 8616 = true := by decide +kernel
theorem h_6_8628_12 : span (Z 6) 12 8628 = true := by decide +kernel
theorem h_6_8640_12 : span (Z 6) 12 8640 = true := by decide +kernel
theorem h_6_8652_12 : span (Z 6) 12 8652 = true := by decide +kernel
theorem h_6_8664_12 : span (Z 6) 12 8664 = true := by decide +kernel
theorem h_6_8676_12 : span (Z 6) 12 8676 = true := by decide +kernel
theorem h_6_8688_12 : span (Z 6) 12 8688 = true := by decide +kernel
theorem h_6_8700_12 : span (Z 6) 12 8700 = true := by decide +kernel
theorem h_6_8712_12 : span (Z 6) 12 8712 = true := by decide +kernel
theorem h_6_8724_12 : span (Z 6) 12 8724 = true := by decide +kernel
theorem h_6_8736_12 : span (Z 6) 12 8736 = true := by decide +kernel
theorem h_6_8748_12 : span (Z 6) 12 8748 = true := by decide +kernel
theorem h_6_8760_12 : span (Z 6) 12 8760 = true := by decide +kernel
theorem h_6_8772_12 : span (Z 6) 12 8772 = true := by decide +kernel
theorem h_6_8784_12 : span (Z 6) 12 8784 = true := by decide +kernel
theorem h_6_8796_12 : span (Z 6) 12 8796 = true := by decide +kernel
theorem h_6_8808_12 : span (Z 6) 12 8808 = true := by decide +kernel
theorem h_6_8820_12 : span (Z 6) 12 8820 = true := by decide +kernel
theorem h_6_8832_12 : span (Z 6) 12 8832 = true := by decide +kernel
theorem h_6_8844_12 : span (Z 6) 12 8844 = true := by decide +kernel
theorem h_6_8856_12 : span (Z 6) 12 8856 = true := by decide +kernel
theorem h_6_8868_12 : span (Z 6) 12 8868 = true := by decide +kernel
theorem h_6_8880_12 : span (Z 6) 12 8880 = true := by decide +kernel
theorem h_6_8892_12 : span (Z 6) 12 8892 = true := by decide +kernel
theorem h_6_8904_12 : span (Z 6) 12 8904 = true := by decide +kernel
theorem h_6_8916_12 : span (Z 6) 12 8916 = true := by decide +kernel
theorem h_6_8928_12 : span (Z 6) 12 8928 = true := by decide +kernel
theorem h_6_8940_12 : span (Z 6) 12 8940 = true := by decide +kernel
theorem h_6_8952_12 : span (Z 6) 12 8952 = true := by decide +kernel
theorem h_6_8964_12 : span (Z 6) 12 8964 = true := by decide +kernel
theorem h_6_8976_12 : span (Z 6) 12 8976 = true := by decide +kernel
theorem h_6_8988_12 : span (Z 6) 12 8988 = true := by decide +kernel
theorem h_6_9000_12 : span (Z 6) 12 9000 = true := by decide +kernel
theorem h_6_9012_12 : span (Z 6) 12 9012 = true := by decide +kernel
theorem h_6_9024_12 : span (Z 6) 12 9024 = true := by decide +kernel
theorem h_6_9036_12 : span (Z 6) 12 9036 = true := by decide +kernel
theorem h_6_9048_12 : span (Z 6) 12 9048 = true := by decide +kernel
theorem h_6_9060_12 : span (Z 6) 12 9060 = true := by decide +kernel
theorem h_6_9072_12 : span (Z 6) 12 9072 = true := by decide +kernel
theorem h_6_9084_12 : span (Z 6) 12 9084 = true := by decide +kernel
theorem h_6_9096_12 : span (Z 6) 12 9096 = true := by decide +kernel
theorem h_6_9108_12 : span (Z 6) 12 9108 = true := by decide +kernel
theorem h_6_9120_12 : span (Z 6) 12 9120 = true := by decide +kernel
theorem h_6_9132_12 : span (Z 6) 12 9132 = true := by decide +kernel
theorem h_6_9144_12 : span (Z 6) 12 9144 = true := by decide +kernel
theorem h_6_9156_12 : span (Z 6) 12 9156 = true := by decide +kernel
theorem h_6_9168_12 : span (Z 6) 12 9168 = true := by decide +kernel
theorem h_6_9180_12 : span (Z 6) 12 9180 = true := by decide +kernel
theorem h_6_9192_12 : span (Z 6) 12 9192 = true := by decide +kernel
theorem h_6_9204_12 : span (Z 6) 12 9204 = true := by decide +kernel
theorem h_6_9216_12 : span (Z 6) 12 9216 = true := by decide +kernel
theorem h_6_9228_12 : span (Z 6) 12 9228 = true := by decide +kernel
theorem h_6_9240_12 : span (Z 6) 12 9240 = true := by decide +kernel
theorem h_6_9252_12 : span (Z 6) 12 9252 = true := by decide +kernel
theorem h_6_9264_12 : span (Z 6) 12 9264 = true := by decide +kernel
theorem h_6_9276_12 : span (Z 6) 12 9276 = true := by decide +kernel
theorem h_6_9288_12 : span (Z 6) 12 9288 = true := by decide +kernel
theorem h_6_9300_12 : span (Z 6) 12 9300 = true := by decide +kernel
theorem h_6_9312_12 : span (Z 6) 12 9312 = true := by decide +kernel
theorem h_6_9324_12 : span (Z 6) 12 9324 = true := by decide +kernel
theorem h_6_9336_12 : span (Z 6) 12 9336 = true := by decide +kernel
theorem h_6_9348_12 : span (Z 6) 12 9348 = true := by decide +kernel
theorem h_6_9360_12 : span (Z 6) 12 9360 = true := by decide +kernel
theorem h_6_9372_12 : span (Z 6) 12 9372 = true := by decide +kernel
theorem h_6_9384_12 : span (Z 6) 12 9384 = true := by decide +kernel
theorem h_6_9396_12 : span (Z 6) 12 9396 = true := by decide +kernel
theorem h_6_9408_1 : span (Z 6) 1 9408 = true := by decide +kernel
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
theorem j_6_5472_24 : span (Z 6) 24 5472 = true := @span_join (Z 6) 12 5472 12 h_6_5472_12 h_6_5484_12
theorem j_6_5496_24 : span (Z 6) 24 5496 = true := @span_join (Z 6) 12 5496 12 h_6_5496_12 h_6_5508_12
theorem j_6_5520_24 : span (Z 6) 24 5520 = true := @span_join (Z 6) 12 5520 12 h_6_5520_12 h_6_5532_12
theorem j_6_5544_24 : span (Z 6) 24 5544 = true := @span_join (Z 6) 12 5544 12 h_6_5544_12 h_6_5556_12
theorem j_6_5568_24 : span (Z 6) 24 5568 = true := @span_join (Z 6) 12 5568 12 h_6_5568_12 h_6_5580_12
theorem j_6_5592_24 : span (Z 6) 24 5592 = true := @span_join (Z 6) 12 5592 12 h_6_5592_12 h_6_5604_12
theorem j_6_5616_24 : span (Z 6) 24 5616 = true := @span_join (Z 6) 12 5616 12 h_6_5616_12 h_6_5628_12
theorem j_6_5640_24 : span (Z 6) 24 5640 = true := @span_join (Z 6) 12 5640 12 h_6_5640_12 h_6_5652_12
theorem j_6_5664_24 : span (Z 6) 24 5664 = true := @span_join (Z 6) 12 5664 12 h_6_5664_12 h_6_5676_12
theorem j_6_5688_24 : span (Z 6) 24 5688 = true := @span_join (Z 6) 12 5688 12 h_6_5688_12 h_6_5700_12
theorem j_6_5712_24 : span (Z 6) 24 5712 = true := @span_join (Z 6) 12 5712 12 h_6_5712_12 h_6_5724_12
theorem j_6_5736_24 : span (Z 6) 24 5736 = true := @span_join (Z 6) 12 5736 12 h_6_5736_12 h_6_5748_12
theorem j_6_5760_24 : span (Z 6) 24 5760 = true := @span_join (Z 6) 12 5760 12 h_6_5760_12 h_6_5772_12
theorem j_6_5784_24 : span (Z 6) 24 5784 = true := @span_join (Z 6) 12 5784 12 h_6_5784_12 h_6_5796_12
theorem j_6_5808_24 : span (Z 6) 24 5808 = true := @span_join (Z 6) 12 5808 12 h_6_5808_12 h_6_5820_12
theorem j_6_5832_24 : span (Z 6) 24 5832 = true := @span_join (Z 6) 12 5832 12 h_6_5832_12 h_6_5844_12
theorem j_6_5856_24 : span (Z 6) 24 5856 = true := @span_join (Z 6) 12 5856 12 h_6_5856_12 h_6_5868_12
theorem j_6_5880_24 : span (Z 6) 24 5880 = true := @span_join (Z 6) 12 5880 12 h_6_5880_12 h_6_5892_12
theorem j_6_5904_24 : span (Z 6) 24 5904 = true := @span_join (Z 6) 12 5904 12 h_6_5904_12 h_6_5916_12
theorem j_6_5928_24 : span (Z 6) 24 5928 = true := @span_join (Z 6) 12 5928 12 h_6_5928_12 h_6_5940_12
theorem j_6_5952_24 : span (Z 6) 24 5952 = true := @span_join (Z 6) 12 5952 12 h_6_5952_12 h_6_5964_12
theorem j_6_5976_24 : span (Z 6) 24 5976 = true := @span_join (Z 6) 12 5976 12 h_6_5976_12 h_6_5988_12
theorem j_6_6000_24 : span (Z 6) 24 6000 = true := @span_join (Z 6) 12 6000 12 h_6_6000_12 h_6_6012_12
theorem j_6_6024_24 : span (Z 6) 24 6024 = true := @span_join (Z 6) 12 6024 12 h_6_6024_12 h_6_6036_12
theorem j_6_6048_24 : span (Z 6) 24 6048 = true := @span_join (Z 6) 12 6048 12 h_6_6048_12 h_6_6060_12
theorem j_6_6072_24 : span (Z 6) 24 6072 = true := @span_join (Z 6) 12 6072 12 h_6_6072_12 h_6_6084_12
theorem j_6_6096_24 : span (Z 6) 24 6096 = true := @span_join (Z 6) 12 6096 12 h_6_6096_12 h_6_6108_12
theorem j_6_6120_24 : span (Z 6) 24 6120 = true := @span_join (Z 6) 12 6120 12 h_6_6120_12 h_6_6132_12
theorem j_6_6144_24 : span (Z 6) 24 6144 = true := @span_join (Z 6) 12 6144 12 h_6_6144_12 h_6_6156_12
theorem j_6_6168_24 : span (Z 6) 24 6168 = true := @span_join (Z 6) 12 6168 12 h_6_6168_12 h_6_6180_12
theorem j_6_6192_24 : span (Z 6) 24 6192 = true := @span_join (Z 6) 12 6192 12 h_6_6192_12 h_6_6204_12
theorem j_6_6216_24 : span (Z 6) 24 6216 = true := @span_join (Z 6) 12 6216 12 h_6_6216_12 h_6_6228_12
theorem j_6_6240_24 : span (Z 6) 24 6240 = true := @span_join (Z 6) 12 6240 12 h_6_6240_12 h_6_6252_12
theorem j_6_6264_24 : span (Z 6) 24 6264 = true := @span_join (Z 6) 12 6264 12 h_6_6264_12 h_6_6276_12
theorem j_6_6288_24 : span (Z 6) 24 6288 = true := @span_join (Z 6) 12 6288 12 h_6_6288_12 h_6_6300_12
theorem j_6_6312_24 : span (Z 6) 24 6312 = true := @span_join (Z 6) 12 6312 12 h_6_6312_12 h_6_6324_12
theorem j_6_6336_24 : span (Z 6) 24 6336 = true := @span_join (Z 6) 12 6336 12 h_6_6336_12 h_6_6348_12
theorem j_6_6360_24 : span (Z 6) 24 6360 = true := @span_join (Z 6) 12 6360 12 h_6_6360_12 h_6_6372_12
theorem j_6_6384_24 : span (Z 6) 24 6384 = true := @span_join (Z 6) 12 6384 12 h_6_6384_12 h_6_6396_12
theorem j_6_6408_24 : span (Z 6) 24 6408 = true := @span_join (Z 6) 12 6408 12 h_6_6408_12 h_6_6420_12
theorem j_6_6432_24 : span (Z 6) 24 6432 = true := @span_join (Z 6) 12 6432 12 h_6_6432_12 h_6_6444_12
theorem j_6_6456_24 : span (Z 6) 24 6456 = true := @span_join (Z 6) 12 6456 12 h_6_6456_12 h_6_6468_12
theorem j_6_6480_24 : span (Z 6) 24 6480 = true := @span_join (Z 6) 12 6480 12 h_6_6480_12 h_6_6492_12
theorem j_6_6504_24 : span (Z 6) 24 6504 = true := @span_join (Z 6) 12 6504 12 h_6_6504_12 h_6_6516_12
theorem j_6_6528_24 : span (Z 6) 24 6528 = true := @span_join (Z 6) 12 6528 12 h_6_6528_12 h_6_6540_12
theorem j_6_6552_24 : span (Z 6) 24 6552 = true := @span_join (Z 6) 12 6552 12 h_6_6552_12 h_6_6564_12
theorem j_6_6576_24 : span (Z 6) 24 6576 = true := @span_join (Z 6) 12 6576 12 h_6_6576_12 h_6_6588_12
theorem j_6_6600_24 : span (Z 6) 24 6600 = true := @span_join (Z 6) 12 6600 12 h_6_6600_12 h_6_6612_12
theorem j_6_6624_24 : span (Z 6) 24 6624 = true := @span_join (Z 6) 12 6624 12 h_6_6624_12 h_6_6636_12
theorem j_6_6648_24 : span (Z 6) 24 6648 = true := @span_join (Z 6) 12 6648 12 h_6_6648_12 h_6_6660_12
theorem j_6_6672_24 : span (Z 6) 24 6672 = true := @span_join (Z 6) 12 6672 12 h_6_6672_12 h_6_6684_12
theorem j_6_6696_24 : span (Z 6) 24 6696 = true := @span_join (Z 6) 12 6696 12 h_6_6696_12 h_6_6708_12
theorem j_6_6720_24 : span (Z 6) 24 6720 = true := @span_join (Z 6) 12 6720 12 h_6_6720_12 h_6_6732_12
theorem j_6_6744_24 : span (Z 6) 24 6744 = true := @span_join (Z 6) 12 6744 12 h_6_6744_12 h_6_6756_12
theorem j_6_6768_24 : span (Z 6) 24 6768 = true := @span_join (Z 6) 12 6768 12 h_6_6768_12 h_6_6780_12
theorem j_6_6792_24 : span (Z 6) 24 6792 = true := @span_join (Z 6) 12 6792 12 h_6_6792_12 h_6_6804_12
theorem j_6_6816_24 : span (Z 6) 24 6816 = true := @span_join (Z 6) 12 6816 12 h_6_6816_12 h_6_6828_12
theorem j_6_6840_24 : span (Z 6) 24 6840 = true := @span_join (Z 6) 12 6840 12 h_6_6840_12 h_6_6852_12
theorem j_6_6864_24 : span (Z 6) 24 6864 = true := @span_join (Z 6) 12 6864 12 h_6_6864_12 h_6_6876_12
theorem j_6_6888_24 : span (Z 6) 24 6888 = true := @span_join (Z 6) 12 6888 12 h_6_6888_12 h_6_6900_12
theorem j_6_6912_24 : span (Z 6) 24 6912 = true := @span_join (Z 6) 12 6912 12 h_6_6912_12 h_6_6924_12
theorem j_6_6936_24 : span (Z 6) 24 6936 = true := @span_join (Z 6) 12 6936 12 h_6_6936_12 h_6_6948_12
theorem j_6_6960_24 : span (Z 6) 24 6960 = true := @span_join (Z 6) 12 6960 12 h_6_6960_12 h_6_6972_12
theorem j_6_6984_24 : span (Z 6) 24 6984 = true := @span_join (Z 6) 12 6984 12 h_6_6984_12 h_6_6996_12
theorem j_6_7008_24 : span (Z 6) 24 7008 = true := @span_join (Z 6) 12 7008 12 h_6_7008_12 h_6_7020_12
theorem j_6_7032_24 : span (Z 6) 24 7032 = true := @span_join (Z 6) 12 7032 12 h_6_7032_12 h_6_7044_12
theorem j_6_7056_24 : span (Z 6) 24 7056 = true := @span_join (Z 6) 12 7056 12 h_6_7056_12 h_6_7068_12
theorem j_6_7080_24 : span (Z 6) 24 7080 = true := @span_join (Z 6) 12 7080 12 h_6_7080_12 h_6_7092_12
theorem j_6_7104_24 : span (Z 6) 24 7104 = true := @span_join (Z 6) 12 7104 12 h_6_7104_12 h_6_7116_12
theorem j_6_7128_24 : span (Z 6) 24 7128 = true := @span_join (Z 6) 12 7128 12 h_6_7128_12 h_6_7140_12
theorem j_6_7152_24 : span (Z 6) 24 7152 = true := @span_join (Z 6) 12 7152 12 h_6_7152_12 h_6_7164_12
theorem j_6_7176_24 : span (Z 6) 24 7176 = true := @span_join (Z 6) 12 7176 12 h_6_7176_12 h_6_7188_12
theorem j_6_7200_24 : span (Z 6) 24 7200 = true := @span_join (Z 6) 12 7200 12 h_6_7200_12 h_6_7212_12
theorem j_6_7224_24 : span (Z 6) 24 7224 = true := @span_join (Z 6) 12 7224 12 h_6_7224_12 h_6_7236_12
theorem j_6_7248_24 : span (Z 6) 24 7248 = true := @span_join (Z 6) 12 7248 12 h_6_7248_12 h_6_7260_12
theorem j_6_7272_24 : span (Z 6) 24 7272 = true := @span_join (Z 6) 12 7272 12 h_6_7272_12 h_6_7284_12
theorem j_6_7296_24 : span (Z 6) 24 7296 = true := @span_join (Z 6) 12 7296 12 h_6_7296_12 h_6_7308_12
theorem j_6_7320_24 : span (Z 6) 24 7320 = true := @span_join (Z 6) 12 7320 12 h_6_7320_12 h_6_7332_12
theorem j_6_7344_24 : span (Z 6) 24 7344 = true := @span_join (Z 6) 12 7344 12 h_6_7344_12 h_6_7356_12
theorem j_6_7368_24 : span (Z 6) 24 7368 = true := @span_join (Z 6) 12 7368 12 h_6_7368_12 h_6_7380_12
theorem j_6_7392_24 : span (Z 6) 24 7392 = true := @span_join (Z 6) 12 7392 12 h_6_7392_12 h_6_7404_12
theorem j_6_7416_24 : span (Z 6) 24 7416 = true := @span_join (Z 6) 12 7416 12 h_6_7416_12 h_6_7428_12
theorem j_6_7440_24 : span (Z 6) 24 7440 = true := @span_join (Z 6) 12 7440 12 h_6_7440_12 h_6_7452_12
theorem j_6_7464_24 : span (Z 6) 24 7464 = true := @span_join (Z 6) 12 7464 12 h_6_7464_12 h_6_7476_12
theorem j_6_7488_24 : span (Z 6) 24 7488 = true := @span_join (Z 6) 12 7488 12 h_6_7488_12 h_6_7500_12
theorem j_6_7512_24 : span (Z 6) 24 7512 = true := @span_join (Z 6) 12 7512 12 h_6_7512_12 h_6_7524_12
theorem j_6_7536_24 : span (Z 6) 24 7536 = true := @span_join (Z 6) 12 7536 12 h_6_7536_12 h_6_7548_12
theorem j_6_7560_24 : span (Z 6) 24 7560 = true := @span_join (Z 6) 12 7560 12 h_6_7560_12 h_6_7572_12
theorem j_6_7584_24 : span (Z 6) 24 7584 = true := @span_join (Z 6) 12 7584 12 h_6_7584_12 h_6_7596_12
theorem j_6_7608_24 : span (Z 6) 24 7608 = true := @span_join (Z 6) 12 7608 12 h_6_7608_12 h_6_7620_12
theorem j_6_7632_24 : span (Z 6) 24 7632 = true := @span_join (Z 6) 12 7632 12 h_6_7632_12 h_6_7644_12
theorem j_6_7656_24 : span (Z 6) 24 7656 = true := @span_join (Z 6) 12 7656 12 h_6_7656_12 h_6_7668_12
theorem j_6_7680_24 : span (Z 6) 24 7680 = true := @span_join (Z 6) 12 7680 12 h_6_7680_12 h_6_7692_12
theorem j_6_7704_24 : span (Z 6) 24 7704 = true := @span_join (Z 6) 12 7704 12 h_6_7704_12 h_6_7716_12
theorem j_6_7728_24 : span (Z 6) 24 7728 = true := @span_join (Z 6) 12 7728 12 h_6_7728_12 h_6_7740_12
theorem j_6_7752_24 : span (Z 6) 24 7752 = true := @span_join (Z 6) 12 7752 12 h_6_7752_12 h_6_7764_12
theorem j_6_7776_24 : span (Z 6) 24 7776 = true := @span_join (Z 6) 12 7776 12 h_6_7776_12 h_6_7788_12
theorem j_6_7800_24 : span (Z 6) 24 7800 = true := @span_join (Z 6) 12 7800 12 h_6_7800_12 h_6_7812_12
theorem j_6_7824_24 : span (Z 6) 24 7824 = true := @span_join (Z 6) 12 7824 12 h_6_7824_12 h_6_7836_12
theorem j_6_7848_24 : span (Z 6) 24 7848 = true := @span_join (Z 6) 12 7848 12 h_6_7848_12 h_6_7860_12
theorem j_6_7872_24 : span (Z 6) 24 7872 = true := @span_join (Z 6) 12 7872 12 h_6_7872_12 h_6_7884_12
theorem j_6_7896_24 : span (Z 6) 24 7896 = true := @span_join (Z 6) 12 7896 12 h_6_7896_12 h_6_7908_12
theorem j_6_7920_24 : span (Z 6) 24 7920 = true := @span_join (Z 6) 12 7920 12 h_6_7920_12 h_6_7932_12
theorem j_6_7944_24 : span (Z 6) 24 7944 = true := @span_join (Z 6) 12 7944 12 h_6_7944_12 h_6_7956_12
theorem j_6_7968_24 : span (Z 6) 24 7968 = true := @span_join (Z 6) 12 7968 12 h_6_7968_12 h_6_7980_12
theorem j_6_7992_24 : span (Z 6) 24 7992 = true := @span_join (Z 6) 12 7992 12 h_6_7992_12 h_6_8004_12
theorem j_6_8016_24 : span (Z 6) 24 8016 = true := @span_join (Z 6) 12 8016 12 h_6_8016_12 h_6_8028_12
theorem j_6_8040_24 : span (Z 6) 24 8040 = true := @span_join (Z 6) 12 8040 12 h_6_8040_12 h_6_8052_12
theorem j_6_8064_24 : span (Z 6) 24 8064 = true := @span_join (Z 6) 12 8064 12 h_6_8064_12 h_6_8076_12
theorem j_6_8088_24 : span (Z 6) 24 8088 = true := @span_join (Z 6) 12 8088 12 h_6_8088_12 h_6_8100_12
theorem j_6_8112_24 : span (Z 6) 24 8112 = true := @span_join (Z 6) 12 8112 12 h_6_8112_12 h_6_8124_12
theorem j_6_8136_24 : span (Z 6) 24 8136 = true := @span_join (Z 6) 12 8136 12 h_6_8136_12 h_6_8148_12
theorem j_6_8160_24 : span (Z 6) 24 8160 = true := @span_join (Z 6) 12 8160 12 h_6_8160_12 h_6_8172_12
theorem j_6_8184_24 : span (Z 6) 24 8184 = true := @span_join (Z 6) 12 8184 12 h_6_8184_12 h_6_8196_12
theorem j_6_8208_24 : span (Z 6) 24 8208 = true := @span_join (Z 6) 12 8208 12 h_6_8208_12 h_6_8220_12
theorem j_6_8232_24 : span (Z 6) 24 8232 = true := @span_join (Z 6) 12 8232 12 h_6_8232_12 h_6_8244_12
theorem j_6_8256_24 : span (Z 6) 24 8256 = true := @span_join (Z 6) 12 8256 12 h_6_8256_12 h_6_8268_12
theorem j_6_8280_24 : span (Z 6) 24 8280 = true := @span_join (Z 6) 12 8280 12 h_6_8280_12 h_6_8292_12
theorem j_6_8304_24 : span (Z 6) 24 8304 = true := @span_join (Z 6) 12 8304 12 h_6_8304_12 h_6_8316_12
theorem j_6_8328_24 : span (Z 6) 24 8328 = true := @span_join (Z 6) 12 8328 12 h_6_8328_12 h_6_8340_12
theorem j_6_8352_24 : span (Z 6) 24 8352 = true := @span_join (Z 6) 12 8352 12 h_6_8352_12 h_6_8364_12
theorem j_6_8376_24 : span (Z 6) 24 8376 = true := @span_join (Z 6) 12 8376 12 h_6_8376_12 h_6_8388_12
theorem j_6_8400_24 : span (Z 6) 24 8400 = true := @span_join (Z 6) 12 8400 12 h_6_8400_12 h_6_8412_12
theorem j_6_8424_24 : span (Z 6) 24 8424 = true := @span_join (Z 6) 12 8424 12 h_6_8424_12 h_6_8436_12
theorem j_6_8448_24 : span (Z 6) 24 8448 = true := @span_join (Z 6) 12 8448 12 h_6_8448_12 h_6_8460_12
theorem j_6_8472_24 : span (Z 6) 24 8472 = true := @span_join (Z 6) 12 8472 12 h_6_8472_12 h_6_8484_12
theorem j_6_8496_24 : span (Z 6) 24 8496 = true := @span_join (Z 6) 12 8496 12 h_6_8496_12 h_6_8508_12
theorem j_6_8520_24 : span (Z 6) 24 8520 = true := @span_join (Z 6) 12 8520 12 h_6_8520_12 h_6_8532_12
theorem j_6_8544_24 : span (Z 6) 24 8544 = true := @span_join (Z 6) 12 8544 12 h_6_8544_12 h_6_8556_12
theorem j_6_8568_24 : span (Z 6) 24 8568 = true := @span_join (Z 6) 12 8568 12 h_6_8568_12 h_6_8580_12
theorem j_6_8592_24 : span (Z 6) 24 8592 = true := @span_join (Z 6) 12 8592 12 h_6_8592_12 h_6_8604_12
theorem j_6_8616_24 : span (Z 6) 24 8616 = true := @span_join (Z 6) 12 8616 12 h_6_8616_12 h_6_8628_12
theorem j_6_8640_24 : span (Z 6) 24 8640 = true := @span_join (Z 6) 12 8640 12 h_6_8640_12 h_6_8652_12
theorem j_6_8664_24 : span (Z 6) 24 8664 = true := @span_join (Z 6) 12 8664 12 h_6_8664_12 h_6_8676_12
theorem j_6_8688_24 : span (Z 6) 24 8688 = true := @span_join (Z 6) 12 8688 12 h_6_8688_12 h_6_8700_12
theorem j_6_8712_24 : span (Z 6) 24 8712 = true := @span_join (Z 6) 12 8712 12 h_6_8712_12 h_6_8724_12
theorem j_6_8736_24 : span (Z 6) 24 8736 = true := @span_join (Z 6) 12 8736 12 h_6_8736_12 h_6_8748_12
theorem j_6_8760_24 : span (Z 6) 24 8760 = true := @span_join (Z 6) 12 8760 12 h_6_8760_12 h_6_8772_12
theorem j_6_8784_24 : span (Z 6) 24 8784 = true := @span_join (Z 6) 12 8784 12 h_6_8784_12 h_6_8796_12
theorem j_6_8808_24 : span (Z 6) 24 8808 = true := @span_join (Z 6) 12 8808 12 h_6_8808_12 h_6_8820_12
theorem j_6_8832_24 : span (Z 6) 24 8832 = true := @span_join (Z 6) 12 8832 12 h_6_8832_12 h_6_8844_12
theorem j_6_8856_24 : span (Z 6) 24 8856 = true := @span_join (Z 6) 12 8856 12 h_6_8856_12 h_6_8868_12
theorem j_6_8880_24 : span (Z 6) 24 8880 = true := @span_join (Z 6) 12 8880 12 h_6_8880_12 h_6_8892_12
theorem j_6_8904_24 : span (Z 6) 24 8904 = true := @span_join (Z 6) 12 8904 12 h_6_8904_12 h_6_8916_12
theorem j_6_8928_24 : span (Z 6) 24 8928 = true := @span_join (Z 6) 12 8928 12 h_6_8928_12 h_6_8940_12
theorem j_6_8952_24 : span (Z 6) 24 8952 = true := @span_join (Z 6) 12 8952 12 h_6_8952_12 h_6_8964_12
theorem j_6_8976_24 : span (Z 6) 24 8976 = true := @span_join (Z 6) 12 8976 12 h_6_8976_12 h_6_8988_12
theorem j_6_9000_24 : span (Z 6) 24 9000 = true := @span_join (Z 6) 12 9000 12 h_6_9000_12 h_6_9012_12
theorem j_6_9024_24 : span (Z 6) 24 9024 = true := @span_join (Z 6) 12 9024 12 h_6_9024_12 h_6_9036_12
theorem j_6_9048_24 : span (Z 6) 24 9048 = true := @span_join (Z 6) 12 9048 12 h_6_9048_12 h_6_9060_12
theorem j_6_9072_24 : span (Z 6) 24 9072 = true := @span_join (Z 6) 12 9072 12 h_6_9072_12 h_6_9084_12
theorem j_6_9096_24 : span (Z 6) 24 9096 = true := @span_join (Z 6) 12 9096 12 h_6_9096_12 h_6_9108_12
theorem j_6_9120_24 : span (Z 6) 24 9120 = true := @span_join (Z 6) 12 9120 12 h_6_9120_12 h_6_9132_12
theorem j_6_9144_24 : span (Z 6) 24 9144 = true := @span_join (Z 6) 12 9144 12 h_6_9144_12 h_6_9156_12
theorem j_6_9168_24 : span (Z 6) 24 9168 = true := @span_join (Z 6) 12 9168 12 h_6_9168_12 h_6_9180_12
theorem j_6_9192_24 : span (Z 6) 24 9192 = true := @span_join (Z 6) 12 9192 12 h_6_9192_12 h_6_9204_12
theorem j_6_9216_24 : span (Z 6) 24 9216 = true := @span_join (Z 6) 12 9216 12 h_6_9216_12 h_6_9228_12
theorem j_6_9240_24 : span (Z 6) 24 9240 = true := @span_join (Z 6) 12 9240 12 h_6_9240_12 h_6_9252_12
theorem j_6_9264_24 : span (Z 6) 24 9264 = true := @span_join (Z 6) 12 9264 12 h_6_9264_12 h_6_9276_12
theorem j_6_9288_24 : span (Z 6) 24 9288 = true := @span_join (Z 6) 12 9288 12 h_6_9288_12 h_6_9300_12
theorem j_6_9312_24 : span (Z 6) 24 9312 = true := @span_join (Z 6) 12 9312 12 h_6_9312_12 h_6_9324_12
theorem j_6_9336_24 : span (Z 6) 24 9336 = true := @span_join (Z 6) 12 9336 12 h_6_9336_12 h_6_9348_12
theorem j_6_9360_24 : span (Z 6) 24 9360 = true := @span_join (Z 6) 12 9360 12 h_6_9360_12 h_6_9372_12
theorem j_6_9384_24 : span (Z 6) 24 9384 = true := @span_join (Z 6) 12 9384 12 h_6_9384_12 h_6_9396_12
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
theorem j_6_5472_48 : span (Z 6) 48 5472 = true := @span_join (Z 6) 24 5472 24 j_6_5472_24 j_6_5496_24
theorem j_6_5520_48 : span (Z 6) 48 5520 = true := @span_join (Z 6) 24 5520 24 j_6_5520_24 j_6_5544_24
theorem j_6_5568_48 : span (Z 6) 48 5568 = true := @span_join (Z 6) 24 5568 24 j_6_5568_24 j_6_5592_24
theorem j_6_5616_48 : span (Z 6) 48 5616 = true := @span_join (Z 6) 24 5616 24 j_6_5616_24 j_6_5640_24
theorem j_6_5664_48 : span (Z 6) 48 5664 = true := @span_join (Z 6) 24 5664 24 j_6_5664_24 j_6_5688_24
theorem j_6_5712_48 : span (Z 6) 48 5712 = true := @span_join (Z 6) 24 5712 24 j_6_5712_24 j_6_5736_24
theorem j_6_5760_48 : span (Z 6) 48 5760 = true := @span_join (Z 6) 24 5760 24 j_6_5760_24 j_6_5784_24
theorem j_6_5808_48 : span (Z 6) 48 5808 = true := @span_join (Z 6) 24 5808 24 j_6_5808_24 j_6_5832_24
theorem j_6_5856_48 : span (Z 6) 48 5856 = true := @span_join (Z 6) 24 5856 24 j_6_5856_24 j_6_5880_24
theorem j_6_5904_48 : span (Z 6) 48 5904 = true := @span_join (Z 6) 24 5904 24 j_6_5904_24 j_6_5928_24
theorem j_6_5952_48 : span (Z 6) 48 5952 = true := @span_join (Z 6) 24 5952 24 j_6_5952_24 j_6_5976_24
theorem j_6_6000_48 : span (Z 6) 48 6000 = true := @span_join (Z 6) 24 6000 24 j_6_6000_24 j_6_6024_24
theorem j_6_6048_48 : span (Z 6) 48 6048 = true := @span_join (Z 6) 24 6048 24 j_6_6048_24 j_6_6072_24
theorem j_6_6096_48 : span (Z 6) 48 6096 = true := @span_join (Z 6) 24 6096 24 j_6_6096_24 j_6_6120_24
theorem j_6_6144_48 : span (Z 6) 48 6144 = true := @span_join (Z 6) 24 6144 24 j_6_6144_24 j_6_6168_24
theorem j_6_6192_48 : span (Z 6) 48 6192 = true := @span_join (Z 6) 24 6192 24 j_6_6192_24 j_6_6216_24
theorem j_6_6240_48 : span (Z 6) 48 6240 = true := @span_join (Z 6) 24 6240 24 j_6_6240_24 j_6_6264_24
theorem j_6_6288_48 : span (Z 6) 48 6288 = true := @span_join (Z 6) 24 6288 24 j_6_6288_24 j_6_6312_24
theorem j_6_6336_48 : span (Z 6) 48 6336 = true := @span_join (Z 6) 24 6336 24 j_6_6336_24 j_6_6360_24
theorem j_6_6384_48 : span (Z 6) 48 6384 = true := @span_join (Z 6) 24 6384 24 j_6_6384_24 j_6_6408_24
theorem j_6_6432_48 : span (Z 6) 48 6432 = true := @span_join (Z 6) 24 6432 24 j_6_6432_24 j_6_6456_24
theorem j_6_6480_48 : span (Z 6) 48 6480 = true := @span_join (Z 6) 24 6480 24 j_6_6480_24 j_6_6504_24
theorem j_6_6528_48 : span (Z 6) 48 6528 = true := @span_join (Z 6) 24 6528 24 j_6_6528_24 j_6_6552_24
theorem j_6_6576_48 : span (Z 6) 48 6576 = true := @span_join (Z 6) 24 6576 24 j_6_6576_24 j_6_6600_24
theorem j_6_6624_48 : span (Z 6) 48 6624 = true := @span_join (Z 6) 24 6624 24 j_6_6624_24 j_6_6648_24
theorem j_6_6672_48 : span (Z 6) 48 6672 = true := @span_join (Z 6) 24 6672 24 j_6_6672_24 j_6_6696_24
theorem j_6_6720_48 : span (Z 6) 48 6720 = true := @span_join (Z 6) 24 6720 24 j_6_6720_24 j_6_6744_24
theorem j_6_6768_48 : span (Z 6) 48 6768 = true := @span_join (Z 6) 24 6768 24 j_6_6768_24 j_6_6792_24
theorem j_6_6816_48 : span (Z 6) 48 6816 = true := @span_join (Z 6) 24 6816 24 j_6_6816_24 j_6_6840_24
theorem j_6_6864_48 : span (Z 6) 48 6864 = true := @span_join (Z 6) 24 6864 24 j_6_6864_24 j_6_6888_24
theorem j_6_6912_48 : span (Z 6) 48 6912 = true := @span_join (Z 6) 24 6912 24 j_6_6912_24 j_6_6936_24
theorem j_6_6960_48 : span (Z 6) 48 6960 = true := @span_join (Z 6) 24 6960 24 j_6_6960_24 j_6_6984_24
theorem j_6_7008_48 : span (Z 6) 48 7008 = true := @span_join (Z 6) 24 7008 24 j_6_7008_24 j_6_7032_24
theorem j_6_7056_48 : span (Z 6) 48 7056 = true := @span_join (Z 6) 24 7056 24 j_6_7056_24 j_6_7080_24
theorem j_6_7104_48 : span (Z 6) 48 7104 = true := @span_join (Z 6) 24 7104 24 j_6_7104_24 j_6_7128_24
theorem j_6_7152_48 : span (Z 6) 48 7152 = true := @span_join (Z 6) 24 7152 24 j_6_7152_24 j_6_7176_24
theorem j_6_7200_48 : span (Z 6) 48 7200 = true := @span_join (Z 6) 24 7200 24 j_6_7200_24 j_6_7224_24
theorem j_6_7248_48 : span (Z 6) 48 7248 = true := @span_join (Z 6) 24 7248 24 j_6_7248_24 j_6_7272_24
theorem j_6_7296_48 : span (Z 6) 48 7296 = true := @span_join (Z 6) 24 7296 24 j_6_7296_24 j_6_7320_24
theorem j_6_7344_48 : span (Z 6) 48 7344 = true := @span_join (Z 6) 24 7344 24 j_6_7344_24 j_6_7368_24
theorem j_6_7392_48 : span (Z 6) 48 7392 = true := @span_join (Z 6) 24 7392 24 j_6_7392_24 j_6_7416_24
theorem j_6_7440_48 : span (Z 6) 48 7440 = true := @span_join (Z 6) 24 7440 24 j_6_7440_24 j_6_7464_24
theorem j_6_7488_48 : span (Z 6) 48 7488 = true := @span_join (Z 6) 24 7488 24 j_6_7488_24 j_6_7512_24
theorem j_6_7536_48 : span (Z 6) 48 7536 = true := @span_join (Z 6) 24 7536 24 j_6_7536_24 j_6_7560_24
theorem j_6_7584_48 : span (Z 6) 48 7584 = true := @span_join (Z 6) 24 7584 24 j_6_7584_24 j_6_7608_24
theorem j_6_7632_48 : span (Z 6) 48 7632 = true := @span_join (Z 6) 24 7632 24 j_6_7632_24 j_6_7656_24
theorem j_6_7680_48 : span (Z 6) 48 7680 = true := @span_join (Z 6) 24 7680 24 j_6_7680_24 j_6_7704_24
theorem j_6_7728_48 : span (Z 6) 48 7728 = true := @span_join (Z 6) 24 7728 24 j_6_7728_24 j_6_7752_24
theorem j_6_7776_48 : span (Z 6) 48 7776 = true := @span_join (Z 6) 24 7776 24 j_6_7776_24 j_6_7800_24
theorem j_6_7824_48 : span (Z 6) 48 7824 = true := @span_join (Z 6) 24 7824 24 j_6_7824_24 j_6_7848_24
theorem j_6_7872_48 : span (Z 6) 48 7872 = true := @span_join (Z 6) 24 7872 24 j_6_7872_24 j_6_7896_24
theorem j_6_7920_48 : span (Z 6) 48 7920 = true := @span_join (Z 6) 24 7920 24 j_6_7920_24 j_6_7944_24
theorem j_6_7968_48 : span (Z 6) 48 7968 = true := @span_join (Z 6) 24 7968 24 j_6_7968_24 j_6_7992_24
theorem j_6_8016_48 : span (Z 6) 48 8016 = true := @span_join (Z 6) 24 8016 24 j_6_8016_24 j_6_8040_24
theorem j_6_8064_48 : span (Z 6) 48 8064 = true := @span_join (Z 6) 24 8064 24 j_6_8064_24 j_6_8088_24
theorem j_6_8112_48 : span (Z 6) 48 8112 = true := @span_join (Z 6) 24 8112 24 j_6_8112_24 j_6_8136_24
theorem j_6_8160_48 : span (Z 6) 48 8160 = true := @span_join (Z 6) 24 8160 24 j_6_8160_24 j_6_8184_24
theorem j_6_8208_48 : span (Z 6) 48 8208 = true := @span_join (Z 6) 24 8208 24 j_6_8208_24 j_6_8232_24
theorem j_6_8256_48 : span (Z 6) 48 8256 = true := @span_join (Z 6) 24 8256 24 j_6_8256_24 j_6_8280_24
theorem j_6_8304_48 : span (Z 6) 48 8304 = true := @span_join (Z 6) 24 8304 24 j_6_8304_24 j_6_8328_24
theorem j_6_8352_48 : span (Z 6) 48 8352 = true := @span_join (Z 6) 24 8352 24 j_6_8352_24 j_6_8376_24
theorem j_6_8400_48 : span (Z 6) 48 8400 = true := @span_join (Z 6) 24 8400 24 j_6_8400_24 j_6_8424_24
theorem j_6_8448_48 : span (Z 6) 48 8448 = true := @span_join (Z 6) 24 8448 24 j_6_8448_24 j_6_8472_24
theorem j_6_8496_48 : span (Z 6) 48 8496 = true := @span_join (Z 6) 24 8496 24 j_6_8496_24 j_6_8520_24
theorem j_6_8544_48 : span (Z 6) 48 8544 = true := @span_join (Z 6) 24 8544 24 j_6_8544_24 j_6_8568_24
theorem j_6_8592_48 : span (Z 6) 48 8592 = true := @span_join (Z 6) 24 8592 24 j_6_8592_24 j_6_8616_24
theorem j_6_8640_48 : span (Z 6) 48 8640 = true := @span_join (Z 6) 24 8640 24 j_6_8640_24 j_6_8664_24
theorem j_6_8688_48 : span (Z 6) 48 8688 = true := @span_join (Z 6) 24 8688 24 j_6_8688_24 j_6_8712_24
theorem j_6_8736_48 : span (Z 6) 48 8736 = true := @span_join (Z 6) 24 8736 24 j_6_8736_24 j_6_8760_24
theorem j_6_8784_48 : span (Z 6) 48 8784 = true := @span_join (Z 6) 24 8784 24 j_6_8784_24 j_6_8808_24
theorem j_6_8832_48 : span (Z 6) 48 8832 = true := @span_join (Z 6) 24 8832 24 j_6_8832_24 j_6_8856_24
theorem j_6_8880_48 : span (Z 6) 48 8880 = true := @span_join (Z 6) 24 8880 24 j_6_8880_24 j_6_8904_24
theorem j_6_8928_48 : span (Z 6) 48 8928 = true := @span_join (Z 6) 24 8928 24 j_6_8928_24 j_6_8952_24
theorem j_6_8976_48 : span (Z 6) 48 8976 = true := @span_join (Z 6) 24 8976 24 j_6_8976_24 j_6_9000_24
theorem j_6_9024_48 : span (Z 6) 48 9024 = true := @span_join (Z 6) 24 9024 24 j_6_9024_24 j_6_9048_24
theorem j_6_9072_48 : span (Z 6) 48 9072 = true := @span_join (Z 6) 24 9072 24 j_6_9072_24 j_6_9096_24
theorem j_6_9120_48 : span (Z 6) 48 9120 = true := @span_join (Z 6) 24 9120 24 j_6_9120_24 j_6_9144_24
theorem j_6_9168_48 : span (Z 6) 48 9168 = true := @span_join (Z 6) 24 9168 24 j_6_9168_24 j_6_9192_24
theorem j_6_9216_48 : span (Z 6) 48 9216 = true := @span_join (Z 6) 24 9216 24 j_6_9216_24 j_6_9240_24
theorem j_6_9264_48 : span (Z 6) 48 9264 = true := @span_join (Z 6) 24 9264 24 j_6_9264_24 j_6_9288_24
theorem j_6_9312_48 : span (Z 6) 48 9312 = true := @span_join (Z 6) 24 9312 24 j_6_9312_24 j_6_9336_24
theorem j_6_9360_48 : span (Z 6) 48 9360 = true := @span_join (Z 6) 24 9360 24 j_6_9360_24 j_6_9384_24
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
theorem j_6_5472_96 : span (Z 6) 96 5472 = true := @span_join (Z 6) 48 5472 48 j_6_5472_48 j_6_5520_48
theorem j_6_5568_96 : span (Z 6) 96 5568 = true := @span_join (Z 6) 48 5568 48 j_6_5568_48 j_6_5616_48
theorem j_6_5664_96 : span (Z 6) 96 5664 = true := @span_join (Z 6) 48 5664 48 j_6_5664_48 j_6_5712_48
theorem j_6_5760_96 : span (Z 6) 96 5760 = true := @span_join (Z 6) 48 5760 48 j_6_5760_48 j_6_5808_48
theorem j_6_5856_96 : span (Z 6) 96 5856 = true := @span_join (Z 6) 48 5856 48 j_6_5856_48 j_6_5904_48
theorem j_6_5952_96 : span (Z 6) 96 5952 = true := @span_join (Z 6) 48 5952 48 j_6_5952_48 j_6_6000_48
theorem j_6_6048_96 : span (Z 6) 96 6048 = true := @span_join (Z 6) 48 6048 48 j_6_6048_48 j_6_6096_48
theorem j_6_6144_96 : span (Z 6) 96 6144 = true := @span_join (Z 6) 48 6144 48 j_6_6144_48 j_6_6192_48
theorem j_6_6240_96 : span (Z 6) 96 6240 = true := @span_join (Z 6) 48 6240 48 j_6_6240_48 j_6_6288_48
theorem j_6_6336_96 : span (Z 6) 96 6336 = true := @span_join (Z 6) 48 6336 48 j_6_6336_48 j_6_6384_48
theorem j_6_6432_96 : span (Z 6) 96 6432 = true := @span_join (Z 6) 48 6432 48 j_6_6432_48 j_6_6480_48
theorem j_6_6528_96 : span (Z 6) 96 6528 = true := @span_join (Z 6) 48 6528 48 j_6_6528_48 j_6_6576_48
theorem j_6_6624_96 : span (Z 6) 96 6624 = true := @span_join (Z 6) 48 6624 48 j_6_6624_48 j_6_6672_48
theorem j_6_6720_96 : span (Z 6) 96 6720 = true := @span_join (Z 6) 48 6720 48 j_6_6720_48 j_6_6768_48
theorem j_6_6816_96 : span (Z 6) 96 6816 = true := @span_join (Z 6) 48 6816 48 j_6_6816_48 j_6_6864_48
theorem j_6_6912_96 : span (Z 6) 96 6912 = true := @span_join (Z 6) 48 6912 48 j_6_6912_48 j_6_6960_48
theorem j_6_7008_96 : span (Z 6) 96 7008 = true := @span_join (Z 6) 48 7008 48 j_6_7008_48 j_6_7056_48
theorem j_6_7104_96 : span (Z 6) 96 7104 = true := @span_join (Z 6) 48 7104 48 j_6_7104_48 j_6_7152_48
theorem j_6_7200_96 : span (Z 6) 96 7200 = true := @span_join (Z 6) 48 7200 48 j_6_7200_48 j_6_7248_48
theorem j_6_7296_96 : span (Z 6) 96 7296 = true := @span_join (Z 6) 48 7296 48 j_6_7296_48 j_6_7344_48
theorem j_6_7392_96 : span (Z 6) 96 7392 = true := @span_join (Z 6) 48 7392 48 j_6_7392_48 j_6_7440_48
theorem j_6_7488_96 : span (Z 6) 96 7488 = true := @span_join (Z 6) 48 7488 48 j_6_7488_48 j_6_7536_48
theorem j_6_7584_96 : span (Z 6) 96 7584 = true := @span_join (Z 6) 48 7584 48 j_6_7584_48 j_6_7632_48
theorem j_6_7680_96 : span (Z 6) 96 7680 = true := @span_join (Z 6) 48 7680 48 j_6_7680_48 j_6_7728_48
theorem j_6_7776_96 : span (Z 6) 96 7776 = true := @span_join (Z 6) 48 7776 48 j_6_7776_48 j_6_7824_48
theorem j_6_7872_96 : span (Z 6) 96 7872 = true := @span_join (Z 6) 48 7872 48 j_6_7872_48 j_6_7920_48
theorem j_6_7968_96 : span (Z 6) 96 7968 = true := @span_join (Z 6) 48 7968 48 j_6_7968_48 j_6_8016_48
theorem j_6_8064_96 : span (Z 6) 96 8064 = true := @span_join (Z 6) 48 8064 48 j_6_8064_48 j_6_8112_48
theorem j_6_8160_96 : span (Z 6) 96 8160 = true := @span_join (Z 6) 48 8160 48 j_6_8160_48 j_6_8208_48
theorem j_6_8256_96 : span (Z 6) 96 8256 = true := @span_join (Z 6) 48 8256 48 j_6_8256_48 j_6_8304_48
theorem j_6_8352_96 : span (Z 6) 96 8352 = true := @span_join (Z 6) 48 8352 48 j_6_8352_48 j_6_8400_48
theorem j_6_8448_96 : span (Z 6) 96 8448 = true := @span_join (Z 6) 48 8448 48 j_6_8448_48 j_6_8496_48
theorem j_6_8544_96 : span (Z 6) 96 8544 = true := @span_join (Z 6) 48 8544 48 j_6_8544_48 j_6_8592_48
theorem j_6_8640_96 : span (Z 6) 96 8640 = true := @span_join (Z 6) 48 8640 48 j_6_8640_48 j_6_8688_48
theorem j_6_8736_96 : span (Z 6) 96 8736 = true := @span_join (Z 6) 48 8736 48 j_6_8736_48 j_6_8784_48
theorem j_6_8832_96 : span (Z 6) 96 8832 = true := @span_join (Z 6) 48 8832 48 j_6_8832_48 j_6_8880_48
theorem j_6_8928_96 : span (Z 6) 96 8928 = true := @span_join (Z 6) 48 8928 48 j_6_8928_48 j_6_8976_48
theorem j_6_9024_96 : span (Z 6) 96 9024 = true := @span_join (Z 6) 48 9024 48 j_6_9024_48 j_6_9072_48
theorem j_6_9120_96 : span (Z 6) 96 9120 = true := @span_join (Z 6) 48 9120 48 j_6_9120_48 j_6_9168_48
theorem j_6_9216_96 : span (Z 6) 96 9216 = true := @span_join (Z 6) 48 9216 48 j_6_9216_48 j_6_9264_48
theorem j_6_9312_96 : span (Z 6) 96 9312 = true := @span_join (Z 6) 48 9312 48 j_6_9312_48 j_6_9360_48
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
theorem j_6_5376_192 : span (Z 6) 192 5376 = true := @span_join (Z 6) 96 5376 96 j_6_5376_96 j_6_5472_96
theorem j_6_5568_192 : span (Z 6) 192 5568 = true := @span_join (Z 6) 96 5568 96 j_6_5568_96 j_6_5664_96
theorem j_6_5760_192 : span (Z 6) 192 5760 = true := @span_join (Z 6) 96 5760 96 j_6_5760_96 j_6_5856_96
theorem j_6_5952_192 : span (Z 6) 192 5952 = true := @span_join (Z 6) 96 5952 96 j_6_5952_96 j_6_6048_96
theorem j_6_6144_192 : span (Z 6) 192 6144 = true := @span_join (Z 6) 96 6144 96 j_6_6144_96 j_6_6240_96
theorem j_6_6336_192 : span (Z 6) 192 6336 = true := @span_join (Z 6) 96 6336 96 j_6_6336_96 j_6_6432_96
theorem j_6_6528_192 : span (Z 6) 192 6528 = true := @span_join (Z 6) 96 6528 96 j_6_6528_96 j_6_6624_96
theorem j_6_6720_192 : span (Z 6) 192 6720 = true := @span_join (Z 6) 96 6720 96 j_6_6720_96 j_6_6816_96
theorem j_6_6912_192 : span (Z 6) 192 6912 = true := @span_join (Z 6) 96 6912 96 j_6_6912_96 j_6_7008_96
theorem j_6_7104_192 : span (Z 6) 192 7104 = true := @span_join (Z 6) 96 7104 96 j_6_7104_96 j_6_7200_96
theorem j_6_7296_192 : span (Z 6) 192 7296 = true := @span_join (Z 6) 96 7296 96 j_6_7296_96 j_6_7392_96
theorem j_6_7488_192 : span (Z 6) 192 7488 = true := @span_join (Z 6) 96 7488 96 j_6_7488_96 j_6_7584_96
theorem j_6_7680_192 : span (Z 6) 192 7680 = true := @span_join (Z 6) 96 7680 96 j_6_7680_96 j_6_7776_96
theorem j_6_7872_192 : span (Z 6) 192 7872 = true := @span_join (Z 6) 96 7872 96 j_6_7872_96 j_6_7968_96
theorem j_6_8064_192 : span (Z 6) 192 8064 = true := @span_join (Z 6) 96 8064 96 j_6_8064_96 j_6_8160_96
theorem j_6_8256_192 : span (Z 6) 192 8256 = true := @span_join (Z 6) 96 8256 96 j_6_8256_96 j_6_8352_96
theorem j_6_8448_192 : span (Z 6) 192 8448 = true := @span_join (Z 6) 96 8448 96 j_6_8448_96 j_6_8544_96
theorem j_6_8640_192 : span (Z 6) 192 8640 = true := @span_join (Z 6) 96 8640 96 j_6_8640_96 j_6_8736_96
theorem j_6_8832_192 : span (Z 6) 192 8832 = true := @span_join (Z 6) 96 8832 96 j_6_8832_96 j_6_8928_96
theorem j_6_9024_192 : span (Z 6) 192 9024 = true := @span_join (Z 6) 96 9024 96 j_6_9024_96 j_6_9120_96
theorem j_6_9216_192 : span (Z 6) 192 9216 = true := @span_join (Z 6) 96 9216 96 j_6_9216_96 j_6_9312_96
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
theorem j_6_5376_384 : span (Z 6) 384 5376 = true := @span_join (Z 6) 192 5376 192 j_6_5376_192 j_6_5568_192
theorem j_6_5760_384 : span (Z 6) 384 5760 = true := @span_join (Z 6) 192 5760 192 j_6_5760_192 j_6_5952_192
theorem j_6_6144_384 : span (Z 6) 384 6144 = true := @span_join (Z 6) 192 6144 192 j_6_6144_192 j_6_6336_192
theorem j_6_6528_384 : span (Z 6) 384 6528 = true := @span_join (Z 6) 192 6528 192 j_6_6528_192 j_6_6720_192
theorem j_6_6912_384 : span (Z 6) 384 6912 = true := @span_join (Z 6) 192 6912 192 j_6_6912_192 j_6_7104_192
theorem j_6_7296_384 : span (Z 6) 384 7296 = true := @span_join (Z 6) 192 7296 192 j_6_7296_192 j_6_7488_192
theorem j_6_7680_384 : span (Z 6) 384 7680 = true := @span_join (Z 6) 192 7680 192 j_6_7680_192 j_6_7872_192
theorem j_6_8064_384 : span (Z 6) 384 8064 = true := @span_join (Z 6) 192 8064 192 j_6_8064_192 j_6_8256_192
theorem j_6_8448_384 : span (Z 6) 384 8448 = true := @span_join (Z 6) 192 8448 192 j_6_8448_192 j_6_8640_192
theorem j_6_8832_384 : span (Z 6) 384 8832 = true := @span_join (Z 6) 192 8832 192 j_6_8832_192 j_6_9024_192
theorem j_6_9216_193 : span (Z 6) 193 9216 = true := @span_join (Z 6) 192 9216 1 j_6_9216_192 h_6_9408_1
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_2304_768 : span (Z 6) 768 2304 = true := @span_join (Z 6) 384 2304 384 j_6_2304_384 j_6_2688_384
theorem j_6_3072_768 : span (Z 6) 768 3072 = true := @span_join (Z 6) 384 3072 384 j_6_3072_384 j_6_3456_384
theorem j_6_3840_768 : span (Z 6) 768 3840 = true := @span_join (Z 6) 384 3840 384 j_6_3840_384 j_6_4224_384
theorem j_6_4608_768 : span (Z 6) 768 4608 = true := @span_join (Z 6) 384 4608 384 j_6_4608_384 j_6_4992_384
theorem j_6_5376_768 : span (Z 6) 768 5376 = true := @span_join (Z 6) 384 5376 384 j_6_5376_384 j_6_5760_384
theorem j_6_6144_768 : span (Z 6) 768 6144 = true := @span_join (Z 6) 384 6144 384 j_6_6144_384 j_6_6528_384
theorem j_6_6912_768 : span (Z 6) 768 6912 = true := @span_join (Z 6) 384 6912 384 j_6_6912_384 j_6_7296_384
theorem j_6_7680_768 : span (Z 6) 768 7680 = true := @span_join (Z 6) 384 7680 384 j_6_7680_384 j_6_8064_384
theorem j_6_8448_768 : span (Z 6) 768 8448 = true := @span_join (Z 6) 384 8448 384 j_6_8448_384 j_6_8832_384
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_1536 : span (Z 6) 1536 1536 = true := @span_join (Z 6) 768 1536 768 j_6_1536_768 j_6_2304_768
theorem j_6_3072_1536 : span (Z 6) 1536 3072 = true := @span_join (Z 6) 768 3072 768 j_6_3072_768 j_6_3840_768
theorem j_6_4608_1536 : span (Z 6) 1536 4608 = true := @span_join (Z 6) 768 4608 768 j_6_4608_768 j_6_5376_768
theorem j_6_6144_1536 : span (Z 6) 1536 6144 = true := @span_join (Z 6) 768 6144 768 j_6_6144_768 j_6_6912_768
theorem j_6_7680_1536 : span (Z 6) 1536 7680 = true := @span_join (Z 6) 768 7680 768 j_6_7680_768 j_6_8448_768
theorem j_6_0_3072 : span (Z 6) 3072 0 = true := @span_join (Z 6) 1536 0 1536 j_6_0_1536 j_6_1536_1536
theorem j_6_3072_3072 : span (Z 6) 3072 3072 = true := @span_join (Z 6) 1536 3072 1536 j_6_3072_1536 j_6_4608_1536
theorem j_6_6144_3072 : span (Z 6) 3072 6144 = true := @span_join (Z 6) 1536 6144 1536 j_6_6144_1536 j_6_7680_1536
theorem j_6_0_6144 : span (Z 6) 6144 0 = true := @span_join (Z 6) 3072 0 3072 j_6_0_3072 j_6_3072_3072
theorem j_6_6144_3265 : span (Z 6) 3265 6144 = true := @span_join (Z 6) 3072 6144 193 j_6_6144_3072 j_6_9216_193
theorem j_6_0_9409 : span (Z 6) 9409 0 = true := @span_join (Z 6) 6144 0 3265 j_6_0_6144 j_6_6144_3265
theorem z_6 : span (Z 6) 9409 0 = true := j_6_0_9409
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
theorem h_7_1176_12 : span (Z 7) 12 1176 = true := by decide +kernel
theorem h_7_1188_12 : span (Z 7) 12 1188 = true := by decide +kernel
theorem h_7_1200_12 : span (Z 7) 12 1200 = true := by decide +kernel
theorem h_7_1212_12 : span (Z 7) 12 1212 = true := by decide +kernel
theorem h_7_1224_12 : span (Z 7) 12 1224 = true := by decide +kernel
theorem h_7_1236_12 : span (Z 7) 12 1236 = true := by decide +kernel
theorem h_7_1248_12 : span (Z 7) 12 1248 = true := by decide +kernel
theorem h_7_1260_12 : span (Z 7) 12 1260 = true := by decide +kernel
theorem h_7_1272_12 : span (Z 7) 12 1272 = true := by decide +kernel
theorem h_7_1284_12 : span (Z 7) 12 1284 = true := by decide +kernel
theorem h_7_1296_12 : span (Z 7) 12 1296 = true := by decide +kernel
theorem h_7_1308_12 : span (Z 7) 12 1308 = true := by decide +kernel
theorem h_7_1320_12 : span (Z 7) 12 1320 = true := by decide +kernel
theorem h_7_1332_12 : span (Z 7) 12 1332 = true := by decide +kernel
theorem h_7_1344_7 : span (Z 7) 7 1344 = true := by decide +kernel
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
theorem j_7_1176_24 : span (Z 7) 24 1176 = true := @span_join (Z 7) 12 1176 12 h_7_1176_12 h_7_1188_12
theorem j_7_1200_24 : span (Z 7) 24 1200 = true := @span_join (Z 7) 12 1200 12 h_7_1200_12 h_7_1212_12
theorem j_7_1224_24 : span (Z 7) 24 1224 = true := @span_join (Z 7) 12 1224 12 h_7_1224_12 h_7_1236_12
theorem j_7_1248_24 : span (Z 7) 24 1248 = true := @span_join (Z 7) 12 1248 12 h_7_1248_12 h_7_1260_12
theorem j_7_1272_24 : span (Z 7) 24 1272 = true := @span_join (Z 7) 12 1272 12 h_7_1272_12 h_7_1284_12
theorem j_7_1296_24 : span (Z 7) 24 1296 = true := @span_join (Z 7) 12 1296 12 h_7_1296_12 h_7_1308_12
theorem j_7_1320_24 : span (Z 7) 24 1320 = true := @span_join (Z 7) 12 1320 12 h_7_1320_12 h_7_1332_12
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
theorem j_7_1152_48 : span (Z 7) 48 1152 = true := @span_join (Z 7) 24 1152 24 j_7_1152_24 j_7_1176_24
theorem j_7_1200_48 : span (Z 7) 48 1200 = true := @span_join (Z 7) 24 1200 24 j_7_1200_24 j_7_1224_24
theorem j_7_1248_48 : span (Z 7) 48 1248 = true := @span_join (Z 7) 24 1248 24 j_7_1248_24 j_7_1272_24
theorem j_7_1296_48 : span (Z 7) 48 1296 = true := @span_join (Z 7) 24 1296 24 j_7_1296_24 j_7_1320_24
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
theorem j_7_1152_96 : span (Z 7) 96 1152 = true := @span_join (Z 7) 48 1152 48 j_7_1152_48 j_7_1200_48
theorem j_7_1248_96 : span (Z 7) 96 1248 = true := @span_join (Z 7) 48 1248 48 j_7_1248_48 j_7_1296_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_192 : span (Z 7) 192 960 = true := @span_join (Z 7) 96 960 96 j_7_960_96 j_7_1056_96
theorem j_7_1152_192 : span (Z 7) 192 1152 = true := @span_join (Z 7) 96 1152 96 j_7_1152_96 j_7_1248_96
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_384 : span (Z 7) 384 768 = true := @span_join (Z 7) 192 768 192 j_7_768_192 j_7_960_192
theorem j_7_1152_199 : span (Z 7) 199 1152 = true := @span_join (Z 7) 192 1152 7 j_7_1152_192 h_7_1344_7
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_768_583 : span (Z 7) 583 768 = true := @span_join (Z 7) 384 768 199 j_7_768_384 j_7_1152_199
theorem j_7_0_1351 : span (Z 7) 1351 0 = true := @span_join (Z 7) 768 0 583 j_7_0_768 j_7_768_583
theorem z_7 : span (Z 7) 1351 0 = true := j_7_0_1351
theorem h_8_0_12 : span (Z 8) 12 0 = true := by decide +kernel
theorem h_8_12_12 : span (Z 8) 12 12 = true := by decide +kernel
theorem h_8_24_12 : span (Z 8) 12 24 = true := by decide +kernel
theorem h_8_36_5 : span (Z 8) 5 36 = true := by decide +kernel
theorem j_8_0_24 : span (Z 8) 24 0 = true := @span_join (Z 8) 12 0 12 h_8_0_12 h_8_12_12
theorem j_8_24_17 : span (Z 8) 17 24 = true := @span_join (Z 8) 12 24 5 h_8_24_12 h_8_36_5
theorem j_8_0_41 : span (Z 8) 41 0 = true := @span_join (Z 8) 24 0 17 j_8_0_24 j_8_24_17
theorem z_8 : span (Z 8) 41 0 = true := j_8_0_41
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 5 fT t → 10 ≤ t := by
  refine prove_base 5 175 9 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (5 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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
