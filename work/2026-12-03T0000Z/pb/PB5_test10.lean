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
def fT : BFn 5 := fun x => (2475925386 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31, 1, 3, 7, 8, 9, 10, 11, 12, 15, 16, 17, 20, 23, 24, 25, 28, 31]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2aaaf5557aaabd55, 0x5eaaaf5557aaabd5, 0x55eaaaf5557aaabd, 0x555eaaaf5557aaab, 0x80003ffffffff000, 0x3ffffffff00, 0x3fffe0000f, 0xfff8000000000000], fw [0x222cd116688b3445, 0x9a22cd116688b344, 0x59a22cd116688b34, 0x459a22cd116688b3, 0x7fffc0001fffffff, 0xfffffc0001ffffff, 0xffffffc0001ffff0, 0x3fffe0000], fw [0x333099984ccc2666, 0x1333099984ccc266, 0x61333099984ccc26, 0x661333099984ccc2, 0x7fffffffe0000000, 0x7fffffffe000000, 0x7fffffffffffff, 0xfffffffc00000000], fw [0x3c3f1e1f8f0fc787, 0xe3c3f1e1f8f0fc78, 0x7e3c3f1e1f8f0fc7, 0x87e3c3f1e1f8f0fc, 0x7fffffffffffffff, 0xf800000000000000, 0x7fffffffe00000, 0x0], fw [0x3fc01fe00ff007f8, 0x3fc01fe00ff007f, 0x803fc01fe00ff007, 0xf803fc01fe00ff00, 0x7fffffffffffffff, 0xffffffffffffffff, 0xff80000000000000, 0x0]]
def NN : ℕ → ℕ
  | 2 => 2
  | 3 => 8
  | 4 => 168
  | 5 => 2977
  | 6 => 5847
  | 7 => 1187
  | 8 => 38
  | 9 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xd33c0a466d4484f4]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf1c5b01ec315820a, 0xa1bfb8918bce2acc, 0x7f98f94f28f880d4, 0x21af23bd2180a963]]
def HTl4 : List ℕ := [fw [0x56d8722b55935aa2, 0x5446437252ac805b, 0x515c9898512dcfc1, 0x50295b7e4d4ea751, 0x4cafc55e4a7ea77a, 0x48fc272f478226ac, 0x46d9e124464da41e, 0x457c3bba43137dc2, 0x4310f53c41295bf3, 0x40ab1b964038c995, 0x400a4f3b3c42934e, 0x3b30c26639dffedc, 0x3979049a384da0c8, 0x3843fe5d383ccfb4, 0x3738365136d7b6aa, 0x2e6e56e32e3fdc89, 0x2d9bc93c2bb05ce9, 0x29fb152926ff678e, 0x25a616a723490f18, 0x22c57ade21af23bd, 0x219120a02056b565, 0x1ff92a9f1eb66c73, 0x1c8abe5f1bcde31b, 0x1b0d186b170fd086, 0x14c9044a11b99660, 0xee4fdd90ebc7c31, 0xda2d9ca0d66951e, 0xd57a9a90c0a49ac, 0x80da625071d535e, 0x67f0c1a04beec01, 0x49e54e203a0ca5e, 0x2616004017aa0c2], fw [0xbdb7d5a2bc2ab4d1, 0xb943bceab37ba0fd, 0xb328c2e4b17e9710, 0xac84518fab951270, 0xa70ffc62a53af478, 0xa491cbf2a12702b0, 0xa046208c9fe895c6, 0x9f28a4669c9f1b5d, 0x9b0dd2499aa2b323, 0x986b836098331e1c, 0x951dd3eb925bb069, 0x8eadb7188caf9ae5, 0x8c582c7589da1a01, 0x86ff65d48612b6f4, 0x8577038f845d3e69, 0x8290bcea815f1c8c, 0x7fb608bd747daed7, 0x6f991a7d6ca651c3, 0x6c3226fc67c37e12, 0x6736448267175d27, 0x64e8c9e564dbcd4e, 0x64d9599b64b86ec2, 0x6419b45c62403b4f, 0x62114b6561ba3163, 0x617e6db060d2b63d, 0x606d13315fd3f48d, 0x5fce00105f7669c7, 0x5e697f4b5ca850c7, 0x5b8fa0895a8a5793, 0x59fad6615982d062, 0x586e0ecf5721e6c3, 0x5720f79f57202234], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffc69d91fe8b4fd9, 0xfcefec21fcd8e3a8, 0xfc4de31cfb63f931, 0xfb1802e8f25baeaf, 0xeded05c5ed4387fe, 0xed3420d7ebfa33e7, 0xeb34d846eb125198, 0xe5271fa5e19f27e2, 0xdfde94e4dfc35fb4, 0xdf65d4eedcbe1f6b, 0xdacd98a6d8b0e294, 0xd6fb50bcd3438721, 0xd2add40dd23c5733, 0xd1e6e7b5d04512c0, 0xcfb1f3a5cf4076cb, 0xce76da4ace2af640, 0xcdb97966cabc5f37, 0xc5f6ff82c5eb7693, 0xc55f3981c27c6b0f, 0xc0495e69c0242e6e]]
def HTl5 : List ℕ := [fw [0x639535305f78cbc, 0x5f10e4b05eb8ee3, 0x5eb6bf905b93644, 0x5b3e95905aaefb2, 0x5369d9c051e9077, 0x5099b540503750d, 0x4e9fc1104c59ec4, 0x4b1754704986b9f, 0x47b57c704662026, 0x454f510044ac011, 0x44269ea043a0d5b, 0x429b15d041903ac, 0x412222903fc85d0, 0x3d456b403cc2697, 0x3c2ace103baf866, 0x3b0c58203957ed2, 0x38f9947037e5d08, 0x34a1010032a77e2, 0x31e1e7c02f766f1, 0x2b0023b02806eaf, 0x26067a80243a125, 0x233dd3e022c35b2, 0x1d7968501d65cbe, 0x1ba9be201b53083, 0x1a7e80a01a0a39a, 0x197770100ff618b, 0xee178b00dfd4c0, 0xd5c51a00b4e51a, 0x64a8c40055569c, 0x4b5266004411a5, 0x3c9476002d5db3, 0x223e14001cb2c4], fw [0xb682b560b659216, 0xb58b3050b508ceb, 0xb3786ca0b2f60b0, 0xb1ed1d20afb283f, 0xaf4dee60ad9fc04, 0xad9cd480ad56f6c, 0xab840b70a9b1562, 0xa87ae0d0a6ae7df, 0xa64c7380a6359a6, 0xa5d0f0c0a3fbf3b, 0xa1d432e0a19ac41, 0x9f7419509b08965, 0x99bf7750984fc23, 0x981017b09738c46, 0x952fe9f0919c59d, 0x90c51e108f177ca, 0x8e32a1508dc5c41, 0x8db3b8f08d240e9, 0x8b19d6608a5b78b, 0x85cd29d0854ac83, 0x845d04a08441da5, 0x82f62c1082de9cb, 0x7ff47d707ff191b, 0x7b64f5407acf9e0, 0x7650b0e0741d0f3, 0x72fa93d072ed3d2, 0x72e6c5806f3cb6c, 0x6f3b7d906d5d538, 0x6cdaf1e06a075cc, 0x69fb26d068b79af, 0x6849d7d06784a72, 0x6567cc80643d081], fw [0x13a64635137f74d4, 0x137b0f8513675143, 0x132e99c4132c8bed, 0x130ca96b12e2fa0f, 0x12e0165d12d1b00f, 0x129a8a68127a1cf8, 0x12474dca1246608a, 0x11b083fe11837a40, 0x1176ee3e11345887, 0x10f4c85310f31f93, 0x10e2c00610c85928, 0x10a4895210a0ac24, 0x108a281710870180, 0x103d6aa110141b52, 0xf9997030f723389, 0xf6aded60f4db569, 0xf4340120f37e43b, 0xefad6c90ef7a288, 0xebc7c310eba2b2f, 0xeb156ea0e868f17, 0xe8394a50e7e4afb, 0xe686cf10e5d4910, 0xe5c7abe0e336732, 0xe2b41180e080bd9, 0xdfc199f0df6a367, 0xdd5dc6c0d5f5323, 0xcf4606e0cef7a36, 0xc76aba20c6b6954, 0xc5fb0500c3c03d3, 0xc125d480c0b00f5, 0xbd9ff4f0bb76f9e, 0xb9cbed90b9635e4], fw [0x18c97cd218c66110, 0x18a2d7c718866b39, 0x186f93941866a91d, 0x183e446d18393478, 0x181fd4121810f48b, 0x180b58d3180a9ea4, 0x180a8c2b17cf4cc3, 0x1788131f177ed1f7, 0x175d4fc8175b232e, 0x1758e2be174bd4e1, 0x173f0bc4173ebb60, 0x17151b8c16e70d91, 0x16dfabb816c09796, 0x16aebe1d167de324, 0x167d0244166cd6ae, 0x163a29fc1626026e, 0x16066aaf1604bae7, 0x16026e3115fc9c30, 0x15f2944f15bdae3c, 0x15af6ac615ac643c, 0x159e90ea15966ad0, 0x158a801c15410624, 0x1536405e151143ec, 0x14f8257514dddd3e, 0x14dd8a0e14c9cf83, 0x14abf494149f0509, 0x146d519314640733, 0x145f8a26145bfd6e, 0x144b2111143a06d3, 0x143338a813faa513, 0x13e1d55a13d9f67b, 0x13d409f013ccae34], fw [0x1d9bea6a1d826e4d, 0x1d7807181d64b0d9, 0x1d40b7e71d123169, 0x1cf7dd3e1cf27161, 0x1cf09d4a1ce04275, 0x1cd8776a1cd14526, 0x1cada3151c53048b, 0x1c49e60c1c485fbc, 0x1c46f22a1c3d85d7, 0x1c39bfd81c30e90e, 0x1c2f2fa91c2357bf, 0x1c1887b31c11e711, 0x1bfb70e81bdada19, 0x1bacf7631ba430ff, 0x1b7b02431b7991fe, 0x1b6289851b5724ca, 0x1b5486941b49467b, 0x1b46f8141b46c8a9, 0x1b415d4a1b3a41ab, 0x1b2cd0611b1bc4d5, 0x1afdea001afa883f, 0x1ae2634b1abff4c5, 0x1a5f918b1a357b79, 0x1a1d29111a19bff1, 0x1a13e2eb19f690f9, 0x19f4bce219cbaee5, 0x198efbca1962d1aa, 0x195f9862194eb0a0, 0x1948a3921921e2d6, 0x1900b69b18f6d1e3, 0x18d7505d18d318a1, 0x18d2731618cd487c], fw [0x24aa926e2413dad4, 0x240f69b223aa7c3a, 0x23a405f0239f168c, 0x239a51c9238929ad, 0x237fad66236b90ff, 0x230acc3a22f43409, 0x22ba665022a217c2, 0x22807ec422702d66, 0x2239a1ae222a786c, 0x222a7036221b1063, 0x21ca86d721883770, 0x2186db64216fff68, 0x21656be921601aa4, 0x21455831213926a7, 0x20e5332620d0bc5b, 0x20bf9d9c20b60d39, 0x20b1eb51207980c1, 0x2075b1972062c7a6, 0x20091db62004469a, 0x1fe2d71f1fdfb223, 0x1fd0214b1fbdff84, 0x1fb32b971fa0a1fc, 0x1f8423161f80984e, 0x1f62b0f61f6074be, 0x1f5624471f5591b0, 0x1f2313e91f0ebcd0, 0x1f0b9d3b1eea032c, 0x1ee792db1ebc3172, 0x1e8f5d3d1e78c986, 0x1e6341e11e07848e, 0x1de677c41de121d7, 0x1dde43b31dc6e61d], fw [0x2bb42ed82bab2806, 0x2b9df8692b7a760f, 0x2b7479452b3c2fd5, 0x2ad7a5742ab0e100, 0x2aa9f9942a94551b, 0x2a86704b2a7e8c1b, 0x2a6b7ee82a512ef0, 0x2a4a41a12a30b619, 0x2a21dcf12a036c36, 0x29f95ec429f7e145, 0x29d9079429b33f3e, 0x29af54d329a608a2, 0x29a0d51f296baba3, 0x2953b49e292608be, 0x28fb212d28c3443c, 0x28af479e289cd3f2, 0x289adf8c289256a1, 0x288d1641288b4d9a, 0x288afae528617ba8, 0x2847e85d27fd7fbf, 0x27e975d727e8a785, 0x27d62cd327cc4b91, 0x27c623ac275df232, 0x27284a39271b1e92, 0x26faa9ad26ec01d6, 0x26b3746b26a0934e, 0x2676619726598c28, 0x264714ce2615e5d8, 0x2608baf325b7a274, 0x25b046b825a19d13, 0x253c90f224f270c1, 0x24e04b9d24bccff3], fw [0x323712733218aa06, 0x31d987ad31a57632, 0x319f173a3196b8f2, 0x3192df1d317a7867, 0x316d5808311b1726, 0x311899b3310c7dc7, 0x30e50f8530e46107, 0x30cae827308de604, 0x3053addb30433c38, 0x3030eea230220ffd, 0x3020d636300f196b, 0x3005155a2ff50b94, 0x2ff26d882feb1d12, 0x2fc4ba5b2f8ec0a9, 0x2f826ed72f61ec79, 0x2f3c164a2f2f5842, 0x2ecd41122ea50c6d, 0x2e8116492e8012b9, 0x2e6e56e32e5c1403, 0x2df033fa2dade1d6, 0x2da63e2d2d84adc1, 0x2d83842f2d612478, 0x2d5f47202d5a3391, 0x2d47a88a2d475bd0, 0x2d4622092d2adb59, 0x2d2a612d2d2730dd, 0x2d24f5ce2d1dbd59, 0x2d10f4af2d1068e5, 0x2cdeb4832cb8b8b4, 0x2caef0292c8f1d39, 0x2c6cfcd72c465fd0, 0x2bd13d0c2bc05e6b], fw [0x371d08f43718f876, 0x37119cba36f86c33, 0x36f7e14936eb9f39, 0x36ca2fbe3691323c, 0x368ca0493682a497, 0x3669ccb33664a431, 0x364635ce363dec2a, 0x3621f5073600c8cc, 0x35f7735835f05fc7, 0x35df315235cf4995, 0x35ccd45735ca7886, 0x35b8a20c35b4abbf, 0x35a87ba1359e59fd, 0x3599765e3590e34b, 0x3590c8e135879e74, 0x3582af103573f073, 0x354b11e53542a39d, 0x350ffa6d35072f0a, 0x34fbca3234bb997e, 0x34ad0b0e3490b8e7, 0x348f26ab3464a115, 0x3453c5ea3411c077, 0x3403ad9e33f35d8b, 0x33cd90b133be9ab4, 0x33a00fb23386c42f, 0x334a55663328f0b5, 0x3326149f331cbf2b, 0x32dadd6732d279eb, 0x32ccc88532bbfdfd, 0x32b474c732b35855, 0x329f6e883288a97d, 0x325f8d9c325f4568], fw [0x3ca7c2883c96f901, 0x3c8f708f3c7d322a, 0x3c6a8f553c57a403, 0x3c2f8e8f3c2e4489, 0x3c2be3ff3c144e9d, 0x3c106f743c044cb1, 0x3bfa977e3bdb79c9, 0x3bda1dbd3bd96b43, 0x3bacff6f3b7e2958, 0x3b642d7d3b146437, 0x3b038f9c3adff21e, 0x3abea07f3ab97200, 0x3a65af4d3a5ce922, 0x3a5afc623a5788f3, 0x3a4473d939fab4e3, 0x39cd0e5b39cc4009, 0x39b1462e39954a7d, 0x397e94023978f4d2, 0x394241aa393f585e, 0x393782d539299884, 0x39104fdd38feb716, 0x38fc485d38a78884, 0x38a595d0389ae997, 0x386f900f386919b6, 0x386252a138609479, 0x3821491137eaae9a, 0x37d9b7b537d5d6c3, 0x37904db1378bffee, 0x37784bfd3777b9b1, 0x3769dad8375cb2b0, 0x374fa65237304165, 0x372e7a17372000b6], fw [0x42717e8842207254, 0x41f2b1ef41d41524, 0x41a1f763419d4284, 0x417e86e041770565, 0x41761f4a416918e6, 0x414f20b6414c7314, 0x414bcfe6412c363c, 0x40fa55ed40ea1ef9, 0x40df39e440d667a4, 0x40cc7d7340b658f7, 0x409d9e2b409d6b5a, 0x40727b894064fd1e, 0x404930564038c995, 0x4038c2c0402cc015, 0x4027e42f4012b23c, 0x40028e5e3fe37c20, 0x3fd3cc7e3fa2129f, 0x3f997d153f9438e6, 0x3f3dcc153f325830, 0x3f2c55f73eef02ca, 0x3ec14d4a3eb62df6, 0x3e9d799d3e9c5138, 0x3e89d15b3e71bee7, 0x3e50955b3e3ee1aa, 0x3e1a89353e1a4b0a, 0x3dff56153dfbb377, 0x3de0dcb73dc1c218, 0x3dbaa64b3d97c75c, 0x3d6bf6fd3d5e0e93, 0x3d5ba6ea3d4d3002, 0x3d0bda2d3ce4e7d7, 0x3ce2ed993cc711eb], fw [0x4710da8846eac78e, 0x46c6712e46aa63d3, 0x469f3202469e2449, 0x4663c2e3465505a3, 0x462157ae46136a57, 0x460be78d45ebf6b3, 0x45dd6d2e45caca78, 0x45c2931745b25149, 0x45a586d745a35c36, 0x45a20b2d459dfbec, 0x458d7ab74583a836, 0x456a5cb3454c32b5, 0x4547e19d4542671c, 0x453ebf20452dedea, 0x4525c7d0451538f2, 0x450cd3ee44d12488, 0x44d0632444be75eb, 0x44b446ea44a1e3f2, 0x44876aa14466972e, 0x4463d23b4454ea09, 0x4442ddec4436265b, 0x442fbc7f4412ec40, 0x43fcaad143f63655, 0x43e35f4e43c2a99a, 0x43bfd25243ae09b8, 0x43a6f085439f0350, 0x43890eb6437acdaa, 0x437a517643781f87, 0x434965bf4323e483, 0x42f0164b42c8a809, 0x42c7570042c22998, 0x42ae80ab42874df4], fw [0x4be3d5b54bdfa83a, 0x4bcc0bb24b78e301, 0x4b614b994b425894, 0x4b40f1484b3c8d3d, 0x4b3c4dd64b2d960b, 0x4b25b1814b22f0e2, 0x4b04827f4af3e861, 0x4ae7f73d4ad27641, 0x4ac9dbbe4ac24a6c, 0x4a98963f4a7e821b, 0x4a57ab5a4a44853c, 0x49da4e3449d84d9d, 0x49c57bbb49404b34, 0x49401430493729f9, 0x4915f4d54901c674, 0x48f27a2d48f15785, 0x48f0c9bd48895b1f, 0x487f889e486a1c78, 0x48663d1b485e5c63, 0x485712fb484d6537, 0x484d3c7148483cb5, 0x484510e0482b9551, 0x4829ce524821a838, 0x480d43104808a217, 0x47e840ca47cc438c, 0x47c2c9d647bc5a5e, 0x47abd8b547992a18, 0x47895c044770b110, 0x47624b3d475d3c12, 0x473c032c473b8e52, 0x4738a40147257d37, 0x471d92194718e8ee], fw [0x504ae904501deb4c, 0x4fec00354fe7ea2a, 0x4fd2b0e84fcc1204, 0x4fbf6b0a4fbb8e0e, 0x4fa55a9c4fa2cb5c, 0x4f9e3ecf4f972c83, 0x4f7901ad4f452839, 0x4f23fbfe4f21de14, 0x4f1b35d34f13cb3b, 0x4f0edbd74f037b28, 0x4eef72b14ee9fbe3, 0x4edea38d4ed461ff, 0x4eccdb504ec8805b, 0x4e9a1f804e7a9185, 0x4e6502d04e5d2c01, 0x4e53972e4e17416a, 0x4e11dd0d4e102f1e, 0x4e0e710f4e05b037, 0x4df8187b4dad2a6e, 0x4da48feb4d90633f, 0x4d7c7dc34d70f0af, 0x4d6a4ebc4d593648, 0x4d4e7cc14d1e94b5, 0x4d15433e4d0e85ee, 0x4d02555b4cf7fcbb, 0x4cf15dd74cd23dba, 0x4cc982614cc38aa2, 0x4cb75c6d4cb42cf6, 0x4c5667174c4947d1, 0x4c4081a64c1ed0b6, 0x4c1aff614c1698b0, 0x4c14d6444c0f47b6], fw [0x5410bf03540aa4d7, 0x53f209e453ea88ce, 0x53e978f253e70b48, 0x53d1c3cd53b7ada8, 0x5395b293537368ea, 0x536c9c57534b59a5, 0x53167c0f52fcb3fc, 0x52f71dbb52e7e09d, 0x52cdb77d52c6b462, 0x52c3af9c52c2d268, 0x52ac1b0052a1a85c, 0x529a1f375299f17b, 0x52941449526fac37, 0x521bd35852105899, 0x52097cbc51ff5b90, 0x51fbbcd651ee7f68, 0x51ecc14051e99004, 0x51e626e251e59ef2, 0x51de2f5551da83f5, 0x51d8318851ca26de, 0x51a4e8b151a30c51, 0x5185ab23515d53a2, 0x515545b2513ee192, 0x51360ad651352280, 0x5130a5735124a3bd, 0x51246cb9511f0f30, 0x5112f41650ec913a, 0x50eb2ae050c094e2, 0x50bfe09250a935bb, 0x50a5253d509dc981, 0x50895b3450840e10, 0x505440b2504c2ad2], fw [0x583d365c58373c55, 0x5828401757fdebae, 0x57d058be57cd4c2f, 0x57cb0e7157b695db, 0x57b1364c57a6b5fc, 0x5786c6f05771133b, 0x5749e5cd57459aa5, 0x573ddaa057355d4c, 0x57202234571643f1, 0x56ea3b5a56cda435, 0x56c7ac4656be87d6, 0x56b94586569ca47c, 0x5660171756476abf, 0x56473a0d56301456, 0x5619bedf56125c77, 0x55ea15d655d69d05, 0x55c7b70c55bb5a55, 0x55a86baa55a65863, 0x559d86955595d1e3, 0x5591a23c5575faba, 0x5574a5a855703bab, 0x5567ab605567a690, 0x55615c8255392c36, 0x552ced7755109a6a, 0x550f6a8a550c3901, 0x54f759c054f05a44, 0x54c0db0f54b5e28b, 0x54ac12c354a0c919, 0x548e567854876831, 0x547fea89546ae678, 0x54605f5054464372, 0x542e99ba541aef98], fw [0x5ec8db515eb95b65, 0x5ea2f4765e7591b8, 0x5e5525c45e1bcbbe, 0x5df86ec85debd06f, 0x5dd786285db24734, 0x5da1d7a85d72a48f, 0x5d5734d75d47a7d0, 0x5d22a0d35d17d2bb, 0x5d094a055d045c3f, 0x5d0123eb5cf872c2, 0x5ce88ea45ccb8fc1, 0x5cb0114a5cabbf3f, 0x5ca68d7b5c79abe1, 0x5c7873005c5029fc, 0x5c4693bc5c2efdc1, 0x5bfdab4f5bb855b7, 0x5b79b1505b18669e, 0x5b17151e5af6d126, 0x5ad89fdb5ad7fcad, 0x5aa99ab25aa72af1, 0x5a6cf3a35a67433d, 0x5a5b03d45a4bc768, 0x5a4922655a426fa1, 0x5a0dda7759f0db94, 0x59d55d1d59cbd94e, 0x59c4ef8759ba683e, 0x59a992b75997e25d, 0x59906a0659544994, 0x592c9b7158f4730c, 0x58ee331c58a3d2f2, 0x5896f628588d82a4, 0x5852e1ec58425abd], fw [0x62cec36462cc77fb, 0x62cc40f762a55450, 0x62a2a9a0628cce3f, 0x6288bdc16284996c, 0x62816205627d844c, 0x626fab876267a694, 0x625c39ef625bd959, 0x62528dc862495c5f, 0x623aca74623511f5, 0x61f6493f61adb175, 0x615523536147c5ff, 0x613f0ee061286757, 0x61184329610984c2, 0x6105769860fe4c69, 0x60f763bf60f3ba96, 0x60f2745b60e87b3b, 0x60e713ac60e0a92f, 0x60d322f560c2d176, 0x60c23c11608b7a19, 0x6082792f607aa498, 0x6075213d6073b023, 0x606fb05f606f34c8, 0x606b8f7d6064b14b, 0x6039dccd600d11be, 0x5fe3fe325fce0010, 0x5fbe74c95fb81821, 0x5fad84755fab006d, 0x5fa50df85f9af0e4, 0x5f8185c25f601647, 0x5f4cf7ef5f3b3eac, 0x5f34c16e5f078943, 0x5ee1aae55eddb3e6], fw [0x66d3f2c866ccd5e2, 0x66cc3a2c66cae2d9, 0x66bda84166ba0987, 0x66ab0df16698d0a6, 0x669607e1665729aa, 0x66420388663b2163, 0x6604e3b365e293de, 0x65ce215265caa3cc, 0x65adec3565a97791, 0x65a72c28656ce1b0, 0x656bd5016567826c, 0x656386fc656371ee, 0x655c163265583879, 0x6553cf8a65425ac1, 0x653a9ca26537cff5, 0x652d41f5652ba685, 0x64fcb1e064e8c9e5, 0x64ce7a8564b2d188, 0x64aac58a64a74820, 0x646f3126645dd8d6, 0x644a31eb64368347, 0x641cc0b66413bacd, 0x6411b7336405e192, 0x6404229763e2f414, 0x63e02ac563df555a, 0x63d217ec63d152cb, 0x63d059c463cd2888, 0x63c4f2fa63c1c7d9, 0x63be1c79639cf03e, 0x6371ae9b63643a38, 0x636091b3635dd1c2, 0x633f9d4162d9d640], fw [0x6d7447386d60199d, 0x6d4144ad6d3c9248, 0x6d14a1496cf1493a, 0x6cdb7b546cbc385f, 0x6cbb95316c8d3336, 0x6c8b03f96c6502ad, 0x6c5693e66c4fd49a, 0x6c4eff2f6c49e625, 0x6c28198c6c237968, 0x6c112df56be6682e, 0x6bd8a9336bb8f5a1, 0x6ba8880b6b93a7bc, 0x6b645e4f6b53416b, 0x6b3497cc6afc1dd2, 0x6adc88226ac2379d, 0x6ac14f476a93d4ec, 0x6a77597a6a33d6a3, 0x6a2eedb76a25f341, 0x69fb7c7a69f778e7, 0x69e1843269cc4406, 0x69aea6f5698a4e80, 0x6975206d692d7e51, 0x68cdd3de68a557f9, 0x6888a062686b7e7c, 0x685408e868088cc2, 0x679c9133678bc053, 0x6781fc4d67726205, 0x674f27ea674b3f14, 0x67498ab9674566b1, 0x671cc4ba66fd1d76, 0x66f774e366f2f83e, 0x66e6dcc666db4bdf], fw [0x735a0ec5734acfd9, 0x7341a9f67335bf7e, 0x731c96cd72f08c94, 0x72e0765b72c88ea5, 0x72aad70a729defa4, 0x7258b9c17237bdd8, 0x71df0eb371c96323, 0x71ae0d0671a7fd0b, 0x71911cf9718e12d4, 0x718c33517177f5e5, 0x7162a29f716041f8, 0x715978f67124e137, 0x7111cd8a710dc137, 0x70f0968870d4c8eb, 0x70d2b26770bbf800, 0x70868cfa707e2003, 0x7010e162701081b1, 0x6ff72fec6fedda78, 0x6fe78ff76fd3a442, 0x6fb775996f96495e, 0x6f5b0c606f29b35c, 0x6f0d0e5d6f022781, 0x6eff8f956efe2d95, 0x6ec11c5b6ea1344a, 0x6e93a9ce6e838687, 0x6e74bbf46e4f21d3, 0x6e3019c86e2df598, 0x6e28d1f96e03fa5e, 0x6df7fe3a6de71abd, 0x6de143d36ddd9914, 0x6dd6d1ff6da8b0a5, 0x6d9cebca6d91f791], fw [0x78bf2f2478ac9516, 0x789f2276788b66ec, 0x787f776578714fce, 0x786dd7ac7865e3df, 0x783ddc1f782721b8, 0x7824c7ac780c763a, 0x77cdada677c62c62, 0x778ac4ac778a8da8, 0x778a8d4d77599c6e, 0x774fcffd774f6d85, 0x774bbdce773ddd81, 0x773d58f9773bd0fd, 0x772e046f77182511, 0x770bf86677032da1, 0x76e4b6cf76d6fbf2, 0x76d110e476b495f0, 0x76a869e2769d5b56, 0x7660922d7609f327, 0x7602c34075dc56c3, 0x75c7c96c75bb2a88, 0x75726864754a137f, 0x75336dee753077d4, 0x74d1cd3e74b3197a, 0x74b1d1ed74b0107f, 0x74afd97b74a6ef44, 0x74a17a08749c2820, 0x7483612f74611cd0, 0x745ca03f7445f320, 0x73f577a873e7309b, 0x73d9e1c373cdb5b5, 0x73c9878073b9a451, 0x7388667c73826d62], fw [0x7e88dea77e57a5e8, 0x7e430d6e7e3c5f38, 0x7e3a34337e3679ad, 0x7e336d1e7e3297b3, 0x7dce00bf7dc3f034, 0x7dc2b00e7dac31f4, 0x7da601417d6c578c, 0x7d5bf93b7d55643d, 0x7d47f6d37d466ebe, 0x7d15c72f7cfddb62, 0x7cdfb6567cb8a2e4, 0x7caf7c487ca7a579, 0x7ca5d0217ca4e7cb, 0x7c83d6617c55b6b3, 0x7c5137b47c30aeb6, 0x7c1c1ddc7c17d4c6, 0x7bc0f96e7bbb6a27, 0x7b9e5ce77b6e94ea, 0x7b5bc5807b58b8f1, 0x7b2b53597b0b0e51, 0x7ae1501a7aa0e08f, 0x7a91a35f7a68e2a9, 0x7a44274a7a3268c0, 0x7a2f29e07a2a21b2, 0x7a17a6e079fbdd26, 0x79d4c81b79ccf14c, 0x79b408e679abc511, 0x7965ae3a7955fa89, 0x794dd46f7928bf50, 0x792711b7791fac74, 0x78f86fc378e569ea, 0x78e0b5fa78d760b9], fw [0x8341d338833d117a, 0x832693df82d42f0c, 0x82c8631982bd1200, 0x82b64aeb82a52297, 0x829be5c5829a0e84, 0x8290bcea82673c97, 0x823ba9d2823b7800, 0x81ca91dd81b11490, 0x818f913881325a15, 0x8128bdfa811e2532, 0x8119b3c3810d4be0, 0x80e5c00580e542a9, 0x80c9e12780a9ebe5, 0x80a42d7e809af13d, 0x808b0de780800d14, 0x8067d3d080671f0b, 0x804c3b2f804be8f7, 0x804b6cc38043d73b, 0x8022ab00802234a8, 0x800edd6280081388, 0x7fdb96be7fc13198, 0x7fba6a837fb608bd, 0x7fad1ccc7fa5c833, 0x7f80844e7f7f9bf8, 0x7f5e45447f586941, 0x7f4c9cba7f479105, 0x7f4444837f4299d5, 0x7f17fe447f11de98, 0x7f0976de7efb409a, 0x7efa36137ef6b909, 0x7eee378e7ee021a6, 0x7edc61a27eb13246], fw [0x889d83cd888f83d5, 0x8889838588888607, 0x886dcf0f885a6073, 0x8849fe4e8847e6b1, 0x883fcadf87f40c2f, 0x87edb11887e383ca, 0x87dae37e87c503ae, 0x87bfef4787bc468f, 0x87a3918e879ec30c, 0x8764e9138756af7e, 0x874f9d68873706b8, 0x871f2a5a87152477, 0x86ff65d486c0cb62, 0x86be879f86b8cd7a, 0x86a968ea869d5b64, 0x8687afd48667a81b, 0x863642968629b53f, 0x8617c5a786116681, 0x85cac91f85c4f96b, 0x85c07eb785b8875c, 0x85a102ff85914f8d, 0x857fd6c48552d9d4, 0x8537586885195802, 0x85002f5184c40edf, 0x84acf4f88493e523, 0x8465984c8412cf31, 0x840e961483c2f1f8, 0x83c2d3f383c2a737, 0x83c0743283acfba7, 0x839d8ceb837b7f20, 0x836ff9918362ff73, 0x835c1bea835b8e69], fw [0x8eba29d78e9c3b68, 0x8e56c6708e37beaa, 0x8e22c0558e16e93f, 0x8e02c8398dfd8af1, 0x8df12d6d8de7fdd7, 0x8d86ff188d727614, 0x8d6c44698d5a7681, 0x8d5379008d2c245d, 0x8d1dbfdc8cd1fe17, 0x8cc4e89e8cbd1b82, 0x8cbcfca18cb8dbbf, 0x8c753be38c6f5a1c, 0x8bfb3f648bec5120, 0x8be4e6888be169fd, 0x8bdff7248bdf75aa, 0x8bd496758b7cd709, 0x8b3bab478b0d0ad7, 0x8aefb8e58ae2f85a, 0x8ac4fd9d8a9aa374, 0x8a8b1eb08a862558, 0x8a5abea58a579898, 0x8a5170308a38a09c, 0x8a363c7c8a2a5195, 0x8a2174a38a1554e7, 0x8a12b9c189fa0dd2, 0x89de279289cb5563, 0x89bcabca89a71862, 0x8994a5ef898fa512, 0x8986f8ed8973bcbe, 0x895fd10989581d27, 0x89119cf388e06303, 0x88df1bdd88a57d4c], fw [0x94974e1594422e88, 0x9440788a94376918, 0x943321b3942bcbf4, 0x941f8d1793d8dadf, 0x93bb56a793a62c2f, 0x9394ad14936f7ef7, 0x936544fb93528e63, 0x93472b5893320120, 0x9318860c93111f07, 0x930c567e930754af, 0x92eb54cc92e714cf, 0x92e229e592d0ebee, 0x92b872b892b52bfc, 0x9280fcbf9262bd89, 0x9238c1dd923636b5, 0x9205cd2c9204d5ce, 0x91fec84091f275e6, 0x91dd544e91aae6ae, 0x914ba8c6913c01c5, 0x9104658490f997b3, 0x90ca0a4890c985c0, 0x90aec0199094caca, 0x908b8759908a90ce, 0x9088c8f5906c772b, 0x906017d290366ada, 0x9005071690040f9b, 0x8ff8f2998ff87409, 0x8fa648928f9f9ccb, 0x8f93edb58f6b0cc8, 0x8f4ff0108f10d9f4, 0x8ee173e68ed5f391, 0x8ec277978ebf9ab5], fw [0x99d9e9d999d99700, 0x99d170e699bb2b41, 0x999fdf13999abc58, 0x999aa4e59994e70f, 0x998496fc99800b92, 0x997360d69967c385, 0x9960662399543f5a, 0x994e95369946974a, 0x9937a8339928fd69, 0x98b5ff8098a3a4ab, 0x98a26ae4988662da, 0x98813ea9987a6455, 0x9879235398669185, 0x9860ae70984b409f, 0x983935f2981cc645, 0x97fbb3d997fac944, 0x97f7622b97e6de51, 0x97bf99e597ab1575, 0x97a50c93978249dc, 0x975f011f973e0ef0, 0x97285838971b2cb7, 0x96c1f6e196b38f0c, 0x969cf49b96908d7c, 0x9674b674966be31d, 0x95e70aab95da2b4e, 0x95c452be95bae541, 0x95ba1f1895b86020, 0x95afbcca95a71355, 0x95a68a7c9595f612, 0x957ca08895384539, 0x94e4e5b894dc9ca5, 0x94c3e49a94a86b1a], fw [0xa022dec59fe8c264, 0x9fe123759fdd9426, 0x9f9fdeb19f9d9348, 0x9f9c30b29f9b5f75, 0x9f8398af9f6ff0cd, 0x9f6a979c9f5de98c, 0x9f5ce1399f2ea41e, 0x9f1ae38f9ef232ad, 0x9ed964859eb5969b, 0x9e7998519e4083bc, 0x9e1e1dba9df982a4, 0x9dee5cdb9ddaa00f, 0x9dc87f0c9dc38fa8, 0x9dbf00249db82ef9, 0x9d4f00ba9d3268f9, 0x9d29b9b29ce97047, 0x9cc6bdd19cc0ab48, 0x9ca47f619c7a9340, 0x9c6eb7349c54f9ce, 0x9c4277b29c39ff22, 0x9c3131949bfeb058, 0x9bf652459bb2c632, 0x9b6cea3e9b575542, 0x9b56bea49b493b0a, 0x9b43698d9b25f4cc, 0x9b2271439b1b04dd, 0x9adb3cbf9ac98a15, 0x9aa5e08a9a7521f8, 0x9a7236a79a6f54e0, 0x9a57b4cc9a305a45, 0x9a173aae9a16d41b, 0x99f4009799da6552], fw [0xa59eef2ba59834cc, 0xa597a248a590ddb6, 0xa589c4b3a58856f9, 0xa587d271a56a09ba, 0xa5693061a56844a8, 0xa5611e5ba5600b9a, 0xa54cedd6a54af18d, 0xa548dd7fa52888e4, 0xa5269d15a51599a4, 0xa50a18f4a4f25142, 0xa4e4e458a4aa9419, 0xa44450a8a41f3c8b, 0xa41c5a61a3ede007, 0xa3e7706ca3cad7dd, 0xa3bbe4dba3ada16a, 0xa3a50e15a399a122, 0xa36a5459a34d14e4, 0xa324b179a2d5ff00, 0xa2bbd7a2a2ada2cc, 0xa2ad1e44a29bbf19, 0xa2911e84a26e2952, 0xa2303a32a22abcad, 0xa227d1d0a1e7a81f, 0xa1cfdfeca1cdcd2d, 0xa16b572ea133c955, 0xa12620dfa10cbc3f, 0xa0e72beda0e4d61a, 0xa0e2dc45a0b40f61, 0xa0b06668a0ae429f, 0xa0ac495ca0a33339, 0xa099b451a092e326, 0xa05e24afa03027b8], fw [0xab031c5cab013f58, 0xaad4c9a6aac91987, 0xaac51955aab25f20, 0xaaa7ed4caa812e2a, 0xaa69fb5eaa5dfcd9, 0xaa331d63aa20f791, 0xa9f7df02a9eead4e, 0xa9d0f2cea9a33269, 0xa95e4e83a959bc65, 0xa94810caa94299a3, 0xa9201a7ca8ec8ce6, 0xa8dcc48fa8d6ff74, 0xa88a10eea8858c7a, 0xa879a358a84f7ba1, 0xa83bd288a8324f51, 0xa828682fa8245cb8, 0xa7fe9364a7f801bf, 0xa7f5a673a7ef4264, 0xa7d020cda7cd391f, 0xa7cd056fa7b2686f, 0xa7913966a7873405, 0xa7709778a73c7a72, 0xa7173ce7a714ce8c, 0xa70df589a70c1e49, 0xa7070d58a6f70e8e, 0xa6c87e3ca6b9f62c, 0xa67fc242a6774681, 0xa65b69cda64a150a, 0xa6463bbaa62f9bf4, 0xa62f7ae1a61efa80, 0xa60c8d06a5fd9ced, 0xa5cb4e0da5a8feac], fw [0xb02de469b01efb19, 0xb0150b55afdd5a36, 0xafd997abafd67caf, 0xafbba8aaafb97c58, 0xaf881d28af7d70aa, 0xaf642d3baf3be991, 0xaf336ea9af32993e, 0xaf2b6419af0d5236, 0xaf0b2ee0af08d925, 0xaeeea6f6aed5875f, 0xaeb24d48aeacd433, 0xae623846ae579ff4, 0xae55a136ae261036, 0xae227401ae1f3404, 0xae1cfa25adc1a93e, 0xadb7f6d0adaa5346, 0xada5d1acad5ad073, 0xad59dd41ad592ef2, 0xad57a847ad4d93cf, 0xad44af8bad3a5728, 0xad375cf0ad252c73, 0xad0553b2ad02a609, 0xacfbabbeacf92f88, 0xace1fcafaca7c8ec, 0xac89790eac58ba7c, 0xac337374ac1d8aa3, 0xac1d4dd0ac13f2c9, 0xabfad332abd7991b, 0xabd3d30eab87b80c, 0xab8012f8ab7e3d69, 0xab64c51bab4b5c09, 0xab39add0ab2a2fce], fw [0xb56eb379b54decdd, 0xb53ef2f9b5314c78, 0xb51ba467b51772c1, 0xb4ecdfc1b4e8d5ea, 0xb4c87963b4a42248, 0xb4980626b49747af, 0xb48d4180b46fcbc6, 0xb45bdff9b457a7a6, 0xb44ee128b43c5a25, 0xb42ab7bbb42088d2, 0xb41b2deab40cec4a, 0xb3f948d0b3f63c41, 0xb3f05a99b3e93e37, 0xb3df1ac4b3c6ef78, 0xb3c5049fb3b7f773, 0xb3a22c31b35948f0, 0xb2d2c0a5b2d25d17, 0xb2c674c9b2b52a30, 0xb29e7d00b29c8b2a, 0xb2938eccb291db23, 0xb2869976b283a618, 0xb2724b6bb26e1bec, 0xb253c53cb22f1fe9, 0xb21b2eccb20d4d6b, 0xb1e80663b1e5e30d, 0xb1812bccb180f4c8, 0xb1547c7cb14079bd, 0xb132381db12dbb8c, 0xb117c50bb0d901d5, 0xb0bc170bb0a5bdbc, 0xb09ed102b08085d9, 0xb063afb2b056b0db], fw [0xbad44475bac132bd, 0xba5e5bebba55eef9, 0xba45348aba1bc5f4, 0xba0c00b3b9fed7ec, 0xb9ecd781b9d93045, 0xb9c7bf35b9b0d1a3, 0xb976eb6eb92c58fb, 0xb9278c3cb9225301, 0xb8eaa5dcb8c2c5cb, 0xb892b381b88a4b9f, 0xb8791a0eb8710ab4, 0xb857edd3b8544596, 0xb849cd45b8484053, 0xb82ce0cdb829d43e, 0xb828a10ab821e709, 0xb7fc6ea6b7e73c40, 0xb7e32307b7d6791e, 0xb783a7beb77b3acc, 0xb6f52938b6dafb2c, 0xb6d3fcfdb6d01b03, 0xb6cbdecdb6a5e368, 0xb69e0c99b67cd022, 0xb663849fb662c830, 0xb654c1b6b650313c, 0xb64cd80fb64b3553, 0xb6307893b62ebf1c, 0xb62715d6b61d7700, 0xb5efb01bb5ba36f0, 0xb5b1d147b5a128f6, 0xb596d319b5938b14, 0xb59139eeb57d39a6, 0xb579312db574fd87], fw [0xbffca314bfde6ad4, 0xbfbc9f22bfb0a888, 0xbfa8953abf9884b0, 0xbf876638bf7df8df, 0xbf763de4bf1ab116, 0xbf15f17abedf4442, 0xbea1c66bbe93ee3f, 0xbe8026f1be6fb54e, 0xbe4f75c7be4e8913, 0xbe3dca36be17bca1, 0xbdee65f7bdde672d, 0xbdd71874bdbcb28e, 0xbdb3b9cebdb24a3e, 0xbda2a14ebd8ef415, 0xbd7a44e0bd426fbd, 0xbd2381a1bd1c03cc, 0xbcfb40efbce6b4e0, 0xbce1820ebcccbb55, 0xbcb0de40bcacb20b, 0xbc8b85d0bc810b4d, 0xbc53eab3bc519f9b, 0xbc4f9582bc4dcf3f, 0xbc3ffce9bc38504e, 0xbc121925bc049015, 0xbbf05678bbda922b, 0xbbd489cabbc7babb, 0xbbc18271bbc14dc7, 0xbbbc66f9bb73d4e6, 0xbb666a99bb59f9f4, 0xbb42a5e7bb28c135, 0xbb148735bb0794fa, 0xbb04886bbb03b300], fw [0xc5f532e7c5e4e743, 0xc5e155bbc5d704f9, 0xc5bfa03bc582de46, 0xc55f3981c52542a5, 0xc507dbb1c4f02c96, 0xc4d7b5e3c4bf2fec, 0xc4b320f5c498c2b4, 0xc45423e2c427cacb, 0xc41b627dc3fd3c8f, 0xc3fa3642c3b4dbb7, 0xc3931967c3879aa1, 0xc36b7924c32ca199, 0xc3098085c2fb5d8f, 0xc2f2e492c2e5e92c, 0xc2d6f016c2cec66a, 0xc2cbd432c2b2af91, 0xc29be46cc28fab2a, 0xc25cbc9cc211d1e2, 0xc203e911c1f0a5a7, 0xc1e47bbfc1d14a9e, 0xc1ce9279c1c118b1, 0xc1b96d1ec1ac8278, 0xc19826f7c158437a, 0xc14d939cc14410f0, 0xc1341809c12e667f, 0xc12df5bfc11f8215, 0xc1195577c104bab6, 0xc0edeb17c0e52821, 0xc0a80a84c0a0fb53, 0xc09766bbc09606eb, 0xc050e15dc04622f3, 0xc0183065c0063f92], fw [0xcb4d986fcb2c50fb, 0xcb22d317cb21f4f3, 0xcb0b24c0cb0404f1, 0xcaddce9dcac483df, 0xca9e6969ca93e19f, 0xca8d8e47ca7708c8, 0xca7277b8ca5c5dc4, 0xca4d7180ca4302b0, 0xca334a38ca061eab, 0xca02b6fac9fd3faa, 0xc9d5bf72c9d0b303, 0xc9be2d80c99603eb, 0xc984275bc972b52f, 0xc95c4588c951fe80, 0xc90fe853c90ce43a, 0xc8db2ad5c8cee2b9, 0xc8cc5ab1c8bf9b70, 0xc8b090f7c87da00f, 0xc86a3b27c8593592, 0xc8307093c82950c4, 0xc7af015dc77376e1, 0xc768658fc758960b, 0xc7506ff1c74af1e3, 0xc72b6a7ec72a1bb1, 0xc7228b7dc6fb0b45, 0xc6f28ff0c6d796f5, 0xc6cc90ebc6a9732e, 0xc69274eec68c6075, 0xc68aca28c678df64, 0xc667598cc65a4aad, 0xc6586191c6462d51, 0xc64527e4c6089276], fw [0xd0083ce8cffdb9f6, 0xcff41711cfdd71cb, 0xcfd260fbcfd1fe7b, 0xcfb358f0cfb1f3a5, 0xcfa9cdfdcf8639d2, 0xcf7af28bcf748734, 0xcf72e483cf728c99, 0xcf5d8c6dcf4dfc3b, 0xcf3b9e35cf09fc8c, 0xcf09666dcefe618a, 0xcedcf4caced03980, 0xcec51a92ce9476c4, 0xce943436ce70b8fe, 0xce64a3d1ce614062, 0xce332e06ce070528, 0xcdf5f223cdf5edbe, 0xcde674b0cde3d46d, 0xcdc3ef6fcdb30fd2, 0xcdaf7f2acd9fff7d, 0xcd8fc207cd8997e9, 0xcd826908cd719aec, 0xcd65e617cd5ca2a6, 0xcd576d6acd3d9278, 0xcd0ef357ccf81fb9, 0xcccf19d0ccb0cb16, 0xccabad4bcc7763df, 0xcc70b818cc3a3071, 0xcc3505d8cc2b8e54, 0xcc0bb617cbd07005, 0xcbcde9facbabc828, 0xcbaaddb5cba44171, 0xcb7d884ccb6f3211], fw [0xd5451fcad5046fa4, 0xd4f9dfb0d4e95c94, 0xd4e6975bd4e17e12, 0xd4d49689d4c981b0, 0xd4bd6776d4bd3072, 0xd4baefc5d4b25eee, 0xd4a162c8d490b532, 0xd466e1ebd45f2c0e, 0xd4532fd6d43940e1, 0xd3f97385d3f56a66, 0xd3d43e2bd3c7eb50, 0xd3a8e68fd3901afc, 0xd3813f57d360ce80, 0xd360131cd33cfe6a, 0xd3167ff8d2f5f6a6, 0xd2bb378cd2a6d961, 0xd28493d7d24d98b0, 0xd238409ad229bb77, 0xd20546d5d1e41a9a, 0xd1e03b98d1bb63fd, 0xd1b60105d1ae13d0, 0xd1adb7f2d19e73f0, 0xd18fc3ccd18c2dbe, 0xd18477e1d1787ba9, 0xd16f2af1d1686962, 0xd1595e60d140e92a, 0xd13f57fed0f989fe, 0xd0f26283d0d2768c, 0xd0855eefd07ab3aa, 0xd063bf75d0534dd2, 0xd0408bc8d0330e4b, 0xd0322197d01846a5], fw [0xdbf545bedbd20ba3, 0xdbd1598edbbf0e82, 0xdbbd3a49dba08502, 0xdb9fa2cbdb720aa8, 0xdb691c77db2dca58, 0xdb2453bedb0b62f5, 0xdafe3171daea2966, 0xdab45aa9daa3691f, 0xdaa333f4da992ec7, 0xda87c76cda7decec, 0xda78ac8cda6e8172, 0xda6b8254d9e099ce, 0xd9da4843d97cbd7d, 0xd9708647d91392ff, 0xd8f25467d8f180e7, 0xd8ee0cf1d8e0177f, 0xd8c76d92d8a93e5c, 0xd8970462d854752b, 0xd84ff965d8410032, 0xd833b658d828708f, 0xd817de0cd7cd62c2, 0xd7c87fc7d7a435dd, 0xd7a338bfd79c3641, 0xd790ce27d78d131b, 0xd75cc47cd708db29, 0xd6de67dbd6a29f7d, 0xd680dd15d670fa60, 0xd638ded2d617b297, 0xd610f74ad5e0c7a6, 0xd5c96579d59caf2d, 0xd593d7b3d5754538, 0xd55f4804d546f62c], fw [0xe2c34d59e2ba453e, 0xe2b60f10e2a2211e, 0xe29e5050e25b0f80, 0xe240b5b9e1f0cdb4, 0xe1c60341e17fb4e6, 0xe1742d7ee0f49256, 0xe0ecfef1e0d7381e, 0xe090a2b8e07ebcb7, 0xe06dc4d9e06272f6, 0xe0188d3ce00fd0fd, 0xdfeeb778dfdf9111, 0xdfd98642dfc76cf1, 0xdfb4c037df7ebe19, 0xdf705392df6d0733, 0xdf69328ddf66018c, 0xdf45df03df3f449f, 0xdf3bd489df18876e, 0xdefb8a59decff9eb, 0xdec90e3bdea9e6f1, 0xdea61adbdea0fb39, 0xde93c822de64fcdf, 0xde4f3a7ade406f8c, 0xde3feeaade374a9b, 0xdde263e4dddb57b6, 0xddb4bd1dddb31bb2, 0xdd8e7639dd8ab88b, 0xdd897a99dd82c64a, 0xdceead8bdcd45855, 0xdcc83c71dcb23ec2, 0xdc7126cbdc6f995c, 0xdc4c6957dc2b32af, 0xdc1201dcdbffa9f1], fw [0xe8a43faee89c314a, 0xe89a02b7e882b518, 0xe86444a0e81c7756, 0xe80b4a35e80661ed, 0xe7fb4b1be7cd463e, 0xe7ca38d0e7ab0b0c, 0xe77334bfe761eabf, 0xe740f0cde73f9ea0, 0xe73babf1e73b16ab, 0xe72f1826e715c4b0, 0xe6f212dee6ede6d0, 0xe6daeeaee6c39386, 0xe6c0b39ee6b80e5b, 0xe6844c80e6744db6, 0xe66c6081e65b4697, 0xe613b4f0e60820f7, 0xe5edec3ae5a800eb, 0xe5767105e5631dc2, 0xe53110f6e5271fa5, 0xe52096eee4f9837c, 0xe4dc8207e4d165d6, 0xe4aeffdee47e316e, 0xe4751c6be473db10, 0xe3fea47fe3e8df59, 0xe3e0cfffe3ddf019, 0xe3d99e47e3cd98a9, 0xe3c7b31ee3b6642c, 0xe3a03424e3999989, 0xe391ac54e37fe033, 0xe3735c50e34adca7, 0xe32cf742e2f229ba, 0xe2e1d9a7e2de2b47], fw [0xedd8de42edd081ef, 0xedca1ca3ed8d3258, 0xed73ae5ced678b0d, 0xed3250e4ed2100a1, 0xed1b8ebded1afa2c, 0xed092b3eed07ec42, 0xecf6e3cdecbd58e7, 0xecb49c18eca1b4d9, 0xec832b06ec8292da, 0xec6c441cec54ed6c, 0xec431f3eec4208e0, 0xec250814ec184ded, 0xec03152cebdee25f, 0xebc367e6eb8f41db, 0xeb739d9feb2c646d, 0xeb244cd0eb185a85, 0xeb125198eaf72b83, 0xeac899d9ea97ad59, 0xea8cd6e0ea82ceff, 0xea7a9ce6ea4d1381, 0xea3c9eecea2a4a3f, 0xea1ba4faea0b7275, 0xea03b38ae9ee6c76, 0xe9d3c156e9d094a6, 0xe9b3eec3e9a876d9, 0xe992c288e95f00ad, 0xe95a945be959d2a2, 0xe946050fe935fac4, 0xe9237f19e90eb80b, 0xe908e60ae8fcbaa0, 0xe8e50e16e8e43c7b, 0xe8cbee7fe8a8b468], fw [0xf390600ef382099a, 0xf3658a5af34f8958, 0xf32646b9f3092513, 0xf2f1d172f2e47d4a, 0xf2d82adaf2b7aa9f, 0xf297bf3ef2715c87, 0xf2712f69f262553b, 0xf2132423f20267c5, 0xf1fc25c0f1ed27ae, 0xf1dd3e62f1cd2cf9, 0xf1ca0ff8f18d2f66, 0xf1768396f16046f7, 0xf1512d75f14cc7b2, 0xf13a85f3f13779e5, 0xf1164daaf0d89a6c, 0xf0c5fd0bf0c47156, 0xf0ba5984f0b3926f, 0xf0a7556df08912c0, 0xf0809d72f05640fd, 0xf0477b2ef03c8c88, 0xf010aeb6efefa2be, 0xefe75f7aefbd0b11, 0xef979016ef464348, 0xef2fa199ef094482, 0xeef56413eed14c91, 0xeebc3111eeb9968c, 0xeead63c1eeabd4f5, 0xee86cba9ee411ebf, 0xee3ea58bee3b997d, 0xee2ebd3eee2274dc, 0xee150420ee11950a, 0xee016b72edf30eb2], fw [0xf8c171c5f8bcf130, 0xf8b04fa4f897eaf8, 0xf8817762f86b6484, 0xf867e504f8641fc8, 0xf8589796f8468ce9, 0xf83edf1bf83613b8, 0xf815e7a3f7fbcbaf, 0xf7fb0cd0f7f40b6c, 0xf7d184bef79c77f8, 0xf772db53f749cb95, 0xf740d4b2f73a886c, 0xf7195c31f7164fd7, 0xf6dd1c00f6aad67a, 0xf6929862f6793a14, 0xf67113faf660851c, 0xf61baf4ef61b8092, 0xf605057bf6015e99, 0xf5ff5f19f5e23d03, 0xf5d40b42f5cc230f, 0xf5bd36cbf5b2df07, 0xf585621af584f694, 0xf56378b7f55e386a, 0xf55b66ecf5417747, 0xf5195ba0f50b9afd, 0xf4f23caff4d91eca, 0xf4d6d9edf4cadfca, 0xf4c1c3cbf4bbcf23, 0xf4b8578df4a95d15, 0xf4a21365f494b1e9, 0xf46fecd3f44cfbce, 0xf44c5619f43ea804, 0xf413f433f39e4a83], fw [0xfd709e34fd6a1ce0, 0xfd568b7bfd537eec, 0xfd232bb8fd229151, 0xfd21fcaafcfbf309, 0xfcf1b658fcda75f2, 0xfcc3daa6fcbe0c8c, 0xfc82903afc7b45dd, 0xfc78e235fc74af1b, 0xfc666783fc6227ce, 0xfc61b2c8fc5a41a0, 0xfc4fcea9fc44c87d, 0xfc1cccadfc08fc74, 0xfbf9f8a2fbf0d177, 0xfbd5c836fbd41161, 0xfbcf8e16fbb05f8f, 0xfbabf66bfb98e0df, 0xfb97fe64fb6c5a54, 0xfb64ac39fb429931, 0xfb231e3bfb199348, 0xfae276adfabf325f, 0xfabcc518faac38eb, 0xfa787cc5fa47dd24, 0xfa408168f99fd964, 0xf98e78caf9751a7c, 0xf96d4c8ff96cf462, 0xf96a1450f9573e7e, 0xf953ee41f92af9d6, 0xf91f4475f9178fb6, 0xf910178bf8f95d34, 0xf8f1d6e3f8df8dc7, 0xf8da1346f8d5ab62, 0xf8c64752f8c3ec4e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffda9bd2, 0xffd6a736ffcc78dc, 0xffcb951aff9e8ed3, 0xff55fa0aff46871c, 0xff411bb0ff3f5422, 0xff36d8daff2de7b0, 0xff1f120bff16aafb, 0xfef780dafef26226, 0xfeda7c51fec6eead, 0xfec0f0c9feb5970c, 0xfe98d00bfe683abc, 0xfe4fdca0fe2c17f1, 0xfe1c5136fe09c129, 0xfdfbe653fdd83121, 0xfdd5d603fdb5fe7a, 0xfda09ef5fd977945, 0xfd7aa26afd745d2d]]
def HTl6 : List ℕ := [fw [0x2f1793f02f01326, 0x2e740b502d5903c, 0x2d5660002d4291b, 0x2cff56602caa3ae, 0x2c7e19602c4e70c, 0x2bf7d4302b46401, 0x298e763027b91fb, 0x279a63a0273f4c8, 0x246328f02281009, 0x224148d021dd879, 0x211df5902022e5e, 0x1fc398b01ed9f77, 0x1e75ca101e37918, 0x1e33f9501d9f778, 0x1ce867101a8acc8, 0x1a706d801a0a39a, 0x19d88be019128bc, 0x183ca6c0171fc3e, 0x170b3640163bbb4, 0x15613f3014900bb, 0x1322c8d012c9131, 0x1286769012269c5, 0x121bfb501026745, 0xef70c800e95f73, 0xcb27d800b4e51a, 0xb37d0900980389, 0x969d18008837d1, 0x784ebd005f0a90, 0x54257b003f85a0, 0x3b2e6e0036b619, 0x343b1d001589de, 0xae9de0000ee90], fw [0x5aaa993059cfe58, 0x593cd2105921228, 0x5831f7905777263, 0x55db8e3055c1c74, 0x549d3ff0546429c, 0x5430dd00541b438, 0x540aa8d053f8bb6, 0x53ea7a9053d0fb8, 0x52f03d5052352f3, 0x50ea66d050c0613, 0x50aa78704fb8a33, 0x4e7981704e7523e, 0x4e1584904c4c980, 0x4b692db04adfe84, 0x493f7390488e6d8, 0x47c0d91047b8e6d, 0x47b57c70477108b, 0x46633e7045a1162, 0x454f510044b744e, 0x431124f041903ac, 0x40a74150401ba3d, 0x3dd1b7203d8bdd2, 0x3d51f8403b0c582, 0x3ab11f203a80670, 0x3a4d5de038ad165, 0x37b30b303748cce, 0x370f467036a767d, 0x3609ab20350b3b9, 0x33d179203301b85, 0x32f9576032b99f6, 0x3218272030eef4a, 0x2f8f9a302f6923b], fw [0x7f76a9b07e3787f, 0x7d63e6007d56970, 0x7c9d2f507c24c44, 0x7c1c7c107be085d, 0x7b2734307a6e05b, 0x7a1a9d8079b577e, 0x79ac86807914708, 0x788085807822ea7, 0x780b3960772f0f3, 0x7714ff107650b0e, 0x75d2c610751c4b8, 0x746cf6607427b9c, 0x741d0f3073cfbee, 0x737c5f50737bf76, 0x73659ab0730eba5, 0x71aca86070c42f8, 0x6f801c206d5d538, 0x6c9c5f806c7030e, 0x6c6891b06c5a50e, 0x6bf065206b763fd, 0x6a6f25a06a24b03, 0x69900350695a3d2, 0x685c61f06784a72, 0x66ea89e066656e5, 0x65116c806452aaa, 0x640bd73063fb0fa, 0x61af49e0616d792, 0x60e7fa105f78cbc, 0x5f4da0b05f2b82d, 0x5d6adee05cc2d6c, 0x5bc910f05b80fb4, 0x5b46af505af5c46], fw [0xa2cd91a0a295168, 0xa1f5c5a0a19ac41, 0xa15bea609ee86da, 0x9e4868109d16f2f, 0x9cd4d0a09c26983, 0x9c1857609bc82b3, 0x9ba0dac09b7e871, 0x9a74e2109a1d662, 0x9a13d4809a0593b, 0x991843a09828f44, 0x97afaae0976a5cd, 0x97057ff09667306, 0x95dcbab094e422c, 0x94b1cb4093e31ed, 0x92d406a091e933b, 0x91b30a50916d506, 0x8f5a8cb08e87a1e, 0x8dbdd1c08dba618, 0x8b8717708b61544, 0x8b3f01c08b0c53e, 0x8b04b5d08a95432, 0x892c3e1088ec141, 0x874d6bc0872bade, 0x87128a8085cd29d, 0x8566c4a0854ac83, 0x8441da5083c04af, 0x82f7a4e082bb49c, 0x82ae43d08294868, 0x81c686508195bd6, 0x818866b0809b802, 0x7ff47d707ff191b, 0x7fe46b607fb91df], fw [0xd1468740d12d8d5, 0xd101bcc0d04c5d9, 0xd04a6660d01b96d, 0xcffe83f0cfe3e6f, 0xcf1695a0cec8cd2, 0xcdbe5ea0cd5d258, 0xcd464560cd31440, 0xccf6e520c9c39a3, 0xc7f3c4f0c7dfcec, 0xc7b0d680c78d9b9, 0xc691d4b0c635946, 0xc2cd84b0c0bbfdf, 0xbfcc1a90bef2d90, 0xbebe9100be3a09b, 0xba703510ba5349a, 0xba4a0090b8a4b7e, 0xb89c1db0b848d53, 0xb7df3730b5e45c1, 0xb58b3050b508ceb, 0xb4cc1c30b3786ca, 0xb3120770b2e4b86, 0xb1518a00afb6bec, 0xafb283f0af542b5, 0xaf536690af46f25, 0xaf33a980aeede18, 0xacc3afc0ac7126c, 0xac52f520ab3152e, 0xaa63c8c0a9a9d18, 0xa8046890a6f7783, 0xa68302b0a5f728d, 0xa5ca3360a590cc9, 0xa5361d40a3fbf3b], fw [0xf87921d0f84858e, 0xf6f35610f4db569, 0xf435cab0f40e95d, 0xf3268850f19fa2d, 0xefa4e110ef211ba, 0xeeb0df80ee4ebb5, 0xedfd8cf0edf8103, 0xeda31970ed33bf2, 0xed248b00ecb2f61, 0xec9e1bd0ec3be09, 0xebe54c80eb85a77, 0xeaf11fe0ea9fd97, 0xea09bd70e96c9ab, 0xe9049260e8fe004, 0xe88b6d20e84ff33, 0xe83c76e0e81b77e, 0xe8189050e817982, 0xe7866bf0e671b30, 0xe5c7abe0e5420fb, 0xe3367320e2a2bee, 0xe23250a0e08ffb3, 0xe08f8d40e02272a, 0xdfc312c0df01ab0, 0xdcfea960dbf2ac4, 0xdb054620d967d80, 0xd80f0b90d7d9bbf, 0xd6e0b260d6b57eb, 0xd67f3ac0d64fc17, 0xd5e89b10d5640c1, 0xd4a2bb00d417349, 0xd2734d30d20f801, 0xd1d8f650d199e72], fw [0x12afc79e1285687b, 0x127ceb3d125e6450, 0x125430561240bec2, 0x12389b33122cc2a7, 0x12239fe71218e6c2, 0x1212285811dcda30, 0x11bf9fe211b838fe, 0x11a82af411a4d9b8, 0x1198920e119508dd, 0x1189c62b1184b8ca, 0x1184b1c41184973a, 0x117447271170a86d, 0x1165c0cd11636aff, 0x115dca4e115ce641, 0x11556fe9114f6f8c, 0x1136f2cb1122cd3b, 0x111aedc1110b82f3, 0x10ebfb1810e946f3, 0x10e8a02e10db81b7, 0x10d0b46810cdefc5, 0x10cacedd10c2101b, 0x109de23810991237, 0x109126b2106996c7, 0x105dcb0e103f57dc, 0x101e2152101b5b8e, 0x101a10d4101813aa, 0x101418ea1012b518, 0x101274ce0ff37d34, 0xfe9ab080fe0b6b6, 0xfd8f56b0fd5e8dc, 0xfce72840fb69a17, 0xf9a79210f92250a], fw [0x1504a50614fd013a, 0x14e44ef614dc9227, 0x14d8298c14d58e0f, 0x14d3abaa14d20c27, 0x14ce88f414b3c6db, 0x14ae17cd14a87f90, 0x14a315c7149c0cce, 0x1492ed2b1478d564, 0x146545db14640733, 0x1458c6a914379a6e, 0x1419ed3f140bf6e7, 0x1407635b13edd9ed, 0x13e6372013e48096, 0x13d409f013cede08, 0x13c7119c13beb72a, 0x13b9f6e813b3c00c, 0x13b05b6713ad4ed8, 0x13a941a4139f29c6, 0x139925bd138cd3a1, 0x137b0f8513770d11, 0x1369d0ba136762f0, 0x135c5aa2135bf6df, 0x135594c21353f20b, 0x13444af4133b3844, 0x132dcfe213271a68, 0x13248eba1321822b, 0x131ff9cd131a0c09, 0x12fa8fca12f68370, 0x12f191a412eb47ea, 0x12e2fa0f12d1b00f, 0x12c092e012bc5743, 0x12bab4a112b06a2e], fw [0x180f006a17ee73d4, 0x17eaf67617e8e432, 0x17e401c417dedf36, 0x17dcd9a117d8728f, 0x17d4f2d017d39942, 0x17bcc68a17b74654, 0x17a9f83517a80686, 0x17a45ff8178333bd, 0x178096dc177dc9f4, 0x1772d7451768de17, 0x1768a594174e6abf, 0x173ffa081726a654, 0x1723243a171ba193, 0x1706738016d6c505, 0x16a8620416a1c5c9, 0x1695062516872d9a, 0x1686ff801683d873, 0x1673d9ea16671f1a, 0x165f26f1165b2a9b, 0x165aa90f1642171d, 0x1633959d163048ef, 0x162e05c316297e80, 0x1626026e160c9a42, 0x15fc9c3015fb60ed, 0x15f387d915f2944f, 0x15ab97ce15a0a2f9, 0x159fa8ef159e90ea, 0x158011a0157ae48e, 0x156f2d50156203fc, 0x155fc848154e0f01, 0x154062d015344c3d, 0x1528aaa91506b8b6], fw [0x1a4d8b721a363713, 0x1a29e8291a2286bc, 0x1a216ff31a1e8649, 0x1a1e5f4f1a02945c, 0x1a015a8119fe7181, 0x19fdd86719f690f9, 0x19f0635319e05242, 0x19d340ec19cbe42d, 0x19cb53b719b901f4, 0x199a2e051986de9a, 0x198316311981390a, 0x197d5f3c19734ea9, 0x196b78fc19699651, 0x1965dc9b1962a413, 0x1960cf00195e8ca0, 0x195b075919568977, 0x19525400194a48b4, 0x1948a39219450565, 0x1943c3ef19413eca, 0x1939db1e1935dec8, 0x19355d3c192b7b97, 0x191dea0c18fb9603, 0x18f79f3018f4865e, 0x18efdb7c18e30603, 0x18d7505d18d25828, 0x18c7629e18bb001c, 0x18aa219f18986f27, 0x189559f1188d70e5, 0x186ba74f1866a91d, 0x185954dd1849ef69, 0x1835b7161832048f, 0x18302ca51828c32e], fw [0x1cf35d321cec7625, 0x1ce870a81ce41f0c, 0x1cd895a91cd8776a, 0x1cd62f321cb788f0, 0x1cb4e25c1ca2cb0a, 0x1c99d8911c93b621, 0x1c8fa1881c8cd819, 0x1c61bd031c5cfcc4, 0x1c5579301c531007, 0x1c485fbc1c437513, 0x1c4090c81c3fa457, 0x1c2e10bc1c24fce1, 0x1c2357bf1c1e781c, 0x1c10719e1bf4b16f, 0x1bec94951bebbbe4, 0x1bca8fa91bb0e58e, 0x1ba95ce21ba60207, 0x1ba208651b99c2f0, 0x1b913a591b89514d, 0x1b866e0d1b856ee6, 0x1b84d5cc1b83d3ed, 0x1b7296e61b5a3e51, 0x1b5724ca1b4a0278, 0x1b308b8b1b2eb538, 0x1b2cd0611b24a396, 0x1b1827921afbe10a, 0x1afa4c0e1af093b6, 0x1aefe87b1aece2e3, 0x1ade4b411acc12a2, 0x1abf89631ab326bc, 0x1aae4d6f1a8a6bd1, 0x1a8974391a7b9d8f], fw [0x1fd661d21fc63095, 0x1fb67f681fb219e6, 0x1fb0e35f1f9ff7ca, 0x1f9f49831f966fcb, 0x1f93ece61f7a181e, 0x1f76954c1f51c6c3, 0x1f5038fd1f4ef06f, 0x1f4eb3791f4b39f7, 0x1f49c1671f48bdd6, 0x1f2dc4341f256a29, 0x1f250bcd1f22700c, 0x1f170c531f114dc2, 0x1f0f696c1f0c5206, 0x1efb24951ef72008, 0x1eeb25cb1ee45846, 0x1ecad4701ebac91d, 0x1eb6acc41eacc5f6, 0x1e8b99bb1e87b6fa, 0x1e86fa381e814f4e, 0x1e80b6341e6fb724, 0x1e62d4d31e61223a, 0x1e6023131e58cc4b, 0x1e575ebf1e561eb9, 0x1e3621641e34f27e, 0x1e1a4b501e0cef81, 0x1e0969651e07848e, 0x1df8cd511df650b9, 0x1df2dbbf1dd02cf9, 0x1daab2771d9b72a7, 0x1d51e5531d4aad6c, 0x1d495b3d1d305a47, 0x1d2905ca1d18a4c6], fw [0x231760e623117b41, 0x22f95d2222f06357, 0x22e2039a22dbaa18, 0x22db669222c845c9, 0x22ba7ddd22b0cb75, 0x22a06670229d59e1, 0x2291be99228fcd4e, 0x228bf8a822803b06, 0x22718bfb225a3823, 0x2247802922449e3e, 0x2241639222412c8e, 0x222c89ca221efb57, 0x221e5074220c2bb7, 0x21fee7a521f4ec31, 0x21f26fe321cad157, 0x21ba656d21a5889d, 0x219fbd22216b34d6, 0x214df4882139174b, 0x213914322126f52f, 0x211214a920fd92b1, 0x20f26bce20e8960f, 0x20dc6b7720c928b5, 0x20c3f82920c2788a, 0x20be61a920ba662d, 0x20ae12b720a58c65, 0x20a1088020828ab7, 0x20619a1320532fd5, 0x2051d1d5203acc27, 0x202c9980202c3aaf, 0x200b0e741fefbee4, 0x1fea0cd41fe45110, 0x1fdfc9b01fdfb223], fw [0x25fc781c25ef860d, 0x25ebdfec25dc40fd, 0x25cb76cb25b90512, 0x25b7a27425b2768c, 0x25b046b8259cfdef, 0x258ddba02589bab3, 0x2582c24a257d69df, 0x257738a3255a32df, 0x25577f75254db59d, 0x253d43fa2535eb45, 0x251f9246251c17bf, 0x2516784525116866, 0x24fdfbf424e6dfe4, 0x24e0c09824d9836e, 0x24cfc47b24cd2410, 0x24cb1eb624c9d1ca, 0x24c8b8f224bc82f3, 0x24b3910924a52fa9, 0x2492ef35247b9c97, 0x246900ff2460b5fa, 0x2455705f243e73e0, 0x243e051d2437e409, 0x2437c8da24315c1a, 0x242457462422d597, 0x241285a52407386b, 0x2401a95c23fbc4e5, 0x23fad32c23f97319, 0x23f4560a23f43dd0, 0x23d846de239894e1, 0x238a6b0123675e26, 0x234db23d234162d2, 0x232c8602231a8b4f], fw [0x28665e5e2863c802, 0x28617ba8285f68b9, 0x285e7577285d7677, 0x285c9ab8284b6941, 0x282cc89e2822f672, 0x281ab3f728172e21, 0x2813b9ba280d48ce, 0x27ec1c9327d62cd3, 0x27ae6dc427aa3971, 0x27aa0013279db41a, 0x278bd50f2776382c, 0x27661b2e2764e167, 0x27630e9f2760734a, 0x275e445f2743b52c, 0x2733a9422730248c, 0x272fa3d2272f2843, 0x2723fb54272037ae, 0x271a3608271595ba, 0x27127d07270dc093, 0x270c1047270318d3, 0x26ff0b7326ea513a, 0x26e74d9c26e1ec98, 0x26d6502026d0003c, 0x26cb4edf26bc63ce, 0x26af650326a5cb39, 0x26863f022681192d, 0x2672090d266d300f, 0x2660d73a265c0335, 0x265b9b192659ff1d, 0x263d433a26287bc3, 0x2628666a2612687c, 0x26073a2f25fcaaa8], fw [0x2a97afba2a8af8f1, 0x2a8921f12a86704b, 0x2a8619432a784f67, 0x2a71ab6a2a710969, 0x2a7027572a4a41a1, 0x2a3ced612a372334, 0x2a3643972a363ade, 0x2a2e06032a21dcf1, 0x2a1fdbbc2a0b77a1, 0x2a09dc7029feaf81, 0x29e874c029e379b9, 0x29e32e0429df3c83, 0x29ddd42929c8058a, 0x29c277ba29a05f0e, 0x299d776b299b0513, 0x29986dfd29884e6e, 0x29881dea296de975, 0x296baba3296b0db7, 0x296215a329573048, 0x2947e43c293fa122, 0x2911d23d2910b255, 0x290323752900eb7c, 0x28f88b1028f01c34, 0x28ee078028ed1893, 0x28ea0c0428e9dda2, 0x28e1f51928cceda0, 0x28cbc1f128c3443c, 0x28ba5d8928b025cf, 0x28a4482128a02bfe, 0x289256a1288f1455, 0x287ea2b22878b2e3, 0x287022ca286adb1a], fw [0x2d49ed512d475bd0, 0x2d4622092d397b9f, 0x2d2a612d2d268a2d, 0x2d24f5ce2d2478cd, 0x2d2187fd2d211ee8, 0x2d1b50d32d17a18e, 0x2d11d7612d1068e5, 0x2cfe10872cf00cce, 0x2ceec3532ce4e1ce, 0x2cd380ff2ccd6338, 0x2cb715192cadaef2, 0x2ca321e72c9d2be7, 0x2c99e9482c7774b1, 0x2c5f36132c5d9520, 0x2c5310b02c167ad4, 0x2c1297342c0d16a8, 0x2c08afcf2c040ee4, 0x2bf96a9e2bf65e0f, 0x2be8f8fb2be5ec6c, 0x2be5be0a2bcad061, 0x2bc4c0312bc3eac6, 0x2bb769952ba46dd4, 0x2b9f01762b9770a3, 0x2b9511b62b8ad9fc, 0x2b6a771e2b6906f7, 0x2b64d18e2b5750c6, 0x2b4c839a2b49751f, 0x2b458f472b28f707, 0x2b289de92b275c73, 0x2b1a57f62ae91308, 0x2ac69e872ab0e100, 0x2aa9f9942a9df346], fw [0x2ff1d1ae2fec4952, 0x2feb1d122fdcb5ef, 0x2fdc42a82fcf6167, 0x2fc977802fc4ba5b, 0x2fb77d3a2fae352c, 0x2fa77d5e2fa558f5, 0x2f8fcf412f5228de, 0x2f47ce2f2f39ea40, 0x2f37c4952ef67a8b, 0x2ef075362ee45219, 0x2ee30ef32edfece5, 0x2ed950b42ed6f5b6, 0x2ed03cd12ec0dc48, 0x2ec079042ebfcb2e, 0x2ebab04a2e9e9ef3, 0x2e9dc12a2e90d1cd, 0x2e869baf2e771318, 0x2e75c0b82e665786, 0x2e60b1f62e51a0e7, 0x2e4555872e452b4b, 0x2e3f85bb2e34ac57, 0x2e24294c2e233cdb, 0x2e0926e22e08acae, 0x2e05022b2e0210a0, 0x2e0141e32dfa5883, 0x2df033fa2de4f370, 0x2dc3c7352dc27eef, 0x2dbc14912da152b4, 0x2d9390222d7d5b74, 0x2d7a06b42d7263e7, 0x2d6ce9d12d5a0fa9, 0x2d4bbd962d4adb84], fw [0x33318d0c3326149f, 0x331d7674331cbf2b, 0x330a8db332f93c56, 0x32f5c31832acc139, 0x32aaab1532918264, 0x3283cbf7325e84ef, 0x32559a3d325561f2, 0x3245aef73236c859, 0x32356a5932355ee4, 0x32325d0c3223bc20, 0x31f44ba931e96ead, 0x31d12eb831bc596c, 0x31af764531aa8fa7, 0x319b2d313183904e, 0x317a2813316ede1c, 0x3163b354315fc609, 0x315c656d315074e5, 0x31467339313e4eba, 0x313b0fcd31308cbf, 0x312c565a312727b9, 0x3125c3d431243040, 0x312009b4310f6084, 0x30e553d130debd19, 0x30d067cb30cecb94, 0x30ce9cd830ce648d, 0x30cb33ad30b7058e, 0x30b2f2bd30ae6cf4, 0x30930b5b30793bdc, 0x306fe3a8306b4f7e, 0x3068ca3930580fa1, 0x30485cd330479dfe, 0x30348ecb300b20e6], fw [0x3561b3fd35580d4f, 0x355702f13551425a, 0x354af6aa353faf86, 0x35314ac135295c6b, 0x35243378351e402f, 0x35117c8635101e86, 0x350c7c6c34d2b17f, 0x34bfcd8634a785cc, 0x34a6070834a20520, 0x349f6a303487172f, 0x347cc07d3479f43a, 0x346e4345346a7808, 0x3467923f34633b0d, 0x3453c5ea34509368, 0x344b529334484604, 0x3447aa5734454991, 0x3443eb9134433d42, 0x343a7a36342836c2, 0x342010a8341505df, 0x340cf0123409898e, 0x34070a8733f99ea5, 0x33f3574833ebcdb9, 0x33e2802933dca46e, 0x33cd957a33caabfc, 0x33c705d433c6cf13, 0x33c3f94533b9dcd3, 0x33a8455b339d2810, 0x338d449333892121, 0x337b9386336f5b09, 0x336d187f33672fe6, 0x3362de8e335c1c32, 0x334603ab33359a6c], fw [0x3825aad7380bfeee, 0x380595123801d35b, 0x37ead2b337e2c343, 0x37d31e9137d25bda, 0x37ce91e737b2c7b6, 0x37ae56d737ad6e40, 0x37a6781737a2bded, 0x379c9d9637887926, 0x373dcb63373bd40f, 0x372c9b5b372bfe7b, 0x372224c63717f2b9, 0x3702eaef36fa10c9, 0x36f6f9db36f67746, 0x36f4bfb336eb593d, 0x36bd345636b83638, 0x36a2f006369dd807, 0x369c0167369104e8, 0x368924fb367773ee, 0x3672be683664a431, 0x3663d54e365ea363, 0x36538d5a364b5e75, 0x36420c6a362d6d74, 0x361d14f3361701f9, 0x3615a0313612e7c4, 0x360c413936066e1b, 0x35f7735835e541e0, 0x35e53be435d3f10a, 0x35cf436935ccd457, 0x35bdb03535b4d6aa, 0x35b3372735a8a1a1, 0x359148463589b580, 0x35879e7435731364], fw [0x3b1c62ef3b19e7ca, 0x3b0b559a3af44ad9, 0x3af1d2973ae6b31b, 0x3ad711b63acaf651, 0x3ac544123ac18ef8, 0x3aadd2be3aa92746, 0x3a9f157a3a987dfe, 0x3a94d6d73a8f0c7f, 0x3a7751c33a5a62fd, 0x3a563bb13a49f6e2, 0x3a43013d3a420dfb, 0x3a3ee4313a3da4a0, 0x3a36a4513a106122, 0x3a0bf0fe3a068ef6, 0x39f5f13139f28bdc, 0x39e01c5339d4c4f6, 0x39cd0e5b39cc4009, 0x39c070a0398c9277, 0x3986997a39852d9f, 0x3976399b3970c8bd, 0x393e46ad393545b6, 0x39229c923912e261, 0x3902514a38feb716, 0x38ddd07138ce4efc, 0x38c7cd8a38c2f97d, 0x38bb109638b398c0, 0x38b196f038aea537, 0x38ac1038388b336c, 0x388a0f44388963bd, 0x387f91913879bae6, 0x3871e67a385748b5, 0x3846d712383f339d], fw [0x3e54e5b93e4d0fcd, 0x3e261ddd3e2194c7, 0x3e2062543dfdca3e, 0x3dd6a1d33dceff06, 0x3dbd96133db0840d, 0x3d9eb26c3d97c75c, 0x3d88ac0d3d5e0e93, 0x3d511abd3d4c9f7b, 0x3d45d74a3d3dee63, 0x3d3a3f8c3d379ba5, 0x3d338af03d2f4f33, 0x3d24ab0f3d1db56a, 0x3d1cc2283d12e101, 0x3d0c418a3d05566a, 0x3d026f5e3ceb154f, 0x3ce792203ce76767, 0x3ce143233cd40fd0, 0x3cccab8c3ccbcd20, 0x3caacb213c8d7efc, 0x3c7b483e3c7446b0, 0x3c6e91753c2986a8, 0x3c2590423c144e9d, 0x3bdb91003bdb79c9, 0x3bd771293bd69b03, 0x3bc5a2163bc4d44b, 0x3bc2d5073bbf05c2, 0x3bb8f0723baf7928, 0x3babeb193b937b4d, 0x3b8e4ced3b8b86ee, 0x3b6417ea3b5fcc15, 0x3b512f653b45ae27, 0x3b4497083b3b1405], fw [0x40c42ad140c2e0c4, 0x40b46c8740b290b1, 0x40ac647540a41188, 0x409da991408b383a, 0x40746a5140487fe3, 0x403fbf66403e4e3f, 0x403b91ca403966c7, 0x402753a84026c677, 0x401844db4014f3b9, 0x400e32df3fe89aaf, 0x3fd3cc7e3fcacbbb, 0x3fc88bf43fc75c06, 0x3fa75fb93fa60012, 0x3fa4c9133fa26794, 0x3f97203f3f7728a6, 0x3f6dbdc43f692fea, 0x3f5d9f383f55fc6b, 0x3f531bf23f4cad48, 0x3f3409e53f2e3848, 0x3f23788b3f1d1423, 0x3f174ddc3f12a380, 0x3f0bd4ae3f04b76c, 0x3eff576f3efe8993, 0x3ef5862b3eed6cec, 0x3eeadb753ecea6ec, 0x3ecc1fed3ec3bf40, 0x3ebc50983eb483c2, 0x3ea5c73b3e9c5138, 0x3e9679fb3e914776, 0x3e81aed03e6e14a7, 0x3e663b1b3e624409, 0x3e619d4a3e5b0d35], fw [0x4385fd79437ec5b5, 0x437a517643704ab9, 0x436b694a4366bf1f, 0x435a7524434f1e7e, 0x43435e8d43142543, 0x4312122f4302f8d5, 0x42f2f90842f0164b, 0x42e8134742e47b17, 0x42d71e9d42ce2a1a, 0x42c8a80942c34edc, 0x42ae80ab42a34021, 0x429715ba427a3447, 0x427638cb42717e88, 0x4266fc13425d2478, 0x42597fa04251dcd3, 0x425078e9424e2f74, 0x42488db04247e2d6, 0x423853654218274f, 0x4201d6c342001f22, 0x41faa1c041f7c850, 0x41ebc57c41d56a32, 0x41cca58041bc6128, 0x41b8b36441b27396, 0x4198396341925a63, 0x4187ae28416bfba3, 0x415c62fd415a0225, 0x4156ed9d414df233, 0x41482bd84135c162, 0x411b5d19410a249c, 0x410986ec40ef3b66, 0x40edd38540ecbe0b, 0x40e47be340dde0b7], fw [0x466097a546605901, 0x464e108c463f3ef5, 0x461e12ba461b2be9, 0x460761a345eed970, 0x45ea7ecd45df269c, 0x45dc93b245c09ead, 0x45bda9a845b1d2ca, 0x45b0534045a830e2, 0x45a7fb27459f33d8, 0x458ee3c54583a836, 0x45828ad64580f1ea, 0x4580c094457542cf, 0x45721933456a5cb3, 0x456a41ac4564c8f6, 0x4560289e4550ecf8, 0x45382eec452dedea, 0x452d9ee6450d1ffc, 0x44f2db7c44e07c37, 0x44d95b9c44cd52b6, 0x44c7132744be75eb, 0x4498c32944971555, 0x4469c6044467647b, 0x446330d9445923a5, 0x44587f1e4455964d, 0x4442ddec44421d73, 0x4436265b4406121c, 0x43fd363043fccfbe, 0x43f9c32f43f61146, 0x43dce66643cee03b, 0x43cb905e43c53c41, 0x439ff1f04397a468, 0x4396c05b4395f285], fw [0x498a109b49865671, 0x49861a99497f37b1, 0x4979b97a496cab0c, 0x49686f6f495f54a9, 0x495c39694955cefd, 0x495424ae4949f0f4, 0x49404b34493cbc9d, 0x493b0d2e4928f13d, 0x4928c4b94919f322, 0x490e320f48edf761, 0x48e8a85548d8741a, 0x48d4bca048d08a7e, 0x48c532fa48c048dd, 0x48b4bbe848b492c3, 0x489950e3487ca0fc, 0x48663d1b485e6e7a, 0x485b74c148483cb5, 0x4829ce5248268cbc, 0x48243269482325c5, 0x47ff66d347ff590c, 0x47c8806f47c2c9d6, 0x47b40fc9476784fb, 0x475f1141474218a8, 0x474092d047344416, 0x47313226471cd1a0, 0x4716bc194709883b, 0x46f9169846f0b957, 0x46eac78e46e81557, 0x46d7ea5d46d3a1f1, 0x46cac0a346b2001f, 0x467aa61d46717488, 0x4668072f4660a7d2], fw [0x4ca8dc964c85691d, 0x4c8236d94c81fb01, 0x4c64c4c84c616a24, 0x4c610a9e4c4947d1, 0x4c44cd4b4c440601, 0x4c4081a64c389d05, 0x4c3787ae4c36a90d, 0x4c36438e4c345d8c, 0x4c0592904c04e640, 0x4bf30f2d4bd01325, 0x4bc4d4b54bb0732b, 0x4bafc3344b9ae3e4, 0x4b78e3014b64ac5a, 0x4b59d21f4b51b20a, 0x4b4e57924b449f4c, 0x4b22f0e24b21df31, 0x4b1ebe704b063516, 0x4af3e8614ae5e9ce, 0x4ad276414ad23d12, 0x4ac79ad74ac3e31a, 0x4abef1324a952f74, 0x4a7e821b4a7a1ec2, 0x4a7180984a70fab8, 0x4a6da7c84a6c37d4, 0x4a6036fe4a5873a9, 0x4a0e69d94a0568a3, 0x49f4f70049ec99bf, 0x49e56bdf49e43c68, 0x49e38baf49d3cac5, 0x49d2d4ba49bd068b, 0x49a2f12d499dd53e, 0x499d3259499a1f4c], fw [0x4f96dfeb4f941c91, 0x4f8f35b54f8390c3, 0x4f824af04f68c051, 0x4f5b70304f15e247, 0x4f13cb3b4f0edbd7, 0x4f037b284eef72b1, 0x4ed723714ea66f8d, 0x4ea270bf4e872631, 0x4e7a91854e773839, 0x4e75f5054e759811, 0x4e7117804e66242a, 0x4e55b2874e405d10, 0x4e3ac4a64e37793c, 0x4e351ed04e34864c, 0x4e2e018e4e2aa0fb, 0x4e11dd0d4e0d1f2c, 0x4e0ac6904e02157e, 0x4dfc935e4deb9251, 0x4de5cfd54de0e943, 0x4ddc9e404dd472cb, 0x4d9c88f64d988051, 0x4d910fdc4d75a3f7, 0x4d7276884d6fe3a1, 0x4d6d12044d68d135, 0x4d65191d4d64eacc, 0x4d5c17664d5a0328, 0x4d50260c4d45f6ab, 0x4d3ab2144d1f7228, 0x4d19715a4cf7fcbb, 0x4cec76db4ce14c47, 0x4cd310424cc7c2d9, 0x4cc38aa24cc0200c], fw [0x526ed0be525f0249, 0x525cff1d5246156b, 0x521f2a4e52105899, 0x5205678a5202fa6c, 0x51e626e251e3757c, 0x51d303d951ce1c87, 0x51c668ff51be9301, 0x51b1d79e51adad74, 0x519e51275185ab23, 0x5179f1f251799add, 0x5174311451732497, 0x51611718515c220b, 0x51491d6d5147a4ef, 0x513ef47d51181bd5, 0x510b30f550f97ffe, 0x50f90fb350ecb019, 0x50e7d35950e57abd, 0x50dd123450d6635d, 0x50b7ae2750b1c773, 0x50b11c5550a5b090, 0x50982ce95093ee71, 0x5084a5595081c000, 0x506e56f0506a410a, 0x503ef5df50387e3d, 0x50305cb25026b00f, 0x501551c250114d0c, 0x4ffeeb2f4ff9afed, 0x4ff8098e4fec0035, 0x4fd524a64fc69e79, 0x4fc1c20b4fb629e5, 0x4fa4bcfe4fa3edeb, 0x4fa32ec04f9e3ecf], fw [0x55afb1bb55af28e2, 0x55ad881755a5d602, 0x5591a23c557d2e3e, 0x557b3cec556b3f74, 0x556ab1265569028a, 0x5567bdc75567a690, 0x554f01ce554b4eb2, 0x5537ca65551b0ab6, 0x551646215509dd45, 0x54f9de7b54f11378, 0x54ee311354a98ddc, 0x5490e350547b8d84, 0x546ae678545dcccb, 0x5459d14f545925fc, 0x5454a61f543cb2eb, 0x54282b7d53f43f87, 0x53ee3d3453ec5252, 0x53e2f31f53d91c91, 0x53cd594f53b7ada8, 0x539f0502538c7ba0, 0x537bd1e753797d51, 0x537308f253521c73, 0x534d186c5330423e, 0x532bc45c53233134, 0x5319c55e5313326a, 0x5312b3ac53121ec8, 0x52f4edbc52f3d6f3, 0x52f160ae52dbe1a9, 0x52d6cf6652d2d3ea, 0x52d01ad252cdb77d, 0x52c2d268529f0f28, 0x5299f17b528ffcf9], fw [0x58fcf19a58f4730c, 0x58ed20bf58dcaf1c, 0x58bb82e158baa0cf, 0x58b9967658ab094a, 0x589801755893cebc, 0x5889dd0f588200db, 0x5879d21c58771d54, 0x5877083c58568a33, 0x5855f1195851658b, 0x583c23af582f29ce, 0x5829b5fb5822dfcb, 0x581856f4580806e1, 0x58076be258071696, 0x5800009157ffd085, 0x57fec46d57fb4e71, 0x57cd5a6b57b88fdf, 0x57b24aa457aaf702, 0x57a6326d5791a967, 0x578accdf577b98ee, 0x5771133b5766235a, 0x5759ad335755b1b7, 0x573880f85734857c, 0x56ecb94c56ea3b5a, 0x56e7c84656d3ecb6, 0x569ee3f0568a1d41, 0x567bb6f656476abf, 0x5646c95d5636f7e8, 0x5633bf605619bedf, 0x5614df3c55f90f7d, 0x55eac05055e923d6, 0x55e0ceb455dfeca2, 0x55c3303055b9bb42], fw [0x5c51d5f45c20615b, 0x5c09a3c95bf68576, 0x5bf149d25bef3da3, 0x5be901275bd9dfb0, 0x5bd88f845bc7d4ec, 0x5bb763495bb6ae3c, 0x5bb48dfd5bab7e5a, 0x5b66cd295b57617b, 0x5b4c07f35b3ceeec, 0x5b35cd325b299c4d, 0x5b2742855b2435f6, 0x5b17a7e45b168adf, 0x5b16231d5b09ddfb, 0x5b09ba115b05d30a, 0x5ae0fb6f5addd5b4, 0x5ad771a25ace1bb7, 0x5acbaa3b5ac27945, 0x5a96f5895a953cae, 0x5a7589fd5a6cf3a3, 0x5a6a0d7e5a40d787, 0x5a3c55105a3065e4, 0x5a1acc215a017594, 0x59f8905a59f0db94, 0x59ea0d8f59cbd94e, 0x59c1888159ba5f14, 0x59b2f33e59a84af5, 0x59a545dc59a04520, 0x5995180c598c2645, 0x5979981d5968ec2e, 0x5957e0985954d89e, 0x595449945942a9c5, 0x592c6d2059242b54], fw [0x5f30a8805f2fcd49, 0x5f127edf5f0ced5b, 0x5efd09de5ef25502, 0x5ee678605ec6077e, 0x5ec3b5545ec3960c, 0x5eb343b15eac80fe, 0x5ea3aab05e6c3249, 0x5e6b53685e6901a1, 0x5e62acc65e5e477d, 0x5e586c3e5e572231, 0x5e4b11135e48e5d4, 0x5e46d21e5e338440, 0x5e26bc205e2322ed, 0x5e1aaf2c5e10815f, 0x5e0fd4315e059a79, 0x5e01f6b25dfe14b8, 0x5df86ec85def1922, 0x5ddcdbd75dceadfe, 0x5dc56c545db65d60, 0x5d85eff65d7bc6b4, 0x5d760c795d6ff0db, 0x5d503e2a5d2349a7, 0x5d22ed225d1c7943, 0x5d0a01b85d094a05, 0x5cede2355ce2043c, 0x5cd5dade5cc3ec51, 0x5cb0e4fd5cab335b, 0x5ca77d1f5ca02163, 0x5c9ea5495c8665f2, 0x5c84a7575c727d08, 0x5c678b185c650833, 0x5c64cc965c55191c], fw [0x619b8f9c6187866f, 0x6186c7446169fe72, 0x6164e209615356c3, 0x6143b5ce613f08b4, 0x613a1c4c61249bf5, 0x61108c61610f8f2d, 0x610cee6d6108e427, 0x6105769860f97acb, 0x60f763bf60f57293, 0x60f3f21d60f2745b, 0x60e713ac60e05965, 0x60d853b860ce2a29, 0x60cbbc6e60c23c11, 0x60c070dd60babbf5, 0x60b7a5e560b2cebf, 0x6083e8ff608244d2, 0x606c867d605b864e, 0x6057c7dc602ae618, 0x6018b75460127e1f, 0x600395996000890a, 0x5fffc9df5ffda14f, 0x5ff72d705feec713, 0x5fe792fb5fbac860, 0x5fb80b4f5faaac32, 0x5fa713c35f96f1ac, 0x5f89b7595f85e788, 0x5f8185c25f727d66, 0x5f6e5d705f62a937, 0x5f6016475f5e6373, 0x5f50f9845f50aa88, 0x5f4c69b95f426495, 0x5f3d5ac55f33be90], fw [0x63df555a63dc8b0f, 0x63d42ef863d217ec, 0x63d059c463c70e00, 0x63c1c7d963be1c79, 0x63b69c5d63ae4985, 0x63aa018363957022, 0x638d82ec6378d888, 0x637878ac6375062b, 0x634a104363493105, 0x63387cc863228d01, 0x6312833863059a45, 0x62fd031762ef477c, 0x62ec933c62e7e976, 0x62dd756562da67cc, 0x62da542862cec364, 0x62cc77fb62cc73fa, 0x62c8e96462ab995a, 0x6292bf7c628cce3f, 0x6289b11b6288bdc1, 0x6285605f62816205, 0x627aed8d6272d72a, 0x6271a5d962709f9c, 0x6267a6946253dd97, 0x62484a21623d5d64, 0x62393b2d62271de6, 0x621d110762180ef2, 0x620e72bd62094237, 0x6208cdc361f8ea46, 0x61e7a18861e283b3, 0x61e0de2661d7be0b, 0x61d5cf5361ce3ad3, 0x61be00b061ae6e7f], fw [0x669393076691508a, 0x668a239f6673ef40, 0x666f85696669894a, 0x66674b19665d6b83, 0x665a61e266571583, 0x6656900766509fdd, 0x6635b627662edf0c, 0x662d92506625e2d9, 0x6624c470661e6d69, 0x65f3a20365d206c9, 0x65caa3cc65c4c9cc, 0x65bb275165b8d396, 0x65ad6642658b78d6, 0x6584720c6572316a, 0x6541b745652f90c4, 0x65212479651add30, 0x650c8ddf6506c9b8, 0x64f7bd1564df43c1, 0x64de641b64d39e73, 0x64bf7a2d64bd37e0, 0x64aafd8664a74820, 0x64a396846493194f, 0x648f8be4648922ac, 0x648366d76482a7ac, 0x6470697264623a9c, 0x64617b71643ae91c, 0x64332d856431d790, 0x6419bce16411c007, 0x6403bb9c640254de, 0x6400439063f9d48f, 0x63f55b3363e6f86f, 0x63e692f063e2f414], fw [0x6989caf169896548, 0x6989098f6975206d, 0x696bdef86960b805, 0x695f31726952cb40, 0x69429a606935160f, 0x69305160691a03fb, 0x6916c72168d3a35b, 0x68cdd3de68c2b55f, 0x68a5187e68a3503b, 0x689c9f2168971e8c, 0x68950613688b6d7b, 0x685bdc446857576b, 0x6844067c683b926b, 0x6835ecdb681c6b72, 0x681a906c680ee5c3, 0x68086e4767f877c0, 0x67f1242667e087b9, 0x67cac63367bb5a95, 0x67bb06d567ba2e55, 0x679d53c6679a2e5a, 0x6797b9d4677a9716, 0x6768cb07675d5bd9, 0x675999ab674b564b, 0x674b3f14674224b6, 0x67329a526722a790, 0x671cc4ba670e08ae, 0x6706269a66f5b4f7, 0x66f1179366ed75c9, 0x66daf7bd66da548f, 0x66d488bc66d3f2c8, 0x66d2b7b466b0690c, 0x66aa29ed66a1c22d], fw [0x6c45afb26c40b8e8, 0x6c3ec82b6c18f5f5, 0x6bf44c646bf3f494, 0x6bf17b4e6beca38a, 0x6bd654236bd103b4, 0x6bbf9a086bb8f5a1, 0x6ba8880b6b978af9, 0x6b968bc26b92adea, 0x6b9194516b7df9d0, 0x6b57b6fc6b53416b, 0x6b4ead0a6b410245, 0x6b3fe6e46b221d68, 0x6b1670d46b123098, 0x6b05c7a46afc1dd2, 0x6af544996af28d67, 0x6af262496aef11a7, 0x6ad2eda96ac7fe69, 0x6ac6a89d6aa1416a, 0x6a99721e6a8268cb, 0x6a7b99f96a7a9ba1, 0x6a6c33996a5d6aa0, 0x6a5aa0c06a4e76c1, 0x6a419f316a3e051e, 0x6a2c15e36a2656fa, 0x6a25f3416a244fda, 0x6a10d2206a0f8e5d, 0x6a0d4e7f69fa8669, 0x69f419fd69f16bba, 0x69e1843269dbc925, 0x69d9913469bb1221, 0x69aea6f569a49c4c, 0x6995e328698a4e80], fw [0x6ef558856ef0703d, 0x6ee766b96ee1eb04, 0x6ececfdd6ec88591, 0x6e93a9ce6e926c2a, 0x6e8ee3776e713fef, 0x6e623a106e5d0201, 0x6e56158c6e4ca106, 0x6e39e0706e33fd9d, 0x6e1d10176e025f3c, 0x6e01f0b26dfd71a7, 0x6dfc7a426dfbcaf9, 0x6dfb7d496df8a121, 0x6df7fe3a6de143d3, 0x6dd6d1ff6dcfe095, 0x6db66f1e6dada1d6, 0x6da983786da0027f, 0x6d7f88416d6f1fe6, 0x6d5699076d568128, 0x6d564e266d3c6acb, 0x6d3554ed6d33cf97, 0x6d27f64b6d13bce3, 0x6d0d34d16d07feae, 0x6d06ca106d04f735, 0x6cff35b96ce22f78, 0x6cde06d96cda47a5, 0x6cbc385f6cbb9531, 0x6ca235336c9e4b8f, 0x6c91c3906c8d3336, 0x6c86d9216c7898ab, 0x6c77791f6c709755, 0x6c69d1886c63a891, 0x6c4eff2f6c4da602], fw [0x723a4061722a15c7, 0x721d8af9721c11f7, 0x720fcef17202660e, 0x71ee817371edadd2, 0x71e198b171e139d3, 0x71d846b271d00cb2, 0x71cbd20a71c74f30, 0x71911cf9718cd817, 0x7170cdc17151f5f4, 0x71511c107137b62e, 0x7135c0d871303fbc, 0x712d6309711d0bfc, 0x7117c0727114588f, 0x710de8d770fe3fa4, 0x70f9520f70f3d9bf, 0x70f085df70d5ed86, 0x70d2d7c070b39b76, 0x70a72e907098becc, 0x708cb0a270868cfa, 0x705a3c6e7058d63d, 0x7052e76d7043e0f2, 0x702c7e58701d15ae, 0x700cb016700a82b4, 0x6fdd36d46fbfb8d8, 0x6fb724ed6f9a77ae, 0x6f9149016f7ddc86, 0x6f75ced26f74ef30, 0x6f73b0e56f69887a, 0x6f49866a6f3e5ff9, 0x6f285a2f6f13cd46, 0x6f12626c6f07e3a6, 0x6f0685a66efd9285], fw [0x75703877756a2edc, 0x755b65f8755a7f0a, 0x75538ae8754a137f, 0x75449c3a7518cb8e, 0x75104eea7509e497, 0x74fddb3274f61bbc, 0x74e9e91e74e98e3a, 0x74dd1a3b74bbee00, 0x74b3de9074b062bd, 0x74b0107f74afd97b, 0x74ac81e874a44628, 0x74a439de74a2b7a6, 0x7495e6d8748c5e58, 0x746fd069746db8e3, 0x74639e6974611cd0, 0x745dbcac74566fae, 0x74563ea974436018, 0x743fc019740b0ef1, 0x7401b6c47400a98b, 0x73f3398e73ec6647, 0x73d9e1c373d11f97, 0x73cb3a0c73c881d7, 0x73af266e73a19934, 0x7394128d738bc329, 0x73763a56736f1e57, 0x736e39ab7366fd9e, 0x73258483730560f3, 0x72f26f3972e0765b, 0x72da85d072a40961, 0x727cb8b57279ac26, 0x726dc6187258b9c1, 0x724df5fb72443ca7], fw [0x77beccfa77bd78f1, 0x77a862507791c740, 0x778ecbbe778e6fc6, 0x778ac4ac77883ec0, 0x77873615777d9258, 0x7766b63177605a8c, 0x7755c9ee775109ac, 0x774f6d85774db2b2, 0x773fe976773bd0fd, 0x771e1445771b122f, 0x77141c8a77132948, 0x76fe75b476fc89f3, 0x76f94aff76eddafa, 0x76ea98db76e5c31e, 0x76e17c6f76dc6af1, 0x76db5db876d9b10e, 0x76d110e476c71a74, 0x76c3a72976b32b26, 0x76b137a076962225, 0x7642025d76376022, 0x76282bc1760d73dc, 0x7603cf7375f4b21f, 0x75e9e40d75e0c003, 0x75de821675dd6d13, 0x75dc69a775dbfd1f, 0x75d95d2775cecc89, 0x75c0239375afbac7, 0x75a7267075a4acaa, 0x759fe9c975930e5f, 0x758ab4937584b40d, 0x7582b23d757ebd8e, 0x757a84de7577784f], fw [0x7a819f5a7a6d6d3f, 0x7a51aa567a4e9bb3, 0x7a3f74c87a307e1b, 0x7a2d5b6f7a1dbac8, 0x79fa561c79dff0f6, 0x79d929e179d4c81b, 0x79ccf14c79c51887, 0x79b3f8d479af665f, 0x79af532579a3ad06, 0x799dc6d9799a0c25, 0x79967fea798d09e8, 0x798cb5d17955fa89, 0x7950685c794c638b, 0x794bbe04794194d8, 0x7933408a79327328, 0x7912144f790da718, 0x7906401479039f21, 0x78f4e0cd78e9bf1e, 0x78e0b5fa78d94d7b, 0x78d4b01778bb83f2, 0x78b8776378b82140, 0x78b7789678b5c82b, 0x78b348f878a2b0e8, 0x789ec39e786dc28c, 0x785f2db178574660, 0x78515711783a288b, 0x78343861782019fb, 0x781c02d87816c974, 0x77f1fc2477e5c986, 0x77e4990577d2fee5, 0x77d0cfe977c62c62, 0x77c5662677bfb107], fw [0x7d313f107d1a28f5, 0x7d072a0f7cf7e1c4, 0x7ce960287ce8557c, 0x7cdfb6567cdcc887, 0x7ccc22de7cb9b5fc, 0x7ca5d0217ca4e7cb, 0x7c9be7087c99a741, 0x7c7c99ac7c787b06, 0x7c6dcc597c5b0637, 0x7c566da57c4843f3, 0x7c3ed9117c328c03, 0x7c2eba857c277372, 0x7c2717b87c25c9d7, 0x7c21e0bc7bf46aa4, 0x7bee2f707be50214, 0x7bda2aba7bd0907f, 0x7bb358fe7baf6444, 0x7b9fc2397b9e9150, 0x7b9256257b697538, 0x7b689f6f7b636695, 0x7b6262c37b5bc580, 0x7b58b8f17b370a1e, 0x7b3663c47b3608f3, 0x7b3152907b2c2882, 0x7b1639a17b14dcb8, 0x7b13b3367b047f63, 0x7afa5fa57af81d49, 0x7aea01467ad408d2, 0x7acee58b7abbf67c, 0x7ab87b4c7aa64de3, 0x7a9981277a91a35f, 0x7a85de697a83167d], fw [0x7fdb96be7fc4574d, 0x7fc414557fc13198, 0x7fbb0e8a7fba6a83, 0x7fb608bd7f89a761, 0x7f866f297f81debe, 0x7f80844e7f7aa16e, 0x7f718eab7f52b86a, 0x7f4754187f381760, 0x7f2e3fc57f1d80d1, 0x7f0d20b77ef3754d, 0x7ef25fcd7ef04b0c, 0x7eeb97327ee9429c, 0x7ee2ce3d7eda96cc, 0x7ecf1ed17ec5c7fc, 0x7ec19f5d7ebed52f, 0x7eb9a1107eaf3a56, 0x7e81e4137e79ab36, 0x7e6493e77e57a5e8, 0x7e4ba6f47e3e1ac2, 0x7e3679ad7e336d1e, 0x7e3297b37e32442c, 0x7e0f939e7e09945c, 0x7dee67637dec7866, 0x7de166957dd513d2, 0x7dcbbb057dbeeed2, 0x7d9985237d93fc11, 0x7d7dc2787d752cd5, 0x7d6b60817d6499cd, 0x7d5bd0d87d4af79c, 0x7d4940da7d47f6d3, 0x7d45859e7d3eca97, 0x7d3b55307d34b4d5], fw [0x82b6eef282b64aeb, 0x82b4acb582a52297, 0x8282ef2f82704f25, 0x825ad4c382560e2d, 0x8251dbe1824e98d2, 0x8243b201823fa1b3, 0x822d6c978223cd51, 0x821961398204aadf, 0x8202e0d281f9e797, 0x81f1c16a81ef55b5, 0x81ee403581eabf27, 0x81e7779a81e17157, 0x81deaea581d730df, 0x81c64b5f81c1a864, 0x81bd826a81b39b1c, 0x81aa76e981a07c29, 0x819ba7d3818efa53, 0x818edc80817d50ed, 0x816fb401815e441f, 0x815c98408156f2fa, 0x814d433781387fc8, 0x8117493e811338c0, 0x81100b5f810d4be0, 0x80e5c00580ce517d, 0x80ae01b380a0b9c0, 0x808388e9807a55bc, 0x80710d3d80671f0b, 0x80527a78804fe102, 0x8045d294804096f8, 0x8018a9598015e6ea, 0x801479da8000a89b, 0x7ff5ec877fe54090], fw [0x85f0abe585e5b62e, 0x85e54f4885df4d5c, 0x85d9739f85d8cdc2, 0x85d5ba1385cac91f, 0x85ac1a5b85a33e7b, 0x85a1a77c8559d2da, 0x8551d22f85348bd2, 0x8519580285154acf, 0x85002f5184ff8200, 0x84ff52c584f281f7, 0x84e9706984cba960, 0x84c40edf84a59a53, 0x84a00cca849851b2, 0x84924da9848e3801, 0x8473a72b845e51e3, 0x84542b30844e9af1, 0x844cb70384251cf6, 0x84239f408421ca76, 0x83daa38883d99704, 0x83d2d57583ca31e5, 0x83c2a73783b6cb17, 0x83ae9d5883acfba7, 0x839ede1283962f18, 0x83936ddb8386d1a8, 0x8371bc8c8362f085, 0x8341b2fc833d117a, 0x833c77608331744e, 0x83305c51832086c1, 0x8315f7b883112ae2, 0x830aa5d682fc8903, 0x82fb2f8b82ef2e07, 0x82db5cc882bb4df7], fw [0x8921eb1a89119cf3, 0x8901c65889003344, 0x88f53dfa88e12fb0, 0x88c0037588bd56d9, 0x88ac5df288a7fac3, 0x8886ce888881854c, 0x887df2a888709632, 0x8867e172886624e5, 0x885a19668855b342, 0x8854148488459cbf, 0x883670a388348707, 0x88319fe1882f9a04, 0x881fce40881af8a6, 0x8814c97f87fdc01c, 0x87fa9cb287f2fa7e, 0x87d7506387cef6cd, 0x87bfef47879ec30c, 0x87981759878b5094, 0x87870c978774321c, 0x87664ac187584edd, 0x8753d0fb87429be5, 0x8739061087365974, 0x87363bf487276b30, 0x86f5245486e25e12, 0x86e1e1c186b6872c, 0x8693fb418686502a, 0x86797f5c865b2be8, 0x865771be86574229, 0x864c6cf3864736ed, 0x862d74298627f25d, 0x862131b38611d820, 0x8603a5e685fdccf2], fw [0x8c248c8a8c1624a8, 0x8c05d8ed8c05d495, 0x8bfb3f648bf67b7d, 0x8bf0dda08beb7c3e, 0x8be9a0508be4e688, 0x8bdf75aa8bbbe3dd, 0x8bb19cb48ba83ebe, 0x8ba2c1ca8b9e4721, 0x8b8829978b704e55, 0x8b56cc168b34fe48, 0x8b16d90e8b11c8cf, 0x8b1073088afb925e, 0x8af5acd38ae4fc61, 0x8ade3a798ad550df, 0x8ad3f57e8abe64ff, 0x8ab229e08a95c53a, 0x8a955f8c8a9355f1, 0x8a7284008a699b9e, 0x8a622b298a5f0487, 0x8a5170308a4ba116, 0x8a40feee8a3cebdb, 0x8a335b578a2174a3, 0x89f7e9fe89e90368, 0x89e5319989d4fa55, 0x89c8318989c6e77c, 0x89bc95ee89b69769, 0x89a884fc89a3498b, 0x8991bfce898698d1, 0x898230928979f7e3, 0x89755fc4896eaf6e, 0x896d9b3e89610457, 0x895433898944a115], fw [0x8f8f0fe08f8c9a5e, 0x8f83483d8f6696ea, 0x8f6118468f4ff010, 0x8f3fec0b8f3cd22f, 0x8f2e83678f27bc5e, 0x8f03a5168ee173e6, 0x8ea842138e9a2789, 0x8e99d3a88e7e5204, 0x8e6542e38e61467a, 0x8e5f13ec8e52ac7e, 0x8e4b02828e443fe4, 0x8e29fc608e298233, 0x8df18d3b8dec7cfc, 0x8dcfd5e68dcd565b, 0x8dbf109c8dbdc33e, 0x8da786028d9e3546, 0x8d8cd6528d843fc5, 0x8d5a5ce98d551aa7, 0x8d54fb328d50a371, 0x8d4c37f38d3b5335, 0x8d389a198d2f3bbf, 0x8d28e5338d175989, 0x8d0e0f848d09998a, 0x8cf7549f8cf74bba, 0x8cc5b5fd8cc4e89e, 0x8cb277d18caa0d7a, 0x8ca2e5b68c914b96, 0x8c8da0368c7e96d2, 0x8c7dfdb88c753be3, 0x8c67fb388c6537de, 0x8c53663d8c51704d, 0x8c5013f18c484f6b], fw [0x9238b2979222cee2, 0x92201d1b921f77ec, 0x921579f99205cd2c, 0x9202708b91f6ba9d, 0x91d9ec0c91c65552, 0x91b458f591a57b72, 0x91a00bdb919d579b, 0x918aa40f917a326c, 0x917922f491536c9d, 0x914af9c19139ad51, 0x912ee818912aec9c, 0x9127bfa69122ff67, 0x9104659890e6ced0, 0x90e1f6b590dd3673, 0x90d8f19c90b80cda, 0x90b40e6c90b3c1ea, 0x9094caca908e7c94, 0x908d14d2908aa27b, 0x9088b6ba908164c4, 0x906c772b9069a15d, 0x9067f09090678a7f, 0x906782609054eebb, 0x904e27dd9047db65, 0x903f57ed90347a81, 0x9033c01b902f3f78, 0x902b2d2d901ac2d1, 0x8ff32c228ff20db6, 0x8feff9238fe61151, 0x8fd1ffe78fc824a8, 0x8fc549da8fc1232b, 0x8fb505468fa97f18, 0x8fa648928fa3ef37], fw [0x951d7f32951d757d, 0x9500605794f9903c, 0x94e9724194e4e5b8, 0x94d4c02e94d07d50, 0x94c4bc4394c235ba, 0x94c2137f94b0c64f, 0x94a6479694a1097f, 0x949675369453f677, 0x944e1852943a8abe, 0x94373ea794358db9, 0x9426cd049425adee, 0x941f299794159f93, 0x940a7b969405a0c9, 0x93ec94c793e8f59f, 0x93cba18f93c4c5d5, 0x93bf8ba493bb3da9, 0x93ba9dbc93a5d8f4, 0x93a2f0ef938682e3, 0x937292d7936556a8, 0x9360e9719351ee8a, 0x9351454e9342a4bd, 0x933a8b7e932fd9cd, 0x932b1fe0932780f8, 0x9315f693930c567e, 0x9309f3a592cde04f, 0x92cdbfa292ba3f23, 0x92b635cf92b1ea01, 0x92a79585929c7972, 0x92955d5892926cdb, 0x928787fa9280442f, 0x9269fffd925cde2f, 0x9244a42a9242c150], fw [0x9830d2cc98213d36, 0x981e29f3981d2340, 0x981955e5980ebda6, 0x97fea50397fa4dd1, 0x97f85dd297f570a4, 0x97f13c6397e73e6a, 0x97d996d397d6ee57, 0x97d4446997bf99e5, 0x979f3704979d7ef8, 0x9787bb0c977f66ee, 0x9748d4fc97310b1d, 0x9720bb0a97042b43, 0x96f57f6196eef7cd, 0x96e70c6896caf75e, 0x96c781f796c3a9cc, 0x96a655bc96840e8b, 0x9683a54e96808d21, 0x967bea36966be31d, 0x965cc9d99654ed21, 0x963b9d9e96387cb8, 0x9637c3b496323375, 0x9622e762961adebb, 0x96153fab9612486d, 0x960a905295d250d7, 0x95ce0ce795cddb1d, 0x95be3c0c95b63a85, 0x95adca6995aa6e2a, 0x95a68a7c958c9e2e, 0x956228eb955cb6f3, 0x955088f095468909, 0x9545e0bf953ea1b8, 0x9530f0c69523e942], fw [0x9b24151e9b1c2c60, 0x9b146cf09b0cb530, 0x9ae55edc9ad55675, 0x9ac408199ac1f297, 0x9ab0c6a69aa4e79a, 0x9a993f559a96ae18, 0x9a8ff6769a651dd0, 0x9a6484969a44b17e, 0x9a390a079a33142b, 0x9a2e93d09a28f488, 0x9a20a5429a14c693, 0x9a0fb5b09a0efc40, 0x9a0dfd8199e72f6c, 0x99e6407f99e333f0, 0x99d2aea799d0338e, 0x99b9aee0999fdf13, 0x9994199e998e91ac, 0x997c4ea8996fcd25, 0x9967c38599583f45, 0x995610b79946974a, 0x9940c6b09933a41c, 0x992634699922f141, 0x991277e19911f218, 0x98f695a998de206b, 0x98c058f098bc6d01, 0x98ba1c7498a9ad98, 0x98a9aad198a267ba, 0x98a14df29898f039, 0x98887e969866c393, 0x9851f4c3984b409f, 0x98434c7598426971, 0x9841c127983b671d], fw [0x9d869a999d84e672, 0x9d7f943c9d772f17, 0x9d6df33f9d6b0ede, 0x9d60fe389d515dfc, 0x9d3fd1fd9d37147b, 0x9d12fe6f9cfdc1fb, 0x9cf8d2979ced71e8, 0x9ce9b06d9cda0283, 0x9ccbdda29cbd12b2, 0x9c9d57a99c93b295, 0x9c8a72149c89269c, 0x9c889f359c639f0a, 0x9c5df97a9c56232b, 0x9c53169c9c52061f, 0x9c47bb489c429d0b, 0x9c4277b29c2214d1, 0x9c20845f9c1d8506, 0x9c16f3db9c0e7612, 0x9c04d9dd9c00e896, 0x9bf70d669bf65245, 0x9be23af49bde08a8, 0x9bd94ac39bd00d1a, 0x9bce252b9bc89b88, 0x9bc798599bbfc673, 0x9bb366329ba58e00, 0x9b90d7a69b8b633f, 0x9b86145e9b6a3155, 0x9b5bd4e49b5a5b66, 0x9b59431d9b575542, 0x9b4dd52b9b43698d, 0x9b3a1cee9b331b68, 0x9b2ca8f09b283d7e], fw [0xa0668b6fa045c30b, 0xa03c5f38a0259bd2, 0x9ff3a84e9fe28ae3, 0x9fe123759fd5e2eb, 0x9fd278a09fced168, 0x9fc3f5de9fbdae89, 0x9fb9a0f09faf32c9, 0x9fae90b29fa98a60, 0x9fa031d49f8d78d3, 0x9f847f9d9f706ed6, 0x9f57d63e9f3c48f9, 0x9f2f6b429f2dd443, 0x9f2cf55e9f226f75, 0x9f1eebb99f1d5138, 0x9f12d4439f077b3c, 0x9ef6ded99ef1a808, 0x9eca05939ec408f4, 0x9e8d39109e88e55b, 0x9e87662f9e768360, 0x9e6611bd9e58a1bc, 0x9e57e2919e4a4b1b, 0x9e45e8a69e44e582, 0x9e3b19bf9e350f93, 0x9e1024019df8764b, 0x9de971719dda1401, 0x9dd5f6f59dd136dd, 0x9dce60359dcca8eb, 0x9dca96189dc87f0c, 0x9db82ef99db174b2, 0x9dacca059d97ee54, 0x9d951fbd9d931134, 0x9d8bd7429d8b7ad3], fw [0xa33d12d6a336f629, 0xa32e9245a3217c3a, 0xa2fac820a2ef07fa, 0xa2edf950a2ea780d, 0xa2d9ab9ca2cb67b2, 0xa2c58f39a2c0cef7, 0xa2bd3f10a2ba8b4f, 0xa2b3b24ca2ada2cc, 0xa2ad1e44a270a8c9, 0xa26e3affa26e2952, 0xa26c4f3ea26c2e90, 0xa25316dea24fe9ec, 0xa24b2303a2257e46, 0xa222f071a21bc4a7, 0xa21acc21a20a1f6f, 0xa1fcc2f9a1f99fe6, 0xa1ebf87da1c83816, 0xa1c45b99a1c22669, 0xa1abbd2ca190957a, 0xa166fbeba164776a, 0xa15b2394a153c2f9, 0xa1525945a13e91d4, 0xa139d192a1369a79, 0xa135c530a1177d5b, 0xa1093cbca0e73d9a, 0xa0d5f469a0ce324d, 0xa0caefdca0c4259e, 0xa0b4c82ea0b1687f, 0xa0ac602ea0a33339, 0xa098294da0980e05, 0xa08aa11ba087b7aa, 0xa0878449a0698a05], fw [0xa666fe75a663c6fa, 0xa6441e96a62e56b7, 0xa6229d66a6094672, 0xa5f93817a5f6db59, 0xa5dd9d14a5d0322e, 0xa5c16fa1a5be6c8a, 0xa5bcaf5fa5b8f572, 0xa5af3a13a5a63fbd, 0xa5a04366a59eef2b, 0xa59e3640a59b8324, 0xa56a1b67a562d7d1, 0xa54c54eda548ef2c, 0xa547036ba53d137d, 0xa534ddd2a52aceed, 0xa5137251a503b2e2, 0xa4fda49ea4f17d88, 0xa4edcd8da4dc4d22, 0xa4d4321aa476055f, 0xa44093f9a42b493d, 0xa42ab4f8a4283cae, 0xa41c7198a41c5a61, 0xa41a1e6da403b59f, 0xa3ff76e3a3fe2a51, 0xa3f32bf5a3f0ab32, 0xa3cf25cca3cef2fc, 0xa3c1f1c7a3ade06d, 0xa3ada16aa3ad48e7, 0xa3ab0873a3a9edd6, 0xa3a5e925a39b6336, 0xa38c74eca38416c5, 0xa3739016a372c232, 0xa3519d50a34e89de], fw [0xa8b19beda8ae8fe2, 0xa8ab1a7ba8aae65b, 0xa898023ca895c582, 0xa890b555a88fd3cb, 0xa889ee40a867a70f, 0xa84f7ba1a844cf94, 0xa836e462a830be3a, 0xa828682fa80f91ff, 0xa80f52b9a80d8e3b, 0xa7fe773fa7f8a1c3, 0xa7f338b5a7ef2e85, 0xa7ee267ea7ed7341, 0xa7d93037a7cf4171, 0xa7cd391fa7a6dc1d, 0xa7725cb7a771e5c7, 0xa7638f0ca7599fa7, 0xa7598322a750b98c, 0xa74cb546a733b2c9, 0xa72d74cfa72bbc0d, 0xa7297943a7217a80, 0xa71a8907a70fbfc4, 0xa7066d8fa702f0db, 0xa7027c0ea70250d1, 0xa7021b70a6fd7ca7, 0xa6fd3130a6f187e8, 0xa6e0a9aaa6d35252, 0xa6c87e3ca6c0b6f6, 0xa6b35d22a6b09788, 0xa6a88634a6a5ce3e, 0xa68ab047a684a203, 0xa682dd6ca67a8669, 0xa67779daa66e3161], fw [0xabf34e34abe2af7d, 0xabd7991baba24f32, 0xab9feb2aab9bd095, 0xab97fe3fab89440f, 0xab85cea8ab6d6eca, 0xab638777ab4f971d, 0xab4b5c09ab431ece, 0xab425b3cab3b35e7, 0xab2a2fceab1dd2ff, 0xab166766ab09890e, 0xaaffb6e2aaff253d, 0xaafa57a7aae9b7dd, 0xaad92b6caad1383f, 0xaad0264caac943ab, 0xaab9e813aa8d461c, 0xaa891aedaa79cc16, 0xaa6c50cfaa69fb5e, 0xaa5dfcd9aa4a5c17, 0xaa358d47aa2868c8, 0xaa2559abaa20f791, 0xaa1effa1a9f7ba96, 0xa9dd04fea9bca5f3, 0xa9acc0aca9a33269, 0xa98e114fa98e092f, 0xa981177ca980826b, 0xa964c99ea957b171, 0xa951589ca94ea375, 0xa948e58ea94299a3, 0xa940618ea9385b89, 0xa92c1194a90648b7, 0xa8e3fa9fa8da0d24, 0xa8c11c68a8bab02e], fw [0xaf543521af32993e, 0xaf31f6a8af2fe4ad, 0xaf0d5236af0859d8, 0xaef696f3aeef2e9c, 0xaee15a7faed2b5d0, 0xaed10a6caece0261, 0xaebef992aea9abf9, 0xae93b209ae80f02d, 0xae774b19ae513212, 0xae45c767ae2b1342, 0xae261036ae18082e, 0xadda4519adc5d378, 0xadc56565adc1a12c, 0xad999827ad93929c, 0xad8974b1ad892684, 0xad74702aad6f998e, 0xad6b7c82ad69ace2, 0xad67fa49ad443b1a, 0xad3f6d68ad3a5728, 0xad3a03f1ad316daf, 0xad251044ad2402ba, 0xad21e1f8ad21235f, 0xad1ae009ad104174, 0xad0b6d1ead058ebd, 0xacff8233acf9f2c8, 0xacf9b3ceacf04db4, 0xacd25fd9acc16482, 0xacb22d23ac89790e, 0xac70de79ac58ba7c, 0xac3dbef4ac3aa3c7, 0xac35f65fac13f2c9, 0xac13b4c1abfad332], fw [0xb1aa56bab19d3974, 0xb196d17db1956cde, 0xb192604fb1869529, 0xb1867a98b1812bcc, 0xb17d9d35b17cd095, 0xb174187ab16d923d, 0xb15ba45ab1421890, 0xb14079bdb13e6fda, 0xb11303c6b1116cc7, 0xb10424c8b100aa26, 0xb0e98a08b0e1c29b, 0xb0d1c4d8b0c3bbc4, 0xb0bd8194b0b66ebb, 0xb0a69531b0a087a5, 0xb09c5559b09b916c, 0xb0921eb9b090580a, 0xb0742c54b0658d4a, 0xb063dab1b056c724, 0xb04f2457b044610f, 0xb03dc2e9b03c131e, 0xb02fb2dab02e7277, 0xb02bc346b00c21dc, 0xb00a625eaff320a9, 0xafef6e1eafe2cfc8, 0xafe042eaafaff94c, 0xafaf99f4afadabae, 0xafa17388af9d9127, 0xaf9bf904af96175c, 0xaf8c0661af88be90, 0xaf6cac3baf6ba458, 0xaf6a331daf6725e9, 0xaf5a07e4af595036], fw [0xb43c8679b4303054, 0xb426e53bb415f943, 0xb40ee42eb4099d80, 0xb407cba4b404d403, 0xb4044dd1b3fb99eb, 0xb3fb3116b3f948d0, 0xb3edb7f3b3ec20f4, 0xb3ea40e2b3e0b1e4, 0xb3e05b7db3cf9101, 0xb3ceccfbb3cd02dd, 0xb3bf9524b3bf40f2, 0xb3a98146b398fe74, 0xb391e6ccb388dfca, 0xb3764599b3735c33, 0xb36f60b7b33ebc18, 0xb325834ab3195db4, 0xb308ce17b3087b6f, 0xb2fb15dfb2f0f860, 0xb2ef0111b2e5168b, 0xb2d0dd95b2c86eac, 0xb2c674c9b2c26f16, 0xb2ae8860b2ad84f4, 0xb29d53f0b2784554, 0xb266ba8eb2595e18, 0xb24ba02bb248939c, 0xb2337266b2185350, 0xb21409abb20caad5, 0xb1f2775bb1e6481e, 0xb1e02900b1d6624d, 0xb1d14b20b1c73709, 0xb1c57cc9b1c1b3bf, 0xb1bc1b86b1b7beb3], fw [0xb7002e39b6f65798, 0xb6e9985bb6e42b30, 0xb6dc3be5b6cb7169, 0xb6bb0faab6ba43f8, 0xb6b7ca9eb6b374e0, 0xb6aa452eb684c032, 0xb6833359b67e280c, 0xb67a0138b679e880, 0xb66dd34ab63a9c80, 0xb63a3833b6333eac, 0xb6234f73b6197045, 0xb6153e1cb5f6f647, 0xb5f411e1b5ee25ab, 0xb5e38244b5df4363, 0xb5dd4624b5d5ca0c, 0xb5d570b3b5d0c03f, 0xb5c67aa2b5a5cb64, 0xb5a494afb5929444, 0xb59139eeb5906c29, 0xb57d39a6b575cca4, 0xb56a2104b567af49, 0xb567335db562edf0, 0xb54decddb546d010, 0xb544bfa0b53535d4, 0xb522725eb51104b6, 0xb50b43d8b503502b, 0xb4f69b54b4f65e1c, 0xb4eebdd8b4d32401, 0xb4975d98b496cfb3, 0xb48b6289b4797d9d, 0xb477eda1b46c3f11, 0xb4672846b449c2da], fw [0xb93d1ba6b934b0d8, 0xb91d744ab91827ad, 0xb9174b4db8fbed4b, 0xb8fa77b6b8ea0613, 0xb8e61492b8e1dff9, 0xb8ca2234b8c93e64, 0xb8c585f1b8c4c07d, 0xb8c161f8b8b36155, 0xb8a44f7ab8a2e2ae, 0xb88c7b4db8830ba0, 0xb87bb8e4b8638fb1, 0xb8439a23b8426376, 0xb8408878b82ce0cd, 0xb829d43eb8151222, 0xb8114e14b80abe77, 0xb8077f11b8052571, 0xb802b027b7f4d0af, 0xb7f23e84b7ebb8e3, 0xb7e4ce83b7e1b030, 0xb7e01b64b7d11249, 0xb7cf0469b7c13598, 0xb7b61e41b7aaff4f, 0xb79d7992b793fccc, 0xb7891a82b7854ff8, 0xb77d1576b77b3acc, 0xb77211c5b76640c8, 0xb7641a88b76308ae, 0xb76223bcb75f172d, 0xb75980edb7473878, 0xb71f6763b7183dbe, 0xb7173aa6b7109015, 0xb70ae481b7035bde], fw [0xbc23d3b7bc17cfd3, 0xbc049015bc01f96b, 0xbbff5d02bbf96fdd, 0xbbf6581ebbf1ff7a, 0xbbf092d5bbedcdcc, 0xbbe5e67bbbe1f4fa, 0xbbe11e9cbbd24e73, 0xbbc4ba40bbc0c8bf, 0xbbbded28bbbcb27f, 0xbbb9f28fbbb8191e, 0xbbb3e98abb96e349, 0xbb8e5760bb7f03a7, 0xbb7d246cbb73d4e6, 0xbb52ff60bb519b95, 0xbb3e4173bb0b89c4, 0xbb03b300bb02ab63, 0xbafdb63dbafb0f84, 0xbade93cbbabd1600, 0xbab281e2ba9e48b2, 0xba9be9c5ba8c6c59, 0xba7f7e5dba622130, 0xba61cfe4ba4d4c9a, 0xba40f4f5ba39f998, 0xba38f5efba36efc3, 0xba34d25aba0c00b3, 0xb9f69016b9e36f0c, 0xb9e1d041b9d10bc5, 0xb9c57d66b9b0d1a3, 0xb9a60c48b997124f, 0xb9851a58b96ade7f, 0xb9644e87b95d71d5, 0xb94cb2b9b93d382b], fw [0xbf6d0d35bf657362, 0xbf558b59bf3b66da, 0xbf2f50efbf15f17a, 0xbf0a60d5bee31ab7, 0xbedf4442beccdff6, 0xbecc87afbec77187, 0xbec2dcb7beb9cd90, 0xbeb78212beb23ce3, 0xbe98a155be85bbde, 0xbe7cacd9be760e39, 0xbe5ff7cdbe36e038, 0xbe2c4f72be198ee3, 0xbe0c3856be05d05f, 0xbdf9762dbdf74d45, 0xbdb46975bda20482, 0xbd9f24c5bd9a291a, 0xbd901e4dbd894062, 0xbd862eccbd806ba9, 0xbd78fcdfbd750371, 0xbd5f29e1bd5c1d52, 0xbd4b7109bd413d1b, 0xbd40f3c4bd3943e5, 0xbd37353abd16ede1, 0xbcf3505fbcf07de4, 0xbcdf0877bcd1c3e8, 0xbcc93f9dbcacb20b, 0xbcabbff2bc8b85d0, 0xbc7d9df1bc7ad72c, 0xbc704fe0bc535cb9, 0xbc52fa0bbc4b0649, 0xbc46b816bc44bcdd, 0xbc38fc0ebc36991f], fw [0xc2374742c234e6c2, 0xc21c0092c2161b07, 0xc2130ad6c21143c1, 0xc206f1d9c206413d, 0xc1f55a41c1e47bbf, 0xc1e315b7c1defb1f, 0xc1c86817c1bdcee4, 0xc1b22885c1a79423, 0xc1941e3bc18da4c6, 0xc18d98cbc18aa406, 0xc1655cfec16051b4, 0xc157394cc1414adb, 0xc13da068c13c357d, 0xc12219cac11f8215, 0xc11e0fe8c1165d79, 0xc111ce50c10c6293, 0xc107039fc0f32dad, 0xc0ecf329c0d20172, 0xc0ca6d1bc0c812ec, 0xc0b87bf6c0b64e54, 0xc0a1147cc08d447d, 0xc07db4afc0744d1d, 0xc063031dc05358e0, 0xc05075b9c04a1db2, 0xc035fc14c02ac2b5, 0xc01bba1bc0183065, 0xc00f0a33c006a761, 0xc003a6a1bffa5e28, 0xbfe71305bfdd620b, 0xbfd04b5dbfbddd9d, 0xbfb6a303bf9ef608, 0xbf88baa4bf85c802], fw [0xc556f4b7c552f93b, 0xc5500ab8c54ea4bb, 0xc529e41ec5272ed8, 0xc513233dc4ec13f3, 0xc4d9321ac4d1cdec, 0xc4bc2576c4bb07a4, 0xc4a40131c498c2b4, 0xc48ffea3c486846e, 0xc485167cc473fff5, 0xc4692b06c4684cf8, 0xc4655833c458ac0f, 0xc43980d0c41bdc11, 0xc4185495c41708e7, 0xc416e9aac40a5d37, 0xc3f79ef2c3d76d36, 0xc3c3f354c3b22ebc, 0xc3910281c38def3e, 0xc383e75dc36e6a4e, 0xc36b7924c36a131c, 0xc367f8aac365168e, 0xc3576b77c34c21a0, 0xc34a9aa9c3340a3f, 0xc32fe3f8c326d149, 0xc318523ac2fb5d8f, 0xc2e7bd4cc2e3de38, 0xc2d51255c2cdc5f7, 0xc2b9be05c2b66a95, 0xc2aee341c29ed783, 0xc29a073fc29891ca, 0xc27d35a8c273f08e, 0xc2722489c26639eb, 0xc2645039c24f2ff1], fw [0xc7e7f45bc7e681a6, 0xc7d3cbd3c7d0b906, 0xc7ca4049c7c6c820, 0xc7c2dbe7c7bebedb, 0xc7b6e80cc7b3e647, 0xc7956ff1c7762cc8, 0xc75ff6fdc75fdf18, 0xc75c51d6c758ad42, 0xc758960bc7309eeb, 0xc7228b7dc71a53f9, 0xc713fc0ac70476a4, 0xc6fb288ac6fb0b45, 0xc6d9f6a0c6c9d53d, 0xc6c77340c6c630b8, 0xc6c3a787c6bc4b7c, 0xc6ad5026c6a850ce, 0xc69a4149c69a253a, 0xc6994cd6c69802c9, 0xc69415dbc689cfa6, 0xc687b2b6c6838b60, 0xc67464d8c668a36b, 0xc665f384c6646760, 0xc6552a88c6491e7b, 0xc6467b11c644c749, 0xc6067363c5f991c7, 0xc5e4e743c5e306e6, 0xc5ce14b6c5c65947, 0xc5bb2e16c5ad5c0d, 0xc5a2d976c59cfd47, 0xc594cf0ac5911ec2, 0xc57835f3c5735514, 0xc56fd0f6c564fec7], fw [0xcabcc34fcabbe0d3, 0xcaab1765caa41e4d, 0xca9e6dc8ca9d9014, 0xca8b4130ca854e31, 0xca75f643ca69ca78, 0xca693636ca66a424, 0xca5df19fca5bbf80, 0xca4b818dca3cc1ae, 0xca2d52ddc9f8aaa6, 0xc9e648abc9d9b2ca, 0xc9d5d708c9c86707, 0xc9c54a7cc9b9bb31, 0xc9b4aacdc99baee6, 0xc96df49dc958f950, 0xc949d94cc945bc40, 0xc945a3f0c942afb1, 0xc93e9a7cc92825cb, 0xc91b84d0c8f4765d, 0xc8f352b0c8e877d8, 0xc8e73ff5c8e6f462, 0xc8dfa6bfc8d0f5d0, 0xc8c1f8edc8bfcb52, 0xc8be236fc8b1b7cb, 0xc8b0a732c8a21188, 0xc89eb9dec89ddc7c, 0xc88c05aec87d8da3, 0xc87b9a1fc871ad41, 0xc84169a2c83fb2f4, 0xc831a8e4c8307093, 0xc82dad68c81eb05c, 0xc8061995c8044bcc, 0xc800ae22c7f95668], fw [0xcda45b47cd9fff7d, 0xcd7e573ccd7be6fc, 0xcd710531cd664b41, 0xcd62848ccd5bbdc8, 0xcd576d6acd4e4108, 0xcd415851cd3d9278, 0xcd3c6ce3cd25eafe, 0xcd25dabccd1ca52c, 0xcd0cb882cd005ac5, 0xccfc435fccf48b0e, 0xccec6201ccd35ed3, 0xccc4476fccc0fcd8, 0xccbeea45ccb319fe, 0xccb08b35ccb061f1, 0xcca58a7bcca35335, 0xcca31b34cc98d0eb, 0xcc946f5ecc8859ba, 0xcc862093cc69bc84, 0xcc564c7fcc476213, 0xcc45b9b4cc438dcc, 0xcc419ca8cc248d79, 0xcc20706dcc206a71, 0xcc1c8e73cc178da9, 0xcc073e7ccbe2d4ca, 0xcbd4c063cbc1a88f, 0xcbac2483cb98d79c, 0xcb645909cb5d929d, 0xcb4de086cb42362e, 0xcb3dad0fcb1e8d16, 0xcb18495ccb0b24c0, 0xcaf0ac6fcae7ce05, 0xcadefff9cac9ad16], fw [0xd0c64464d09cbcdc, 0xd08f1957d0855eef, 0xd07057f7d0579e30, 0xd056f947d0519ae9, 0xd0471f8bd04591a5, 0xd03682b1d03671f5, 0xd03204bed01eed44, 0xd0117463d00ba6cb, 0xd00898ead0061547, 0xcff631cacff61c35, 0xcfebd4bfcfc38475, 0xcfa16ae3cf9cd29c, 0xcf9801f9cf8b0758, 0xcf82bd49cf803ea8, 0xcf738518cf62298d, 0xcf4ab9d9cf3eeb17, 0xcf3bba7dcf206de1, 0xcf1acdbecf09666d, 0xceee5ad8cee972fc, 0xcee8410ecec51a92, 0xceb9302cceb8e492, 0xceacd821cea3a291, 0xce9d317dce97709f, 0xce9476c4ce78a044, 0xce67dc7fce438869, 0xce34b4d3ce2a509a, 0xce12acbdce10a212, 0xce0b2ed4ce071682, 0xce02f739ce01544f, 0xcdf5f71acde5a707, 0xcddaedb2cdc58d7e, 0xcdb7ea1dcda46143], fw [0xd339078ad331ad74, 0xd32c6b24d308df01, 0xd2dbab9fd2bd4e54, 0xd2ae059fd28755d2, 0xd28493d7d280ae5b, 0xd27fef30d272b626, 0xd2724159d2614d33, 0xd23830a0d22e2b68, 0xd229bb77d224a7c8, 0xd217a456d214f742, 0xd2121d60d1f581eb, 0xd1f2a2b7d1f16e02, 0xd1edce06d1e73f25, 0xd1e03b98d1ddf6ac, 0xd1dcdddbd1cb1061, 0xd1caab89d1c5f399, 0xd1c1f81dd1b60105, 0xd1b3e3e1d1a8b889, 0xd19c161fd18ee28c, 0xd18c2dbed1878c4e, 0xd177e5aad16b6101, 0xd15209b8d1426bf0, 0xd141b9a5d1325eeb, 0xd126f694d1263102, 0xd11eff5ed1117cbf, 0xd10504c7d104dde8, 0xd0ffe74fd0fddcd6, 0xd0fb7c21d0f989fe, 0xd0f3f8b8d0f3f05c, 0xd0eb563fd0eb43f4, 0xd0da4fced0d4a32a, 0xd0d1b73ed0ccd355], fw [0xd5cc6739d5c174d0, 0xd5b8a219d5b6e99b, 0xd56e21c1d5677fe1, 0xd55d2d9bd54cf586, 0xd5461f56d53c0160, 0xd5283e39d5231010, 0xd50a69cdd508df95, 0xd4fce388d4f2fc7b, 0xd4f2df3ad4e67b9f, 0xd4d9d714d4d8be43, 0xd4d297e7d4cd56e4, 0xd4c981b0d4c776bc, 0xd4c475cdd4c1f352, 0xd4b9d8dfd4b8aad9, 0xd4b859b7d4b55e80, 0xd4b25eeed48e980e, 0xd48c7677d4674169, 0xd45509d0d450fc64, 0xd449d26fd4388b0c, 0xd41bb4edd41b5815, 0xd41adfc6d40f1149, 0xd4027130d402266a, 0xd401a48fd3ff9916, 0xd3f9bd3ed3f9b38b, 0xd3ec30ecd3e0827c, 0xd3d85595d3ceace5, 0xd3c59be6d3c0d274, 0xd3c0131ad3a9db3b, 0xd39fecb5d36f1b3e, 0xd36e3c8ad366a0da, 0xd348f582d34199c6, 0xd3407957d33cfe6a], fw [0xd8c00dd2d8b31e4d, 0xd8aedb43d8ac59cf, 0xd8a9c93cd8a40a68, 0xd890e8aad884817f, 0xd87761b6d873d1ec, 0xd873bf02d86f477e, 0xd86df934d8636049, 0xd8590cbdd8447e37, 0xd842340ed83b4ca2, 0xd8286260d817c359, 0xd80f2482d80df226, 0xd7fab12dd7db94af, 0xd7daa643d7d9366d, 0xd7c87fc7d7c35724, 0xd7b87c39d7b5b947, 0xd7b48b41d7a9eedd, 0xd7a5e50dd7a338bf, 0xd7a22ae9d79c95b3, 0xd78e1d0fd736391d, 0xd72fbdfdd724869c, 0xd722cbd7d71f2790, 0xd709eb45d6fcfeb1, 0xd6f593f3d6e84a19, 0xd6dd7f29d6da4d43, 0xd68fe629d68b9799, 0xd680fa58d66a1cf2, 0xd655478dd654974a, 0xd648f0b7d644d5ea, 0xd638ded2d6297478, 0xd623a9afd617b297, 0xd600b50bd5f2ceb6, 0xd5dcb4a4d5cf1b79], fw [0xdb6b9cd7db6b27e6, 0xdb69f8d4db56c3cb, 0xdb53c8acdb49fbab, 0xdb41e882db33c0ea, 0xdb25f6c4db25de82, 0xdb253dcfdb0bbe4f, 0xdaf6a952daececae, 0xdae7e6badad77517, 0xdad6eb34dac5d155, 0xdabbb43bdaba8cbe, 0xdaab2f4edaa333f4, 0xdaa1bbf3da9fa9f8, 0xda933066da91c6b0, 0xda8f0b14da8a0d1c, 0xda85aa0cda7fc0de, 0xda7d4f6dda5f32a3, 0xda5895fbda484a64, 0xda2d4143da0ffd7a, 0xd9e78c99d9e62c4f, 0xd9cedd48d9bf3e85, 0xd9b5e42ed9aebcda, 0xd9a7e6e2d99cf8ef, 0xd98e2dffd9855386, 0xd984c0ead9842d82, 0xd977d2c7d96993e4, 0xd964f7b0d94fedcf, 0xd946cd8bd944d11f, 0xd9441954d92879d7, 0xd9203956d91abe8e, 0xd9160ceed913b858, 0xd9074b3bd8eac17a, 0xd8e80f28d8db6938], fw [0xde83bb0bde765fbf, 0xde61a199de60bdab, 0xde4cbd63de44ad01, 0xde3788d1de302df8, 0xde29cf0dde22e2c3, 0xde079eb7de00523c, 0xddf9f453dde6727c, 0xddd2cb9cddd26122, 0xddb9507fddb858e7, 0xddb19f61ddae0dfe, 0xdd9d9c5bdd86b2c7, 0xdd7c7020dd690541, 0xdd5a750bdd560d69, 0xdd46cdeedd31790a, 0xdd1975b8dd0ef7eb, 0xdd02259adcfeedc0, 0xdcf4641fdccf60e0, 0xdcc8e5e7dcc862d2, 0xdcc7700edcc56c9b, 0xdcbf1b51dca2d1a8, 0xdc8fb3aedc74094d, 0xdc73ea13dc7126cb, 0xdc65a420dc4cceba, 0xdc418a23dc21f060, 0xdc16fbc2dc0d2f61, 0xdbf6474cdbf572bb, 0xdbf545bedbf00706, 0xdbe90ca3dbd9e851, 0xdbd8fad8dbaa7ba5, 0xdba5a9a4db94743b, 0xdb8cc912db87fa86, 0xdb847d69db818708], fw [0xe0f957fbe0ecfef1, 0xe0ccf316e0ccbbf7, 0xe0affad7e0ae1239, 0xe0a30bdee09f1e21, 0xe09cd297e0930d14, 0xe088c22be080ca01, 0xe07f6840e07b0923, 0xe079921ae0785088, 0xe073db4be05eb6a2, 0xe04dedefe04abe89, 0xe0416d22e02d5972, 0xe02042a2e01105ea, 0xe00c2d37dfffad92, 0xdffb27d4dfeec758, 0xdfdcd9c7dfd5b31e, 0xdfcf184cdfcbe36d, 0xdfc76cf1dfbe8636, 0xdfb80c57dfae65d0, 0xdf9cd075df96aa86, 0xdf91ea44df84cd99, 0xdf7790efdf6fca7b, 0xdf6c2dabdf66018c, 0xdf5eb7efdf4e9e40, 0xdf48af22df434fde, 0xdf3f564cdf3d6a8b, 0xdf2782e7df1c3e50, 0xdeffb233def9cc9c, 0xdef8467edef40bbe, 0xded2b405decabb33, 0xdec17445de9da669, 0xde995363de96b282, 0xde8fb054de8922ff], fw [0xe3999989e391ac54, 0xe3907ec1e388c666, 0xe3831edae3824ddd, 0xe380ab0ee37caa69, 0xe379d24ee376e98b, 0xe36ad5ebe366ee04, 0xe35e2765e35b7e2e, 0xe355bd50e34e8f78, 0xe349ce57e3338c48, 0xe330a207e318f182, 0xe31427afe2f51543, 0xe2da61bfe2cedc78, 0xe2ba669ee2b581f0, 0xe2a7b197e2993a63, 0xe2979b32e2879372, 0xe2860003e280ab71, 0xe2805560e278a615, 0xe26c9e71e2667061, 0xe263cdf9e253f07b, 0xe245f101e23da9a5, 0xe23b36b4e22a0943, 0xe21a0a79e2114079, 0xe205f91fe1f19857, 0xe1ece0a3e1e9adcb, 0xe1e48d9ee1d72a00, 0xe1d480c9e1bee8da, 0xe1b132b1e1aea3da, 0xe1a3c322e193a8fd, 0xe191e6b8e1850367, 0xe16e17dee169bcb7, 0xe163d72ce16095ee, 0xe1566d10e14720ac], fw [0xe6ed55fbe6e3625b, 0xe6d7aa02e6d694ff, 0xe6bcfd57e6b80e5b, 0xe698f704e686d653, 0xe6844c80e6744db6, 0xe65d78cde65a07cd, 0xe6575e96e6437391, 0xe602db09e5fac2de, 0xe5f0f5abe5ef43a8, 0xe5d78f3fe5cfc970, 0xe5a990a5e5a5a9d4, 0xe5a4a9f7e5a2ba75, 0xe59cedb3e57fab2f, 0xe57c35c8e57ba934, 0xe567a074e55e5c0c, 0xe55b098de54fd0e3, 0xe52ea4a8e525e9ab, 0xe52096eee515eae1, 0xe50ab678e50a1c3f, 0xe504bd70e4f9d177, 0xe4ea0af8e4d413d2, 0xe4cf928ce4c461f8, 0xe4c27f23e4b082a5, 0xe498c2e7e47cd936, 0xe46b9971e45fb794, 0xe455d9dde43bb867, 0xe4367a8ae3f5f73f, 0xe3f15d38e3ee6a8a, 0xe3e9fc32e3e8df59, 0xe3e10d25e3d1668a, 0xe3cfa43fe3c7b31e, 0xe3b65954e39d314d], fw [0xea0288fce9e15cc1, 0xe9df42c3e9de49b1, 0xe9de2ceee9cdd803, 0xe9a5a1abe9a18b2e, 0xe99c14bde982b6bb, 0xe96cccd7e961200b, 0xe9335077e92c477e, 0xe91eca2ce91941e7, 0xe917341fe8d51a8a, 0xe8cbe29de8c46981, 0xe8c13723e8b5a7dc, 0xe89bf01be88bf677, 0xe86315aae85fc8b4, 0xe85a58dbe85a3c74, 0xe8574c4ce8565d61, 0xe851d8eee84ef1da, 0xe8455cf3e843fabc, 0xe829606de8284f9d, 0xe81c7756e8151758, 0xe80a7167e7fb4b1b, 0xe7f79da0e7e5eb60, 0xe7e5cf72e7c06e85, 0xe7c04d28e7be0ab0, 0xe7b76d89e79ed984, 0xe75e6169e75d9317, 0xe751ba45e74dd754, 0xe7464d9ee7308e0a, 0xe730880ee729b7da, 0xe723eb18e72350fe, 0xe71b7764e7186d69, 0xe7172161e706a894, 0xe6f01aeee6ee9dd9], fw [0xec2da446ec10d9c7, 0xec0cdb22ebf8e044, 0xebe329c6ebde2227, 0xebd97525ebcae14c, 0xebc7cd57ebc31e2b, 0xebb6e104ebb66b79, 0xebb35eeaebb275cc, 0xeba696caeb98992f, 0xeb905c09eb8b7f66, 0xeb5f91caeb573d28, 0xeb520b7aeb389cb4, 0xeb33f9e8eb312b0e, 0xeb291a6aeb26835b, 0xeb243005eb185a85, 0xeb180b34eaf72b83, 0xeaefcb85eaef61a1, 0xeaebc7cceaeae3bf, 0xeadd5272eadbc177, 0xeacd025feac5482c, 0xeabfae34eaaf0145, 0xea96eec5ea9221b6, 0xea8cd6e0ea89dc62, 0xea83c289ea7ab733, 0xea5b0c0bea5a41d1, 0xea52e002ea5191b8, 0xea47e00dea458b77, 0xea45388dea3ca541, 0xea3ac82fea32f02e, 0xea2c6e72ea259842, 0xea174cd8ea12f3dc, 0xea1157dfea10fabb, 0xea048201ea046c07], fw [0xee875fceee863574, 0xee6e54c1ee663393, 0xee5df0aaee5d6762, 0xee58acadee578297, 0xee50a294ee493ca4, 0xee3b997dee2d841e, 0xee2a66fcee17194a, 0xee053299edf6174b, 0xede41f13ede28814, 0xedd8de42edd3fe9f, 0xedbc3411edbbb647, 0xedb8069fedaaf3e0, 0xeda7b68ced9ffc59, 0xed8c5676ed88a1df, 0xed80162ced7eb46e, 0xed651f8ced4ec06a, 0xed4b3acced3a5c4f, 0xed3885a9ed35c038, 0xed3379baed2d942f, 0xed1ef1c3ed17596e, 0xed07ec42ed04a2b1, 0xecf8709aecf79f15, 0xecf6ea38eced9290, 0xecda2a19ecd08532, 0xecc43bf6ecc23f3f, 0xecb8fddeec97f525, 0xec94d30cec811499, 0xec80b541ec7ddecd, 0xec76c8eaec68ad3f, 0xec54ed6cec426174, 0xec412fd2ec35e047, 0xec358d2dec2f8bb0], fw [0xf13efa80f13236c4, 0xf1312dc7f1240a35, 0xf123f0d1f10ba484, 0xf0fac8ebf0f9d087, 0xf0e4490df0e34ab7, 0xf0c83567f0bed340, 0xf0b3926ff0b176ca, 0xf0b157c0f0a0ac4e, 0xf07cf8dcf077370c, 0xf0717197f069401a, 0xf060fff4f059fb17, 0xf0560b1af04be056, 0xf041203ef03fd3b9, 0xf0363cb7f0297497, 0xf02819c8f015a996, 0xf015107cf0140e9d, 0xf013c67cf01339d6, 0xf00fd765f002d196, 0xf0008319efeaede8, 0xefea7901efe4bf1e, 0xefdbf629efcc312c, 0xefca8f02efc01c5e, 0xefbeefe8efa1f8e2, 0xef8cdda0ef72a952, 0xef6e3932ef4dd006, 0xef473281ef2ceb29, 0xef228c30ef0cba2f, 0xeeeb8df4eed43ea1, 0xeed2729ceebe9f7a, 0xeeb1aaa3eea2b3d5, 0xeea1f86bee94b634, 0xee8d3dacee8cc917], fw [0xf4242796f41ce63e, 0xf40f1fa4f40da1c7, 0xf40be1f4f409dc8b, 0xf3f6a953f3e1f2a2, 0xf3dd462df3d4772b, 0xf3a2e994f3a18872, 0xf39495a8f3774181, 0xf35889aef357ad09, 0xf35646f1f355db7f, 0xf34b6b4cf343f447, 0xf33a0594f3241922, 0xf3189816f317f1aa, 0xf30fa6e4f306f364, 0xf3044cb6f303ff8e, 0xf2f46ac0f2ee7aa9, 0xf2eb4bdaf2e6d3db, 0xf2d82adaf2d2fa52, 0xf2bb7007f2b3c291, 0xf286a462f262553b, 0xf2576c0bf24fc8f9, 0xf246e7f1f2454daf, 0xf2416689f23e3773, 0xf238ca96f2328c67, 0xf21da028f203db26, 0xf1fc25c0f1f0441c, 0xf1dda9e0f1d430fa, 0xf1c77969f1c6d43a, 0xf1c2a23af1c094f7, 0xf1b3082ff1a884a7, 0xf19953a7f197982a, 0xf178ab58f16433a2, 0xf15362fff1451d0c], fw [0xf6a54247f6a22712, 0xf6929862f6793a14, 0xf67321e9f66071ba, 0xf656bd67f652fac6, 0xf651f5aef64a75f6, 0xf6397261f635e5fc, 0xf62db3bef62b0d75, 0xf61f50ebf614b9c1, 0xf6125eeff60e36f3, 0xf5fa0435f5f79029, 0xf5e8669af5e63a6c, 0xf5e23d03f5d98fc3, 0xf5c81930f5bd36cb, 0xf5bb2160f5b72fdf, 0xf5b1731ef5b11a02, 0xf58e76bef58dcd61, 0xf5756ac7f57493a5, 0xf566b75ef5644392, 0xf5541ce4f5233057, 0xf51eb4d8f5198090, 0xf512e044f5102d31, 0xf50100cbf4eb4520, 0xf4e20c85f4de8f53, 0xf4d97455f4d0b699, 0xf4c2b4a2f4c1c3cb, 0xf4b274fcf4b20b49, 0xf4a12a47f49250e5, 0xf48b4a1bf4828326, 0xf47c1a9cf4748bc0, 0xf4700460f45b7078, 0xf4560c67f452925e, 0xf43ea804f4375c15], fw [0xf90c2490f90a360f, 0xf9025264f8f95d34, 0xf8f93baff8e8a273, 0xf8e5e1cef8de0905, 0xf8d5ab62f8d5702b, 0xf8c8e87bf8c8038a, 0xf8c2dd72f8c02cf4, 0xf8b443f0f8afdce1, 0xf8a1f812f897731b, 0xf88f0875f88c274b, 0xf886f1fdf8853b6f, 0xf88032b5f8799881, 0xf8699769f867eb91, 0xf867e504f863c94f, 0xf86023faf85f72ad, 0xf856653ef8531826, 0xf83f0ccdf83ef7bf, 0xf83edf1bf80fd529, 0xf80fa5d7f80aee51, 0xf7fb74a3f7d67523, 0xf7d19d82f7d184be, 0xf7bcc0b2f7aa09f8, 0xf7a63cecf7949e4f, 0xf78d2929f7872a83, 0xf77f7816f7768f05, 0xf772a748f76f63ff, 0xf765fe48f7592973, 0xf71ab267f709822f, 0xf706385ef6f5b3c1, 0xf6f2a53bf6edb4c3, 0xf6e855f4f6de7734, 0xf6d19e42f6aa29b7], fw [0xfbb43604fbb3d847, 0xfba3301bfb8b8853, 0xfb7b1bd1fb770bac, 0xfb69db4efb5918ff, 0xfb4c9e7efb4a9975, 0xfb444b96fb2c8343, 0xfb212d50fb199348, 0xfafacca3faf9977f, 0xfae2ad6cfae29e15, 0xfad3a473fad26a12, 0xfaafbf55faa6ddd9, 0xfaa46c44faa1ace8, 0xfa981ee9fa894fc9, 0xfa80f119fa6c7bad, 0xfa5bb17bfa5a5baf, 0xfa585340fa4966fe, 0xfa47dd24fa28f577, 0xfa1c32b6fa12fcfa, 0xfa0b9507fa000812, 0xf9f4b5abf9e0ec8b, 0xf9d1d4b4f9c20df9, 0xf9b92b61f9b337ad, 0xf9af7decf9a1a316, 0xf9827208f9751a7c, 0xf973cf3ef961ad3d, 0xf95c5222f94bf9a1, 0xf94ab2fdf93ba98e, 0xf93b25e7f93552c9, 0xf9349e95f9316fd8, 0xf9261620f92329e5, 0xf91f4475f91c2196, 0xf914268ef9142092], fw [0xfeda7c51fecd2811, 0xfec66aedfead3db3, 0xfea1a851fe95ff32, 0xfe85fe3efe7e626f, 0xfe73b469fe5bbf53, 0xfe55bef9fe52b26a, 0xfe24c856fe220d1f, 0xfe13f2d5fe0ebbb5, 0xfe07f476fdf98ba1, 0xfdf6ad0bfdf073a6, 0xfde2e99dfdde8dd4, 0xfdd59d02fdd580d0, 0xfdcf84dbfda354c0, 0xfd8769a1fd853031, 0xfd7fe379fd76ed31, 0xfd5e5fcafd5d50d4, 0xfd5584c9fd4b03c4, 0xfd4a9839fd3ad5ac, 0xfd3a2a43fd2bc886, 0xfd24d5dffd1f973a, 0xfd03a9a4fcfbf309, 0xfcf9a076fccfe1dc, 0xfccf6050fca51e49, 0xfca02ee5fc8ef8ea, 0xfc8ec413fc80c5bf, 0xfc7e5270fc708872, 0xfc6b416cfc666783, 0xfc5d2635fc545ce9, 0xfc3a7421fc1006f6, 0xfc0c8227fc0be493, 0xfc08801ffbeed4bf, 0xfbc86efafbbd6799], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffab1ce, 0xfff50c3effd9afcf, 0xffd6a736ffc410ad, 0xffb79723ffa3e72e, 0xff9fd4f6ff7dc5cd, 0xff794db8ff7779f0, 0xff7169daff56d937, 0xff39bd84ff27ea6a, 0xff16fe31ff140849, 0xff08ad5ffeea573c, 0xfee7f7fffee204af, 0xfedee089fedacfc7]]
def HTl7 : List ℕ := [fw [0xf749acb0f6cce5f, 0xe88b6d20e4c0f08, 0xdf01ab00d495e62, 0xd255d9f0cc511a3, 0xc6f02360c6a088a, 0xc1d7f190bef2d90, 0xbe3a09b0b58b305, 0xb4d3db20b2e4b86, 0xb14f2240a6f7783, 0xa5e173a09a7e3ed, 0x9a0593b098ac5dd, 0x97a543a0969e297, 0x9451bc608df98f3, 0x8dd5b0608b94f19, 0x88e09f8085cd29d, 0x80eda0e07ff5ce5, 0x7650b0e0758a6c1, 0x6c6891b06c5a50e, 0x695a3d2067e73d2, 0x66e022f061af49e, 0x5b80fb405a562ca, 0x56db5ca0550378d, 0x52f03d5051c527c, 0x4fb8a3304f7766d, 0x4e7981704e704ca, 0x4b692db0477108b, 0x3ab11f2037221c7, 0x36a767d031020c5, 0x2e054e101eb2462, 0xc90fb6006426fd, 0x39b3fc00343b1d, 0x31c1af0021500c], fw [0x1b5a3e511b45b48d, 0x1b2eb5381a8f8140, 0x1a1573e719f20798, 0x19b901f419b7ee9f, 0x1965dc9b1948a392, 0x1943c3ef1925fc49, 0x18f1e19418efdb7c, 0x18aa219f18553e82, 0x1849ef69183526cf, 0x1828c32e180ced0c, 0x17d8728f1733d011, 0x1726a6541723243a, 0x1718c06616dd3a72, 0x16a86204165f26f1, 0x165aa90f162f30fc, 0x1609e01115fc9c30, 0x1578fdaf1571a0f0, 0x154e0f0115344c3d, 0x14dc922714db9b8b, 0x14c3ed6514c2ca62, 0x14a87f9014a315c7, 0x13c7119c139925bd, 0x136762f0135594c2, 0x132263c4130e9ada, 0x12c8e0fd12adcd73, 0x12a5f22d1213fabf, 0x1200e75e115ce641, 0x115861131147ef70, 0x114565b2110e242c, 0x110b82f3106996c7, 0x103f57dc0ff14538, 0xfcb14d40f8a3d59], fw [0x2a4a41a12a3ced61, 0x29c277ba295bc633, 0x29565d8e28ea0c04, 0x28ca359028ba5d89, 0x28a9339127d62cd3, 0x2790017d276ffedd, 0x2723fb54270a0bdf, 0x26593e4326296180, 0x25b7a2742582c24a, 0x2568347d254be1a1, 0x2539b56325116866, 0x24c014f4246900ff, 0x243b017b2437c8da, 0x242457462407386b, 0x234162d223390b94, 0x232c860222c5e114, 0x226a685422416392, 0x218e2afd217db95a, 0x21747ba52158334f, 0x2142bab22126f52f, 0x2123185720fd92b1, 0x208c8765206f8e8d, 0x205c381e2051d1d5, 0x1fe3c1e01fdfc9b0, 0x1f93ece61f08f623, 0x1e81d8f21e4f1964, 0x1e33c7541d305a47, 0x1cfadb8d1c982891, 0x1c5310071c46c543, 0x1c2357bf1c10719e, 0x1bb0e58e1ba60207, 0x1b856ee61b84d5cc], fw [0x36f6302c36eb6aea, 0x369a079c36486cac, 0x3638b59635ac4bb9, 0x354af6aa35314ac1, 0x35101e86343becaa, 0x342836c234254e54, 0x33ed9ec133e28029, 0x33d88a00339c3b73, 0x3389212133318d0c, 0x330a8db332acc139, 0x326fdcf8323fd0a2, 0x3236c85932356a59, 0x312c565a3118d027, 0x30ae6cf4306b4f7e, 0x306a90bb30140008, 0x2feb1d122f9528cb, 0x2f5f99962f2edde4, 0x2ec079042e90ea6d, 0x2e4555872e34ac57, 0x2e24294c2dcb0df0, 0x2d7d5b742d6ce9d1, 0x2d504c6a2d294d11, 0x2d1068e52cd380ff, 0x2cbc70fd2c7319c4, 0x2c5f36132c564468, 0x2c5429b72c3111bb, 0x2c1337262bc3eac6, 0x2b6a771e2b64d18e, 0x2b49751f2b275c73, 0x2b08291a2ae91308, 0x2ac69e872a97afba, 0x2a7109692a5de0d8], fw [0x427395884218274f, 0x4179a55c411b5d19, 0x410a85b940cbde91, 0x40a41188408638fa, 0x40746a51406ccfea, 0x401844db3fe89aaf, 0x3fd3cc7e3fc88bf4, 0x3fa75fb93f7728a6, 0x3f5d9f383f55fc6b, 0x3f1d14233e914776, 0x3e5b0d353e1d92be, 0x3e03cffa3dd3a6ab, 0x3db0840d3d94f0d8, 0x3d847f353d78034d, 0x3d4d8c263d4c9f7b, 0x3cccab8c3c7b483e, 0x3b45ae273af44ad9, 0x3ac2d0e63a889ecd, 0x3a49f6e23a43013d, 0x3a420dfb3a370439, 0x3a2c69fe3a106122, 0x3a068ef639db06b0, 0x39a47f4a3991901d, 0x3901a16838b89dc4, 0x38b398c038a82c21, 0x388963bd383f339d, 0x383cd6c7380bfeee, 0x37ead2b337d31e91, 0x37c504bd379c9d96, 0x37955d863759849c, 0x3739381037349c9e, 0x3706b2d736fa10c9], fw [0x526ed0be5261074b, 0x521f2a4e51b98fc1, 0x51a6d19f51546d3d, 0x50bfe55850bc02e4, 0x50387e3d500e13f4, 0x4fff8e124ffda251, 0x4f99fc4a4f941c91, 0x4f824af04ee3c8fd, 0x4ed723714e7890ad, 0x4e0d1f2c4d01c1e9, 0x4cf3db034ca8dc96, 0x4c5f2f394c43d2ca, 0x4c3de9ac4b87b65f, 0x4b7ac4844b59d21f, 0x4b21df314b063516, 0x4a952f744a056fe7, 0x49e56bdf49d3f01e, 0x49b2dbef498a109b, 0x4986567148483cb5, 0x480c281a47d57e94, 0x47bbec034709883b, 0x46f9169846eafc78, 0x46b50fc646605901, 0x464e108c4649b967, 0x461e12ba4580c094, 0x4578917d45628c0e, 0x44d95b9c4467647b, 0x44421d7344236926, 0x43fd363043c8e288, 0x439ff1f0437ec5b5, 0x43435e8d43142543, 0x42f2f908427638cb], fw [0x5f2e8c875f1e954b, 0x5f1e356f5f0ced5b, 0x5efd09de5ea2bfda, 0x5e9e99915e6901a1, 0x5e1a7a675e075200, 0x5ddfa2435dc70937, 0x5d75a5e95d542b42, 0x5cab335b5c55191c, 0x5c01f3af5c014311, 0x5be901275bd88f84, 0x5bc7d4ec5bb76349, 0x5b57268b5b4c07f3, 0x5b2742855b1a7997, 0x5b05c33d5b04ee16, 0x5ad97b535aad8600, 0x58ed20bf58dcaf1c, 0x58bb82e1585ffbe9, 0x58596e4357dbaf2a, 0x5766235a5755b1b7, 0x575173625734857c, 0x5683927756683608, 0x564cdf31563c6d8e, 0x5619bedf560a7c31, 0x55e0ceb455d282f0, 0x55af28e2559855f8, 0x557b3cec554f01ce, 0x54b07fdb545dcccb, 0x5459d14f5418f8dc, 0x539a9985534fbb41, 0x53408d26532fc804, 0x530be01d52fb6e7a, 0x52d2d3ea528ffcf9], fw [0x6c0092c16bfff931, 0x6bcd751d6bc2d271, 0x6b968bc26b49c5e4, 0x6b3705c46b0f453d, 0x6afc1dd26a7b99f9, 0x6a5aa0c06a39690c, 0x6a2c15e36995e328, 0x6973954569254504, 0x68e7c89868cdd3de, 0x686f11b7681a906c, 0x6811791467eb6c75, 0x67e675ab679a0927, 0x67625ed8674fd35b, 0x674b564b674b3f14, 0x67329a52672dbaaf, 0x66a89e606694185f, 0x666c6560659c2f49, 0x6560cee4654acbfb, 0x64bf7a2d6482a7ac, 0x63f9d48f63c70e00, 0x63b69c5d63957022, 0x633805c163228d01, 0x62394fca622f6d5e, 0x61f8ea4661e283b3, 0x619e78ec619e6f33, 0x6187866f6186c744, 0x61831c7d613f08b4, 0x6112a28660f97acb, 0x60f763bf60e713ac, 0x60babbf5602edf6f, 0x5fb80b4f5f4c69b9, 0x5f3d5ac55f33be90], fw [0x7b3663c47b13b336, 0x7ab2dd7a7a4297fe, 0x7a3f74c879e77e6a, 0x79d70cc7799dc6d9, 0x794c638b79336bdf, 0x78d4b01778d309c8, 0x7881a67a7863a04e, 0x783a288b77a86250, 0x7793ec3377779bbe, 0x77672a1b7755c9ee, 0x771382e777081f86, 0x76fe75b476fd4826, 0x76ddb8e676db2c5f, 0x765cb7a27651ec39, 0x7637602275dd6d13, 0x75542efa751138d4, 0x74f61bbc74b0107f, 0x74ac81e8746b49b3, 0x7438ceba7400a98b, 0x73ec664773cb3a0c, 0x73bc8637736b22e9, 0x730652ea72e847ca, 0x72e44c4e72b4ef9c, 0x72a409617255da2e, 0x71e139d3719f1bd3, 0x71167cc270f085df, 0x708e7a3c70729276, 0x6f69887a6f0685a6, 0x6e5044516e3bc895, 0x6e1e97906d4cd980, 0x6d416ce66cca02e8, 0x6cc2c8bf6c4da602], fw [0x881af8a687664ac1, 0x87160b188693fb41, 0x8686502a8683f73c, 0x86797f5c864736ed, 0x85e54f4885cdc3ef, 0x85ac1a5b85a8b4fa, 0x857ab7188559d2da, 0x84c40edf843f9319, 0x84183eef840be1a8, 0x83fb70058315f7b8, 0x82fa154682a775e9, 0x824ca25c8239b804, 0x821ba93c81db2582, 0x81bca47c81b519a0, 0x81ac32d98190ec29, 0x81850a1f80ff8f9d, 0x8045d294801f6119, 0x8000a89b7fdb96be, 0x7fba6a837f83f5ca, 0x7f7e4dc17f789238, 0x7f52b86a7f4536f4, 0x7f3bebdb7ef28114, 0x7eeb97327ee2ce3d, 0x7ed00fed7ec5c7fc, 0x7eb052717e81e413, 0x7e7eac9f7e3297b3, 0x7d752cd57d29550c, 0x7ce960287cdfb656, 0x7cac20d17caa6fc4, 0x7c1ea3177bf46aa4, 0x7bdfc6567bd55370, 0x7b5bc5807b58b8f1], fw [0x966be31d965d35b0, 0x9637c3b495be3c0c, 0x95adca6995468909, 0x94f9903c94f37efb, 0x94e4e5b894e30d58, 0x93cba18f9360e971, 0x93557ab79344f3c7, 0x933a8b7e92d02056, 0x92b1ea0191eae38a, 0x91e72cf091c65552, 0x919780f291365c35, 0x912aec9c908aa27b, 0x90602f8b902f3f78, 0x8ff32c228fdcfb6a, 0x8fd1ffe78fcc89c7, 0x8f7b00de8f26c81d, 0x8f16567a8ee92709, 0x8e8e08488e6e58ca, 0x8e023b9b8d8efdea, 0x8d8cd6528d58b6e9, 0x8cf74bba8cdfe002, 0x8cd0a95f8c753be3, 0x8c6537de8c1a7612, 0x8bd97cde8b9a7acd, 0x8b704e558b49abfa, 0x8b16d90e8af5acd3, 0x8ab6a24c8a9378ad, 0x8a653efe8a570a2c, 0x8a335b5789c83189, 0x89b6976989a3498b, 0x898a3fb289755fc4, 0x8904c79888c00375], fw [0xa56a1b67a548ef2c, 0xa534ddd2a5137251, 0xa476055fa4283cae, 0xa3f78c2aa3d7aab2, 0xa3cac574a3a9edd6, 0xa32e9245a30ef885, 0xa2c58f39a2c0cef7, 0xa2be2056a2901052, 0xa286666da26e3aff, 0xa26c4f3ea24b2303, 0xa243c80fa20eb1e1, 0xa109ac48a0e73d9a, 0xa0254dab9fcdf971, 0x9f706ed69f33fdb4, 0x9f1eebb99e7f685f, 0x9de971719de4ebbf, 0x9dda14019dc87f0c, 0x9d8bd7429d7e1351, 0x9d0b28bd9cd02d48, 0x9cc11a319c8cfa5d, 0x9c429d0b9c16f3db, 0x9c0f46c89ba41b18, 0x9b6a31559b025771, 0x9af085209ae0137d, 0x9a651dd09a0f7f62, 0x99c0099c998f2e34, 0x9967c3859946974a, 0x992634699851f4c3, 0x9848087a97fd0452, 0x97e73e6a97e43315, 0x97aa96a09758676c, 0x96f463539691620b], fw [0xb3edb7f3b3e05b7d, 0xb3cf9101b33ebc18, 0xb339b98fb3195db4, 0xb2fb15dfb2f3ea40, 0xb1e3cb4fb19d3974, 0xb11303c6b1116cc7, 0xb0feb781b0ea7c63, 0xb072ead4afb84531, 0xaef696f3aea4b2b5, 0xae80f02dae436e98, 0xae261036adf1a965, 0xadc5d378adc1a12c, 0xada2a4e3ad892684, 0xad74702aad69ace2, 0xad275185ad16d836, 0xad104174acf6e41b, 0xacd5ee37abf34e34, 0xab81c6b9ab4b5c09, 0xab2a2fceaa8d461c, 0xaa4a5c17aa358d47, 0xaa1effa1a9cb3ee7, 0xa9a33269a979db99, 0xa9155651a9113945, 0xa8ab1a7ba889ee40, 0xa867a70fa84f7ba1, 0xa7fe773fa7f7438f, 0xa7e0608aa7954bb9, 0xa72a2d3da7132b8d, 0xa6d7177fa6c87e3c, 0xa6c6a5dca6a573a5, 0xa684a203a6094672, 0xa5af3a13a56ac47f], fw [0xc3e72665c39e0b01, 0xc38def3ec36e6a4e, 0xc36a131cc36898aa, 0xc330f318c3123e54, 0xc2df620fc273f08e, 0xc23468d5c1d0c166, 0xc18aa406c15864aa, 0xc13da068c1199ddb, 0xc0f8b5fec0e6e7d0, 0xc0b64e54c08d447d, 0xc06acc81bfeec28a, 0xbfc6a505bfbddd9d, 0xbf7541b7bf3b66da, 0xbf0ad351bef60d39, 0xbee31ab7beda7c9f, 0xbe54a004be160cc6, 0xbdfae9d5bdf74d45, 0xbcfcf60fbcc3ccab, 0xbc92afecbc1b590c, 0xbc049015bbbded28, 0xba9e48b2b9d10bc5, 0xb9b0d1a3b96f46d5, 0xb93d1ba6b9174b4d, 0xb8ea0613b8e61492, 0xb8b4f8c0b8a44f7a, 0xb8160ca3b80a17ff, 0xb7c13598b76640c8, 0xb5c6cf77b59139ee, 0xb567af49b55437f4, 0xb52f63d2b5253e90, 0xb4f9237cb4f65e1c, 0xb40b9648b4057b70], fw [0xd0ffee78d0f87824, 0xd0cdfafcd0a714d6, 0xd093c97fd032333a, 0xd004016dcf9801f9, 0xcf1acdbecefab01b, 0xceacd821ce7ebdd0, 0xce2a509acdb94f50, 0xcd8cfbe8cd64b468, 0xcd5bbdc8ccd8e7bb, 0xcca58a7bcc6b0035, 0xcc45b9b4cc248d79, 0xcb3dbebccac9ad16, 0xca8f2fbfca8a003b, 0xca66a424ca1e5d07, 0xc9fe338ec9f8aaa6, 0xc9e648abc9d5d708, 0xc9c86707c9b4aacd, 0xc98d4e6cc949d94c, 0xc947c6b8c945bc40, 0xc93beb1ec9375515, 0xc8fda9f6c8e6f462, 0xc8c00846c83ff293, 0xc7c2dbe7c7af7ebc, 0xc6fbc094c6d9f6a0, 0xc6b29a3fc6a997be, 0xc66136f1c63b74ad, 0xc5ebb41ac5dbdfea, 0xc5db4277c5a2d976, 0xc569c59dc556f4b7, 0xc552f93bc4ec13f3, 0xc4b47748c45a6ddf, 0xc439b512c42156e2], fw [0xdc73ea13dc7278ba, 0xdc54bf71dc4cceba, 0xdc418a23dbe8e171, 0xdbe71a38dbd6a895, 0xdb76cd12db6e8530, 0xdb0bbe4fdae1427a, 0xdad6eb34daa1bbf3, 0xda99c881d9f08921, 0xd99fb116d97a0b44, 0xd95e15aad8f8a76a, 0xd8dac82dd8a9c93c, 0xd8a7e25dd890e8aa, 0xd86f477ed86cdabd, 0xd81d5217d7e10e10, 0xd7ce406fd7c87fc7, 0xd753cac8d66a1cf2, 0xd6604981d64bb097, 0xd648f0b7d604ef66, 0xd5aa1634d5677fe1, 0xd521416ed4cfde20, 0xd4c776bcd4b8aad9, 0xd49574c1d484aad4, 0xd465ca95d449d26f, 0xd4441173d41adfc6, 0xd3ff9916d3f9b38b, 0xd36e3c8ad348f582, 0xd33cfe6ad2d83d1b, 0xd28e160ad2724159, 0xd2614d33d1f2a2b7, 0xd1e73f25d1ddf6ac, 0xd1b3e3e1d149db72, 0xd11eff5ed11561ee], fw [0xe8859de7e81c7756, 0xe7fb4b1be7e8b273, 0xe7d4544be7b29e74, 0xe75ce5c6e751ba45, 0xe7384233e7308e0a, 0xe729b7dae706a894, 0xe63beb83e61ab6cb, 0xe5adc39fe59d51fc, 0xe564719fe52096ee, 0xe4719f60e455d9dd, 0xe4114c77e3bfe929, 0xe3b4b56ee3999989, 0xe35b7e2ee2f51543, 0xe2d30f72e2cedc78, 0xe2c29dcfe2a17194, 0xe2805560e253f07b, 0xe23b36b4e22a0943, 0xe21a0a79e1e9adcb, 0xe1b989d0e1b5984f, 0xe1850367e173d337, 0xe163d72ce14b2bd8, 0xe12567f2e11a742f, 0xe0ecfef1e080ca01, 0xe07b0923dfc81b67, 0xdfc6bd67dfbe8636, 0xdfb04c12df3f564c, 0xde8922ffde74993b, 0xde3fc002ddef193a, 0xddee0299ddb858e7, 0xdd7c7020dd712618, 0xdd31790add0652b1, 0xdd02259adc9f14be], fw [0xf603f72af5d98fc3, 0xf5644392f537ebdb, 0xf5198c01f4e6888d, 0xf4b274fcf48b4a1b, 0xf4689a35f40da1c7, 0xf3ea7f58f3c9999f, 0xf39930d3f3774181, 0xf33a0594f26aaeaa, 0xf2195d09f203db26, 0xf1f8b789f1d37081, 0xf141b6a1f13144fe, 0xf0b5e9f4f0a57851, 0xf05831bff013c67c, 0xefa97a5deeacb027, 0xee578297ee493ca4, 0xee356496edea4494, 0xedd8de42eda997e9, 0xed7b5ed5ed6a50a5, 0xed651f8ced5a6596, 0xed59df02ed4ec06a, 0xed3a5c4fed2d942f, 0xed18ed57ed17596e, 0xed087bb4ecae6731, 0xec76c8eaec4f109d, 0xec229a84ec10d9c7, 0xeb8b7f66eb6101cf, 0xeaa0aaa8ea5dfe9a, 0xea52e002ea4436f7, 0xea3ca541ea1a02db, 0xea0c9b4ce9de49b1, 0xe99c14bde934bd3d, 0xe8d70135e8cbe29d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffab1ce, 0xffd9afcfffd6cf0d, 0xff8380aafecb9950, 0xfe8cfd73fdf073a6, 0xfdc9d14bfdb128bf, 0xfd51f1b3fd3ad5ac, 0xfd256f9ffd139dfe, 0xfcfbf309fc3dc047, 0xfbcea990fb9e723a, 0xfafacca3fad67492, 0xfa28f577f9f5df15, 0xf9ee831bf9827208, 0xf9491183f93552c9, 0xf914268ef9142092, 0xf90f51d7f8b3323f, 0xf883852af8759e9f, 0xf71b63a9f6d8bd7c, 0xf66071baf6397261]]
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf6397261ea52e002, 0xe52096eee455d9dd, 0xdf3f564cde8922ff, 0xd36e3c8ad11eff5e, 0xc949d94cc6d9f6a0, 0xab4b5c09ab2a2fce, 0xa84f7ba1a6c87e3c, 0xa5af3a13a26e3aff, 0x9f706ed6966be31d, 0x8cf74bba881af8a6, 0x7cdfb65670f085df, 0x60babbf558ed20bf, 0x58dcaf1c55e0ceb4, 0x5459d14f4f941c91, 0x40a41188401844db, 0x3cccab8c3c7b483e, 0x35101e8632356a59, 0x2b49751f1948a392, 0x18aa219f154e0f01]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 47
  | 6 => 92
  | 7 => 19
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x6d4484f4
  | 3 => 0x2180a963
  | 4 => fw [0xc0242e6e, 0x57202234017aa0c2]
  | 5 => fw [0xfd745d2d, 0xf8c3ec4ef39e4a83, 0xedf30eb2e8a8b468, 0xe2de2b47dbffa9f1, 0xd546f62cd01846a5, 0xcb6f3211c6089276, 0xc0063f92bb03b300, 0xb574fd87b056b0db, 0xab2a2fcea5a8feac, 0xa03027b899da6552, 0x94a86b1a8ebf9ab5, 0x88a57d4c835b8e69, 0x7eb1324678d760b9, 0x73826d626d91f791, 0x66db4bdf62d9d640, 0x5eddb3e658425abd, 0x541aef98504c2ad2, 0x4c0f47b64718e8ee, 0x42874df43cc711eb, 0x372000b6325f4568, 0x2bc05e6b24bccff3, 0x1dc6e61d18cd487c, 0x13ccae340b9635e4, 0x643d081001cb2c4]
  | 6 => fw [0xfedacfc7fbbd6799, 0xf9142092f6aa29b7, 0xf4375c15f1451d0c, 0xee8cc917ec2f8bb0, 0xea046c07e6ee9dd9, 0xe39d314de14720ac, 0xde8922ffdb818708, 0xd8db6938d5cf1b79, 0xd33cfe6ad0ccd355, 0xcda46143cac9ad16, 0xc7f95668c564fec7, 0xc24f2ff1bf85c802, 0xbc36991fb93d382b, 0xb7035bdeb449c2da, 0xb1b7beb3af595036, 0xabfad332a8bab02e, 0xa66e3161a34e89de, 0xa0698a059d8b7ad3, 0x9b283d7e983b671d, 0x9523e9429242c150, 0x8fa3ef378c484f6b, 0x8944a11585fdccf2, 0x82bb4df77fe54090, 0x7d34b4d57a83167d, 0x77bfb1077577784f, 0x72443ca76efd9285, 0x6c4da602698a4e80, 0x66a1c22d63e2f414, 0x61ae6e7f5f33be90, 0x5c55191c59242b54, 0x55b9bb42528ffcf9, 0x4f9e3ecf4cc0200c, 0x499a1f4c4660a7d2, 0x4395f28540dde0b7, 0x3e5b0d353b3b1405, 0x383f339d35731364, 0x33359a6c300b20e6, 0x2d4adb842a9df346, 0x286adb1a25fcaaa8, 0x231a8b4f1fdfb223, 0x1d18a4c61a7b9d8f, 0x1828c32e1506b8b6, 0x12b06a2e0f92250a, 0xd199e720a3fbf3b, 0x7fb91df05af5c46, 0x2f6923b0000ee90]
  | 7 => fw [0xf6397261, 0xe8cbe29ddc9f14be, 0xd11561eec42156e2, 0xb4057b70a56ac47f, 0x9691620b88c00375, 0x7b58b8f16c4da602, 0x5f33be90528ffcf9, 0x427638cb36fa10c9, 0x2a5de0d81b84d5cc, 0xf8a3d590021500c]
  | 8 => 0x154e0f01
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
def PTl2 : List ℕ := [0x3100002220]
def PTl3 : List ℕ := [fw [0x2b3100, 0x23120015213003, 0x4220001810100181, 0x2200018102]]
def PTl4 : List ℕ := [fw [0xaea330008920300, 0x1332302ba330034f, 0x334009b102001a32, 0x3000033006e23020, 0xc330402dc31402a, 0x610004a9241049e1, 0x44e7200089304, 0x541340055434003, 0x55214006730302a6, 0x1020322234040c22, 0x402fb20301513310, 0xc522303ec224043, 0x120405c433003d32, 0x23014630301db102, 0x26521302512240a, 0x9334000b733001db, 0x101016334001e830, 0x401db21300f63400, 0x156214015020400d, 0x334001db103019d2, 0x14019420400cd340, 0x16a214008c32401, 0x24214005d323028e, 0x341003b223043722, 0x100ff21404022120, 0x43214074e330000, 0x73140004324016d2, 0x430033330015a224], fw [0x2dc34300cd30207, 0x953120267343081e, 0x220044e102062761, 0x2a661303b93140, 0x79d2200084314015, 0x21307d521402a6a, 0x21084c3410178343, 0x5f573103ab34101, 0x4e3430089323060b, 0x33005bc312071321, 0x4097b33101db1000, 0x5f5102021832303d, 0xc34000a73240b952, 0x201ec33401e2334, 0x19230017130401, 0x3f304009b10003a5, 0x331035a341054721, 0x4044e10000ac3020, 0x3de202027321304e, 0xf331079433205e72, 0x1300a43040367341, 0x14e313042533100, 0x9b101041f324008c, 0x334044020403ef10, 0xc933003c21010, 0x3e431403ef10304b, 0x521304a1204007f2, 0x2003ae33401a4232], fw [0x41c2020, 0x8b23400122214009, 0xb10303efb02033f2, 0x120b833300627623, 0x89224082e21003, 0xc634103b6314015a, 0x2140067223002031, 0x3016d301043c2140, 0x1ee2320aa9204001, 0x2210048221204483, 0x1409781000022342, 0x40a342044e73203, 0xefb32014e31400a4, 0x321008c323087a32, 0x92a31409eb2040, 0x5d331006231308e, 0xa34102d222403ef6, 0x1301222020844310]]
def PTl5 : List ℕ := [fw [0x1d2310008800009, 0x9c2401494250001e, 0x315143e100023d20, 0x20add2500eb32100, 0xd6b2030a913500f6, 0x33520bbc64006303, 0x1201a820511d4330, 0x20102030c20500, 0x5b000041f3500213, 0x10208ad204061f31, 0x3005800001c23500, 0x6891000c623520e9, 0x6a040696b41020a1, 0x3000e73204d9350, 0xe102090a25010, 0xe731201872050f19, 0x2040182205017d21, 0x401ee1030b911010, 0x51e3501528250108, 0xc3400166215043d1, 0x3043b1040439102, 0x15c205002000001, 0xd910301c510301c4, 0x103078a24003dd10, 0xe000039d3301, 0x9350075e303163, 0x52030e1121501872, 0x300ed920400c7253], fw [0x81a7200b9632000, 0x3122000ce72100d0, 0x10100ce10100cd10, 0x300c371202ba1020, 0xc310200c2103003, 0x7305004721400283, 0x400283351083a250, 0xa0352145a20505, 0x810400ac1021471, 0x2510088b20007e31, 0x5009e10300743250, 0x1ab2501013740029, 0x3103009210101bc3, 0x20001e223076a250, 0x62335143b20503, 0xa824100881020c7b, 0x704005a323003230, 0x8121003fc1000, 0xcd0000053315149, 0x420400c3000002c3, 0x104be1010236350, 0x1d30000a700000, 0x3b3250478100003a, 0x31406ddb42005810, 0x3003230400ceb420, 0x2f3150d49103005, 0x210308a6b0300920, 0x29331030b204], fw [0xd7c302030c23000, 0x683200e6c10300ce, 0x723016f3350b0130, 0x5013a301017f3530, 0x682100496212043, 0xe720068d20409e32, 0x10013e2140966351, 0x2d1205030f3400a, 0x2f3510b79f011526, 0x35014b4204059410, 0x2050810002c32030, 0xf242050088a42039, 0xd314045423107153, 0x400d5a3410091221, 0x48c302103f35000, 0xe030306bc202043d, 0x23108f8a030e0710, 0x4139c25000fe3350, 0xd402500196250055, 0xf104015b000011b1, 0x1011a10214da350, 0xf03150052a1301, 0x13103027a21500fc, 0x1010dd810400c732, 0x504e57300c1e6420, 0xff73500371320055, 0x2a02164535000ab3, 0x1300a832403ef231], fw [0x3d2350040110403, 0xfc1040cb12400274, 0xb3401be31203f010, 0x30bed21000122510, 0xaae612030522001d, 0xf32502ba10115973, 0x5001cf32501cd324, 0x209250002a20206, 0x2d10401c73351140, 0x35001e73420c8f31, 0x10ff35201be3240, 0x80c3020100b4201b, 0x732301f8350081ab, 0x41033d2130193330, 0x5c810010d035001, 0xb1324003a340020e, 0x1a6332055274, 0x101c4101011ba210, 0x4db2320e15250011, 0x3a030013212069b3, 0x5001953140a57100, 0x4c4241072231000, 0xa76230213b431637, 0x601008333100fca4, 0x10214302083d3510, 0x1d96210185325011, 0xa713017f3250eeb2, 0x10001d3030377103], fw [0x4ee34109d23500a, 0x9d2200ab11000101, 0x35003fca0409f910, 0x42050bac2501, 0x3df10002ba000000, 0x22041124100003c2, 0x321199302021c312, 0x16042050e3e32003, 0x820300c7223026f, 0x351000f201005734, 0x9c922409ae3500, 0x22f31501bf212041, 0x8352068910405087, 0x3402467340293000, 0x3b320407d962001, 0x99312043b1010246, 0x1040d09250028f00, 0x72e2020bfb2200, 0x55251038b20515d, 0xd2051234100126c2, 0x5001e2303117b350, 0x66c10102740000b, 0x6c25015123040d72, 0x2500dfa30310d034, 0x658102000a2200, 0x21373102131010a1, 0x8350021110301842, 0x13082e302020e102], fw [0x127c74004dd35104, 0x8f20502d42120501, 0x104073610408ea35, 0x483204005b1000, 0x2e8325072f10106d, 0xb10002d5325017e3, 0x3055b32401bb214, 0xfb11030594b4002, 0xc83450666710092b, 0xb410706101072fa0, 0x40b3d2400ba83510, 0xc47210086a30504a, 0x35001d962302ec2, 0x51089c35012fe350, 0xc5721001d964105, 0xd3213143e10406e7, 0x1030706a04088771, 0x4005021200682510, 0x85d32302ba103023, 0x3330015b10000527, 0x2106db10211a8730, 0x28c32506f8a0102, 0xa135206d51040418, 0x20412563400d5233, 0x27a21413472100, 0x27a3240b7cb01028, 0xf10209dd320026c3, 0x2503de20503fb203], fw [0x5b4102011310003, 0xa432405b2104039d, 0x315039432407cc10, 0x203b010104010001, 0x27d250021c32011e, 0x5302008f24115723, 0x200b62010594101, 0x81320010c3300f, 0x7eb320592104055f, 0x72007993050a2331, 0x109e2040626b400, 0x3453010510215050, 0xb205016f25100d42, 0x1000c3100061b212, 0x3f0b42021831306, 0x8d21406682310377, 0x1010330301002072, 0xcb4100055f1030, 0x55e10300b520109a, 0x3420293b4107841, 0x400921000552102, 0x335325033333509, 0xec31002ec213034f, 0x3500734100011c25, 0x101f035005e12400, 0x7b2010377000044, 0x82300df92100777a, 0x1123a350109f351], fw [0x423330036435001, 0x1371010fa10004be, 0xb24051a101159335, 0x11234b300e701000, 0x7432310e5c203063, 0x2103062d103158f1, 0x4443400626103, 0x41d324041b32511, 0x8c252043e104043d, 0x1010a7f351043b10, 0x206f8b0404273120, 0x5f100005b101093, 0xc2500ee420104313, 0x4006013500aa6341, 0x42e350054d20208, 0x12103043da210706, 0x213081010402ee34, 0x106f32310f8d2500, 0x4011030bd761003f, 0xc102002434107f33, 0x5000e3240013e210, 0x3a83230d4973002, 0xfd22003cc31503a4, 0x31200d7330060225, 0x20101128b2020, 0x3bb3250fe832314e, 0x925010a610203b13, 0x35072110003a9324], fw [0x8dc104035f32308, 0xd81040bbd35008d3, 0x102088b10001bf25, 0x210c9310030d3240, 0x6a11010725350051, 0xa000069d104157b3, 0x3004be74304be103, 0x433320027835002, 0xb123106d43400508, 0x10a1b200f0810, 0x36e33000d43210, 0x50810104c0351150, 0x5b10093e20305010, 0x8ac1040d40212, 0x63db30061b20415, 0x2f250068910303f0, 0x72307367240b75b2, 0x1043e10002363021, 0x15b1020136204047, 0x733505fe20501852, 0x1307b4a0102f9330, 0x66c104066610206, 0x601040a1530500fe, 0x30103f4310026a35, 0x40c21403362050, 0x7cc730081a61001a, 0xf3500458325085f1, 0x40d1220503db213], fw [0x55f102072f10414, 0x6f21005e630404ab, 0x32104bc1000fc731, 0x3d630314133020, 0x1c021015c7250036, 0x6250055274300713, 0x306a32050552103, 0x5921010ab630209, 0x4410407061040813, 0x25004a0340048332, 0x115da303053c3510, 0x54b2510769313068, 0xd2050db035012047, 0x40055f000015b101, 0x4fd31506e710108, 0x5435001c47100177, 0x250051a10308ae35, 0x2032625006dd1030, 0x1fd22104ee345050, 0x8102013e31406d51, 0x308b11000774252, 0x50110308fb10404, 0xcf324157425103b5, 0x310009e61403e625, 0x43da3100926340, 0x4bd325028331006b, 0x310303a32050ce93, 0x20039b20411c6740], fw [0x813300a6cb400c, 0x17351028f720103f, 0x33014ae230127c10, 0x405a733500a7b100, 0x632b241172704005, 0xf10409cc10112e91, 0x5c73500058102, 0x7831040fd123002, 0x1374007811010721, 0xa040cb625005b410, 0x30b4d35009b41010, 0x70620405b2103054, 0xb2141672b400508a, 0x4205b535106d9220, 0x4b310045135008, 0x662410d453200996, 0x350050d1000edd20, 0x3059410303c73500, 0xc6304077a74002f, 0xa31310ce23100201, 0x412371010983104, 0x34f3030850b100d, 0xb63500f87220055b, 0x3250dc935004dd34, 0x1026922110ab2510, 0x31c321025a240161, 0xdb40054b33507f33, 0x400b7020104f5203], fw [0x10010400fc10202, 0x5350130635008ac, 0x7140c3eb01157421, 0x63d103017e3040, 0xd40315048b202063, 0x274105c221306321, 0x10caa250072f100, 0xe90350062d10200, 0x7f3500e3d35007d9, 0x1030069250024922, 0x626102159f6400, 0xeb4351060132500d, 0x10400ce10400cd1, 0x1031722315e1203, 0xc3103014120204, 0x34007692040ce1, 0x3400dd235007cc10, 0x4081071300962400, 0xac104070610000a, 0x7104004921206103, 0x500666b410b8a100, 0x3fc70200bc34100, 0x9e101166f3401288, 0x1000356312063d00, 0xcf925000921030, 0x9f910201ea220008, 0x810100393510ee32, 0x4004d733103bb251], fw [0x1d9a010ab110300, 0x5fb4101eb2230a9f, 0x104068833506a110, 0x3061435003fb2210, 0x15b1040850103069, 0xe103015910401d9a, 0x2112cf2400400221, 0x12dd303068131502, 0x7474000e12200385, 0x240000e7310a7a10, 0x4062421303fd3300, 0x2010001ee100014, 0x733000e235209c87, 0x3006a17200020b40, 0x364304081a10300, 0xbe25200d2351001f, 0x21000ba251064a32, 0x5089b35012322500, 0xd22006661030b4, 0x9250011b104011a1, 0x408121010118104, 0x810103011310202, 0x9b20407a820509b3, 0x610045735105ed22, 0x408031030adba020, 0x6343150d8f25006f, 0x20502ca3100fd62, 0x405bb2300175221], fw [0xb9a2040a7a10004, 0x772210ac21000258, 0x304054a250067c35, 0xa223030f5b3500, 0x1c4104067b340115, 0xb10006df33506f87, 0x4306f810306d9335, 0x6f510301e510005, 0x8b30101532310047, 0x330104330308a610, 0x4004c21209dc2140, 0x996340012835304b, 0x33300748b240af31, 0x406e71020656352, 0xa530411361000b, 0x25330022c30306c2, 0x32506db104131932, 0xd9f35003db2530, 0xadb104090f31306d, 0x5101034a2210a1c3, 0x500850720062da42, 0x748a31021a30305, 0xa25104aa2510706, 0x102063734009aa23, 0x20a7a1020ac21020, 0x31332006d6250017, 0xc104005f10115f93, 0x50020e1010377100], fw [0xb5861002423420b, 0x91a1210a67210300, 0x101092b103000ea0, 0x4001822004952200, 0xb8aa02149e340066, 0x674013ed25007313, 0x1202131040748743, 0x8301074810302, 0xe103035f23106a1, 0xa03063425006ae35, 0x2b30213dd2030, 0x20a10406db10105e, 0x5202068a340044c2, 0x4308ff1040737103, 0x8fb101073610303, 0x89341147b340044b, 0x23208f810405cf35, 0x7123350a9f1000, 0xb4820205ec350081, 0x2b40072f10308602, 0x500c620301ee104, 0x4ab33000dd35000, 0xdc35105122020184, 0x23205b832008e210, 0x30f063510a072410, 0x8dc10301e510108d, 0x810306ad22408d31, 0x10b44a0201d9104], fw [0x79d325109e20502, 0x93104028f104017f, 0x323017e313098310, 0x30d8a350090f2050, 0x5b53130b5a35000c, 0x121216a035005a72, 0x5100733050748100, 0x8ff20409c873400, 0x603120052a040274, 0x1030dba350077e33, 0x5043723204b12520, 0x5433406a174008e, 0x8204002e310142f2, 0x50009e1020961331, 0xdc4b10076931501, 0xca35216673500783, 0x10301ed232026e33, 0x78c35201ec2021, 0x53b2500de7310001, 0xc313005210207b41, 0x58a24309e6b40, 0xfa5240071522108, 0x6935009441030777, 0x10412c83500b1835, 0xaf310006762500, 0x94d7400529210002, 0x9210062c35007483, 0x2404e51000554210], fw [0x3cc35016342020a, 0x1a103085d20506ee, 0x314080f335007032, 0x100cd10010573020, 0x563203083c251063, 0xdb4001b033101591, 0x108ff70208c2351, 0x11b10003c331201, 0x1a10100433500182, 0x323081210209f910, 0x3011310108101020, 0xcbe3500b9a20501e, 0x935300be31201e73, 0x5209e610311f0205, 0x823205112220508, 0xff1000a7a73402cc, 0x104024610109c810, 0x401bc31200c13130, 0xe532100bf8104011, 0x81010b3461010a02, 0x4013533000b0210, 0x9b4103008810007, 0xd21040e0c35002ba, 0x1040936204086934, 0x19e3511643a020, 0x2a710401df32306e, 0x635100f121202b73, 0x120719320008e325], fw [0xce10000acb2104, 0x4d10003ddb41135c, 0x2500070310037910, 0x10569310018a2100, 0x28fb40031f25008d, 0x30000861345002b3, 0x300258203085e313, 0x5bb250038235002, 0x4673202b43010ab2, 0x25008e2b420a9334, 0x10a9210079c3500, 0xfc6400166323017, 0xc10000472100b44b, 0x3016130100d8350, 0xca310084631504, 0x210112d635000d0, 0x74002bab41067431, 0x83e3150a421040, 0x8633500b8d350073, 0x4601035b342000ea, 0x1090c204015b102, 0x15910209c822402, 0x222100bf8b30014f, 0x335012c303098420, 0x10193350013e3340, 0x1373010216220009, 0xe71209ba20506dbb, 0x3005f03510092730], fw [0x1ef210050863008, 0xfb723088b101062a, 0x24008ff10308fb10, 0x301597410c547420, 0x8d37100bea213069, 0x8230061f2300ac21, 0x100e7321011a100, 0x8ef35008e210102, 0xcc10106313300ab1, 0x10208dc10108d374, 0x303c510108d81020, 0x2ccb410c8831008d, 0x310308aa31302153, 0x500b7572400a7101, 0xcd910406db3300a, 0x6c720020a1011122, 0x204012530105b470, 0x3089932501c02510, 0xcc110304bc613136, 0x120400a7b4002c83, 0x5009d835001a9302, 0x88c335050b23201, 0xa62210c83321013f, 0x23008ac10309c810, 0x203372310052a210, 0x118741083c213135, 0x22030052a010ba92, 0x41107a3200af6332], fw [0x5c86210c7b1000d, 0xd03200b2532008e2, 0xa0113dd204028733, 0x5027f23103f61000, 0x27a3341677340077, 0xd30412c8340097c1, 0x402452230769212, 0x94d73007ec30300, 0xe61201743501571, 0x2500123220025931, 0x20fb164007f13500, 0x7e20203ca101003, 0x6332039135003202, 0x3044d10405ae202, 0x15092500734a010e, 0xbc3020013303043b, 0x103094d101022d21, 0x9acb2402292100, 0x1d73020225323017, 0xa350000b310092b1, 0x2092f35006e9204, 0xc3135008f632406, 0xb3b4115e61010402, 0x1020ae8103020a10, 0x2003820108e83151, 0x687340010f220005, 0x8713050d62303f01, 0x40f0b3030842310], fw [0x12af100001c21003, 0x1721300ea3520ac4, 0x34006f8b4300a031, 0x2050d10216431000, 0x5081030303231169, 0x9230095532009de3, 0x35000e10303b3323, 0x2c6323049c2300c, 0x757310a7f310094d, 0xa410b7c10003d631, 0x304e5103060a3301, 0x20d350003e3020b4, 0xc20509e710109e61, 0x1010e3200099351, 0x6f5703092ba0204, 0xbe10204bc1010bb1, 0x320047b351043d10, 0x2043910100312230, 0x9c11030052613007, 0x53520a1ab2408263, 0x301b335012c7250, 0x1602300ac435009, 0x2b71309ac7430da0, 0x10309ac103043724, 0x1020a741029a3240, 0xb0420302953010b7, 0xc10309a410208e27, 0x230b7510306ee304], fw [0x54f340038f32507, 0x322500faa31010b2, 0x2500a78353080d35, 0x100887100c541030, 0x9e6a2102162140be, 0xa204008721001a33, 0x30001b321062b100, 0x4ab32010c435013, 0x2c20501752200a59, 0x321095f3500e6f10, 0x103ed3020a832510, 0x7082500210302060, 0xa32007f9250043e7, 0x3101fc2040439732, 0x983100055e10407, 0xa7b3004c7350147d, 0x350044735316c320, 0x504443500aaf3020, 0x1d32040a421030bb, 0xc62000412020a183, 0x150a4135100a2302, 0xdc32105503310c, 0x54b4107542410715, 0x20203a0302136125, 0xff62200c683140, 0x58101031e302094, 0x410011003500ae8b, 0x1001d9a020040340], fw [0xcd9101007435309, 0xd83400c682050af6, 0x3350861221041732, 0x30016223000e1000, 0x643310cc1101034, 0x83040ae53150ae13, 0x45090635001b8340, 0x33c3010f2a2050a, 0xd83350a832140033, 0x3100ef11030af410, 0x4028421400132020, 0x19930103c430202a, 0xda030af622101181, 0x209ee3400af1351, 0x3fb2200adb10103, 0xe23500cb47400074, 0x333004c33206f510, 0xa7a7200c8e1030, 0xac210403b633405b, 0x4104046c21215413, 0x2005b21020ab1101, 0x51ab410c7510403, 0xa933402382240bf1, 0x6010234214004435, 0xd010200ce1020, 0xfd20307f9204036, 0x332000c310105941, 0x401c33200088712], fw [0xb8a103022c3120a, 0xdba4101f93020f95, 0x3500b7c74200ee34, 0x208d42120b7c1020, 0x3ab3500b59334030, 0x82050ac132006661, 0x405b21010844350, 0x65810300c735401, 0xe57030af41020129, 0x3150434223022835, 0x1073920200521000, 0x3612020bb0320046, 0x133508683210b263, 0x2302ba71300f9210, 0xfd7b30068961206, 0x3d10409dc35009d9, 0x35000a03530df322, 0x302c83400020b200, 0x4ce2100034223043, 0xe3230b4533005672, 0x20410220062b104, 0x718210092225000, 0x17350020a613065c, 0x22006261040a2434, 0x7216140d6a3200, 0x4313350170303043, 0xd1000d4e2130b013, 0x1501e03400cdf102], fw [0x17f3540d2920507, 0x4872005f535101ee, 0xa010ae0350017935, 0xcc1b400c972050, 0x2d035201052120f8, 0xb3230bef10301693, 0x53016835000f0350, 0x6db10302a131203, 0xbd10102f825103fd, 0x22002f3350021310, 0x302952130b791010, 0x660b100b2c3300c7, 0x32050b6f2030b273, 0x100bb333504e8325, 0x16721000a1335005, 0xb83300401b320211, 0x1000ae8b4006c235, 0x1873020b5c1021, 0x1bb2020b59101027, 0x461206a1104009d3, 0x41026921300b8201, 0x889350011d35115, 0xce100032722509cc, 0x6200246624078361, 0x4006122002773520, 0x49c323078371001c, 0x935006db7310b8a7, 0x4312a5b100c17310], fw [0xc75102108e10307, 0x6e10107283510595, 0x30502ad10109ae33, 0x44da0305b41010, 0x1f83510d81205033, 0x835001d96010bfc2, 0x14043da0309f6351, 0xd3e230124935003, 0x2d201074810208b3, 0x3040a34250006e21, 0x2074010201833300, 0xc3e10300ff251104, 0xeb31073610204903, 0x200735104055e101, 0xcd020506d225002, 0x74104072110102ea, 0x23101ab3510d4320, 0x509e420314ec2020, 0x6cf35000b132007a, 0x235003fca0309cd6, 0x1000db2131251620, 0x26c34106f320309, 0xff250030f350069d, 0xb100193314070110, 0x10592a10073d2500, 0x1913320246103055, 0x2101040c21008d81, 0xa1a740024f101], fw [0xa8f352066010102, 0xb935003fa32101ce, 0x350166734003ca62, 0x300c731307d21031, 0xfa10309f33500cd, 0xf103047233000d83, 0x300cd91030611250, 0x278351015120500, 0x13010606335004e, 0x340072f1020ac2a0, 0x103d735101a22130, 0x3ae3400cc110207b, 0xb10405f332502c33, 0x2502513520e1e231, 0x12ee31008ac61202, 0x4d3510a4e2300243, 0x33107a7102023e35, 0x206d83500b9c3500, 0x2033140da5240001, 0x131200cc30304263, 0x30022d313013f220, 0x887623011120514, 0x5210054735108d3, 0x6400118620000032, 0x10c8e10104016210, 0x723221059f3340dd, 0x4204024d21006e1b, 0x4110023030c76103], fw [0x31335400db33000, 0xd7331076e1000105, 0x2020adb10010fab0, 0x402392510a7e2230, 0xc26130696101008, 0x72121345220165d2, 0x5052b205008e223, 0xeb82241019b0402, 0x33350043e614043d, 0x63103bc30407f535, 0xf1d103074f3510, 0xb4b2301678350007, 0x73010c49341094d6, 0x2305092050390340, 0x7b63230f7eb0206, 0x62323106a3200ff4, 0xb040f7ea410f0810, 0x4069d1010f8d2400, 0x2fb35002fe2500b5, 0x972004d43200a2e3, 0x5004e22150041201, 0xab9b4011afa0401, 0xe3500cb125001f5, 0x3500bd76400c3235, 0x7bf35103f66130, 0x58c3500508a14004, 0x330001c212138d3, 0x5005d03120cd3315], fw [0xdd2315071c33500, 0x3122112bf20208e2, 0x104064db32038d33, 0x20c332500d122040, 0x3863540f1920508d, 0xc102073510012c63, 0x400c68312037c351, 0x13ba35013e435005, 0xe5250043e1030439, 0x10316222030d9f31, 0x5068964000563000, 0x8ac101149a22004a, 0xe2100f7e1010c642, 0x4009c17210424341, 0x4962310bf625006, 0x7221302d53510ed9, 0x20503fc101034134, 0x212da35008871021, 0x37d35002e83010b3, 0xc351108d214032b3, 0x2107d210101c5a31, 0x3f610206af33514, 0xc831503f0102167d, 0x205085f102007230, 0x30d5432508922400, 0x3ea3420c232400dc, 0xd3040ac032006a11, 0x2051a713069d102], fw [0x30313122735010, 0x4e1030b79f211288, 0x1030d5935003ec31, 0x4060b34200c21010, 0x72c21207ec32300a, 0x933004e510408343, 0x12060833101e9312, 0x81a640079725108, 0xff6040258323043e, 0x6300864203100035, 0x4be104010c3200, 0x55f601092f3030e5, 0x93400552b04032c2, 0x14039a2050e51351, 0xc34250028421002, 0x53314069d6200118, 0x721018933000a430, 0x2092b10407563450, 0x52421208b162407d, 0x96400c2732006d13, 0x51082d2030120251, 0x273500d0924003, 0x7631308ef303059e, 0x350022a204055525, 0x109001040af46130, 0x736721088b62102e, 0x325114e123008f91, 0x403f0100039d354], fw [0xaa34105292200a, 0xf461209e7104020c, 0x20209e610409e510, 0x40028350056b3030, 0x29310106f8102009, 0xb34105521040f7eb, 0x4009853410216212, 0x48335305d52510a, 0xc82200424301064d, 0x620144b350005c31, 0xf1db42038a2500, 0x88b62300df352000, 0x3201082632309302, 0x50005e34009ac102, 0xd9021007cc1010b, 0x7950104693310696, 0xa1309a41040cba73, 0x1095b31206642051, 0x4e7210594623161, 0xb2040c7ba020e723, 0x350ba12100be4350, 0x7ae32507ad32500, 0x4530205b271303eb, 0x205000eb03098010, 0x40650221097c1010, 0xe273030777b03065, 0x8100106921011721, 0x102035003ef324], fw [0x52a34105fd30509, 0xb31010aae10011df, 0x24008a61010eda31, 0x88710000a77101, 0x19834102753130e6, 0x13500b58624082e2, 0x3014222050021320, 0xa0435105632020f, 0x421010c873200f3d, 0x1010052a03084233, 0x5129225004fa3510, 0x2842120293b01009, 0xe70205b410000927, 0x2004ee3510213730, 0x91222301f534004, 0xdf33104de353059c, 0x3300777b4305a830, 0x40971100108d2050, 0xfd032014e53130a6, 0x210000ef3420abb3, 0x100c3e7030706a21, 0x78220020d3410d, 0xa4330081a101003b, 0x35000dc310000031, 0x69e70301ce3400, 0xedb31403e6251128, 0x8b0403d925000042, 0x104ac3140002201], fw [0x85074106bb3210d, 0x603510c7e32008a7, 0x30207b4a0408ff71, 0x212d634015252101, 0x653205088b624008, 0xa3500159a1006261, 0x9cd1010131350, 0xdd8740090010016, 0x42350011d35008f9, 0x1000947312002522, 0x10f893150e402310, 0x63210408a6a040d9, 0x2200159a200fdb2, 0x5077021406d4350, 0x2530508f810101, 0x1e20111721020d24, 0x250055b3540f9735, 0xdf33210a773040, 0xf5ab300af4712110, 0x13100e9b320045b3, 0x2074e2140b92623, 0xb92721043963005, 0x5fb200a6c1040c5b, 0x20201c6301090531, 0x2022a250053c3430, 0x382050f922050db, 0xc33102633300b756, 0x2300253510233340], fw [0x10313350d8335015, 0x85205104e1020b51, 0x25015fd640010d32, 0x7d33008d63300, 0x10222516aa35000b, 0x33110a192120a2b3, 0x500e622510b7c621, 0x948325128625001, 0x1a72012953201019, 0x7430a1a100101910, 0x307066130df92500, 0x6ad202008a210092, 0x93230df72500c323, 0x400c3e1000a17250, 0x74e210072f72315, 0x4620508507100b5c, 0x74208f8a040b5973, 0x11002340166f3500, 0xaf410107aa214066, 0xc1020666101027e3, 0x4007cca1205ad342, 0xe2925009cc72109, 0xf135006db6240097, 0x2050f3da31020b21, 0x307c535001d03030, 0x71a25100ce710090, 0x101004d31106902, 0x300d622500087225], fw [0x735103062db2100, 0x3b3300052b0209e7, 0x1000fd0330068235, 0x306813540bbc1020, 0x24f610005e350029, 0x734109d425107892, 0x2300e7223094a350, 0xe4b310094535100, 0xa7b42140735009c1, 0x72007fe6200b3d25, 0x7011040db43400, 0x6db73410e1340003, 0xe3120f4810006f81, 0x41074335064c314, 0x128305025734106, 0x453140edc33004b5, 0x31306413520b7a10, 0x40609310142f3300, 0xb7510210a61000b2, 0xd3520e732200d373, 0x20083335000da201, 0x130634012d432003, 0x863130c7510001a7, 0x350071c232104933, 0x50285330033a2130, 0x3692500e863310b5, 0xc104097c7120b591, 0x30b5810207c8610], fw [0x1124b0401e42230f, 0xba350052a2400245, 0x33104e574006f834, 0x30736100035d3500, 0x77a720004032308d, 0xd215096734001dd3, 0x509a93500843250, 0x103b35009fd35010, 0x393500a6a2500781, 0x103115070101a321, 0x126b204077a1040, 0x4d24110ef34507f, 0x725010ed335026c3, 0x5107487230bc0350, 0x78410006bb3520f, 0x5321000ae35200bf, 0x31200aa351018321, 0xbef1040ba63510, 0xa7720043e631139, 0x9350129971009673, 0x500f467131599204, 0x51835006f8b0315, 0xc11000043320043b, 0x10001aa20507bb62, 0x748104037c3501, 0xc333507401040f6, 0xd320135725107d27, 0x14000c2210abe351], fw [0x17cb400ffb25008, 0x31000da01000798, 0x2301585204088b63, 0x4166b31016c13401, 0x4b5210014f34101d, 0x9b420f0c350015bb, 0x42080310408a1323, 0x159b4203c560206, 0xd57200f31350098f, 0xa04130f2040b0535, 0xc8e1020fd12401, 0x43d20409c86210c5, 0x3350130020414952, 0x1002612030af2350, 0x239305116b3350c, 0x7510305f220307d9, 0x10202e8351075a22, 0x154620409a93401, 0x1721041559321007, 0xa303011ab410e433, 0x4000fc1000233215, 0x514202009272107, 0x193530b4473111a8, 0x1010f87230021230, 0x4117335007bb1010, 0x5c8601090c205039, 0x335006f730209092, 0x515e6b10031f240], fw [0xb5c10007d135106, 0xd571008da712030e, 0x2041091330003335, 0x13942030c332401, 0x26534001d9b40119, 0xe3300c2325001f93, 0x1212f22201066b40, 0x1bc31401b832300, 0x753120b482120804, 0x3300270313070d21, 0x302f63100c7c3500, 0xc04321079131007b, 0x2353051720207ac3, 0x53047c33007da305, 0xce720038735006, 0xf810016bd2040fc2, 0x3500154314150621, 0x783b3011de3151, 0x59920503ee352065, 0xe320038433002e92, 0x100bbb3131048330, 0xbf6240027410008, 0x107120cc1104141d, 0x2500102312008323, 0xf99350094d7200, 0xa6031207bb100054, 0x320215bd30304bd3, 0x5097d2141111250], fw [0xe10100e93510a, 0x4a215123e1000980, 0x6230e07b1004a335, 0x1037f210036d2040, 0xe3910008f910301e, 0x320088b7240d701, 0x20bbe1000740641, 0x1009340033834015, 0x924002603520257, 0x3510299340139410, 0x15443500ba92520, 0x7771000ba525100e, 0xa332008a31205d13, 0x50080b3120293100, 0xc3200c6425006, 0xe1610005d304125c, 0x743125c103034823, 0x8a61030b713230, 0xe61340024d350020, 0xab4202aa2210b032, 0x2011c23500fcb340, 0x6923040fd435003, 0x292040a31a021204, 0x100013c320008534, 0x2021735100993210, 0xcba6240adc3500ad, 0xa352156934008fb1, 0xad63510560251], fw [0xac10300a71020e, 0x32350005b1020b44, 0x1000ea2321017c10, 0x1094d710041b2311, 0x6235014e471000c, 0x2a04101835002ce3, 0x3104c031010a0205, 0x64834101c234000, 0x88104043433102c6, 0x3410dbd350128535, 0x116bd2050ac62050, 0xab82150c1f101089, 0x63530c11325095e3, 0x5003de2150453250, 0x966331005810416, 0x73350044e3500740, 0x1000052101038931, 0x9731309cc6130, 0x594b30000c32209d, 0xb25001c510115a32, 0x1124a3510458351, 0xab1a0308ac10003, 0xa521502d63400a66, 0x21507f0351085335, 0x20d9810401123400, 0x84625006e7100110, 0x9312044f34104932, 0x10128d34515f6204], fw [0x580352085620303, 0xb4351057e351096a, 0x3500d1735013b232, 0x506db73015e91000, 0xa1a104035e25000e, 0xa321002530108f81, 0x5c8a010955353, 0xca35002da33013, 0xb83500f7b6030154, 0x334081c203097930, 0x503223321172a020, 0xe701010937353033, 0x234100c2102020b3, 0x12020ab410b10341, 0x7cc100142d25003, 0x2734101001030a93, 0x35000fc10408ffb3, 0x211ad1000f3d1000, 0xb5ca03108f250052, 0x2312009e1000ae23, 0x50009210208a6100, 0x9cc10206f320500, 0x86303071e202069a, 0x3230187312009f20, 0x400cd10402353210, 0x6607310073312019, 0xa35209ac1040c2b3, 0x212d8320027a323], fw [0xb44614135c24016, 0x9825008f963201e5, 0x10400d933201d910, 0x2063c31200d53210, 0xc1fa130a9f10111a, 0x810001c510401c41, 0x20a627121412205, 0x12093500aab3200f, 0x1d10409c1b310642, 0x35209ce205093f22, 0x9e235403ea3130, 0x742130d283230d2, 0x632310393400e292, 0x40059c350127f210, 0x3d6315112d24002, 0xbe302164e2040af4, 0x6340052213000531, 0x60935102393210, 0x4ac3030a481000d2, 0x9203027c303132c2, 0x4114e350027c323, 0x712210017c1020a, 0x4810406f87420277, 0x31200a774100db22, 0x59310026f3311, 0xe13500454221106, 0x23400bd4a4106473, 0x300e783510e84350], fw [0x8c21203dda0204, 0x1b323150f20504c4, 0x312024f10400fcb2, 0x10a5c32301222140, 0x121213066a350029, 0x9321024610200f12, 0x130af47140437243, 0xb5a340047431315, 0xea350042b3020b79, 0xf030b91634047134, 0x1034c31216532041, 0x126303038632000c, 0x37100adba0404583, 0x10b8ab040d2a203, 0xb796230a3635201, 0x433310ef1100020d, 0x31201ba352013c35, 0x1c51000a342400, 0xd924100133130ea, 0xe10007bb61203b23, 0x400fb86020f42b40, 0xb5c6310b1834000, 0xc72140d7072307a0, 0x31200be231012134, 0xe62241118f3400, 0xb79e0103dc3030f2, 0xa2040f4210402fd2, 0x400f4010402d2303], fw [0xd491000d5e35006, 0x313500e553250efb, 0x2100b86250021310, 0x18324102943020, 0xe8c340005f103005, 0xb1040f1a35001993, 0x3020a7400500201, 0x1c8332108135006, 0x462050052104011e, 0x2310fb16300fa525, 0xb8a10402713211, 0x517a300d812040b5, 0xc74100c732402ad1, 0x30b5c74003e0210, 0xfd25002a71030d, 0x1e35015542050088, 0x713061e205045c33, 0xf7e702123ea410, 0xaa0352009c203002, 0x1030c212500aa02, 0x500b591040bd4623, 0xe39101000e10402, 0x20302116532014a0, 0x31003e4321027410, 0x10b441030d432040, 0x743230a7835403a, 0xd2300c943300e071, 0x10bbc6130100a02], fw [0x1c9340131d35007, 0x34a130c1e1040073, 0x214104b24101e433, 0x1006e232051c3240, 0x8a6731001221000f, 0xc10301c4b40005b7, 0x300d84a040510342, 0x21a223106835008, 0x8a312001621205d3, 0x3120ef23500ef035, 0x109b25007913510, 0xdc4b300be910000d, 0x10300ce10300cd1, 0x2004120500c2104, 0xbcb250153e21409, 0xb4b40032e30102d2, 0x332055eb4102be34, 0x2d03210bef1000, 0xbbc723126535000a, 0x7103015732003823, 0x250bfc2010bcc100, 0x9e104068520515, 0x8f1020c112210024, 0x3010bd71040f5625, 0xcd9b3007663530, 0x1c2150300103047, 0xa221055f74000e63, 0x2000881030bbc104], fw [0x71f303017c10300, 0xfb22502fc3310bd4, 0x72103c5104021f25, 0x1001b22003bd1041, 0x33f2511279330043, 0xe7300f8535003262, 0x3015b10311fc350, 0x167330049d34112, 0x2435105521000159, 0x103144273005c524, 0xa3e20313e73501, 0xba35001ae330010, 0xf33000d421507ef3, 0x52043ba01027c251, 0x1fe251166d20501, 0x4e330146b3400452, 0x350005521000b520, 0x51513250088e2500, 0x2582240666100024, 0xe312037710410d03, 0x300c1f100011b103, 0xc1e100011a10309, 0xe23230ba92020118, 0x1030e7a320044f30, 0x1008721515962050, 0xc53200736703116, 0xa24009f9b4000053, 0x40042c350007b205], fw [0xcb4104, 0x2a7a0102d225103, 0xbd10012be3400366, 0x20302c8232039735, 0x105425000c21000, 0x47134005ae34003f, 0xc103060d2400b79e, 0x3101662210bcca13, 0x6112400dea21506, 0x3931016a720500bb, 0x35006f5720140220, 0x505c8b4103dd1040, 0xe55221066063002a, 0xa2410e8625008d52, 0x500fcb35006a1100]]
def PTl6 : List ℕ := [fw [0x186220000cb5403, 0xc562000db104025b, 0xe410083a50022b31, 0x301e4f0302b9b300, 0x57105005610300d, 0x910300a561000224, 0x402eda210388101, 0x2d2300193e2102, 0xa91020163b310011, 0xa310162b210119a5, 0x2fba5003f56130, 0x9b35039a730034, 0x77500233320046b3, 0x4000be101002b241, 0x1daa040161b2100, 0x1f4040052104021e, 0x50100d21010162a4, 0x1aaa02002f2230, 0xbd1000065b50006, 0x46140356b5003356, 0x4000cf1040190321, 0x85f4200e735000, 0xa034003b86350064, 0xa310044720017e32, 0x10043b5100ba1010, 0x2bcb3202dd614006, 0xf7250002000005a3, 0x40278b1000cf100], fw [0x451a420287b5003, 0x52100044ea5000af, 0xf1400324040478a5, 0x527240151b250, 0x162210069102004, 0xb2050086324001db, 0x54001cb5403b7100, 0x13000000534600, 0x1bb3501b870400f1, 0x2200011000000f00, 0x2cf640003da300, 0x1f503000d00001c, 0x8b30000331601616, 0x4027eb310064105, 0xe1103000c00003, 0x8870402b41050240, 0x61203cc6040428e4, 0x6010100a61000, 0x164620033f640010, 0xe2040054a5200f53, 0x50000b0000013b35, 0xf4231047110002, 0x893530011b540133, 0xe030009000000fb5, 0x2005c10402612610, 0x2724000db51008, 0x170403f560400021, 0x40009715025ce42], fw [0x11743000f72300, 0x11103007910400c6, 0x604000f10300ee10, 0x50271f23000d7130, 0x20071500b6f24017, 0xfb0200ed104000d1, 0x304816030426a40, 0x86304000c74203, 0xc7b31001f000031a, 0xb50000c102024ce2, 0xa470503481000, 0xa5b3202bdb50001, 0x8a5100cab4000446, 0x1303571000072104, 0x133f030022b4203, 0xa21050065712001d, 0x1c000034426, 0xb624000b7230, 0x10d704018fb12001, 0xb000000b10300522, 0x502983410009752, 0x316231000910202, 0xb471202ba1040003, 0x2120384614004222, 0x3041f220006b1040, 0x18ca50022c721008, 0x62000e710100170, 0xd661000beb40], fw [0x84103025774001, 0x93f2001c7b20007b, 0x34000cfb21008832, 0x3036cb0300831010, 0x1d742001c741001, 0xe3600087603011b7, 0x40030b540077a51, 0x1d102001c10100, 0x1b7510116b5001b0, 0x620007f102001b10, 0x100ef60203373600, 0x3f5605007d103014, 0xba21021ef1200f27, 0x23008a1000018753, 0x18103002eb5402, 0x1ee3103cf10000f5, 0x1010359f03001775, 0x30495e40025ce020, 0x1bb7050017103029, 0x4e01001235300f21, 0x10060e030022000, 0x3f2a3000d621002, 0x4435001c7e120090, 0xa3101c6e42001375, 0x40116704005a2050, 0x2bb5400e5100001, 0x3104005b20501633, 0x310351100010db50], fw [0x27bb400115a0501, 0x8ca400476603009e, 0x620003db21017e36, 0x21ef4001c6f430, 0x90b50005a263008, 0x175000d2a50034a7, 0x30045a41002b742, 0x1ff0100b6f2300, 0x2b102009ea520021, 0x3160108104010610, 0x4002c34002ab3030, 0x83020293751003, 0x300003f2b4001d17, 0x500526250100104, 0x3da10001ff36101, 0xec61402cf1040022, 0x721025ca02008a10, 0x4002210101ab6100, 0x23301021ee40004, 0x3b41006b20502cf6, 0x100078303000db40, 0xef100044461004, 0x63603017d65001e1, 0x32101b7220004d22, 0x101a621502b02210, 0x1d7100034b5100a, 0xff130033b540326b, 0x50015ae02001f102], fw [0x862050045b5400, 0x2f32602bd3310098, 0x10200b1203032861, 0x40077b5103d71000, 0xa87150034714014, 0x3a500471a5000337, 0x41011b1020065a51, 0x11910401c8b4000, 0x341040193e410033, 0x101002d316020fa4, 0x10072b2100ba6140, 0x11510100a4712016, 0xd703003d000000b7, 0x2402b9b500405b40, 0x36a304031d32001, 0xc640300b8725025c, 0x71200c0221003210, 0x20030743018d6500, 0x30103027ba30002, 0xc34600901010017b, 0x2002a3710026a313, 0x9a42003250102, 0x806210090100005c, 0x610002e74203b5b3, 0x10096605015b6210, 0x7b226002e10203c, 0xbe10016a72000613, 0x20037d715010d105], fw [0x11f10000a810502, 0xf2a40011e10000a6, 0x10100a51040293b5, 0x102faa0200a41020, 0x462b500054b5400d, 0x7b51014161000782, 0x6300a860501c7f40, 0x39f613003d61403, 0xd610501c6e310271, 0x501003d71301c6f3, 0x200ca725001b6040, 0x3d10300a3101001, 0xc71301ca60503517, 0x5003e7703030c221, 0x17db15004500000, 0x3b753015af23000e, 0x240001ba21023775, 0x10087703003b1030, 0x31e1000275a50021, 0x8a02015fa4000440, 0x9e103002d212, 0x205320006040201, 0x641000278101000d, 0xb5002c9a5001eee2, 0x300be61300be7250, 0x3537050088204004, 0xab5401c360500e1f, 0x4300aa7200042204], fw [0x13710102b226100, 0x8b360000e3300064, 0xb310134a500063b5, 0x403b360400233320, 0x72a51005b100005, 0x7000004471002882, 0x2000e1f42004aa51, 0x447605004534100, 0x4a743002b72302d2, 0x3500396b30004574, 0x2006131200451020, 0x40324001fb41003, 0xf336003e3060065a, 0x3002f2105017c220, 0x94206005cb5300, 0x4732100ae101001e, 0x321015ae0302cf34, 0x100c6a0201f6a400, 0x53000006050401a, 0x63500052000035e1, 0x200441030043753, 0x7e212005210000, 0x912060057b320090, 0xa400043103018d61, 0x4636001bd3500, 0x4a101003d32102c, 0xf240013cb4102fba, 0x30023f7420253640], fw [0x2ba420237b1003, 0x24b21005b6140474, 0x2510077b54005f31, 0x2005b71201c16300, 0x2ba510075b54005, 0xb102006b100017d6, 0x1500577240057104, 0x2d6b50005610202, 0xfa5100503260195, 0x3200100b40045460, 0x50047302004f3060, 0x49630300ba105001, 0xfe41006500000551, 0x3005474300ca613, 0x2c96500412b3000, 0x5410300503610064, 0x4b326000c10, 0x10053103000c7400, 0x5210101a8604003, 0x3a210471240014ab, 0x40006000000caa21, 0xc971400b610301, 0x3c10502f27210047, 0x3260032a0202e3b3, 0x24971502d71000, 0xba41018e203000, 0x910000b3105001ca, 0x4103ea60500c4720], fw [0x405105049810000, 0x83b5300697540124, 0x320010e214047db4, 0x1038461300691040, 0x81b150068104049, 0x8204001172100ca1, 0x4005f316005e352, 0x446350000fa2000, 0x9e60300c91040065, 0x1030014221008b35, 0x2e1a2100646150, 0x14b1050039321003, 0xd7140193e200427b, 0x3000647140063741, 0x1c6f310443a4000, 0x1f10003cbf410075, 0x271f13006410, 0x4005a32600631010, 0xb93210237732002, 0x6205014a10500152, 0x4005030200c3104, 0x60103014910502, 0x7e60300e4a21001d, 0x100003062000e770, 0x400c110402203210, 0xbf10400be104005, 0xd75103ea6040079b, 0x51005c732005d101], fw [0x7c362027861501, 0x9432000687020044, 0xb50015a1020143a4, 0x36e22100797130, 0x12210002e2360007, 0x91030355f3102526, 0x15007774303d1303, 0x284b10002e10100, 0x7235100be7140077, 0x103007574303ef32, 0x10451a4000761010, 0x751030017b10021, 0xee41017820400727, 0x5200721020083000, 0x8ab32007174200, 0x55a0300d710200f5, 0x70400d6104030260, 0x20013a3000711020, 0xc9b4002f3b40003, 0xb61400e920301ee5, 0x52a210056100, 0xa1241006f10103, 0x27020134b400165, 0x23100ba71500d210, 0x2044d10001511040, 0x87b54041e605006, 0xb103014f10401d06, 0x510062326001d741], fw [0x53b02018d10100, 0x5b7140163101014f, 0xa40007e336008636, 0x3016210100503030, 0x32d1020096b1501e, 0xc6100090a5000877, 0x4103e8b400041203, 0x7f72000e710400, 0x8710101611010098, 0x610005ba52010065, 0xc973001fc3300, 0x8475203af712015, 0x33230084102024e1, 0x10092b540193f42, 0x14320008373200, 0x8310200751000106, 0x7040081754008210, 0x1007b341018c7020, 0x85e010081104009, 0xb54015fb30007f7, 0x54010d735007f104, 0x15c1040055a5300, 0x7d10200e1102006b, 0xa2103ab1030085f0, 0x10241f30025d6130, 0x52a51020fa31024, 0xb7100106714008a0, 0x116b310271e41], fw [0x65b5200b8a3001, 0x10323009536300a8, 0xb030090742036e20, 0x5012ba4000901020, 0x5572400df20500a, 0x5b350119a41006fa, 0x5100be61500a4b13, 0x368a5103d775001, 0x6036100f5104009e, 0x45b10000cab5, 0xa7321006ba530, 0x302b3000f210400b, 0x640203f2b50023c3, 0x60006874300a1b54, 0x1f6b3000bff2100, 0xee104016a1010064, 0x71500980000056b5, 0x1000530200883260, 0x2d760301b8b50000, 0x9a32009720501ec6, 0x5002b1a21009eb52, 0x2fba4000beb5000, 0x86326006b71400ee, 0x705001ff31000961, 0x2005272504271050, 0x6f620008a101011, 0xa72101641050311b, 0x200900000081315], fw [0x1f6650001f40100, 0x82a4100c9b3003d0, 0x102001db51005330, 0x2009a33601b02500, 0x993420280a41022, 0xcb30000720202c9a, 0x21016d100000cb30, 0x39ab50009e62300, 0x9e72100b65040038, 0x231009e101009872, 0xaa00004886030, 0x85f2003b5b40017, 0x1a4000a31000405b, 0x5001197210094325, 0x17710502e3b4002, 0x763300252b050079, 0x714009736300a800, 0x3372004313030, 0x2c5a31009132402d, 0x7704002630200cc2, 0x23001ca510098753, 0x656140002a3000, 0x9810300aeb52022f, 0x2120096754001ba3, 0x10171b4000961040, 0x1c0a2100aab2500f, 0x9102009274100717, 0x21009210100b1303], fw [0x11b1050119b5000, 0xa4313001fe430119, 0x10100ae1030293b4, 0x10060e0101161040, 0x11510503e0103006, 0x3740015af4200aa7, 0x5300aa10300b6000, 0x2086500079a5000, 0xbf501007db51039a, 0xa40008aa5100f420, 0x600a873400bab120, 0x43b50038720500a, 0x8104006f72401ab7, 0x10020061500d3404, 0x3ba5100a575201, 0x5fa51034bb40006d, 0x71301fe31202ec63, 0xa4734002ba520, 0x87712002250200a, 0x410400b9223007c3, 0x3100c8a400079a40, 0x17d104010d10400, 0x9ea400033b50026d, 0x330020fb41034710, 0x5006da1000c2a410, 0x726340082713042, 0xa5000a17420271e, 0x300a11020279b40], fw [0x92a310287b4002, 0xf6500271b04014b, 0x73503f6360009b22, 0x30057b2100d35030, 0xa830100be000041, 0x4203031d2210237b, 0x5102db3210462330, 0xb3724018d10400, 0xe140400b3104041d, 0x71200c9b15035110, 0x3018c10400c8b350, 0x7f71000ad30600c, 0x6b54002532102fca, 0x4001c7f4201c1102, 0x1522303e0b3000, 0xaa325013ca5200c4, 0xb5400e7a51043df3, 0x100c3b53007fb100, 0xc2b54027436000e, 0x62210282b40005a2, 0x23018a10400fa206, 0xba000027910002, 0x93713040ea5000ae, 0x71000a8313005360, 0x200efa0201c6e300, 0x317a300085b4100a, 0xe62100ae723012b7, 0x20019732100e3251], fw [0x90631011520500, 0xbf72300ddb530368, 0x350025d61200bf10, 0x300b932603413530, 0xc750009e72300b, 0xe103019861000d30, 0x8f614015af41, 0xefb02001861300, 0x9f2030119620014a, 0xa5100dab32047660, 0x500bd10501a53400, 0xa1a01007174004a, 0x275000f5a5100646, 0x40045b100115725, 0x2526120033a3001, 0x1020400ba625010e, 0x20600ba724028210, 0x14f72400ba1040, 0xca000023ea10013, 0xc732008aa2103571, 0x20085e410315e10, 0xb9210012210200, 0x2c203027e65000d2, 0xb530013b20030364, 0x10043b100098b510, 0x393200355e4100c, 0x4000009c23000b61, 0x1019310401a7750], fw [0x41e60401e4f4100, 0xd310100bea3001a8, 0x10100d27340315f1, 0xc931501a71020, 0xd2104048fa4000e, 0x7b5302f2a3002cae, 0x1000526050080741, 0x13c10200d3e1001, 0x4a72100e4b54029e, 0x221031762003e8b3, 0x69b2100ca6140, 0x8a6040092a4100c, 0xa713012bb4000ca1, 0x30151a410137104, 0x396b400069b5102, 0x77b5000c975300c8, 0x7540280a2100c774, 0x300c910300c81040, 0xda00000c710300c, 0x67430317b3000c9a, 0x3000c4a5100c6103, 0x403750016623000, 0xc234100c474200c4, 0x10200c37300133e0, 0x100c310100c27420, 0xc1614001db3100a, 0x1a32001cb4102b1a, 0x4100c110300e1503], fw [0x84b50025734001, 0xc6f4001433500043, 0xb21014ea41014b10, 0x1003e203007fb510, 0x285b40014a101001, 0xff41011562102714, 0x402386500076f30, 0xdb30023864100, 0x863140072a530237, 0x65000dc351032164, 0x100dd7320065b300, 0xd533200a1a4200d, 0x433600a736001eef, 0x1300caa3000a1a51, 0x24bb51019871002, 0xe732101151000060, 0x40000da72400c360, 0x2027ea030055a130, 0x19422000db10100d, 0xa10401b0104007e3, 0x300202221005b605, 0x163731025271500, 0x9eb4002786140162, 0x7210052601013771, 0xd6634001b7500, 0x1110100d673200d, 0x71040216314002bb, 0x42001f40302bcb41], fw [0x271e4300ee60501, 0x2bb500271f4100c1, 0x7140257b30006b60, 0x300b8b2102c96030, 0x1617240085f31002, 0xb10000c3a2101bb7, 0x4034bb500392221, 0x442221039a62402, 0x35b50037d1010152, 0x101019c20400e232, 0x60151101022e3130, 0x37b10300a6204019, 0x3f10013b22601c31, 0x102def3000e9a03, 0x371603021624001, 0x4f10300e77320311, 0xa02037d70503cfa0, 0x3016026000e71020, 0x3d2a050420720041, 0xf1020051321004aa, 0x41004aa32006b605, 0x13820402c964000, 0xba72500df326006b, 0x715014e10300d6a5, 0x100de3060022e430, 0xa8604027863200e, 0x47430308360037d1, 0xe41030419103], fw [0xf910400f774104, 0x1b30015f10100f7, 0x10101fbb50005660, 0x1016a70501d17040, 0x45b420317a5000d, 0x2732015c102015b1, 0x4004f3020113313, 0x63b3000ba71000, 0xbd643031171200be, 0x71503b510000f510, 0x300437100060e240, 0xa374200f032303c, 0xa34000f2103010cb, 0x51027ea5000ca714, 0x44a5102c723001, 0xd11050032e4301d0, 0x104015a10100ef10, 0x3004e220000bb410, 0x163705043736000e, 0xe7230164623004ab, 0x410068b12028da21, 0xee10300ed75301, 0x4f35000ed1030177, 0x7150128251017c32, 0x101e4a03037b1000, 0x240f0200a0360006, 0xfa31014d232015b1, 0x1c710400e6336], fw [0x227330010c10203, 0xa210000e5a520044, 0x614010a101026ca4, 0x103a570501406150, 0x177714008540103c, 0xc6030200b320082b, 0x520386b50008aa31, 0x80b5100b022102, 0xf2a50007b2200053, 0x605007e302039a10, 0x500d261202cf7210, 0x116000017d71400f, 0x4302010075300fd3, 0x620177a500100103, 0x43e101031131204, 0x66750028a33001e8, 0x35000b8b30016410, 0x4031eb5001631050, 0xc3a31016210401d, 0xa104043810201c67, 0x400079a300067321, 0x8fa5100f420401, 0x19b2500c76210161, 0x10400e1f21019c23, 0x100dba4101d91040, 0xe5a0200f4324012, 0xb730027b72100d77, 0x3200d6734010c000], fw [0x1f50400dbb0201, 0xf21040083a2100ef, 0x734048fa500068b5, 0x200efa5303c76320, 0x92a51017110101c, 0x67300079b5001ee1, 0x1021ef310111230, 0x10e205011975300, 0xdc23001f21000114, 0x3520271f43011b10, 0x40085e4301191030, 0x1103250116721000, 0x2103010e32501161, 0x1022c740041f620, 0x115104011f10200, 0x15201033d61201ec, 0x10303ff604001220, 0x1000cb2102d6b400, 0x127b35039a734025, 0x3240005cb3201e41, 0x4013cb510106b05, 0x122b0302fca5001, 0xe31040413e03026c, 0x75000db64300ee60, 0x4010334200d96320, 0x3ae30300efa0301a, 0x8a50003470400e57, 0x2401b6220010c712], fw [0x25f75001c7f1403, 0xc7b5000882130127, 0x7520027201009eb5, 0xa1a5201052120, 0x1227340325b03003, 0xb21000910301eef, 0x3012210401fb104, 0x24201012e61202, 0x7e65100fe20200e7, 0x3300396b5000f871, 0x300a660500f77120, 0x2d760402f2b40000, 0xfa500072b5200f56, 0x30035320015af02, 0x71b3000f7a3101, 0xf5750002250400bf, 0xf04027b610014ab5, 0x7030400436200, 0xa571001f6104006, 0x3750031a62402d43, 0x530471a400137b52, 0x1b7221003db4000, 0x60404001db1001cd, 0xa21009ea5000e9b5, 0x1011932500e76140, 0x11830301fa30300f, 0x5a03014171002613, 0x32011fa120121100], fw [0xa0341004d20301, 0x5a1000137723001f, 0x400001871303c710, 0x4013710300de2020, 0x402040044b40013, 0x4100013510301b02, 0x40024ce300132a52, 0x302a40016261004, 0x3e6100131a50012e, 0x340010a713014ea1, 0x18a10301400000, 0x22c340015a404026, 0x12210082b42010aa, 0x410090a21008b221, 0x32504005270400, 0x80b31004461201b0, 0x7240013103037675, 0x12d1030413e040, 0x476604001110500e, 0xfa12000f1050164a, 0x3001f7f0100f5614, 0xd105012c10304, 0x17703027e604012b, 0x74202e3650000c10, 0x5012b1020060e210, 0x151b4002c5b30014, 0xb1201fbb40010c1, 0x1e83300200102], fw [0xaea50003833000, 0x5d623010aa52006d, 0x61003ffa5000d2a3, 0x1014210100cfb310, 0x2fc100005b63403d, 0x7105047d1000085e, 0x300211a21007b321, 0x15a50201c7f1300, 0x9b253000f2500156, 0xb5201d461200e031, 0x2006b61401407240, 0x1cc20402fbb40011, 0x5b03002322101401, 0x404986050022104, 0xcb221029365000, 0x8540301157350111, 0x30401a9220005561, 0x400c835003687500, 0x14fb25013a221005, 0x3604002250300ee6, 0x300b6f030052634, 0x11f212005370200, 0x1f10403d130500da, 0xb210178205014eb5, 0x4013c10401c7e400, 0x5b70400c2a43011, 0xb7050139712001d1, 0x5001c10502f2620], fw [0x76e2000c171001, 0x252230162b2500dc, 0x260012630401a810, 0x401be32101253050, 0xa460503cc605006, 0xf634021e103014eb, 0x410152104023a303, 0x6d623032be4101, 0x61b250011b30009e, 0xb21006b624002536, 0xb6e2403003520, 0x34105003310501b, 0xb60401eef21014e7, 0x4201da204011e645, 0xeb313015a00000, 0x32104012273201c6, 0xe400068613003010, 0x500ba72003f31000, 0xdb221014b104042, 0x6a3000325030085e, 0x42002e10501b1724, 0x81b500085f4101, 0xe4f2400c02030092, 0xb410022e4002deb2, 0x3b310001471030, 0x209100006b70400a, 0xfe140145101002b1, 0x5015fb500205312], fw [0x3133001b810400, 0xd673001d17240085, 0xe210036321015b10, 0x3015f35002e36210, 0xc8b400161250023, 0x10100bff0300547, 0x50002c36301e4f04, 0x4351000171b5001, 0xe4f2300f1221031e, 0x71201d1604008fb2, 0x1018721203c73400, 0x159351003d10200c, 0xfb51013772400313, 0x40015a1030163000, 0x223a10016200003, 0x2ba31048a1020241, 0x74002ba60301b110, 0x4039ab4001022200, 0x332002e3250001, 0x1a5001b0103045ff, 0x1022210401b1720, 0x22e20048ca3001, 0x3071401567230155, 0x7320032e40012061, 0x3015610302536200, 0xa1b42014d332013, 0xa31033471502526, 0x400b8a40015b604], fw [0x1c7e30000020100, 0x81100016a1040076, 0xe320339a40014071, 0x501c810401c71030, 0x26c35000c4231016, 0x1325016f0000357b, 0x4001cca5000af404, 0x1ee721000f72102, 0xdef40039e6120463, 0x6040164624016472, 0x3018fb03011fa020, 0x2e3a30000ca40016, 0x4103004a10504031, 0x5011e30200e5a12, 0xd3e43016275301, 0x6310401663500145, 0xa410162103004510, 0x501c310502b97500, 0x1fb750016175301e, 0xef240022f2001611, 0x3034271200c4a41, 0x12363023510303, 0x516300142a51016f, 0xb520325721000b72, 0x50352b400155a510, 0x1e4724002d362013, 0x634015c721012f6, 0x120143340012e613], fw [0xde20301a710100, 0x85e3200c9612005d, 0x1020161203005c10, 0x5003f36201713500, 0x1d8101016f72302c, 0x96510075704014b7, 0x25016f103005b103, 0x1daa50013435003, 0x2a300057103000b, 0x721017332002cfb5, 0x20111231010d1000, 0x17036000c2b42025, 0xa3210156b1002f3b, 0x300033b400359500, 0xefa1300e1e4300, 0x17b3000afe13040e, 0x1040143b3000af40, 0xb640400551010, 0x8f63400a5614032, 0x3353035173000541, 0x502b4b500053100, 0x31f353005210301, 0xd110404037310098, 0x620004a61000f572, 0x101b1214028fa030, 0x114313044120300f, 0xb221016a72401cd1, 0x100c4b41014f340], fw [0x1a8b020120a4101, 0x811030420b300079, 0x3300162650007110, 0x5008c230010aa510, 0x5e35000ddb32000, 0x9315001f50001593, 0x6000a6631006f103, 0x178326000973000, 0x6d102012826000b6, 0x400006b102005cb5, 0x1021ef4301192500, 0x179220000430001f, 0x26130085e200030a, 0x50018fb510068101, 0x28410100a735001, 0xb1101024ea4101f2, 0xa5100d371003b5b5, 0x14fb3002531020, 0x651050045b5101a, 0x7a3204201050018b, 0x510063105001ff40, 0x51360008550400, 0xcfb41024e10300b6, 0xe23024eb41006734, 0x1db104018ab520, 0x43020116100004, 0x3351024010001da1, 0x1004a2100000302], fw [0x3db50008510400, 0x134300003030141, 0xb2100e140300e970, 0x4018f713018c7120, 0x68b02012ea41008, 0x3105007560300821, 0x5016f6140081101, 0x8010500a3b3101, 0x2260500d3e420085, 0x5020205212003d71, 0x500f321303da6040, 0x163721005e323000, 0xb6210463a50043b3, 0x300c97500371604, 0x1db410072b3201, 0xf7e4003123600271, 0xe040075605002210, 0x10220018a7200, 0xe3020187230018, 0x91030211a0301ee1, 0x4042a34004a2b50, 0x1b9251007910503, 0x68b31028d2210022, 0x4030077105016472, 0x4007610400751050, 0x149a41011330302a, 0x4320000622000d34, 0x301f5704000cb40], fw [0x2c5b210253a5104, 0x95f40027e10200af, 0xe430161703002922, 0x15ae4000283030, 0x19f61300f7b41024, 0xea5202b460402962, 0x210435b500050321, 0x2522000be62403, 0x2b50002e60401a7, 0x1b1b2500be72, 0x5710101c74010, 0xe1e4200d661400f, 0xe2520022f4001973, 0x46027810501b0b25, 0x6410000bd61302, 0xfdb400302b40002b, 0xb410032100020010, 0x5019862402751020, 0x19a1010106705008, 0xa103046610004262, 0x4000ba6350495b40, 0x1b1a3000b862401, 0xfb1030137a2101a5, 0x32001a7b3500b872, 0x1010232000e1e310, 0x29f330021ef42024, 0xce40004535100324, 0x301533030087105], fw [0x19aa21014f10000, 0xbb310092b310040, 0x2100127710010cb1, 0x200b650201aa6130, 0x287102010ab01025, 0xd604018aa4100373, 0x320376b40008d230, 0x10660501a531202, 0x8610201c750400aa, 0xb40002e605011721, 0x2028410401a81030, 0x1a77540035316008, 0x5f4000b6e43025ce, 0x301a7104024cf14, 0xb6100048ca5000, 0x32f40009610101c2, 0xb510068b4301bcb5, 0x403a2b40019aa300, 0x85f30025bf3000a, 0x6604009210500353, 0x30036c7040032101, 0x63720008924001, 0x30a5100ca6240090, 0x10500b933000af50, 0x102b226000ca7200, 0x3f5100036cb50015, 0x56100355f10008f1, 0x30419b300143100], fw [0x19aa5101cd00000, 0x48330003e326009c, 0x2400068a0201b810, 0x2003a30200993400, 0x2fab02047164002d, 0xee21011a60400a61, 0x301b1325000fa10, 0x3d21000a510302, 0x7bb5002b93500090, 0x23003df22000a410, 0x10133e42012ba210, 0x227400211101000, 0x2702000e23104436, 0x3009536000bdb02, 0x1024001ae33601, 0x62a5000d3e300063, 0xa4000a3105020123, 0x101cdb25019a7040, 0xa1105006d720006, 0x471203d834003c71, 0x3a30303f2b30, 0x1b1753027770301, 0x3772001b110301a7, 0x33501c8b5202cbe0, 0x200d3400011f2520, 0x33fa2101b0751000, 0x73300083a3002d36, 0x120071b210038302], fw [0x24c71400b650301, 0xc810301c7102048c, 0x2500049302013123, 0x3274000483020, 0x26d23100c6704019, 0xf7130451603019b6, 0x3001bd33602e3a40, 0xd3e320359e4201, 0xdbb250120b42021f, 0x10400e1e3001ba33, 0x1031eb3101ee4020, 0x2a2101c7e10024, 0xcf130116604031a3, 0x40001fb21013f220, 0x155714017c32001, 0xc3104036c30302bd, 0x10000af1010405b3, 0x2c925000eea210, 0x14062001d671001a, 0x7100041310000ae1, 0x501c271300e1400, 0x82b130131a4002, 0x1a10401c11010198, 0x7240034b5001bc74, 0x2004031400a1b320, 0x84a30015ba5001a, 0xaa5001dba3102857, 0x5000af50300e5614], fw [0xbd10101aa71302, 0x7560402b41000368, 0xa5002def42028574, 0x329640005a2030, 0x314342023110300b, 0x136002baa4001ada, 0x4301ee5010403100, 0xe1e320130b0104, 0x26b4001006210326, 0x340023010400ba10, 0x3016936000943230, 0xb81020336b4101f, 0x7e21020325103cbf, 0x1003ea10001f7404, 0x31a740018cb5001, 0xdb70300e9b4101d0, 0x75301d110301db00, 0x1d0103004e3260, 0xb610200d2b5001a, 0xd721008632300ef6, 0x1401cd754004c304, 0x325b5201cd10401, 0x31b40010e30503a1, 0xb310347100019871, 0x503c6b5002563300, 0x4722100d3504014, 0x761001c872301cb3, 0x6000604010132242], fw [0x2b9104010d63400, 0x6b10101f7b430097, 0x3230011b5000c660, 0x500c2b32015ae420, 0x28c61000cf105011, 0x961000d350201c06, 0x500643010223630, 0x1f3b15013340201, 0x66120314332000b, 0x6100420a3001f740, 0x102f3740031aa300, 0xc9101001861400e, 0x1e21003b71401f2b, 0x5103267400098b41, 0x14ea51049860402, 0xb110401db75301a8, 0xb520098b320063b4, 0x1db10300b37040, 0x18ab4000c210501d, 0xa10300b810000192, 0x21005230200c1105, 0x5660301f7e0101, 0xe410000be1020156, 0x62001556300077a4, 0x1017a34000e15040, 0xa810001d9103044, 0x7205047e10102472, 0x210282a5101ab732], fw [0x11f61301e933601, 0xd1a530138305011e, 0x615027873500e150, 0x2045b604008b3210, 0x44b3001b0a40044, 0x324001ee10302b33, 0x62016722001c6f20, 0xdd10500bea4000, 0x17b40022321001af, 0x36002e73500326a3, 0x177b4000db1050, 0x2b036100da10301f, 0x700000d91050133e, 0x4304743210073326, 0x1ed360021a61301, 0xdf32400aab300137, 0xa30016b3200076f2, 0x11b2100c31000, 0xc6603009530300d, 0x71050133e4000d61, 0x501f300001c2712, 0x6d315002423000, 0x1da5101fbb250085, 0x402006f10003b3a5, 0x15ae0100d31040, 0x21110202ab32301d, 0xd336045420500d21, 0x500482300171303], fw [0x2b7100137b3000, 0x882030498a040053, 0xb3201daa43045124, 0x1fb751037bb400, 0x1fb1010223a32022, 0x525102b622001226, 0x1201cc6040278715, 0xddb5101cc10003, 0xda60500e710501d4, 0x714009530401d9b2, 0x100a873201f77320, 0x2f334001f7102035, 0x9f4002c910401fa3, 0x600272a510420b40, 0xe5101022310100, 0x8210001d76040085, 0xf2100e410501d661, 0x40257a5001f37530, 0x2577200087604025, 0x310101f310300caa, 0x4000c2b510250103, 0xda710000270400, 0xe110400bf10001f2, 0x612024e102010134, 0x28d23104786040, 0x100a4002c5105008, 0xb41030d70302012, 0x4024c10300bfe21], fw [0x282b500413f0402, 0x44b4000f91050065, 0xb3200f8105040562, 0x4031aa40022cb500, 0xf710500e1f41025, 0xbf0100a23210462b, 0x40008f3250371a50, 0x18b100438a2000, 0x6973200e1f3101da, 0x6040435704000210, 0x20201326001e3500, 0x176230017b2101d, 0xa10000f5105045fe, 0x4000123030290320, 0x6571400b372102, 0xd6101018aa40015f, 0xb4304a233000ef10, 0x102baa5001c7f200, 0xf6130087605012, 0xd61401c2a400056b, 0x2101973600002100, 0x10c75002c236101, 0x2c61400ec101003a, 0x20602867320090b4, 0x8933402007340, 0x279b500200104022, 0xb22300ae72400e91, 0x500e81020228261], fw [0xc104021536000, 0x22f41010d10300ca, 0x7150052204014960, 0x4021236000b36040, 0x21f6040266206013, 0x7b200351b510326a, 0x40010a1050109105, 0x30fb500223b3500, 0x76b100133100008d, 0x330001b100000b10, 0x200da10102791010, 0x5ba0501d7620010, 0x6101000910500d3b, 0x4000e4b300222b51, 0xc3732014361303, 0x7d60500cc20300a1, 0xb41006733003ac36, 0x9c33400bf7210, 0x3cf73200f7b3100b, 0x130402e310400af4, 0x3047e604015f712, 0x272101017c33000, 0x77720002c3600089, 0x3400052a0500cfb3, 0x200c235104446300, 0x2013020241f41017, 0xc33102a122002de1, 0x4034425000efb53], fw [0x1c104015935000, 0x9c3400282101001b, 0x105016524000e110, 0x6ba0500cc3040, 0x257a2101f5b50015, 0x2631001c61000a51, 0x103b53400235b51, 0x3362100e1b4001, 0x4f623011b1030018, 0x10500431010057b3, 0x1019434100026050, 0x495f100149b4102e, 0xc610011610302801, 0x3021a1030072101, 0x5b204010ab4101, 0x335040231b540017, 0x105007db21036d60, 0x3022300000131050, 0x133e230278610001, 0x110400c9a40000f1, 0x201c8a4001d9101, 0x1fba4101bd33001, 0x4b631022cb5400b6, 0x403000d10103c6b3, 0x2fc75002117540, 0x143b4003c7740007, 0xf732027e10402111, 0x401a76130229b05], fw [0x1271030068a1202, 0x2c742025d1000011, 0xb10002b620002521, 0x3012210102297530, 0x2b22500229103024, 0x1b24006b20401952, 0x12024e100011eb43, 0x35310002fc10400, 0xedb30005262401ee, 0xf0400be710023eb2, 0x5002210200372040, 0x3b61302d6a52022, 0x7360022375401f56, 0x402231040178223, 0x2fb10200eea4102, 0xcfb4001b62300060, 0x703022271300c7a4, 0x241501023bb540, 0x2221030022e13022, 0x43500083b500022f, 0x30450360014fb40, 0x2bab520032f4200, 0xbe612002333000bf, 0x40401c8a5003bb36, 0x11f10101943400, 0x32f41028610500c, 0x4a31021f103039a3, 0x50011e101001d104], fw [0x31d220023b10202, 0x1ef02030f10400d5, 0x2300034101001131, 0x331040100a210, 0x13410100ef202013, 0x31040017b5001321, 0x5010ca500131105, 0x24cf2001caa0501, 0x8fb130130105017d, 0x720015cb21012f10, 0x50030104012e1050, 0x46d3030163635004, 0xf202012d10100f03, 0x6301335030235714, 0x32e2300d9a4101, 0x64b400032f03024c, 0x5040117220001ff2, 0x143a30012c1010, 0x1a721000ba31200d, 0x2604001230102317, 0x420115605012b105, 0x252605002b72102, 0x3e000004736100d3, 0x40201cf360013820, 0x301c3a050100a500, 0xe77310119a3002b, 0x9714002b10402233, 0x350285b500230103], fw [0x1c34103c6b4001, 0x4110302c9240001b, 0xb500248101024132, 0x401dd26000bc3500, 0x3d1010315610014, 0x970401a925201bd2, 0x120140103005f362, 0x1772100d610101, 0x6d614031ab3000f0, 0x3040082a52025300, 0x3b10500503010, 0x1b73410080a51002, 0xba210245320025fb, 0x1500d1326005c101, 0x583500055a0200, 0x83a31024174302a6, 0x104014fa30024110, 0x3024010300be2120, 0x12351023e753031, 0x9a03023e10300437, 0x51021632000e1402, 0x257b25030fb4000, 0x1360402c5725008f, 0x100013910502fd10, 0x253b54011eb120, 0xcfb0102b9a4201f, 0x535001371050250b, 0x54023b74200b2321], fw [0x3abb30002b34201, 0xfba4002411000069, 0x63402c5724006c26, 0x4a104014e1050, 0x25775300c9b50008, 0x3b40025710301143, 0x62025c5000045104, 0x1a763200d710100, 0x32600326b300230, 0xa1300bea50025374, 0x301b42130130b520, 0x24d3230253103025, 0x742012eb5000afe, 0x3014b103002b621, 0x45620026cb2502, 0xc5a5101bca510376, 0xb250304320024e10, 0x4001ff2103881000, 0x43105036c703014, 0x91020257b40024c1, 0x200693510147105, 0x2dee4000f320300, 0x4e22101fbb300145, 0x105028535001da72, 0x40144105025f0000, 0xe710000be610027, 0x2b50014310100703, 0x100db1000142103], fw [0x26c103022433000, 0x4d301026133600ec, 0x10000f5102005b10, 0x10060100010b3200, 0x2bb310057102018, 0x962400b433002133, 0x30007f3510045a40, 0x285340012825001, 0x2c102019a6040133, 0x40002e3724007230, 0x10359f3200756230, 0x1fe01005410401f, 0x2604019e2210277b, 0x510299604007c352, 0x782030275b5304, 0x5533000b8b310098, 0xa52011b712018162, 0x4015510502373100, 0x1e4e030235712025, 0x732503f370501157, 0x310034a500273231, 0xcaa5001f7f2102, 0x5f753011e31200f5, 0x1000152103026126, 0x25f103023e6100, 0x5761500a4100014, 0x5b520060f23014f1, 0x20144b500067223], fw [0x6d105027e25001, 0xd975002612040160, 0x22001a63300109b4, 0x1526040287b540, 0x275734027510400c, 0x2101025bf200045a, 0x310271e02019b631, 0x2a6a02019a63403, 0x3130300fc33600ae, 0xa210198634027635, 0x11fa5200691050, 0x52010171703012, 0xba30033570301631, 0x300181010117312, 0x130352012e35002, 0x7036103391030154, 0x26001c2b50001871, 0x6410100631040, 0x2c91030198720014, 0xb60402f265002a36, 0x1001f42050154361, 0xf8100007f63400, 0xf4334008c3210101, 0x220015c105015b10, 0x50060e3101eee040, 0x53703005c103027, 0x36001eee20026c7, 0x5302c5104045fe01], fw [0x50363002d26001, 0x4072501c6e41015a, 0xb4002b5a5100af50, 0x37bb5000aff030, 0x2de103031e350004, 0xd32300527050098b, 0x5201f2a50031ab40, 0x146340011133400, 0xe7714003da50004b, 0x363022822100b650, 0x3cfb53027f1030, 0x104221016d10100d, 0x97100022f0100721, 0x7910100e4720, 0x3ea73202b160300, 0xc3604030f750027e, 0x753007710401fb35, 0x95323027e1030, 0x1ff300077610004, 0x5342028822100721, 0x503d6b510273336, 0x104302002126001, 0xa100008b21003e8, 0xb50007110400e775, 0x1f750301421020, 0x16a1030101324027, 0xc10403d433001411, 0x101aa60303d6b21], fw [0x1053200134a4003, 0x1e75002432210180, 0x103028c335017f10, 0x1021d60400ba6150, 0x1c430302a8b05027, 0xe20302a6b150326b, 0x40033e1000292360, 0x81714002b64101, 0x4b60500dba04028f, 0x104018d710021fa0, 0x2008a102005a3640, 0x14f7210032f0201c, 0xd60502b475001334, 0x30240e0400e9b31, 0x147714001310000, 0xf97100043b3001cd, 0x703021fa50008710, 0x4000910100373300, 0x287743018ab3000d, 0x3e20028710300841, 0x5028a3500002b30, 0x5410202f225001, 0x32a4200831030286, 0x1040131a3000f575, 0x8110500801040, 0x11532302dee30017, 0x2101007f10502d3a, 0x5002821030218712], fw [0x23060400a470400, 0x9810501da621016a, 0x704007235203dd70, 0x300961050209a120, 0x777100060e20036, 0xda40031e73101ee4, 0x102a0360029f360, 0x13210001d762100, 0x1f4020022400000b, 0xa31014d330013010, 0x33eb40015a5000, 0x37f33002b5a30012, 0x7101009010401c36, 0x350355e10012fa40, 0x359103016370400, 0x8f10500096130155, 0x73400be614048f25, 0x137b5000d3f300, 0x299104004e320007, 0x2a41033aa51015cb, 0x4002acb54006b705, 0x1c063101db10101, 0x2eb42012a3260066, 0x36300e1e20015272, 0x5015260502971030, 0x26cb4000a8624032, 0x4610030b22000cfa, 0x5103591000181102], fw [0xa5105002250100, 0xa41030119a200164, 0x725014031200b6f2, 0x100e4b5001421000, 0x2ac742000f61002b, 0xdb5302bd70400a17, 0x2104266400144b02, 0x36810400a310401, 0x9b1030032400019a, 0x103001f5020060f0, 0x301407300249b100, 0x19810301eee24019, 0x230301f750101a77, 0x300240f320282a43, 0x1d9b4000d3e4000, 0xbfe0402a875302b9, 0xb1502a8103001ba3, 0x9420300b12040, 0xe1f300076f1002f, 0xc10202a67530133f, 0x40021032300af702, 0x2a6103007836402, 0x6cb2102bc71000af, 0xf12000b10101c650, 0x1f362400ac2030, 0x7710101cd62100b, 0x36140136336022cb, 0x2102b5b540022401], fw [0xb6e13002b72003, 0xdb50000b6250032, 0x50200b8b4000d7b3, 0x200f961401a71030, 0x2b975300aa723006, 0x226003bd30301c65, 0x402b910302b7103, 0x2b233603ad62000, 0x80b1002b1a4000a8, 0x714005f260015fb0, 0x200a573204476030, 0x3da4000a471402c, 0x8b5402b574303aa7, 0x302b5103030f103, 0xc661300e1e4000, 0xae10200092120219, 0xa5202fbb300218a5, 0x16a72100bb2030, 0xd035100c3621030, 0xd10102b110200afe, 0x2300aa10500cb321, 0x164b50037110100, 0xeda5002b222101a0, 0x105011ab4300bf61, 0x3019f10500a81030, 0x863640145100001, 0xc710002e70400324, 0x200a61050413500], fw [0x2cf62001d0b4002, 0x1160302b7e020222, 0x75000e7604037d60, 0x402c510302776030, 0xbfe34031a710001, 0x1a3002d6b5400dc3, 0x2100337100081604, 0x97364021aa5102, 0x7973000d13600420, 0xa4002e2321000961, 0x400d3f4101b81000, 0x386104024150400b, 0xa102015832104546, 0x302751000081350, 0x33ca50021da5001, 0xb110201703400092, 0x34102c136000b934, 0x2bf10102c23600, 0x2bd7310084b2002c, 0x572100cc204013ca, 0x510060f41011e102, 0x27e703039a75001, 0xad105015510101ac, 0x105044d604006910, 0x1ab10501aa1050, 0x16f724001d610015, 0x13250359e03025cf, 0x1202cbf0200dd101], fw [0x9710016633601, 0x3eb3201db1000304, 0x24000d3e12013010, 0x202f3b50012e1000, 0x79b400223632007, 0xe26203bf36001c65, 0x1006d6500022f13, 0x9930300ca10101, 0x56a5101406100230, 0xa5001c31030022e0, 0x10065a5000c81050, 0x241e2102dfb1501a, 0x76100412b500076f, 0x3200a134202c9752, 0xc610401c210500, 0x30100018db3201c0, 0x103020f720001ba5, 0xc933000c41040, 0x1bc105027b620035, 0x9f4301bb101036da, 0x500045a3000c3103, 0xaab5002cb50000, 0x1fe3204627300156, 0x10100c1101000ca5, 0x12822101992300, 0x9e32102c874200b, 0xf10201b810501c2b, 0x4000a162102de504], fw [0x1d6105008064001, 0xdb6030022e4201d4, 0x1050060403002272, 0x32f23015cb300, 0x14ab430171b03000, 0x336200dd10301066, 0x402c56200149b31, 0x26040466b5000, 0x32e0200082010359, 0xe400368b40000c10, 0xda102024ce140, 0x427b500035212008, 0x5f3202d674301eee, 0x14012422102d6103, 0x1d11020294e0400, 0x33b30021a61400ee, 0xb5100d710300d610, 0x301cd10201cc1050, 0x4e2400162b30025, 0xb5030167326033f6, 0x2101ca1030015214, 0x165302029a20301, 0xb161400f560403a5, 0x10000d2103000ba5, 0x1008425001c61040, 0x3fb61003b5740005, 0x5102032672000e96, 0x2300edb500280603], fw [0x3b5103013b20600, 0x566020142a05003d, 0x61500bd102028a23, 0x1025121300bd6120, 0x3d2a0400e0220016, 0x321006050303b31, 0x102c322002b4350, 0xb3303048ca4000, 0x3e220012b33000bb, 0x3230209a020347b5, 0x100b41019f7140, 0xe710300beb10000, 0xf650006f102033f1, 0x2001da31006d101, 0x1f750402c332000, 0xe97030060f0402b9, 0xb4001db1020352a5, 0x10065a4000777130, 0x1da10502aa20502f, 0x3b54016d1020241f, 0x10033a1010339102, 0x60500005260302, 0xdf753023570401d9, 0x105019872502df10, 0x30022e210359f410, 0x2de10201d8105005, 0xa3130241e4001d71, 0x50162b500209615], fw [0x18db5100a8b0100, 0xf910302576210388, 0x605007650102a734, 0x35d3410342a500, 0x335a4002f374101b, 0x3323018010200b8b, 0x500023201011b624, 0xeb230001835102, 0x22b40017f100006b, 0x602011561400bda0, 0x4006d61200cc3240, 0xe9603009520300a, 0x3210134b3000beb, 0x3000ef732015cb31, 0x217220019036000, 0x1436200b42120180, 0x10001a7612000b72, 0x17c32301e51050, 0x17d315044e10000e, 0xd105013c704031e7, 0x400892300083a40, 0x4a710004e33002, 0xe8103019ba5000c2, 0x3420145a0400a575, 0x1000fb1000ec1050, 0x24150002fcb35023, 0xe61403d7b50028c7, 0x20017a32601a5362], fw [0xaff4300bea1000, 0xe0352033fa40012d, 0x102010610502c9a4, 0x45741025b5010, 0x84a20000220100d, 0xe363035d32101ada, 0x40000c34001aba41, 0x2fc751016623102, 0x2960401b87130100, 0x105013c10101c434, 0xa164102d3b500, 0x15f10201f710400d, 0xc35201d0b3000db1, 0x202cf6500223610, 0x23e61500d910101, 0x93f31035210103a2, 0xa5101f5105008770, 0x4025365001663300, 0xdf2130155a1402f, 0xa10401f740000d35, 0x24c40400dc250, 0x2d313014e61302, 0xef336016a7150052, 0x2010299a2100d3f4, 0x403b50027ba400, 0x10ab0200cab30004, 0xd30300656120241e, 0x200240e1400eb212], fw [0x1b602019b10001, 0x5a70301496030177, 0xb320454a05025d60, 0x500ef63200eb3530, 0x308346030f752025, 0x5240006b201011b1, 0x1020f6200119105, 0x6d212014b62100, 0xf332301161020115, 0x10302cfb30025ce4, 0x30171b43025be420, 0x3132300b6f4302c, 0xfb50012f61301872, 0x200044a100060f31, 0x55625011a30303, 0x71203019c3020003, 0x2200060e430438b2, 0x1d34101391000, 0xa5b5100e150000c, 0x5221010f10401983, 0x1200e1f400309360, 0x7c23000e335200, 0x8f10201cd604024c, 0xe13005b615031062, 0x4a235000341000, 0x10c101024cf10019, 0xa100008540003d21, 0x50447a0502a7221], fw [0x12b104024c61300, 0x2ba41040ea40024c, 0x71000d5221027f62, 0x1006f62500d42620, 0x2b5b3001c6401006, 0xd6140200100001fe, 0x420384a100135604, 0x2a722001fc35001, 0x22103007961200f7, 0x3410241f20017a22, 0x10076f1201f93400, 0x3b71301ad102007, 0x2b3101d972401a63, 0x130076e31027c613, 0x294e14000730201, 0xaa10000bff140063, 0xa5001ee100012432, 0x1010aa1201d67340, 0x2def20011972302d, 0x3a40014510200806, 0x1000dc2200443640, 0x2b5a41012c62401, 0x441000424a200133, 0xf41020071400f032, 0x40068302000fb500, 0x24061403a1620020, 0x910100da61003253, 0x3003f3310284310], fw [0x373b51013910101, 0x49703004720302fa, 0x6350097203016f61, 0x30193b21021d1050, 0x1426240339b54004, 0x41010141614041b3, 0x6001c6100009d203, 0x63100013510101, 0xf7f3001fc323013c, 0x1000134105021a10, 0x5008830302191050, 0x18cb32009e703013, 0x1104020fb420412b, 0x4000463620009632, 0x7275101ad10003, 0x26102012f104012e, 0x10401ab10101a761, 0x400a6a0402f36230, 0x133e1300aea3000f, 0xf35200d3f3201b0b, 0x50015e22001e8323, 0x45164000fd36301, 0xb070302b1a500000, 0x20600af402033ab5, 0x2d523100efb420, 0xa236002cfa5002b, 0xda32008770503f31, 0x50342b4001e8340], fw [0x14310500bf40302, 0x2c1050373620010a, 0xb32036e2060462b3, 0x304220031aa500, 0x54100013c734024, 0x1720008071001411, 0x201f5731028f625, 0x71a30022910002, 0x1162104037040235, 0x6040299a5001d110, 0x1018f10200547400, 0x2a22200427b40001, 0xfe21014010200153, 0x300413230023230, 0x277a50022310300, 0x152030114353041f, 0xb2000d964000e626, 0x1013471301622500, 0x324b400098a51023, 0x76200032e4200af5, 0x20315f300068a52, 0x241502024050100, 0xec750018aa5001fa, 0x203025be30028d64, 0x300ba630010f1020, 0xd2100028c632021, 0xf10502c720401b16, 0x1300b640100bd725], fw [0x326a5000d340101, 0x2835301cd1000082, 0xa42025c5040080a3, 0x101f7f40006a3620, 0x9e624025b504041, 0xfa200339740011ea, 0x40358b120065713, 0x352b5000db72103, 0x4b72001da102004f, 0x3620131b30031163, 0x4033974103106230, 0x192050280a5002b, 0x7e1400f275001fa3, 0x400244b5001ca100, 0x32960301eca5103, 0x24b5001d9b5000f5, 0x2030115a21033a35, 0x5f22000bfe030, 0x13a2001d710202b, 0x162102cf250015af, 0x43029440201d5326, 0x177620002ba3102, 0x31105048c650006d, 0xa40001f50103d6a3, 0x1d410004476040, 0xb6501005c710023, 0x1050144101024ce, 0x43000e20601c3100], fw [0x2602000cb5002, 0x536100013b500181, 0x60401e51000022e2, 0x30022f2101f75000, 0xd6a100030b40035, 0x87120043a310030b, 0x500072732035eb40, 0x16c221015ae3103, 0x8720600da6150150, 0x32102a562501d810, 0x202a36140358b300, 0x241102024010103a, 0x210100afe02012ba, 0x500237b32016a614, 0x72310357b5001, 0x55103025be20007e, 0x3310137b4003d7b3, 0x102ca5030326a420, 0xb81010111204003, 0xdb30032db40027c6, 0x1500691010426103, 0x35260049573004, 0x5460402a86040341, 0x351019aa05038022, 0x1024050401521020, 0x14a7240069751008, 0xf7500085e40023b1, 0x500bf5030396104], fw [0x25710202a361500, 0x7134000b6e41011a, 0x10002f3a4201ada2, 0x40315e1303a57040, 0xd67200032f10025, 0xc503047ea500162b, 0x4001aaa04025b502, 0x2c210007f10100, 0x57614015ca300216, 0x3120250105016110, 0x502eca320324a400, 0x1d9350007f75101f, 0x6a30033eb500033a, 0x4001936100253b30, 0x2123630426b5001, 0x5f104034b7230237, 0x7100122602034b10, 0x3019e206015b1020, 0x2cbe43032db50014, 0x960502cae4202006, 0x14024c5030358b35, 0xaff23006334003, 0xd273500afe42013a, 0x33200d3501013350, 0x2481040271e010, 0xb6e01008a60502f, 0xb710006135201662, 0x320162a300380220], fw [0x222714031432101, 0xd6610007560202fa, 0xb42000c350004021, 0x6018522100803410, 0x2bb5101bb10000b, 0xff34001865003587, 0x5403f5b050072b05, 0x358104010533004, 0x223100bfe130017, 0x651005562400eb31, 0x20222a500336b500, 0xaff0200ae720009, 0xa33002b7404016a1, 0x2000ca30019a624, 0x15ba2101c7e2003, 0xa2b500334b100198, 0x61401617230241e4, 0x1017c231030fb300, 0x60e23021234000a, 0x8705012775100033, 0x13030d7130495e20, 0x174204022f31200, 0x77613025c10400e1, 0xf10025b10400ec10, 0x2045d203028f6130, 0xb6f13000b620048, 0xfa300373b4100bfe, 0x2012520501f4326], fw [0x2cb403004730600, 0xc274102ca40200a8, 0x61300e96210060f2, 0x32e410045b410, 0x1c320501c0604019, 0x424101d11000310a, 0x42034f221025bf40, 0x4c225015210000, 0xd3f12003f2120342, 0xb5000961000294e1, 0x302ef36000253030, 0xd3e310159353033, 0xe35002e16300119b, 0x30000323001d4102, 0x31072002a564300, 0x5561302a36320233, 0x3620022f230211a2, 0x33b1000a57140, 0x536030320221003, 0xd72002cfa4001db6, 0x501061000403b31, 0xca61503da61201, 0x6b3120358335001f, 0xe31014b1000373b2, 0x500a1a31026c1020, 0x3b93600007331005, 0xd6030371b5203daa, 0x3101f31020017a30], fw [0x76e10018910100, 0xaea4002ea231033f, 0xa50019923101a230, 0x3002131203ae2130, 0x203030070221005, 0xb6040045a510413b, 0x40032f130373753, 0x1f5712004632100, 0x8310001316420373, 0x1030339100037172, 0x302e1a3003711030, 0x14c204012e64202b, 0x4704000d1000011b, 0x4001d7a240311b12, 0xeb330003823001, 0x27b51001a32101ca, 0x2050083a20017f10, 0x5027c101000b7100, 0x371a030279105005, 0x260401d4a0300dd7, 0x100177713015f343, 0x350b40023e61302, 0xcae200133f23006f, 0x624020fb510294e2, 0x400bfe2301e3b320, 0x6d61300b3705005, 0xd621023d3400009b, 0x15009f2230335a50], fw [0x28d104015b60300, 0xc87500317a4000d7, 0xb41028c1030163a3, 0x27c625006b6040, 0x14162000a7351022, 0x2b500396b2503f82, 0x300e626001e5a04, 0x32b41003d61003, 0xf350042662000b5, 0x3620287105007973, 0x1e4a04000b1000, 0x26221024d36300d, 0xa71502f825000afe, 0x40007212018f101, 0x26e3400495e3000, 0x18751003b6500057, 0x732026d3500238a4, 0x101a7624018d1050, 0x37d10401d7603033, 0x462003b3a3101abb, 0x320282105037b101, 0x61220003f23003, 0x7332501f6b310064, 0x605029362002f822, 0x100b03620064a300, 0x2191000211620028, 0x10501c06210324b, 0x30006f631013f230], fw [0xdba21038870501, 0x5f7300253a500325, 0x7030315e24003723, 0x284710005e3030, 0x33ab4000c2732003, 0x1230029910500dba, 0x2018625000a8704, 0x27ba5000d260200, 0x592300072b510179, 0x31200d433001b863, 0x2013340100855010, 0x18ab5000ca621023, 0x1020018100002c3, 0x3023d3310240404, 0x2e371003adb5101, 0x29312011a7030009, 0x6150410204004365, 0x17101012c6250, 0x34f20502de500000, 0xf62000a1a4100e96, 0x400e773001bc610, 0x2eda500350b5003, 0x4bb3002eca510294, 0x50402e1605028f10, 0x1014461203026120, 0x3352500198102001, 0x3a500017a500356a, 0x51021110003fe321], fw [0x65b51029461401, 0x10203047d7500081, 0x7150324620014262, 0x502a810002223500, 0x177b300141615010, 0x250042661002715, 0xbd6250163730, 0x279b21001710000, 0xafe1202ed60400ae, 0xb4002ec61402a510, 0x401ab1030339a500, 0xe23230187313033, 0xe750003922103b3b, 0x3502a310303c4b40, 0x133501005022103, 0x28610002020300e9, 0xa210317610018436, 0x300ca710028d6250, 0x2fe614028c61401a, 0x7105024c40303717, 0x2401226040396753, 0x2b7501039610302, 0xa660302cae30011a, 0xb0301cf361022361, 0x4015af21012bb300, 0x3adb540063b50033, 0xf250033db5004781, 0xe1e410011b20], fw [0x1e510202b510503, 0x9a1000253250023e, 0x10102cb50400efa5, 0x20347a5001a77140, 0x1a921201c110402c, 0xa50402b410101511, 0x2033ca400193f21, 0x132a03001ff3201, 0xbb103000fb400050, 0x324026222103ad74, 0x3032561300bd6240, 0x4e3410063a3003a, 0xd10303d6b4001b81, 0x101636050030703, 0xf2704019236400, 0xb6e2103ad35100bc, 0x230027273501f6a5, 0x18f313033db400, 0x137a500090a2000b, 0xfe01002e10000987, 0x21014a3030115631, 0x60f01005e20302, 0x86100002f20302d3, 0xb400143750026ca4, 0x1a773400346040, 0x37b712016726001c, 0x6f420350712025c4, 0x300e6332025b402], fw [0xfb210315e4000, 0x8fa3002bd1050193, 0xe30045ba50027140, 0x302c962103b33350, 0x1cd10501a9312031, 0x5404000cb10012f6, 0x20044b51015a403, 0x1b350025432102, 0xba105047d74000b9, 0x360017f750004461, 0x1d23210287b300, 0x13cb3001c610300f, 0x7a3001bb712004e3, 0x21007e2300149a31, 0xbeb2002b710100, 0x5933000db6210317, 0xb4000a8614025c10, 0x34c22104271020, 0x403210173260037, 0x3b1001c6e210253b, 0x400077a1003b3754, 0x1e310001d10103, 0xb31040075a210119, 0xb21009c23201db60, 0x4006335003356500, 0x368100014f75002b, 0x7402020962501c93, 0x31016a6050317b50], fw [0xfc360044ea4001, 0xdb10501f561402cb, 0x402000e230021962, 0x402ca40100da6140, 0x21860302fa615009, 0x86210246320015a5, 0x3006c33201d9102, 0x1eb20400f210201, 0xaa42006f6300319, 0x6030085e3101f625, 0x6620300021050, 0x315e2300ab221010, 0x9a300084650026c7, 0x2100c935001d6103, 0x3ba346006b62100, 0xd3e410133f130055, 0x702009660401a531, 0x303d210000db6240, 0x257a300162620007, 0xf650014e72001207, 0x4000f571300d9613, 0x2caf1000b6f2000, 0x52721033f6500214, 0x23201ff2600164a4, 0x1e45000495f200, 0x40e603002c31003d, 0x7b40003d10001b0a, 0x50028f62402bf104], fw [0x11f61200b6f0401, 0xfd221010f740011b, 0x702034ba40005920, 0x201d0b5000906300, 0x13230386b40014, 0x7614007570500003, 0x2300a1b5101bf313, 0x17fb50000b10503, 0xd83230271f040073, 0x32103db360000910, 0x400bf40203477040, 0x13cb32013c33002a, 0x562100a1b3100f5b, 0x2101b9353018f750, 0x6870400be32000, 0x7820403d131300b6, 0xe030237101017f65, 0x2006db15012c7250, 0x359e020385a4000a, 0xa72501b535301406, 0x250064b01012e740, 0x8fb3101b336401, 0x19a4001b236303a1, 0xb5000a871302fe61, 0x303a0b5002cb1040, 0xaaa30039eb5002c, 0xa10400cc30300382, 0x4001d9b300073341], fw [0x39ea30015563402, 0x2b203001d10301f5, 0x10302cae320163b2, 0x102caf4002821020, 0x1b102014ab21004, 0x7301012261301407, 0x2000bfe2400bff23, 0x5d605011e74303, 0x68b5002a97250018, 0x1020315623009e10, 0x30a4002caf200, 0x31a7200102312035, 0x43600320220034c2, 0x2001617040294404, 0x3c9330001710202, 0x903210285100047f, 0x205010cb50009865, 0x1310201b06500, 0x39b3400127b4100b, 0x37030193e10015af, 0x4003f5b1503b9350, 0xf10102ce36002, 0x6f2300372231000d, 0x10401c4364036923, 0x20113360023f1020, 0x3f2b51010f100019, 0x3f43000c103035d3, 0x600098a410280704], fw [0xb6e20017da1001, 0x49a5101dc35303fa, 0x36003d6a400240f4, 0x200c2a510116a500, 0x3c3b5003f5754009, 0x7325027263003f51, 0x403892320069a51, 0x1ae261028e32300, 0x6d61503f261300d3, 0xf1001593210109a4, 0x2a3100d96100, 0xc971501a8750004, 0xb203024cf300357a, 0x41028a3340113363, 0x3c4b30034f25100, 0x3a22102f2b30028d, 0x100015af31000961, 0x10da500177a300, 0x15ae230147710008, 0xf33101f7e3100123, 0x2003bb5102f2610, 0x10f6230384b5001, 0x616030198620001f, 0x103017d101024475, 0x6c22100a36300, 0x27c6240142725002, 0xc32303a0a300068a, 0x3014171500c2b41], fw [0x2fa101006930102, 0x8f10201c063001e8, 0x3640143b5002b7f1, 0x2027760402273500, 0x31550201ab630008, 0x71000034103000bb, 0x21022f32001aa612, 0x2b610016fa1000, 0x225000495f300020, 0x323028d62100da73, 0x20224340005a2040, 0x1934020129320001, 0x42200315e430384b, 0x4003d6b3000b3623, 0x10c350003010204, 0x13f0300082210257, 0xb5002f3105020f71, 0x2dd6100079b300, 0x1557300324a3003f, 0x5315009b20402caf, 0x31013073100f9610, 0x331202bb73503, 0x9932102ec105002e, 0x10300efa4201d0b3, 0x103f13260257a400, 0x43de1001ce303006, 0xf4300ee70403913, 0x30008fb25001e220], fw [0x2a9312033e34001, 0x61b50014fb5002b7, 0xf02032d10000c463, 0x1010aa3202806040, 0x41175203c3a10041, 0xc603005ba040109a, 0x20020f721025be01, 0x3250002aa32600, 0xfb30003d1050024, 0x3300071100019350, 0x202a7323025cf320, 0xbff2400ddb41025, 0xbf21038a20501227, 0x400e9a5001d3220, 0x3b101005f33004, 0x3df1000c97200013, 0xa31007e202048f65, 0x5030601f03620, 0x2a870202fe101024, 0xe704007fa5103537, 0x40060e040076f31, 0x43b310052a0403, 0x15e3002386100457, 0x710021ef4102a510, 0xc2b5303256030, 0x1ed3530068102015, 0xf742031be210294f, 0x130156b3101ec101], fw [0x2e372000e7a5001, 0x5ca4000072300240, 0xe02024161300e222, 0x1010122502b77120, 0x3151020119650006, 0xba04020335304207, 0x1003d3360021ee02, 0x82102021f10100, 0xfa3000801010315, 0x50300447130081a5, 0x12c62301c36040, 0x406610031110503f, 0x271300bda0201252, 0x3031010502a5102, 0x2a310102cbf4200, 0x1731001fe363021e, 0xe12014071002caf4, 0x10044102010e2030, 0x13d3520043104021, 0x8104010661300b3b, 0x3044da5003afb50, 0xd3f2001fa35400, 0x143320075621012f, 0xa5003adb4101c7f4, 0x300aeb3000137040, 0x413743028571202d, 0x6b30026620504131, 0x3020b3130211105], fw [0x41f610020f62100, 0xf5a50001cb51015f, 0x740015e2120253a4, 0x13ca410033b200, 0x32e13005b105027, 0x1f03005610401cd6, 0x3013475000b8a50, 0x973400bf50001, 0x89615017d614034b, 0x61400efb1203de32, 0x101631000030a510, 0x275a310241f2302a, 0x5620005510501d66, 0x3003b2230022c104, 0x7e31200ba61000, 0x5410100e7b510208, 0x35100efb52007972, 0x31b10400531050, 0x28d6200052105015, 0xe3200222b3000aeb, 0x5001437400007312, 0x2bb101019433002, 0x635200c032300e1, 0xf2002ca501001ff4, 0x3011d20201ca6040, 0x14636302dd735013, 0x3e41004aa10000ba, 0x21024b10103e1203], fw [0x119725009b20301, 0x8cb5100d77100169, 0x362043f31300ee62, 0x1021235401683600, 0x2a66050069103039, 0xaa41006810500ed6, 0x5201986250069b41, 0x315f200172b4002, 0x2ca4100097140043, 0xa510065101027bb3, 0x5510001c6f300, 0x1a861200f5b5102c, 0xb1000131a02020f3, 0x520315f400064102, 0x1d620006310301, 0xc7402001373201c6, 0x4020443a50005210, 0x202576130193f230, 0x14f7400060104016, 0xd72401cd62301dba, 0x2101b93210326105, 0xf10000c670501, 0x5f1000193e4200bd, 0x70500de30202bc10, 0x10069a02020d3530, 0x2230352630016, 0xa1000048204010cb, 0x40016db520144a50], fw [0x180b52016165000, 0xb623017fb400244, 0x10002fdb5000aff4, 0x200aeb2000021010, 0x79102024172301a, 0xf321049c60301f7e, 0x4103477300077102, 0x20fb31024910200, 0x76103007510200d1, 0x32101db62101c750, 0x200c810001c65020, 0x451a5000a310200b, 0x6e0400457510013a, 0x2100e7b3001a0614, 0xd8232001c61301, 0xab5203d6721018f, 0x712019f614014a70, 0x30109b5004957100, 0x22f43000133000c, 0x3a50005f320014aa, 0x40006f10502a7330, 0xee70300ba62000, 0x2bb52010ab4201ee, 0xe0302163630100b3, 0x69a410109b300, 0x6b1050241104001, 0xb732029960302351, 0x115603023f104], fw [0x11ab210436b4000, 0x6b61302fd750025b, 0xe31047e100004823, 0x1025d103026cb300, 0x871030335603033, 0xf1050085103007fa, 0x4102521000084104, 0x22b303006e36304, 0x5532301436120133, 0xf0102bb6100253a3, 0x257105005c7140, 0x12eb40008210401a, 0xa614006b61500811, 0x3002b62304a2b40, 0x46220022836301, 0xec714022cb400032, 0xf4300c2710007f10, 0x3017110002521050, 0x7fb4101e4e04043, 0xef10006561001006, 0x51015ae430225353, 0x12f1000420b5000, 0xe4b40033c100033e, 0x7400180724017f70, 0x30151a3003083210, 0x5a3030057710017, 0xa220021e400000c7, 0x210068100011ea12], fw [0x45b5202ed10200, 0x1fe40003f32000ef, 0x7030005221010134, 0x1012eb02011f6520, 0x17104033f60304a, 0x27300228206004b2, 0x13023c3410456703, 0x21f603043ee1000, 0x13101017f61201a1, 0xb3000b536001c8b5, 0x111020130a520, 0x13c730012db52000, 0xf1040173362012ea, 0x5000bff13021ee30, 0x7f310000d10200, 0x7a22101843600424, 0xb30023735200e9b5, 0xc8b500017a400, 0x253b5000c3704017, 0x353034710302577, 0x23021d1000006230, 0x466350011eb1402, 0x673310134715000b, 0x104004c221007334, 0x57714019bb400, 0xecb25028c710023, 0x335300d671001532, 0x302b634000d6630], fw [0x1a8704020f65102, 0x7110000221030130, 0xb5300cab100033a5, 0x272103005a2140, 0x426b300002601013, 0x2a0203857200137a, 0x4001e22210431340, 0x17e350035310300, 0x9d303004c2050352, 0x103007560403d735, 0xcb3010060f240, 0x27110402bba15009, 0x810400d3f3100f2b, 0x5201923600096103, 0xb3b2101c7f2304, 0x24b20008b22003b5, 0xb4101c7e420271e1, 0x30230100015f7020, 0x10242004130301d, 0x7a03001c10301417, 0x32028e33002fbb50, 0x1daa21034735000, 0x68b32001b10402f2, 0xb5000ee1000139b4, 0x12eb520164b300, 0x25cf020045b31004, 0x72230161a03028a3, 0x4002fd3500018104], fw [0x5262103c7b4000, 0x52735024cb2000a8, 0x10203ff60302a034, 0x73360018d3510, 0x29f3500257710004, 0xab510393625003da, 0x210417b4001c6e43, 0x406b4000a410500, 0x43a4202186420481, 0x60501aaa4203d325, 0x1022525003c4b500, 0x2cfa300424330024, 0x1f4001326420193f, 0x40032671001b0603, 0x45b714013163003, 0x3524002e3a50024c, 0xf40018b3520385b4, 0x2e603004a6320, 0x11e314002b103021, 0xef320335b2101d46, 0x1303154030145b42, 0x177b2001c7f3002, 0x7910302a96140144, 0xb40044636002ff10, 0x438b5001fa3230, 0x1b064003ca24102a, 0x73200436b5001873, 0x12009e10400cf101], fw [0xb3101005572502, 0x527050045b5000a2, 0x362011e70303f370, 0x4000da400011a400, 0x14fb2103d6b50001, 0xfe30041e603033f2, 0x40004b32301c2100, 0x22e030466b4000, 0xe7b500069b050285, 0x10401d47120060f2, 0x1015cb500241e300, 0x5b735012833204a, 0x2b30031110002dee, 0x200324a50017b350, 0xaf104002d32001, 0x1eb0200ae1040034, 0x102003310302e3b5, 0x4177230161a500, 0x4022050280102014, 0xab030119b4000aa1, 0x400593020032103, 0x55715015af0302, 0xa2340003d6130030, 0x10101c6e32041db5, 0x82b32012b7100, 0x2d93300426a5000f, 0x963004033500100a, 0x300080b210053705], fw [0xbf10100be10500, 0xaff040002b3201cc, 0xa04021e401004410, 0x402fb7200240e120, 0x43102002f20400b, 0xd10403f72200386b, 0x3001d8b32000bb51, 0x1a2323000270500, 0x6f73500537040018, 0x6200032e03007a20, 0x5005a32400f5b500, 0x3e2f40036d105006, 0xb7250455340011b1, 0x17761301d9a40, 0x27036301b436000, 0xb8105004b3030001, 0x230021ef30041fb4, 0x1f5100041db300, 0x30220201b3360006, 0x87150063612003d1, 0x4026cb50017d613, 0x3a1b10016172503, 0xa0b3001d972102a6, 0x60400a5351039eb3, 0x72b4100576100, 0x26b353003b104006, 0x473200503230085f, 0x43011f70401e5614], fw [0xc910200c810200b, 0x73210085a01000fa, 0x40001110002d5330, 0x5b61200e7b3100, 0x4a10204135040207, 0x33000c3102032610, 0x100451030134b500, 0x5ba31009f204002, 0xe7030094303031a6, 0x2000306030481604]]
def PTl7 : List ℕ := [fw [0x1f501000040200, 0x21a50000cf03001e, 0x105000bf05001e50, 0x3000bf140000f540, 0x24e500000500000, 0x3b400010100001ba, 0x3001de510017b30, 0x3f520014f1000, 0x1f502001fe410005, 0x103000e400000de2, 0x3000d4000009f410, 0x13f03001ce14000, 0x8f530017f30000d2, 0x4001e505000af53, 0x2102001ee0300, 0x11010004103001d, 0x703000ce03000cf0, 0x2001d1020023e300, 0x13f040007f32001, 0xd504001d7040006f, 0x210011e20000be14, 0x24100000bf1300, 0x1a400014e10001c, 0x105000c400000010, 0x30015f04001c5030, 0xb4010012f04000, 0xb400001d50200087, 0x4000ae53000af51], fw [0x20105002150300, 0x1c61000205010012, 0xe05000ff030017a4, 0x5f5200031010, 0x20000014f20000, 0xf4000000e0400067, 0x5000010000009f50, 0x751000af4100, 0x101001cf30001b, 0xf40001d404002075, 0x1b540017e400, 0x4f520002503001, 0xdb500022a2000214, 0x1503001f350, 0x20505001fe5400, 0x91040000, 0x7050005f53001c40, 0x3002040000081050, 0x1c7100000b25000, 0x3a2100024040018f, 0x2001ee400006f50, 0x1405000050400, 0x5f40000df030004, 0xf530007103000ef2, 0x1000df230020f500, 0x1de030006102001, 0x5102001f1020003f, 0x510001f43000de50], fw [0x24350001850000, 0x3b54000ff430004, 0xf43000b1050017e5, 0x2e4000035020, 0xa350001df03000, 0x35000023e430010e, 0x400022e43001df04, 0x2b40000f10000, 0x34050009f53000d, 0xf040021a300008f2, 0x40024b500001e300, 0x703000a104000, 0xfa500001721000ae, 0x30005102000fe04, 0x3f42001cb2000, 0xef43000df410007, 0xf51001ff100021e5, 0x400221050006f530, 0x3b500020e42000, 0x9f54002240000041, 0x20008f250006b30, 0xa41001e40300, 0xcf4200085000007, 0xe300008703000bf5, 0x30007f530022b200, 0x6f520002101002, 0x1101000970300017, 0x420003a500001102], fw [0x5e10000740500, 0x64050000e240003, 0xf03000cf54000f10, 0x4000474000041000, 0xaf23001be03000, 0xbf250007f4300156, 0x2100005050006f42, 0x5b540023f4000, 0x234020000a210005, 0x50300225000002f3, 0x601000d6040, 0x21f300004b54001, 0x7a300005f100022f, 0x50001a6300004503, 0xaf24000540500, 0x910300065000003, 0x7430008104000310, 0x30017e30000e1040, 0xd1040021f50002, 0x14030005240000eb, 0x400000e030020f10, 0x1740002440000, 0x44050005f430020, 0xf40000b1000017a5, 0x1d60400030000, 0x22b300013f05000, 0x7101002470300061, 0x3000c1040022f40], fw [0x9500000240300, 0x1403001f7500012, 0xf05001cf200004a4, 0xff5400151000, 0xe230008000000, 0x7a50000634000077, 0x4200057120006741, 0x1b300005a3100, 0x9b520008b210007, 0x1000000404000950, 0x40005f20000a1030, 0xef51000df53000, 0x85050010f40000eb, 0x5000047020004a30, 0x7b540006b5400, 0x9405000cf530012, 0x6050002e43001f10, 0x8f2000075030, 0xb603000b725000, 0x65020001e5300104, 0xbf24000ef54, 0x3621000df5400, 0x18e020006a400024, 0x4040005741000510, 0x100024000009f240, 0x1b500015500001, 0xdf500008f1500015, 0x4000de030023f20], fw [0x5a510022e2000, 0x102000b5050003, 0xe030000503000450, 0x40010f5200025040, 0xef24000c405000, 0xdf2400015050004a, 0x500002e320001e31, 0xf101000b40200, 0xab25000cf04000a, 0x504000b605001de0, 0x40003e5200005020, 0xe43000bf15002, 0x3e400018e04001d1, 0x21b40000a500, 0x6623000350400, 0xaf200002e200011, 0xf3000203400006e3, 0xe050007f300, 0xe101000d103002, 0x4500000af54000b7, 0x400006230008e04, 0x1ae40001010200, 0x21e50000ff510018, 0xf030002e420002f4, 0x25400000c1030, 0x1e510009721000, 0x5a410005a5000087, 0x130008103000b104], fw [0x9502000ee5000, 0x125000010103000d, 0xa5000085010005e3, 0x10a40000f5040, 0xe5000005403000, 0x7e530006e520004e, 0x5200121010021b20, 0x10e500021e3000, 0xd623000d721000e, 0x1030005b41000750, 0x4001c6140012a040, 0xd5000006504000, 0x4403000f4050001e, 0x43000c6030004b40, 0xc1020015f5000, 0x22f20000ff24000b, 0x614000b7130000e5, 0x4000b103001fe400, 0x3e51000e504000, 0xd50400021040005e, 0x530008b10000ee40, 0x6a420010f5300, 0x110500025020001, 0x501001ca20000b00, 0x340200055040, 0x1500000c504000, 0x4e53000e405000d4, 0x5000bb01000a751], fw [0x1d500000550500, 0x15f030009e530021, 0xa200005e320008e2, 0x4001040500111020, 0x2f20000f604000, 0xf040013a210001b, 0x4000094040004505, 0x8405001d35000, 0x4e3200031050010, 0xf420007e51001240, 0x6e530005e400, 0x35010009b21000, 0x30500024020022f, 0x30000be040001f10, 0x24f50000740300, 0x1f5000006f200011, 0xf40001bf020014e3, 0xe721000d7230, 0xf1030000403000, 0x6b4100035050008e, 0x5001be400023e20, 0x20e500009e5400, 0x11f420007b400003, 0xe21000b7050008e2, 0x5001ca4000212500, 0x7230000c703000, 0x5e520018f040007a, 0x400001b21000b714], fw [0x6b21001310100, 0xae230024e030011, 0x400000ee54000de5, 0x4000710500061050, 0x34010003a40000, 0x75010006503000a4, 0x40017710001bf03, 0x9505000e50200, 0xd5020011e100005, 0xe430008502001140, 0x40005f500009e430, 0xce540005f30000, 0x8e5400121040022a, 0x40000be250001e40, 0x17b400002b1000, 0xd704000c5000004, 0xe430015101001074, 0x10005b3100075050, 0x65050007e31001, 0xce20000b5010006e, 0x2300127240017f40, 0x5105001340000, 0x55020004b30000a, 0xe240008f050010b5, 0x4000410500105020, 0x4502000a505000, 0x3e420005e200024f, 0x30012f240024750], fw [0x120000023f3000, 0x134020012b250008, 0x100000a502000d60, 0x300001050005b400, 0xae430024704000, 0xe130012501000b6, 0x2400063500006e50, 0x13f54000ee5100, 0xde530014e400005, 0x4020009e24000040, 0x124020008e150, 0xf05000e404000, 0xfe54000d4040006f, 0x400021f40000ce53, 0x12a21000440200, 0x9b5000117310011, 0x101001ce400009e5, 0xbe2400121000, 0xf5020012f51000, 0x8e0300201000006b, 0x500007e430017610, 0xc404002074000, 0x6e4200181000009, 0x105000b405000810, 0x20011000000af500, 0x95030008504000, 0x1a500010f03000fe, 0x300122040011b43], fw [0x14000000be1500, 0x15603000e105000d, 0x1050011f100022a5, 0xe5010014b430, 0xd5030014502001, 0xa50000af030021f, 0x200002f10000af40, 0xc1050010e5200, 0xc5030022710000a, 0xe540000f03000b10, 0x20014404000b5040, 0x17b500013753000, 0xe5050013103000d5, 0x50010504000ee41, 0xde430003f4000, 0x9403000ae500008, 0x4040017f500014f3, 0x20015e0300130000, 0x9f40000c505001, 0x2325000a102000ce, 0x43000fe51000a503, 0x13b25000b50200, 0x1275300121030007, 0x401000be54000640, 0x300135040014e200, 0x1d7500007a30000, 0x1104000f404001be, 0x20001400001af30], fw [0x16752001610200, 0xea40001fb300003, 0x1000017b540003f5, 0xef30000c4030, 0x5b100002401001, 0x74000017a20000a1, 0xfe240001f20, 0x21e20000060200, 0xd7240015103000b, 0x40400005010017f1, 0x16b050017e200, 0x16504000c704000, 0x40100001000003e, 0x50000b7150013e05, 0x17a51002364000, 0xf105000a4030009, 0xe030015501000f50, 0x100164000002f320, 0x22a300010e53000, 0x1f3100115030010e, 0x3000ee24000de24, 0x61000013e0400, 0x1040200154050014, 0x73100141010023f1, 0x226100000f430, 0x8f040021650000, 0xce04000f505000ae, 0x40000fe410015400], fw [0x1af100001a3000, 0x1150400037030012, 0xe2400176130020b3, 0x10e420022e400, 0x91020005b20000, 0x81010001e4200124, 0x10001e540001f30, 0x12621000f40100, 0x860400034000005, 0x3410013e240002f1, 0x200101050000e510, 0x1b5000002e31000, 0xe1000001f210000e, 0x2500056100010503, 0x1e32000060400, 0x1350500043400019, 0x100000d100000f72, 0x40005a1000091000, 0xf130018102000, 0xe410012e210012e, 0x400177420017102, 0x23e10000020100, 0x11e420001f500010, 0x5050017e100010e2, 0x3001fe30000ef100, 0xb301000d403001, 0x2505000571000025, 0x100115000001502], fw [0x135020003e4300, 0x1fb50000eb21000f, 0x6030016e040013e4, 0x10003e5400004050, 0x621001cf10000, 0x5400001f1010000f, 0x25001cb400015e04, 0x16505000bf0300, 0x17b200002e410015, 0xe510001e520003f3, 0x100006030003e230, 0x144020012502000, 0x45000017a4100104, 0x30012e140017f20, 0x15502001362100, 0x12e030015e500000, 0xe210004400000134, 0x1fa41000b6040, 0x56400011104001, 0x3e0300136050018e, 0x3000da040011502, 0x7f500015a2100, 0x13e210003503001c, 0xa500014e42001340, 0x4000634100136040, 0xee300003403002, 0x5000008f0300145, 0x30006f300009f03], fw [0x22e500006f1300, 0x17e5300064000009, 0xe40001ff300005e5, 0x18404000a7500, 0x13e540003603001, 0x7500001fb400000f, 0x530016e030005e41, 0x145040005e5400, 0x201010006e40001b, 0xe43001ae42001640, 0x400114020015e540, 0x4e400008605001, 0x2e510004e5400156, 0x4000e102000d102, 0x13102001a50300, 0x5f1200166040001, 0xe4100126040005e3, 0x10001f4200135010, 0x21a40001ce10001, 0x54010018e140024f, 0x400135000002500, 0x4f020017e5100, 0x4e3000014040000, 0xe530010f500000f5, 0x10015a50000df500, 0x2e10000b101001, 0x21020001f54000ff, 0x400175040012504], fw [0x14f30000fe5000, 0x5e5100067210015, 0x1050017e130003e4, 0x10003f4300155040, 0x20e400020b50001, 0x340100006050005a, 0x400021f100001f40, 0x1fe500004e5000, 0x1650000094000003, 0x40400087050016e4, 0x3001ca300014e320, 0x8e130022e30000, 0x8400000b50000186, 0x130003f54001be42, 0x15505001ce5000, 0x1ae4100124040015, 0xe14000ab500007e4, 0x20006e4100136030, 0x1ae200007e54001, 0x5000007e500000b, 0x50006e54001b403, 0x6740001a40200, 0x16603001cb500014, 0x10400075000003e5, 0x3001440000106030, 0x2e300018e13000, 0x5a30000f10200074, 0x36020001f41], fw [0x6f54001b10400, 0x1a1040009e51001c, 0xe540017e410008e2, 0x3001b5020024e040, 0x1a5010008603002, 0x16100022e10000be, 0x30005e420005f41, 0x1c400001910400, 0x16e5400145000007, 0xe520006e510003f4, 0x10018101001ae100, 0x11000004e42001, 0x85030004f4000054, 0x400171050013100, 0x1b5040014f4000, 0x1a5040002f31000d, 0xe040017503001be3, 0x20015e21001ae210, 0x1f320021e10000, 0x5f5400203500005a, 0x200021710001cf40, 0x44040011f2000, 0x22f1000161000019, 0xe2100165030004f5, 0x40000f41000f5000, 0x18501001ae30000, 0xef4000126030012f, 0x30018e430017505], fw [0x7f400020b4000, 0x76300007f410000, 0xf240006f43001840, 0x30009b40001de240, 0x22b500003f23000, 0x7e4000174030006b, 0x52000eb30000bf04, 0x1df10000872100, 0x1ce53001cf500009, 0xe230009f210008e1, 0x40008f1300164030, 0x6a50001c404001, 0xff500022b400011e, 0x300009f20000ef50, 0x21030008f1000, 0x5f420007e410006, 0xb4000154040007f4, 0x2000d62400011030, 0x1ae320006e43001, 0xaf400006f410009f, 0x52001af200001e50, 0x8f21000a70300, 0xab40001de500004, 0xf420007404000c60, 0x4001d4000005b500, 0x20e300006404000, 0x1040005b300020f, 0x300007f54000b615], fw [0x11e, 0x4000031020021e40, 0x1de14000ff5000, 0x1f4000002f42001c, 0x5050005f310001f5, 0x10000704000a4050, 0x1ce43001b100001, 0xee530003e40000af, 0x2500007240004f30, 0x21b300000f2300, 0x1e400001cb30001f, 0xf40001b402001a40, 0x10002f430009f230, 0xbe050008f14000, 0x1f53001ce30000a4, 0x21b500001b10]]
def PTl8 : List ℕ := [fw [0x401000, 0xe32000010400005, 0x100005040000e21, 0xe41000040200, 0xe4200005030000, 0x7300000100000000, 0xb4300005020, 0x4040000f32000, 0x1010000f410000f, 0x4200001020000f20, 0xf310000e3100, 0xf3000004030000, 0xf430000e400000e3, 0xe430000f010, 0xe200000500000, 0x4000000f2100001, 0x30000e010000f40]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | 8 => PTl8.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 255 (Sgen 255 9 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem h_2_0_2 : span (Z 2) 2 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 2 0 = true := h_2_0_2
theorem h_3_0_8 : span (Z 3) 8 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 8 0 = true := h_3_0_8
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
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_72 : span (Z 4) 72 96 = true := @span_join (Z 4) 48 96 24 j_4_96_48 j_4_144_24
theorem j_4_0_168 : span (Z 4) 168 0 = true := @span_join (Z 4) 96 0 72 j_4_0_96 j_4_96_72
theorem z_4 : span (Z 4) 168 0 = true := j_4_0_168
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
theorem h_5_2976_1 : span (Z 5) 1 2976 = true := by decide +kernel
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
theorem j_5_2880_97 : span (Z 5) 97 2880 = true := @span_join (Z 5) 96 2880 1 j_5_2880_96 h_5_2976_1
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_1152_384 : span (Z 5) 384 1152 = true := @span_join (Z 5) 192 1152 192 j_5_1152_192 j_5_1344_192
theorem j_5_1536_384 : span (Z 5) 384 1536 = true := @span_join (Z 5) 192 1536 192 j_5_1536_192 j_5_1728_192
theorem j_5_1920_384 : span (Z 5) 384 1920 = true := @span_join (Z 5) 192 1920 192 j_5_1920_192 j_5_2112_192
theorem j_5_2304_384 : span (Z 5) 384 2304 = true := @span_join (Z 5) 192 2304 192 j_5_2304_192 j_5_2496_192
theorem j_5_2688_289 : span (Z 5) 289 2688 = true := @span_join (Z 5) 192 2688 97 j_5_2688_192 j_5_2880_97
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_768 : span (Z 5) 768 768 = true := @span_join (Z 5) 384 768 384 j_5_768_384 j_5_1152_384
theorem j_5_1536_768 : span (Z 5) 768 1536 = true := @span_join (Z 5) 384 1536 384 j_5_1536_384 j_5_1920_384
theorem j_5_2304_673 : span (Z 5) 673 2304 = true := @span_join (Z 5) 384 2304 289 j_5_2304_384 j_5_2688_289
theorem j_5_0_1536 : span (Z 5) 1536 0 = true := @span_join (Z 5) 768 0 768 j_5_0_768 j_5_768_768
theorem j_5_1536_1441 : span (Z 5) 1441 1536 = true := @span_join (Z 5) 768 1536 673 j_5_1536_768 j_5_2304_673
theorem j_5_0_2977 : span (Z 5) 2977 0 = true := @span_join (Z 5) 1536 0 1441 j_5_0_1536 j_5_1536_1441
theorem z_5 : span (Z 5) 2977 0 = true := j_5_0_2977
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
theorem h_6_5844_3 : span (Z 6) 3 5844 = true := by decide +kernel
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
theorem j_6_5832_15 : span (Z 6) 15 5832 = true := @span_join (Z 6) 12 5832 3 h_6_5832_12 h_6_5844_3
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
theorem j_6_5808_39 : span (Z 6) 39 5808 = true := @span_join (Z 6) 24 5808 15 j_6_5808_24 j_6_5832_15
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
theorem j_6_5760_87 : span (Z 6) 87 5760 = true := @span_join (Z 6) 48 5760 39 j_6_5760_48 j_6_5808_39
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
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_2304_768 : span (Z 6) 768 2304 = true := @span_join (Z 6) 384 2304 384 j_6_2304_384 j_6_2688_384
theorem j_6_3072_768 : span (Z 6) 768 3072 = true := @span_join (Z 6) 384 3072 384 j_6_3072_384 j_6_3456_384
theorem j_6_3840_768 : span (Z 6) 768 3840 = true := @span_join (Z 6) 384 3840 384 j_6_3840_384 j_6_4224_384
theorem j_6_4608_768 : span (Z 6) 768 4608 = true := @span_join (Z 6) 384 4608 384 j_6_4608_384 j_6_4992_384
theorem j_6_5376_471 : span (Z 6) 471 5376 = true := @span_join (Z 6) 384 5376 87 j_6_5376_384 j_6_5760_87
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_1536 : span (Z 6) 1536 1536 = true := @span_join (Z 6) 768 1536 768 j_6_1536_768 j_6_2304_768
theorem j_6_3072_1536 : span (Z 6) 1536 3072 = true := @span_join (Z 6) 768 3072 768 j_6_3072_768 j_6_3840_768
theorem j_6_4608_1239 : span (Z 6) 1239 4608 = true := @span_join (Z 6) 768 4608 471 j_6_4608_768 j_6_5376_471
theorem j_6_0_3072 : span (Z 6) 3072 0 = true := @span_join (Z 6) 1536 0 1536 j_6_0_1536 j_6_1536_1536
theorem j_6_3072_2775 : span (Z 6) 2775 3072 = true := @span_join (Z 6) 1536 3072 1239 j_6_3072_1536 j_6_4608_1239
theorem j_6_0_5847 : span (Z 6) 5847 0 = true := @span_join (Z 6) 3072 0 2775 j_6_0_3072 j_6_3072_2775
theorem z_6 : span (Z 6) 5847 0 = true := j_6_0_5847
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
theorem h_7_1176_11 : span (Z 7) 11 1176 = true := by decide +kernel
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
theorem j_7_1152_35 : span (Z 7) 35 1152 = true := @span_join (Z 7) 24 1152 11 j_7_1152_24 h_7_1176_11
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
theorem j_7_768_419 : span (Z 7) 419 768 = true := @span_join (Z 7) 384 768 35 j_7_768_384 j_7_1152_35
theorem j_7_0_1187 : span (Z 7) 1187 0 = true := @span_join (Z 7) 768 0 419 j_7_0_768 j_7_768_419
theorem z_7 : span (Z 7) 1187 0 = true := j_7_0_1187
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
  refine prove_base 5 255 9 fT rowsT xsT poolT NN NB HB HT PT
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
