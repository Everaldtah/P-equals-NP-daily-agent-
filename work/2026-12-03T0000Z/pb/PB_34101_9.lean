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
def fT : BFn 4 := fun x => (34101 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 0, 2, 4, 5, 8, 10, 15, 0, 2, 4, 5, 8, 10, 15, 0, 2, 4, 5, 8, 10, 15, 0, 2, 4, 5, 8, 10, 15, 0, 2, 4, 5, 8, 10, 15, 0, 2, 4, 5, 8, 10, 15, 0, 2, 4, 5, 8, 10, 15, 0, 2, 4, 5, 8, 10, 15, 0, 2, 4, 5, 8, 10, 15]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x2448912244891224, 0xfe03ffffe03fff], fw [0x3162c58b162c58b1, 0x7f0003f80fffff80], fw [0x264c993264c99326, 0x7ffffc000fffc000], fw [0x3870e1c3870e1c38, 0x7ffffffff0000000]]
def NN : ℕ → ℕ
  | 2 => 1
  | 3 => 12
  | 4 => 953
  | 5 => 2439
  | 6 => 599
  | 7 => 27
  | 8 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff6ca002ec]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf5d3138fd819e2b8, 0xd62152eecf8ece29, 0xab0b4ae95ff31394, 0x5f0f379f505e73fa, 0x44f2f66e378b373e, 0x128ef69a01296c7d]]
def HTl4 : List ℕ := [fw [0x103fd6170fd1be82, 0xf7884900f503b4b, 0xf45d5f80ee7239a, 0xe6cb6170e639cec, 0xe5351350e24399e, 0xdf480b80d5ac40b, 0xcd7ad3a0caeedc3, 0xc8ae91e0c5a9650, 0xc2bae110bf10da4, 0xb2bfb5b0b22fafb, 0xae269e20ad16de3, 0xa545b120a0e56b9, 0xa03769309050baa, 0x8b9113808808ce6, 0x87091cf0802e8c7, 0x7e3fde607d0f635, 0x7c0bdfd076547f1, 0x6dcad4c06830cdf, 0x639a948058288e0, 0x4f838a004440fac, 0x42311fd041bfd6c, 0x3febca003f6bda5, 0x3d02c4d0371e594, 0x34cdb6703356dc8, 0x2d7718802afecf1, 0x2854e7d02781625, 0x256072b0244f1aa, 0x2094b5e01fae1c1, 0x1f34eae01f29b39, 0x175dc9e0167e4f2, 0x161ab7500fb1324, 0xd54de900a2cd10], fw [0x208a552e1fb788af, 0x1f4a56541f2a8cf2, 0x1f253e2a1f0b808e, 0x1ea6a80f1e68a14b, 0x1e4712a81e0c882e, 0x1de13b921dd3f4cf, 0x1dc01e851d708f50, 0x1d59917a1d44cfe8, 0x1d174c681cf64eb9, 0x1cef3a281c452250, 0x1c32dc281c201823, 0x1be34c6e1bc9c477, 0x1bb06f051baaae44, 0x1b7cb3db1b588b39, 0x1b4b52e11b4402d1, 0x1b2943e71a378920, 0x1a0101a61993d145, 0x18eef1a818d118ae, 0x1725cebf171e31de, 0x168d8ea615e61d0a, 0x15ccec2315bd739f, 0x15b11728158b062b, 0x15543a36153aa119, 0x1526169f15074b63, 0x14f89df914dd0b4c, 0x13fc028c13f60e78, 0x13d2a0b41361dbc4, 0x1340df001331af2c, 0x12beabd912901d9b, 0x128377f312638bc9, 0x11fcc0321127895c, 0x111089a610fe9ab5], fw [0x31a4556a318e524b, 0x31812f3f313a6501, 0x3075bd62306b1930, 0x2fbbb1762f4a9c8d, 0x2ef1f7f02e37a643, 0x2e2776f22df82f0d, 0x2dcbdab52db1677e, 0x2d7198f02d5c05e1, 0x2d10edc02cc94b34, 0x2c64034e2bea00d5, 0x2b82af7b2b6644c9, 0x2b41932d2b1d6e64, 0x2b0eeac92af37029, 0x2ade47e62ab0ee89, 0x2a82f3fc2a53302d, 0x2a3c32572a0ffce9, 0x29fac61829823d7a, 0x29607e63291bb6ee, 0x2901e9bd28ccb10f, 0x28b0fc2328a4fb3e, 0x287c4a11287a9c2b, 0x2823780726c7bd74, 0x262108d226103623, 0x25aae9f625a46dbc, 0x2540a4ea251b065d, 0x250f2f5d24feeacd, 0x244e232823ff3817, 0x23c3046823ac910a, 0x234576c923357950, 0x232f6cce22d6b34f, 0x22b38d2422662f4c, 0x218c4df42164ab7d], fw [0x43f8566a43b184a2, 0x43a3417843842b45, 0x43594255431fbaca, 0x430f6f1342fb098b, 0x42c40eb84216e1e9, 0x41eef3aa41d52679, 0x419ec31141968849, 0x41692eec4131856a, 0x4116b42e40ad2b82, 0x3fdf18d93e77aa78, 0x3e6964db3e1d05de, 0x3e13e1a63dd8966e, 0x3dbf9a0b3c3bb2c8, 0x3c2f7e463c12f541, 0x3c02a98a3bb5cfc1, 0x3b86c9e03b4fb952, 0x3ae719bc3a97b81d, 0x3a94085b3a73fb8b, 0x3a11b9c239d5eaed, 0x39d005c5399e3d13, 0x39299ad03906201f, 0x38aea357388c4a2b, 0x388ac56b37fdc9ae, 0x37870e6437286014, 0x36b1d539366a0f26, 0x362cce36350618e4, 0x34b786f234b6892a, 0x348379cb34720fd7, 0x33cf5599338742d2, 0x337315c333339e8d, 0x330ac5dc32fc77fc, 0x32f6c65e31f95a96], fw [0x5451ca625424609f, 0x53e6aad053ba5678, 0x5367451753359b73, 0x5324bf29529b23b6, 0x525b0713522cad2e, 0x5215af5851d91e44, 0x51b0d700515f86e7, 0x513964fb5115fdd3, 0x505a4b204ffb9cd0, 0x4ff374534f7e89ff, 0x4ef3a6fe4ef02b57, 0x4dd60dcc4d923b66, 0x4d7deabd4d454c93, 0x4d09ca404ca5dc95, 0x4c7567804be1ec9d, 0x4bcfb4b84bc25024, 0x4b4a985c4a8a2e08, 0x4a6d35064a546bfb, 0x4a10581449b4bbd7, 0x4999292a481df9a2, 0x4804d5b347fcfcde, 0x47c7397447c534ac, 0x47a79342475ed383, 0x47569c68473f95d1, 0x471fa9a746e38d39, 0x46cb6bc94686b3a1, 0x468575dd4684a43a, 0x462f429d45cca784, 0x45bab89344f4f515, 0x44d8bebd448563f0, 0x4469af414455ec37, 0x44398185440c5929], fw [0x6851fd0467efbc6b, 0x67c6e3ba67b895da, 0x67643f40671cbca5, 0x6694db1e66657822, 0x6651277965f682df, 0x65a4cec6658aecd1, 0x6527370e6517d309, 0x64b529596477cf54, 0x63f2746463cf9202, 0x6394274062e394d0, 0x62b44ceb6287f893, 0x626d855c626c65e6, 0x626681ff622db6ce, 0x60d8126f60ca0b82, 0x60ac0c05609a7630, 0x6015739c6012d28d, 0x5ff2e6635f6688d7, 0x5ef8768d5e9fe440, 0x5e8df54f5e3f4b5f, 0x5d7e4aba5d3cebfd, 0x5cdf95e55c7351d8, 0x5c4b8cd85bf05ba5, 0x5be2533a5ad0435f, 0x5accd3025a04c226, 0x59fcc2c859ac34cb, 0x59a4d6045980683e, 0x574a4673570e2470, 0x5692d6c756344b5a, 0x561df6fe55d69961, 0x55d2c00955977e8e, 0x55744792552f8718, 0x551ac21554973bab], fw [0x7a436fcc7a2b2f3e, 0x799d483e796553a7, 0x796019bb7912e1fc, 0x78b4744878a8a75f, 0x78a1aafd7850aec9, 0x7794446377802c96, 0x7754cd2d77238983, 0x7700894f76dee750, 0x7689ca79765ae0ef, 0x7651877676516015, 0x75dd140075a567af, 0x7586b7567577ef8e, 0x756bb867752c21d6, 0x751ec994745f4b18, 0x740d8ca973e57524, 0x732edc7a72cfff84, 0x72abf7bf71538ae0, 0x6fc155b06f666144, 0x6f5f98196f37f5ac, 0x6f3019696f0ab2e2, 0x6ecdd7a06e9d430a, 0x6dc469946dac6aa6, 0x6cd477306cb9e78c, 0x6c432c426c083565, 0x6bdb176a6b06a27a, 0x6b05b99c6afd9c51, 0x6ae8ec146a3de145, 0x6a2d9cc66999d721, 0x6973a4d0694b76fe, 0x6926b21868ac2643, 0x689e40f2686b60c7, 0x6867f1ca68599bbb], fw [0x8db3c8868d98a9b1, 0x8d711d3f8d02e486, 0x8cf9156f8cf7b3af, 0x8ce0c9658cb8b1e0, 0x8c3b9f0f8bf52e43, 0x8babee6c8b7d25f6, 0x8adc77af8a2aa7c0, 0x8a0b818389d6dff3, 0x87f1b95187ddef9e, 0x87574194871c382b, 0x86e0ac09865e97ad, 0x8583bfdd8518aa17, 0x851668fe850e676f, 0x850a267c84db7221, 0x84ac2a3c83d9df36, 0x82fd257082dc4c81, 0x828a937b8272f198, 0x826dead6826d13dd, 0x824e59448246e18c, 0x81f9400181b53e98, 0x81346ddf80c2f927, 0x808e7c62808bd296, 0x801662e37f5bab3f, 0x7f0a6b107e8e9bd2, 0x7e780b827e304f0c, 0x7dfaf8b17dfa73ca, 0x7deb0fc57dc79a87, 0x7db679187d4b0c10, 0x7d40b27c7d2d2d4a, 0x7bed53bf7b8789a7, 0x7b4193bb7b40c218, 0x7b113f417b00f38a], fw [0x9daca9b89d9e7d2b, 0x9d7f66f89d55d439, 0x9caeeb339c978add, 0x9c93e8929bf06d27, 0x9b9919fa9b219600, 0x9a4dc6db9a470aaf, 0x9a2f25229a11db64, 0x99dbb64c99d3f0e7, 0x99501273990a08a0, 0x98c1a3fc9850451e, 0x97bf188c97bad5be, 0x97a9cf6797a416d7, 0x979ed4c9977d6430, 0x973fde45973a76a9, 0x96d60a6d9689b5d4, 0x9636855895e7b106, 0x95d205a095ca417b, 0x94f1b7b694b70cab, 0x94262c939414d077, 0x93cb417893b4946b, 0x93931a72933a4526, 0x931159f792a9df0a, 0x92271a1491e61eb8, 0x91d2fb9891a093fb, 0x9187b1049118470c, 0x91002f1990f51e3d, 0x90cdb19a909e7118, 0x9087eaa7907c47c7, 0x907a1bbb902809e9, 0x8f87dc6d8f2e1dab, 0x8f2945a48e3ef523, 0x8df9dac88ddbd77b], fw [0xae432346ae217185, 0xae1c3799addd0282, 0xad71cde9ad116296, 0xac87d127ac32e7ca, 0xac237654ac10eb0b, 0xabe496b3abb3f478, 0xab9b052eab45e857, 0xab147d25aa8f4a95, 0xaa42d534aa27d645, 0xaa0380e8a9eeb006, 0xa9e83fb4a9d36bd5, 0xa9c85af9a9a6f340, 0xa9918c10a971add4, 0xa91b68f6a8a19302, 0xa7792670a7024a5a, 0xa6d82c60a6cd1784, 0xa68cb97ba5a82af8, 0xa57fad46a545d40f, 0xa516b0cba4c86aff, 0xa496d0fda47d738e, 0xa436a23ca3f4138a, 0xa3c6d0c0a386fa61, 0xa35960e8a305170a, 0xa29322daa25fd9e9, 0xa211921da20ea36d, 0xa15e1711a118368f, 0xa10c8740a0c4f60d, 0xa0b7c6a1a02a7e50, 0x9fc2c0589fb9ba2f, 0x9fb5f4469f7a84bf, 0x9e11e4c09e0794dc, 0x9de2cff69de1a42b], fw [0xc0fcf9fec0f7bced, 0xc0cfa0a1c0680c4a, 0xc04c632cbff1be92, 0xbfd67269bfd5a7e2, 0xbf98958dbf888a3c, 0xbe7b67b4bde9ed87, 0xbd50b04abd421344, 0xbccf13a4bcc75046, 0xbc9a0d7cbc68c10f, 0xbbd853c6bbcbce38, 0xbba64e2dbb6fc6b3, 0xbaed641cba819693, 0xba738e28ba4f2310, 0xba419b96ba3fddbb, 0xb8f3b240b895fd14, 0xb88cf6ebb82c018f, 0xb7cd54b2b7b616fd, 0xb754e217b749df17, 0xb6dad198b6c65869, 0xb6b60cb2b646c88b, 0xb62910f5b5b5d5b6, 0xb54a9a40b508a981, 0xb44a5ba9b3e09e93, 0xb3ded836b3d250d6, 0xb32970bcb2d042f0, 0xb2a72da3b15ee5d4, 0xb1357723b0f42d7f, 0xb0721185b027f025, 0xb0131b01af5320ff, 0xaeb88e18ae9d7e37, 0xae9baea4ae966077, 0xae85512eae467247], fw [0xd1500670d14e5771, 0xd0c4dcc0d0ac8b05, 0xd07d5a91cfb09d03, 0xcf8701c2cf66f41a, 0xcf1a0547ce1dd6fc, 0xcdf3cf0ecddbe63d, 0xcdc9309acdbbf842, 0xcd592a47cd1df554, 0xccb0583accabc70f, 0xcc1fb396cc02ee23, 0xcb134647cb052c8e, 0xca997053c9eb0f1e, 0xc9b15552c98ed73f, 0xc96a6585c94d7d06, 0xc92b551cc8ea6b87, 0xc8bed7b4c7ab467a, 0xc719af03c7131738, 0xc704f9f8c6f4ae41, 0xc6e337f2c6b03f3e, 0xc6af69f7c68f1976, 0xc66ca7edc63e67f5, 0xc5bc4cf7c562a1b6, 0xc54f1a9cc531c975, 0xc52f513ac4f7b127, 0xc4f6b310c4e427c7, 0xc4873134c46e41ea, 0xc46d6593c3fe25e6, 0xc3e7b9e1c3471c0a, 0xc31611f0c2fb1301, 0xc248c438c1c20bf8, 0xc1ba9da9c1b5334d, 0xc1b3d18dc174cfbe], fw [0xe0ee00b8e0df9432, 0xe0dbe7bce0bd3e26, 0xe09c7c65e07e8336, 0xe06209ebe00e9eee, 0xdfef12d8df3fe4a9, 0xdf2e5f18df11a4b1, 0xdf0e3e29de8f89b3, 0xde759149de225758, 0xde028df6ddc8ab34, 0xddc4b28fdd7a2ae7, 0xdd6be4cddd40a24f, 0xdd3cbca3dc45b8cc, 0xdbbe6838db48d759, 0xdb36cd6bdb15a09f, 0xda9e991fda8dda65, 0xda887009d9d2cea9, 0xd9caf9a9d9b09834, 0xd9a17be8d93862d5, 0xd8a8e49ed86bd249, 0xd8209a46d81b8f57, 0xd729e076d6a720ec, 0xd66fdd78d6584385, 0xd6155000d5d69e08, 0xd5d4546dd5ca22d8, 0xd53bfdcbd49f0af4, 0xd436a29dd426c2b5, 0xd4262897d3fcf355, 0xd354d34fd346cae4, 0xd3131a77d30e1daf, 0xd2eff44cd2bc0502, 0xd28c2cebd268c796, 0xd211f217d16b0911], fw [0xf1a862d5f1a29629, 0xf1541840f13b19f8, 0xf0626c0bf053117a, 0xf031cee9f00e2c46, 0xeffd1d32efa981fa, 0xef431a34ef2fac06, 0xef2b8041ef10c125, 0xeefdb974eeb7dce0, 0xeea79129ee734eeb, 0xee5df7daee216846, 0xedafd01eed666c87, 0xecd03011ec80c3f5, 0xec7234dbec18351f, 0xeb5f69a7eb3c0452, 0xeb31e471eb2380e4, 0xeafb6acceae52ed3, 0xea92f083ea3e45cd, 0xe971b4e9e935fe81, 0xe91f5e78e89cbc71, 0xe88e6eb4e888f238, 0xe83a30d6e776be45, 0xe73b6c91e6edef51, 0xe6a1140de69c6d56, 0xe65cef7de61b03b2, 0xe525e5a0e4f2f052, 0xe4d570bde4d17818, 0xe414facbe40c1083, 0xe3f4daf3e3d8694a, 0xe3d06d79e36cad0f, 0xe3527e55e2ff4124, 0xe284920ee25a7f0e, 0xe1bda843e17ff9ea], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffc12c0d, 0xff8212d3fefe8c25, 0xfeee406efed4bc69, 0xfe4af51dfe3b298a, 0xfe0a0b1afdf9225c, 0xfdc20c73fdba51e5, 0xfd35b257fce83787, 0xfcc817affcb98d76, 0xfc676458fc340ea2, 0xfc2bf90dfc25bb11, 0xfb6b87d5fb28c5cb, 0xfb230c76fadcfe12, 0xf9eb6f18f9b2d0ee, 0xf93546a7f9298371, 0xf8ba43c4f89fe7fe, 0xf8019bd4f71af1cf, 0xf6c69198f6615081, 0xf652cce6f64d67a3, 0xf63b0a55f5d4de84, 0xf597124af58d171e, 0xf5801474f550fcdd, 0xf4f7a34ef49f1e60, 0xf491a4f4f46b1b86, 0xf41c1415f3b9fc21, 0xf3b7ac5df34b4e26, 0xf3484799f2a60b65, 0xf2780716f26b57b8, 0xf26a8900f20b9f91, 0xf1fe3122f1b5b7c7]]
def HTl5 : List ℕ := [fw [0x7264b4207211267, 0x70df6a106fc6f01, 0x6f6b8ee06700872, 0x66550c80655e601, 0x632096206135b61, 0x60ed657060923a3, 0x5f9408205e9b243, 0x5bb59a005b35fb7, 0x539fd8d052035d6, 0x50fea1f050c21c6, 0x4d2947f04cbc3bd, 0x44df88404431393, 0x43661570435501a, 0x42311fd0420dabe, 0x3fe3aa903f52e64, 0x3dfe2da03c67ef5, 0x35701c90316e224, 0x30fd18f02c5023f, 0x2bf8f4402a99921, 0x2854e7d02789219, 0x278162502607729, 0x2393ca80233345f, 0x1c1b9ac01bbaa7d, 0x1889d2601791ea4, 0x151a67a012fc315, 0x10f28e7010a6591, 0x107d14300a1cda6, 0x8c235f0088b2a5, 0x7d62540071b606, 0x6698b300616a4f, 0x4c33560028434b, 0x1630260003a4dd], fw [0xd519b230d2e7b51, 0xcffe6ac0cea1f47, 0xce850df0cd7ad3a, 0xcd454500cd0bb84, 0xcc62d500cb811bd, 0xcb79b8c0c9b1820, 0xc8dd5240c5b41db, 0xc57cddb0bf1c7bf, 0xbb2306b0bb22fc4, 0xb9b7b250b8a87cd, 0xb5e81ec0b55fb14, 0xb2bfb5b0b1c70b0, 0xb0724070afd30f4, 0xaf482590af1e28b, 0xaf1394c0ae436a2, 0xad16de30abd1290, 0xabac36f0a9f22de, 0xa8fd9f30a84d53e, 0xa83f16c0a7d4eaa, 0xa4b53420a314062, 0xa2bff0c0a1fcb82, 0xa09ab5109efc44b, 0x9a3b737099dbd25, 0x97063c8096af609, 0x95df35f09338227, 0x8dd5bdc08b91138, 0x89439e40819fea2, 0x802e8c707f25614, 0x7dc294407da3abc, 0x7c9b73307ace15f, 0x7acdb0a07808d07, 0x76f661407633edb], fw [0x12e62c5012c5d801, 0x12beabd912bb4548, 0x12b3db0f12b1edd3, 0x12aaf9911299d485, 0x1290998f12865d61, 0x125b4508122b2926, 0x12273ab9120741dc, 0x1202d6b311f28afc, 0x11b72c1c11b5355c, 0x11b27c0011ae649a, 0x11a843f7118a6d39, 0x1170329311596ac5, 0x1113914211105399, 0x110007e2109ed0bf, 0x10963bb71091ac6b, 0x100ed9e5100bd44d, 0xfe5ca430fe18088, 0xfda925e0fd18f3f, 0xfb95afd0fb8be2a, 0xfb144180faa4c8a, 0xf9fea5c0f73ab11, 0xf611fc80f602676, 0xf5a181d0f503b4b, 0xf3919440f2b63f7, 0xef5e5660ed035bb, 0xeb337300eaf82e4, 0xe6c39440e6b3e03, 0xe35cf3d0e2fc78f, 0xe0df6350df480b8, 0xdcfa9640dc44460, 0xdbc05df0da5645f, 0xd9fc34c0d780b02], fw [0x1a91a6381a644cdb, 0x1a3a519c1a378920, 0x19e265a319af06c9, 0x195bef6119519387, 0x190e38e918fb8007, 0x18de099818d118ae, 0x18c3aef418ac415a, 0x1880a5d81865d6bb, 0x185e9000185aa9e4, 0x183136a3182962fe, 0x17d9c46f17d72336, 0x17d4836817d43339, 0x17c6d77f17c4e8d5, 0x17a9aa5e1794c59f, 0x176ab82a1751e631, 0x16edccd316ec4c2e, 0x16d0a6f516a7d595, 0x166cf7631651fd4a, 0x160b35bb15ef6a00, 0x15bffcb9156f7f28, 0x156a0f1015695d21, 0x15678990154afc83, 0x153aa11914e87068, 0x14d4f6f114bb944c, 0x14a71e6614a4bd7f, 0x148a6fdf147e405f, 0x146d650a14044bb9, 0x13e4009213cb5b80, 0x13b6fddf139b3768, 0x1388dadf13687fd9, 0x13622d25131dd0cc, 0x1302f23512fd5cfc], fw [0x20801e1b207d7607, 0x20702cd2203a282f, 0x202196ec20068451, 0x1ff043671feeb5f5, 0x1fe1335d1fda87ba, 0x1fd7b6d71fc63b12, 0x1fb788af1fadb4f6, 0x1f8667391f6ed34e, 0x1f3fa3201ef7ea2c, 0x1edba7991e8d0307, 0x1e8ae4d41e869c73, 0x1e3c87201e141064, 0x1e04f92c1df0ac7a, 0x1de7b5831de2955d, 0x1ddd4d3a1dc4c369, 0x1dc2b12c1dad08bc, 0x1d9351461d72f1e3, 0x1d59917a1d56af50, 0x1d5350ef1d390a2c, 0x1d34ba261d24fbcb, 0x1d032aac1cf64eb9, 0x1cf4177a1cdb9850, 0x1ca7f71f1c93e4f5, 0x1c62cc061c4d61a1, 0x1c3f1da31c32dc28, 0x1c0e04d41bf319a0, 0x1bd07e381bc47daa, 0x1b847b661b7ba6b5, 0x1b5bb0231b588b39, 0x1b5375631b4bced5, 0x1b08eaa91b07b360, 0x1ac508861ab7d02e], fw [0x26dfb7d326cd17c4, 0x26c7bd7426c2b072, 0x26a2e620264b47be, 0x26343ac12617aa19, 0x25ea50bc25d7a8ac, 0x25c0aa7525b32c5f, 0x25add21425a7910c, 0x258216862578ee8b, 0x256346b52546d481, 0x2540a4ea250f2f5d, 0x2508d6b724fb7d15, 0x24c5047b249c0b5a, 0x249394892478a8f6, 0x2428b0962410148d, 0x23ff3817239d1d7a, 0x239bb4d923904f4c, 0x23725f9a236bb564, 0x235811fa23572e28, 0x23508b662338d62a, 0x232f6cce23119861, 0x23047d1e22fef522, 0x22d9c93222d19bc5, 0x22af0d8c2293a63f, 0x227d43112272b9fc, 0x2235c83e2206bee3, 0x21b09898218c4df4, 0x216776a02160e13c, 0x2112eb172105d1f0, 0x2105bee220fa3452, 0x20f8cb4120c592d0, 0x20c1cdb320ad7778, 0x209cf3ef208f12f9], fw [0x2df213c92dd7a7bf, 0x2dd357b92dd2bd83, 0x2dc5887b2d9c0e5a, 0x2d8d50822d5c05e1, 0x2d40dc452d3634c0, 0x2d2ff4d52d2c1ed9, 0x2d2210512d211056, 0x2d1d3f752d199390, 0x2d137a8e2d07b986, 0x2cebff342cea4dc5, 0x2c7cab412c4fd608, 0x2c32d9502bceab65, 0x2bc02c102bb4dc31, 0x2ba7883c2b87052e, 0x2b82af7b2b50948b, 0x2b307eca2b2f1b88, 0x2b2e8e952b0eeac9, 0x2afe65e22ae94194, 0x2ae00de42adcee53, 0x2ab0ee892aa542f7, 0x2a3c32572a175b03, 0x29df4e3329c1ca5d, 0x29699afd2958bb12, 0x29428dc72930027e, 0x290c81b428d5ba7d, 0x28c8b7d328b62c8a, 0x2895ede42867e88e, 0x2848f3b5283ed64b, 0x283b64d5282d54d9, 0x27efad2727c92222, 0x27977faf27744715, 0x2746edb82746add2], fw [0x34dc411734d24e04, 0x34c6565c34bfc2bb, 0x3491188d34885f61, 0x3440b80c3410c249, 0x3408b82c34011c1c, 0x33840a4e33481558, 0x333243d233064b0a, 0x32fc77fc32d6adf5, 0x32ccf1993293bc3f, 0x328f2253326956f4, 0x3232d65c3224d043, 0x3204e07a31b14654, 0x31a4556a3176e194, 0x316071cc31506ab2, 0x3147ccdf31332413, 0x3110d2b73104735f, 0x30d52b3530d438e2, 0x30d1562b30b28af9, 0x307e55b63047378c, 0x3040c5b430369bf7, 0x302a5d5f300e1acc, 0x2ffb19522ff1f318, 0x2fde40b32fd76cb0, 0x2fa3e3b12f8664b1, 0x2f64d1bd2f4c6f22, 0x2f40341f2f253a06, 0x2ede72772edb24b3, 0x2ecbd79f2ec2a6bc, 0x2eba146b2e933975, 0x2e6bafd52e639d37, 0x2e614ebf2e489ace, 0x2df8bddd2df82f0d], fw [0x3cae73f23c7d44cb, 0x3c6ef1953c5cff96, 0x3c3062183beb678a, 0x3be4d51d3bb93529, 0x3ba4d8813b9762bc, 0x3b24a4393b230127, 0x3b18012e3b068b32, 0x3ad4b4a63a9ac5c4, 0x3a3e1b513a12b4fa, 0x39dc53b439cc07fd, 0x39b53af8398eb25d, 0x3987e19b39037a7f, 0x38adc47638a89da7, 0x389afacb388c4a2b, 0x384403d5383f3248, 0x3810c07537fe79f0, 0x37f742b837cb26e8, 0x37bf8f3037a4c674, 0x3799617037801a52, 0x377a816f3765b6ff, 0x374d281236e74d20, 0x36d9643036bdc092, 0x36a5d8943695ede8, 0x3671773d36462e9f, 0x3644bb04362cce36, 0x360cf47e35d66768, 0x35afec4735aed50c, 0x35a7744a35994b83, 0x3597058c3582fd6a, 0x35788ec1354a896b, 0x3543851b353b3e93, 0x352b182434f1e260], fw [0x43345af5432265d8, 0x431fbaca430f6f13, 0x4300295042db646a, 0x42d4e93a42b05e49, 0x4290a340427bec60, 0x42618e76422fc6f4, 0x4213ce9d420db901, 0x41ea992f41e19563, 0x41bee1f441b815bc, 0x41ac404641a8f739, 0x419bf48f4199b4fd, 0x41896946411d096d, 0x4118ba3b410bfe92, 0x40eb16db40e3bcf9, 0x40c2e9e3406f2ba7, 0x401a2a74400c63dd, 0x3fb0a0373fae0069, 0x3fa054803f71c330, 0x3f5b95333f4bf7d1, 0x3f3f9f233f2b6332, 0x3f0253b83ecc855b, 0x3ec5c92f3ebd8d78, 0x3e93e7313e90b15c, 0x3e86691b3e839b05, 0x3e2a5cf43e1a113d, 0x3e08295d3deac4f9, 0x3dbf9a0b3d9ac2b7, 0x3d9979ba3d7bb23c, 0x3d4f8eb43d247984, 0x3d2303663d0cfe3c, 0x3cfbed523cf0bba9, 0x3ce12f3f3cbdf098], fw [0x49e40f7349b4bbd7, 0x4999292a498a309c, 0x497d0ac2495f021a, 0x49519272493a5e3d, 0x492baf1c491b0aa4, 0x49158f7d491302f5, 0x4908733e48eca7fe, 0x48c52fd44882b241, 0x485edfc648563f17, 0x47ff589047f4198e, 0x47da181f47d0ee75, 0x479f145b473f95d1, 0x473eec9147348b7b, 0x4731002f47231c7d, 0x471fa9a746fad253, 0x46f6dc5b46e35897, 0x46cb6bc946a5fa3f, 0x46695262466461d5, 0x4637e91645f26acf, 0x45e9af4e45e6b74a, 0x45cca78445bab893, 0x452cf99344f6c66e, 0x44bf15e144bb54cc, 0x44b24ea344a1e821, 0x448dad1d44876751, 0x447c024d446d61f6, 0x4454bce4442fc8ef, 0x4423d147440c5929, 0x43e781d543d3c0c7, 0x43a34178438c5399, 0x4388797143842b45, 0x435b065543577d19], fw [0x506c9e2c506a94c1, 0x505a1e2a50409944, 0x5038f3bb502064ce, 0x4fe520934f90fd4e, 0x4f8c26814f4dc416, 0x4f206ab94f17f7c0, 0x4f1267d14f1065cb, 0x4ef3a6fe4e6b24a7, 0x4e54c1bf4e2cebda, 0x4e13fd6a4dfe54e0, 0x4dfb5b184dee2c47, 0x4dde28ea4dca7ca1, 0x4dc780d34dc31717, 0x4db181304da58ac0, 0x4d9c0fa54d9a2776, 0x4d923b664d7fccd2, 0x4d7deabd4d6a1d13, 0x4d6455494d3cc3b6, 0x4d1c3d434d0cba88, 0x4ce3ff054cc87a95, 0x4c664d9b4c47d70c, 0x4c37992c4c1c33bd, 0x4be1ec9d4bda8d8c, 0x4bd8cc7f4bd53039, 0x4bb834964ba9eab1, 0x4ba02e554b9c5672, 0x4b3c93b04aeb42ef, 0x4a6bc7074a590ba2, 0x4a56c0124a2b9d06, 0x4a258e8b4a23a76e, 0x4a1058144a0f453f, 0x4a09eb8d49f45b2a], fw [0x5763052f5748ec9a, 0x5741fbe756fd99b0, 0x56f62d6656f1e61c, 0x56ed4df956d3afd0, 0x567810285678084a, 0x566cb67656106f5f, 0x559564015581b0ae, 0x554bc36f552c4ab0, 0x550bff89550971d6, 0x5505afa755059bda, 0x54ac614554a4db78, 0x548c71e55472abdf, 0x543bc3c75439820b, 0x542af12c53fbc0fe, 0x53ec781353e6aad0, 0x53d9ecca53d2f888, 0x53847e945360822f, 0x5348480353475f56, 0x532f40d3531a05f9, 0x5309cf0a53089889, 0x52ec55f652b26c30, 0x52902047527fe0c3, 0x527ebff85261ef19, 0x525b1e57524dee31, 0x5239f9fc521e10c5, 0x5215af5851f0d804, 0x514ef43451496425, 0x5136d8dc511c0ac8, 0x51174091510dc93a, 0x51097f7f50f156c9, 0x50af377e50a70b81, 0x50a234d4509399a2], fw [0x5e44304f5e00364f, 0x5dfeaba55dde78ad, 0x5dc586a45d8e9188, 0x5d8929c05d84d5b1, 0x5d59c0bd5d581140, 0x5d5356d65d520bc2, 0x5d409eb25d3ba3d5, 0x5d2681955d24066c, 0x5d1958bd5d0305ab, 0x5cdf95e55cbabe91, 0x5cabcb055c73cdcc, 0x5c68d94f5c5f9055, 0x5c4c13325c4b8cd8, 0x5c3f43615bc616ab, 0x5b895eac5b4516e9, 0x5b34cb325adb772e, 0x5ad3c7f75ab4d21f, 0x5aa7cf755aa66e9a, 0x5a5c1c9459fcc2c8, 0x59d412d259d03662, 0x59c71028599ac413, 0x5967482a5939eecd, 0x59340d36592a77e9, 0x5906eaaa58c91a29, 0x58bcc4965892b721, 0x5883dcf358813d25, 0x5873913c58704ba4, 0x5857d2b758373ace, 0x581f348d5815cbca, 0x57a951a257a64d87, 0x579fc217579905eb, 0x5795e710576ef496], fw [0x65d5833565bbd3e4, 0x6585c3806541fdf0, 0x6527370e64e67b3d, 0x64ca38aa64b84e43, 0x64ac093b649a5e91, 0x6477cf546444976d, 0x642c7c1563d8ce43, 0x63c4e48b636d4e65, 0x6363cf6d636037fa, 0x632c473663209fff, 0x62e394d062d8978f, 0x62cf397d62b44ceb, 0x62ae31a76291d86b, 0x628f75976289773f, 0x6287f8936281a659, 0x626d855c625d6d58, 0x6257b9e36236a6f5, 0x622db6ce621920e5, 0x620d9af961ed91c7, 0x61e83cb761e73a85, 0x61a81d12618dd4c3, 0x60f1b21760eef72e, 0x60e479bf60aba118, 0x609d78bd6046944d, 0x602d45156011ee8e, 0x5fe1de1a5fc99583, 0x5fb799155fb69553, 0x5f990c315f850957, 0x5f6c229c5f4c0820, 0x5f38722f5f379e91, 0x5f1eb5285f1c9ad9, 0x5f00b1a25ec533e6], fw [0x6b61f6726aea4c93, 0x6ae907076ae8ec14, 0x6ae23ac86ac414c0, 0x6abe76106ab4e16b, 0x6a99a08d6a556961, 0x69ef478469edde8c, 0x69e9896f69e73602, 0x69df36c669dcbc3b, 0x69cebec869a03db1, 0x69985ef5698e6be2, 0x6985bd476982743a, 0x697571906973a4d0, 0x6970c471694b7a2c, 0x693dd17d693725da, 0x68e7d17d68c7ea78, 0x68bd39fa689769b8, 0x686774f7682100d2, 0x67f3a77567efbc6b, 0x67e3b62c67dd36c8, 0x67b895da678a7052, 0x677346b56750cf4c, 0x674b4031672574d2, 0x66e25ca866e21b4c, 0x66cf900366b165a6, 0x66a9b105669db95d, 0x669abd8f66930da8, 0x667d64f0667559ca, 0x666d64326653a851, 0x6653098e66512779, 0x66383670661c8faa, 0x6610007265ff6bd4, 0x65f682df65f05161], fw [0x72c1c50e729a4ce4, 0x726826827257cf51, 0x724c78897241ab59, 0x722c7256720d2b89, 0x71ed2b5f719c53d2, 0x7177673e714c4b47, 0x7144b570712b0f73, 0x7119d95370ec7ff6, 0x70e006257072ba81, 0x70683316704c31fd, 0x7046704a6feaa5b3, 0x6fc522d86fb7d2bd, 0x6f9204c76f5b989b, 0x6f56e3a26f4b4ce4, 0x6f46eedc6f301969, 0x6f26a2256f0b4215, 0x6f0a70346efbc1c2, 0x6e7c30136e7be0b4, 0x6dd726966dbc9ee5, 0x6d854eb66d5d2370, 0x6d29352a6cfe2de8, 0x6ccefdba6cc3d27b, 0x6cb9e78c6ca3daee, 0x6c866c046c69b4e1, 0x6c67aa346c60e452, 0x6c557f4e6c4ec379, 0x6c432c426c369f4d, 0x6c2e39e56c1b84bf, 0x6c0b49186c0945f0, 0x6bf6b2486bdbd545, 0x6bdbcc666bd4ed85, 0x6b9e7fa56b823d12], fw [0x7922e1267917f8dd, 0x7912e1fc790ca5d7, 0x78f587c978f325df, 0x78ee0aa878ecc1ab, 0x78b47448787c94a4, 0x78742f1d786c48ed, 0x77de83b677d07828, 0x77bdecdf77a538ee, 0x7768b1de7754cd2d, 0x7751ca0d773d7c48, 0x773c4611772f5ba3, 0x770a868b76ebe4d2, 0x76d6d40376d1e861, 0x76ccb8627698c360, 0x7690b097768f052e, 0x767018ae76685e24, 0x765c667c765ae0ef, 0x7658126d764eae0d, 0x764966ed7625487e, 0x761dcdf3760ee091, 0x75f7432875d4d819, 0x757f07c1756bb867, 0x754b31197546e113, 0x75439b40752b4985, 0x751ec9947512801d, 0x748377fc745f888e, 0x744e94d674337029, 0x73e5752473c4fd85, 0x73af282473a704b3, 0x739dca9c7379ab56, 0x7375ae85734ccf3a, 0x731b119672fe4537], fw [0x7fe58c6f7fb58beb, 0x7fa760cd7fa465eb, 0x7f7cf3ce7f7cedc1, 0x7f3a702e7f2a8ff7, 0x7ef8bc7a7ecb631d, 0x7e87b6447e2eec24, 0x7e23ec497e17a227, 0x7dedb6ad7dc04420, 0x7db9b7f97db67918, 0x7d9d75667d73bb1d, 0x7d700cdd7d6d9b4d, 0x7d1afda47d17f961, 0x7d125cf57cda7dd8, 0x7cccd7787caa493f, 0x7ca16d3b7c6d86c4, 0x7c3374b67c2cc913, 0x7c298fb97c214d66, 0x7c12ff0c7bc5f514, 0x7b8789a77b816e63, 0x7b62b2537b4193bb, 0x7b40c2187b2d0b86, 0x7b01485a7af8153b, 0x7af406f47aec5da1, 0x7acce8e17ac7eae8, 0x7abb79737aad1006, 0x7aa5cd2c7a9f3fc2, 0x7a9edb4d7a7c2891, 0x7a7b59ce7a6d70d7, 0x7a0b0ac079e9f1a8, 0x79e822d479d5c36d, 0x79867bcb79575a52, 0x793fa285792f7190], fw [0x86da2ea386988442, 0x86678a9b860b1212, 0x8605820386043ab6, 0x85d828a685d0467a, 0x85c9e718855e52b2, 0x853907c18534210e, 0x85318e418528bc0a, 0x851668fe85163c08, 0x8509dc0984e3ddd2, 0x84dc82ac84b875f8, 0x84a82a4184a5f0f5, 0x849296568465aa42, 0x8435332e84346aea, 0x8398d8e2837b92f7, 0x8338f1d48328a61d, 0x831f9e9282e909b8, 0x82e47fbb82bf04c6, 0x82ba72be829a46c8, 0x826b9bb18261a89e, 0x8258fa03824e5944, 0x8248ae4c822981f0, 0x8204dac481eae8da, 0x81b54a3c819bd068, 0x819ab3388142296b, 0x811c2d50810e7dff, 0x8103f4ea81016494, 0x80f79c1480f3b70a, 0x80c8537780c2551f, 0x80b6fcac80a9c632, 0x80a8cce0807af1ef, 0x806efaf780416bcd, 0x801e7ced7ff8b18e], fw [0x8e118e698e0d647a, 0x8df60cab8de40571, 0x8dd207e98dab7270, 0x8d95737a8d9550e5, 0x8d8c670f8d8b6dbd, 0x8d8a88028d870328, 0x8d707f088d623521, 0x8d21d1928cf4d825, 0x8cd1e9a88cd09eae, 0x8cb8b1e08ca4568d, 0x8c6492a78c2d4948, 0x8c200bf68bc8697b, 0x8bb24b448bae7a63, 0x8b8304268b625f73, 0x8b4ff7fd8b342628, 0x8b1398268a99c232, 0x8a89011d8a615f6c, 0x89ef131589c1b9b8, 0x89bfbcb2897b4e63, 0x89503698894d18c6, 0x890d8f3f890a9e89, 0x88c4e77988a895f1, 0x888acf0388654183, 0x884b12c98822674f, 0x88194d5f88079ca8, 0x87f1b95187ef7a5a, 0x87d13cd587cefe7e, 0x87cdf936879aa3b4, 0x8776af5d875ec96e, 0x875741948754a332, 0x87540497872fb78f, 0x870eb64186f617da], fw [0x94ce7daa94a2166e, 0x949931d0949173a1, 0x947d4491945599d7, 0x9441273594395704, 0x942a9cc69428407a, 0x93f64de893dad306, 0x93d78f6793c743b0, 0x93b4946b93ab1aa8, 0x9389ee1093831d4e, 0x92e6db9392c28408, 0x92ad061192a86492, 0x91f61de291f02e4a, 0x91dfe29391c8c485, 0x91c67eaf91694ecb, 0x9168db969167e8e3, 0x914863c59133b64f, 0x9124f72d91205d41, 0x91002f19909e7118, 0x905bf3bf90528200, 0x903ff6b7900647cb, 0x8fddc3478fc0fff5, 0x8fbf218e8f92413f, 0x8f74390a8f63ed53, 0x8f43c5e78f3b9ae0, 0x8f2b4f298f2653d7, 0x8efd7eab8efd2938, 0x8eceef708ebb984d, 0x8eb4c79f8ea814d5, 0x8e9f55ba8e8c5440, 0x8e832e068e7189a0, 0x8e56e1f18e3ef523, 0x8e2366088e16d7fc], fw [0x9aa2ca2d9a98e8b4, 0x9a8e134d9a78a8e8, 0x9a4df4e99a470aaf, 0x9a2abbbb9a25f58a, 0x9a1837439a0bd59e, 0x99fed2f499d731a6, 0x99d3f0e799c222bb, 0x99abdbea99a93c1c, 0x999b90339986f76a, 0x9900b54b98fd8f6b, 0x98c104e298c1039e, 0x9888c8a798815294, 0x9838baa198357c24, 0x982ea7ee981fed4b, 0x9818aeb9980e186a, 0x97ff12f697fdccb3, 0x979e9fd99794b56d, 0x976c08a7974b05e3, 0x973fde4597324080, 0x970c27a896fd204a, 0x96f8adc596f6c596, 0x96dc6af296d53ec3, 0x96b4115896a9afa5, 0x96a35863969961d6, 0x9678807e9633ae6c, 0x962b9dcb962518b5, 0x95f9b68b95f0301c, 0x95aee14295929e6f, 0x95765a289561b5a1, 0x955c87b0954320f3, 0x9536a0719502b22b, 0x94fbee3c94f3562c], fw [0xa04e843ca023cb1d, 0xa0215a3fa006407b, 0x9ff906da9fc95496, 0x9fc2c0589fb9ba2f, 0x9fad6b5f9fa9f529, 0x9fa66a719fa50b13, 0x9f7465bf9f55be6b, 0x9f204e299f115ce9, 0x9ee4038c9ed8bebf, 0x9eba51949eab6562, 0x9e9b74199e9b54a4, 0x9e689da99e654c96, 0x9e6239fa9e540d52, 0x9e41db259e318f6e, 0x9e2660479e15c96a, 0x9e0794dc9e02fe1e, 0x9de2cff69de2bd88, 0x9d9a1a959d878f4c, 0x9d5642089d180ae5, 0x9d08ed5b9cf02ea6, 0x9ca97f1d9c9fd40a, 0x9c99644b9c7f88e3, 0x9c66e3d19c6536a9, 0x9c3a46879c2f9f70, 0x9c2195999c10ae43, 0x9c0ced2a9bfdf03a, 0x9bbd4f509ba215ac, 0x9b9e7a869b9e392a, 0x9b99b04f9b924182, 0x9b81f6979b6d8384, 0x9b4f2b869b4681e2, 0x9b2196009abb89b2], fw [0xa713ed2fa6f01ab4, 0xa6e173d1a6dfd4f2, 0xa6c94967a6aea9e2, 0xa6addba1a68fbb6b, 0xa680a48ca6779a07, 0xa661894ea65fecf3, 0xa6086925a5fdd9bc, 0xa5f49b19a5b1d8a0, 0xa5abf96ba5a3db6a, 0xa57fd07da56cedc1, 0xa516b0cba4a63b95, 0xa4858800a480c7ca, 0xa47aea3ca4306617, 0xa4271c2da4030cba, 0xa3f4138aa3e75726, 0xa3c6d0c0a37d4aa5, 0xa3784675a36cfeee, 0xa34c0610a3438991, 0xa33599f0a2ed15ed, 0xa2e660cba2b94037, 0xa2968ceda294f674, 0xa27dedf4a278bcc3, 0xa24e8648a21cdf4c, 0xa20fa512a1e487c1, 0xa1cc2a28a1b470d7, 0xa18d5229a18c1e64, 0xa17ff059a17bd2ad, 0xa15ff8cca14a2031, 0xa0dad964a0b4c548, 0xa0a47991a080a0af, 0xa0795a0da06de070, 0xa05f9d88a05e7e76], fw [0xad1463f1ad03d43c, 0xacfb7d36ac8c9606, 0xac7e5764ac60a798, 0xac237654ac10eb0b, 0xac0de7ebac02ef06, 0xabfe9f00abee768b, 0xabec13b7abea4e57, 0xab9b052eab44dad7, 0xab290476ab17467b, 0xab12439eab04bb32, 0xaaaa7331aaa24734, 0xaa9d7087aa87a4a8, 0xaa4e5037aa4c20e9, 0xaa3b259faa2d9160, 0xaa27d645aa02fef1, 0xa9f833e9a9ee50fe, 0xa9eb58a3a9de57c5, 0xa9d2cf83a9bc5e6c, 0xa9611b21a948ffc9, 0xa93fe922a91ba66c, 0xa91b68f6a90aed4b, 0xa8f5aa51a8e7fb00, 0xa8a1c6e9a8a19302, 0xa87cbbaea84775c6, 0xa8372a0fa8058cc4, 0xa7b42c43a7ab3c49, 0xa7956329a78ed509, 0xa77de2eca766b679, 0xa75f90fca75c8de1, 0xa75b49c5a75670cf, 0xa7566ac2a741468c, 0xa737ff69a72a1ead], fw [0xb57e7995b565e410, 0xb564eabeb54a9a40, 0xb4e029e6b4be9492, 0xb4aa1410b4a1aa4d, 0xb471b742b47175e6, 0xb4395288b4226842, 0xb3d2bb91b35fc634, 0xb35c8127b343d422, 0xb3352a80b32f48e9, 0xb31a6e84b2fcdbd1, 0xb2f4fd15b2ed1527, 0xb2eb73ffb2eb0a02, 0xb2e25b67b2df125a, 0xb2d20fb0b2a72da3, 0xb27c61feb2627e1e, 0xb2530e6ab21f7ba8, 0xb20500c4b1dc3163, 0xb1d041a9b1a1893a, 0xb15d8b19b15a7543, 0xb0f32a07b0f16919, 0xb08212f2b067f229, 0xb051e927b0248fca, 0xafca0252afa87b7f, 0xaf659fccaf38466f, 0xaeff8029aeeb7649, 0xaede6730aeda5868, 0xaea0cc86ae59e29b, 0xae4996e4ae217185, 0xae0987faadf6fcb1, 0xadef7c95addeff04, 0xadd5eee7adb1a5a7, 0xad891f77ad50814d], fw [0xbcd56b3dbcceba96, 0xbcbbf8a3bca96d5a, 0xbc8d141ebc56c192, 0xbc068ac9bbeb4d8a, 0xbbd61dd0bbab4fa7, 0xbb9ab72dbb4bf97f, 0xbadcaddabac05894, 0xbaa05a3eba87ad93, 0xba738e28ba491e16, 0xba3fddbbba333588, 0xb9cd550db9a8d01d, 0xb9a73b07b9a44d1b, 0xb99ffbb0b99447e4, 0xb9940960b968641a, 0xb9675e4fb95d29b6, 0xb9434875b93a1551, 0xb90d3350b8ed5782, 0xb8a9330db89d640d, 0xb895fd14b87d31e5, 0xb87b53b6b83f6c02, 0xb82bff01b7e499a5, 0xb7dbbc70b7b74048, 0xb78d0b5bb75e2f0d, 0xb74d4775b72ec1c6, 0xb7260950b71fcd9e, 0xb71f421fb71517e1, 0xb70ed0c1b704cc2a, 0xb6a706b8b637b2c5, 0xb62289ffb5effc29, 0xb5e71df1b5da2788, 0xb5d336d5b5bd8272, 0xb5b21d6eb5933d6d], fw [0xc2fb1301c2e432ee, 0xc2d63badc2b875ad, 0xc27f7f46c267904e, 0xc25225e9c23edd00, 0xc1eee328c1d54280, 0xc1c5fe53c1b5334d, 0xc1905bf9c174cfbe, 0xc160746bc14ff86a, 0xc1494cc7c1467be4, 0xc12b7097c120b085, 0xc10cd329c0f7bced, 0xc0e14d0bc0d9e8f6, 0xc0b19aa3c09a1a68, 0xc0689fe5c066af39, 0xc0511fa8c04a6ca6, 0xc04882f2c03f2204, 0xc0296cbfbfed73e4, 0xbfeb8d14bfe729eb, 0xbfc4fc44bfb4b08d, 0xbfa6050dbf98958d, 0xbf7bcdd8bf73be39, 0xbf301d8fbf0bbd81, 0xbf021653bee5a4a9, 0xbee1b6f0bedba5e1, 0xbec8733cbec7d7d5, 0xbec5745dbe4a5d5d, 0xbe2e2746be16bc2c, 0xbe01da55bdfe7148, 0xbdf7067abdc9ad1d, 0xbd5e72afbd540486, 0xbd4e26f8bd43f370, 0xbcebac76bcd64976], fw [0xc76923efc75915c9, 0xc7350e46c6e337f2, 0xc6b23bc0c69be3eb, 0xc68f1976c684e263, 0xc674f11ac66e71b6, 0xc65c5c33c65c2005, 0xc654a5f3c650bb01, 0xc63c00e1c63bcac8, 0xc625b5f5c624f974, 0xc60b4899c60481a3, 0xc5f3a527c5efd42d, 0xc5eaa04ec5e31c8f, 0xc5dc7b1fc5bc4cf7, 0xc59870ecc59775a3, 0xc5739796c56f9d2c, 0xc55fd2c2c55d3225, 0xc52f513ac5229334, 0xc51b9ef2c518119d, 0xc50e9fdec4f6b310, 0xc4e427c7c4e198d5, 0xc4e124a7c4d9dca8, 0xc4bd8b13c4b01d1e, 0xc477e73dc46d6593, 0xc463305dc45ead3f, 0xc450a514c44060d2, 0xc3fb129ac3e271b5, 0xc3dabf37c3c987b1, 0xc3babc24c3939aa8, 0xc380f8fac37dafed, 0xc377b62bc370ad43, 0xc35b7398c35ae164, 0xc336578ac3121216], fw [0xd0ba0e18d07b43ea, 0xd036ccc3d01909a6, 0xcfd013cccfb19ac4, 0xcf7a4374cf66f41a, 0xcf622023cf418290, 0xcf391081cf34c6c6, 0xcebaf0d2ce90bf2e, 0xce823f9bce69386c, 0xce3920ccce38277a, 0xce32504ccde1b493, 0xcdd32372cdc9309a, 0xcdbc7436cd9c7d03, 0xcd8a5449cd7d50cc, 0xcd74e709cd3f555c, 0xcd3d7072cd327b7e, 0xcd0c8f44ccbb30d4, 0xcc530b04cc3f564b, 0xcc3302f0cc2e1c26, 0xcc140804cbee5e5e, 0xcbab1419cb8465c7, 0xcb843c58cb4972ea, 0xcb264b26cae7bba9, 0xcaaf8fdcca997053, 0xca60930aca393959, 0xca2fba93ca137800, 0xca056b00c9db5d8b, 0xc9d0edeec95e7234, 0xc9554faec8e6baa4, 0xc8b325abc888e0a6, 0xc828013dc814662c, 0xc80b832bc7b437cb, 0xc7b1a3ecc7ab467a], fw [0xd71d9a19d715366f, 0xd6e80bddd6d8fd2a, 0xd6bdfe68d69ce9d9, 0xd699dd31d66fdd78, 0xd654cf46d64f562a, 0xd6411311d6359d89, 0xd62cc268d600f4ad, 0xd5ffdd9ad5e304fb, 0xd5d4546dd5c130c7, 0xd5bee932d5a8a7f9, 0xd57de919d575227f, 0xd529fe4ed50ee964, 0xd4dfe8fbd4c74489, 0xd4776444d4661307, 0xd4470a44d43bb6a6, 0xd3fcf355d3dc6c07, 0xd3d81c01d3c0ab48, 0xd3939550d38fbda1, 0xd373353cd35eb7b2, 0xd35791f7d34bb135, 0xd33746d0d31e57d8, 0xd31e1cd9d30368a2, 0xd2f0c37cd2d7ec83, 0xd2a1e920d2816f89, 0xd27f97c4d273386c, 0xd268c796d267461c, 0xd2563873d243fc85, 0xd211f217d20d520d, 0xd2053411d1fe3fcf, 0xd1ac4c84d16b0911, 0xd15a881ad0ff3bbd, 0xd0e72085d0ddb377], fw [0xddcc04b4ddc09af2, 0xdd9dc555dd941495, 0xdd84de9add81fb84, 0xdd6b42eadd57f696, 0xdd4b23f9dccda60f, 0xdc8c6dd1dc75503f, 0xdc4af2e7dc2eb054, 0xdc1f2228dbbe6838, 0xdbb8e04fdbb085ef, 0xdbac3892db4b18c1, 0xdb48d759db3acd0a, 0xdb1c0ad1daff309d, 0xdaf6a6a8dac48703, 0xda9f1513da821970, 0xda81954dda33b127, 0xd9fb2bedd9f3ed41, 0xd9d2cea9d9b489c7, 0xd9adf755d9ad25b2, 0xd9a18287d9952316, 0xd984d75fd97f8582, 0xd973a9acd962e5eb, 0xd938d876d93862d5, 0xd93776f6d937081a, 0xd8d47c0cd8c850a0, 0xd8c69ed0d8bbed1f, 0xd818366dd7ecac3c, 0xd7e8f260d7e89540, 0xd7dfcc26d7d84f96, 0xd7d0e962d7a933cb, 0xd79fb504d79f23f8, 0xd77f4596d752d31e, 0xd752aacbd720d7e2], fw [0xe49575a4e4917938, 0xe4885f4de47e1a7d, 0xe457a283e43cd0d9, 0xe414facbe3ff1495, 0xe3f586d4e3e6956d, 0xe3bcf56be382cc98, 0xe37518c0e36cad0f, 0xe3527e55e34b724b, 0xe2f6e530e2f668f3, 0xe2e3958ae2e14669, 0xe2c5a5d8e29bc459, 0xe257c35ce2148912, 0xe1b0d980e17c8b6b, 0xe1334c1de12bec55, 0xe127c56fe11cc576, 0xe103ded6e0f1538d, 0xe0df9432e0d56a56, 0xe0babcdee0ba7143, 0xe0a65047e0967004, 0xe0348e3ce031dce3, 0xe018d90edfd36459, 0xdf88d64adf598e65, 0xdf482dd6df2e5f18, 0xdf2d3a0ddf0d0314, 0xdf083ec7ded9777d, 0xded7be5fdeafb7db, 0xde9fbf13de8f89b3, 0xde6bada8de5f504b, 0xde46d452de3227fe, 0xde1d38ffde1a7ac4, 0xde028df6ddfc0700, 0xdde1dc9addd6ca04], fw [0xeca2c957ec49b008, 0xec3cad5eec38e505, 0xec382a40ec183e16, 0xebf5f67eebf19494, 0xebd55ae3ebc40038, 0xeb632496eb621359, 0xeb29752feb23dff6, 0xeb2032e0eb1e69d7, 0xeae52ed3ead5f942, 0xeac53bf3eaac1a07, 0xea7f8940ea6b50f8, 0xe9d8850fe9b754c4, 0xe9b0f033e95f2906, 0xe93246f5e9069349, 0xe904ed98e8b6d400, 0xe8a84255e89cfc31, 0xe89cbc71e88e6eb4, 0xe87e69b9e87c35d4, 0xe869b1fde8521da4, 0xe81f7a6de8189f05, 0xe8184f39e8080382, 0xe7f1485ee7d326e2, 0xe7d0cf84e7b8e69e, 0xe79e7945e78e2d8e, 0xe782ffc0e774b806, 0xe6b45a24e61b03b2, 0xe60de486e5c3a52e, 0xe5ad86f7e59e8dfc, 0xe5698b4ae55d7646, 0xe5157b5de4fad74a, 0xe4fa6483e4c19b1a, 0xe4abc9a6e4a83797], fw [0xf21b28fef21a908d, 0xf21288b2f210f9e1, 0xf20a44d6f20109c4, 0xf1fe3122f1d0e0a1, 0xf1c80614f1c40b0e, 0xf199db8cf1781681, 0xf1622ae4f13b19f8, 0xf115bdacf0f85bfd, 0xf0da810cf0d07a76, 0xf0b9c235f0b308e2, 0xf0a4261ef097b948, 0xf082e627f07c7087, 0xf0708b4ff057b99d, 0xf0250d89efbc8b13, 0xefac39e6efa981fa, 0xef6c92b3ef5b0702, 0xef3e5ca6ef2fac06, 0xef0efce3ef0ad4b2, 0xef08ec83eeffff24, 0xeefdeddeeefdb974, 0xeeee91dfeeb641b7, 0xeead5046eeab88c3, 0xee9d5221ee937a5d, 0xee91bd99ee3c62e8, 0xee237c2dee15ecfa, 0xee157de2ee140e76, 0xede3b1d5edd7885c, 0xedc9512eedafd01e, 0xed82a940ed773886, 0xed394fc3ece81cdf, 0xece6d8a2ecd03011, 0xecafa8c3ecab58bd], fw [0xf978185bf934051b, 0xf9298371f91f4e3b, 0xf905199ff8df3f3f, 0xf8d62a95f8b73078, 0xf8a6a115f894e48f, 0xf881b973f860ab29, 0xf8575cabf8405481, 0xf83d16d8f82ccb21, 0xf8010ab4f7f27568, 0xf7e60392f7db7b83, 0xf73b9d24f71e6d26, 0xf7128d82f70e43c7, 0xf6f8be4ef6edb780, 0xf6df8f73f6cf5f82, 0xf6cf43bcf67270b2, 0xf6553840f63e7fa6, 0xf60828ddf5e93426, 0xf599b639f594ec02, 0xf5801474f54a6739, 0xf5167d79f50bf87f, 0xf50b31e2f5021b4a, 0xf4bc96e6f47f754e, 0xf4775d96f45b1b03, 0xf455ec11f3fe2241, 0xf3f2f08ff3ed8505, 0xf3ec3b6df3eb5936, 0xf3c7db5ff397c3bf, 0xf384911af382b868, 0xf379f85df2a60b65, 0xf28acfd5f2836dbd, 0xf230b7d7f2238c5f, 0xf220f805f21dfc8b], fw [0xfef39abefecafe1c, 0xfec188defec0d0cf, 0xfeaebb89fe977b69, 0xfe92cb79fe7625ef, 0xfe750fecfe4af51d, 0xfe261dc9fe1a9012, 0xfe155157fe10d3b6, 0xfe05a0adfdfe486d, 0xfdfe2ba6fde8b819, 0xfdd4620afdcda13f, 0xfd83adf4fd68b260, 0xfd002455fcb79b35, 0xfcb47beafc962060, 0xfc944ccffc73f876, 0xfc676458fc54b4d4, 0xfc4f3390fc44cf59, 0xfc428d04fc1533a7, 0xfbd180befbc904ee, 0xfbc781a6fbb7331e, 0xfb9a2849fb98e294, 0xfb7a7e14fb5b347f, 0xfb310ef8fb28c5cb, 0xfb10c3d1faf81ebf, 0xfac380bcfaa8b3da, 0xfa9cb579fa8ef064, 0xfa5192c4fa2fb574, 0xf9fadef4f9f00232, 0xf9eb6f18f9deb112, 0xf9d7bcd0f9c92c84, 0xf9c697c4f9b2d0ee, 0xf9a8a712f9a530dc, 0xf995fa86f98df99a], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffd4faaa, 0xffc82e55ff6d70b2, 0xff6b24f4ff4c9a49, 0xff4b917dfef55737]]
def HTl6 : List ℕ := [fw [0x192cbc3318d118ae, 0x184563ae183136a3, 0x180c5f4f176a6ffd, 0x16d7357716d0a6f5, 0x166cf76315ef6a00, 0x15bffcb915651392, 0x1429e61113d247af, 0x1302f23512beabd9, 0x112f33c11101da64, 0xf2ffdbd0eee7691, 0xe8700560e0d2a62, 0xdf480b80d780b02, 0xcd454500c4b62a3, 0xc1e09460b2bfb5b, 0xabd12900a9f22de, 0xa7d4eaa0a7a4b8a, 0xa3140620992f305, 0x9467b8e09338227, 0x8dd5bdc08b91138, 0x89439e4086f6290, 0x7fb68ae07f25614, 0x7da3abc07ace15f, 0x7880a0b06e0d12b, 0x6a0b18605bb59a0, 0x527d6ed04befa02, 0x474ccc4042311fd, 0x409936602f74019, 0x2854e7d027d6a25, 0x2789219026f7059, 0x203943101d1b8d6, 0x1a45f7901920fe2, 0x181c42b010f28e7], fw [0x34d24e043491188d, 0x33caa51733ba5960, 0x33aa0da93384e8b4, 0x32d6adf532d276a6, 0x32ccf199326956f4, 0x3224d04331914d90, 0x318abb773110d2b7, 0x30730a092e614ebf, 0x2df82f0d2dd2bd83, 0x2da12a652d29c1ec, 0x2d2754712d137a8e, 0x2c4dbcfe2bceab65, 0x2afe16772ad0bd1a, 0x2a8440832a56e726, 0x2a3c325729ea15d6, 0x2858ccd927efad27, 0x2746edb826f0b2d5, 0x26e0671e26cd17c4, 0x26c7eae82653706e, 0x25ea50bc2428b096, 0x23fbac4123725f9a, 0x22d19bc521e419ca, 0x21c88566218c4df4, 0x216776a020f8cb41, 0x20d3f3ed20801e1b, 0x1fec9b681fda87ba, 0x1ef7ea2c1dc2b12c, 0x1d72f1e31d59917a, 0x1cdb98501b60f298, 0x1b50a6e11ae71ca4, 0x1ad6d0ed1ab84c22, 0x1a16c09319519387], fw [0x511c0ac8510b5486, 0x51097f7f50af377e, 0x50a234d45038519c, 0x4f91021e4f4dc416, 0x4f23c8ca4f206ab9, 0x4e31fc094e226f46, 0x4d9a27764d7fccd2, 0x4d3cc3b64c268ddb, 0x4b54807e493a5e3d, 0x46e35897466461d5, 0x460adce445fa912d, 0x446d61f6442fc8ef, 0x440c592943e781d5, 0x4367c8f643577d3f, 0x433a6f99432a23e2, 0x40dad6b14096cd9e, 0x40751957401cf7aa, 0x3fb0a0373fae0069, 0x3fa054803f892915, 0x3f4bf7d13ed57a46, 0x3ec5c92f3e1a113d, 0x3d9979ba3d74a266, 0x3cae73f23c8d49e1, 0x3c686a9f3bc299e2, 0x39dc53b439cc07fd, 0x398eb25d3987e19b, 0x396715063938854a, 0x3930eaa237b647c4, 0x3765b6ff3758fa9b, 0x374d2812368dd6b4, 0x36607d573644bb04, 0x354560c9352b1824], fw [0x69e7360269de9142, 0x69985ef5698e6be2, 0x698d5e5e6985bd47, 0x6982743a69757190, 0x6929762a68bd39fa, 0x689da3fc68704a9f, 0x674b4031672574d2, 0x67009d7e666d6432, 0x661944f964e67b3d, 0x64ca38aa649a5e91, 0x62b44ceb62ae31a7, 0x628f759761e83cb7, 0x61a81d125fee2909, 0x5f990c315e91dcab, 0x5dfeaba55d84d5b1, 0x5d520bc25d2dec7d, 0x5d27f18d5d24066c, 0x5d14eab75cabcb05, 0x5c86f3b15b9f9b2c, 0x5ad3c7f75aa66e9a, 0x5a819746599a3ec1, 0x5939eecd5900801d, 0x58f034665857d2b7, 0x584b14b156f1e61c, 0x56e93e5d566cb676, 0x55d933c355a800c3, 0x557aa766542af12c, 0x530898895304ecd5, 0x52d7937852aa3a1b, 0x528730775215af58, 0x51f0d80451cf3fcd, 0x51bc00d251852a7a], fw [0x86da2ea38621d07d, 0x8605820385d828a6, 0x85b35152855e52b2, 0x85397b5e84dc82ac, 0x84cbf8cd84953957, 0x845222d98448fff9, 0x8270e6d182609b1a, 0x824e59448103f4ea, 0x803bf8d67ff8b18e, 0x7fc165327f652edb, 0x7f00d7f07ecb631d, 0x7e365b237ca1c83f, 0x7c2f14c67c1f1963, 0x7bc5f5147b8789a7, 0x7af406f4798c00d8, 0x795ea77b7922e126, 0x78f587c977bdf721, 0x76ebe4d276685e24, 0x7658126d75d647eb, 0x75d4d8197596f48f, 0x757f07c1756bb867, 0x74eb850e7379ab56, 0x734ccf3a72e628a3, 0x7279e23c712b0f73, 0x70ec7ff670e6f2d2, 0x6d444d546c60e452, 0x6c557f4e6c369f4d, 0x6c0945f06be46e9c, 0x6b61f6726b40b7ea, 0x6b3ef0e96afd1617, 0x6ae8ec146a556961, 0x6a07345269eedcf9], fw [0xa4030cbaa2d9c590, 0xa278bcc3a253e56f, 0xa2006b32a15ff8cc, 0xa0e9ae72a017a114, 0xa01314db9ff0b333, 0x9fa9f5299f896ddb, 0x9f2a21189eab6562, 0x9e41db259e318f6e, 0x9e1d03d19e17e2af, 0x9e0cb81a9d9e0cbb, 0x9d35ab4c9d255f95, 0x9c4acd939c0ced2a, 0x9c05dd549b9e7a86, 0x9b9e392a9b4f2b86, 0x9851bf37981fed4b, 0x97fb15f79794b56d, 0x96d53ec39670aaf5, 0x95f6d5019502b22b, 0x94b11e9e94412735, 0x9428407a931c10a1, 0x920e0ab091e0b153, 0x918c33879167e8e3, 0x9143118f9124f72d, 0x90a12dbf905bb90a, 0x8fa833af8f86d71c, 0x8f63ed538f24b7ff, 0x8ebccf0d8ebb984d, 0x8e8c54408e832e06, 0x8e56e1f18df60cab, 0x8bb24b448b753efd, 0x89c1b9b888a895f1, 0x8784672186f617da], fw [0xbffbffbdbfdb443e, 0xbe778153be4a27f6, 0xbdf6a352bdd9efcf, 0xbdc9ad1dbcd56b3d, 0xbc56c192bbc93b64, 0xbb182e9fbb1557cc, 0xbac05894bab89128, 0xba3ebb34b99ffbb0, 0xb912d234b8951eb3, 0xb85a65b2b82bff01, 0xb71517e1b704cc2a, 0xb6a706b8b681952e, 0xb6714977b5bd8272, 0xb565e410b564eabe, 0xb4a1aa4db09e84d2, 0xb08cf86eb08212f2, 0xb05d3b9eafa87b7f, 0xaf75e319af38466f, 0xaeda5d74aeca11bd, 0xae992867ae2c1696, 0xaddeff04adba27b0, 0xadb1a5a7ad8cce53, 0xacd2cf2baca575ce, 0xac93cbfcac8c9606, 0xac237654ac10eb0b, 0xac0de7ebaa3b259f, 0xaa27d645aa02fef1, 0xa9a7a2eca91ba66c, 0xa8a19302a7a6c1d7, 0xa77de2eca7566ac2, 0xa713ed2fa6086925, 0xa607bd56a47aea3c], fw [0xdac48703d9d2cea9, 0xd9cae273d9510c7f, 0xd937081ad7c58608, 0xd7a933cbd74bb014, 0xd6d8fd2ad6096726, 0xd5e304fbd529fe4e, 0xd4dfe8fbd4661307, 0xd4413bb3d43cb4ae, 0xd410387ad3fcf355, 0xd3dc6c07d3d81c01, 0xd359e32ed32243a7, 0xd31e57d8d311f7f0, 0xd2f0c37cd1ac4c84, 0xd12b9c56d117288b, 0xd0ddb377cf597aa8, 0xcf34c6c6cebaf0d2, 0xcbee5e5eca75a98a, 0xca447d3dc9e31aad, 0xc9554faec9218fb7, 0xc8c1ccfbc6b23bc0, 0xc684e263c674f11a, 0xc6485165c61eb90d, 0xc60481a3c5f15fb0, 0xc5dc7b1fc5bc4cf7, 0xc5b7a3cbc591d86c, 0xc5739796c50e9fde, 0xc5007586c377b62b, 0xc35b7398c352ded7, 0xc3369c44c2fb1301, 0xc26b8652c267904e, 0xc174cfbec160746b, 0xc120b085c11a9541], fw [0xf923859bf91f4e3b, 0xf8b73078f8581ead, 0xf83d16d8f82ccb21, 0xf73b9d24f7128d82, 0xf70e43c7f4b81d9b, 0xf4752be5f3f2f08f, 0xf3c7db5ff384911a, 0xf2dad5aff2acd059, 0xf2786141f23494f2, 0xf224493bf1781681, 0xf02f3887f01eecd0, 0xefd44c7def2fac06, 0xee237c2dedd050ed, 0xed394fc3ece81cdf, 0xecd03011ecc3458b, 0xeca5cd10ec3cad5e, 0xebdbed06eb632496, 0xe9285d5ee8ae876a, 0xe79e7945e78e2d8e, 0xe6a79dc0e627b5b4, 0xe5627b74e55aa2b0, 0xe4fe9556e49575a4, 0xe4448c40e3cab64c, 0xe3554645e312a5ac, 0xe2bf6786e2920e29, 0xe244ced3e1e8c678, 0xe11cc576e0df9432, 0xe0babcdedfd36459, 0xdf598e65df083ec7, 0xddfc0700dc5e4b6e, 0xdc4af2e7dbb77034, 0xdbaf171adbac3892], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffcc5c66, 0xff9f0309fec188de, 0xfe977b69fe1a9012, 0xfd809f2efcae3ebf, 0xfc9df308fc676458, 0xfc1533a7fbea7a8b, 0xfb9a2849fb310ef8, 0xfb10c3d1faf81ebf, 0xfa2fb574fa0ade20, 0xf9eb6f18f9deb112, 0xf9d7bcd0f9b2d0ee, 0xf9846e22f934051b]]
def HTl7 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffece81cdf, 0xe0df9432d4661307, 0xd3fcf355c377b62b, 0xb08212f2addeff04, 0xadb1a5a7aa27d645, 0x9e41db259e318f6e, 0x9167e8e385d828a6, 0x855e52b26c0945f0, 0x672574d262b44ceb, 0x5cabcb055aa66e9a, 0x5215af583d9979ba, 0x218c4df420f8cb41, 0x1951938708b91138, 0x89439e407ace15f]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 15
  | 5 => 39
  | 6 => 10
  | 7 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x6ca002ec
  | 3 => 0x1296c7d
  | 4 => fw [0xf1b5b7c7, 0xe17ff9ead16b0911, 0xc174cfbeae467247, 0x9de1a42b8ddbd77b, 0x7b00f38a68599bbb, 0x54973bab440c5929, 0x31f95a962164ab7d, 0x10fe9ab500a2cd10]
  | 5 => fw [0xfef55737, 0xf98df99af21dfc8b, 0xecab58bde4a83797, 0xddd6ca04d720d7e2, 0xd0ddb377c7ab467a, 0xc3121216bcd64976, 0xb5933d6dad50814d, 0xa72a1eada05e7e76, 0x9abb89b294f3562c, 0x8e16d7fc86f617da, 0x7ff8b18e792f7190, 0x72fe45376b823d12, 0x65f051615ec533e6, 0x576ef496509399a2, 0x49f45b2a43577d19, 0x3cbdf09834f1e260, 0x2df82f0d2746add2, 0x208f12f91ab7d02e, 0x12fd5cfc0d780b02, 0x7633edb0003a4dd]
  | 6 => fw [0xf934051bdbac3892, 0xc11a9541a47aea3c, 0x86f617da69eedcf9, 0x51852a7a352b1824, 0x19519387010f28e7]
  | 7 => 0x7ace15f
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | _ => 0
def PTl2 : List ℕ := [0x1202]
def PTl3 : List ℕ := [fw [0x9c, 0x231001621301fc22, 0xf23100bb2010, 0xa5203014a302028, 0x43320194201021e3, 0x3202dc3020090231]]
def PTl4 : List ℕ := [fw [0x8a22104f721006, 0xef7200090221034e, 0x24001bf232006a31, 0x26d241026b2410, 0x12a3010003212098, 0x2340007a00006102, 0x40106720007e203, 0x12341075210000, 0xc210007f3420228, 0x2020004341072a63, 0x2003b33100b42420, 0x533030008310063, 0x52210238231003b2, 0x2100f622100d3613, 0x27920403c110103, 0xc830201d124103c6, 0x7320075241017f23, 0x3a1100001e3000, 0x222408f2630030, 0x73400224103041e3, 0x2006b5341064d242, 0x17520302fd30200, 0x1900000170000365, 0x341019d202027920, 0x2014824300392400, 0x20224300c830301d, 0x820404c124008352, 0x208182400198340], fw [0x95330009423005, 0x5100032210304ae, 0x103062d202091631, 0x306204000b2130, 0x179240029663101a, 0x3100053623106b13, 0x4000112010939202, 0x497100002510300, 0xf6224050a301010d, 0x2320009341025620, 0x400d423007341020, 0x2532130138240001, 0x91010017102015e2, 0x40044e3400048330, 0x6c4240011120307, 0xd203002120102d3, 0x103083224000b820, 0x3024b63102b52410, 0x2bd10002ae21401f, 0x5203006234200d30, 0x10e10000a7224, 0x2be10302bd10304, 0xf233007926320102, 0x242085730200d834, 0x206b030200043010, 0x10024102a810302a, 0x3103029021401f82, 0x1302971030296102], fw [0x74230001324001, 0x6121003c11020549, 0x33203bb10303b510, 0x205f8b32047d1010, 0x1c220403ab10300b, 0x321203a310303a11, 0x3020824301b8000, 0x5233320061a1303, 0xbb10104942040105, 0x30307c4102024b63, 0x37f20200852210, 0x1b33400199b31019, 0x9000055ca1207203, 0x40008a2230078220, 0x2d9213038f22005, 0xd103018e3020199, 0x100050d100017920, 0x306db10003133400, 0x2bd1020062231008, 0x610100ac33101883, 0x42007a10102df632, 0x7f30202d022400, 0xba302005034203c1, 0x632006910100a334, 0x8f210002d72400, 0x14a2210159000019, 0xd242075fa0105fc2, 0x4002c31008fd203], fw [0x992210282b3202, 0x46220019910200a8, 0x3210197613019710, 0x1064d33000fc1000, 0x1f7340026c301028, 0x210001b433200523, 0x1005130205f9103, 0x271202090032002, 0x72342086e243019c, 0x203023a204009f20, 0x3047820401273100, 0x1a423002bd623015, 0x9613015910102443, 0x120843a1003bd303, 0x50e341021a34003, 0xa1612011922300fc, 0x603016f342097724, 0x5f8a3105de3400, 0x1902130207341015, 0x9a100133103029f7, 0x30010c34101f8330, 0x23224002b334001, 0x1d10200e721203aa, 0x2200282731004a24, 0x1db22406393400, 0x53334001f520403d, 0xc10300fc103007e2, 0x204d52040159610], fw [0x89214036724002, 0x6933003a37210680, 0x341005524104f721, 0x4035824002961000, 0x898340003033203c, 0x1100019c20400611, 0x1010e732024f332, 0x1fd34102d933003, 0xa6340072a7100072, 0x30205ce340050434, 0x2e100002bc2030, 0x2b92140671103082, 0xb601017320400196, 0x2101f110305a7240, 0x459340026133001, 0xf214023d21000e7, 0x303002431002bd00, 0xd1320068d2210, 0x2c63410135202067, 0xb330007624007ab2, 0x201962130073320, 0x2821007bd33001, 0xc010205ab20402e1, 0x100049710301b810, 0x10019100015e2300, 0x70824100a222106c, 0x1340018e34200a12, 0x200943340000e201], fw [0x78242008610302, 0xf110301f11010946, 0x340006d243047d63, 0x6224300bda020, 0x682230361341005, 0x52420069102004f3, 0x4202d31010051210, 0xd7212053b34000, 0xfc6230047313000d, 0x3100042301002432, 0xc922101112040, 0x3f2100781221045, 0x1340091534003a31, 0x19e72000aa213, 0x2a3101022124005, 0xf240010610100b9, 0x24001d5203008f22, 0x1001224300bd1000, 0x171030174201009, 0x301055c103065e2, 0x400ac2200063341, 0x16d101039622100, 0x68243006330105ba, 0x63103b5602024b10, 0x1007a621069a2400, 0x1432020054240013, 0x8231038130202272, 0x404b02040035221], fw [0x22b202061d24205, 0x40340019a2430355, 0x2210013302011223, 0x6bc100016ca120, 0x4372020470204011, 0xc202011d103089f7, 0x2005ca3400671101, 0x3b433000fd23100, 0xc332106e9240029d, 0x34005f810005a820, 0x30486240002b3210, 0x927240025120200f, 0x52230199632004f3, 0x1208301000290213, 0x631241017c34101, 0x6d100040c33005f4, 0x3400623103005721, 0x2021b34002f16030, 0x16d63201b620100b, 0x343047d10000a53, 0x40030334002c3a03, 0x571623010c33104, 0x7710001d62310004, 0x311008d220033d31, 0x30449a01007a1000, 0x92103055d632032, 0x6321074b241007c2, 0x4108c810003bc330], fw [0x25821304e234006, 0xbc63106881000267, 0x20401f1102069320, 0x401e8313029b2210, 0x68d22401f160307d, 0x4340053a22100cf2, 0x12049861006a3204, 0x10123002ff34001, 0xb8102024b621087d, 0x24006e9241053a24, 0x206d820303ea3400, 0x68d204019e10303a, 0xba13019910101fd3, 0x3106e333002e7213, 0x76203000e24004, 0x33340052da10000b, 0x22003e810102d220, 0x4001c23001742430, 0x116b0106bc10203d, 0x910305c220201b52, 0x13015b32000cf213, 0x81e242015323202, 0x1f2120163102052d, 0x7320503302003930, 0x200d310006352420, 0x622214028d342000, 0xf2010498000002c3, 0x30039d613039d101], fw [0x7cd103028510302, 0x82102026b343030e, 0x3410084341075263, 0x2026224203332130, 0xe7210025334200e, 0x2100555330024b6, 0x2002eb20201ce301, 0x674340087a34007, 0x1721402f161305bd, 0x204024b10303da24, 0x4121302df1010, 0x4803100138301023, 0x822105df10000497, 0x2000403410020231, 0x41f204023820402, 0x9d232024222002bb, 0x2400116b02034a24, 0x6c30201a31010, 0x57c31202be612055, 0x43400213242036d7, 0x2004c6312089e100, 0x373232020723200, 0x55231020234108a8, 0x2040025a31036a21, 0x2823104ae6300, 0x20e1030421340045, 0xe102029762104541, 0x305f02020317240], fw [0xfc721007322300, 0x72312061e34006ee, 0x2120981340057110, 0x3004124200013220, 0x32310085122302d, 0xf10000f410002f16, 0x12044b24007cd621, 0x40b100000b31005, 0x9b63006fb34001a6, 0x240002d242035e34, 0x3b570103813420, 0x491030175212003, 0xd30002df10307a92, 0x140768221002c331, 0x2a33202df61200, 0xd423207bc340014f, 0x3320781224016f33, 0x35a10004227200, 0x19102001430104f, 0x5310035a63103667, 0x1305d020200b4213, 0x79b34002d932006, 0xc13100659242082b, 0xa310342241012624, 0x50510202923010, 0x202300296103039, 0xa31002772420025a, 0x3000e02420781204], fw [0x82ba01025020204, 0xc220203d960303c6, 0x10303c1103070921, 0x4036671001002100, 0x10124006f0203029, 0xfb02074630104496, 0x3200e22210106102, 0x4f234000dc34004, 0x4f723038e34200fc, 0x102033e240014f23, 0x1036610001c0a210, 0x97334000f131200f, 0x4103086824100093, 0x104ad24100c4241, 0x10e713092220401, 0xd34200b6241036d, 0x10300b124000b024, 0x366103035d2430, 0x46f2040035220015, 0x83400350241062b6, 0x1004a234001ed241, 0x8332003e862100, 0x617020814632003f, 0x313077910003c610, 0x104ae100059b1010, 0x2857010350340032, 0x9204084020404722, 0x4002d7202007a102], fw [0x22224050d63104, 0x5124300222410462, 0x22107cf220003720, 0x20025102044f1030, 0xe324001a9332023, 0x9340001910300171, 0x1000a2420005241, 0x852630095720401, 0x9910304df2120427, 0x2230424342031d21, 0x90e34000f52100, 0x547230057a221049, 0xa220009a23007921, 0x3172020177332, 0x7ff340022473004, 0x7622104742210205, 0x2210061100016d10, 0x3003f330021b3300, 0x40b1030017100008, 0xc24101b8100069f3, 0x4000921010061b02, 0x4f213015b22103, 0xc610001e71010155, 0x21006c6340016372, 0x2ad30204f11000, 0x4721203c1612071, 0xe2210199710020b2, 0x303d91010038300], fw [0xb8312001960102, 0x5024007c1213059b, 0x63100d31030322a1, 0x2051522004e73300, 0x2ff330024b10204f, 0x1103015910201723, 0x3104b53300464303, 0xbd102044020404, 0x9420302383320220, 0x320009f20401a361, 0x2062d24000182040, 0x1b630204ba342030, 0x6203001763202827, 0x200548202008d221, 0x57222007f931000, 0x7c2310062321044f, 0x7200718102083424, 0x7a10307983400, 0x542420069103000, 0x2204004f24300142, 0x1201e124002a1312, 0x1cc34006a4a0305, 0x9231000412410002, 0x2030048310044f10, 0x4910201e71030, 0x47d1030852100081, 0xb203096634000691, 0x10e10201d2301], fw [0x12723101de21306, 0xf6223048630102f1, 0x101016122302a310, 0x440203087b3400, 0x1ca2020163103003, 0x920100f620400022, 0x21005823002c0243, 0x2bf242015910303, 0xb5b01061f24000df, 0x24005b3a03009f20, 0x10367221019f2040, 0x57f22000d6340016, 0x310105d723202233, 0x40013310201ce223, 0x2c130205f734000, 0xb4202072e20305b6, 0x342003b30202a310, 0x2016223401161030, 0x926320297102029, 0x531200cf20201061, 0x301432010086631, 0x8f204004721404, 0x8720404d52030096, 0x302051324102c3a2, 0x10413b2001682200, 0x38203002f232061, 0x932101e8210062c3, 0x21087210003c5302], fw [0x37e313012c2040, 0x27d103027c102003, 0xc243039f22008b93, 0x3000873410184204, 0x621103036610101, 0xdb231002d232036d, 0x731010a204007d22, 0x108f6341028d3020, 0x605231035a10300c, 0x42120061b32073e3, 0x200022010059201, 0x49731010f21008, 0xac34001b8103036c, 0x330048720301a310, 0x301f1100019e1020, 0xd37120776240009, 0x27010525340018e2, 0x41011d6320030302, 0x39d102071871001, 0x4214022410200d3, 0x10105a724100de33, 0x3234005c52200, 0x49b100175241039, 0xe2210160310017d1, 0x200611020171221]]
def PTl5 : List ℕ := [fw [0x102a42000770401, 0x87403000f2040227, 0x1020068a320228f2, 0xf072100bdb420, 0x862210058b4000e, 0x9621006e631018ee, 0x10001000001b7642, 0x6a621008f10100, 0x8e1020110604008d, 0x10200591010080b3, 0x101d164001244020, 0x31741000c00000a, 0x4203000c40000686, 0x31003ef100028710, 0xe8102000c40100, 0x29e3000a962400de, 0x100001ba14000900, 0x700001d01000, 0x95020163221010, 0xbb4000a7f2002183, 0x50000d3240092204, 0x124f2100a6b2100, 0x1dd25200b8, 0x604004631300f973, 0x148603010fb310, 0x7c252011d100007, 0xb25200a91010245f, 0x300606230182104], fw [0x80623012073001, 0x53210037a400029, 0x5030047340002700, 0x1071030075a320, 0xc3b32007e620017, 0x2b3100d960401466, 0x4004eb410001340, 0x3c620007262002, 0x1b713019c61301b7, 0x72000ff104002400, 0x1cb20500fd1010, 0x79634009d102009, 0xc10300f9104009b1, 0x300962420023000, 0x1012030014a1000, 0x7663400d2703019a, 0x3500021000017272, 0x3001f00000942210, 0x245020097102003, 0xef200124e3101b42, 0x32003662100f9731, 0x96103001560200, 0x1b00000072010018, 0x300001fa4001c310, 0x1600000f01040, 0x14b4101b7b30001, 0x13000168712019eb, 0x400123a30010b740], fw [0x20bb30010b72000, 0x3000000023230113, 0xa0200aa221000131, 0x2005172000422510, 0x74232002810101a, 0x735000ad10101177, 0x2011c713011b713, 0x27b12008d63400, 0x30503007710200ac, 0x1010172b410164b4, 0xce1001107410, 0x1ab1030124401008, 0x6205009ca3000a91, 0xa42240091223, 0xf872000a225301, 0xa6610012573000a7, 0xf31018e5010048f3, 0x10143b400023b210, 0x8561300bd634002, 0x1b40015fb3000a71, 0x200c3b0200a6103, 0xa4303018271000, 0x3510000392210092, 0x2030082643000b22, 0x1014660300477200, 0x29000009b710010, 0xb104004b10000b86, 0x1302007100028000], fw [0xb810300b610301, 0x4273000163300000, 0x1030115252018460, 0x3001af100023b400, 0x30f0300b3103003, 0xe000006ff31003e5, 0x30085a4001bd223, 0x3cb21011d10400, 0x19b300000b400168, 0x704009d643009c61, 0x400e5b31009b6420, 0x4d2400058614010, 0x3f21008eb3101e31, 0x1171040097641, 0x38000008710100, 0x37000014910001b7, 0x7400013220003500, 0x8072101b9b400, 0x756100117732006, 0x3f30011432100516, 0x24007fa420113104, 0x112321005674100, 0x30f02003a3210001, 0x3130117b4001dbb4, 0x242e200253a400, 0x18872001cb243013, 0x634000f0a4200b52, 0x500310000055b40], fw [0x1410300a962100, 0x6ff30005f10101f1, 0x20300b27040180b4, 0x159b30012e7420, 0xb30200e9b41002, 0x4e03012324100eeb, 0x201cf33200ca102, 0x182610004b00001, 0xbe3200029f320077, 0x72400c2253004aa2, 0x10136320004f2030, 0xe562401d0500014, 0x7a020200b3001496, 0x3004a00000a9a21, 0x9cb40004900000, 0x4800000e9b3100fd, 0x604004a60400c310, 0x3003761000b37030, 0xc10301d8603004, 0x700001d160300a96, 0x23000cf320048503, 0x68a0400a763100, 0xa664200bc101001c, 0xb300024f2300d570, 0x400023400021a400, 0x91010012321000, 0x710301c02230149a, 0x210009f130205100], fw [0x9f01005c00000, 0x29101013f72001c6, 0xf1000281040029f1, 0x20059b3200590000, 0xa0313004533000d, 0x3303010cb3000271, 0x3003ef300228f30, 0x77624004334002, 0x3820300d22120082, 0x100003231300f062, 0x300f610000cd2040, 0x182b200050a40016, 0xa20002410100532, 0x400d21030023103, 0x221030024f1300, 0x107030030f320021, 0x1010164b21006310, 0xbca40001f1040, 0x55b430238604000, 0x220301597300182a, 0x300131f0200eeb30, 0xd0103001c10400, 0x1b10200102010019, 0x10400ae6340009e0, 0x300ea64300aca210, 0x47740000f201001, 0x6104012b34300151, 0x401f4b300017321], fw [0xea103007060300, 0x6f5030044321007f, 0x10001b3610006aa2, 0x1007e240014ab020, 0x144332016574000e, 0x8104010f62001451, 0x400edb3000bd630, 0x1d230015210000, 0x6f4010097a400000, 0x721007a250005971, 0x6800000771000, 0xffb300113a40024, 0x8100013d21200012, 0x3000c3a4000c9643, 0x93b40002961000, 0x8e7400029f200164, 0xb4100e510400b320, 0x30209a0200630000, 0xc364100df252009, 0xf321007424001362, 0x5100bf63100bd631, 0x13425300bc63200, 0xbb631018ef2100e1, 0x10200de102011910, 0xff6120147a420, 0x19eb300016b1000f, 0x70400b520300b86, 0x14005ca41015ca40], fw [0xfd104007f00000, 0xf9102018e4030014, 0xb300007a120072a4, 0x101875000182a200, 0x1ba320029f30002, 0x450001a9a310200a, 0x4000803400028b21, 0x77000010834000, 0xf31030016b200145, 0xa40004010301a6a3, 0xf0103003e1020, 0x12b22100bf730005, 0xd34000d9714017db, 0x40003ef21003c104, 0xfd100007064000, 0x2771201b060300d2, 0x642006a1000036a3, 0x6130300db2310, 0xed102000cf31009, 0xbb3100ec102013fb, 0x4000381030024f01, 0x146104009674100, 0x37104004e62001f4, 0x740013732100c133, 0x3610400237210, 0x35101005734101b, 0x6040014713010cb, 0x400034340006f000], fw [0x16101019cb4001, 0x1010301527040085, 0x10001cc70300f9a4, 0x22a32000012120, 0x19832100a9604003, 0x8b400188620004f3, 0x300ea6410180b30, 0x193323016334300, 0x506210050102008c, 0xb210079610001332, 0xe972400107040, 0x68a02018ef10018, 0xea2000f310000991, 0x162b4000ae100, 0x1236410010a2100, 0xe5620010c10300f8, 0xa01018ee20000421, 0x40009f2100032030, 0x573320243640006, 0x93510107102004a1, 0x1015c1030049104, 0x82000004810201, 0x3f710007571000b8, 0x704004710100ad10, 0x10210301591040, 0x166a4100e1643004, 0x6340011d63202183, 0x400060a20000cf10], fw [0x1a5b4001a9a3000, 0x63613006310100a7, 0x503016e253010c72, 0x10241250021b1000, 0x63f13016c252011, 0xd102006d32300ff6, 0x130004323014da31, 0xfd63200c135000, 0x7fa13021824300f8, 0x632018ee23018e50, 0x20159a420116f230, 0x1743210173343003, 0x5a3100601030048f, 0x20005f102001d240, 0x5c6130019a3000, 0x5c10100f3642005b, 0x34000356230097a4, 0x1023d1000159b400, 0x14db410058b30005, 0x91040096a0200da3, 0x3102037030000b30, 0x7c343007b34000, 0x8da40006e632017d, 0x330017c340001af3, 0x2014760300eaa430, 0x1e1b4000a810000e, 0xe634005810300ed6, 0x34019d32300b8603], fw [0x72103015f34001, 0x7f33000d2b01004d, 0x3030240b40022625, 0x300ae000008db310, 0xac10000b1b4000a, 0x81020228e3001851, 0x301841040183104, 0x116e010238a0300, 0x47a21004a7040130, 0x60401b864000ce72, 0x7733001847310, 0x7010101a6a40008, 0x2a1201d124001cf2, 0x50010ba3100ad000, 0x6f102006e10100, 0x36a4000ac0000123, 0x102017c2310116e3, 0x6a10100091000, 0x24324000b3604010, 0x2a43003d31300bcb, 0x3000eda300068101, 0xd323010c64101, 0xb63200a90000063, 0xe30002b24000f9a3, 0x20029a10005c6100, 0xad60300ea221003, 0x3330010764100f02, 0x3007a2210254100], fw [0x223e0100aa35300, 0x422100043030087, 0x102008510300d010, 0x1019e741013f7400, 0x197130028b31008, 0x2103011c72000cea, 0x1000933300189252, 0xd9612001673000, 0xb3a020080103005f, 0x732003d221022d35, 0x5722100a43130, 0x208b30003ef32007, 0xf10101c1a4200453, 0x20011662300b2000, 0x245a0200b1b3200, 0x7e1010017210012d, 0x205024062001c350, 0x32303004d3130, 0x13010200b7323003, 0x8a4000096210037b, 0x4000d26140007613, 0x12b241007910400, 0x7710101b06210076, 0x1040180721000064, 0x300e1100005f7100, 0x1ba321000b205018, 0xc732009b34100bf1, 0x101456210072632], fw [0x27b42009d71000, 0xed60400966230145, 0x10100d0000009610, 0x200c3b3000d0b210, 0x95030069330001, 0x3213004d24100931, 0x40023b4101a9b41, 0x19d34000a032301, 0x65712005961401fb, 0xb4000a7f32011470, 0x30009e2000eaa210, 0xe81000011320002, 0x26430125642023a3, 0x40002162001d3b30, 0xa6b41005510001, 0x87e02000e243023b, 0x10000e56320036b3, 0x50a41004f3130, 0x208b40001c624015, 0x9623009ca40008d1, 0x4008c104010a612, 0x1b632013f10300, 0x1a63200196140016, 0x62400bfb43001561, 0x400bba3100516200, 0x6ff200014643006, 0xea40005d22000132, 0x12001b61201b9100], fw [0x188b3100f060400, 0x82210068a42009b, 0xa4100f9b30007c21, 0x3000524000477100, 0x1df6210130100005, 0x323000a910300013, 0x50001f10000a3302, 0x24e20000124100, 0x30100009b6200003, 0x30000071040085b4, 0x14f25200a7f120, 0xd220300c232101e, 0xdb31015a60401a82, 0x5301a725200d0a41, 0x262210030e2100, 0xf8741000631000ed, 0x630006820300f9b2, 0x1006ff2101481010, 0xdb33100d5b42006, 0xb20007e64000a03, 0x5001e9b400097100, 0x18ef31004d34000, 0x9b6230051a41009b, 0x102023b7030047b2, 0x633100991010, 0xc5020097612023, 0x26030030f3100971, 0x1006860401e6712], fw [0x17923200d062000, 0x1c62301fee100024, 0x1020019612007971, 0x2310401106240, 0x112200036221014, 0xa612001561301456, 0x23010130301edb21, 0xdb21200d335301, 0x3fa400072a4201c3, 0x103001b10400c3a3, 0x31000406430, 0x159a40000c500008, 0x7a32019e34000fc1, 0x1b73400030400, 0x10830300e5b4000, 0x3e63200f8a410010, 0x6210016103001224, 0x295020000b100, 0x3c6240009402019, 0x93200058100003e5, 0x47a400155221, 0x386430096a0301, 0xc6240027100002f, 0x2210010104000e22, 0x1b71401591030, 0x3662401b910400a, 0xc104002450300356, 0x31013f621010b730], fw [0xab330017560300, 0xe8a4000c41010058, 0x71400c3101011221, 0x301d040301d66030, 0x5064200bf102013, 0xfb300097a3100032, 0x201d660400bd101, 0x110a2101a4b4000, 0x6330002a24200dc, 0xa310052e1000bb10, 0x10160210010b7100, 0xa8b420096a42004, 0xc61401dfa2101fb7, 0x20002c3210085b02, 0x160610005172400, 0xb6104002910301d6, 0x10200a6b3000ff34, 0x11b74200281030, 0x168102005c710000, 0x76010166102007fa, 0x4300216240030502, 0x11bb3200f972100, 0xf0b4200042040147, 0x6340080b210052f2, 0x145a2100b21040, 0x30a020047621014, 0x661300b1104001b6, 0x10004c204004d203], fw [0x1b614011771201, 0xa463000d510001e3, 0x102001f102001333, 0xd51030037b210, 0x29400009cb30004, 0x84000029e320052f, 0x30010a10200da302, 0xdea40015a10000, 0x37103011da400162, 0x634001510000d010, 0x2020072000b3a030, 0x11c10001fbb30011, 0xb100005963400c32, 0x120047a3000c3612, 0x1a6b30011ba4200, 0x24e23000e32101e3, 0xa41017d1030027b2, 0x131f3000356240, 0x311030103e10003, 0xe501003010300597, 0x3200a7f300240b30, 0x13d703003332100, 0x5010000d0a2000bc, 0x340002f301005564, 0x101c3e0200244000, 0x23100145720008, 0xea4201012040207a, 0x200ee612008d721], fw [0x76713002873200, 0xa772000652210059, 0xb210049b2100a673, 0x17d72000a92210, 0xa5205003433100a, 0x4204021ea3200bf7, 0x32004a10201a6b40, 0x37b30004810301, 0x8d102003e40301a1, 0x321006e641004535, 0x4060300471040, 0x4523100fd70401c, 0x6e31004335000712, 0x5006a6310044242, 0x1ab61200e832100, 0x43241005fb3201c2, 0x10000e11030183a4, 0x30e3200de1030, 0x5cb410052501011, 0x6000011960401164, 0x101322030068641, 0x11020300f062100, 0x3c623011650200b3, 0x712010120500f833, 0x101666340107b400, 0xd91040180b21005, 0x2e32013d60400147, 0x12003f24001fef20], fw [0x59102005735100, 0x6c3210009e0101e3, 0x6040057243018362, 0x30009401012ab420, 0x12a0000048e30006, 0x3503005810400943, 0x13007e641001b710, 0x51623022872000, 0xed1040228e200201, 0x343004e621014710, 0x4ca040068a030, 0x6eb310055103022, 0x7730018063200721, 0x101c3e32001f721, 0x6d224003ee1001, 0x4310000766140052, 0x10200ea101005110, 0x4013110001f43400, 0x1b862000a6a4101f, 0xef300050103019e1, 0x301f62510126321, 0xe8103008710001, 0xfb104017d6410227, 0x610019c103004e10, 0x2007264300d0b300, 0x227b3001e6704001, 0x57030067221008db, 0x300024f03006e102], fw [0xc5212010f61000, 0x9c720000d223000e, 0x23001b3102000821, 0x1e610000681030, 0x5300008f102005, 0x1b01010e221008e1, 0x100f93400084221, 0x10a1040116f2100, 0x52e210228e120096, 0x100015261300f0a2, 0x100a672101071010, 0x18d634007eb2100d, 0x2a02010261301021, 0x10116f010093730, 0x8c62400bca4100, 0xff103005d35000fd, 0x102005d24100fa10, 0x1005c24100f81020, 0x13140200d0b40006, 0x102010421301421, 0x8c620005f103, 0x63f200209b0200, 0x90301004850101dd, 0x25000a1323000c40, 0x3008763200076040, 0x85643000d340002, 0x77200036710008c7, 0x21009b7200010602], fw [0x9a23201da22100, 0x3302006350200a7, 0xe3001c41020145a3, 0x12a61000a86410, 0x142b420000a3100f, 0x3a40012a6200119a, 0x30210323003c604, 0xc402013235301, 0xc3102000d240006f, 0x403003f203004e72, 0x3007ea4000401000, 0x3c703018fe02015, 0xcb40008ca3000094, 0x30029e310029401, 0x23e630007122100, 0xcc2400006230010f, 0x103010c610023260, 0x400c525101b91020, 0x9c624006e100006, 0xb251010710000f0a, 0x30024e210027b30, 0x80100006932100, 0x97240008b2430024, 0x4010069253006e10, 0x300f8a3100966420, 0x19c6240149240000, 0x7100013fa2101ae2, 0x3006a102006b321], fw [0x8f100013721300, 0xf8a4201651000045, 0x2300015a42001d33, 0x1571200807400, 0x14a30001fa30002, 0x4403008f103008e1, 0x301b824000a7500, 0xce20008c10100, 0x5f7340032203012d, 0x32301b6250012010, 0x400a522100a42210, 0x11f103005f73001d, 0xf320080b4000076, 0x20085101018ff02, 0x109b4001d110301, 0xd0101000ca310120, 0x610007fb43002172, 0x40032340014da420, 0xac634011d101000, 0xce31007c35300305, 0x1003c603007c242, 0x7b242008010200, 0x9f24301a6a410087, 0x614003a21000b110, 0x9bb4200161000, 0x7e1020057301005, 0x5732001971201161, 0x300043130010603], fw [0x9d10101a4a4001, 0x31f130048e320023, 0xb3200972410009f0, 0x3013b3400096b210, 0xbc6420048f21013, 0x1040096341001fb, 0x41000ce320013230, 0xc503011ca4200, 0x3a2230227b400049, 0xb4000e16040030f2, 0x10116f300200b400, 0x1c53030093720001, 0x9a2001d42030009e, 0x1300a75020009501, 0x4eb01009510400, 0x97b4000df2210159, 0x330007f73001dfa4, 0x159a300021a130, 0xb36420021723006, 0x9210008132100931, 0x300294020027a40, 0x1cb40015834000, 0x6ff0101a5b30017d, 0x624003ee20001ca4, 0x1001c721003e4020, 0x28b32000f241019, 0xd303005fb4100956, 0x301b86230013312], fw [0x6350000bfb3201, 0xbb3001197040047, 0xb3000aa32100bc33, 0xed230004ea010, 0xbbb310061203010, 0xba300028630024a6, 0x3006120400a4323, 0xa235200a421401, 0x137120045212018f, 0xf32024a60400a910, 0x200c91020048e310, 0x160a100002313000, 0x133200f3b4001f71, 0xca3001d1641, 0x1d0632000ce3000, 0x7f73200bd7320149, 0x62100c53500028b4, 0x201e610200e51000, 0x8d1000162a4000c, 0x3b400131e300027b, 0x3101572040037721, 0x18ff30010c62000, 0xac6020016721008c, 0xb40013fa30001832, 0x9962401b86030, 0xf9a4201c9634003, 0x402005b3030028b, 0x41009b2420155220], fw [0x10101ac10000, 0x63f1001681000117, 0xb3000ab323010ba4, 0xa873000de6430, 0x16b210038b32012, 0x5710000d2200037b, 0x41000132000f3640, 0x77b30001074301, 0x2a72101d0e30018f, 0x100022b330007510, 0x101486040060a300, 0x63240243a40000, 0x6220000910200071, 0x1010b3400029e12, 0x38703002950100, 0x38a3101c9a300049, 0x721010d231015134, 0xd62230048f300, 0x1431010000104001, 0x9a40003672001756, 0x40011da41012ab30, 0x3864000aa32300, 0xc823200ab251003e, 0x40100aa25100c722, 0x1000940001106210, 0x24e130024501003, 0x6b4001a3b0201f41, 0x300ac1020185704], fw [0xa43040049b4100, 0xf010000083210030, 0x5000116e2100bb23, 0x1002122000182200, 0x190603018f50300b, 0xda02002110200d2a, 0x3003e1000063e20, 0x25364000bf10300, 0xb925100bd10300bc, 0x103001c102006f40, 0x20096a210009e210, 0x1b1030010601003, 0xb221000c10100191, 0x10138b400049a43, 0xf223012ab4001, 0xe663400173420016, 0x1020013313020510, 0x2000c50100b32120, 0xdf25000a9603013, 0xb303001232400963, 0x1016d350014d623, 0x30401000634000, 0x29e100185b3100b3, 0x1010117a41006a60, 0x2014862101491020, 0x28a400063400023, 0xd6040052f100015a, 0x3200b11020010102], fw [0x1df100003222000, 0xf20302532400010, 0x604008260300d261, 0x30014a4100311040, 0xd325400bc740016, 0x410401cc10000b36, 0x30080a3000ff643, 0xd5102014964001, 0xc72400a97040024, 0xe010029403003173, 0x1006340300fa6410, 0x103e200048502003, 0x73100687040055b, 0x1200d210400a8b30, 0x2861001d3b4200, 0x47b4000b2603007f, 0xa1200357140051a3, 0x1006fe0100063230, 0xce10400fd713002, 0x44020103f300052e, 0x300015a020014a40, 0x19064000a520301, 0x87f0301fee3000e5, 0xb21003ee21003e50, 0x200e5232007f6320, 0xbd632012d204000, 0xe31000ce61300141, 0xc235100c2223], fw [0x14b200165b0201, 0xfd32400bd734001c, 0xa40007e100013635, 0x1f624006a6040, 0x1ba3500039251011, 0x1000070a0200401, 0x401a6b310103f10, 0x6fa21010f64300, 0x3e1030114721003b, 0x33200ea6200145b3, 0xd4323003c1020, 0x15604015fa40003, 0x2350006fe21004a7, 0x14005f63000b3713, 0xbf71001c963000, 0xa87120205a4200f9, 0x33000f8b32024061, 0xcf2100a13010, 0x1107240037102003, 0x40300cf32100361, 0x200e11040035103, 0x34324014571000, 0xde101005720300a8, 0xb400031601006f50, 0xb2102056430, 0x16a4000d0a40016, 0xf30301c960400295, 0x1021020032325], fw [0x521030036a2100, 0x511020021b210120, 0x6340050104004840, 0x300ab340004e1040, 0x19cb300074221011, 0x9203011960300527, 0x2000892300051740, 0x3f340000cf3000, 0x5fa2000156010037, 0xa3001232100187f1, 0x201b7b40005ca100, 0x3ee32004e720004, 0xb10100ce61401477, 0x1200ea621007fa02, 0x210204021920501, 0x23610004ea310063, 0xe130063501002310, 0x1c421000422210, 0x1c46100016b3001f, 0xd340020bb400233a, 0x4000491020103502, 0x1e7b41013870300, 0xcf2000471020183, 0xb4000f360301cc10, 0x3009764001b9b410, 0x50a30006c223018, 0x460400f86200009e, 0x230187f02017f101], fw [0x68712005910302, 0x4910001072410052, 0xf32002310101a534, 0x316030060b400, 0x17db300030e31002, 0x11000125b41010b1, 0x3007f6300027730, 0x1fee2000ffb4000, 0x7eb400014612011d, 0xb31007fb0200fd61, 0x4002d2500019b400, 0x2732000fe353004, 0xf24000b430201e91, 0x4533100ad604, 0xf8341004840100, 0x85b3000042030099, 0x72400f8232010310, 0x300d0b3100516210, 0x20c3230110a03004, 0xd25000f8b0102382, 0x4007fb130077730, 0x1021040028a4100, 0xbfb4100381000072, 0x100007e60300a530, 0x30070a4000fa1030, 0xf91030017310006, 0xf5020019b2000567, 0x310016a3001d0f30], fw [0xb7221006722300, 0x4a1000000a400070, 0x10401c2b40011710, 0x3000c102006d3240, 0x6e104018ff12000, 0x8251000525001035, 0x1006a103021d340, 0x125101a410200, 0x1d232003e400012a, 0xb210009103000710, 0x2003322000392500, 0x110623004ea42020, 0xa30006810400d0a, 0x3000f97400079a40, 0x1020093b4200, 0xf0603006a7040131, 0xe0200e3b300208b4, 0x20001220008c6100, 0xd07100110104010, 0xf10200bcb400187a, 0x20027b400238603, 0x162a21016132101, 0x82712006130400d0, 0xb41006010400aa21, 0xff74000271020, 0x1f631012a641005, 0xa342004ea4100ae6, 0x401c3f030059332], fw [0x1c6e100016b4100, 0x63f320024f21016e, 0x323008ea31008010, 0x4002410300742500, 0x174252007f104010, 0xfa400245e0200231, 0x2007e1040022102, 0x72241002110401, 0xc3f02004eb310007, 0xa0400042240052e2, 0xea10200663030, 0xe8b21001c103001, 0xaf12003661300771, 0x300163100002303, 0x1910200a8b1300, 0x75104003ee31008d, 0xa4100ada43007fb4, 0x20073342006d3400, 0x6d2230015103024, 0xa30001410201a66, 0x2000a6b400181321, 0x7210401b010400, 0x241000114603007f, 0xb3201ad321011b34, 0x2007573000634020, 0xa8b120034330013, 0xf340011c10200101, 0x101136030099720], fw [0xa6610012aa4001, 0x27340007071200bd, 0xa120187f310245e0, 0x302331000223f010, 0xb1b41010f72100e, 0xd7040052e310051b, 0x310023a400007204, 0xd0610018123200, 0xdb202008f104008c, 0x321008e104000d30, 0x30130101008c1020, 0x23b200007643007, 0x7b21003232300d32, 0x4000b2a410124403, 0xd0321008e73001, 0xfe50301f4b400029, 0xf31009da30009ba2, 0x8db4000d56030, 0x1a57130088304002, 0x91020123a10006c2, 0x100087103011c730, 0x12a102002810200, 0xd22400a7e200149, 0x6420162b30014864, 0x201c4a10015f7400, 0x4062101edb4000d, 0x5604017d73001f36, 0x4001466430073321], fw [0x3303000950001, 0x83b3001b971300f9, 0xa300243100003e10, 0x101641000254a400, 0x15c100014310200f, 0x9b40003c10301c3a, 0x2002462100b2604, 0x17c321014da0300, 0x2364301cc6030022, 0x613004c604001f63, 0x4003810200371010, 0xc3a320036103005, 0x861001b8b40009c1, 0x2001b6420021721, 0x9601007010000, 0x19634010fa3000ca, 0xa310098324009710, 0x3003323000166340, 0x146130096104002, 0x1b1001d610400a63, 0x3000693500152604, 0x1971400b8a3200, 0x4e623016d31200bd, 0xb02008e241014db4, 0x2014062300311020, 0x4c632009310100d, 0x2713003010200506, 0x400132254010fb30], fw [0x9ca21008ea1000, 0x5010100d260401fa, 0x34001d1a40003762, 0x103e3100c3a120, 0x4e1030000b20014, 0xdb21011b7120248b, 0x4001521030004304, 0x14d242006e64201, 0x85100000d2030075, 0xa41012a723021f20, 0x3010fb4001e31030, 0x14d10400b8a42004, 0x8f3200a740300491, 0x1010ca30008cb30, 0x1fe61000f324001, 0x4810300b93210058, 0xa4000ad102001b10, 0x100ffa3000462520, 0x45251000010000a, 0xc10300e8b4000bc7, 0x3000442520043251, 0x238a04010631300, 0x9f230029631006e, 0xb410149a40011310, 0x2863400826040, 0xe02210187e03002, 0x764300d260301df1, 0x3016463400a0330], fw [0xe9a31014b23001, 0xfef12005c1030184, 0x100011db40018763, 0x100ff72002496040, 0x2262040124f10002, 0xb340017e24202273, 0x3000eca310000a30, 0x140624015f10401, 0xb0a210057253019e, 0x7400096a31005323, 0x1007563200bda420, 0x3c614002d221004, 0x8f1001f710200d02, 0x20005810200fd714, 0x21703007020200, 0xac60400e9a40009b, 0xb410030e02015c10, 0x4001f23000b21020, 0x56102015fb4000b, 0x1103015823200376, 0x34017fb300015704, 0x70602003661400, 0x5510200726410029, 0xe200048e2001fd30, 0x300382400096b010, 0x5b32300a2303000, 0xb2010000b4100521, 0x101ed1020051103], fw [0xffb32014b32100, 0x6820400506320069, 0x223016a350010fb2, 0x100e5b30016a2310, 0x19c614003ee3000d, 0x10400597140096b, 0x4100ebe2100eb502, 0x4c6340093a3000, 0xc235000ce102000e, 0x240004b6340060b3, 0x4a6020080b300, 0x10723008f642015, 0x7231008e6410016b, 0x400096b420030e03, 0x168101004a62100, 0xca10400386030048, 0x63200156030145b4, 0x12aa30001cb210, 0x351020240a40001, 0x100004f24100edb, 0x42008db210042205, 0x2e303005f61000, 0x93b3000d0a31002b, 0x302005d2510014b4, 0x8561200e87210, 0x124b10005f104000, 0x9f20004970300821, 0x201b8a40009ba31], fw [0x5c64100eea4200, 0xc4f2000e110100a6, 0xb31002d302009db4, 0x1006fe20016b3030, 0x1c923001c7240007, 0x9101025310000596, 0x24009c613017f103, 0x16573001c3e0301, 0xca4001106030024, 0xf200075102000f25, 0x3003c70401982230, 0x19a220018750200e, 0x9a4100d832100721, 0x200586430086225, 0xd7321001961301, 0x4da210097630010a, 0xb430245f020050a3, 0x1011b61200d57030, 0xd6321003a303010, 0xb33000cb33000462, 0x4001ed10000d5104, 0x5871300b3a4102, 0x1d3130014b1001a4, 0x10001c6e30003010, 0x10023b1000df3010, 0x4c10000a6100009, 0x62020124e1000701, 0x3010d330016d251], fw [0x7e1030113a32005, 0xf6310029f100048e, 0x10008ca400068603]]
def PTl6 : List ℕ := [fw [0x1f32000423000, 0xf120001b300001, 0xf300009e410004f3, 0xaf1000161000, 0x141000006641000, 0x8e230015500000ce, 0x4300107100005730, 0xcf42000cf2000, 0x3f03000be04000e, 0x403000d402000710, 0xc10400156230, 0xbf03000b403001, 0x82400007e200000a, 0x10000ae320001e10, 0x146230000e1000, 0x6f41000ae300006, 0x1030002000000100, 0x14000016e300, 0x17e300000b41000, 0x504000ee, 0x4000004000005f31, 0x4f410014e0400, 0x9e43000a103001a, 0xf03000e400000620, 0x4000de300004b400, 0x8e24000d400000, 0x9f420009402000ce, 0x31000c503000ae10], fw [0x96230000b3000, 0x114000010e120010, 0x4000000f30000f10, 0x4000bf3400086140, 0xb1020003103000, 0x3f310015e4000046, 0x300003f400000713, 0xa1010004a2100, 0xee410009e30000d, 0xe4000087040010e4, 0x9b30000ef420, 0xef20000df43000, 0xd403000763100034, 0x9f230009101, 0xe104000fe3000, 0xf503000d104000c, 0xe410008f14000810, 0x30004a400010f200, 0x10610000ca30000, 0xbe020006f2300021, 0x200011040002f20, 0x1f42000010300, 0xf320003b400016, 0xb210007f31000ae3, 0x1000710200061000, 0xee13000e501000, 0xde02000d5000004f, 0x40000f4000002f10], fw [0xe103000df3000, 0x6430010a20000d, 0x102000cf41001ae0, 0x400017130009f400, 0x124020003f43000, 0x9f100010b30000af, 0x300008603000fe40, 0xbf02001672100, 0xaf3100087030011, 0xe420010e410007f3, 0xc6230012a300, 0x12e300011f43001, 0xf43001140300104, 0x30009f41000ee43, 0x14e03000de4200, 0x111040001a300010, 0x1040001e30000b63, 0x40008f230016b400, 0x107300002f32000, 0x1f140009a400000f, 0x430004e400016f30, 0x4621000410200, 0x12e1000081000014, 0xf040004400000fe4, 0x3000cf230006a040, 0x6f030009a21000, 0xff42000f40200157, 0x230018e400017e10], fw [0x9a200010f3100, 0x18a40000f623000d, 0xf420009a310005e1, 0x101020015e300, 0x6a210014e23001, 0x3e420012f3000011, 0x15000005f20, 0x404000161200, 0x12f1000006100002, 0x1010003643000110, 0x30019e3000001010, 0x18f400014604000, 0x9e10000e620000d6, 0x300011b400015f30, 0xcf300011b3000, 0xff2300025000001, 0x50200005020008b2, 0x10002e310001e130, 0xe410017f10001, 0x1e410010e420010b, 0x4000154000019500, 0x11e40000610100, 0x4f420014e240013, 0xe4300007100004a4, 0x100144000013f400, 0x134000018500000, 0x263200016140010e, 0x300006500000ef21], fw [0x18100000ce3000, 0xeb420002e120001, 0xe340002402000140, 0x40005e210000e130, 0x45000000403000, 0x4e310011f410010f, 0x4200126230016b30, 0x1ae03000540300, 0x9f3000044040008, 0xf04000e100001640, 0x3e210015f410, 0x16e400015103000, 0x510200041030014f, 0x140013f030014103, 0x13102000340400, 0x360300116320010, 0x631000ef400012f2, 0x3000ff4000055010, 0x121010004501000, 0x5e3200007120004e, 0x4300064000005f30, 0xc100000ef3000, 0x350100151000004, 0x100000cb420002e1, 0x1e32001a6040, 0x15e230003e42000, 0xe12000710100046, 0x42000ef430011f32], fw [0x86240015f4000, 0x1a400001e400003, 0x40100087210006e4, 0x30010e1000184000, 0xee300017f12001, 0x8e030008e03000e1, 0x10002e200002502, 0x1e420004e3200, 0x150400044020000, 0xe320000503000350, 0x1a60300064020, 0x17100016634001, 0x46030008f030001a, 0x200001e200006104, 0x10a400003e2300, 0x340300066030015, 0xf2300067040000a3, 0xe300014f230, 0x13f420006503000, 0x24000001402000cb, 0x400009e400000402, 0x10f100006e2400, 0x107400016f340011, 0x5000009a41000af2, 0x10b2000017120, 0x9b200003100000, 0x8500000860400156, 0x410003e030006621], fw [0x9e21001a50000, 0x3f4200034020008, 0xe130009e200004a3, 0xb200010a300, 0xf200009404001, 0x450000031040006e, 0x4100064010012f20, 0x8f200018f4300, 0x11e300009b410010, 0x6120005400000910, 0x20004e2100045020, 0x75000007e32001, 0x5b300000a4100094, 0xce400002e32, 0x1e140005e3000, 0xe430000a400003, 0xe310003503000850, 0x30000e400002f310, 0x1f130000100000, 0x14030000f4100005, 0x8400000e721, 0x17612000710300, 0x161000054010002, 0x1030001101000440, 0x1000010400103300, 0x16f210006604000, 0x5f100000a2000075, 0x20000e200017e20], fw [0x7402001910000, 0x9e2300094030009, 0xa300008e14000362, 0x1000840400186400, 0x4e300009610000, 0x5e20000eb210002f, 0x120001f34000c500, 0x3e41000210000, 0x1860300011020000, 0xf130006e130007e3, 0x650100001020, 0x3a400016500001, 0xa4000019f30000c4, 0x7e310007f10, 0x19f20000be3200, 0x18f030006e030010, 0xa410006f040004e4, 0x20005f3200054020, 0x17f300006403000, 0x4f43000061200044, 0x30001b400004240, 0x1f40000b40000, 0x97100019f320014, 0xf030002e300001b2, 0x1e120001f200, 0x51030000e42000, 0x410400057200011a, 0x40000a4030003e43], fw [0xf10000463200, 0xeb400006e23000a, 0xe21000a502001462, 0x40017f2000074030, 0xcf10000cf40000, 0x3a21000eb300000b, 0x400011f400011f30, 0xf400009e3100, 0x950300036230008, 0xe430008504000b40, 0x2000aa20000ae200, 0x10f400010b31000, 0x2f3000051010001f, 0x120004f320004101, 0xf42000a40100, 0xce23000c4030007, 0xe120007501001af0, 0x40010e200006e210, 0x95000003f23000, 0x3101000be34000b4, 0x400084030010f30, 0x6f24000640400, 0x3e400009f200012, 0xe200002612000163, 0x40000613000a4020, 0x17140004640000, 0x6e040005e310004e, 0x410008e04001a100], fw [0x8f210008f10000, 0x7f20000370300091, 0x40003f41000be42, 0xb504000832100, 0x1613000e5000004, 0xa310009b400015b4, 0x19e200000b100, 0x1f100010340000, 0x7400000cb3000102, 0x310016f400011100]]
def PTl7 : List ℕ := [fw [0xf30000061, 0x20000f1200001000, 0xe300000e32000, 0xf31000040100001, 0x30000e200000502, 0x4000000e1200, 0x4020000e100000, 0x4030000101000050, 0xe3100006320, 0xf320000102000, 0xf200000f1000000, 0x5030000501]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | 7 => PTl7.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 63 (Sgen 63 8 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
theorem h_2_0_1 : span (Z 2) 1 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 1 0 = true := h_2_0_1
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
theorem z_3 : span (Z 3) 12 0 = true := h_3_0_12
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
theorem h_4_948_5 : span (Z 4) 5 948 = true := by decide +kernel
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
theorem j_4_936_17 : span (Z 4) 17 936 = true := @span_join (Z 4) 12 936 5 h_4_936_12 h_4_948_5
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
theorem j_4_912_41 : span (Z 4) 41 912 = true := @span_join (Z 4) 24 912 17 j_4_912_24 j_4_936_17
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_384_96 : span (Z 4) 96 384 = true := @span_join (Z 4) 48 384 48 j_4_384_48 j_4_432_48
theorem j_4_480_96 : span (Z 4) 96 480 = true := @span_join (Z 4) 48 480 48 j_4_480_48 j_4_528_48
theorem j_4_576_96 : span (Z 4) 96 576 = true := @span_join (Z 4) 48 576 48 j_4_576_48 j_4_624_48
theorem j_4_672_96 : span (Z 4) 96 672 = true := @span_join (Z 4) 48 672 48 j_4_672_48 j_4_720_48
theorem j_4_768_96 : span (Z 4) 96 768 = true := @span_join (Z 4) 48 768 48 j_4_768_48 j_4_816_48
theorem j_4_864_89 : span (Z 4) 89 864 = true := @span_join (Z 4) 48 864 41 j_4_864_48 j_4_912_41
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_384_192 : span (Z 4) 192 384 = true := @span_join (Z 4) 96 384 96 j_4_384_96 j_4_480_96
theorem j_4_576_192 : span (Z 4) 192 576 = true := @span_join (Z 4) 96 576 96 j_4_576_96 j_4_672_96
theorem j_4_768_185 : span (Z 4) 185 768 = true := @span_join (Z 4) 96 768 89 j_4_768_96 j_4_864_89
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_384_384 : span (Z 4) 384 384 = true := @span_join (Z 4) 192 384 192 j_4_384_192 j_4_576_192
theorem j_4_0_768 : span (Z 4) 768 0 = true := @span_join (Z 4) 384 0 384 j_4_0_384 j_4_384_384
theorem j_4_0_953 : span (Z 4) 953 0 = true := @span_join (Z 4) 768 0 185 j_4_0_768 j_4_768_185
theorem z_4 : span (Z 4) 953 0 = true := j_4_0_953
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
theorem h_5_2436_3 : span (Z 5) 3 2436 = true := by decide +kernel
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
theorem j_5_2424_15 : span (Z 5) 15 2424 = true := @span_join (Z 5) 12 2424 3 h_5_2424_12 h_5_2436_3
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
theorem j_5_2400_39 : span (Z 5) 39 2400 = true := @span_join (Z 5) 24 2400 15 j_5_2400_24 j_5_2424_15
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
theorem j_5_2304_135 : span (Z 5) 135 2304 = true := @span_join (Z 5) 96 2304 39 j_5_2304_96 j_5_2400_39
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_768_384 : span (Z 5) 384 768 = true := @span_join (Z 5) 192 768 192 j_5_768_192 j_5_960_192
theorem j_5_1152_384 : span (Z 5) 384 1152 = true := @span_join (Z 5) 192 1152 192 j_5_1152_192 j_5_1344_192
theorem j_5_1536_384 : span (Z 5) 384 1536 = true := @span_join (Z 5) 192 1536 192 j_5_1536_192 j_5_1728_192
theorem j_5_1920_384 : span (Z 5) 384 1920 = true := @span_join (Z 5) 192 1920 192 j_5_1920_192 j_5_2112_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_768_768 : span (Z 5) 768 768 = true := @span_join (Z 5) 384 768 384 j_5_768_384 j_5_1152_384
theorem j_5_1536_768 : span (Z 5) 768 1536 = true := @span_join (Z 5) 384 1536 384 j_5_1536_384 j_5_1920_384
theorem j_5_0_1536 : span (Z 5) 1536 0 = true := @span_join (Z 5) 768 0 768 j_5_0_768 j_5_768_768
theorem j_5_1536_903 : span (Z 5) 903 1536 = true := @span_join (Z 5) 768 1536 135 j_5_1536_768 j_5_2304_135
theorem j_5_0_2439 : span (Z 5) 2439 0 = true := @span_join (Z 5) 1536 0 903 j_5_0_1536 j_5_1536_903
theorem z_5 : span (Z 5) 2439 0 = true := j_5_0_2439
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
theorem h_6_588_11 : span (Z 6) 11 588 = true := by decide +kernel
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
theorem j_6_576_23 : span (Z 6) 23 576 = true := @span_join (Z 6) 12 576 11 h_6_576_12 h_6_588_11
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
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 j_6_192_48 j_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 j_6_288_48 j_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 j_6_384_48 j_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 j_6_480_48 j_6_528_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_192_192 : span (Z 6) 192 192 = true := @span_join (Z 6) 96 192 96 j_6_192_96 j_6_288_96
theorem j_6_384_192 : span (Z 6) 192 384 = true := @span_join (Z 6) 96 384 96 j_6_384_96 j_6_480_96
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_215 : span (Z 6) 215 384 = true := @span_join (Z 6) 192 384 23 j_6_384_192 j_6_576_23
theorem j_6_0_599 : span (Z 6) 599 0 = true := @span_join (Z 6) 384 0 215 j_6_0_384 j_6_384_215
theorem z_6 : span (Z 6) 599 0 = true := j_6_0_599
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
theorem h_7_24_3 : span (Z 7) 3 24 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_0_27 : span (Z 7) 27 0 = true := @span_join (Z 7) 24 0 3 j_7_0_24 h_7_24_3
theorem z_7 : span (Z 7) 27 0 = true := j_7_0_27
theorem h_8_0_1 : span (Z 8) 1 0 = true := by decide +kernel
theorem z_8 : span (Z 8) 1 0 = true := h_8_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 4 fT t → 9 ≤ t := by
  refine prove_base 4 63 8 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (1 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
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
    )
end PB.Lf0

end PEqualNP.Outside.PBTest
