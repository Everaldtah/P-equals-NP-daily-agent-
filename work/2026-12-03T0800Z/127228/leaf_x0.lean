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
def fT : BFn 5 := fun x => (324673338 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28, 1, 3, 4, 5, 8, 9, 10, 11, 12, 17, 19, 20, 22, 24, 25, 28]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x46ab46ab46ab46ab, 0x46ab46ab46ab46ab, 0x46ab46ab46ab46ab, 0x46ab46ab46ab46ab, 0xffff0000ffffffff, 0xffffffff0000, 0xffff0000ffff, 0xffff000000000000], fw [0x14c214c214c214c2, 0x14c214c214c214c2, 0x14c214c214c214c2, 0x14c214c214c214c2, 0xffffffff0000ffff, 0xffffffff0000ffff, 0xffffffff0000, 0xffffffffffff0000], fw [0x990c990c990c990c, 0x990c990c990c990c, 0x990c990c990c990c, 0x990c990c990c990c, 0xffffffffffff0000, 0xffffffff0000, 0xffffffffffff, 0xffffffff00000000], fw [0xe1f0e1f0e1f0e1f0, 0xe1f0e1f0e1f0e1f0, 0xe1f0e1f0e1f0e1f0, 0xe1f0e1f0e1f0e1f0, 0xffffffffffffffff, 0xffff000000000000, 0xffffffffffff, 0x0], fw [0xfe00fe00fe00fe00, 0xfe00fe00fe00fe00, 0xfe00fe00fe00fe00, 0xfe00fe00fe00fe00, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0]]
def NN : ℕ → ℕ
  | 5 => 785
  | 6 => 3822
  | 7 => 1082
  | 8 => 36
  | 9 => 1
  | _ => 0
set_option maxRecDepth 100000 in
def HTl5 : List ℕ := [fw [0x16affc5416a7daea, 0x16a6fcd6161db02a, 0x15ef910e15afeaa2, 0x15722eff14775ad7, 0x1412605613e2bb4b, 0x13d97bb9139c6b68, 0x136ea058133ee379, 0x132003dd127ef962, 0x1266487c1243483c, 0x11788b5d116e099a, 0x116342941144df39, 0x111beb5d10d56e63, 0xe7c55710e394edb, 0xde5a1800d9e9a20, 0xbe854450bca08bf, 0xb8bbe340b4093b7, 0xa599d2a09f20269, 0x9eec1c909ce520f, 0x9c276dd09057340, 0x8c3cc600853b044, 0x84d549007fd52c7, 0x7e2792f07c0040a, 0x7bef27d07ad3c35, 0x764a5160762cd4a, 0x754e32506d2a3e7, 0x5ce700c0551f5eb, 0x52cb8460520d08a, 0x4343c7603e2c65e, 0x3db33de03a2692c, 0x35b3f83033e8809, 0x199a40701962092, 0xcbe46600c6a303], fw [0x299e675d28b1653f, 0x28a834fa2893f275, 0x27fd5e4127fcdacf, 0x27e68030272e388a, 0x26e9ebcf26c35d29, 0x2693a04a266dcd44, 0x262e26d82602f1e3, 0x25c34b7725a37af5, 0x2566a51e253cb33e, 0x24f5970d248abbac, 0x24307de5241aa79e, 0x23ecdc8e23afcc3d, 0x22bce66921fc57c1, 0x219a2793218d1fd9, 0x2137c83a212f4c32, 0x212da80e20e5fa64, 0x20a43fa42039143e, 0x1fe365c71fd22667, 0x1ed63c911e8c510a, 0x1e4ef0941e1d55ce, 0x1d13c5be1c68a698, 0x1c2793661c1bf449, 0x1bbecfed1b53f48c, 0x1b1a70441ab8caec, 0x1a6cfdff1a58dcb8, 0x1a27d123192fec8b, 0x188c39a718472bed, 0x1834199e1829f8c4, 0x181bf5d817ed22ed, 0x17e1098017d31f5b, 0x17762e1f176843fa, 0x1708071716cdb0dd], fw [0x3cebecec3ca02062, 0x3c42900c3bccb2b8, 0x3b1808c23a1f51cd, 0x39e836cd39d7be08, 0x39cf3b2c39af2a32, 0x3975ca5d3966af05, 0x39122eab38ef3848, 0x387b9a77386b0090, 0x3810bf1637fe70d5, 0x37e2452a379fd267, 0x378ae387375b6280, 0x3741995f36fcbc44, 0x3621b72b36181f64, 0x35fe02d935871eeb, 0x35569ee735546d39, 0x3522c1033450e7e9, 0x343e28de34393c60, 0x342e087333fec505, 0x33f81fee331fc2a6, 0x331f93f9322663a6, 0x31fe102e31facfa0, 0x31ecd56331d460e4, 0x31aa0016318d7b49, 0x3182665530326fbf, 0x3010a5392ecd2cca, 0x2e6251692e477247, 0x2e1f708c2db05c74, 0x2d2726932ce776dd, 0x2c2d59ff2bf44f54, 0x2bebf9e32b4e7682, 0x2ad718ee2a3660b2, 0x29fbb9a729a11597], fw [0x54c3694e547b5d75, 0x5405eeea5391a1b5, 0x537e6bc65366eaa2, 0x5326c65452f0f3d5, 0x52b1445152527b32, 0x51f858da5172232c, 0x5154e3cb514da138, 0x514a592b513f08c0, 0x501292ce4ff64a3e, 0x4fe493ca4fa4805a, 0x4f79b8694f018c7c, 0x4ef40c064d4b9b09, 0x4d40664f4a656f1d, 0x4a2e5bf949c036e9, 0x48a232a748948cc6, 0x488af6f94835cdf6, 0x48091fbd47d99eb6, 0x47b0520e477b785f, 0x4766957a473a6592, 0x472556d6471e7bc1, 0x4708930246e03136, 0x45d2a96f457771a4, 0x4567ce0e44a2499f, 0x44964a6b4467fca0, 0x442d8dce435389cd, 0x43372bd24313657f, 0x426b119942283c4c, 0x4105194540d47876, 0x4045d0943fc6e41e, 0x3f6657943f2db899, 0x3ee466e53d8866a4, 0x3d7d62073d0dc287], fw [0x67624bc9675a57cc, 0x66e2459566ca2919, 0x6699f10e66776a34, 0x6603ea9965e885f6, 0x65e3672d6554bbda, 0x64f0c6d764bde07f, 0x64b662c1640c9a03, 0x63fca7fc6391cc9b, 0x636f300b63620fbc, 0x6351bd09630454aa, 0x623ceb7f61f05f62, 0x619bb7a061889c55, 0x61858401615c22d6, 0x6155c722614f6880, 0x6122ddfc60f7edf7, 0x606d17a86051ac03, 0x5ff7f49f5f2303b6, 0x5ec3db5c5e8fd11d, 0x5e071d2e5dd74748, 0x5dbcce8c5da39278, 0x5d7a86055d1dc0f0, 0x5ce192db5cb9ac28, 0x5c7537925c578212, 0x5a1ae72a59e4965d, 0x59796151590c6939, 0x58c49fc058b40a2c, 0x586f03c5579cb7f7, 0x575e6d6c573f9527, 0x5737fc4a5731dc96, 0x56fe178456f3920b, 0x56e40f935664095f, 0x561bb4d855ac460d], fw [0x7910ff7e78dec48b, 0x781dd7f57748654f, 0x7738c2d77704b6e4, 0x76dd89ee76b6d090, 0x768226cf76523dcb, 0x762fddf475d6ec78, 0x75beff1b75906907, 0x7516670a74c7427f, 0x74b88b8b748d3770, 0x7443ab4a741ffad8, 0x741008d17406ee52, 0x73f7be4073e1b999, 0x73e04bf273a132ac, 0x737570917352e3d7, 0x7203c03771d72315, 0x71bf00aa71762a2d, 0x710b4ecc70ff3f6e, 0x70e97c1270df002c, 0x70db91ed70c32974, 0x70bee7e970ab11e9, 0x7053d8b1703ddcc0, 0x6ff609076f929be0, 0x6f4217926f2ac582, 0x6f1539d16ed2a6a2, 0x6ea77f526e974a10, 0x6e78c06f6e63c1aa, 0x6e55837e6e21ceae, 0x6deaa81d6d5fcf11, 0x6cf4f3b06ce1ee4b, 0x6c2204346c09534e, 0x6bfc65656a4d51cb, 0x6a35db5369cf5919], fw [0x89cbb368892e8155, 0x88ea305b889c142b, 0x87d59f5c87350cc6, 0x871fb56d86ca3165, 0x868a81af85d5da0d, 0x8599f87b85975a26, 0x850abdfd84c1e780, 0x846f059384570c1f, 0x8436aa1383df8b80, 0x8390f69c8341722f, 0x82de5933828fe93b, 0x8245e71f823d3ce0, 0x81d2617f81b0a78c, 0x81898b028159ce23, 0x81294e1f80eef2c2, 0x80be72be80b6b27b, 0x8036ab1c8010d816, 0x7fa901b87fa5fcb5, 0x7f9376077f763fd6, 0x7f5122367f36996a, 0x7f289aa67eaaaae5, 0x7de6551e7dd388b7, 0x7d815c197d602a81, 0x7d4d86bf7d231a30, 0x7cf54f207cf2e207, 0x7cb6b2917ca0f68e, 0x7ca0406a7c878f84, 0x7c3565097bc7401d, 0x7b9f62937b7b5ea9, 0x7ae9f15c7add0877, 0x7aa29a257a996efc, 0x79bd113f796f7d1d], fw [0x9fa865f39edb1c01, 0x9e98c83b9e5cca05, 0x9e39553d9e326937, 0x9e04048d9df5371b, 0x9dcd69969dba7335, 0x9c1fd2df9c141d9b, 0x9bffbcfd9bcb471e, 0x9b30aede99e7b8d1, 0x97f3615997486d9b, 0x974535999708bde5, 0x9663b28c9615965c, 0x95b3e363954e11be, 0x9538784694d54855, 0x94a7cd899499379e, 0x94786908943a86f7, 0x9425622093eaa6fe, 0x93bfae6593ba55f4, 0x938b419f9354d304, 0x932902b59327c45f, 0x92d8a6b7921aa13d, 0x91840d0991838997, 0x916d2ef8915d6abc, 0x914a95e49134eeb1, 0x90b4e752904a0bf1, 0x902438eb8fc0b252, 0x8fa10dab8f878ab2, 0x8f2a29bd8e51c4ed, 0x8e44a0d78d1b85a8, 0x8d15d04d8c1d9ec9, 0x8bb2c3688b9586e8, 0x8b4d0ae88b257127, 0x8a6ca92c8a07f213], fw [0xb69a0496b65cb6fa, 0xb578799cb54f8dc4, 0xb51e2d2cb510b22c, 0xb3ec1de5b387a12f, 0xb27fe418b1a639b8, 0xb19d88e0b1172b61, 0xb0feed6cb0f6a40d, 0xb0ac059eb0a52a89, 0xb0a12256b04c73d7, 0xb046343ab034a95f, 0xb017f27baff4fe5f, 0xafbc8324aefe206c, 0xaeb79173ae667420, 0xae5a47f0ae4cb612, 0xadeeab68adbfc273, 0xad273c8bad1a09c5, 0xac9a1447ac897d31, 0xac7df933abafced5, 0xaaf0ac0aaa5c0c7e, 0xa9b834aca9b59da0, 0xa9995510a8ed065c, 0xa8bc996fa80c484c, 0xa7e75acda7c371cf, 0xa758966ea7584c31, 0xa723982ca5dfe382, 0xa4f724b6a4917ff1, 0xa4097dd5a3d554e5, 0xa39ea274a329f48a, 0xa1c70d38a1ae284a, 0xa192d8e3a111924f, 0xa0e7df6da0e21148, 0xa01f49e19fb46e80], fw [0xc916da6dc905215b, 0xc850b6fcc84a8a24, 0xc806cc7cc79bcd0d, 0xc79a6a23c78083fb, 0xc75df610c71a57e7, 0xc711cd18c6e7756a, 0xc6daf330c6ad656b, 0xc691aa08c67017cf, 0xc66841a3c661c243, 0xc5696f31c4d48b7c, 0xc3f663bcc3cbe8f5, 0xc38066b2c2c1083f, 0xc12366bfc11f5e8c, 0xc0e2142cc0c9168e, 0xc0a6a9febfeab827, 0xbfa263a0bee4bb69, 0xbee4b056bee1c29a, 0xbe86ededbd6e8090, 0xbd0cf17dbd051a8e, 0xbc77a29dbc1f91a8, 0xbc0cdfcbbbee0aee, 0xbbdff651bb82f814, 0xbb6ee840bb040cdf, 0xbafb32aebaf8d1f4, 0xbad45000bad107f3, 0xbabb0b5bba5d4e0d, 0xba3670e2ba179146, 0xb9f96091b9cb9581, 0xb96b4292b91827d7, 0xb7c46c40b7945bdd, 0xb76bad06b71d90d7, 0xb71c2dedb7126f0d], fw [0xddb857a9dd96b799, 0xdce4d12cdc7eac54, 0xdbb16262dbab62e7, 0xdb5b894ddb45af72, 0xdb3d3184dafcd8f5, 0xda91fd94da5b779b, 0xda31c0b1d9da8779, 0xd9ccdb00d9ac74ae, 0xd9194aa8d8c8c65a, 0xd88508b2d81df8d8, 0xd8015b7ed798941d, 0xd6fa791ad681b5fa, 0xd67480aad5d3be93, 0xd5a8b2fcd5900216, 0xd562ef5dd4801349, 0xd383ee90d1917a96, 0xd124afa8d0ba0ad3, 0xd068f45dd066647c, 0xd058f7c5d050d7e1, 0xd0287b65cffe0ac0, 0xcfec20b0cef0e79e, 0xce5b965dce5a536a, 0xce304242cdeb3a54, 0xcd8b2db3cd8356c4, 0xcd205252cd187b63, 0xccf5ded3cc8b0372, 0xcc5e3287cc5358cf, 0xcc04671ecc00701e, 0xcb9c1236cb770e2a, 0xcb0c32c9caf743fc, 0xca7e9cbfca393489, 0xca230ee7c99913d9], fw [0xf927bc73f7d57409, 0xf7cf1855f70e4371, 0xf6e668dbf4d3b9b0, 0xf3ee30caf3afadcb, 0xf34d20cdf31e46ce, 0xf26370b0f1ccf51d, 0xf050e02df0113077, 0xefce3319ef567be1, 0xef1e08eeeeed2b47, 0xeedeea7eee66275e, 0xee5e22e3ee489648, 0xedf34782edf095d9, 0xedddbae7edb27a55, 0xed7b70eaed5d60c6, 0xed3d265fecc820f7, 0xec03139cebe9eba6, 0xebc4c337eb1039ca, 0xeaa569daea93e438, 0xea8e27eeea6a3333, 0xea5bf1d8ea4b1736, 0xe9e03bd5e99786de, 0xe9705aa8e92cab7d, 0xe92a9584e75a377f, 0xe61dd18de5c41752, 0xe57addafe526115b, 0xe5161ba8e5020d71, 0xe16a0ef9e15c86c2, 0xe0f7d0fbe0acab43, 0xe0a7ad2ce03d7f58, 0xdfe3de95dfd2bf86, 0xded9d293dde7d8b0, 0xdddfe6adddca5a12], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffdcf2e1, 0xffb9057eff4a5972, 0xfec03271fe2c19fa, 0xfddb9cfcfd11f067, 0xfcc0fe88fcb047e2, 0xfc78aa01fb7b3a03, 0xfb6a180afa3018cd, 0xf9db60eff9a8d1ba, 0xf9914d84f93df659]]
set_option maxRecDepth 100000 in
def HTl6 : List ℕ := [fw [0x3a8a4e10386334e, 0x37e207c035b3f83, 0x3512e130349c247, 0x3468309031b57ed, 0x2f05d3b02e652b2, 0x2db5de302d29174, 0x2c6254a029fcd7b, 0x29bd3430298e2ba, 0x28a65940277d82c, 0x26310470257e676, 0x2515f0b023f5e51, 0x22e880f022e8368, 0x20b043501dd718f, 0x1d7372b01d482f0, 0x1a0b258019129dc, 0x18dd04a017e3fb1, 0x17a52150172962e, 0x14881370142d94f, 0x13d45dc013d2fe8, 0x135d6f7012e9516, 0x113645001099888, 0x106a1da00d25487, 0xc6a30300bb624a, 0xb7533f00a953ed, 0xa297a8009de1c9, 0x9dbcf10094f38e, 0x90d568008e1a1d, 0x856640006b6c94, 0x6a92c0004c740e, 0x450842003a144b, 0x303d95001d770a, 0xa922b0004cb27], fw [0x7ddb3dc07c0e24f, 0x7ba798007813406, 0x76b82bb0762cd4a, 0x754e3250753b1e6, 0x74b91b8072ee539, 0x72b933a070f96c6, 0x70e9715070cb777, 0x70c4bde06e8d685, 0x6c64e1706b5de0e, 0x6b34f1a06ada382, 0x6a243cb066bc8c8, 0x65b72b6064b7631, 0x64b02ad06351065, 0x62bb5d706279422, 0x6188ca6060040a1, 0x5feaf2305fdbd02, 0x5e5a2e305df54e2, 0x5c8cc6905b3938b, 0x59856c30592bb07, 0x583ed35056677f9, 0x534e5a7052797f5, 0x518341c051336b2, 0x5024e7b04e6b75d, 0x4e2bfca04deda0e, 0x4c54b9004bd2323, 0x4ab45d704aaf2ac, 0x4811d32045e56da, 0x457fcaf0439fb78, 0x418811c04138042, 0x40b3e0003fbf8a2, 0x3d7313203ce7830, 0x3bb2aee03b16706], fw [0xc268da10bffe22b, 0xbf1428c0be81870, 0xbe304dc0bc19fb5, 0xbbb7fd40bb32a19, 0xbb0a62e0b7e69a2, 0xb7c7e2b0b797547, 0xb6f21670b4b804f, 0xb4093b70b26200e, 0xaf57ff90acfdcd5, 0xab4426f0aa98625, 0xaa076090a8f48e9, 0xa8b44830a6ea249, 0xa599d2a0a4e6066, 0xa44a06e0a408a85, 0xa3626c30a14adf2, 0x9f434ae09eec1c9, 0x9cb4b6209bac356, 0x9ba481e09b88fe5, 0x9abe02709a9d291, 0x993cf340985a5d6, 0x97f6bd50978d08a, 0x974051109722108, 0x96ca09e096985d3, 0x95fbdcb093af4cb, 0x928ffde091e2efd, 0x8e4022d08d37e3f, 0x8c62d7208be247d, 0x8b3539c088e679e, 0x87f97b7087d92ab, 0x86fbcdc085a7487, 0x84f47b008323567, 0x826549f07f389e5], fw [0x107ecd69107df395, 0x1075487a105fd4e3, 0x105869171052a1c6, 0x1038064c1035092a, 0x10300c78102b5e1b, 0x101041f410046d1c, 0xffc962d0fdac8cf, 0xfc629340fc5abef, 0xfbb59c30fa602d6, 0xf8fa16f0f806b10, 0xf6f1e3c0f5d8332, 0xf47eef70f1a3489, 0xed699420ec3d46b, 0xeb469320eaf6eab, 0xeaf59280ea55ed5, 0xe9e4e3c0e67b847, 0xe5bfd160e3a585a, 0xe36e98a0e2f2e16, 0xe1ef1050e0cc969, 0xdf226050de6fd8f, 0xdd526c10dd496da, 0xdcda1d20db69314, 0xda9bfc60d9a6d48, 0xd59f3760d55052f, 0xd51953f0d4d05d0, 0xd36a63c0cf9be00, 0xce795b70ce694b0, 0xce22a6f0cd56479, 0xcb715a50c9bea66, 0xc99733a0c995903, 0xc8c65530c80b83c, 0xc6b8f250c35f3e4], fw [0x153da261153a6480, 0x14d8bc3f14d8ac65, 0x14ba954f14b1a31b, 0x149fe62214943e8a, 0x14881946148639a8, 0x14775ad7145bd290, 0x14556d68144cb466, 0x143dbf281424e257, 0x14041f8f13d97bb9, 0x13c4bf3f13b07234, 0x13a4092c13a19d76, 0x139c6b6813742a0c, 0x136ea0581362dc49, 0x135b69651359e3de, 0x1353d421134ba7d8, 0x133e02ac1313c087, 0x130d0d1012f69757, 0x12e96462127ccdd7, 0x1277348f12585c3f, 0x1248688611fa9f63, 0x11f0d26411e948bb, 0x11e3dbdc11c9cbff, 0x117a393611757ad3, 0x1165fb9e115c98ce, 0x11568ee8115168c2, 0x113f5f6b113dac4c, 0x112ae93711279023, 0x1120767c111beb5d, 0x1119b248110f119e, 0x10e8cef610cab044, 0x10c3447810bcb4c2, 0x10abc53410a1d0f8], fw [0x18edb29c18e6df14, 0x18c4169418958d42, 0x1883d44a1857aa9e, 0x183a24ce1838b5b6, 0x1829f8c41819f83a, 0x17d31f5b17cdda55, 0x17c52f1117aacd97, 0x17a3615c179c3c16, 0x178cd34b17888536, 0x1776b128176843fa, 0x175b982c1756b73c, 0x173671a31733ca4f, 0x173107531721f7ea, 0x1718bfad16f1c911, 0x16edd4cb16e30804, 0x16d9aeec16cf1495, 0x16c9b26716c93ee3, 0x16affc541684827f, 0x167bf93816768d90, 0x1667650d165ed706, 0x165e638216541ae9, 0x1647c3481631cfc1, 0x16312af116291e65, 0x162550a1162300cd, 0x161692f916123fa1, 0x16111dd715f0be1e, 0x15ef910e15e6f148, 0x15e4b42f15ca8358, 0x15c6f46015afeaa2, 0x15abb79815a61bdc, 0x15973781158568af, 0x156484e9154bfb43], fw [0x1d7a2fc61d76185e, 0x1d544b001d52bcc8, 0x1d47f1181d3fab65, 0x1d2fc7d51d2bb1f8, 0x1d1806311d179539, 0x1d06a9931cb54967, 0x1ca526f61c8f8885, 0x1c4601bf1c28f0dc, 0x1c097c0e1bfca5d8, 0x1bf267af1bc99aa7, 0x1bb4524a1bb06bbb, 0x1baac5211ba877dc, 0x1b9a4b7d1b94c87b, 0x1b91ca771b6ba836, 0x1b64598c1b5a7613, 0x1b57395c1b55206c, 0x1b4e190b1b472403, 0x1b402bdf1b301545, 0x1b2d89a71b1ef819, 0x1b0bbd971b07362f, 0x1af303ad1ae33daa, 0x1ace87601a7413fc, 0x1a5bb2991a5af25b, 0x1a3c99561a03e20c, 0x19d4b9e619cfe1b1, 0x19b9310119b5eae7, 0x19a25cb3199906ab, 0x1991faf4197e4ca8, 0x195f06f0195e000f, 0x195b75241951ba75, 0x194e55a019497a55, 0x19473bd218f7ebd3], fw [0x2253d30f22480835, 0x222c543c222a79b6, 0x220e003821f416c0, 0x21f3b70921dd2cd4, 0x21bfc5fe21b22fee, 0x21aa6f9021a9256d, 0x218b80152188dba8, 0x214a59e4213e4a0c, 0x212b30a4211de64b, 0x20ffd37a20edac3d, 0x20dfa19920de0d29, 0x20d6a54d20b5e5d7, 0x209d2ed2208de441, 0x208cbec920868f41, 0x207f3a5220701988, 0x2060c4802023a2c9, 0x1ff0b6c01fb66e9d, 0x1fb576cd1faa5d6b, 0x1f9b76531f8fc81b, 0x1f852a5e1f434e30, 0x1f2536ad1ef7ebbd, 0x1ef31e711ed68b9b, 0x1ebbbee21eb92a90, 0x1eb72e7d1eb1af11, 0x1e99f8ad1e91c5b9, 0x1e846bf31e748a82, 0x1e4ef0941e4c5b4d, 0x1e2dbca41e27fbfc, 0x1e2727931e202a3e, 0x1df40a351dd010ce, 0x1dbd209b1da98ea9, 0x1d8619051d800a6f], fw [0x2696efd52690ac6f, 0x268eefd4268d5c1a, 0x2689b5e926741330, 0x266da23a2643bcef, 0x263e21332638efdd, 0x2629f3ce2622f075, 0x26224ee42608d69f, 0x25da7b2d25c08ef3, 0x25beaa2e25b8a0b6, 0x25b07aaf25a7e36d, 0x25a37af525a08b7c, 0x258cd7fa256f8c87, 0x256aefa8254f2bf9, 0x254dc555252f4bbe, 0x2519fe062506557c, 0x250475de24ce8d71, 0x24cc4cd724b013fb, 0x249b7a1b24999a7d, 0x2472a92a246bbd3c, 0x246756fc2420289e, 0x2420240d2416064a, 0x23f1e93523f00fc1, 0x23ebb22323c14579, 0x23b98cb423b0123f, 0x23aaad22238bc1d2, 0x2374d38d232835f6, 0x2322c72f231f0159, 0x2310ab4622dbbc93, 0x22d6987522c14aca, 0x22ac9d662278db99, 0x226f11c9226bbd14, 0x226a86682255b4be], fw [0x2a5b5d7f2a3094bc, 0x29ff18e129e34286, 0x29db518d29bf83f0, 0x29a4700429a11597, 0x2980b9f429762809, 0x293176ec290b4ca8, 0x28fee0fa28ef149e, 0x28db8fc928bf97f6, 0x28ac909c28ab0fc5, 0x28a8ee1728a78744, 0x2893f275288332f8, 0x286398df285bbb13, 0x282701b92821b576, 0x280995592809285a, 0x280867e627fd5e41, 0x27fcb6f727e68030, 0x27d9d46227d3d699, 0x27ce298427b20685, 0x279be60b279299bc, 0x279293a5278a11fd, 0x277045fc276f4002, 0x2761dda22761443a, 0x2747a25d27472b24, 0x27462f332737f792, 0x2736eb11272e388a, 0x2721fdb227142bf2, 0x2702beb526fc8451, 0x26f6d00d26f668d9, 0x26e93a2126c35d29, 0x26b15f3526aec16b, 0x26abdf6c26a9232e, 0x26a75a9b2697e354], fw [0x2ebddcb32ebda25b, 0x2ead59822e97687c, 0x2e7946fa2e498c0d, 0x2e46e60b2e285ece, 0x2e27cadf2e231d51, 0x2e2312102e06a6a8, 0x2df8bc832df5dd91, 0x2df454942deaf45d, 0x2dd287362dbcef7e, 0x2db75cd92d94d561, 0x2d8979332d726eef, 0x2d6c2cc62d67abd5, 0x2d5ff3a42d55a8a7, 0x2d4e6bdd2d094a4c, 0x2cd10e3b2cc4569f, 0x2cbaa7a72cba1837, 0x2cad34cf2cac5789, 0x2ca72d122c8a11e0, 0x2c4562192c43a926, 0x2c3c51b12c2ea7f1, 0x2befc9cf2bee0cb3, 0x2bec73e92be9e46c, 0x2bc3cc902bb568b1, 0x2bae517b2bab9215, 0x2ba247d12ba17315, 0x2b8505a22b7f090b, 0x2b6a9a312b66f176, 0x2b6179e02b4f4c2c, 0x2b4cc3962b43761a, 0x2ae1e8352abfafb1, 0x2a9dc4da2a918862, 0x2a8b2e742a6e2cf9], fw [0x339f22a7339bd115, 0x334ef362334a2769, 0x33362804332c624a, 0x3320921d3305543c, 0x32fa3fa232d4ab9f, 0x32cc5b1132c1a82e, 0x32a3473932934529, 0x325a96253248e50e, 0x323fb5113234303d, 0x31eba99e31cd575a, 0x31aa001631a3498d, 0x3199aacf3197cba9, 0x31943dd8317c9586, 0x316be873315b25c5, 0x314325433134220d, 0x310ffee73104cb77, 0x31010d1230ee55be, 0x30edacb930d7624c, 0x30d748fe30c1d5b1, 0x30c1c3e330b55f94, 0x30b4abef30a33994, 0x30a093223099f016, 0x309998f330837a5d, 0x306a333730353958, 0x3023f443300d82ea, 0x2ffe0dc42fc18a66, 0x2f56af052f52cf15, 0x2f4770b62f40c1b3, 0x2f35cc3a2f2f8de2, 0x2f28178d2f26f226, 0x2f2021452f1834e3, 0x2f067f462ec3dc15], fw [0x374d1e2c374a7b07, 0x3749f31c37331e4a, 0x372fe8ab372c19d1, 0x371f7f9436ea2fd9, 0x36d4979736d0b6cd, 0x36c6ac7436aaf91d, 0x36a08b1a369ac7f9, 0x367d643f36742438, 0x364c50b23635afb9, 0x362b7d97362612cd, 0x3621b72b361a8f6b, 0x360f2220360b1430, 0x35fde69f35c708b2, 0x35c3171a35b8a4ad, 0x35a099f63583950a, 0x35763928355a8132, 0x35546d393546bdea, 0x3535c5573534e310, 0x35319fd43519b651, 0x3516afab34e59332, 0x34dfadac34c47d43, 0x34c1248e34bfb164, 0x34b9bcfd347fa3a0, 0x347ab7d1346e4bf7, 0x344afaf2343f81af, 0x342ae1663428e958, 0x340a2ea03409fe08, 0x3403709633e30eb0, 0x33d99ff433d4a64e, 0x33d089d233ce1f0d, 0x33be0df733ac5c13, 0x33ab46cb33a10365], fw [0x3cabc4073c99cbe7, 0x3c9941eb3c98725a, 0x3c711e9c3c6c48e9, 0x3c62f2223c62a6ae, 0x3c5fdf503c3ba9cb, 0x3c375ee43c3739a2, 0x3c2325c83c208407, 0x3c06232b3c021560, 0x3c016d883be84b41, 0x3bc7f0193bc3c359, 0x3bc30e3e3bb01792, 0x3b9c9f823b8028d9, 0x3b723eb43b65ac14, 0x3b571c993b3fb6bd, 0x3b1c01103b1bde96, 0x3b0fee493b0fc498, 0x3ac9f7013ac7af47, 0x3ab125af3aa4e937, 0x3aa3bab23a8bb572, 0x3a6ebe543a3018a0, 0x3a27566c39ababdb, 0x39ab249639a3cef8, 0x399ee00b3998d197, 0x398988de397ead15, 0x39661b2d3965093b, 0x3925144639058efa, 0x3902757338daaf76, 0x389204fe38806cd2, 0x37fedcb737f2fd81, 0x37e7af2a37df307b, 0x378b8320378ae387, 0x37789b12375b6280], fw [0x408a7a5e4063e71b, 0x4055079f4054e1df, 0x403b2a5f401cc96a, 0x4015afd340116e99, 0x3fd4eb3b3fc2673f, 0x3fbeccad3fad6167, 0x3f768a3e3f6c7e1b, 0x3f6657943f5def46, 0x3f42184b3f3d4160, 0x3f317fb93f296ce7, 0x3f15a4b23f0113c8, 0x3efc50313edd3637, 0x3edcde593edbece7, 0x3eda5fc13ed73cea, 0x3ec7c8433ebca774, 0x3eba709b3eaac951, 0x3ea6e9f63e898118, 0x3e76f8b93e5cece2, 0x3e5a46e03e54f4d5, 0x3e3b46143e0f5111, 0x3e0c1d583e0717c4, 0x3dffb12c3dfd9219, 0x3df281ab3df0ab25, 0x3dea0e233dbad929, 0x3db284133da64af5, 0x3d9c65063d878682, 0x3d7b63443d71fc52, 0x3d5b3f333d53d5b2, 0x3d45f1723d37810f, 0x3d25371f3d1cab21, 0x3d0063053cf26ff9, 0x3cd457083cd3f7e1], fw [0x451130bd45059115, 0x44fe738b44d31239, 0x44d1525744c3fd38, 0x44a91d9c448f6096, 0x446caba54457dc2a, 0x4453d068444c5b43, 0x443e423b44231f9f, 0x441d8f75441a0d4b, 0x4406d65a43f98281, 0x43f6e67043f31bac, 0x43ed00c943b28c51, 0x43af31ea437f750b, 0x437768d0434d08c4, 0x433fe464433226de, 0x43211a21431eab81, 0x4313657f43035693, 0x42fefe5142fdda83, 0x42fda61742f4d2d6, 0x42de118242d50903, 0x42d4036342c72144, 0x42b0b99542adc311, 0x42a371e44275fce0, 0x4268722242612a79, 0x425c15bf42367efe, 0x42333f2e4208c518, 0x41feaa0f41e13f0e, 0x417107e941532225, 0x414356354134558c, 0x4112901b411041d9, 0x4109df4841010d8e, 0x40e2acfc40b69a69, 0x40a230794091714f], fw [0x49b72fcd49a3507c, 0x499e0568496bc520, 0x496b2b2549659c2f, 0x4961cd72495e6b1c, 0x4956fe9d4941d586, 0x4938751b492f0f40, 0x492999c3491e898c, 0x49155ce748ee104b, 0x48de4d2f48da4004, 0x48be5ed148ba2af8, 0x48978cf84894b666, 0x4890d10d4889707a, 0x4865eb604847d9cc, 0x48288bfa47feab9a, 0x47fb0fff47f6d748, 0x47ed1e2d47b9c6f7, 0x478bfbe74784d839, 0x4776bc6a4744e8aa, 0x4730b62847293553, 0x4724a6c7471e7bc1, 0x47055d094704f7e5, 0x46fd90ae46e78e68, 0x46e0313646df9d5e, 0x46bfb3f546be59f2, 0x46a44f03468d5e56, 0x4674241e465431a7, 0x463973a24636e0e3, 0x462b10764608f314, 0x45f9ef0345f4755e, 0x45cc0582459566ae, 0x458999fd45803923, 0x4542b979453ded9a], fw [0x4d28e8274ce68855, 0x4ce6004c4ce169cd, 0x4cd2dc8e4cc8e013, 0x4cb59b1a4cab01ea, 0x4ca2ef184c9c6f95, 0x4c9b0b9b4c941b61, 0x4c91a0244c75d262, 0x4c728a4a4c6451ad, 0x4c4f0aa04c4abfb9, 0x4c4754534c414a74, 0x4c2e53c84c206c27, 0x4c1c85a64c1adbb8, 0x4c03d44d4bf7e728, 0x4bf2f70d4bf07aea, 0x4be3e84a4bde4e21, 0x4bd7242e4bd66f13, 0x4bd558cf4bc37867, 0x4bb000574b9a1acc, 0x4b859f894b6be0e4, 0x4b6a7d6e4b5d4285, 0x4b45b8934b33f1f9, 0x4afbfd794adfecba, 0x4ad560e84ad20ccd, 0x4acd57e34ac693f4, 0x4a87d2c74a82e137, 0x4a6eed9d4a6d2351, 0x4a4d7a124a48601e, 0x4a3ff5e44a3ab741, 0x4a2aeea74a2a2fd4, 0x4a29e8434a220b2e, 0x4a11f48b4a0cec9d, 0x49d9618149cd4631], fw [0x5172232c516682fa, 0x5136c61b5132795c, 0x512fddf7511359d9, 0x50fa10b050e39aee, 0x50cded1750cd7f6b, 0x50b96695509b05a0, 0x50793e3250788082, 0x506842b4504e8b34, 0x504958a4504708eb, 0x5040a375503d08e3, 0x503bbddf50302a3f, 0x501ece554fedd00e, 0x4fe493ca4fdaacaa, 0x4fd677cc4fd5c814, 0x4fd22d824fb42cc9, 0x4fafbbef4fa7a91d, 0x4f77e2994f6a6b26, 0x4f44e08e4f1ef1f9, 0x4f07dce24f07bd4e, 0x4f03902b4efc590c, 0x4ef8a0454ed5d848, 0x4e9ce1ed4e93c0b6, 0x4e8361794e8260d4, 0x4e7b12794e6d250e, 0x4e6a53eb4e6812bb, 0x4e5c2f2d4e5810b0, 0x4e5124344e4ea6e9, 0x4e4345b14e32c9fd, 0x4df6bcdd4db4b078, 0x4da69a0f4d8a8210, 0x4d6c61f04d48d5c2, 0x4d446f0d4d384ede], fw [0x54f1173d54f03e9b, 0x54e1feec54dc3486, 0x54d75e0d54bfbe58, 0x54a70016549edf78, 0x5498200e547e7a16, 0x54753195547522a6, 0x5469d2375456db0b, 0x5453b00054373ad0, 0x542d6e205417f383, 0x540a474553f9d1b9, 0x53f5a50653ef060e, 0x53c4d0f853bee4d4, 0x53b06314538ac9a5, 0x5386e7b2537e6bc6, 0x537d856a535eab21, 0x53523f99534cd3f1, 0x534bcc8753471d81, 0x534587b353403002, 0x5335d47f53320c56, 0x531e09a95315cad4, 0x530454155300930b, 0x52fd481c52f0f3d5, 0x52e7643852df66af, 0x52cc439752b9d89f, 0x52b17b6452a7a2e0, 0x5291945952748b4e, 0x526de24752553e78, 0x5246a00352343dab, 0x522f1c9252279495, 0x520bbe7c520460d2, 0x51d15e5b51ccd4c7, 0x5192cb1451902905], fw [0x5a36520a5a255560, 0x5a2065135a15f1c6, 0x5a0d9d925a08ac02, 0x59dceff459ce10d2, 0x59c0d68459a7d5f9, 0x598ce7cf597d567e, 0x595e0e84594b583f, 0x593cfa98591304bd, 0x590f0d43590d3db9, 0x58ff373d58e1dfab, 0x58c5730758c24455, 0x58a431e2588621c7, 0x585a47a4583b3252, 0x5834d355583365d2, 0x581acb2d57e6a582, 0x57c447ac57b87f43, 0x57a4cdc1579d4f73, 0x57895e2e57769b6c, 0x576c54c157524194, 0x574d9f335726332f, 0x56f859c656e7b968, 0x56e5475156ded380, 0x56d26ddd56bb9619, 0x568f0d30567de431, 0x567c76af56782b39, 0x5674135e566e5615, 0x5667927c5664095f, 0x5658687f5652bb1d, 0x563649b0561bb4d8, 0x56110f29560a533e, 0x55a39e535582f0ac, 0x55647d6c5542396e], fw [0x5d293e205d212b4e, 0x5d1bf2d45d125797, 0x5d0cfc505cf9e92a, 0x5cf573305cf40e98, 0x5ce83b7b5ce63d63, 0x5ce192db5cccb280, 0x5cbe62bf5cbdbc04, 0x5cb64fed5cb15982, 0x5ca77c365c9de838, 0x5c8ea5e05c893337, 0x5c7557165c7080ed, 0x5c6a211f5c59a0a5, 0x5c5976585c1ab9d0, 0x5bfaf1485bed2578, 0x5be30cad5bd808d6, 0x5bd2fcc75bd192e1, 0x5ba261c15b7a39af, 0x5b794d4f5b703f0e, 0x5b6430515b5fed7d, 0x5b559ab85b4b9419, 0x5b4752ce5b45afd3, 0x5b449cb65b080771, 0x5b06a1ff5b0498cb, 0x5aec12015ae5e421, 0x5ae0b8b85acbb648, 0x5aca50965ac9a54f, 0x5aa86c0a5a9030c1, 0x5a879fbb5a86b243, 0x5a7ff7ef5a6fa389, 0x5a688a1b5a66c150, 0x5a60dae75a4c5ebf, 0x5a49fdd15a45a27a], fw [0x6100480b60fec154, 0x60f7edf760f6bcb8, 0x60e85b6460ccc76a, 0x60c82f9660c65622, 0x60c1eca860bedfab, 0x60af56b060a96064, 0x60978bda608be157, 0x60840c316065e782, 0x605c24786058e8e0, 0x6054044a602001ef, 0x60167aac5ff6d537, 0x5ff6bf3d5ff61ecf, 0x5fee0d7f5fcec0a9, 0x5fcb26175fbe50a0, 0x5fac79f45f8b436e, 0x5f8619185f84f206, 0x5f6bd73b5f64fe81, 0x5f451e0c5f0a91a2, 0x5eda6b635ec3db5c, 0x5eb106335ea89072, 0x5ea442cf5e8e734e, 0x5e88764f5e7b7390, 0x5e792bb45e755a93, 0x5e6f90025e6b613a, 0x5e69ba7f5e648509, 0x5e1784d35dfea73a, 0x5dfb07815df0ee06, 0x5dd747485dd5e7d6, 0x5db68b145db3ddac, 0x5dae48d25d8c2c38, 0x5d643c825d5fa603, 0x5d5118c45d4bafb3], fw [0x6604db8365e2b9a2, 0x65dd581265d3c9d5, 0x65cbe55465944d5e, 0x6584fdc56577de41, 0x65554aa3654d554c, 0x653cb8a065320174, 0x651f02e964fc8494, 0x64d1a85764cd9c3f, 0x64bfb4176461a861, 0x64574d41644e483f, 0x643de73a6435184a, 0x641366f763fca7fc, 0x63eeb7b263ea7253, 0x63c3c3e963be6c38, 0x63b20dd76391cc9b, 0x637f698f6379aadb, 0x6363c28f63620fbc, 0x634a5991632669fd, 0x63218504631d2084, 0x630f363e630c90a5, 0x62f2c78462ddff9d, 0x62b279e16287ec23, 0x6286c1106252a706, 0x624c896e62317270, 0x62209f5262209d7d, 0x6217c1a761fd7f59, 0x61f05f6261f04467, 0x61e4bf3061ab681f, 0x61a6611d619f01fe, 0x6199396161858401, 0x6175c3216163ed21, 0x61229b33611a78e5], fw [0x69ece24969d322d6, 0x69d023ab69cbb70a, 0x69cb55c469bb36ce, 0x69b8c6c069b73edd, 0x69a777ee6990b753, 0x6971c8c869716f59, 0x69595076694afdde, 0x69490da8693c3739, 0x690bcfdb68ea25a9, 0x68e70ca868d3b48a, 0x68ceaf9768c829aa, 0x68a84b7b68a567f3, 0x689cb5f668906305, 0x687162896864e1b8, 0x685b4c0368577404, 0x6823962768180467, 0x67fa065767dfc37a, 0x67cbeecc67afd43b, 0x679992a2678de22d, 0x6763838767613668, 0x67599de667588c54, 0x673609d0672eb39c, 0x67066a0066ff97d3, 0x66f8a82666f21f8c, 0x66ed965666e4a2f0, 0x66ca291966c8eb47, 0x669ce1b9668f4b5f, 0x66888f74667e0efd, 0x66786f4b66780a63, 0x66557862663ef538, 0x663c7e0c66246ffe, 0x6621aeef661db413], fw [0x6d595ae56d571b19, 0x6d54b9456d4713fe, 0x6d44a8486d3c9ef5, 0x6d348c236d332e73, 0x6cfe74376ce3c94b, 0x6ce1ee4b6cd45425, 0x6cb6476a6caf4882, 0x6cacc6dc6c94549e, 0x6c6b062b6c66fc5c, 0x6c64c4b16c4fcf17, 0x6c2915766c220434, 0x6c1dc5006c09534e, 0x6bee7b446be4f3b6, 0x6bc4fef46bc2d8ec, 0x6babbd426ba84915, 0x6ba83f166ba8234e, 0x6b93e8bc6b84de35, 0x6b839fe36b796a17, 0x6b78be0f6b642057, 0x6b1d2c6c6af944f6, 0x6acb583d6aca9af5, 0x6ac3f4a46abb4e5a, 0x6ab726fc6aa4f244, 0x6a9297e66a904750, 0x6a8bd9c86a82101e, 0x6a820ee56a5fbf94, 0x6a5e94126a5d5ea6, 0x6a55ead66a49b2df, 0x6a3d77b56a3002b5, 0x6a2a4cdb6a20fe67, 0x6a1e3bf069ff83c3, 0x69fb92b469f14188], fw [0x71762a2d717066db, 0x716839e371553799, 0x71466c2e71449258, 0x71412848712d92e6, 0x712b9008711b1e76, 0x7115c810710b4ecc, 0x70db91ed70d9b6f7, 0x70c6304870c2b785, 0x70ab11e970aaecaf, 0x709545dd708612d6, 0x706c49b5706b5b31, 0x704cfcdf702348c5, 0x70216f51701726b9, 0x7014c60870016e54, 0x6ff2a5096fe2217e, 0x6fd99ae06fd224f9, 0x6fd1b1756fcc2937, 0x6fc60b9f6f97ee8f, 0x6f929be06f4cba88, 0x6f3a42536f287381, 0x6f1f2b6f6f1f058b, 0x6f1df2776f1539d1, 0x6f0985946edd6f52, 0x6edabe296ed820e3, 0x6e90c2746e88bb68, 0x6e7462c46e6d3810, 0x6e6101186e4c0361, 0x6e0a686e6df12931, 0x6de948ab6dc9ebe9, 0x6dbf66a16db834ed, 0x6d981c126d8b9f98, 0x6d8743cf6d797ff5], fw [0x76b5b96a76a4d6f8, 0x769ca458768bd020, 0x7652560d764831c8, 0x7639b4ec76128994, 0x7609b3f075acf018, 0x757ab729756d4062, 0x751de2b97507645e, 0x7505186a74f032e8, 0x74d3201774d10fe5, 0x74ce9c1374cc41e9, 0x74be9b5474943c4f, 0x747a18d974568b9d, 0x74508a5a7443ab4a, 0x741008d174000e4f, 0x73fed70c73c56eac, 0x73a7b4567395de90, 0x738de10a738accdb, 0x737eb6b473618033, 0x735c3bd373456785, 0x7339cad273229713, 0x731ff17a730ecd42, 0x730c549e72fe7ff6, 0x72f1607272d84a0c, 0x72d0e33c72cae296, 0x72c4c74b72c1a393, 0x72b53796727606c5, 0x7272c9e7726ab0f5, 0x725a2d07725186fc, 0x724c7916724c58b0, 0x724317c27242fce8, 0x720895c071e85cee, 0x71bf00aa71aa34e5], fw [0x7b2fa0647b232e7a, 0x7b124a457b0ca662, 0x7afc299b7addfbca, 0x7ace3b767ac0f11d, 0x7ab352d47ab197ff, 0x7aa2659e7a9f3a9d, 0x7a7de1577a7d0849, 0x7a4e5fe17a49f340, 0x7a4842b37a32384a, 0x7a2fc99b7a28bcaa, 0x7a22452479de46e2, 0x79bed6de797d4dd2, 0x79767797793e8125, 0x7917cd1e790889fa, 0x78e7155f78e24f95, 0x78e00ab178d5b03a, 0x78b4a883789f09fe, 0x789dfde7789af68f, 0x787d9ec6786ad4d9, 0x7867134c7864d4b2, 0x783bf2757834d08b, 0x782e10717817ced8, 0x7815fc8a77d7da1c, 0x77c6d03877c33510, 0x77b4460677b32973, 0x778d6bcf777a0113, 0x77717515776cfebb, 0x7730c10e77306e8e, 0x770c08bb77001edb, 0x76fc4b3376f6ab81, 0x76e9385276d2d2a7, 0x76bd316e76b6d090], fw [0x8010d816800b3147, 0x7ff498f07fea4881, 0x7fdf8a0c7fd99cf4, 0x7fd96c747fd2c977, 0x7fc5fb477fa5fcb5, 0x7f9d67a57f93792f, 0x7f61df1f7f61b500, 0x7f5bab887f565d19, 0x7f5132207f326660, 0x7f20c0bf7f1a203f, 0x7f14edf27ef0d027, 0x7ee623aa7edf0b79, 0x7ed9b1d77ecaad00, 0x7ec58f627ec11348, 0x7ead09c17e5e6e76, 0x7e0ec80e7e0ce870, 0x7dd388b77dc33370, 0x7dab57a47d9bbbf6, 0x7d91cb707d8ce0ca, 0x7d882d217d7cb06d, 0x7d76f00a7d60c0bf, 0x7d58091d7d531d11, 0x7d3e4a537d11d50c, 0x7d1170c07d0141f7, 0x7ce7b4fa7c98ada0, 0x7c3509107beb9e21, 0x7bdf0b077bbf8138, 0x7bbf1e177bbced6b, 0x7b9f62937b710efc, 0x7b5f5a6a7b5f54db, 0x7b590b347b507ac7, 0x7b3bd7507b308d41], fw [0x83d1d02983c3a3bb, 0x8385d91a837cbc2c, 0x836f9ca8836e7265, 0x836dce008364f503, 0x8358c85a83517676, 0x834908358341722f, 0x832910868311e0cb, 0x82f1061d82f03515, 0x82edecda82c8986b, 0x82921723828289ff, 0x827e9a9b825909a2, 0x82550638824a9216, 0x821774f881e67619, 0x81dbd77681ca0c8b, 0x81a9cc3e81a1bde2, 0x819fc1c981898b02, 0x817b9ab8815f4df8, 0x815abcdc8159ce23, 0x8154c1c18154891d, 0x81534105814d2589, 0x8142f2068140f3bb, 0x814056a6813ef0dd, 0x81044f0c80f6e007, 0x80eef2c280e22963, 0x80db3ade80db0264, 0x80ba7917809973ab, 0x80884f738085882a, 0x807faa8a80748393, 0x8069b6cc80662c1a, 0x8051cc3d804daf31, 0x804a656d804447d5, 0x8036ab1c802a878e], fw [0x88b30cc18889c34d, 0x887b5e9c88483160, 0x88450c6e88417146, 0x883a734e882d1dc9, 0x88271cc18826f85c, 0x881edd6a88187481, 0x87ef1b0f879bc755, 0x878e889987510edd, 0x8745673787303d71, 0x8723d57787163c45, 0x87059b6186e6337c, 0x86daf9c886ca3165, 0x86c66dfe86a9e3d3, 0x869124d8868a81af, 0x86820c2b865b929d, 0x8655c82a86447d98, 0x863fc60b862d25c7, 0x860c95e385f923df, 0x85f76f4f85eba348, 0x85e0957d85c91947, 0x85975a26858f7ebb, 0x8585a09485515c4d, 0x85412ef285371a83, 0x852ec1d8851ac533, 0x8517739f850de501, 0x84f256fe84e680ec, 0x84d4c7d384c1e780, 0x84bb8d9f84b6c40d, 0x84a79d2484a17bb0, 0x846869a88462ba83, 0x84570c1f8425f08c, 0x84241832841e5929], fw [0x8cbbd9ee8cbaf9f0, 0x8cac0e758ca975f7, 0x8c82cb0a8c6c89ef, 0x8c5e96fa8c46520b, 0x8c0cfc1b8bf3c6cf, 0x8bdd96a08bb17cc9, 0x8b9fe9908b9438fb, 0x8b930ca68b4d0ae8, 0x8b4c77ac8b4674c6, 0x8b45545e8b3f2d53, 0x8b3cb5a18b32611b, 0x8b2294178b1ee33f, 0x8b0dc7e38af98631, 0x8aeebe908ae19c4b, 0x8ad451f28ab99dfb, 0x8aae05d18aa0a691, 0x8aa0815a8a90691e, 0x8a8164ee8a79b624, 0x8a77ad468a75a4e8, 0x8a745b058a6fe5f4, 0x8a57b6c18a4994df, 0x8a432a708a42a851, 0x8a3a09718a35a5f9, 0x8a33e8728a1e8ffa, 0x8a1ab56e8a0d3e09, 0x8a07d8fa89fb8a08, 0x89f6c85089bcbd5b, 0x89a266aa8951e1fa, 0x8948d0ab89310c33, 0x891e58c9891d4634, 0x8902da3088d8d70c, 0x88c9fcf888ba2eab], fw [0x90ee9bb390ee6339, 0x90d0087390c2e1b2, 0x90c28a6690952b35, 0x9069b74690652d12, 0x9060a3a0905dc642, 0x9044377d903abb01, 0x8fdff1368fd95c1c, 0x8fce88698fa8fdac, 0x8fa10dab8f90f729, 0x8f901f008f7515d5, 0x8f5bbf458f4428a8, 0x8f3618258f2b84d9, 0x8f2a29bd8f276324, 0x8f1943fa8efd8c04, 0x8ef19e708ee9c8bc, 0x8ee052ce8ede0dd5, 0x8ed8d0298ed66094, 0x8eb9429e8ea1c1f0, 0x8e8d04448e875d53, 0x8e74c4f28e511ffe, 0x8e43aec58e416fa6, 0x8e3a24a88e2228e3, 0x8e01244c8df957f2, 0x8dee05c48ded25bd, 0x8dd694458dd15947, 0x8d8facf68d88d7d2, 0x8d85508a8d667de6, 0x8d4fe7718d45abbe, 0x8d39ca7a8d315bea, 0x8d25ca388d2597f3, 0x8d24d1958d16e9d6, 0x8d12709a8cf1436a], fw [0x9564bd22955f8f83, 0x95282530952310c9, 0x9515498694f1765d, 0x94eb58c594e7e772, 0x94e0f6b994bee968, 0x94bcebe394b8e500, 0x94b2f91b947ecaf4, 0x9470581c942473a2, 0x9418372a93f4dbc1, 0x93f2d6c493f0cdb1, 0x93e3313993cf4a5b, 0x93c7446b93c286e0, 0x93bdffc993924e9b, 0x938b419f936e714b, 0x9358f01f93573e40, 0x934e2f68934a59bf, 0x932eaee09308140d, 0x92fcd6d192d745d8, 0x92c8ce4c92c5dd92, 0x92b801f392ad0222, 0x9291fb70928ccb4a, 0x9279e4b4925df2eb, 0x925dd32e924848c1, 0x92350fd0921dfdff, 0x9213a00f91fd981a, 0x91f4a2d791efa77c, 0x91dd6d6091c699bd, 0x91bd2d1391b51eb7, 0x91b3229e918e36a0, 0x91593e9a914ac45e, 0x911c99829117afe1, 0x90feee6a90fe7ca7], fw [0x99571342995270c8, 0x9948392e992fe706, 0x992508f2991233ed, 0x991010f698f1295f, 0x98ec37e198e3a191, 0x98dd5dcd98bb28c5, 0x98b8af8498ab6368, 0x98a6004998a53492, 0x987c13c3986840c1, 0x984dd423984a8add, 0x983a7d96981fb0a6, 0x981e1744981a038b, 0x980f0ccf97ed9740, 0x97d03ad597c3a36d, 0x97bc2a8297af282a, 0x979fcfe89783a1eb, 0x97835e11977f6b4b, 0x977e38d3975cf8a4, 0x97453599971be8db, 0x96d5213796b53260, 0x96aee02b96a4dfc9, 0x969f2d8d968ff914, 0x968dfa8a9657bd03, 0x9636753e96330651, 0x962aacd296225856, 0x9616c6e8960dbaf1, 0x95f7911295e94b1e, 0x95e2c9b795a53b1b, 0x95a2df9095988ab6, 0x95968a7c95964f69, 0x9580873e95767897, 0x9574bb7b956b5e27], fw [0x9e6c41fa9e59059a, 0x9e46602c9e39553d, 0x9e2a3b2c9e0de7e2, 0x9e0166999e008692, 0x9dc7db8b9db3f1e3, 0x9db1902e9da8366c, 0x9d9c38a79d95260c, 0x9d90dd689d88e7f9, 0x9d756b759d604ebc, 0x9d4b53b69d4932d3, 0x9d3ddc159d2ca04d, 0x9d2a4aab9d227fdd, 0x9cc48e419ca5070a, 0x9ca0e5559c91ddd9, 0x9c770e359c720305, 0x9c59b2e09c48f688, 0x9c4856f69c2fb8ff, 0x9c26ea159c127531, 0x9bd72cfa9bcb471e, 0x9bbaf1d79b9d1f75, 0x9b8630a19b7ec817, 0x9b6b91759b600890, 0x9b5016769b2ee85d, 0x9afed2bb9ae784a8, 0x9ae745709ae29faf, 0x9ae14cc19adb2fc7, 0x9ad7a80d9ab40766, 0x9ab34cab9a96e444, 0x9a8f62a19a8b03cc, 0x9a347c219a2cb184, 0x9a20f02099bfd43c, 0x999b143e995e9541], fw [0xa31f805fa31a45bc, 0xa2fa096fa2e4e058, 0xa2dc0f64a2d911b4, 0xa2b34c06a2af04ab, 0xa2abc30ea29e1d75, 0xa279335ea265014d, 0xa26169a3a26055d3, 0xa2494957a24870a5, 0xa247deb5a2318df1, 0xa22c7b4ca21c6387, 0xa179ab82a16e5df2, 0xa161135da140c69c, 0xa12a9360a119c73c, 0xa0ff49daa0e7f37c, 0xa0d5eb3ba0c7b199, 0xa07d181ba069fa5a, 0xa04cc49fa03f5fc3, 0xa031a7e5a0188eaf, 0xa014dfb6a00f6b34, 0xa00f335f9ff3889c, 0x9ff366e59fe5ee71, 0x9fbf91ac9facc195, 0x9fa457fe9f978030, 0x9f83e1099f7bc83a, 0x9f570c5f9f4e6647, 0x9f3f53759f2ca4cf, 0x9f283d089f1d76df, 0x9f10ecd99f0a9e43, 0x9f07b8d19efce7f0, 0x9eec30fe9eec1f6d, 0x9ee90e0f9ebaba6d, 0x9ea768509e970683], fw [0xa6fa38c1a6d35a78, 0xa6cbf2f9a6a96937, 0xa6a359e9a6a1fd6b, 0xa6899327a688bcac, 0xa675e760a66105ed, 0xa63f7a67a634aaf6, 0xa619b809a616c6ec, 0xa608f2a2a6067895, 0xa6004f8aa5f9bc43, 0xa5e86f6fa5de3755, 0xa5dc5c39a5c26b09, 0xa5be0daca5b89bf0, 0xa59385bca58d7f15, 0xa56fb293a549bd06, 0xa53d259ea536c65a, 0xa5313551a528bfde, 0xa528aa5ba5234e4a, 0xa4f8ed7ca4e1097a, 0xa4ddcb61a4d54e49, 0xa4d24a3da4c969a9, 0xa4c86d78a4c659f0, 0xa4bab588a49e0f65, 0xa484e68ca4773137, 0xa4699ec6a4604d95, 0xa441fea3a43d62e1, 0xa43c3bffa43829ce, 0xa42ab9d9a41616bf, 0xa413be7ba3d1609e, 0xa3ce5662a3b2cfb4, 0xa3aff76fa3ac152f, 0xa359e867a32bbec3, 0xa32a7dc0a328fec1], fw [0xab6581a6ab36cfc6, 0xab3188e1ab2571b4, 0xab11bc1eab0a97f7, 0xaaf0ac0aaae39629, 0xaae1e02eaad9d0ed, 0xaad42c1faac6ad80, 0xaac2b504aab4cbe1, 0xaab2b857aab1fef0, 0xaa62c60aaa47dcf6, 0xaa3e1072a9e54b8d, 0xa9d33511a9c1d927, 0xa9b834aca9b753df, 0xa9b6d1f1a9b5b4d9, 0xa9aabacda9a37832, 0xa9995510a972f82e, 0xa9457b75a92371cb, 0xa8fcc2a4a8cc1059, 0xa8b82e81a8a23346, 0xa88f7498a882fef9, 0xa87b08cfa86106d9, 0xa85c21e0a85a8225, 0xa851c7fba83a66b8, 0xa82d6460a81784b5, 0xa8102fe0a80139de, 0xa7f11e58a7efd348, 0xa7ee32b8a7cf8b57, 0xa7c1f4dca7b8b09e, 0xa79a7251a79a2511, 0xa799c7afa7986639, 0xa78b8a3fa7588b45, 0xa73412eea72f49b0, 0xa71743b1a70c36c0], fw [0xb013faf4b009bb44, 0xafeca2a8afe29aff, 0xafdae06fafcca27d, 0xafc2cb88afc0205b, 0xafbcbe22afac51c9, 0xafaae105afa8f230, 0xaf85f507af809dcb, 0xaf73e232af3d67c7, 0xaf38bedfaf307368, 0xaf2b79aeaf1b19a6, 0xaeda958eaeb049b1, 0xaeac6903ae958cfe, 0xae93496dae667420, 0xae5a3f95ae4aac00, 0xae2cee7aae19cd08, 0xae176ea9ae0cdd09, 0xadc877e4ada0bc13, 0xad9210e0ad7d9538, 0xad7c48efad6b8c3e, 0xad3e20e8ad35e0b2, 0xad234340ad1f218b, 0xad0b918facf54a6b, 0xacf1b837acefdec3, 0xacc1147bacb8d5a6, 0xacb867dfacb4462a, 0xacb2dc37aca86b5a, 0xac8a6f0aac8a4ca8, 0xac6b4f44ac5ab22b, 0xac1f297cac1088b4, 0xac002039abf54bec, 0xabe8f75dabe7d941, 0xabb9edf6ab9228ec], fw [0xb4522296b44f1b2e, 0xb436c297b42e33a5, 0xb427408ab406b4ef, 0xb4003818b3ef6991, 0xb3e8bb73b3d428da, 0xb3d3a8a9b3c35844, 0xb3b8fc98b398a353, 0xb3965475b38e3abe, 0xb38af202b37ffac6, 0xb37845a5b36f0044, 0xb36733bfb3631c8e, 0xb3438b55b30d6a44, 0xb2fefe5fb2f8412d, 0xb2f273e8b2dfa5d9, 0xb2b0488bb2ad942e, 0xb2aab782b2a5dfc6, 0xb2a2420fb28f903f, 0xb286d7f2b274ca78, 0xb26bb8e2b264fbf7, 0xb24aa558b242ebda, 0xb23fdc21b2292c99, 0xb2177fd5b1f0e446, 0xb1db5ecbb1d483f5, 0xb1cf6d5bb1b1abff, 0xb1980372b18d0c57, 0xb1737461b15b8a15, 0xb147d893b145edcf, 0xb12d2811b12cd1fe, 0xb0fceec4b0fb5451, 0xb0ed51d2b0db126e, 0xb0a12256b022cc09, 0xb021aaadb01f8181], fw [0xb7fcc681b7f4bf22, 0xb7f3e908b7e2ddf5, 0xb7d26ffcb7c01f21, 0xb7bd715db7ad2884, 0xb79494abb787de60, 0xb77b79adb75ecdbe, 0xb74a2f2fb746b50d, 0xb72f370ab72d48d7, 0xb72039a1b71d90d7, 0xb7121ed4b70db56f, 0xb707cf5db6f42396, 0xb6eba461b6eb6acd, 0xb6e98b2fb6df53ce, 0xb6c7bc8ab6befda6, 0xb6bdb69db6b2e72c, 0xb69cf3fcb6894835, 0xb66caf14b660c6d6, 0xb65cb6fab6598b56, 0xb652db3cb6480bcb, 0xb631b0b2b6309dab, 0xb6299de0b627dc6a, 0xb61aca29b616a1d4, 0xb60d2bf1b60ac252, 0xb5fc812ab5a6e691, 0xb5a10993b586177f, 0xb56299dfb561f695, 0xb5508673b54ee893, 0xb51d6209b51349e0, 0xb4f95103b4a8f60f, 0xb484d4a4b484a9fc, 0xb47d21d4b46d5b68, 0xb456d669b45406ab], fw [0xbc626d2abc4488b4, 0xbc3a4a83bc29cbe2, 0xbc23e989bc2134a0, 0xbc095874bc08acc1, 0xbbfb3a16bbe8ddba, 0xbbdff651bbaa7b33, 0xbb9f7de0bb934f39, 0xbb926d44bb7ed282, 0xbb5b3d5abb580d23, 0xbb510423bb2adbaa, 0xbb26bac0bb17a757, 0xbb178a78bb09fee3, 0xbaf8d1f4baf54103, 0xbaf39edabaf2f894, 0xbaed31c2bae78cf4, 0xbae50e6fbae32ed1, 0xbadaf493bad345fd, 0xba6b3a68ba6960f4, 0xba517147ba45d365, 0xba40155dba3a96ac, 0xba33f10fb9ff2f4a, 0xb9d539fcb9cd3817, 0xb9c1a4b3b9a30896, 0xb9a18729b96e60eb, 0xb9615b72b92f94f5, 0xb90d51ecb8fe9161, 0xb8fddcc6b8e63e72, 0xb8b55168b8948ecc, 0xb88a3ef3b85b14b4, 0xb857948cb8529e17, 0xb82b8121b826c128, 0xb822d263b81803e5], fw [0xc12b7c89c1283ce0, 0xc0b7e784c06bf619, 0xc04107bec03e5c91, 0xbfd62c5dbfc70fd9, 0xbf97bdf1bf910206, 0xbf78322dbf6a6677, 0xbf59c947bf54e0fc, 0xbf4c1fb4bf48ef8c, 0xbf4823bdbf1185a3, 0xbf099f74bf07a0a3, 0xbeeb2c34bed50c46, 0xbec8e836bebdc86d, 0xbea6aa42be8ec5c3, 0xbe74f6a6be74b329, 0xbe5ebab8be2569ec, 0xbe104d16be0474b5, 0xbdee72bebde9972f, 0xbdc7f193bdb03c44, 0xbdaa5048bd90bf78, 0xbd8d7d25bd6e1af9, 0xbd3f50b1bd3e5510, 0xbd3711dcbd235773, 0xbd227461bd104108, 0xbd0cf17dbd08ab40, 0xbd058d88bd051a8e, 0xbd033f98bd008cf3, 0xbced6463bce177a8, 0xbcd47550bccc367b, 0xbcb24110bca4fbdf, 0xbc9cbed1bc8ec4ea, 0xbc83f6e4bc8227d2, 0xbc77a29dbc664576], fw [0xc52e8eaac5285e45, 0xc526aab5c50e16dc, 0xc4fffc17c4f6edd6, 0xc4eb979ec4eadf19, 0xc4de46fec4c0373e, 0xc4b951f4c48e0252, 0xc48b4793c480bc3d, 0xc46da5c7c4657b16, 0xc44b585fc43738ce, 0xc42d05f7c422b4d6, 0xc414f12dc40683d2, 0xc402ca66c3fe36fc, 0xc3d30d87c3cc5d6d, 0xc3c146c2c3be693a, 0xc3b14029c3adf7c9, 0xc3944c5ac3935b9b, 0xc3826119c37d3a95, 0xc361ce1ec356ec2a, 0xc34d20b6c32e84c1, 0xc3241bfcc3207e45, 0xc3040546c303c3fc, 0xc2c3a960c2c12810, 0xc2b5a2e4c2953c79, 0xc28a177ac288e106, 0xc285e605c27cea1e, 0xc2667137c2564caf, 0xc222478cc21aa8af, 0xc217a684c20d60e4, 0xc1fe56d5c1c89d5f, 0xc1c6327bc1c614c9, 0xc1ab0e34c16646f7, 0xc15b3968c14ff8d6], fw [0xc97fbc58c974bc47, 0xc93af961c921708c, 0xc9113d9bc9040edd, 0xc9020e43c8fc4b80, 0xc8ebad49c8d54495, 0xc8c23641c8a9bd57, 0xc886accec868f3f0, 0xc85f0733c84a8a24, 0xc83ee1f6c83e5b57, 0xc82f3f3ac806cc7c, 0xc7ad7340c7a89d2e, 0xc78bf1a5c78092ba, 0xc76a9d01c75a15e2, 0xc74aa166c74297df, 0xc73d39dcc73b26e4, 0xc739a726c733d179, 0xc72eb0c7c72eaa6a, 0xc71c8ac7c71b3032, 0xc6e3846ac6e2f78f, 0xc6d25e7bc6cd0eb1, 0xc6cc2b26c6b5eda7, 0xc6afece8c6a7da16, 0xc6974a0cc686d41d, 0xc67abd60c6775ef7, 0xc67225d3c671cb54, 0xc6451187c6410460, 0xc60fe1ffc60e10fd, 0xc6052449c5ecfebf, 0xc5dae2b0c5cc2048, 0xc5b46a68c5a04359, 0xc5918616c55841a9, 0xc54b2e20c536f38e], fw [0xcdb44789cdb225b1, 0xcda0ddfacda0b097, 0xcd8653ffcd8356c4, 0xcd7f0b38cd7d0c1e, 0xcd7763efcd6c7aa7, 0xcd6ba099cd4535c6, 0xcd307d46cd187b63, 0xcd08d495cd00c538, 0xccd10859ccc5a1e5, 0xcca80818cc933f6d, 0xcc7f440dcc7737d2, 0xcc6ca192cc64ae65, 0xcc5763ebcc489bec, 0xcc3d2cb7cc374a9e, 0xcc118b6fcc032595, 0xcc02b77acc00701e, 0xcbf9177dcbe5294a, 0xcbba2b4dcba6b00e, 0xcb634aa5cb5ae961, 0xcb3fa802cb0d0924, 0xcb08941acaf86f44, 0xcae9769ecae79d2a, 0xcac44c25cac029f6, 0xcab8d2e2ca8fc9ae, 0xca7e9cbfca7cc1c9, 0xca4df781ca4d04ea, 0xca40279eca360578, 0xca1e3aa2ca07a24b, 0xc9e8b6fbc9e76743, 0xc9df97a8c9b6696b, 0xc9b3ccb4c99913d9, 0xc995c918c98a4960], fw [0xd25f674cd256b0cc, 0xd24b01dcd246d995, 0xd211b7aad200a985, 0xd1eeb9dcd1defd47, 0xd1de22ccd1dbfe34, 0xd1cb3c49d19e71e5, 0xd15c4150d1529d94, 0xd140fc40d1368303, 0xd11d0be5d0faba03, 0xd0ee7d8bd0ea324f, 0xd0e04caed0db9137, 0xd0cd3899d0bdda07, 0xd0b2ae84d07f56ee, 0xd06e31b4d05be5c0, 0xd056cd20d018313e, 0xcfff1e13cff66c4f, 0xcfd31d32cfc80815, 0xcfc5a400cfc2958c, 0xcfa84980cf859b8d, 0xcf72cc5fcf6ef815, 0xcf6841d1cf53487c, 0xcf1dc1fbcf1afc26, 0xcef332dccee86d1b, 0xcee1ab21cebd4534, 0xceb595e7ceaffa2b, 0xce71a6e5ce6f4cbb, 0xce6b33b0ce5b965d, 0xce3d54f5ce3132cf, 0xce0bb95bce056017, 0xcdf7f6f8cdef88ce, 0xcdef47f9cdeb243e, 0xcdd2b426cdb51e47], fw [0xd69af2bdd69a34f2, 0xd68c4d33d68abfcc, 0xd68522ffd66dceda, 0xd6680108d652f26a, 0xd64a5c7ed6443e0f, 0xd63bb872d62171d2, 0xd61e7f8fd5ff229c, 0xd5df811dd5d67630, 0xd5baf314d5b52fc4, 0xd5b3a42ed5a9814e, 0xd5a4e6ebd5a166d8, 0xd572594cd5616f9c, 0xd55d4a54d54a5463, 0xd545699dd53e7374, 0xd5218206d520d13e, 0xd5169544d4e3b74c, 0xd4d39813d4ccb2c9, 0xd4bb77cfd4b32957, 0xd4ae16e2d4a8bee6, 0xd4a68136d48db81b, 0xd481069cd46bafe6, 0xd45eb934d45149bd, 0xd441fd22d43dae77, 0xd4128890d3f4b477, 0xd3f1ca8ad3eb4d85, 0xd3e66e5cd3b89693, 0xd3a7ad2fd38627b8, 0xd377c2bdd3663f75, 0xd3619d01d34da83b, 0xd33fc4e6d2e6284e, 0xd2c455d7d2bfd6c8, 0xd28b9d1ad27c930b], fw [0xdacef3b4dacc33b7, 0xdab7f70edab23ed0, 0xda91fd94da87d68f, 0xda86e437da6723c9, 0xda47d007da36951d, 0xda25f5a1da0cc19e, 0xd9f8c63ed9f2f87d, 0xd9f0ba03d9dbec99, 0xd9ccdb00d9b93597, 0xd9881d1cd983758c, 0xd97ca7c6d975c119, 0xd96e2409d952d7ff, 0xd94e5a36d94cba67, 0xd9407277d933a63f, 0xd931c6a1d91e9d57, 0xd9194aa8d917dd9b, 0xd90d1406d8d59716, 0xd8cf4ef6d890345c, 0xd882164bd8689a34, 0xd8641e1ad8096b8a, 0xd7da9d36d7c0d415, 0xd7bda7c2d7bca768, 0xd7b9631ad79ac6fd, 0xd7965e6bd794c3c2, 0xd77a7554d76cf410, 0xd76bb246d75e023b, 0xd75576d0d74e87b9, 0xd73429ddd72feb9c, 0xd72b37f3d71791b3, 0xd703cb91d6f7dc7e, 0xd6f59b2dd6debc0d, 0xd6cb5710d6b47b92], fw [0xdfe7886adfcee090, 0xdf8eae1adf82096f, 0xdf73f889df73e260, 0xdf6866d1df628423, 0xdf583781df3b816a, 0xdf0e0799ded8b232, 0xdebb912bdeba7e71, 0xdeb0efd3de8e1326, 0xde8992ffde59cedf, 0xde44a453de448682, 0xde0b57cdddee33c5, 0xdddfe6adddd5903b, 0xddca5a12ddbdb76e, 0xdda378ccdd5da73c, 0xdd43de1bdd3921bb, 0xdd2f6143dd07ee46, 0xdceaddc8dce2ea9b, 0xdce0b968dccc164d, 0xdcbeb3d6dc852ebe, 0xdc8307f6dc780f3a, 0xdc6ac4c0dc622188, 0xdc4dcb96dc401f79, 0xdc3521f5dc2594d1, 0xdc1599d6dbc54c38, 0xdbc062afdbb9a7a1, 0xdbb0b537dba5714c, 0xdb8865cddb7ee248, 0xdb6e4a36db6db149, 0xdb5a7d63db01b4af, 0xdafcd8f5dafafdff, 0xdaf715a3daeee8ab, 0xdae6600edae5fcd8], fw [0xe47c50f6e46c463a, 0xe46989bbe454ea3e, 0xe4479fe5e41c200a, 0xe418afbae3feae5a, 0xe3e5b323e3bdc040, 0xe3bc9e24e3b67863, 0xe3b673ace3a8f3ec, 0xe3868145e3861a44, 0xe345717ce32ecc86, 0xe321f1dfe2ebdb7d, 0xe2e19493e2d3379d, 0xe2c52fede2c2a682, 0xe2b2ca4be29e7be6, 0xe294540de28bc2ba, 0xe283cfafe2741fca, 0xe25d397de25b2c16, 0xe249787fe2200367, 0xe212d3bfe20d0cbb, 0xe1f994abe1f25e1c, 0xe1e67b57e1e53217, 0xe1d96a89e1d78e36, 0xe1d0289be1c21357, 0xe1bb7f53e1b730a8, 0xe1b411c2e19b481b, 0xe14f5aa6e149e3d8, 0xe13886d5e1306cba, 0xe12f12aee101de60, 0xe0f144eee0e6d856, 0xe0e67484e0d66507, 0xe0c5befae0b94717, 0xe059816fe0510973, 0xe000c421dffbf4ac], fw [0xe8d922f7e8ce8fab, 0xe8be1fa2e8a5dcd1, 0xe8957720e8903457, 0xe871cb48e860609f, 0xe858d96ce830f0d4, 0xe80f69e6e7c7f0f3, 0xe7b31c92e7b0174e, 0xe7ae27d2e795cde9, 0xe786a16fe78207c7, 0xe77361e3e74fae36, 0xe749e238e732b7c8, 0xe7172c66e708fc02, 0xe6d9cbd9e6c7dc67, 0xe6c24711e6b9f4a8, 0xe6b832bce6993196, 0xe6981f88e6778674, 0xe6718a24e6656ee9, 0xe64f1947e61f5c68, 0xe61bc1d6e601a1cc, 0xe5ebd460e5d4af8a, 0xe5c3a5d3e5b2b0af, 0xe5957865e58e74e2, 0xe586bc81e5724ce9, 0xe5686d8fe562ece0, 0xe551d449e54f297b, 0xe5463000e5293e64, 0xe50e45f3e4e67641, 0xe4e603a3e4d6665b, 0xe4d1c76ce4ced8a4, 0xe4c59ee9e4be7de5, 0xe4b84f61e498743d, 0xe4983b3de48fb39d], fw [0xec031530ebfd1e7e, 0xebd140deebcb7665, 0xeb92431deb8ceb4a, 0xeb67b5f6eb64390e, 0xeb50bb53eb3aec66, 0xeb314172eb267091, 0xeb20f261eb1039ca, 0xeb01bc8aeaf0f9c0, 0xeaf072cbeae4df72, 0xeac59fa5eab0c591, 0xea913217ea8d48ea, 0xea8afdd4ea7aa9b3, 0xea7a1289ea770274, 0xea6ef639ea62c7b6, 0xea61b12cea53db99, 0xea4cd6bdea3cb133, 0xea383607ea366124, 0xea3651d5ea2e2a9d, 0xea202273ea0c2713, 0xea041ad8ea01b1c2, 0xea0038e5e9fae3fc, 0xe9d87b05e9d45df9, 0xe9d11435e9c23cf8, 0xe9beaeade993fe00, 0xe9905064e990089b, 0xe98f1c07e98da7fa, 0xe98775c5e960160a, 0xe95bf37ae953df6d, 0xe953d34ce94caa0f, 0xe93329d2e92a9584, 0xe9005281e8f68ae2, 0xe8e863c8e8e7337a], fw [0xf067dc9bf05f75d7, 0xf0583d32f04c778d, 0xf03c28b3f034bf0a, 0xf018706ef00cea50, 0xefb172feefa961b1, 0xefa20eefef9ba065, 0xef966afaef8c55f0, 0xef868eecef5687bb, 0xef554764ef4951d3, 0xef3b9588ef38baa7, 0xef162d83ef0fc180, 0xef0e5371eeedc636, 0xeeec1307eed80b15, 0xeecddf46eec8dcd7, 0xeeb1abefee84eaea, 0xee6d2fb4ee630c60, 0xee5ff6b5ee3b9c26, 0xee145681ee10fcb4, 0xee0b4f6aeded740f, 0xede9694bedbd8059, 0xed94f0d0ed8b10b5, 0xed7aa760ed610a9b, 0xed5d60c6ed387d7d, 0xed2479c7ed214c65, 0xecee953beced6491, 0xece8c918ecdf3101, 0xecd214abecd1c334, 0xecd1b9b2ecb126d0, 0xec88059fec56e42c, 0xec5373c6ec519354, 0xec3e6857ec3097b8, 0xec1cef86ec0c8907], fw [0xf5375bfff4f9d716, 0xf4d3b9b0f4c36469, 0xf47fc7a5f4710efa, 0xf463ef59f44cc86d, 0xf43bfc76f431fa05, 0xf404567af3f913f8, 0xf3d12115f3a5caeb, 0xf39a6c2bf397f0ba, 0xf3954407f388caa4, 0xf37f46b8f3777d9a, 0xf36a17b3f342f575, 0xf32fd1b7f3276b2d, 0xf307f713f2ffe441, 0xf2ff3c52f2f1108a, 0xf2d2f1d8f2d2c78b, 0xf2cb860cf2a50791, 0xf2920a41f2709a52, 0xf2636e4df25f85d4, 0xf24324c9f23dfe31, 0xf239bb89f231d192, 0xf231b6c0f21d9708, 0xf20e2d36f2063bc4, 0xf1f892ecf1f36c2f, 0xf1eaef0bf1cee028, 0xf1c12216f16f3ce6, 0xf15f3554f1427383, 0xf137834df12a4d0c, 0xf12668e3f122761d, 0xf1000376f0eb23a4, 0xf0cca7ecf0bef3ad, 0xf0a55547f086dd6c, 0xf0840763f06ee9b4], fw [0xf93a2dfbf917a5f1, 0xf914c072f9109aab, 0xf9031afcf8fc07fd, 0xf8fa944ff8f0077e, 0xf8efd0f2f8ea3536, 0xf8e1f080f8d18077, 0xf8aac3a3f89ff2c2, 0xf8843accf8797033, 0xf85f7ef1f8475e0e, 0xf83c9df8f83a1155, 0xf82e5384f81ed48d, 0xf7d57409f7cf1855, 0xf7cdd7bbf7c37823, 0xf7ba69dcf7af31bd, 0xf758080ff746189d, 0xf742bfeaf73830de, 0xf7165bbef70d8031, 0xf70b307df6d575ab, 0xf6cd557df6c2b80f, 0xf6ab805df69d989e, 0xf677e1f0f6746386, 0xf66a1096f65d72d6, 0xf649f4eff64811dc, 0xf6421a0ef63ee8ab, 0xf637a1d3f6268970, 0xf6240790f62283e9, 0xf61db6aef604f8b7, 0xf5f338b7f5e39091, 0xf5d6850af5d4d7c2, 0xf5d1d803f5cd00d3, 0xf57cde27f564b277, 0xf554a291f53a1af8], fw [0xfcfc29edfce51a87, 0xfce147bcfce00331, 0xfcdded08fcdd0581, 0xfccec995fcafb046, 0xfca9300bfc9b2bbc, 0xfc9b0022fc986520, 0xfc831018fc7feb8d, 0xfc7cec60fc70ef19, 0xfc6e0452fc6d8bbb, 0xfc674867fc44d809, 0xfc414120fc30505b, 0xfc2892acfc24280b, 0xfc137a12fc0c23a0, 0xfbe63b95fbded73a, 0xfbcfa402fbc17295, 0xfbbbbe98fb6f35f6, 0xfb6c679bfb6a180a, 0xfb66f640fb625359, 0xfb59fc09fb0492e6, 0xfaf9b10ffab6723d, 0xfaa3484afa9824dc, 0xfa8a8fe0fa7a07af, 0xfa4b96dcfa49392e, 0xfa40f74afa0d583d, 0xfa05b1fbf9f0660e, 0xf9dbad1df9db60ef, 0xf9b81266f9b7ea88, 0xf9b16608f9a27cdc, 0xf99671b7f97ca165, 0xf97786d4f9656fb0, 0xf95d8834f9553731, 0xf94ccbe1f9468aa7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfff9e33dffda4ba7, 0xffb9d1beffb6ccef, 0xff9fb6c5ff99efc1, 0xff7c812eff4ef65d, 0xff1d3944ff160729, 0xff12e31dfefab3f8, 0xfeee079ffee55d8a, 0xfee1a81bfede32eb, 0xfead0b6bfe9bf84e, 0xfe8f38eafe7938e7, 0xfe76671afe73578a, 0xfe56325afe481d7f, 0xfe459830fe439aab, 0xfe411a37fe39a7e3, 0xfe27b756fdfd8994, 0xfdfcabebfdf706e4, 0xfde345d8fddf46d1, 0xfdbda9ccfda145c4, 0xfd98cc65fd746b70, 0xfd6ba0c7fd6add40, 0xfd565a9ffd4ff5e8, 0xfd44ae91fd423c7a, 0xfd0c6f81fd00c566]]
set_option maxRecDepth 100000 in
def HTl7 : List ℕ := [fw [0xe84bce20e55f29a, 0xe28459a0dfc7a04, 0xddc8a0e0da9bfc6, 0xd9dc8e10d60dc93, 0xd5dce0b0d32124b, 0xd0d81cd0ca0c030, 0xb7e69a20ad1d726, 0xacfdcd50a591406, 0xa2344010985a5d6, 0x93af4cb092ea5ce, 0x8d37e3f080ac57f, 0x7daaa8607ba7980, 0x754e325070e9715, 0x6e6e53006c64e17, 0x6bf6f61065b72b6, 0x64b7631064b02ad, 0x63fb43305fdbd02, 0x5d636c005b3938b, 0x59856c3056eabc0, 0x53a677905384cba, 0x4d5d19a04aaffc6, 0x48e764b045d0e7a, 0x3aa936403742b36, 0x36ad7f90365c758, 0x35b3f8303468309, 0x2ba4727024e9821, 0x1dd718f0172962e, 0x14b408b0129979f, 0xed5a3800c87a2d, 0xa953ed008e285a, 0x6a92c0004c740e, 0x450842003b2d39], fw [0x1e396db81da98ea9, 0x1d8a97381d76185e, 0x1d544b001cebeb3f, 0x1c28f0dc1bcd7ce1, 0x1bb06bbb1b6ba836, 0x1b4e190b1b301545, 0x1b043cfc1ad7503c, 0x1ace87601a80f01e, 0x18f7ebd318a1bab0, 0x1897bef81842e358, 0x18030eb717ee0b5b, 0x17d31f5b176843fa, 0x17547fda1733ca4f, 0x16e3080416affc54, 0x1684827f162bbdfc, 0x15d609fc15abb798, 0x153a648014db4ab0, 0x14c018fe14881946, 0x148639a813f70543, 0x13dad3f613ac09ae, 0x137e38ce137d3f66, 0x12df0d7d12c3342e, 0x12585c3f124c5c9b, 0x12339bd5120d9b6e, 0x11fa9f6311c9cbff, 0x11bad8b511a8d913, 0x11757ad31149fc95, 0x114249c6112ae937, 0x1108c05110c34478, 0xfcc22b90fcbb1db, 0xf7c61dc0f3ed5c5, 0xf039ebc0edb4202], fw [0x2d094a4c2d063618, 0x2cf041dd2cde5597, 0x2cd31df32cb180b0, 0x2c7b8b462bee3e52, 0x2bee0cb32bb90eca, 0x2b63d2aa2acfd780, 0x2a9dc4da2a9bc383, 0x2a9188622a656d70, 0x2a5714602a271b9e, 0x29abf7312984cdf1, 0x2976280929333411, 0x290b4ca8288610b2, 0x2877bfcb286cd62b, 0x28634b662850d9f5, 0x26f04d6c26224ee4, 0x25a37af5257c90e8, 0x256c5fc52506557c, 0x249b7a1b246967e4, 0x246756fc24163e25, 0x23f00fc123c14579, 0x23aaad22238d5b0c, 0x238bc1d22322c72f, 0x228e735c227e8fc8, 0x22756346225e0d10, 0x223914eb21ae5653, 0x20edac3d20965e8d, 0x20868f4120701988, 0x203a4b1a1fdc31fc, 0x1f81daf21f808b5c, 0x1f7e66c71f4ee508, 0x1f434e301e99f8ad, 0x1e799c481e3ef314], fw [0x3bc30e3e3bb01792, 0x3b9c9f823b8dc09d, 0x3b723eb43b571c99, 0x3b2bf2a43ad55096, 0x3aa792ed3a68d1c0, 0x39b1704739a3cef8, 0x398f9b273978afc5, 0x3950d9fa39251446, 0x38eb62d1386d6e8e, 0x385e15dd384a2d59, 0x380c587637e7af2a, 0x37ddf1e037d91c2e, 0x37789b1236aaf91d, 0x362883b9362612cd, 0x35c5087e35b8a4ad, 0x357639283569faaa, 0x34dcadb634bfb164, 0x342ae166340a2ea0, 0x33d99ff4339bd115, 0x3319e6b132ce3952, 0x32c1a82e3291f09d, 0x3214e59131c7321f, 0x315b458f312ef8fb, 0x30c82b2d3035e0d8, 0x3025ee9430160396, 0x2ff7244c2fc18a66, 0x2fad2b742f7e612c, 0x2f7287c52f56af05, 0x2f1de9122f0ff826, 0x2ee53ad12ec3dc15, 0x2e97687c2e498c0d, 0x2df8bc832d93830c], fw [0x493f8d7b492f1d72, 0x492999c348fdc8f2, 0x48f05c4548a574d5, 0x4890d10d481fb94b, 0x4806138647770335, 0x471941d6468cbfa6, 0x4671a60b465431a7, 0x464dfe7945ff72b2, 0x45f9ef0345e7278e, 0x45c0b18545b437ac, 0x45a26314457a9142, 0x44c3fd384456b0f3, 0x441a0d4b43f6e670, 0x43af31ea437768d0, 0x433226de4329f5f4, 0x42d4036342a96f49, 0x42a49cd4427e0a8b, 0x42612a79423f495e, 0x42333f2e42284666, 0x42213c0541532225, 0x4108c07f404941ad, 0x403b2a5f403a712a, 0x402b67aa401cc96a, 0x3ffc9d623fc2673f, 0x3fbeccad3f9bc531, 0x3f317fb93f3149e7, 0x3ebd6b5d3e898118, 0x3e3b46143d0c960b, 0x3cf13dc03c8697a6, 0x3c47d6793c375ee4, 0x3c2cc70f3c1b0d91, 0x3bca9e9d3bc8beff], fw [0x5903bd1a58b7bea2, 0x57e6a58257a103fd, 0x57780cf3574022be, 0x570d58fe56e54751, 0x56403c9756110f29, 0x560a533e55647d6c, 0x552e544554770c11, 0x54165c7f53b06314, 0x53a0cf87537e6bc6, 0x53620e5a534587b3, 0x53234d2d52c04bbd, 0x52748b4e52004486, 0x51d15e5b51bfd218, 0x5172232c516682fa, 0x50e1470450b96695, 0x50788082504e8b34, 0x5040a37550073984, 0x4fdaacaa4fc94f3e, 0x4fb984de4f8aba96, 0x4f77e2994f26bec4, 0x4ed0cc324e5c2f2d, 0x4d4fff8b4d384ede, 0x4d1547624ce6004c, 0x4cd2dc8e4cab01ea, 0x4ca2ef184c941b61, 0x4c75d2624c710932, 0x4c2e6e664bf84612, 0x4ba121724b7f82f2, 0x4ad0a8564acd57e3, 0x4aa1de0e4a636dca, 0x4a4d7a124a11f48b, 0x49f2cf7c49ccf14a], fw [0x685774046831e01a, 0x67f6fb8367b92ca4, 0x67afd43b677f94e0, 0x677dafb667599de6, 0x67466a49671bc2f4, 0x6710261566df03bd, 0x66a5f3c366a2ffd4, 0x66786f4b6673b828, 0x663ef53865944d5e, 0x63fca7fc63b5deca, 0x6391cc9b630c90a5, 0x62ddff9d6266e79c, 0x61d41f2561bd2718, 0x611380fe60f7edf7, 0x60c6562260af56b0, 0x60978bda6086340a, 0x6058e8e05fee0d7f, 0x5fcec0a95f68d189, 0x5ee42d075ecbf0d5, 0x5ebb20695db68b14, 0x5d4bafb35d293e20, 0x5d212b4e5d08745d, 0x5d04cbe35ceeda28, 0x5cc673bd5cbe62bf, 0x5c7682485c3926c9, 0x5c3270655bfdbf28, 0x5bd192e15b703f0e, 0x5b296fa45ae5e421, 0x5ade566c5a4c5ebf, 0x5a3faa735a0d9d92, 0x59a7d5f9597d567e, 0x59427e47593cfa98], fw [0x747ad435745885ee, 0x7443ab4a73ed8741, 0x73dc283c73c93f9f, 0x735c3bd3734edb48, 0x7345793673456785, 0x72fe7ff672f16072, 0x72695ed0723a9488, 0x71762a2d716839e3, 0x71537ce1712b9008, 0x710b4ecc70db91ed, 0x708612d6706c49b5, 0x706c1f1a7021af90, 0x70016e546fcd7321, 0x6fcc29376fc60b9f, 0x6f929be06f7c325e, 0x6f7478286f1af153, 0x6edd6f526e5c8062, 0x6e2790df6df98c43, 0x6de8cfb26dd23a35, 0x6dcac1fb6dc12a87, 0x6d572fc96d44a848, 0x6d1347bc6cfe7437, 0x6c922d246c7bfb5e, 0x6c63b75a6c049f7c, 0x6bef676d6b8bdc5c, 0x6aca9af56a8bd9c8, 0x6a7c3de26a74ac35, 0x6a5fbf946a20fe67, 0x69ec414969e3ef28, 0x69da839e69d6003c, 0x699bc27168a3752f, 0x6895a77c68886a8a], fw [0x846144f683f80839, 0x83953e28827e9a9b, 0x824a921681f18008, 0x81ca0c8b81c67cb6, 0x819fc1c9818ee416, 0x81898b028155aa6d, 0x815022e9813ef0dd, 0x81044f0c80f0381d, 0x80db026480c85d79, 0x80b176f0809973ab, 0x8051cc3d804a656d, 0x801437b57fc5fb47, 0x7f61b5007eb1471c, 0x7e0ec80e7dfc02ad, 0x7dc333707d531d11, 0x7d46f5527d1170c0, 0x7ced55d77cd24263, 0x7cae2c9c7c98ada0, 0x7c0a18927bfa0d23, 0x7bba4a9d7b59a4e1, 0x7adfbc267ace3b76, 0x7acc57ed7ac0f11d, 0x7a2fc99b7a224524, 0x7a1b086a79e18c85, 0x793e8125790310a4, 0x7834d08b77c33510, 0x774f826d774aefc6, 0x77213c0a771d3201, 0x76ec375e76d2d2a7, 0x767e8608764831c8, 0x7588c37675707db4, 0x7507645e74d32017], fw [0x9332a5f993144504, 0x92d583d792350fd0, 0x91e57e7790c28a66, 0x9091e386908b14fb, 0x9069b7468fce8869, 0x8f90f7298f542026, 0x8f1943fa8efd8c04, 0x8ed8d0298eb4796e, 0x8e97f44b8e69ba4e, 0x8e6656c28e3bb64e, 0x8e2af9218e147d96, 0x8e0f63828dee05c4, 0x8d16e9d68d0d4412, 0x8cde79ca8c46520b, 0x8b9835c68b59cce8, 0x8b4d0ae88b3cb5a1, 0x8acf643f8a44a6e1, 0x8a2363e889d83a01, 0x89cbe3c18981d8fb, 0x88d8d70c88cca604, 0x88c9fcf888b76f1c, 0x88ae523788a292ef, 0x886db4c2883a734e, 0x882ef395882a2228, 0x87b72cfe879bc755, 0x873092d686af593e, 0x86934caf8691e6dd, 0x8674dd0886070ef3, 0x86003523858f7ebb, 0x8572e82f85515c4d, 0x85436c0384e680ec, 0x84a8ba018462ba83], fw [0xa29b0cc0a26c4278, 0xa26169a3a2598b03, 0xa22c7b4ca153aac7, 0xa11fd5f9a119c73c, 0xa0e7f37ca0c7b199, 0xa0c65dd3a061e501, 0xa02fca789fa27d84, 0x9f9780309f96da5c, 0x9f2ca4cf9f07b8d1, 0x9eb9f2849ea768d9, 0x9e23a2249d44f5ac, 0x9d227fdd9cc35521, 0x9ca5070a9ca399db, 0x9ca0e5559c770e35, 0x9c74cf939c21155d, 0x9c15a56e9b76f975, 0x9b6d2dbd9ac49522, 0x9ab34cab9a95cada, 0x9a4a1ff79a347c21, 0x99bfd43c99ac9d5c, 0x997dd31499773cf5, 0x98b944f398b8af84, 0x98b5f3c4984dd423, 0x981a038b97c8982d, 0x97bc2a8297af282a, 0x974d82c79729ec34, 0x971be8db9629a278, 0x95cb7efd958cbdd0, 0x956e7e0e95154986, 0x94bee96894b2f91b, 0x94568648944a9dbf, 0x940b690e93bdffc9], fw [0xb251f2e5b242ebda, 0xb1e08effb147d893, 0xb1008fa0b0524055, 0xafc2cb88af7cf8a5, 0xaede4cacae93496d, 0xae67baa8ae480fb8, 0xae3fa0b3ae28f97b, 0xad9b065cad9210e0, 0xad43da59ad05192c, 0xacf54a6bacefdec3, 0xacc1147bacb8d5a6, 0xac8a6f0aac1088b4, 0xac053314aad9d0ed, 0xaa3e1072a9d83d2b, 0xa9d33511a9c1d927, 0xa95f3330a9585eb0, 0xa94df91ba94c1fa7, 0xa91d555fa8f07ba6, 0xa8df9b90a799c7af, 0xa6cbf2f9a6a9c1db, 0xa68f30a3a6899327, 0xa67af793a675e760, 0xa63f7a67a634aaf6, 0xa61c74e7a5edaa9f, 0xa59385bca57fb2af, 0xa53d259ea528aa5b, 0xa50554e1a4f428aa, 0xa4ef60a3a4a36e65, 0xa495a268a3f60893, 0xa3aff76fa3549d40, 0xa2fa096fa2f4761a, 0xa2e4e058a2d22844], fw [0xc27c1959c2678f85, 0xc1fe56d5c1eecc65, 0xc1c89d5fc1025993, 0xc0b3c217c06bf619, 0xc063ad9abfba7757, 0xbf54e0fcbee6275e, 0xbed50c46be6d643e, 0xbdb91b2fbd8d7d25, 0xbd3a99fdbd227461, 0xbd051a8ebced6463, 0xbcb24110bc57cedd, 0xbc29cbe2bbb922e4, 0xbba86098bb934f39, 0xbb140670bae50e6f, 0xba6b3a68ba6960f4, 0xba3a96acb9615b72, 0xb95f807cb95dd7c6, 0xb933f66bb930b634, 0xb8eeb479b875f159, 0xb82b8121b72f370a, 0xb70fafc0b6fa2d0f, 0xb6befda6b69cf3fc, 0xb696eca0b65bc951, 0xb631b0b2b5fc812a, 0xb5f7b7fab5bd1d58, 0xb57ef4dab51349e0, 0xb46d5b68b4096968, 0xb3ef6991b3bdd1bc, 0xb3b8fc98b38f0774, 0xb37ffac6b37f108f, 0xb3504647b2e58919, 0xb2b0488bb2a2420f], fw [0xce449314ce15c8cc, 0xcddd2fcbcda3331d, 0xccc5a1e5cc88171d, 0xcc726eeecc64ae65, 0xcafcf615cae79d2a, 0xcab8d2e2ca986438, 0xca7e9cbfca7cc1c9, 0xca585a16ca4df781, 0xc9f785d3c9c8bb8b, 0xc974bc47c93af961, 0xc932a515c92ae70e, 0xc8f42d8fc8ee7c00, 0xc8ebf4fac8d054aa, 0xc8c23641c8184490, 0xc7e12a3fc7ca9bb1, 0xc7ad7340c760c36e, 0xc73b26e4c71c8ac7, 0xc71528d6c686d41d, 0xc6775ef7c612aa4f, 0xc60e10fdc5fd3110, 0xc5cc2048c5a04359, 0xc5973a45c5918616, 0xc56d7e7fc536f38e, 0xc526aab5c5261464, 0xc51e7725c4c0373e, 0xc4a16ebfc46da5c7, 0xc418f46ec4031872, 0xc402ca66c3d30d87, 0xc3b9938cc3b656c6, 0xc3b08e14c3944c5a, 0xc37d8e70c3369f89, 0xc31ae793c2f4dc79], fw [0xdfcfa443df8eae1a, 0xdeba7e71de79bda8, 0xde640096de59cedf, 0xdd9f963bdd124947, 0xdc55cf37dbb7233e, 0xdb7ee248db7bf66f, 0xdb31eee8dafcd8f5, 0xdae5fcd8da9342ef, 0xda91fd94da793be8, 0xda5cd5f6da0cc19e, 0xd9f8c63ed9f0ba03, 0xd990e120d97ca7c6, 0xd9407277d9376e44, 0xd908a3fcd8824ac3, 0xd882164bd8200593, 0xd7f62e73d72feb9c, 0xd703cb91d6b47b92, 0xd6a3460ad68abfcc, 0xd63bb872d5aa9b1a, 0xd59cb35bd58b4e44, 0xd53ef47ad53722cb, 0xd531d7fad4d39813, 0xd3eb4d85d3996e3b, 0xd2fa558fd2b03e66, 0xd287ba81d26d089b, 0xd264f5c9d1defd47, 0xd1ba6982d11d0be5, 0xd0f7e9aad0ecc367, 0xd0a271bcd09469c4, 0xd0157b5cd008ec5a, 0xcfca2b2dcf90293a, 0xcf51680dceeba074], fw [0xef6e89cfef5dc177, 0xef5a1468ef3b9588, 0xee86bc83ee5ff6b5, 0xee57f23beddb3025, 0xed610a9beced6491, 0xecd1b9b2ecb74fd6, 0xec1cef86eb9bceec, 0xeb61330eeab3a61c, 0xea8fadb2ea74e4ef, 0xea4b21e5ea383607, 0xea16ea92ea136475, 0xe9b4a53ce98f1c07, 0xe940dc2ce93329d2, 0xe930a56fe8e7337a, 0xe8ce8fabe8a0064e, 0xe88ab6f7e85becaf, 0xe84a4326e80cc520, 0xe7b0174ee732b7c8, 0xe72bfc5fe6c7dc67, 0xe6b9f4a8e6b57b63, 0xe6981f88e64f1947, 0xe642a071e5c9dd51, 0xe5b01430e52ad08f, 0xe4e67641e3e5b323, 0xe3bdc040e3349fe3, 0xe2ebdb7de28872c3, 0xe25d397de210bf94, 0xe1fb25cfe1e53217, 0xe1bb7f53e1abe64b, 0xe17d1c03e10d3a52, 0xe0de700ae0b94717, 0xe041f407e00e6570], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff08044efe9bf84e, 0xfe868a93fdf700e9, 0xfdaf7f29fd7e3dc9, 0xfd5854f0fd288ec1, 0xfcdf91d0fccec995, 0xfcb9c50dfc5fde91, 0xfb3224b5fa9526c8, 0xfa8a0806f9db60ef, 0xf9b7ea88f99671b7, 0xf9531ffcf8aac3a3, 0xf89ff2c2f8755859, 0xf8542882f83b2836, 0xf798f260f73830de, 0xf6d575abf6cd557d, 0xf6c25228f6481987, 0xf64811dcf637a1d3, 0xf5e88132f5b9b6ea, 0xf58e2fe8f53e3164, 0xf4e34d6ff3cb55a9, 0xf3a5ef1ef3954407, 0xf3314739f32a725a, 0xf307f713f3027cf1, 0xf2d2f1d8f1ff346b, 0xf1c12216f15f3554, 0xf122761df1000376, 0xf0bef3adf0926a1e, 0xf05554dcefe3f8a8, 0xefc78a2eef9c82a4, 0xef8c55f0ef868eec]]
set_option maxRecDepth 100000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf64811dcf15f3554, 0xe6b9f4a8d6b47b92, 0xd63bb872ca7e9cbf, 0xba6960f4ba3a96ac, 0xb51349e0b3ef6991, 0x9c770e3599bfd43c, 0x951549868f1943fa, 0x883a734e879bc755, 0x74d3201771762a2d, 0x710b4ecc708612d6, 0x60f7edf75fee0d7f, 0x5a4c5ebf5a0d9d92, 0x537e6bc64fdaacaa, 0x4d384ede4cab01ea, 0x492999c3433226de, 0x41532225403b2a5f, 0x339bd11518f7ebd3, 0x148819460754e325]]
def NB : ℕ → ℕ
  | 5 => 13
  | 6 => 60
  | 7 => 17
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 5 => fw [0xf93df659, 0xddca5a12c99913d9, 0xb7126f0d9fb46e80, 0x8a07f213796f7d1d, 0x69cf591955ac460d, 0x3d0dc28729a11597, 0x16cdb0dd00c6a303]
  | 6 => fw [0xfd00c566f9468aa7, 0xf53a1af8f06ee9b4, 0xec0c8907e8e7337a, 0xe48fb39ddffbf4ac, 0xdae5fcd8d6b47b92, 0xd27c930bcdb51e47, 0xc98a4960c536f38e, 0xc14ff8d6bc664576, 0xb81803e5b45406ab, 0xb01f8181ab9228ec, 0xa70c36c0a328fec1, 0x9e970683995e9541, 0x956b5e2790fe7ca7, 0x8cf1436a88ba2eab, 0x841e5929802a878e, 0x7b308d4176b6d090, 0x71aa34e56d797ff5, 0x69f14188661db413, 0x611a78e55d4bafb3, 0x5a45a27a5542396e, 0x519029054d384ede, 0x49cd4631453ded9a, 0x4091714f3cd3f7e1, 0x375b628033a10365, 0x2ec3dc152a6e2cf9, 0x2697e3542255b4be, 0x1d800a6f18f7ebd3, 0x154bfb4310a1d0f8, 0xc35f3e407f389e5, 0x3b167060004cb27]
  | 7 => fw [0xef868eec, 0xe00e6570ceeba074, 0xc2f4dc79b2a2420f, 0xa2d2284493bdffc9, 0x8462ba8374d32017, 0x68886a8a593cfa98, 0x49ccf14a3bc8beff, 0x2d93830c1e3ef314, 0xedb4202003b2d39]
  | 8 => 0x754e325
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
set_option maxRecDepth 100000 in
def PTl5 : List ℕ := [fw [0x93000a4310103, 0xa535000d7250014b, 0x3c10003c035, 0x13500002bb2030, 0xb7b2500001230012, 0x3301003c10406751, 0x309e3104066a102, 0x2eb1000135b010e, 0x963400af12500ca9, 0x2050013102010800, 0x1cb10401081000, 0x2f932100953510bf, 0x83200c4020503cd3, 0x50075b34000b1000, 0xa7000079d32000, 0xa00000e863400621, 0x3500621340030835, 0x60a20400002520, 0x69825005c4102078, 0xd25103b222007063, 0x2304a71000073310, 0x72010e8b34005, 0x1a250091a10406c1, 0x100059a103058910, 0x30eac310009d2100, 0x1081030028240057, 0x5101089f340044e3, 0x4005093400011203], fw [0x2f3210063233001, 0x7710201f0210012c, 0x3310ca9204016c10, 0x200ce23005623500, 0xc92200781104014, 0xb102012e101014b1, 0x401271010061201, 0x5da204061e32101, 0x35104013510102eb, 0x1020129102012710, 0x20129101019a3020, 0x747101010810407c, 0x1225043b35301081, 0x10eca20404c5240, 0x77e31403083400a, 0x9d1020c292050ac7, 0x3400411351017130, 0x1069a22007001030, 0x18f320017710107a, 0xd30500b110100b11, 0x2026b10405f5350, 0xa010303353300a, 0x4310405613410b5b, 0x320034210007f030, 0x1007222106c11040, 0x503204007a101000, 0x223007a104003f3, 0x3206af10403aa340], fw [0xa26100038e20402, 0x6533009c02500211, 0x205027810108a510, 0x20457204086b3400, 0x852050e09204014, 0xe351026b10105c13, 0x4102621010075225, 0x262102067125009, 0x772150c613500016, 0x3400004310024610, 0x20bc2a0102212210, 0x13100086f103086, 0x710308e622101993, 0x100135a410053303, 0x8d9215065135007, 0x9635000402020116, 0x2040bc2102033b31, 0x30e4735004fa3400, 0x1220403b1104000, 0xc204000720408b02, 0x2505f1350017c350, 0xa9622001cb10301, 0xcb1010de32040342, 0x1020a5e24107e810, 0x303c034002ed3020, 0x33934000b1a1208d, 0x3250041c33002f52, 0x104c7350022b100], fw [0x895214008231008, 0x9832003e11010003, 0x21209bb20303e110, 0x4007c202074b2510, 0xc0b3400262100003, 0x420100e9201052d2, 0x51059a10107de350, 0x14224000fe21001, 0x333020cc325003b1, 0x1030bb01000e8635, 0xd9e3500bc33500, 0xaf51000076350093, 0xc10002bf35005f53, 0x4001192410ddc304, 0x15f215034010109, 0xc13130bc13040ce7, 0x10003b3205061d25, 0x1de3100e2d3500, 0x66320031f103043, 0xc204031f10101262, 0x14093c10209f9100, 0x28a20408d420309, 0x76313010c20204a7, 0x104010521400f020, 0x30841301026d3500, 0xafd3500043302037, 0xe3200ace20400b11, 0x5c82020c1c205], fw [0xe63340011620505, 0x25003802030479, 0x34004fb250010633, 0x1d120503ef2500, 0x7dd250028d205035, 0xe203009b3520b753, 0x50003a2120036201, 0x4d410105de0000d, 0x7625004d41030957, 0x204024b320069410, 0x10d4225102403130, 0xb37215052e2520a1, 0x9321082d35000052, 0x1060c230041b350, 0x4a7103004735304, 0x8530106681020141, 0x204040821306c535, 0x8d324002502320, 0xeb3350004e210014, 0xb1010e95304078a2, 0x203943500572205, 0xccf25006022040a, 0xa2020edb304010c, 0x2050418101030a34, 0x1038934003743200, 0x418104022f22402f, 0xf3410d6734000222, 0x100083330009b321], fw [0x7e41010daa25007, 0xb5340060d104055f, 0x35006e4330060d10, 0x2005b35004012240, 0xa8732004fa350020, 0x93500cd33050c8f2, 0x5006d634000b1103, 0xc0a10408df25000, 0x23010c5e35005e2, 0x10301b934006f031, 0xb171000a71040, 0x2e720100a010409d, 0x25005c410307471, 0x2263320001201, 0x14201037432100, 0x7a1020bdd340000f, 0x21202e435109b824, 0x1010b250055d2040, 0xe3a20201b9350000, 0xa310059a10406083, 0x400160320093a250, 0xbb010307001000e, 0x2c2020bac1040589, 0x10109c0240058910, 0x20184205017e2050, 0x3c102031f10005f, 0x321200b333000131, 0x303463500a05204], fw [0x8db10402f12500b, 0x2835008a934001cb, 0x102014f3510a5134, 0x14535100a92020, 0x575100010f34004d, 0xf3200002351054e2, 0x1306163200543213, 0x833500b011000e, 0x993020003210025e, 0x353078b34000ea31, 0x6c110206c11010, 0x1771030077300017, 0x510301f4251016c1, 0x301f02510828204, 0x39251015f22107, 0x534001582310694, 0x103014b10300f934, 0x14610206941040, 0x7e8100025e33100f, 0x72130589100002a2, 0x5204982040129104, 0x242500bc210004, 0xd2310255320046b, 0x2210668101045e22, 0x1044f213013d3200, 0xc2230503dc205057, 0x220401081020c0a7, 0x32024935101c0350], fw [0x2a224031f10406, 0x7f20408442210168, 0x2500e691010ee021, 0xac420402052210, 0x97204056f22007d, 0xe34004c830400202, 0x302eb10402d5231, 0x457205023535100, 0x9921007e41030be4, 0x35007d710108e135, 0x98f20201412050, 0x7c310309d53510b3, 0x34004f232006946, 0x1401912200d84100, 0x7b4102021034001, 0xb731007b41010413, 0x100027810205c523, 0x1002420202621040, 0x3dc2040260103066, 0x8621055424209182, 0x4012d2520124252, 0x31a352013925101, 0x5d1000ac9250022b, 0x102057c20402ad33, 0xa8a3500e9c3400, 0x479350046e35000e, 0x2251000b3000b243, 0x500af12400041320], fw [0x663350033e20103, 0x5620204993400a94, 0x310052123004e630, 0x10a9e2050e9e1000, 0xae635000b110402b, 0xf3200100250028e2, 0x500c322500418102, 0x4303034010208, 0xdb100019b2500319, 0x220025320502f525, 0x10a65204025c2510, 0x4162100142250025, 0x22510135100007a1, 0x303263020e8d250, 0x3e1102046e32005, 0xd530406f42210135, 0x102055d250003c10, 0x3069824001c32100, 0x3b1101059a610020, 0xa35104c525008db1, 0x208db1010456250, 0x1310104533520e, 0x4e220092025005cb, 0x1010a0920105c410, 0x1026425206232050, 0x23c22309f7350034, 0x2103045332102152, 0x53024e1010246101], fw [0x50c32104352100e, 0x9b21000ec2020283, 0x205024b32107c220, 0x504f731003ce2500, 0x1593020e47340000, 0xe205077f10007493, 0x5007e32040776100, 0x57510300cf3500a, 0xce2050c01250023c, 0x23507e461002bb25, 0x6af1000e633500, 0x106231029021501f, 0x520201d5350050a1, 0x205061030344252, 0xa26104014e30101, 0x771040315205015d, 0x10300ab32100e020, 0x3063335101461030, 0x1125004f6210069, 0x410009f910409f91, 0x101eb35004bf104, 0x135103032731401, 0x7e2040506100012e, 0x1030734221007135, 0x12710400a83030, 0x72420400502020e0, 0xe3040557250015c3, 0x206e12050e69100], fw [0x34010306e510400, 0x55351032b103031f, 0x102014c250039320, 0x4050935009ee3400, 0x8e3100024201038, 0x221506af1030b7b2, 0x4014032107ea351, 0xcd30104eb31503, 0x6322500e42100eaa, 0x230024eb020e5a20, 0x20e532020d512020, 0x750205066a104066, 0x81040c0a1000a9e2, 0x4009c3510d35205, 0x5532102c13500b, 0x29250060d1010a81, 0x205060d103065022, 0x3027810306a52130, 0x26b103014a203026, 0x21030e09250060f2, 0x5024e10305e8104, 0x24610305e21040b, 0x11020b0110300a2, 0x20501da21404b825, 0x101db20209f9a410, 0x5cb10405c4104035, 0xd220002e3100df93, 0x50058a3230055331], fw [0x781100002f20202, 0x502310c3b20203b1, 0x10003f733007de33, 0x59322500131040, 0x9482500b28340099, 0x2350076e35100413, 0x50075fb410131321, 0x7d710403a72410a, 0xf33020aeb30207ca, 0x101015b34107c310, 0x10a85205014d3310, 0xdb12050210350009, 0xc301041310307b41, 0x403792500e9c350, 0xd0a35007a01030e, 0xe35001892500dfc, 0x30201d4250042b20, 0x4038c21403842130, 0x77f10201ee210077, 0x61030015220075f1, 0x406be2500a43b41, 0x9a230074710303, 0x9035003533050a45, 0x35007e4100075020, 0x40de320509343500, 0x69635106a135008d, 0xf204043e20502eb7, 0x2401873210060330], fw [0xbe4340, 0x3d132105322500b, 0xd7202035e213084e, 0x34008a5104050a10, 0x3004e21505061010, 0x3d435002052130bc, 0x1350007910102072, 0x510cf73200202251]]
set_option maxRecDepth 100000 in
def PTl6 : List ℕ := [fw [0x197102019610301, 0x95101000f00003a7, 0x7120046105000e00, 0x1812310064e230, 0x1abf31009022100f, 0x4b510082a02010a6, 0x30127b01001ea21, 0x1f0b40017d60400, 0x64e31028b703000f, 0x504029410200f722, 0x100ddb50011f3210, 0xb0000058313016, 0x724029110503e61, 0x33d6040231b51, 0xeab30000a00002, 0xa57040188101014d, 0xb3001cdb41028e10, 0x50076603022cb500, 0x261404020a30301c, 0x9b41002b20400ff7, 0x2000e4b400005000, 0x28b102002b70500, 0x4860400fd7130240, 0x61201e3e04006440, 0x3420300030000, 0x20000001000036, 0xf224003a10300a43, 0x510376b510183103], fw [0x5bb51005f10500, 0x28000008b70403d8, 0x3210026310000320, 0x10069e1202354000, 0x268a300021621009, 0x97300026000005b1, 0x501121000020a21, 0x24000006940200, 0x79a400284b510195, 0xb400239704002200, 0x2100000200000, 0x20f604019d101001, 0xeb50019d60300ef3, 0x2100a1f42001e000, 0x2bda4000dd10001, 0xa1b30001c0000015, 0x22000644010097a4, 0x277b50019a3210, 0x1d933002ff360026, 0x53310165e4300a15, 0x201e3f130033714, 0x1ba50002ba0503, 0x9360400bc313004f, 0x1050079b5002ae70, 0x3029d103015e3400, 0x1981020280704004, 0xb1010285a40014f6, 0x300996140033715], fw [0x26030338a5001, 0x21b2102bd1040314, 0x6030307b50019870, 0x102bb10501c72050, 0x33000008da50004, 0xb615000fe0400b1b, 0x4003572500195721, 0x201704000210004, 0x1fb40002eb3102b8, 0x1050142b400066b5, 0x1016262000691040, 0x18810001af60502c, 0x1b500167a320291b, 0x5004232600068104, 0x164a32026060300, 0x6610502227400403, 0x350028eb5000d431, 0x3002e00002b6b500, 0x235f100095740000, 0x8260008d60300651, 0x500ffb300020601, 0x1cdb510162a5201, 0x78b21002b0000329, 0xa2101c9b510160a5, 0x201ecf4101436030, 0x28ba500124725028, 0xf612001823000601, 0x501dfa0202f6b30], fw [0x190a02000310403, 0xeca4000021040001, 0x101023c6130064e4, 0x195703007e1030, 0x9eb1002d6104006, 0x4503007c105007b1, 0x300d76200146713, 0x2d210402ae62103, 0xc76050079b510338, 0x60301bf10201d610, 0x202cf105004b6050, 0x2cd10401a1721007, 0x910502cc10502e36, 0x20035b6040268b40, 0x188703030560400, 0x7710502a9b10027c, 0x1000181203007610, 0x503e4603005bb410, 0x751020223a40007, 0x4101002330200132, 0x32015a2040071105, 0xe6604037671402, 0x25b510144232011b, 0x100008d604031f30, 0x401a172504011000, 0x1af10402ae605036, 0x922002b0202019d6, 0x4001ea30004c321], fw [0x2c3b40000570303, 0x936050060a500054, 0x30203beb5002c735, 0x1fdf4000003100, 0x5b000007925001a, 0xf71202cda4001956, 0x300453600097630, 0x66a21000f10100, 0xe10300423600280, 0x703013433101a235, 0x8d105000f1040, 0x13131401d4102000, 0xe10201a27500261f, 0x40034461002e9b52, 0x8b105008a10200, 0xfe1401af71301a8, 0x2320008330018b70, 0x4002a221000a1040, 0x10410000a1e13004, 0xe0000044321004b0, 0x2b662002e9624, 0x5ba41001032101, 0x7db5000c2b500043, 0x3020005103008210, 0x5020634001a2b010, 0x2615010003101000, 0x2101000110200051, 0x2007bb3102b6703], fw [0xe77040022b4000, 0x79a21035e604005b, 0x1000066b4202d3b2, 0x1002810400a11040, 0x2f61050027102002, 0x8101007460300c41, 0x121b3001ca230, 0x26102002070402, 0x4d203002710100f8, 0x32001b724100e771, 0x4001230100f07050, 0x261050098b3200b, 0x2350009b1050027e, 0x2100221020201605, 0x21101002010300, 0x640000036223001e, 0x1040099103015910, 0x1002110500201010, 0x36f3230098103001, 0xc104009710301e51, 0x3036e32301e4104, 0x1b104009510500, 0x1e10102d2b4001e3, 0x10302ac30302b7b5, 0x3aab30001c1030, 0xf100001b102006, 0x450101ece41005f7, 0x3020610001c0204], fw [0x36f304007160200, 0x7b00000f0a310053, 0xa5001b423000e160, 0x400b1b0200b11050, 0x1706100225713017, 0x323100746050076b, 0x42040d604001eb20, 0x5d221003310500, 0x827120188b210261, 0xe230077000006130, 0x3029532103ec7200, 0x1f6b500033102005, 0xd3020201102002f2, 0x40001b7500261f20, 0x311020260a4003, 0x2cb50007400000d4, 0x3030333621005426, 0x100ea720001cb500, 0x311040071000008, 0xa625020470402533, 0x3008db21002e102, 0x4f10001fa30300, 0x2d10300fa713018a, 0x603002e10401e920, 0x3013270302f91000, 0xef32301f5102002, 0x4b400020a01001e7, 0x3001662400008201], fw [0x207223004e10401, 0xbbb500053b50004f, 0x10303be703004b10, 0x4004e10300133210, 0x2a9b41008bb21004, 0x8101008da01004b1, 0x200c41010048102, 0x21610400c310502, 0x28100003432103a3, 0x1000048650004610, 0x1015f6040261f130, 0x3a86040003604008, 0xb00000c110100373, 0x200bfb510314104, 0xffa2100b310101, 0xa2b4002fca500065, 0xb4000bf105011732, 0x10001b2002c3b500, 0xa150301bba50018, 0x270402ebb5200a1f, 0x4100ffb50039c604, 0x13330020d10300, 0x7d24000b71030121, 0x33003fc60302c310, 0x3a10100403210, 0x1c9a020298224030, 0x6323003a102007e0, 0x5436000bc203], fw [0x12472100dc10503, 0x33b40006e3500329, 0xa310082100002160, 0x5001ba420064e210, 0x32b1050060104006, 0x5a5000a200003386, 0x403261000182100, 0x3621005f10103, 0x291020310b40005b, 0x2100002620038c60, 0x40079a30009ba400, 0x2b4360005f10303c, 0xd7120326102005c1, 0x1005b102003e340, 0x34eb400161b3000, 0x5c104005b101006c, 0x3300225103001321, 0x151712003e2300, 0x78260000ea32009, 0x9000015822100980, 0x8db5000c3100, 0x36330004221001, 0xadf010268723005c, 0x75003f574000fa60, 0x4038536000531040, 0x35b61303e7206004, 0xf10401d120300531, 0x203337200126714], fw [0x17f3200280b2100, 0xe71010242703001d, 0x221000260400bfa0, 0x100a1100039d2300, 0x6f10400e6105001, 0x5303030161001eea, 0x50023c1030040350, 0xe4105036a26003, 0xa0604023b1030292, 0x20300d4203007962, 0x10333105016d2210, 0x271a210064e0300c, 0xe205008b60400953, 0x5000c16150068102, 0x2cdb40015e35002, 0x471500661030068, 0xf0301e3f240161b5, 0x2926030124b500, 0x23a20400b1a21006, 0x5102021470300661, 0x100a2b32022f102, 0x268a42006410200, 0x2eb500082a50000b, 0x6240207242020674, 0x20a3100607210, 0x6410100dd103022, 0xb10203f7b50001ea, 0x410069f400063103], fw [0x26614029734000, 0x821030027f3201fd, 0xf3000c2000034e10, 0x4002f221007e1010, 0x7a2400357604002, 0x6710002750400933, 0x21007c104003a605, 0x7b105007e10200, 0xa1e400076a40007c, 0x1030070221008634, 0x7b10101dc3400, 0x1ae62401d410000b, 0xf000020d60300bf6, 0x301633300177221, 0x8a60403faa2100, 0x7910401e4a500204, 0x1000172340007910, 0x1002410001712030, 0x3d2200246103007, 0x6103002210000b1b, 0x42007410400f0103, 0x318b4000ec32100, 0xf130400761010060, 0x75000bf704007510, 0x401ecf1200711040, 0x741030071103000, 0x3a04000ff2100542, 0x12014671400d7610], fw [0x95102001f30003, 0x7bb2101e47120094, 0x1050305a31004535, 0x77a5000ac2300, 0xa723032310200d, 0x7000011210500423, 0x50008a7040110105, 0x20cb5000e520400, 0xea62100ac2500003, 0x204020fa51023033, 0x37b61402751020, 0xfe02008d103010, 0x474003e360303611, 0x4010a105008b104, 0x8d101008a10101, 0xee603035f100035b, 0xa02001eb30010910, 0x100a626003356030, 0x35e1040021a05008, 0xb103020da02008a1, 0x401ecf10034a323, 0x3161201b922103, 0x5b1050024702007f, 0x301001eb4002f423, 0x10832100e11000, 0x4033600088323025, 0x7102034ea5200821, 0x4000aa300073301], fw [0xb1a50002610100, 0xe4b41008b6200007, 0x2240077a40000310, 0x40533002761020, 0x42230267a40009, 0x30100a2105004b6, 0x12012610300f4a32, 0x37b10500a210401, 0x21b5100e400000a1, 0x101028f720014fb5, 0x3cb60401241020, 0xff62501b022100e, 0x2000009c250032e1, 0x20027e430121105, 0xb135001be31302, 0x711010028b30005b, 0xa21009d10200fa10, 0x9b1040394b400, 0x1e57120002b5000b, 0x420300db6150066b, 0x50009b1030099102, 0x268102009810500, 0xc4603009710400dc, 0x95101009910, 0x5007322100db0000, 0x9810201e9223035, 0xd220009710200b52, 0x40032ca400094102], fw [0x18e32300de10000, 0x8a703014210102c9, 0x33000b710400e670, 0x401d52040223b400, 0x2d6a50000623000f, 0xa625000ff140361b, 0x4000082320394721, 0xb710200e272001, 0xb52210054303008a, 0xa1000fe00000b023, 0xf932000036020, 0x17d100001733001a, 0x630400b310202851, 0x1028410300b1103, 0xbc35000f4b5300, 0xb310500b11010188, 0x72103fc70301c871, 0x129650032b7030, 0x132b21042af1000d, 0x3260009961001713, 0x300a910400a1f43, 0x223a5002e870300, 0x1432004266040232, 0xa500132102027c10, 0x100fea3200232210, 0x1d9230006c212006, 0x6a3100d936000212, 0x500e70000064a21], fw [0x20e240021123001, 0xc034100eb2620013, 0x3100027f2101f333, 0x39c10500c81030, 0xe613010f000010, 0xab42020470501521, 0x502773030357a50, 0xc410302ca35001, 0xd000014f10500c3, 0x101020f61200d761, 0x400392060206b500, 0x27cb40000fe2400c, 0x410400c2102007a2, 0x302166050068f32, 0x1b872000e922000, 0x6950400c21040394, 0x104007ea12010900, 0x1df60300685040, 0x31d305007ba51006, 0x61000064f420195b, 0x2100a1f20023ba40, 0xe02630259b5003, 0x2eb5200bf104031d, 0x22302a9b5100dea4, 0x2014610101b02600, 0x22fa5000df26300b, 0xf101002110000b31, 0x79a4100feb53], fw [0x39f10002ea71401, 0x4b4000de1030146, 0x615005c10000dd10, 0x102e6a020098a520, 0xdb105010ab50016, 0x761000dd10401fd5, 0xdc10100da104, 0x12970400c033000, 0xf060201ae71300db, 0x10400b7b4000da10, 0x300f323101240000, 0x5020400d7105003, 0xd3100066a4000573, 0x202142030188b50, 0x1516030121b5000, 0x7e6310338b500213, 0xb4000d71040027e3, 0x1015f105007bb400, 0x1db23102bda50033, 0xd100027772000336, 0x1200a735001e3e23, 0x93220000e71401, 0x5210103e460403e6, 0x70400323200124b0, 0x40097100004b7050, 0x29d1020033710023, 0x2603010fb5203a01, 0x40279223028fa40], fw [0xf4102005e32102, 0x8834000d7b510419, 0x304035fa400175b2, 0x1028d23002a76030, 0x28924000f010503a, 0x81000008231039fb, 0x50009863501abf01, 0x178a0300c2a4102, 0xbd1030305714007a, 0x3400079a50011d71, 0xc1a3000ea1050, 0x18922100e4a40007, 0xea0200ea10400e71, 0x2015961401a2b50, 0xe7105004924101, 0x516120069e300007, 0x20300e610400c1b2, 0x22235004016040, 0x3f3a04000ab3001e, 0x34000953400260a, 0x50000926000e6102, 0xe41030195b5002, 0x2f100013200000e4, 0x10200e2104001c70, 0x4033926000df2100, 0x69e4300e2102008, 0xa6240068e4300bc3, 0x301cc72000de104], fw [0x52221018130300, 0xa1f210001a410151, 0x6331009e61, 0x3000034300f52020, 0x2d310302ff350014, 0xe00002d210300b62, 0x2000912040296360, 0x314a50009d61400, 0xa1504003721200fe, 0x1040260b21006732, 0x10024a5000267150, 0x803210129603006, 0x94040162720002eb, 0x210180b0200ff104, 0xfa10500fe10200, 0x22a5001cdb020068, 0x404030163200fa10, 0x4014424000951000, 0x1ee704042c220027, 0xab3002b435000946, 0x140058303011e262, 0x11c2230165e4002, 0xaea21017d105013d, 0xb4200bd230023c61, 0x4037b70302a56040, 0x1b21040760300f, 0x4104003623002c51, 0x4000270300e7100], fw [0x63302011810402, 0xe610303e470400ae, 0x33000b76320311b0, 0x10152100011b7300, 0x20a3050115104011, 0x210203a8612008d6, 0x101382620115103, 0xe2a10018bb5001, 0x10100010f10303e4, 0xa010020b3101ec40, 0x21a2002b73030, 0x16010292a03011, 0x104010f10401327, 0x4010d1040195105, 0x64f21004fa5101, 0xd102012670501e5, 0x603010a101009ba5, 0xbf7050182a500, 0x1e3502010a10301f, 0x100010e32002bd1, 0x1b70401ece13, 0xdba4000d630200, 0xaf20300db613014b, 0x3020109104004036, 0x31b500151b510, 0xbfa4103aa704009, 0x6204018810200342, 0x20082b500006323], fw [0x3a8a50023023001, 0x922050218304009d, 0x1010222a30020471, 0x201fdf4202f01020, 0x428a040066650012, 0x6102005fa400028a, 0x2100fea10002f232, 0x12510400c461301, 0x2610501e5a020124, 0x10501a1b2100a1e4, 0x202ea10101231040, 0x12410401fd502002, 0x6321003d32100941, 0x10069e3200c1614, 0x3a10003b110201, 0x1a321003170301a2, 0x105009db0100c161, 0x301ecf4202c56040, 0x76a5003fab30017, 0x82030020a41011d1, 0x40182b410225a51, 0x11b1010228b5001, 0x26730011d10103ac, 0x101019d105011b10, 0x50031a500064e410, 0x14310000a6303034, 0xeb50011810502c57, 0x15005360401a2720], fw [0x169603014210200, 0xb710000c1a500003, 0x103020a203003b32, 0x1012173000a14040, 0x13d10302da603001, 0x1320041623000183, 0x3001383210298340, 0x139104030110303, 0x10301af100010e, 0x2120315101013910, 0x203e860300c27210, 0x28b713002ea5001e, 0x92130033a3201106, 0x201e3f34042ae10, 0xf3312020f71403, 0xfca02000ff230165, 0xf3001f6b4002b660, 0x403c210001f0a500, 0x7110000e5301010, 0x4750013210400893, 0x32032cb4001fdf41, 0x3dd603012f10300, 0x8260400d93500132, 0x1010129250001ea4, 0xf40301561000, 0x104340002f330013, 0x910100d7720009bb, 0x50004e100009e101], fw [0x150103002460203, 0x15102003733100ea, 0x62401c9b02018bb2, 0x1014d10401296100, 0x151103002b205000, 0xfe01014921200037, 0x3014f10301fde30, 0x14e10400e761503, 0x11103010c2210143, 0x602033da050112a3, 0x32df4101ece020, 0x95b50005232000b, 0xfa0200e921301266, 0x500063630103220, 0x53100024460301, 0x787040186b4002fc, 0xa4003b1b12024936, 0x14610302327040, 0x36300f8220022, 0xfa40008f302020d6, 0x40213100007ca51, 0x146102014310400, 0xe162500ea7100248, 0x331000b60400f060, 0x403acb510146a500, 0x3cd704007760300c, 0x2a51014310300051, 0x1b332100f3330], fw [0x165e31018060100, 0x1201016110300ff, 0x62401601040065b2, 0x10027e4200fd6140, 0x15f10101a2000023, 0xb7130027e4101611, 0x10256340011b704, 0x1ece12004660101, 0x5f104020160402e7, 0x34000dba10025034, 0x15910300153100, 0x7cb41010f73201e, 0xc402025822301591, 0x2022a60301d4105, 0x306330014db5003, 0xf820301e223200f8, 0x21303aa3040075b5, 0x29830302376120, 0x607040319102012, 0x5b0100f063100113, 0x620156104005bb21, 0xce2210197b0102, 0xd210003ecb300076, 0xb5000ba20603a325, 0x14b20200702300, 0x3c270403f7704026, 0x760301521020046a, 0x4101511040154103], fw [0x408605017410402, 0x5961000a322101f6, 0x1050051303018521, 0x20169a0100812210, 0x193223002b100007, 0x410002401000272b, 0x30028060403f3b51, 0x179204019932101, 0x61b4000b170303fc, 0x604006c3200206b4, 0x16e10301b86130, 0x18aa50016c104007, 0x57030169705016e1, 0x20065a410222750, 0x28833001ec10401, 0x8a10001fd4010139, 0xa2101241000020a5, 0x11da4101691040, 0x1b6020075a50016, 0x910100e170400373, 0x3000e26140348b51, 0x22b1000407a5003, 0x94b50001c6120165, 0x1030253304016410, 0x502b6b2100b52410, 0x1e3e030288350016, 0x5101030510001517, 0x400092030097a31], fw [0x94100000210500, 0x5e34000011040287, 0x2400180103023a22, 0x3021460300644030, 0x5732100b1b50002, 0x2a30020610301266, 0x32040c2210139a42, 0x5ba5000b3a3200, 0x3b36201bbb4101b8, 0x6150329605002162, 0x11c20300986300, 0x109a2400b3632015, 0xf612000370500d52, 0x30027aa300035362, 0x17d10400a736003, 0xfa70400761000107, 0x3210201103017810, 0x100fd70401b80000, 0x11b6350001b50005, 0x830403b62030132a, 0x410160b410246b40, 0x6e33000eaa4001, 0xfd10401ecf3001f6, 0xb510024b50017510, 0x4008f20200813400, 0x28b400099715006, 0xfa5004266050022b, 0x5000796500175101], fw [0x1fdf430077b4000, 0xdb71403f7703013f, 0x2210190103019510, 0x30261f30000c2100, 0xc3a21000f102002, 0xb50014e61400246, 0x2100a1f3001f6b21, 0xc362102f123001, 0x39a4001676140121, 0xb4000fe2100307a2, 0x10261100018a1040, 0x16461401aab50035, 0x4603001b60301326, 0x2400f6206028bb50, 0x1a1b5002edb3001, 0x8a103027a7200146, 0xa32000b105002060, 0x3000a1050064f430, 0x695010310b3001b, 0x431201932040001a, 0x510222a4000f1206, 0x7232101f0b5000, 0x2871000685010385, 0x350020cb210214a0, 0x301abe0202391000, 0x510401ef204018, 0x410401a1a3002653, 0x30009e7140003105], fw [0xb310009bb3000, 0x4b6020165f010289, 0x33001a3101002810, 0x201a21020028b200, 0x2d9b500069e42000, 0xa31000271030068e, 0x420142b5001a2101, 0x482500020a5100, 0x261030001a20019e, 0x10303abb20002410, 0x40159a320064e020, 0x35ea500357650006, 0xb200064e0100221, 0x402141000021103, 0x20104007232001, 0x2360402201050021, 0x22000bf721001c10, 0x50076703021c1050, 0x1b101022ca21029, 0xa35000e5221005f1, 0x203a42300277b03, 0x17db21005736201, 0x1b705035260402c7, 0x36001082260069e0, 0x201326200197a010, 0x197103004b613014, 0x3a0302893400065b, 0x3001052040020703], fw [0x175a4100a333202, 0x66303011624100a9, 0xa5101a6303020110, 0xaba3200f46100, 0x15360018a712029, 0xab4003df221001a3, 0x100331030109102, 0x1931000fea5101, 0xa3b3000c360301e4, 0xb50011a330027ab4, 0x31105014e6130, 0x14320201ab103016, 0x5e30017660501abf, 0x401e57030007313, 0x21a0301aa10201, 0x1c204022f1030062, 0x23000e660201fd50, 0x10068e400169a410, 0x272a30002e103001, 0x2100015203010fb, 0x51022a1020249350, 0xf4a51002d10401, 0x163400341330038e, 0x30200e5332002b10, 0x300ae23002281010, 0x2b6a500333a40002, 0x1a210352605010fb, 0x103f535000bf703], fw [0x1756200046a5100, 0x4922103cd705004b, 0x10501c9103006fb5, 0x16ef4302e5a100, 0x4810302b932101c, 0x8102006062401163, 0x20022a6250046104, 0x39310201af70500, 0x7e602009a331004e, 0x6010175a4000a1f2, 0x30001b4000645000, 0x5bb30000f402022, 0x3b50020cb4100a1f, 0x4001ae7300170632, 0x165f43000f40101, 0x2233000a14030222, 0x720011a231022362, 0x1001e7200267b400, 0xeab2001bb103004, 0x6a2101e621201b81, 0x40285a500180a01, 0x46b50031910001, 0x3120501dd22100f0, 0xa2101b810302f720, 0x3000eb5103b56050, 0x12d20402b7604016, 0x7635014ea1400cd2, 0x200aba51001b350], fw [0x9e351006310500, 0x63b12012610001e5, 0x104028fb40016c61, 0x40028a3000582030, 0x9d3510267105020, 0xa22301fb30200cb3, 0x30019510002b7b03, 0x124b30006010100, 0x9a363003f33000a1, 0xe4101c9713005ba5, 0x1027e304014da500, 0x1fa2030074712005, 0xf104025c35002ff3, 0x21005c102005b103, 0x14e214016ef1002, 0x2fa210352a3100a1, 0xe300068f02005fa2, 0x10024a4000bf6040, 0x112a400022621022, 0x200000eab500022a, 0x40002740303e4b50, 0x68f40000360100, 0x60b52015c3300053, 0x1030300b21006060, 0x300f410001043500, 0x124b210318b3000d, 0x7710028b614004e1, 0x50222b500068e02], fw [0x1fde3101f610402, 0x46a40000ba5001ea, 0xa120143a1200a532, 0x3003c33001f61010, 0x25d321014e101026, 0x4203000ff04000aa, 0x500196b010277105, 0x239b51016473000, 0xe1603028b604006f, 0x102038c60300e2a5, 0x2013da40010fb320, 0x1f0104007470300c, 0x460201ea71402693, 0x30008923001ed102, 0x1f0101027110301, 0xa2a21006910300dd, 0x70403afe1003cf60, 0x5042e3600065a510, 0x235e100430a5001e, 0x770401eb101018b6, 0x340068103010ab02, 0x2d6703004930200, 0x66104019ea3102bb, 0xa5002b672101e710, 0x3026810500651040, 0x158225002eb3003a, 0xa10301e510201e41, 0x1000e25103a0a50], fw [0x162b51033a24001, 0x8b1000160b5102cd, 0xa50020c103006e31, 0x3d1b40031f3300, 0x2ad22002fa34001e, 0xcf4003fca01006b3, 0x1002b67040206105, 0x285105007e10501, 0x6325103356040194, 0x2210206101007b10, 0x2006035002041050, 0x152b5101f6720029, 0xa3400260b5002041, 0x401aa7030280105, 0x637120261e4000, 0x2e7040400b40008a, 0x61001a162402fd22, 0x10142100027a3400, 0x97a30000bb5001f, 0x1f41026150000771, 0x402c1b40000ab50, 0x12172103d170300, 0x7610401edf410075, 0x10501fd103026460, 0x40074105016c7200, 0x16d22500dd604016, 0xb20501fd101022a7, 0x300ce2060002b21], fw [0x4426101fb21200, 0x6840200941030177, 0x241004326202ae60, 0x3011db4102b7b210, 0x412620361b30003, 0x1604010332100623, 0x2101af615007e202, 0xabb51007162100, 0xc02300214101001c, 0x1000152a320121a3, 0x1e570500c46120, 0x35261202b8b4000a, 0x9b5101abf4301526, 0x3201cc6140293332, 0x1ad401016471001, 0x29a50001226000a1, 0xf1001a3a30008d10, 0x4021660400522200, 0x132605017f221023, 0x2130165f3101ab4, 0x1027b26002f9a51, 0x74705008b10204, 0x7a420046b40008a, 0x105020f103028b10, 0x5020f10203cd1040, 0x71a50020e203000, 0xf501016a24101b43, 0x2000827020069f30], fw [0x22b30022f10101, 0x98b4104081000037, 0x20203e8100003c22, 0x197b4100e4a500, 0x22a104011121201a, 0xf604011333102281, 0x20123a5100a2103, 0x641000154b2100, 0xe160501c86320258, 0x2210065100005fa5, 0x151b4100a11020, 0x2a51010014300011, 0xda51017da3001df7, 0x12004b1000242603, 0x2f230003a70401, 0x4d7200031720009e, 0x1020064f03027160, 0x401b8a10007ea500, 0x1adf21004a262009, 0xd103008ba50017b3, 0x23007c610035b605, 0x1abf210162a0100, 0x69403032b70502d3, 0xb300222104017922, 0x4027aa4000a27140, 0x97105007e10003f, 0x1205006840300275, 0x200951040165e41], fw [0x235f42040da5003, 0x196040271704001c, 0xb10011134001bf62, 0x4010db4101cca140, 0x7030203d7a40017, 0x862000e2610008b6, 0x3017870300b3103, 0xb1104032de0100, 0x28a4001f6a41017c, 0x323028c32001ade0, 0x1006e2230005a400, 0x84340016510001a, 0xde40027cb4102973, 0x300151702018a604, 0x65a40001c70300, 0xab10303cb6030183, 0xa4100fe610011423, 0x1007762100a91020, 0x2fc60303f3103018, 0xa41027770301cc6, 0x130066a200237105, 0x1f0a41009c23003, 0xa3a50000ff0201c8, 0x61401d4704023210, 0x402afb3002371040, 0xc1712000b704032, 0xc60300b9330022c1, 0x1002b605008ba01], fw [0x259105003361400, 0xcc104040d1030216, 0x100014da21016970, 0x3014da4002591040, 0xba32300c810400f, 0xea41003c321000ff, 0x130132a0100ab610, 0x17f22002f6b4001, 0xedf3200c41050372, 0xb300259a5000c310, 0x201ad501029da500, 0xee26000c210501a, 0xdf020186a5001ab5, 0x100f01000084331, 0x5fb4000c110502, 0x6a510065b5003f5, 0x3400005b40010136, 0x30324b3000f4a410, 0x2a5613004a260001, 0xe100000170303c76, 0x300f93120225620, 0x8a620033371002, 0xab2050183a5103f6, 0x10001a3b5000f830, 0x3034e7030180a510, 0x267b20009120301f, 0xde2002c310503ba6, 0x1000b710500a2614], fw [0x268104027ab5000, 0x553130066250018b, 0xb510129703026810, 0x3039c6050305a500, 0x12032300dd105009, 0xba30037b70500694, 0xe632020d615, 0xb232100db10203, 0x3071203f36040163, 0x3500300a40006850, 0x2005521202641020, 0xe9303007bb30039, 0x8203000920100645, 0x20169b4102c3b21, 0xd7102007560402, 0x663502b772100de, 0x72301cc214026010, 0x4016771001fdf230, 0x1b70302b6a0100a, 0x1402026010303ecb, 0x400307b3001fd504, 0xa1401013962100, 0x64f4000042030091, 0x30302e3b21000823, 0x27110000016200, 0x536500038203006, 0x3b500026610000e1, 0x2f22300319a50], fw [0x71b50027674000, 0xe4602008423002b7, 0x7030002a50027c10, 0x301c8a1000f01020, 0x631020178a5001f, 0xde4200c62030028b, 0x500272740027c102, 0x29d100002872001, 0x32601002ba21030a, 0x23000ea1010139a5, 0x1cc10103712600, 0x16ee1000e710301f, 0x1e3001c810100d23, 0x2102771040077703, 0x170a5201e622000, 0xb834001c421300e1, 0xb210015321021b22, 0x101b172100c1b500, 0x3fa7200182b5000e, 0x41040022a2101f1e, 0x43021363201ade43, 0x271102003170400, 0xe210501ede4301db, 0x235000c3210169a5, 0x10259b300005b500, 0xe1101027110403b, 0x720400f122302a12, 0x30003e33000c1612], fw [0xc2b21042e35000, 0x6f603000210303af, 0xf10000110300b170, 0x200f0a05004e6020, 0x2cdb4100db610006, 0x6a30015e3310069f, 0x10020d6050026714, 0x63703009133101, 0x7860300bfa0303f5, 0xb5000d932100b924, 0x394703000bb200, 0x165f42022a62400f, 0xf1050198b0100fe1, 0x501ade3100d7714, 0xab2000fd10500, 0xfb105009bb40008c, 0x2210387303028510, 0x3006b3210048a500, 0x1696120223a21000, 0x360301f722100002, 0x3000f46130075b21, 0x8ab21016623200, 0x69e310284b400277, 0x704012d203005523, 0x68e3100d7b310, 0x3fc605005cb50027, 0x1a50019070101a37, 0x400f410503c2b50], fw [0x3c22500b371401, 0x277140330100015e, 0x36301a2703030025, 0x246614001b6040, 0x8c301001bb5000d, 0x6321042860400637, 0x20198a5100a2b51, 0x3b5604000aa4000, 0x873210264603019e, 0xb310071601000f10, 0x300f12030227a240, 0x318105003f230000, 0xe10401c821001412, 0x60010f10501abf02, 0x65a30029210101, 0xd105002ba0401c8, 0x6100310105026d32, 0x101fd404021d2210, 0x155363029a750000, 0xb101023550402a51, 0x10a104005bb40, 0x3e134001d523101, 0xf5b50000a1010099, 0xb3203fab5000f922, 0x69f31016ef410, 0x20fa50033b603014, 0x3a4201683210068f, 0x3100ae2230046703], fw [0x330101016ca1002, 0xf9b51002e1010098, 0x1010075704000d30, 0x200016030104b500, 0x222b300235e4301a, 0xaa510069f41012f1, 0x402da10000b6321, 0x139100002b10100, 0xa27100068f410175, 0xa50023770401e410, 0xf6204024ea210, 0x3f320401e3f04012, 0x9102025962502377, 0x3002810301dfa40, 0x280721012710301, 0x23a2100f1204007e, 0xb50002610400a436, 0x12510300241010, 0x2a510501fdf31019, 0xfa4101aab2100a32, 0x3002052120123105, 0x2210102a510200, 0x92230003725019e, 0xa41000272500dc10, 0x2001e10302172250, 0x5a500064f23001, 0xb10300b3614011d1, 0x5011b1020060703], fw [0x77720033b10500, 0x5bb50009eb510076, 0x6210003704013732, 0x1002530003eca300, 0x827130000330009, 0xdb5101bd2200098a, 0x41007ba4000b3715, 0x8aa50005c70300, 0x24603006a30303cd, 0x1000127614011622, 0x2c31010001a500, 0xd6221032df4002b, 0xd101007c71301af7, 0x40291a400318b50, 0x1b100023323600, 0x64f010190b310047, 0x3200338a030094b0, 0x10019210024a2300, 0x1062200139105022, 0xd2250033104012b3, 0x2100a261002bbb40, 0x1ade210351a3003, 0x2660401516020055, 0x320000b10001abe2, 0x1003110301922060, 0x235e3001f6a40000, 0xa10002272240060b, 0x2100f061400f7220], fw [0xddb31033b62100, 0x7e6120082a41004b, 0x103020933002ebb5, 0x1abf4202d3b400, 0x481040330704033, 0x720300ab61401696, 0x400872200124704, 0x46103006330300, 0x9a340003171501ea, 0x71301ad4020077b5, 0xfe2100b36150, 0xa9613004a221007, 0xca4101ade4102d21, 0x10190b0101ab402, 0x152103016d32001, 0xe3100015110501ab, 0xe410180a31007c61, 0x3000d221014f1040, 0x8d721014e105022, 0x7102027e230006e2, 0x36014d1020235404, 0x346321010a61203, 0x9f714027a7400235, 0xf020401615013260, 0x4002a3010077a210, 0x2b770400db715022, 0x7b50022b60400142, 0x40009c330000ea51], fw [0x1e4a5200eab4001, 0xd61001af7020068, 0xe41014db400264a0, 0x3006010301691050, 0x300a300428204028, 0x4a310222a2102047, 0x2007170303fc705, 0xff240162b5200, 0xff03007e6040222, 0x6210240101005d33, 0x10165f4001651040, 0x60604007d235002, 0x6b100160b520060b, 0x500027e32005b104, 0x61203027a71000, 0x412030002a2002e3, 0x101032c710016210, 0x2003633301ade030, 0x1611040160102021, 0xf2210272b4001697, 0x4009b7130251236, 0xe612029a10000, 0x26b32000e651024a, 0x312002e604005232, 0x100267320124a300, 0x3e4a50004f101027, 0x2b50002eb20004e1, 0x2016550001adf42], fw [0x7110200b523200, 0xe1703011070202ed, 0x740004660302e973, 0x29a74001761050, 0x17510500a6203024, 0x6130063a400027f, 0x31028e6120185220, 0x23b1000291a3002, 0x68b50012960400d7, 0x621020010003b2f1, 0xc2a40028ea300, 0x14eb5001e5605003, 0xb202020c72100063, 0x400170a3202d5303, 0x1cb32103aab5001, 0xeea02009ba410147, 0x3400066102004c21, 0x3723102916140, 0xf06050170105025, 0x6303004d203017b2, 0x21006410301eaa42, 0xc4604016e10402, 0x8e61404193030047, 0x2120063101024a21, 0x3016c105011a2200, 0x1853200095b40006, 0x9e41017db3001786, 0x403382030097612], fw [0x408604006230401, 0xedf310307b40000e, 0x7100082101005e24, 0x10071a400333a300, 0x1100031f230000, 0x824003c760402af6, 0x25000bb10038c105, 0x32b7040291a5001, 0xa17230239b210213, 0xb21007e104000ab1, 0x9e713007c1010, 0x28ea50001c603014, 0x6100007b10401c23, 0x630110b50009d714, 0xa9b020046a5001, 0x33221016461000b1, 0x62101831040361b5, 0x16271401821030, 0xa53030180104000, 0xbb21006010000183, 0x5001ba36201af614, 0x791030139b4003, 0x3ba21000ab21003a, 0x604009471400eaa3, 0x7710100f63300, 0x570202a5612016, 0x2b310069e40039f7, 0x40160b3102e8b50], fw [0x94104019e10400, 0x26b3102d3721028e, 0x71201dc323035fa5, 0xf4b410310b500, 0x1d93230026b21031, 0x9101041336001591, 0x143a020124304, 0x125b41000bb3000, 0x9971000b3215019f, 0xa010246100007572, 0x502bb62401aeb520, 0x1abe030020702031, 0x8101015f613000d3, 0x100336100207221, 0x16540401c533001, 0x9e7030235f12008b, 0x1010141261019710, 0x4008a1030213a510, 0x1654030196104019, 0x5104001cb02005cb, 0x210310104019eb50, 0xe3321018531201, 0x9010402d27130310, 0x101005c72100f623, 0x10063100020fa120, 0x93010394b21002, 0x70101f1f31018b1, 0x200f7320007bb20], fw [0x25962001f063203, 0x30104008f21301fd, 0xe4101ad10400ce22, 0x5002862100bc3040, 0x28c213032c104013, 0xc24201eaa5101ab1, 0x40280b50032c103, 0x1ece10016c61002, 0xb170501aa10500a2, 0x10201b421201e560, 0x40013230035b6030, 0x147331026930400f, 0xfa4002b170403a81, 0x301f510000a1103, 0x1d832100e673201, 0x7610002af704009e, 0x103001b61200e4b5, 0x41fb3000feb410, 0x68e320087213007, 0x2221009b10100ae3, 0x4019fa510246b50, 0xe21201ede4201, 0x9ea5100991040064, 0xe42000e101009810, 0x4009710100951030, 0x7e735019f10401a, 0xbf0301f822002063, 0x5000b1a400264a50], fw [0xf46320066a5000, 0xb71010069f120164, 0x7150182604020161, 0x2017c30100987320, 0x20b21028560301e, 0x3f03042b260017d7, 0x4003363201bb104, 0x1922000b310400, 0x20602015f71201b8, 0x10500a5203008ab5, 0x23f323007bb500, 0x33810402f9a4200b, 0xa20303cf60402982, 0x301b11030002704, 0x69f3203ecb5001, 0xaf1030330705007e, 0xb5102d2b50032660, 0x500e4a310020b410, 0x244100004733001a, 0xe101022a60502421, 0xe46120111302, 0x1bb020064f4103, 0x833002362030261, 0xe3000f0205027761, 0x200d122503301050, 0xe271301bbb40041, 0xfb5001a6323003f3, 0x5001d130301fde43], fw [0x89221009db3200, 0x3c23101e7b5001d4, 0x101004b71403eca5, 0x50203008f3120, 0xdb7130002601009, 0xd73200cc102000fe, 0x2302e9b4000ee221, 0x132705035210500, 0x20b010129b500235, 0xf3201a2a5000e261, 0x503a365002b66030, 0x3521020380202004, 0x61000094b3200c41, 0x200b7a4001adf40, 0x1e76030372a3002, 0xd6604010e220008d, 0xa02009473200c210, 0x300c623102354020, 0xfe632037b70401c, 0xd10403c71020284b, 0x30015fb5101de223, 0x33ba4000dab5001, 0xc910402eba3201c8, 0x1050028a5003f360, 0x300bf1030064f020, 0x15c3310033615005, 0x832400a435001ee6, 0x40069e1001cc715], fw [0xc460501eaa5200, 0xbb203010c30301ed, 0x1030074604000d32, 0x10065721008d7030, 0xc171501e4a32011, 0x60400bd21201ea1, 0x4008c203000f400, 0xbf20301ad40401, 0xe7104014fa4000fd, 0x703017322400f130, 0x3015fb5001ab4040, 0x1e4105016e50300a, 0x1e21005b61000d71, 0x301e31020009351, 0x2eca5201ab40301, 0x46704017d721004a, 0x30201dd32301df10, 0x400082410318a210, 0x1eaa02007b10003a, 0xab0402edb40035e1, 0x1003a7050284b50, 0x8b70303d110503, 0xe4a020068f0101e4, 0x70402e9b30016550, 0x301e770300e93210, 0x21b3310043202032, 0xc72001eab51032c7, 0x3019d6210017301], fw [0x151a50017120400, 0x5822000e17050206, 0x75002da6050261f4, 0x302ae60400266150, 0x375b300300a50035, 0xe603006222300292, 0x30010a7030201101, 0x396232007cb5100, 0xea1030261403020c, 0xb4000c2a3001fd10, 0xc3a50001e3300, 0x3cf100005bb31022, 0xca520235e4100883, 0x4000a150000e6103, 0x22a604015f61000, 0xc4714008260300e2, 0x10101f510300e410, 0x10160621039c6030, 0x922101fde40022, 0x2b40001ca5004076, 0x400c171302bc206, 0x8d70400f921200, 0x422100e4100000f, 0xf0100b5330001521, 0x301aa10000fd6040, 0xc035001f1103037, 0x21010268b3001f01, 0x5007ba5000ca203], fw [0x2d1303005f60301, 0x27b51009130400d7, 0x7250259604001c60, 0x40125b51006b2200, 0xe8301002b704021, 0x310500e771302121, 0x5028c312038ca50, 0x151b50029da4002, 0xca3210123605003f, 0x2230232604015c34, 0x10d710003e2230, 0xf502003b221012, 0x6704008920501326, 0x3009e7100333b30, 0x2cd60300c1a4002, 0xecb5000fe10300fd, 0x102038c10400fd10, 0xdf22000492400, 0x2b0230010ab40010, 0xf101020d10202bbb, 0x3000e1721000b721, 0x272613020c10400, 0x46621000a72101ee, 0x7030068e01042860, 0x3017320400d7a510, 0x2a560500e7705006, 0xf604001ea5000183, 0x4000f41030413350], fw [0x1dfa50016ef3101, 0x1d10303fc7040180, 0xb31011b104003160, 0x30098a0101072310, 0xe671403f6b50022, 0xc7200239b500027f, 0x4303a01010024b21, 0x26062002e5a4100, 0xb833001e03310223, 0x105009eb2102e3a4, 0x235f41015f6020, 0x60b100165f32003, 0xc2210176604008a6, 0x30027503032eb30, 0x7bb2101f570400, 0x226020110103010f, 0x1020426603014fa2, 0x100a73210183a010, 0x16172000e7715010, 0xd103027932103acb, 0x1008a72100f0732, 0x3941010094b3102, 0x3cb020146b5002bb, 0xb500005603032df0, 0x10094b21029ab500, 0x3146040161a40026, 0x1e2102b8b5001d13, 0x310003a210207203], fw [0x6b213017071400, 0xa6240031f323016c, 0x713000ff3400ffa3, 0x11121302391050, 0x145304023031201b, 0x4213012910302351, 0x300ba303005e320, 0xc0340001222101, 0x60b0203d1b500095, 0x750023bb40015f61, 0x4002e10002c51000, 0x1271020162a5100e, 0x6a50018870400036, 0x5033d60503f5b40, 0x123100035710000, 0x4b6040218303022c, 0x10401251020160a5, 0x10127a0100513410, 0x20934000b9340012, 0x4103022a10500dc6, 0x5001ad40000c2b40, 0x30bb30000ab4000, 0x27f410352100004d, 0x35202d9b40041f10, 0x50064e4301ab5030, 0x98a510014220005, 0x325000247030213b, 0x50009973201eb100], fw [0x3ec710015610200, 0x3b30200eaa2101f8, 0x3200021603004810, 0x11124100423210, 0x2b604031f224000, 0xfe1300d420400cf3, 0x2011e3210333a50, 0x2ec70400b3a1501, 0x5410000ab6320246, 0x10500e6a51000fe3, 0x4013910303a06030, 0x244105006a23102b, 0xba5103f5100018aa, 0x20242105022ba50, 0x115a4000bf60503, 0x273210001a400259, 0xa300139a30024010, 0x501d7221020f1000, 0xfe710027cb50008, 0xba20022234001d4b, 0x5000dea510393100, 0x176a04000633001, 0xbbb3000c620401ab, 0xe0100b7b31001122, 0x13210302e87040, 0x11e213024071503a, 0x3a4001bd213000f5, 0x16ef4003e4703], fw [0x97a500068e1202, 0x6110402601050325, 0x2060132721000b10, 0x203e670501677140, 0x11bb2103cba50000, 0xa102016471401402, 0x310237b020105231, 0x1342120228b4002, 0x22a500259b210170, 0x61500c3a04000510, 0x501da260005d2030, 0x5f100016c615000, 0x31020002102014d1, 0x30001105000e610, 0x1327250235f3001, 0x83632025910102c1, 0x100000f40403b2f4, 0x2f6b5002ab2060, 0x31e30200fdb5002f, 0x9732013823102c56, 0x5032722303aff40, 0x11571401a2a4000, 0x7343023270302ad, 0x2210112a5001dfb4, 0x24e10500043010, 0x15820500a9614009, 0xb10003ab620028b6, 0x303f36050142103], fw [0x3b5100019da2101, 0xe350002653230086, 0x3310333b50022c10, 0xba30001bb520, 0x1467120022105002, 0x1050186b510115a, 0x51001e1050329100, 0x9971400a1e2300, 0x4b704001c1010069, 0xf43001b105017620, 0x40165102017a2210, 0x68f4302ca360032, 0x3a4003b2e1002354, 0x304016050046602, 0x6950300ffb4001, 0x46715000560201ed, 0x5020129b21006850, 0x3015f1030319a310, 0x352210198a02043, 0x1000129721000c3, 0x100329604023bb50, 0x2010000bfb2101, 0x4fb4000b1b0102bf, 0x3040075721006450, 0x4014361201a26030, 0x11265000e6100000, 0xe10501267120267a, 0x2101e35010215303], fw [0x20cb30005722100, 0x7e70400211020098, 0xb010007303014670, 0x2000f50300f07150, 0x1adf410300650038, 0x83210104a5000777, 0x1001b720600e7712, 0x7470400e661200, 0xc1b3002fe1020223, 0x60301abf4101f610, 0x152a5100716030, 0x2e10500c2b30037, 0x272302d6603002d1, 0x5000e61402b1703, 0x94615033d20501, 0x75a30027aa50002b, 0x1050175b3000dc10, 0x1701010315b010, 0xfe03032ca5002b, 0x8b30016c101027a1, 0x500281050069f42, 0x8f352027710103, 0xf6704002710400ea, 0xa500118a21005e22, 0x10020b5100893010, 0xb1603005f62101e, 0xa710033ba50001eb, 0x510024105009da51], fw [0x2, 0xc561401821040198, 0x101014f7030372b5, 0x18010200b23600, 0x19710102ea610029, 0x722302eb6120071a, 0x2100b1750004f102, 0x64f31035821204, 0xd6030098b310046, 0xa40012962002bb62, 0x30160a4100b7b500, 0x2d3b50015f703017, 0xd103016d22002841, 0x5037b7210428605, 0x2227100071b4002, 0x5970401cda4102d9, 0x100008bb5003f575, 0x1c9a4100f82210, 0x4306040031101008, 0xf212028010201781, 0x302433210351604]]
set_option maxRecDepth 100000 in
def PTl7 : List ℕ := [fw [0x1be54001be5300, 0x6e0300155010001, 0x50300067040001f5, 0x1001ae5300145040, 0x1ae520001f04000, 0x8500000210500174, 0x50021a500017404, 0x13f41001560300, 0xda01001b4000015, 0x703001af40000240, 0x1000210000000000, 0x1105001a400002, 0x1712000cf040011f, 0x2100057250000501, 0x3400000461300, 0x10f23000da50000e, 0x6040022f500013e2, 0x10002e430016f100, 0x2e31000ee04001, 0x64050004e200009f, 0x3000014040022e50, 0x15250001810400, 0x19f300023e400012, 0xe410011e410019f4, 0x2f310010e530, 0x1e130000400001, 0xf500000f420014b, 0x4000217030001e34], fw [0xef01001cb4000, 0x15f13001a1040005, 0x6040014f42001ef0, 0x20003f1300231000, 0xd7020012e40000, 0xdb510009f5000175, 0x4001ef100021f02, 0x20000015e5300, 0xdf0100055000014, 0xe120002501000010, 0x200001010016e050, 0x9b300000e21001, 0x8250001c6230021e, 0x400003f530011e03, 0xf02001650500, 0xdf0200010000015, 0x6040003f52001d40, 0x1ce2400015040, 0x1c4000003502000, 0x7500000270300025, 0x30019f200002f54, 0x3721001471000, 0x19404001be500008, 0xb500018f030022f0, 0x30002704001b5000, 0x12f020009e30001, 0x8e4000184040008e, 0x3000184020003e40], fw [0x191000005e3400, 0x35010019e530002, 0xf530003f540004e4, 0x20004e2300066030, 0x4e030006f31001, 0xb40200156500022e, 0x4000071000017f42, 0x1b4040018e5300, 0x1a4040005f340002, 0x104001a403000210, 0x10002e410009e400, 0x4f230001f53001, 0x9e400014f4000031, 0x500152040017e02, 0x6400000110100, 0x11040016f530004, 0xa200001e14001d10, 0x5001c105001cb300, 0x5f240008a30000, 0x17500005e0500034, 0x30004f530008f40, 0x19504000540000, 0x81000004f510003, 0x100001d1000014f5, 0x3e4100185020, 0x16e230004400000, 0x3e130004b1000047, 0x12001cf500002e50], fw [0x14a40000710500, 0x23a500008f100000, 0x4040005621000150, 0x5001b50400055030, 0x5f25001a503000, 0x7650000450200094, 0x4f540016705, 0x8e320015f0400, 0x84000023e030007, 0x4010005100000de0, 0x3001bf500015a500, 0x8b400004f40001, 0xb300008e5000061, 0x20000e430007e32, 0x7e210003b2100, 0x1360400107210005, 0x10200030000010e3, 0x2f5000041050, 0x35030006401001, 0x9f43000740000225, 0x15e030005404, 0x1d4050015f0300, 0x1c4050021710001d, 0xf10001c4040006e4, 0x3000eb0100044030, 0x18f230006e31000, 0x9b500000f32000be, 0x3000005040005e53], fw [0x1af30000a50200, 0x7000001df50000a, 0xf530001405000bf2, 0x75010013e040, 0x3f510002e52000, 0x95010018f50001c1, 0x9f520008502, 0x7a210014f1000, 0x8f530010f300003, 0xe50001be51000110, 0x1ae5000031040, 0xc6050003103001, 0xee4000060000003e, 0x430000e310001e52, 0x1de50000750200, 0xa1050007f530005, 0x60500065010004e1, 0x5000001be040, 0x55040004000000, 0x2f24001d5010000f, 0x21001c504001e403, 0x9105000250500, 0x81050004503000a, 0x400000d603000ca2, 0x1000ce050021e030, 0x65030006f24000, 0x16030005e0300094, 0x30001f210015e04], fw [0xc5040007e3100, 0x1ee300021f400004, 0xf500001f500006f2, 0x30004b40001df040, 0xc7030014b30001, 0x46100005f230002e, 0x210004f520006104, 0xd400000b00000, 0xc5030006101000c, 0x4000006e41000b50, 0x20006e0400051050, 0x2f410007250000, 0x51040005e5400041, 0x4000d6020004103, 0x1e5030001e2400, 0x26010004e43001d, 0xf13001cf43001865, 0xcf03000a5000, 0x9b410001f14000, 0x900000024050015a, 0x4000b5010008000, 0x21602000c10200, 0x460300204000009, 0x503001f404000850, 0x1001f400001de230, 0x18a50001ce23001, 0xbf410007b420008a, 0x500018f40000de02], fw [0x6621000df0300, 0x55020003405000e, 0x60200014030004f1, 0x400131020016f050, 0x20e520001f03000, 0x4505000ee02001fe, 0x520005624001bf03, 0x2a500002a2100, 0xb103000af52000b, 0x102000be320004a1, 0x14e40000ee010, 0x3e520009f51000, 0x1000000e4200181, 0xe410008f52, 0xa103000a10000, 0x1ef31000ae30000e, 0x4000002e030015e5, 0x910200091030, 0x81030012e01000, 0x6f050007f52001bf, 0x40009e230008101, 0x205040008e3100, 0xde01001f5000005, 0x603000db410005f0, 0x4001ee410003f240, 0x5000003505000, 0xc000000710300017, 0x4000d5020007101], fw [0x9f42000440500, 0x193300008f430009, 0x505000ef52002161, 0x8505000ce040, 0x1b6030003a50000, 0xea010002e540002e, 0x51000f1020013603, 0x6e25000e70400, 0xf1010000103000a, 0xa30000e1030007f4, 0x3000ef04000e1010, 0x75050021b50000, 0x66040001350000ee, 0x310005e210003e23, 0xd7030004e5100, 0xdf510001e51000c, 0xf230023f030001e5, 0x40007e500003f030, 0x97210002f23002, 0x3a400009f4000214, 0x3f430020f42, 0x2403001ff0200, 0xd103000c1010007, 0xe400006f54000d10, 0x2000c1040013f040, 0x22f40000de32000, 0x6502000ce140001f, 0x230005f150019500], fw [0x10f53000a40500, 0x18e5000021020007, 0xa400007f31000c60, 0x3002240000146150, 0xdf430011102000, 0x9405000cf510011f, 0x30010102000d505, 0x22703000840500, 0xc502000ea310009, 0xb400012f40001040, 0x10a50000c6210, 0x6e510001102000, 0xae54000bf1000151, 0x74050000403, 0x1cf300005e1400, 0x14f3000004020021, 0xf120006f410004e1, 0x30009e54000ce030, 0x2b500008e54000, 0xbf43000c604000b4, 0x5f54001d500, 0x10b400004f4300, 0x4b500011e010006, 0x4020007e540021e5, 0x2000af43001cf400, 0x16604000a505001, 0x36050003e0300054, 0x20022b50000ff40], fw [0x4402000df3200, 0xcf1400186030004, 0xf03000c1000021e5, 0x4f200021a400, 0x6a510009b21001, 0xe50000fe43000be, 0x42001d7030002402, 0x8e40000d40500, 0x7e300002404000c, 0x4020008f30000ee5, 0x4001ee1000005020, 0x3e540003e53000, 0xbf320023400000ae, 0x40000c2040014b20, 0x3f400001f2000, 0x13e05000c5000001, 0xf100014e10001610, 0x10f4000047100, 0x9e430013400000, 0xaf30000de54000ff, 0x32000ce250008e41, 0x3f21000b50000, 0xef430022f410003, 0xf10000e5050009e5, 0x21f030009f230, 0x7a500008f31001, 0x2f410013e030011f, 0x410007e41000ca04], fw [0x7e530007e5100, 0x8b300005f050014, 0xa300009f410016e0, 0x3000be100012e300, 0x221000008f42000, 0x1e040009f100008f, 0x200012e43001c500, 0x11e430000f4000, 0x25040010e540023, 0xf400007f42000310, 0x20001e50000db310, 0x6e240019b50000, 0xaa400006e2100074, 0x20013f540013502, 0xee410005e2500, 0x37030005e240001, 0x5010009a50000ab3, 0x4e540004e530, 0x185000002e04001, 0x5101000ef310011f, 0x3200125040010f42, 0xda51001150400, 0x6f5300105050000, 0xf300006403000de4, 0x2000ce540005f130, 0x56020021702000, 0xbe200004f1200054, 0x3000e4050000e30], fw [0x19e500013a2100, 0x14f200004b200023, 0x5000013e53001973, 0x154000014f540, 0x14a20000df41000, 0x2f430014400000cf, 0x530013f430006a21, 0xd500000c40300, 0x12e3200146140014, 0x6130006105000ea4, 0x10000e400010e410, 0x4b510018102000, 0x1f13000eb3100041, 0x10002e530003f20, 0x10f21000ae5300, 0xae5000134020003, 0x404000bf41000260, 0x30009e520003f500, 0xe7020009e53000, 0xb401000be400007a, 0x300008e530008e51, 0x12404000ef0200, 0x12f0100114040021, 0xf100016e040001e5, 0x3001040500155000, 0xaf420001b50001, 0xce3000236030013e, 0x250003603000a402], fw [0x9f20000840400, 0x570500084030000, 0xf010015f140007f3, 0x1ef300014f430, 0x25000000f31000, 0x7404001310000074, 0x30006f03001ba50, 0x164000010a4100, 0xb104001b100000e, 0xa500015405001670, 0x40014500000ee500, 0x16703000cf05000, 0xe320010b21000fe, 0x42000aa50000a104, 0xee53000350400, 0x4e50000ee510006, 0x40500064040003b4, 0x2160300054010, 0x165000009104001, 0x1f0100054050015e, 0x520008104001ee02, 0x45000014e1500, 0x4404000ff300016, 0x625000ef420003b1, 0xde530014a500, 0xde520001703000, 0xce21000ce24000e4, 0x200071040004703], fw [0x13e240013e2300, 0x17f430004e400011, 0xe400001f24000650, 0x46100018e030, 0x1d1010012e42001, 0x6e14000f1030011e, 0x420002f03000ea51, 0x10e520010e5100, 0xe104000b4040017, 0x4000002f04000650, 0x40013f510003f410, 0x14e30000b403000, 0x14000016f5400134, 0x10012e02001be03, 0x19b30000e70300, 0x55050001b21000e, 0xb50000ef03000172, 0x100045040019b400, 0xdb01000a404001, 0x2f31000ef50001cb, 0x500011f310006e05, 0xa403000e60300, 0x10f4300124010005, 0xf030003e51001140, 0x1000d1040015e240, 0xee030007f50000, 0xc10500104030016f, 0x200014e530009404], fw [0xc501001c62400, 0x26210007f320019, 0xe3000131050009e5, 0x10008e520015f230, 0x14f520006703000, 0x9500001540300121, 0x30010a510014402, 0x111030022e0300, 0x14e5000101040003, 0x1010004a500007e5, 0x20022b40000b5030, 0x1de04001ce40000, 0x6f430007b300019f, 0x5000194000011f02, 0x18a400001b2000, 0x5f530011f400001, 0xb10000e404000a50, 0x30004f420018e410, 0x14e20000e403001, 0x1e020003b500006e, 0x2300095020013500, 0x18400000850300, 0x21e020021b400005, 0xe230013621000240, 0x23e500004e520, 0x17e53001ce50000, 0xd404000c405000d4, 0x3000c4010007503], fw [0x19403000cf1300, 0x13f0300091000017, 0xe040004a400017e0, 0x30018f43000da400, 0x1b6040001604001, 0x8403000bf400002e, 0x230023f50000de51, 0x13405000ce2300, 0x16f0400061000013, 0x404000df400016f0, 0x30000f410015f500, 0x1a500017f52001, 0x100000bf310021e, 0x100016e250016e24, 0x1df03001740200, 0xf4300124030001, 0xe230011403000f50, 0x2000de4000005030, 0x114020010404001, 0xf20000e503000af, 0x320000e020014612, 0x57030016f1300, 0x66050009f210012, 0xf3000164030008f3, 0x20007621001ef400, 0x15e510015e54001, 0x4e140014e1300026, 0x4000ae52000d503], fw [0xde5, 0x171050004f100, 0x154020005e04001, 0x540100144050008f, 0x500014404001d704, 0x1f340010e4000, 0x2f5100135040007, 0xf4000001040005a2, 0x10014b500002f520, 0xdb500004a51001, 0x500000150000025, 0x20013f050012400, 0xe01001150200, 0x1f540010502000f, 0xf2000004010019e5, 0x40019e510021f500, 0xef320001f52000, 0x1502001de0300091, 0x10018e520003500, 0x81020018e5100, 0xbf30000df500004, 0x714000fe40001410, 0x50010b50000db400, 0x19f23000ee52000, 0x6f040001e03000df, 0x31001db500007102]]
set_option maxRecDepth 100000 in
def PTl8 : List ℕ := [fw [0xf200000e, 0x4000005020000403, 0x402000010300, 0xe420000e410000, 0xf3000004000000e3, 0x10000f2100004040, 0xe430000f32000, 0x5040000f4000001, 0x200001010000e21, 0x50100, 0x5000000f420000, 0x10400004010000e2, 0xe010000f010, 0xf410000f43000, 0x5030000e300000f, 0x310000e320000100]]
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
theorem h_5_0_48 : span (Z 5) 48 0 = true := by decide +kernel
theorem h_5_48_48 : span (Z 5) 48 48 = true := by decide +kernel
theorem h_5_96_48 : span (Z 5) 48 96 = true := by decide +kernel
theorem h_5_144_48 : span (Z 5) 48 144 = true := by decide +kernel
theorem h_5_192_48 : span (Z 5) 48 192 = true := by decide +kernel
theorem h_5_240_48 : span (Z 5) 48 240 = true := by decide +kernel
theorem h_5_288_48 : span (Z 5) 48 288 = true := by decide +kernel
theorem h_5_336_48 : span (Z 5) 48 336 = true := by decide +kernel
theorem h_5_384_48 : span (Z 5) 48 384 = true := by decide +kernel
theorem h_5_432_48 : span (Z 5) 48 432 = true := by decide +kernel
theorem h_5_480_48 : span (Z 5) 48 480 = true := by decide +kernel
theorem h_5_528_48 : span (Z 5) 48 528 = true := by decide +kernel
theorem h_5_576_48 : span (Z 5) 48 576 = true := by decide +kernel
theorem h_5_624_48 : span (Z 5) 48 624 = true := by decide +kernel
theorem h_5_672_48 : span (Z 5) 48 672 = true := by decide +kernel
theorem h_5_720_48 : span (Z 5) 48 720 = true := by decide +kernel
theorem h_5_768_17 : span (Z 5) 17 768 = true := by decide +kernel
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 h_5_0_48 h_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 h_5_96_48 h_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 h_5_192_48 h_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 h_5_288_48 h_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 h_5_384_48 h_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 h_5_480_48 h_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 h_5_576_48 h_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 h_5_672_48 h_5_720_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_785 : span (Z 5) 785 0 = true := @span_join (Z 5) 768 0 17 j_5_0_768 h_5_768_17
theorem z_5 : span (Z 5) 785 0 = true := j_5_0_785
theorem h_6_0_48 : span (Z 6) 48 0 = true := by decide +kernel
theorem h_6_48_48 : span (Z 6) 48 48 = true := by decide +kernel
theorem h_6_96_48 : span (Z 6) 48 96 = true := by decide +kernel
theorem h_6_144_48 : span (Z 6) 48 144 = true := by decide +kernel
theorem h_6_192_48 : span (Z 6) 48 192 = true := by decide +kernel
theorem h_6_240_48 : span (Z 6) 48 240 = true := by decide +kernel
theorem h_6_288_48 : span (Z 6) 48 288 = true := by decide +kernel
theorem h_6_336_48 : span (Z 6) 48 336 = true := by decide +kernel
theorem h_6_384_48 : span (Z 6) 48 384 = true := by decide +kernel
theorem h_6_432_48 : span (Z 6) 48 432 = true := by decide +kernel
theorem h_6_480_48 : span (Z 6) 48 480 = true := by decide +kernel
theorem h_6_528_48 : span (Z 6) 48 528 = true := by decide +kernel
theorem h_6_576_48 : span (Z 6) 48 576 = true := by decide +kernel
theorem h_6_624_48 : span (Z 6) 48 624 = true := by decide +kernel
theorem h_6_672_48 : span (Z 6) 48 672 = true := by decide +kernel
theorem h_6_720_48 : span (Z 6) 48 720 = true := by decide +kernel
theorem h_6_768_48 : span (Z 6) 48 768 = true := by decide +kernel
theorem h_6_816_48 : span (Z 6) 48 816 = true := by decide +kernel
theorem h_6_864_48 : span (Z 6) 48 864 = true := by decide +kernel
theorem h_6_912_48 : span (Z 6) 48 912 = true := by decide +kernel
theorem h_6_960_48 : span (Z 6) 48 960 = true := by decide +kernel
theorem h_6_1008_48 : span (Z 6) 48 1008 = true := by decide +kernel
theorem h_6_1056_48 : span (Z 6) 48 1056 = true := by decide +kernel
theorem h_6_1104_48 : span (Z 6) 48 1104 = true := by decide +kernel
theorem h_6_1152_48 : span (Z 6) 48 1152 = true := by decide +kernel
theorem h_6_1200_48 : span (Z 6) 48 1200 = true := by decide +kernel
theorem h_6_1248_48 : span (Z 6) 48 1248 = true := by decide +kernel
theorem h_6_1296_48 : span (Z 6) 48 1296 = true := by decide +kernel
theorem h_6_1344_48 : span (Z 6) 48 1344 = true := by decide +kernel
theorem h_6_1392_48 : span (Z 6) 48 1392 = true := by decide +kernel
theorem h_6_1440_48 : span (Z 6) 48 1440 = true := by decide +kernel
theorem h_6_1488_48 : span (Z 6) 48 1488 = true := by decide +kernel
theorem h_6_1536_48 : span (Z 6) 48 1536 = true := by decide +kernel
theorem h_6_1584_48 : span (Z 6) 48 1584 = true := by decide +kernel
theorem h_6_1632_48 : span (Z 6) 48 1632 = true := by decide +kernel
theorem h_6_1680_48 : span (Z 6) 48 1680 = true := by decide +kernel
theorem h_6_1728_48 : span (Z 6) 48 1728 = true := by decide +kernel
theorem h_6_1776_48 : span (Z 6) 48 1776 = true := by decide +kernel
theorem h_6_1824_48 : span (Z 6) 48 1824 = true := by decide +kernel
theorem h_6_1872_48 : span (Z 6) 48 1872 = true := by decide +kernel
theorem h_6_1920_48 : span (Z 6) 48 1920 = true := by decide +kernel
theorem h_6_1968_48 : span (Z 6) 48 1968 = true := by decide +kernel
theorem h_6_2016_48 : span (Z 6) 48 2016 = true := by decide +kernel
theorem h_6_2064_48 : span (Z 6) 48 2064 = true := by decide +kernel
theorem h_6_2112_48 : span (Z 6) 48 2112 = true := by decide +kernel
theorem h_6_2160_48 : span (Z 6) 48 2160 = true := by decide +kernel
theorem h_6_2208_48 : span (Z 6) 48 2208 = true := by decide +kernel
theorem h_6_2256_48 : span (Z 6) 48 2256 = true := by decide +kernel
theorem h_6_2304_48 : span (Z 6) 48 2304 = true := by decide +kernel
theorem h_6_2352_48 : span (Z 6) 48 2352 = true := by decide +kernel
theorem h_6_2400_48 : span (Z 6) 48 2400 = true := by decide +kernel
theorem h_6_2448_48 : span (Z 6) 48 2448 = true := by decide +kernel
theorem h_6_2496_48 : span (Z 6) 48 2496 = true := by decide +kernel
theorem h_6_2544_48 : span (Z 6) 48 2544 = true := by decide +kernel
theorem h_6_2592_48 : span (Z 6) 48 2592 = true := by decide +kernel
theorem h_6_2640_48 : span (Z 6) 48 2640 = true := by decide +kernel
theorem h_6_2688_48 : span (Z 6) 48 2688 = true := by decide +kernel
theorem h_6_2736_48 : span (Z 6) 48 2736 = true := by decide +kernel
theorem h_6_2784_48 : span (Z 6) 48 2784 = true := by decide +kernel
theorem h_6_2832_48 : span (Z 6) 48 2832 = true := by decide +kernel
theorem h_6_2880_48 : span (Z 6) 48 2880 = true := by decide +kernel
theorem h_6_2928_48 : span (Z 6) 48 2928 = true := by decide +kernel
theorem h_6_2976_48 : span (Z 6) 48 2976 = true := by decide +kernel
theorem h_6_3024_48 : span (Z 6) 48 3024 = true := by decide +kernel
theorem h_6_3072_48 : span (Z 6) 48 3072 = true := by decide +kernel
theorem h_6_3120_48 : span (Z 6) 48 3120 = true := by decide +kernel
theorem h_6_3168_48 : span (Z 6) 48 3168 = true := by decide +kernel
theorem h_6_3216_48 : span (Z 6) 48 3216 = true := by decide +kernel
theorem h_6_3264_48 : span (Z 6) 48 3264 = true := by decide +kernel
theorem h_6_3312_48 : span (Z 6) 48 3312 = true := by decide +kernel
theorem h_6_3360_48 : span (Z 6) 48 3360 = true := by decide +kernel
theorem h_6_3408_48 : span (Z 6) 48 3408 = true := by decide +kernel
theorem h_6_3456_48 : span (Z 6) 48 3456 = true := by decide +kernel
theorem h_6_3504_48 : span (Z 6) 48 3504 = true := by decide +kernel
theorem h_6_3552_48 : span (Z 6) 48 3552 = true := by decide +kernel
theorem h_6_3600_48 : span (Z 6) 48 3600 = true := by decide +kernel
theorem h_6_3648_48 : span (Z 6) 48 3648 = true := by decide +kernel
theorem h_6_3696_48 : span (Z 6) 48 3696 = true := by decide +kernel
theorem h_6_3744_48 : span (Z 6) 48 3744 = true := by decide +kernel
theorem h_6_3792_30 : span (Z 6) 30 3792 = true := by decide +kernel
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 h_6_0_48 h_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 h_6_96_48 h_6_144_48
theorem j_6_192_96 : span (Z 6) 96 192 = true := @span_join (Z 6) 48 192 48 h_6_192_48 h_6_240_48
theorem j_6_288_96 : span (Z 6) 96 288 = true := @span_join (Z 6) 48 288 48 h_6_288_48 h_6_336_48
theorem j_6_384_96 : span (Z 6) 96 384 = true := @span_join (Z 6) 48 384 48 h_6_384_48 h_6_432_48
theorem j_6_480_96 : span (Z 6) 96 480 = true := @span_join (Z 6) 48 480 48 h_6_480_48 h_6_528_48
theorem j_6_576_96 : span (Z 6) 96 576 = true := @span_join (Z 6) 48 576 48 h_6_576_48 h_6_624_48
theorem j_6_672_96 : span (Z 6) 96 672 = true := @span_join (Z 6) 48 672 48 h_6_672_48 h_6_720_48
theorem j_6_768_96 : span (Z 6) 96 768 = true := @span_join (Z 6) 48 768 48 h_6_768_48 h_6_816_48
theorem j_6_864_96 : span (Z 6) 96 864 = true := @span_join (Z 6) 48 864 48 h_6_864_48 h_6_912_48
theorem j_6_960_96 : span (Z 6) 96 960 = true := @span_join (Z 6) 48 960 48 h_6_960_48 h_6_1008_48
theorem j_6_1056_96 : span (Z 6) 96 1056 = true := @span_join (Z 6) 48 1056 48 h_6_1056_48 h_6_1104_48
theorem j_6_1152_96 : span (Z 6) 96 1152 = true := @span_join (Z 6) 48 1152 48 h_6_1152_48 h_6_1200_48
theorem j_6_1248_96 : span (Z 6) 96 1248 = true := @span_join (Z 6) 48 1248 48 h_6_1248_48 h_6_1296_48
theorem j_6_1344_96 : span (Z 6) 96 1344 = true := @span_join (Z 6) 48 1344 48 h_6_1344_48 h_6_1392_48
theorem j_6_1440_96 : span (Z 6) 96 1440 = true := @span_join (Z 6) 48 1440 48 h_6_1440_48 h_6_1488_48
theorem j_6_1536_96 : span (Z 6) 96 1536 = true := @span_join (Z 6) 48 1536 48 h_6_1536_48 h_6_1584_48
theorem j_6_1632_96 : span (Z 6) 96 1632 = true := @span_join (Z 6) 48 1632 48 h_6_1632_48 h_6_1680_48
theorem j_6_1728_96 : span (Z 6) 96 1728 = true := @span_join (Z 6) 48 1728 48 h_6_1728_48 h_6_1776_48
theorem j_6_1824_96 : span (Z 6) 96 1824 = true := @span_join (Z 6) 48 1824 48 h_6_1824_48 h_6_1872_48
theorem j_6_1920_96 : span (Z 6) 96 1920 = true := @span_join (Z 6) 48 1920 48 h_6_1920_48 h_6_1968_48
theorem j_6_2016_96 : span (Z 6) 96 2016 = true := @span_join (Z 6) 48 2016 48 h_6_2016_48 h_6_2064_48
theorem j_6_2112_96 : span (Z 6) 96 2112 = true := @span_join (Z 6) 48 2112 48 h_6_2112_48 h_6_2160_48
theorem j_6_2208_96 : span (Z 6) 96 2208 = true := @span_join (Z 6) 48 2208 48 h_6_2208_48 h_6_2256_48
theorem j_6_2304_96 : span (Z 6) 96 2304 = true := @span_join (Z 6) 48 2304 48 h_6_2304_48 h_6_2352_48
theorem j_6_2400_96 : span (Z 6) 96 2400 = true := @span_join (Z 6) 48 2400 48 h_6_2400_48 h_6_2448_48
theorem j_6_2496_96 : span (Z 6) 96 2496 = true := @span_join (Z 6) 48 2496 48 h_6_2496_48 h_6_2544_48
theorem j_6_2592_96 : span (Z 6) 96 2592 = true := @span_join (Z 6) 48 2592 48 h_6_2592_48 h_6_2640_48
theorem j_6_2688_96 : span (Z 6) 96 2688 = true := @span_join (Z 6) 48 2688 48 h_6_2688_48 h_6_2736_48
theorem j_6_2784_96 : span (Z 6) 96 2784 = true := @span_join (Z 6) 48 2784 48 h_6_2784_48 h_6_2832_48
theorem j_6_2880_96 : span (Z 6) 96 2880 = true := @span_join (Z 6) 48 2880 48 h_6_2880_48 h_6_2928_48
theorem j_6_2976_96 : span (Z 6) 96 2976 = true := @span_join (Z 6) 48 2976 48 h_6_2976_48 h_6_3024_48
theorem j_6_3072_96 : span (Z 6) 96 3072 = true := @span_join (Z 6) 48 3072 48 h_6_3072_48 h_6_3120_48
theorem j_6_3168_96 : span (Z 6) 96 3168 = true := @span_join (Z 6) 48 3168 48 h_6_3168_48 h_6_3216_48
theorem j_6_3264_96 : span (Z 6) 96 3264 = true := @span_join (Z 6) 48 3264 48 h_6_3264_48 h_6_3312_48
theorem j_6_3360_96 : span (Z 6) 96 3360 = true := @span_join (Z 6) 48 3360 48 h_6_3360_48 h_6_3408_48
theorem j_6_3456_96 : span (Z 6) 96 3456 = true := @span_join (Z 6) 48 3456 48 h_6_3456_48 h_6_3504_48
theorem j_6_3552_96 : span (Z 6) 96 3552 = true := @span_join (Z 6) 48 3552 48 h_6_3552_48 h_6_3600_48
theorem j_6_3648_96 : span (Z 6) 96 3648 = true := @span_join (Z 6) 48 3648 48 h_6_3648_48 h_6_3696_48
theorem j_6_3744_78 : span (Z 6) 78 3744 = true := @span_join (Z 6) 48 3744 30 h_6_3744_48 h_6_3792_30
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
theorem j_6_3648_174 : span (Z 6) 174 3648 = true := @span_join (Z 6) 96 3648 78 j_6_3648_96 j_6_3744_78
theorem j_6_0_384 : span (Z 6) 384 0 = true := @span_join (Z 6) 192 0 192 j_6_0_192 j_6_192_192
theorem j_6_384_384 : span (Z 6) 384 384 = true := @span_join (Z 6) 192 384 192 j_6_384_192 j_6_576_192
theorem j_6_768_384 : span (Z 6) 384 768 = true := @span_join (Z 6) 192 768 192 j_6_768_192 j_6_960_192
theorem j_6_1152_384 : span (Z 6) 384 1152 = true := @span_join (Z 6) 192 1152 192 j_6_1152_192 j_6_1344_192
theorem j_6_1536_384 : span (Z 6) 384 1536 = true := @span_join (Z 6) 192 1536 192 j_6_1536_192 j_6_1728_192
theorem j_6_1920_384 : span (Z 6) 384 1920 = true := @span_join (Z 6) 192 1920 192 j_6_1920_192 j_6_2112_192
theorem j_6_2304_384 : span (Z 6) 384 2304 = true := @span_join (Z 6) 192 2304 192 j_6_2304_192 j_6_2496_192
theorem j_6_2688_384 : span (Z 6) 384 2688 = true := @span_join (Z 6) 192 2688 192 j_6_2688_192 j_6_2880_192
theorem j_6_3072_384 : span (Z 6) 384 3072 = true := @span_join (Z 6) 192 3072 192 j_6_3072_192 j_6_3264_192
theorem j_6_3456_366 : span (Z 6) 366 3456 = true := @span_join (Z 6) 192 3456 174 j_6_3456_192 j_6_3648_174
theorem j_6_0_768 : span (Z 6) 768 0 = true := @span_join (Z 6) 384 0 384 j_6_0_384 j_6_384_384
theorem j_6_768_768 : span (Z 6) 768 768 = true := @span_join (Z 6) 384 768 384 j_6_768_384 j_6_1152_384
theorem j_6_1536_768 : span (Z 6) 768 1536 = true := @span_join (Z 6) 384 1536 384 j_6_1536_384 j_6_1920_384
theorem j_6_2304_768 : span (Z 6) 768 2304 = true := @span_join (Z 6) 384 2304 384 j_6_2304_384 j_6_2688_384
theorem j_6_3072_750 : span (Z 6) 750 3072 = true := @span_join (Z 6) 384 3072 366 j_6_3072_384 j_6_3456_366
theorem j_6_0_1536 : span (Z 6) 1536 0 = true := @span_join (Z 6) 768 0 768 j_6_0_768 j_6_768_768
theorem j_6_1536_1536 : span (Z 6) 1536 1536 = true := @span_join (Z 6) 768 1536 768 j_6_1536_768 j_6_2304_768
theorem j_6_0_3072 : span (Z 6) 3072 0 = true := @span_join (Z 6) 1536 0 1536 j_6_0_1536 j_6_1536_1536
theorem j_6_0_3822 : span (Z 6) 3822 0 = true := @span_join (Z 6) 3072 0 750 j_6_0_3072 j_6_3072_750
theorem z_6 : span (Z 6) 3822 0 = true := j_6_0_3822
theorem h_7_0_48 : span (Z 7) 48 0 = true := by decide +kernel
theorem h_7_48_48 : span (Z 7) 48 48 = true := by decide +kernel
theorem h_7_96_48 : span (Z 7) 48 96 = true := by decide +kernel
theorem h_7_144_48 : span (Z 7) 48 144 = true := by decide +kernel
theorem h_7_192_48 : span (Z 7) 48 192 = true := by decide +kernel
theorem h_7_240_48 : span (Z 7) 48 240 = true := by decide +kernel
theorem h_7_288_48 : span (Z 7) 48 288 = true := by decide +kernel
theorem h_7_336_48 : span (Z 7) 48 336 = true := by decide +kernel
theorem h_7_384_48 : span (Z 7) 48 384 = true := by decide +kernel
theorem h_7_432_48 : span (Z 7) 48 432 = true := by decide +kernel
theorem h_7_480_48 : span (Z 7) 48 480 = true := by decide +kernel
theorem h_7_528_48 : span (Z 7) 48 528 = true := by decide +kernel
theorem h_7_576_48 : span (Z 7) 48 576 = true := by decide +kernel
theorem h_7_624_48 : span (Z 7) 48 624 = true := by decide +kernel
theorem h_7_672_48 : span (Z 7) 48 672 = true := by decide +kernel
theorem h_7_720_48 : span (Z 7) 48 720 = true := by decide +kernel
theorem h_7_768_48 : span (Z 7) 48 768 = true := by decide +kernel
theorem h_7_816_48 : span (Z 7) 48 816 = true := by decide +kernel
theorem h_7_864_48 : span (Z 7) 48 864 = true := by decide +kernel
theorem h_7_912_48 : span (Z 7) 48 912 = true := by decide +kernel
theorem h_7_960_48 : span (Z 7) 48 960 = true := by decide +kernel
theorem h_7_1008_48 : span (Z 7) 48 1008 = true := by decide +kernel
theorem h_7_1056_26 : span (Z 7) 26 1056 = true := by decide +kernel
theorem j_7_0_96 : span (Z 7) 96 0 = true := @span_join (Z 7) 48 0 48 h_7_0_48 h_7_48_48
theorem j_7_96_96 : span (Z 7) 96 96 = true := @span_join (Z 7) 48 96 48 h_7_96_48 h_7_144_48
theorem j_7_192_96 : span (Z 7) 96 192 = true := @span_join (Z 7) 48 192 48 h_7_192_48 h_7_240_48
theorem j_7_288_96 : span (Z 7) 96 288 = true := @span_join (Z 7) 48 288 48 h_7_288_48 h_7_336_48
theorem j_7_384_96 : span (Z 7) 96 384 = true := @span_join (Z 7) 48 384 48 h_7_384_48 h_7_432_48
theorem j_7_480_96 : span (Z 7) 96 480 = true := @span_join (Z 7) 48 480 48 h_7_480_48 h_7_528_48
theorem j_7_576_96 : span (Z 7) 96 576 = true := @span_join (Z 7) 48 576 48 h_7_576_48 h_7_624_48
theorem j_7_672_96 : span (Z 7) 96 672 = true := @span_join (Z 7) 48 672 48 h_7_672_48 h_7_720_48
theorem j_7_768_96 : span (Z 7) 96 768 = true := @span_join (Z 7) 48 768 48 h_7_768_48 h_7_816_48
theorem j_7_864_96 : span (Z 7) 96 864 = true := @span_join (Z 7) 48 864 48 h_7_864_48 h_7_912_48
theorem j_7_960_96 : span (Z 7) 96 960 = true := @span_join (Z 7) 48 960 48 h_7_960_48 h_7_1008_48
theorem j_7_0_192 : span (Z 7) 192 0 = true := @span_join (Z 7) 96 0 96 j_7_0_96 j_7_96_96
theorem j_7_192_192 : span (Z 7) 192 192 = true := @span_join (Z 7) 96 192 96 j_7_192_96 j_7_288_96
theorem j_7_384_192 : span (Z 7) 192 384 = true := @span_join (Z 7) 96 384 96 j_7_384_96 j_7_480_96
theorem j_7_576_192 : span (Z 7) 192 576 = true := @span_join (Z 7) 96 576 96 j_7_576_96 j_7_672_96
theorem j_7_768_192 : span (Z 7) 192 768 = true := @span_join (Z 7) 96 768 96 j_7_768_96 j_7_864_96
theorem j_7_960_122 : span (Z 7) 122 960 = true := @span_join (Z 7) 96 960 26 j_7_960_96 h_7_1056_26
theorem j_7_0_384 : span (Z 7) 384 0 = true := @span_join (Z 7) 192 0 192 j_7_0_192 j_7_192_192
theorem j_7_384_384 : span (Z 7) 384 384 = true := @span_join (Z 7) 192 384 192 j_7_384_192 j_7_576_192
theorem j_7_768_314 : span (Z 7) 314 768 = true := @span_join (Z 7) 192 768 122 j_7_768_192 j_7_960_122
theorem j_7_0_768 : span (Z 7) 768 0 = true := @span_join (Z 7) 384 0 384 j_7_0_384 j_7_384_384
theorem j_7_0_1082 : span (Z 7) 1082 0 = true := @span_join (Z 7) 768 0 314 j_7_0_768 j_7_768_314
theorem z_7 : span (Z 7) 1082 0 = true := j_7_0_1082
theorem h_8_0_36 : span (Z 8) 36 0 = true := by decide +kernel
theorem z_8 : span (Z 8) 36 0 = true := h_8_0_36
theorem h_9_0_1 : span (Z 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z 9) 1 0 = true := h_9_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 5 fT t → 10 ≤ t := by
  refine prove_base 5 256 9 fT rowsT xsT poolT NN NB HB HT PT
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
