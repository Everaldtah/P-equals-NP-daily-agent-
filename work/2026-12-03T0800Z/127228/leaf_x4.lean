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
def fT : BFn 5 := fun x => (323880942 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28, 1, 2, 3, 5, 6, 7, 8, 9, 10, 17, 18, 19, 22, 24, 25, 28]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x4aad4aad4aad4aad, 0x4aad4aad4aad4aad, 0x4aad4aad4aad4aad, 0x4aad4aad4aad4aad, 0xffff0000ffffffff, 0xffffffff0000, 0xffff0000ffff, 0xffff00000000], fw [0x1d361d361d361d36, 0x1d361d361d361d36, 0x1d361d361d361d36, 0x1d361d361d361d36, 0xffffffff0000ffff, 0xffffffff00000000, 0xffffffff0000, 0xffff00000000], fw [0x9038903890389038, 0x9038903890389038, 0x9038903890389038, 0x9038903890389038, 0xffffffffffff0000, 0xffffffffffff, 0xffffffffffff, 0xffff0000ffff0000], fw [0xe1c0e1c0e1c0e1c0, 0xe1c0e1c0e1c0e1c0, 0xe1c0e1c0e1c0e1c0, 0xe1c0e1c0e1c0e1c0, 0xffffffffffffffff, 0xffff000000000000, 0xffffffffffff, 0xffffffff00000000], fw [0xfe00fe00fe00fe00, 0xfe00fe00fe00fe00, 0xfe00fe00fe00fe00, 0xfe00fe00fe00fe00, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff000000000000, 0x0]]
def NN : ℕ → ℕ
  | 5 => 785
  | 6 => 3822
  | 7 => 1082
  | 8 => 36
  | 9 => 1
  | _ => 0
set_option maxRecDepth 100000 in
def HTl5 : List ℕ := [fw [0x14415d1714150d79, 0x135a909212be6b8c, 0x1260327011999f64, 0x114693571046d015, 0x1009189a0fd434ac, 0xfabb5040f6d2e7b, 0xf10b7270ed71b43, 0xec30e4c0e956acc, 0xe70e0320e6eaea0, 0xdf7b1000d6e9485, 0xd28399a0d040c36, 0xcf54daf0cbf1b42, 0xcb4fd080c0cceda, 0xbec31580beb624f, 0xbaaa2a20b609e6e, 0xb5688440b452884, 0xad301ad0a225289, 0xa0f0ffc09ac0e1a, 0x9a05721095cba78, 0x959351e09360f5d, 0x9012b6f083ff02d, 0x7a9f20307988add, 0x793b052076f8630, 0x724a7c306d2510e, 0x68c915205e1f3cb, 0x5b66d24055c060a, 0x4ce16af04b73dce, 0x3b0a15603af2c9f, 0x32c2764028f9669, 0x28166b5022fd7ac, 0x22cbaad01a34fbc, 0x147dcf800cfffa3], fw [0x2a6266c92a1ab1db, 0x29ed9e4629db0dba, 0x29809813297ca0b3, 0x28de9fa028ad82a9, 0x287cc36928008703, 0x27cb989d27b1f387, 0x26cc8c5125842de1, 0x253807852501c93e, 0x24471d5a243ed844, 0x23f2bdae23bbedd5, 0x23af961022ab47c5, 0x22a997762295629d, 0x21a9ba2c20c93792, 0x20a55be8209e967b, 0x2082e5851ff98314, 0x1f8a3c3e1f132195, 0x1ee0c9861e9dd2f7, 0x1e69a1e01e64fe48, 0x1e1601291e03c845, 0x1d97a34e1c618962, 0x1c509d741c031e82, 0x1bb74deb1bab770a, 0x1b6ead9b1aff4ec3, 0x1ae816b619d252ab, 0x19cb8d3e19530a20, 0x19333bad190b92ad, 0x18b7330118b03672, 0x184018581719d952, 0x17154d5c16b97cce, 0x1668fd34158dace5, 0x157d94371541b7dd, 0x1530154514ec112a], fw [0x3e68d0223e1b09b5, 0x3d91e4bc3cfa0e17, 0x3cad7d433c684b0d, 0x3c509b5f3bed73be, 0x3ba5864f3b958726, 0x3ac9fc543abc1693, 0x3a4e6a4d3a110183, 0x39d9676839b91b94, 0x39a5eeec39a4c6be, 0x397f51a4395ff270, 0x393ffce338fe792e, 0x38f9b1ae38e3b2fb, 0x3829d53c38001070, 0x36a477bb36870095, 0x362704da35e5e8dd, 0x35a5b572357d9222, 0x35719af93547f868, 0x33e90d5633b09602, 0x3301f81a32e61257, 0x32d2e5af32b189b6, 0x326ead7e31a51acc, 0x314456e6313b5cf9, 0x31357006312f8618, 0x30da963a30a18784, 0x30756b612f90e307, 0x2f808be62f6d413b, 0x2ed7192e2e9b2e9a, 0x2e693c112e0b3c0c, 0x2dc0f1872cdd8cc5, 0x2cb047b62bde8079, 0x2b9d647c2b396a7a, 0x2ac5c6eb2ab08d36], fw [0x4d2689ac4d1f53a2, 0x4cf6ace74cd4d560, 0x4cad32094c852c64, 0x4c77c94f4c5f90e3, 0x4aeac6e44ad6d85a, 0x4aceaf594aa5f2a5, 0x4a316b2b4a1171a2, 0x4a043adf49951a68, 0x4908edfe48d1de36, 0x48d03047483598c4, 0x47f2bc8c479cb2e0, 0x478a83b446ef9dd8, 0x46b97f1446b0cf6e, 0x466fe87b460e6a04, 0x45a4c01245a2a9af, 0x457992a145447bd9, 0x4514f21544f16674, 0x44d6db1a44b21290, 0x4470e4bb44538f7a, 0x4424154f441f3da8, 0x440dad3d438968be, 0x43789c69433e6865, 0x430432e142f7ccec, 0x4264ada8418e7e28, 0x41628f87414a0b11, 0x4121738a40fcdc2d, 0x40bd79884069d631, 0x401c949b3ff8767d, 0x3fe82faf3fe675d7, 0x3f3bb1333f190752, 0x3efe471e3ee719fd, 0x3ec0f5403eadb1d3], fw [0x62dd0d6062aa98ba, 0x6267ee7b61c0d539, 0x6189212b615aa96a, 0x60deb96e60bbc9c5, 0x60b891ee603aa474, 0x5f904d855f75e0de, 0x5ec8cd3b5e9b3c07, 0x5e5a7ee15e3654bf, 0x5df123515db2a594, 0x5d15a34a5cddbd40, 0x5c6ca4735b94e53e, 0x5b877eed5b60e1ab, 0x5b1a5c455af463e5, 0x5ae503bd5aba6dee, 0x5a413c0f5a2f5c31, 0x5a0b653d59344397, 0x592460975920a7c3, 0x5911fa6158fcab77, 0x58505a8b57e8bcb6, 0x57aaed5c57a182b3, 0x5760018e56b25c04, 0x5696350d556c3ebd, 0x54c5721b54b475b0, 0x549d1660542964b4, 0x540f9efa53f20150, 0x530fcf6852d4203b, 0x523ef12451ec5a1b, 0x51ab732850d7e41f, 0x50388647501a6c64, 0x4fe6d7d04fa28188, 0x4f4c2cd44dc120ca, 0x4d735c514d58fe52], fw [0x7c7aa1527beba4cf, 0x7b16fbad7b0debe9, 0x7af0c03d7acf83db, 0x7a9910417a88a957, 0x7a1f8d257a17d0cb, 0x79431f7d78fef53b, 0x78d6479e7879ece4, 0x7790062176eaa52a, 0x76deb87876cd1379, 0x764a0e3e76388d71, 0x75a798157550f9c9, 0x7453549a73d2f482, 0x73c049e57336b4a2, 0x71f0b3817138ee00, 0x70a83bdc706912cb, 0x6ffa0a3c6fc54b1d, 0x6f7705016f09130a, 0x6edca4746ebe3c93, 0x6e7c97736dddf8af, 0x6d057d526c748830, 0x6c424f6c6c1a441b, 0x6bcec8396ba32dcb, 0x6ae816146a8f257b, 0x6a65f5c769a4f746, 0x6908a59368ee3041, 0x6893de7667459efa, 0x66b528d46678ca5f, 0x65cc8e4a656f462f, 0x6568a9bd65473ade, 0x652d881e65095dfc, 0x6489c0706432f197, 0x63bc1c3e630d6669], fw [0x8fc547bd8f813f7e, 0x8f7f703c8ed94598, 0x8ed534c58ec95de4, 0x8e8c94758dd72bb7, 0x8c70f0fa8c3c362b, 0x8bff4c908acfc042, 0x8a68e9fb89c51c59, 0x890e2dcb88d305ad, 0x88c5908988907dde, 0x885f9eb78843ad3b, 0x8837d8ac88022b88, 0x87f654a787eb6146, 0x87990f568704227a, 0x86eb63a286e38507, 0x869091698678776c, 0x8635950285fd06b1, 0x85f22fd1859de7bd, 0x8585294084e06700, 0x84a5ac5b847eaa2a, 0x8401589283f3e362, 0x8347084382ca638d, 0x829ba10a8297da42, 0x823d55cb82336f22, 0x81e0f526818c957a, 0x8164cf6f815bb294, 0x814fdbb380c785f2, 0x805da9868020659a, 0x7fbcbf947fa56e2f, 0x7f9435957f3a1381, 0x7e630f5e7dd2a31e, 0x7da2dce57d90b532, 0x7d8ff9887d687a30], fw [0xa3df9a8aa374d73f, 0xa316cedaa2d49ead, 0xa2aec9e1a1cbc8c3, 0xa1b91574a1835b9e, 0xa154f05aa154bfc7, 0xa0d8468ea06c21fa, 0x9efc67539ebb4b56, 0x9eb98b1b9ea7e340, 0x9ea7ae8e9e575154, 0x9e21072c9dbeec81, 0x9d804da39cb64dcd, 0x9bdbc0a49af763de, 0x9ae60c379ae5ed80, 0x9ad9ca219a525bb2, 0x9a47550f99ea732b, 0x99e6a53399c97af6, 0x999716299933046a, 0x9855ee5f9816e466, 0x97e8421997d4a551, 0x97844817973e9e8a, 0x96e404d596e09e85, 0x96d9d4af96cd7cea, 0x969850fa9647d0f1, 0x960f9a53960074db, 0x95d4180f959d5a80, 0x951844a394c71c53, 0x9326ebf3931769ee, 0x92af92ee92a476a0, 0x929886459182e522, 0x90be3475909bcfe6, 0x906b954d90636bdf, 0x9006cb728fe13708], fw [0xb6aea5aeb6968343, 0xb66ffa38b61cd619, 0xb598a708b58f9bca, 0xb5829482b55edc8a, 0xb51a6993b487c658, 0xb46040a5b32dbc04, 0xb3061689b2caee55, 0xb26f40c9b23a5cdb, 0xb236ee2cb05dd92f, 0xb04ddb65afc95041, 0xafc37a06af8631e7, 0xaf454af4af1b2537, 0xaece41f8aeaf8b45, 0xae525987ae4476d4, 0xad8d3768ad877509, 0xad80af9cace7abcc, 0xace604a0ac6c555f, 0xac3ae8a0ac330d4c, 0xac31da65abf53ab6, 0xab63e4efab0d341d, 0xaaf2649eaac605e9, 0xaaabf563a932b695, 0xa8b328aaa8765c6c, 0xa87241b7a87130d9, 0xa85f6fb1a81c9553, 0xa7ca2fd7a758040f, 0xa733b61ca71d65fd, 0xa6ccb3d1a61554ce, 0xa6104d78a5e68787, 0xa5cf7090a5b8d10d, 0xa58c9458a4bd6bfb, 0xa45356e0a3e9b8c4], fw [0xc9b41be7c996c357, 0xc932b480c8c9404f, 0xc8b78210c7c44643, 0xc79e2fb4c79025fa, 0xc764623ec73a86e5, 0xc72fe15ac69b34b5, 0xc68c19acc688080d, 0xc6392e15c62db642, 0xc5d4922fc5547d26, 0xc50fbfa5c4c03101, 0xc3c48194c30b8417, 0xc3091dfbc304beaa, 0xc2e112aac258deb2, 0xc1f0646dc17949c4, 0xc146e002c0cb2677, 0xc0a73e35c092af23, 0xc076e52cc0447086, 0xc029c3e3bfb4fed0, 0xbfb4bbd5bfa760eb, 0xbf5aad05befacb7c, 0xbeb6c5a3be6946b1, 0xbdcf1e82bd531f0a, 0xbd4e3ee5bcf5db48, 0xbc62a507bc3513d3, 0xbc31b56dbb4fbe1e, 0xbac87873baa64087, 0xba67eba0b9d434f8, 0xb9a3dbefb9800181, 0xb9716749b8efcedd, 0xb8b43411b81b6b59, 0xb7cff96ab7c933fd, 0xb7a7e00cb7717654], fw [0xe04e47a6e0018ca3, 0xdf603646df34af0b, 0xdeb52136de039629, 0xddf78152dd1caeaf, 0xdcf31979dcf04863, 0xdc5c8bc6dc204320, 0xdc1f43c3dc0c171b, 0xdba094ffdb61020b, 0xdb4578b9da5fd2cf, 0xd959e270d92e8366, 0xd8cb48d4d88e506d, 0xd88d2d09d7e12551, 0xd71ebe85d6b41008, 0xd6773389d64ca085, 0xd64a7141d616be31, 0xd5ce7a9bd54b792a, 0xd5390dded517b1e5, 0xd501af75d49effc5, 0xd4789044d46c9cd5, 0xd3c034c0d39b9835, 0xd3514da1d2a23c9f, 0xd27b6238d2142854, 0xd1e6b415d0d08c6e, 0xcfb0606fcf8a8b4d, 0xcf251c23ce44a8a8, 0xce02ea97cda58707, 0xcd5f22e9cc76e2b7, 0xcbe2c8e2cbc90382, 0xcb37b3d2cb13aad8, 0xcae2eb98cadb3384, 0xcaad5ca6ca181bb6, 0xc9fd8331c9dc2738], fw [0xf9928bfdf8a3101a, 0xf84a2a2df83ceaee, 0xf7713e9cf71a9ddf, 0xf6ccdc36f5eeadfa, 0xf5b5c11cf575f797, 0xf50c2bf8f48d3569, 0xf485bb10f33e4c74, 0xf3383605f2bf82c0, 0xf2b38e84f2b21c6f, 0xf20fa13ff1eb771d, 0xf1077154f0fe8078, 0xf0c0c3bfef733a84, 0xef4a079cef3afd8f, 0xef338f17eeeb5493, 0xeeddf17eee6a0b32, 0xee3c5599ed7b0ed4, 0xec9af4deec6b4337, 0xebdf1332ebddedc3, 0xeb710383ead410a8, 0xeab94a0aea346817, 0xe9f0abe3e9edba82, 0xe9d60df7e976c8bb, 0xe8d610aae869980e, 0xe86085dae7dfbad0, 0xe6a80597e65f6855, 0xe5c4ca43e5b6b5ca, 0xe56a5b10e4bb5825, 0xe49dfa46e48d067d, 0xe3c622b6e3afc9e6, 0xe363045ce21881f6, 0xe20c8283e1968ed1, 0xe150fe53e106bb7e], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff9f6b6e, 0xff1d336afee363e2, 0xfee0cb96feab0924, 0xfdeda71cfdc8d04e, 0xfd5a8c14fcdc235d, 0xfc42d684fc33fb7e, 0xfbae946dfb5d8f19, 0xfb58c44dfb31761b, 0xfa7a4397fa11158b]]
set_option maxRecDepth 100000 in
def HTl6 : List ℕ := [fw [0x4c4b41d04bc11a0, 0x4ae0d980494c26d, 0x46f484b046f22a9, 0x464d87b0457c311, 0x44855b2043f36d6, 0x4377cda03f8edab, 0x3deee4403d15b4b, 0x3d0fe2603c59976, 0x3af2c9f03a7e6e1, 0x397304d0362976e, 0x3545e2b035088a1, 0x33907ed032c78aa, 0x3290f2f031c4999, 0x3082a7f03001861, 0x2d6e67602c2b87d, 0x2b54a7002982300, 0x281639a02665b24, 0x246953202395dac, 0x220462b020b64bb, 0x20a5e2e0201c55b, 0x1fb207101f400fb, 0x1da98a201d7a7ea, 0x1a4fa1a0199c8d7, 0x17c7e7d0152a7f0, 0x111ae1c01005543, 0xfb6fef00e5c5c8, 0xae16e9009b1169, 0x949ba600930c26, 0x8a325d00801438, 0x7e309e005e0b09, 0x4e26ad003f93e8, 0x819b600026888], fw [0xa18eb3709fad71f, 0x9e11fa409dcf00b, 0x9c575ea09bb670b, 0x9ba40090995c1ba, 0x96b2c3d09350d79, 0x919312909081dc6, 0x9054e0008e1b697, 0x8d449a408cfe0ef, 0x8c413fd0895ebd8, 0x88b6d1c08863546, 0x88188b10874077a, 0x840c9c20806962f, 0x7e816c907a6ce37, 0x798f7590793be2c, 0x787b8da07811764, 0x75dc1ef07546cbc, 0x71a4ed406f4d02e, 0x6eaeb4606e81fb0, 0x6d571c506ac22df, 0x695d28706840c76, 0x680f8fd067d2e5a, 0x67d1f450659a6a1, 0x6329c9b06040fa9, 0x60320a605d1ebd7, 0x5b66d2405ac6b81, 0x594f232057fc146, 0x576fd8c057237ee, 0x561b849052659fb, 0x51870d5050167d5, 0x4ede80204e7a4de, 0x4e74a0c04e3efa1, 0x4dbfd8b04c5a0c9], fw [0xe52dabd0e3eeef2, 0xe3e973c0e2fd6ff, 0xe2e31ce0e0e1dd7, 0xe0cca240df7b100, 0xdf4cb1e0df0faa3, 0xddfb4ae0dc06581, 0xd9ce28c0d94f904, 0xd8c10690d8a4e23, 0xd834eef0d818c4e, 0xd64cdfa0d199c60, 0xcff81b60cff0260, 0xcf47a310cf17a36, 0xced06bd0ce0a761, 0xcb4fd080ca6ffe2, 0xc9c2e380c8c14ab, 0xc778e210c5720e6, 0xc4d38c90c36fa9c, 0xc1d76800c0ec910, 0xbd026530bc06976, 0xbbf23e10bbb9ee5, 0xbba7a2d0baf06c8, 0xba167540b8c52fd, 0xb7f7ff10b59084a, 0xb57f3630b43a463, 0xb2acc4e0b26d676, 0xb23f8810b1eb809, 0xb0e63800b0a8617, 0xb01a2440ae5afca, 0xaaf77ac0aa68f6a, 0xa7bb1330a5f1aa5, 0xa5520650a3e6083, 0xa33c1640a1972ed], fw [0x12f07fbd12b5a596, 0x12adceff1299068f, 0x128bca27128a91e1, 0x12868bfd126ab5c3, 0x125ab942124f1a90, 0x122ccde41216fd62, 0x120b268111fd39d8, 0x11f92dd811ef894e, 0x11e7ad8c11d99232, 0x11cabc5611b8b907, 0x1188b91c11757606, 0x1173ed941164102d, 0x1154c9a6114eba70, 0x11473e63113bd7ad, 0x112cd8311119a71c, 0x10dfba4510de56e8, 0x10da3a1810cde05c, 0x10c032c41069318c, 0x105c22e3102972af, 0x1009189a100691a0, 0xff3c3a30fed44e4, 0xfd8573d0fd434ac, 0xfc845a70fc61e24, 0xfc4b02e0fb2b997, 0xfadac280fa752e1, 0xfa2ea2c0f83e05f, 0xf6ede5c0f6750fd, 0xf0230670f0198f3, 0xef3e4510ecfb1ec, 0xec96bba0ec90ddc, 0xe8e8fbd0e79d774, 0xe6c50410e634d67], fw [0x17b18c40178e4a93, 0x178317a5177dbb93, 0x17649d22174786c1, 0x17373ff5171a4700, 0x1719d95216f285b1, 0x169fa547168cfcf4, 0x167e5ed3167a5c1e, 0x1677ec8c1659328b, 0x164dcbd51643fc45, 0x163c35b9163a5a3a, 0x15c8045215c791fc, 0x15c6ed8e15bd6575, 0x15b313d515a8a95b, 0x15a2bb291571715f, 0x156198fa15555931, 0x154d83ff154ce5a6, 0x1541b7dd15386881, 0x153658b61533685e, 0x15187ab81513f400, 0x1507f85a150271f4, 0x15013b0b14d60a2e, 0x14cdeeed14c4adbf, 0x1489ed87147369ee, 0x145f19a614435b80, 0x143b71f81430c717, 0x13fab42913e1a393, 0x13df31c213d57d64, 0x13b3b09e13b29c5a, 0x13ac1ecc13937fb1, 0x13823ec5137d91da, 0x132dd39613219ed1, 0x131e071513186550], fw [0x1b97b6fc1b89b825, 0x1b755c921b5cf6c4, 0x1b1664bd1b1365d8, 0x1b0e7b351b03d054, 0x1ae816b61ae32f63, 0x1acc5db41ac5d77e, 0x1ab529121aaa6909, 0x1a78e9761a6688ee, 0x1a4d1e721a49dc52, 0x1a3bc4e31a20109e, 0x1a1b9d4c19f35759, 0x19f1105219ebcd66, 0x19eb6e8d19e6f389, 0x19cb9e3619acf59c, 0x199fced119961524, 0x1991981f19884b41, 0x1980d83c1966e668, 0x1949a8841947fd33, 0x19333bad19323452, 0x191b3f5b19187167, 0x190d1a2619005bbd, 0x18f9a67e18d86d39, 0x18cc371518c2928b, 0x18a058a7189dc593, 0x188d8521186a56fe, 0x185e012f1852adc0, 0x183d4f7f18397f04, 0x1837196a182f3210, 0x1827d2e3181c320e, 0x180ee0ea1805cea7, 0x17f5336417dd7d65, 0x17d3512517c24592], fw [0x1f7ee62d1f7a4d80, 0x1f3ea11f1f33fe15, 0x1f32ae2a1f132195, 0x1f023b4d1eef3b4b, 0x1edfa7951edd925e, 0x1ed282a31ed271e8, 0x1ecdc4b21ecc4a43, 0x1ec83ca11ebcc145, 0x1ea65a621e88507f, 0x1e83f6591e64fe48, 0x1e53effd1e41c8fc, 0x1e34c3871e1e9fe9, 0x1e17a3141e0c882c, 0x1dd0e6bb1dc0bff4, 0x1d7ddc591d6d8f52, 0x1d67cce71d67a024, 0x1d61d5291d5fe60e, 0x1d5e52061d3dfdd7, 0x1d3bb4171d2c3bc8, 0x1d20d5121d17cd5b, 0x1d1280fa1d1092b8, 0x1cd26fa51cb98561, 0x1c95b8341c86f3a2, 0x1c8295e01c7bb298, 0x1c6de1091c6bab02, 0x1c6b1ed61c509d74, 0x1c49341d1c435d4e, 0x1c42edeb1c42900d, 0x1c3074ca1c031e82, 0x1bdeb0611bdc5d07, 0x1bc4fb621bc3c52a, 0x1bb31c851ba4bb62], fw [0x23a578e22378da2c, 0x237509b1234c3595, 0x234a5d7e23286868, 0x231c656f231c3d5a, 0x231908122316668b, 0x231223f622c7b0be, 0x22a9977622a68590, 0x22940e8d2283116e, 0x227f9dcb2277c49f, 0x2260b390224e5308, 0x2240cacd223e2ff0, 0x223596c222336ccb, 0x221bd586221b9560, 0x2202e06b21ef7bd3, 0x21ac661521a023aa, 0x219919f12188c9c7, 0x215fa27c215f00e7, 0x21559fea2146ba59, 0x2116d421210ca493, 0x210aa18321038eff, 0x20f9b7e520cee545, 0x20c2164020ac88cb, 0x20a80c0f20a55be8, 0x209ffbab209e967b, 0x209752c320912a3f, 0x20897a3520381113, 0x202f0085202ed4a5, 0x200f71ef200b01c6, 0x1fed02d71fd8ad46, 0x1fbde2ac1fa67652, 0x1f9f1ef21f9ddd92, 0x1f973c6b1f8a3c3e], fw [0x27ddaac027dbb70b, 0x27b0514827951f7d, 0x275d5a982758fa75, 0x2741e6542737a333, 0x271e192b270b1a50, 0x270209c226e06899, 0x26cf780326cc8c51, 0x26b0e73f26aea468, 0x26abb68326aa86df, 0x2693584f2655473d, 0x2651ef6a263205b3, 0x26204641261905cd, 0x260f203426070752, 0x25e8dc5925e7a9c8, 0x25bb2d9225b25ac8, 0x25b09b9b25a57b25, 0x259abf98255f0779, 0x255bea8f2556ff96, 0x2551ac9025380785, 0x2526f93a25264dbd, 0x250a9f302507ccc4, 0x250420c924f73dc4, 0x24de1f5324a63d4a, 0x2493c931248aeda2, 0x245f5925243994b3, 0x2436abf7243481eb, 0x242fba1f2424554d, 0x24234f0e24213b30, 0x240e45db24065f02, 0x23f3de4f23e58a37, 0x23e476cb23e22d0b, 0x23d2f05223ba21d3], fw [0x2ca3a03b2c85fb60, 0x2c83d6c52c58d3bc, 0x2c569be02c24d878, 0x2c22f2932be396bc, 0x2bde80792bdd7d2f, 0x2ba4c3b52b5c0d76, 0x2b4ffab22b4afc9c, 0x2b3136292b13637a, 0x2b0bb2b02b05d219, 0x2af75e8a2ae14f18, 0x2ad9683f2ad63313, 0x2acfb5a62ac5c6eb, 0x2abb85762ab78008, 0x2ab536482ab0ddee, 0x2aa79ee82aa71df1, 0x2a79c6632a67c3ae, 0x2a35b9052a2bd5fd, 0x2a2168e72a0dfc95, 0x29e52d3329bf8106, 0x29af0ecf29a9671c, 0x2984cef1297ca0b3, 0x297b14052952cdee, 0x294abfae2949c415, 0x292616bf2911392d, 0x28eedec328e781c6, 0x28dc0fb628ce5cf5, 0x28c51aea28ad82a9, 0x28a17915289fdf0c, 0x289420c2287cc369, 0x287ae3e8286a60e1, 0x2869e4d12801c5d9, 0x27f2b6e227e5ac52], fw [0x30b7d90930928a43, 0x307a24db30766270, 0x30763c553062bf25, 0x304d4258303b2eff, 0x30218cf9301dd573, 0x2ffd43bf2ff91ffc, 0x2fe38d6b2fd07a93, 0x2fcee6792fcacd44, 0x2fbbbd702faf18f3, 0x2fa9745d2f8f8395, 0x2f808be62f751f60, 0x2f5b27652f4ca52a, 0x2f41f8352f304e72, 0x2f15e0b02f105dc5, 0x2ef016952eeb6a39, 0x2eb692cb2e87c042, 0x2e8423b42e7b0b61, 0x2e73e2bf2e68893e, 0x2e56ca3c2e4b60a9, 0x2e365dcb2e1b74b3, 0x2e14ef912e0aac70, 0x2e072e1e2e016026, 0x2dfb3a222de2103d, 0x2de0a2bb2dc5f815, 0x2dc4921f2dbb2878, 0x2da278622d89ddb5, 0x2d7eab352d79d12f, 0x2d7687e02d576033, 0x2d5650682d5182a0, 0x2d3eb1692d187079, 0x2d0dc6302cd9e28b, 0x2cae20312ca500d1], fw [0x34592d8e344844e9, 0x3436a9e5342a6970, 0x3411fccf33ffc602, 0x33f7933033e90d56, 0x33e0cf6d33dd03c2, 0x33d0891d33ce8fbc, 0x33b0960233afeb8a, 0x339c05b13399c872, 0x33892e8d337779ba, 0x33612bf93358d666, 0x3345a30e333c6e14, 0x333a8efe332bdcf9, 0x33147de633131ec4, 0x32ebdbf532d3442b, 0x32d2e5af32d0cc56, 0x32b189b63287b6f1, 0x3282c970326c736e, 0x326a866432600467, 0x32417cd2323d946f, 0x323b3b433226e2bf, 0x320b02b03202df68, 0x31d8db5631d5b44e, 0x31c428da31c3f35f, 0x31b64d0231b35244, 0x31a93c5031669d8c, 0x3161fe6a315756e2, 0x314e17dc313b7913, 0x313acceb3139caf8, 0x31357006311fe93f, 0x30f890aa30f47224, 0x30e2d44a30e105d2, 0x30bc104230b94089], fw [0x3843466d383ac2a2, 0x383507a738349516, 0x382a601f38215b66, 0x38212119380d1680, 0x37f9bc4137cc882e, 0x37c2559037b06952, 0x37a06a2e379aeb18, 0x379a0701377ac064, 0x377816a6373d4e1c, 0x372942f1370c09d7, 0x36fd366536fca965, 0x36f4963636f1df43, 0x36f192b736f17590, 0x36b75f2436aa4661, 0x36a5076936a3bcb3, 0x3690d340367996d3, 0x366b76f43647df26, 0x363d8b1e362d9d78, 0x362c1b1d362704da, 0x3620d434361a83e9, 0x35f9ca9d35f1c435, 0x35ed821735e36702, 0x35d8893e35d27bba, 0x35cb34b135a1b32d, 0x3597b792357b480a, 0x3578b6c93568547f, 0x35572cf13529d379, 0x34f9d36d34eff30c, 0x34efe15e34d46963, 0x34bb688534979b5c, 0x34864a5b3480a34b, 0x3479dd7e3461a16c], fw [0x3ca228393c9e3dee, 0x3c9e37ee3c95a85d, 0x3c6f67203c6ac0cf, 0x3c509b5f3c3e874b, 0x3c2fb92a3beb016b, 0x3ba04c613b9cbfdd, 0x3b9111613b8e8786, 0x3b8e71c23b824f59, 0x3b69f1bd3b621606, 0x3b3d1fac3b34aaa9, 0x3b3353013b28a9b7, 0x3b236e9d3b1e98da, 0x3b09b3223af7481d, 0x3abc16933ab716a3, 0x3ab278893aaa8e4d, 0x3aa036c83a882fd7, 0x3a6345993a562299, 0x3a3e3dd83a355fd2, 0x3a275a8d3a18fef4, 0x3a12581239ec1c02, 0x39db73c639c179bd, 0x39b91b9439b10015, 0x39a5eeec39a4ca53, 0x39a3d593399254e9, 0x39851c963983c7d1, 0x3956ff60393e6c9b, 0x39389af6391ba9c1, 0x390df1b33907bf39, 0x390449ed390361fd, 0x39017f4c38e962bb, 0x38d044a33871eec9, 0x386dcb13384937d7], fw [0x412d8bba4109be8d, 0x40fa1e0e40d25897, 0x40c1c0cd40c0bf30, 0x40bf253f40af9031, 0x40a61db1407c97f4, 0x40655e2640518b74, 0x405033bc403a4896, 0x40317ea740210d9f, 0x401669574014d922, 0x3fe408953fa46da4, 0x3f8dc5603f8ce4f6, 0x3f83bc713f80e1f3, 0x3f7c61993f634b71, 0x3f5c9bea3f4d316d, 0x3f4257ce3f3865bf, 0x3f331ddd3f2aeac0, 0x3f0a9b6e3ee124dc, 0x3ee01fbd3edb0e0a, 0x3ecd1c673eb445d8, 0x3ea668b83e882686, 0x3e73736b3e6df455, 0x3e5a81303e372f7e, 0x3e30f6bc3dfc5112, 0x3de9de5d3d96e1d1, 0x3d9443693d76c5f0, 0x3d5c58743d4ca010, 0x3d425bb93d374c34, 0x3d3631133d32c767, 0x3d1532763d149ea6, 0x3d00a6b53cfa7133, 0x3cfa0e173ced38d3, 0x3ce6a6503cb30ac5], fw [0x44fafcea44eff0aa, 0x44eafc7e44d08e71, 0x44b81bb544aefd87, 0x44a78eb144a2ca06, 0x449408ec44921cf9, 0x447425a34469eb0e, 0x44585c2144497c60, 0x443906bb4414aff5, 0x440a557143fd9cc4, 0x43f3190443f1903b, 0x43e906d243e4706c, 0x43df66a443d9405b, 0x4386392343659305, 0x43567e9d434e37ea, 0x434bfdeb4348a12d, 0x43389c154337bdeb, 0x433624174327b49c, 0x4326877042dadf7a, 0x42d591ae42bac876, 0x429f7aa4429e7c48, 0x4283d9974273559e, 0x42704f03423b993e, 0x42384df9421fd10f, 0x421f92524219b999, 0x42150c8f41fa257c, 0x41f677da41d2afbf, 0x41cf22ab41c8e18c, 0x41c6037341b9d0d0, 0x41b283a841b02c16, 0x418e06ae416f1019, 0x41628f87415a92b6, 0x41566b0b414a2e40], fw [0x484b47c2483598c4, 0x483262be482df941, 0x4824f216480bc5ff, 0x480bab1f4806d87e, 0x480171c2480094f7, 0x47ee957247e11091, 0x47dcc7ca47bf06ce, 0x47aaf1cd479c28df, 0x479255c7478a83b4, 0x477c4f994777f04b, 0x475f4a7c475d2307, 0x47583d4347560925, 0x474a401c4728f402, 0x4725d07e471236c1, 0x47071ba346e7e25f, 0x46e348b146d7f79b, 0x46bdda0646b97f14, 0x46b6c86f46a94d29, 0x46a7e7364697bfbf, 0x467dcc1e4669871f, 0x4668ac75465fb817, 0x464ae698462e6fd5, 0x462a7aa845f46b3a, 0x45e8d0c245d995c2, 0x45d0928a45cc1c2c, 0x45c1845945b11462, 0x45ae174745ab05fd, 0x458b80ee45756462, 0x456ac44245679c79, 0x455ce8d9455489a1, 0x4554807d454276c8, 0x453be6ed451d6578], fw [0x4c841d9f4c814573, 0x4c80d25a4c79c508, 0x4c77c94f4c691667, 0x4c517ef14c12dc75, 0x4bf988dc4beff4be, 0x4bdbe0e34bae8548, 0x4ba5b6664ba52606, 0x4b96699e4b92b2a1, 0x4b9175724b75d343, 0x4b6f80ce4b69a495, 0x4b2b4e724b25f5b1, 0x4af81ce44ac62241, 0x4aac49984aa90925, 0x4aa597064a7de27b, 0x4a73f06c4a4b0fbe, 0x4a42dad64a2c8cf6, 0x4a1baa6a49ecf205, 0x49ec324d49ea2767, 0x49d298e949bd5243, 0x499cce2949960bdd, 0x4995b5ce4994a5bc, 0x496f7edf4967bad4, 0x495f136c494a0891, 0x49321a9a492f95ac, 0x49226db54907e12e, 0x48cdf90f48b10bcb, 0x48a22be848a07fd9, 0x488c6e664888e99f, 0x4886470b4883c6d2, 0x48833553487c672b, 0x487c329a4879c681, 0x48699c984865bd09], fw [0x504ecbd0503cb58d, 0x5036879750207a11, 0x50202dc54ffb97af, 0x4fd8938e4fce94b2, 0x4fce455b4fbfd08d, 0x4fa207d34f9b09b4, 0x4f9953404f841508, 0x4f75c9f24f68bf43, 0x4f5950484f526c7b, 0x4f4f45c84f46d70c, 0x4f3380df4f2f6293, 0x4f1c23074f041532, 0x4f00a0164efd173a, 0x4ef781e84ef74562, 0x4edfef004edaa15a, 0x4ecb5ea14ec09bdd, 0x4e9b268e4e8f04d7, 0x4e8690d24e818b1c, 0x4e73e71b4e65bd33, 0x4e655f044e4eb433, 0x4e3a41614e326314, 0x4e2912624e1ccd35, 0x4dfba9764df8d9bb, 0x4ddf333b4dab00d8, 0x4da910224d9f350d, 0x4d8e5b534d554446, 0x4d50973c4d2ce417, 0x4d2138c64d1defd5, 0x4d178c804cf89d77, 0x4ce700a94cc1ddf9, 0x4cbbd9ff4cac479e, 0x4c9ae42e4c948d96], fw [0x54939a435489ddfc, 0x5461649054461a21, 0x543af7e35432abc8, 0x54254acf5412550b, 0x53fd8a0c53fac0f0, 0x53f741ad53f6840a, 0x53c7b48453bbcf9b, 0x53ba343f53b7444f, 0x53a797cd539f166b, 0x5395be8d536ded6b, 0x53595d88534cce45, 0x533c1fa4533b068a, 0x5334bd415324882e, 0x5318527752e54ae0, 0x52dbb45552d4f2c7, 0x52b5a85e52ae416a, 0x529b66eb5298adb4, 0x528259d752782f43, 0x526972db52647eaf, 0x525ab3b15239f6aa, 0x52357e70520c8466, 0x51e3ac3451e2befa, 0x51bc430251aa3f02, 0x51a99a13517f9706, 0x5176f50051640207, 0x5158e8d5514f8219, 0x513f0e7951245b6f, 0x511899d45115206f, 0x50d5019650ce6c84, 0x50b39461509c792b, 0x50936af9507e60a4, 0x5072aaa9505a83ec], fw [0x57bfa84c57bc5d07, 0x57aaed5c57a80ad3, 0x579df6b657756878, 0x5774e57857667436, 0x5755fb455724d998, 0x57184926570b40e1, 0x5705d65a57019796, 0x56f3370256ce3d4e, 0x56cd4b3c56c0cb54, 0x56b6282256b19ac8, 0x56ab9ccb56a14e98, 0x56664981565b71ab, 0x564cf3fa56489395, 0x56420d3d563d786b, 0x562a8dfc562575b8, 0x5624654456026bd0, 0x55f7b4ab55da2592, 0x55d9f9d355afeed3, 0x559e8b8e559dbe56, 0x558667f455795391, 0x556a55c1556817a3, 0x55620e14555c04f4, 0x5557da975541b1e2, 0x5540a1455538c670, 0x552fdc3c55287cb2, 0x5521bd70550f88e5, 0x5504453c54f8dcf0, 0x54efc86054e96a1f, 0x54e1531154d74df9, 0x54d1407b54c2f9d2, 0x54c2b77754bbf20a, 0x54b475b0549ef9c0], fw [0x5c3995375c2138ca, 0x5bf21e745bdf3f64, 0x5bde25245bdbf480, 0x5bcef5a65bc83664, 0x5bc81b675baabe30, 0x5b8d34f45b877eed, 0x5b817d895b63f9fe, 0x5b58bea75b38710b, 0x5b2f5d195b21f7df, 0x5b1c85875b060565, 0x5afac1505ae4fd8c, 0x5ace33fd5aca4aea, 0x5ac840b75ac6e505, 0x5a99a1bd5a9272cb, 0x5a85afdd5a721fa8, 0x5a70d9b05a6f0b8c, 0x5a3c2ac35a3c0782, 0x5a3676595a330c95, 0x5a16aa345a162c07, 0x5a0e0fc75a08d442, 0x59ffd67c59f34739, 0x59bd15c95966a0fa, 0x5958e3e559556314, 0x592873615922d1f6, 0x592024b959198c52, 0x58e326c658d12cbd, 0x58c4c3fe58a2804b, 0x589747c25891f617, 0x58869d1b58597a82, 0x58228b5657fbdd49, 0x57f8195557f764ac, 0x57f2299157e7b96e], fw [0x60c32fd060ac4117, 0x6083f7256083961b, 0x607c2bf2606db04a, 0x6049c84a6043d4c8, 0x6022a9f3601e7165, 0x6014e35b5ffd4bcc, 0x5ffbdc085fceec55, 0x5fc7fd8e5fa88526, 0x5fa435fa5fa05ef8, 0x5f9b286a5f6e3675, 0x5f4a36c65f416151, 0x5f2a04f85f231c44, 0x5f12729d5ef75a48, 0x5ee3227a5edf38ae, 0x5eb956ef5e837c44, 0x5e47eeb55e446aa7, 0x5e4393305e248ee7, 0x5e1622b65e107d74, 0x5df7e2d55df7d982, 0x5de9cc175de11c8d, 0x5dcd47ac5dc7b2c4, 0x5db1b9d55daed6c7, 0x5da1e1e95d99fc42, 0x5d9152405d84a405, 0x5d5ca1165d47c78c, 0x5d3952be5d32730f, 0x5cfd97395cdd73ed, 0x5cd4eaee5ccade38, 0x5cad03105c9a1ef8, 0x5c88a7115c7bc925, 0x5c70c7935c6d8e64, 0x5c59ab1d5c597131], fw [0x6451c53f64485add, 0x642faa536427b6f1, 0x641ad0c963e4aefc, 0x63caa10a639de775, 0x636d936e634dd667, 0x634618ab632aa9ef, 0x6323441b63140758, 0x62fdc92b62eb04ac, 0x62da961b62cc1f0c, 0x62ca03ab62c1e425, 0x62c13d0e62b92edd, 0x62b248a162b0f325, 0x62a1fee3629b7f5b, 0x629b3fa16296f4e2, 0x6292f880628d9cac, 0x62826d74627dc76d, 0x6267ee7b62578d08, 0x6252adff62457763, 0x624461aa621ef8a0, 0x620a72f26209dc84, 0x62080327620535e7, 0x61f2925c61eda505, 0x61d90ea261d75f03, 0x61c870d361b49ace, 0x61aa2dc96194a344, 0x6188f282617d97ea, 0x6170063b616d5df9, 0x615feff161362ef1, 0x612d94f261158480, 0x6112ef8060feac83, 0x60feaa3460d2dfb9, 0x60c8e22c60c65076], fw [0x691404a069082f38, 0x68dd7c2f68dd6c96, 0x68caadc368c0ae42, 0x68ae7c1b689b7a10, 0x6893de76687f8796, 0x68406736683c87a9, 0x680da828680668e5, 0x67e88dbd67cdf191, 0x67c744ef67a52577, 0x6781eb0d6781d71f, 0x677d48fc677af770, 0x676144776753fa91, 0x6740b987672da921, 0x672058626703a614, 0x66f0413e66d12b72, 0x66cee54566a1f592, 0x669c54276681cb7e, 0x667bf55d667b8e63, 0x664c6997664aaeee, 0x662280ff66208839, 0x6617fb6d66059e18, 0x66026fb265e3d6ae, 0x65d7561365b58fc2, 0x65b2aa3c6580f56c, 0x655162ad6538d053, 0x65362972652d881e, 0x651aef3065095dfc, 0x64ff74b364ec480b, 0x64daf72c64cc7356, 0x6484c3126481f77c, 0x6481e0046471f108, 0x646706986463fe0e], fw [0x6d7fec576d54d4bb, 0x6d44aac46d28b2dc, 0x6d1dfbbd6d1db82b, 0x6cec08fb6ce403bc, 0x6cdf076a6cce5024, 0x6cc64bce6cc422fa, 0x6cb0bb2b6ca8e8a6, 0x6c8febfb6c7c44c5, 0x6c6909f86c617250, 0x6c424f6c6c3a3730, 0x6c132f8b6bee17e0, 0x6bdf80b96bdf4947, 0x6bdc261c6bd25036, 0x6bcaa6416bb7fbb9, 0x6bb26d6d6ba8e6bf, 0x6b5e34a06b494ad5, 0x6b472e956b3a2dfb, 0x6b35b0be6b2425ef, 0x6b240f896b1b641a, 0x6b0a77026adbe9a5, 0x6ada4f2d6ad6b317, 0x6acabea46aab0ed0, 0x6a8f257b6a7a85d7, 0x6a4460696a2a1de5, 0x6a13acf469e8e60f, 0x69e7109569d0d268, 0x69cd2ef069cc255e, 0x69bf06f169b5768f, 0x69857fcc697926f2, 0x696ba0a56969fe1f, 0x695576b1693b94f6, 0x69249f99691ba733], fw [0x7217537b720cb61f, 0x71ffd83371fb858f, 0x71dd803f71d86d91, 0x71cb477071ca9ee3, 0x71c5cd5d71b49cfa, 0x719a22f271922a40, 0x7181e93871713798, 0x71619479714c852c, 0x71326b2f7123e49a, 0x711b3615711769a6, 0x710f0f8270f8fe69, 0x70ca4fdf70bc9036, 0x70bc801970ba25e8, 0x7094edf8708e5a1f, 0x708b193e70304655, 0x701c29c9701681d9, 0x7012e7ac70107713, 0x6ffa0a3c6fe20dea, 0x6fdc141a6fc6a5b0, 0x6fc2c9856f9fee76, 0x6f9f3bc86f83e58a, 0x6f8185586f672736, 0x6f62df896f5290d3, 0x6f329f1d6f0f90e6, 0x6efcd8db6ed97222, 0x6ed2d8e96ebe7663, 0x6e8e67726e782eb4, 0x6e7445986e268f59, 0x6e0c7de06de56095, 0x6dd677236dc34a7b, 0x6dbefda06dafdb4a, 0x6daafad86da2206f], fw [0x77264f6377108eff, 0x76f07e0f76e38050, 0x76daf48a76cdb57b, 0x76cd137976b51727, 0x76a942657682b942, 0x767fa76b767a0670, 0x76724505766e161a, 0x76634e7d765a1836, 0x7656eec7764a0e3e, 0x763a307376369c41, 0x76159c5175f3e50c, 0x75eefed975ec858c, 0x75b609da757feb16, 0x756f52ef754e1ce4, 0x75474ed5751f3778, 0x74f0406074c30a38, 0x74b797a674a72b52, 0x74830fbd74805798, 0x7471c36e74546f63, 0x745173cc7415b351, 0x73b210a773a8e231, 0x73992fc773955f4c, 0x73900a5b737bf1e3, 0x7378539c73416dc9, 0x73220eaf7320e038, 0x731728e572fe3165, 0x72fd88ce72e0b024, 0x72de294172d722f9, 0x72bd61cc72b86966, 0x72b6821d72b25284, 0x72a36709728ff48a, 0x727beffc72224cad], fw [0x7c37f8947c337796, 0x7c27b56b7c2768cb, 0x7c16d5047c11a772, 0x7c05da8c7c03ec57, 0x7bedc7c97be811f1, 0x7be5caa47bd078a5, 0x7bbc4f2b7bb6e7b2, 0x7ba1bbd27b91d522, 0x7b8b71ef7b6b5237, 0x7b5ee2c67b5eb09c, 0x7b3a73e67b247d09, 0x7af9bdda7ad2450a, 0x7a991f527a977dee, 0x7a937c097a88ec67, 0x7a7ba8c97a7ae1d1, 0x7a64ae2a7a3bd840, 0x7a2e52307a24987b, 0x7a2486e97a0e6396, 0x79f517ec79dfd6a1, 0x79b3b961798b1606, 0x797544b3794ad7be, 0x7949dffd792225a9, 0x78b2d90c78ab76ce, 0x78a1fe83789da820, 0x786e1b38786d2c2f, 0x785b9d94784440d5, 0x782d8692781f8e69, 0x7806c9d17801d67b, 0x77cb76a8779d591c, 0x7790aa80778d2f25, 0x776511d0775d7169, 0x7757ee97772ad2aa], fw [0x810a4de181015b6d, 0x80f1c6c680daef35, 0x80d63d9c80cb2087, 0x80c711de80c36d6c, 0x80b2dfde808f6419, 0x8077abc4805c7e28, 0x8057ab7280488585, 0x802a37f8801de0fb, 0x801d6890801ce93a, 0x800f61108005d13b, 0x7ffe94e57fb4906e, 0x7f9698487f9574fb, 0x7f93fe557f7507c0, 0x7f63380b7f5e669e, 0x7f513dfe7f1a1a08, 0x7ee46cde7ebc5d60, 0x7eb01ac97eaa39d7, 0x7ea815dd7e9d66cb, 0x7e630f5e7e517c8a, 0x7e4bcc087e25b0a7, 0x7e2220907e1ac66f, 0x7e14a1097e081e1c, 0x7e0265d87dfddbe7, 0x7df2bb1e7db8ee75, 0x7db62eb67daa3350, 0x7d87c4857d77b5ce, 0x7d5c475d7d2ec7b1, 0x7d18bdf97cd878eb, 0x7cca801a7cc8bcda, 0x7cbe05d47caefc15, 0x7c8913177c7aa152, 0x7c52f4537c51bf4f], fw [0x85a038d785836845, 0x8575da7985602328, 0x855fb11c854e8ed1, 0x852f66688527aff5, 0x84ed9f4384ea2757, 0x84d3071e84d170c8, 0x84a8decc84a69ff6, 0x8481f7078456e7f7, 0x8450ac44844abf0b, 0x840542e283fe8b94, 0x83fd595d83ebc736, 0x83e4142583d55768, 0x83d39a6783b6ce40, 0x83ae114b83a9a5e5, 0x837e0dd6832aa8cc, 0x832280eb830e2e4b, 0x82f1467b82ecaf0b, 0x82d8e3c982c8b9d2, 0x82c0d10682aa654b, 0x82925bc2828ec31c, 0x827dcd8e826fad86, 0x8261bd38825dea0a, 0x824764aa82304a3a, 0x822d61b9822b584b, 0x8213fb098211cb2b, 0x820ec19481f13d0e, 0x81e0f52681a036ce, 0x818c957a817226ee, 0x81699f88814deb0e, 0x813ab3c1813a74bb, 0x811e7b46811639dc, 0x8112b1f8810ee17d], fw [0x89b2aa8489a8d4f0, 0x89a0300f899ba671, 0x897d6e88897754fb, 0x8971f5a5896956ce, 0x8956511c893e1611, 0x890462fe88f835bc, 0x88f09a3e88e4d468, 0x88e39c5288d3a578, 0x88d1d13f88bcd467, 0x88b6bdd988ada6bc, 0x8873400b885f9eb7, 0x8854907e8850a27d, 0x8827877188140398, 0x880cfe3a87feb317, 0x87f1848387ea3a6a, 0x87d2833687ccbca2, 0x87a7d46187934e13, 0x87774c12875db2f8, 0x8759988a875958d2, 0x8750ad8e87385764, 0x872b596f872a96a5, 0x8726279886ff8a6d, 0x86d8da7886cdd80c, 0x86beff4986bac900, 0x86b8b1f686aa214d, 0x86a9ca98869e519e, 0x86920585868edf61, 0x8678776c864c70b8, 0x864288fc863bedef, 0x860bda2686083371, 0x85ea403385df43d7, 0x85c56b2785bf8d98], fw [0x8eb9c10b8e7add9e, 0x8e5b2ca28e4a8dce, 0x8e3cbcce8e2c620f, 0x8dfa0b088df22a46, 0x8dde49938dd72bb7, 0x8dcbfdab8d971b8b, 0x8d9259518d7d2a8a, 0x8d622d598d56b2ac, 0x8d0ef72c8d059f8a, 0x8cf2e9ac8cea32d7, 0x8ce985108cdd23a4, 0x8cb0485f8cab8ba2, 0x8c78ce9b8c70f0fa, 0x8c51c4898c45d88e, 0x8c4258e28c2d5173, 0x8c2a3b4c8c21980e, 0x8c13fa478c0838c1, 0x8bfdcae18bd6f5d9, 0x8bc229c88bbd3094, 0x8b96ec758b87c5d8, 0x8b7be8098b697106, 0x8b5500448b4d18ea, 0x8b3921588b23b581, 0x8b179db88b07c291, 0x8b01f7768af137ff, 0x8ac6391b8aa88572, 0x8aa849e28aa3d251, 0x8a9265438a7c7ad4, 0x8a5e1e2e8a5b4d39, 0x8a49a8358a3db06f, 0x8a0d012f8a07f64e, 0x89fd14cf89bcca5f], fw [0x9346dd0b933a3dc4, 0x932bf570932bee27, 0x931e35d8931769ee, 0x9315fd4492fcea76, 0x92f5e74992ba08d1, 0x92b2d6bf92ad36d1, 0x9273773f925a316a, 0x9234f80692344cc1, 0x92202227921f268e, 0x921a388d9208f61a, 0x91fb793891fa89f6, 0x91d802a191c7573c, 0x91c4413c91be16ac, 0x91b1e9a391a7b9ea, 0x9187fb659182e522, 0x917f91f99176db8e, 0x915d9656914efe66, 0x913979989136b2d0, 0x9125cae090f83e2b, 0x90f71cc890f4d1a0, 0x90f2a5ae90dd0c3c, 0x9085b3c1907fbc03, 0x9071d3be90608d8a, 0x905d259f9048278c, 0x9044c8ad901dcdef, 0x900e91cb900cfb75, 0x8fdbca2c8fd76c3b, 0x8fa4da7c8f971332, 0x8f5373788f3dc42b, 0x8f0f25148f0dc01d, 0x8f006a0b8ee482ad, 0x8ed534c58ec95de4], fw [0x974d9e3a973e9e8a, 0x9738441f972c2cb5, 0x971af759970bc044, 0x96fb045896f0d72c, 0x96eb61a796e64b77, 0x96de2fa196dc9097, 0x96d9d4af96d808ad, 0x96b47e5496b2cd6e, 0x968e5cef96854a0a, 0x968008729677dadb, 0x966a1c6f96540dae, 0x964c218c96086ed5, 0x96011c5e95fd05fe, 0x95f9ec6c95b60c00, 0x95ae77b99587f214, 0x957868c09574df3c, 0x953d7ec095389f7c, 0x9514983094f0ce43, 0x94cc1c0f94c57563, 0x94bd974a949f06e8, 0x94947b3e94916e46, 0x9488e758947ce7c1, 0x9469d1fb94673b98, 0x943d947f942c24eb, 0x9425dedc940cf224, 0x94054ec093fc67f5, 0x93cd046793c5f2e9, 0x93c19cda93b78ae6, 0x93ad68a7939eeb28, 0x939ed57d938c2d2a, 0x937154ba9368f6c8, 0x9363121e935f477b], fw [0x9c0d46189bf03e4b, 0x9bc6a8179bbf5fef, 0x9bb656199b99c02b, 0x9b982b399b9628de, 0x9b80af629b7cede7, 0x9b5bf0959b3af432, 0x9b109dbc9b104aef, 0x9b0bdb829b0a9714, 0x9ae38c269ae01bfa, 0x9ad29ddf9abce4ed, 0x9aabf01c9a944607, 0x9a57162c9a3c33f4, 0x9a3c00059a251caa, 0x9a13951099ed55ff, 0x99ea732b99c4aecc, 0x99b66178999c603d, 0x999a6fbd998d120e, 0x99732e179961a45c, 0x994ae3ad9936faff, 0x9926b98b9902456c, 0x98fbedd298ce8275, 0x98923d5998911fe9, 0x986dd030986786ea, 0x9855ee5f982e7459, 0x982c1b9a9829bc3a, 0x98272e19982207a3, 0x98216a9f97e7370c, 0x97d815a497cb4768, 0x97c5aeeb97b45948, 0x97aba871977e6538, 0x976a316a975268c5, 0x97512bad97506dda], fw [0xa0ce0530a0c05f3c, 0xa0af8b6fa097b809, 0xa074faf4a06f697a, 0xa05cda6ca056dd32, 0xa0509159a02c58f0, 0xa028e2b6a00b748e, 0x9fd5e9529fd298de, 0x9f92660c9f5ed05e, 0x9f577a889f48c40d, 0x9f40d96d9f38c6a8, 0x9f0d286d9f017d96, 0x9efc67539ef34fca, 0x9ee02e9b9ed2948e, 0x9ed16bb99ecda70d, 0x9ec2e4909ebb4b56, 0x9eb564019eafca74, 0x9e9ad2289e71c05c, 0x9e5751549e3ff57d, 0x9e29df4e9e248f2d, 0x9e20a7779e000f47, 0x9dff35f29dd7459f, 0x9dc41e499dab967f, 0x9d87247d9d84a895, 0x9d804da39d7599e1, 0x9d70ecd79d554c5d, 0x9d401fa39d0c55ee, 0x9ce8bf569ccf5e05, 0x9cccf5a99cadc59e, 0x9ca19b0e9c9cd570, 0x9c896c029c831c42, 0x9c430e579c2e6b08, 0x9c2e305b9c1b5830], fw [0xa4f19616a4ee697c, 0xa4d74c85a4979732, 0xa48071fda4718cea, 0xa457b1d2a45356e0, 0xa43dd019a42e11b6, 0xa42c4f9fa4299fe2, 0xa41f17b3a41c12d5, 0xa41ace59a41765cb, 0xa3da7623a3d2cb01, 0xa3c8afe9a39c210f, 0xa38e4306a35c753f, 0xa3481402a338a812, 0xa32fe4f6a31e97a6, 0xa3017445a3013998, 0xa2ee616da2e63c67, 0xa2d9a44aa2cc04d6, 0xa2b9034fa2aec9e1, 0xa2ad6a6fa284d44a, 0xa27d9622a2743256, 0xa26e41e5a2592a4a, 0xa254ea2da2445cd9, 0xa243b21ba23ca1d2, 0xa2332eeba22366db, 0xa2136c98a20dfd6f, 0xa1e3542ca1dd54a6, 0xa1b91574a1b69563, 0xa1a94bcaa1a5a71c, 0xa1a532faa191c999, 0xa144b10aa13abefb, 0xa135760aa133de1d, 0xa10ae4b7a0e80fb6, 0xa0e278f9a0d273e1], fw [0xa90fab0fa8f67018, 0xa8e35689a8e34774, 0xa8be6187a88beb45, 0xa884ce84a88317b5, 0xa87dff9aa879d01d, 0xa86a31e2a856446c, 0xa84b3416a842e0f1, 0xa82482c0a817ba47, 0xa81293b0a80dc838, 0xa7f87ddea7eeea68, 0xa7e5e975a7dffde7, 0xa7ddedf4a7dcb2a2, 0xa7dbeefea7d8601d, 0xa7d459d7a7b5f749, 0xa7b58236a7a7f09f, 0xa7a10e6da75b8310, 0xa748a20fa72fe3a9, 0xa72d300aa72bc8f8, 0xa6fd5626a6faea9c, 0xa6ee92e9a6d73b0e, 0xa6d1f063a6c96d78, 0xa6bb2848a6a953e6, 0xa6a8f28fa6a19cc0, 0xa69eb090a67e9fa9, 0xa662f15da659ba4c, 0xa5dbbf9fa5cf7090, 0xa5cd49dda5c7d10d, 0xa5b3c9f9a5a59dcb, 0xa5a474f6a5a0b04a, 0xa58c9458a5886d3e, 0xa57fdeb4a544c999, 0xa519328ba502d008], fw [0xada4f9a0ad950bdd, 0xad7c5d23ad786957, 0xad6e99c7ad5af813, 0xad2dbe9aad218da4, 0xad02970facf5d40d, 0xaccd58abacbe694b, 0xac8c789dac8c367c, 0xac7f3263ac693f84, 0xac2ee632ac2bd88d, 0xac074995abfbe9e9, 0xabfb252cabef4b41, 0xabbfab7fabaa55c2, 0xab9eda66ab980f0a, 0xab06fcfcab011af3, 0xaaf1954baaef1c12, 0xaaea6f08aadc5e1c, 0xaaa6883baa937adb, 0xaa6769cdaa5c805e, 0xaa5b34f6aa536230, 0xaa3681a2aa34bbfa, 0xaa2feb8eaa2aecff, 0xaa24b5d1aa1dcd38, 0xaa1b1d3faa143b39, 0xaa0e54e9aa0cf666, 0xaa02ee33a9f9e65b, 0xa9df2106a9dd6b64, 0xa9d4072da9cf71f6, 0xa9ac3f13a995610d, 0xa95f7c43a95dcbb9, 0xa93b99f4a92bc6c3, 0xa92b4d3ea9299742, 0xa91ac69ca911ad6a], fw [0xb1862ad4b175e252, 0xb1668418b14f28fa, 0xb135da1bb1298a94, 0xb11badd4b107c537, 0xb1035451b102f952, 0xb0f9db24b0f75369, 0xb0f128a4b0dfffa3, 0xb0dcfa96b0dc101c, 0xb0d5f770b0d2b09a, 0xb0c97596b0b22a43, 0xb0ab75beb09c818d, 0xb097fce1b095ff2e, 0xb0955f92b083e458, 0xb0718b58b04f94c7, 0xb0328580affeb92d, 0xaffe567bafe7993a, 0xafc86315afacb11c, 0xaf8e8c10af8631e7, 0xaf61b6ecaf454af4, 0xaf204911af1fd0e6, 0xaf17afe3af12a428, 0xaf037815aef5e1f1, 0xaee959e5aee2dc2a, 0xaec648a5aebe333b, 0xaeaef83bae87d897, 0xae8676dbae832b96, 0xae829f7dae64b026, 0xae613dd5ae44e482, 0xae30d30fae254c10, 0xae171ff7ae152ef7, 0xae0a21b2ade57377, 0xade35274add05f63], fw [0xb5d0f7e4b5be28d7, 0xb5bc6322b5a9f109, 0xb5a312c4b59da5d9, 0xb5913c78b5860b74, 0xb5829482b5598018, 0xb556a7ecb55634d3, 0xb53a447ab4f78d45, 0xb4eb5d76b4e8e5a6, 0xb4d74c03b4c7c573, 0xb4bfc3e1b4b09aa6, 0xb477389eb468151a, 0xb456d94ab44b7294, 0xb42e0150b41522c8, 0xb400b0ebb3ed3371, 0xb3a6501ab3a5f7d6, 0xb373d19fb358afbc, 0xb34cdf5bb34399b6, 0xb334088bb3061689, 0xb3042d8db301ef6f, 0xb2e92073b2ddba07, 0xb2d148c0b2c2547e, 0xb2bf1337b2bcdd58, 0xb294e6eab292b4bc, 0xb2806aedb26b1847, 0xb265eddbb259ebd2, 0xb25363bfb23918b7, 0xb236ee2cb236bc12, 0xb22e6dd6b20d7b10, 0xb208c403b2078632, 0xb1e9e5e5b1d273fb, 0xb1bed08bb1ade010, 0xb19ded85b1912670], fw [0xb99a2f3db98719f2, 0xb9868c4ab977c1b4, 0xb9739ca6b968cd72, 0xb963ce37b9569e9b, 0xb9227cbeb8ea0306, 0xb8e0844db8d3eab8, 0xb8c42190b8b3f404, 0xb849945cb8446679, 0xb8337989b826be80, 0xb81ce2c9b808e358, 0xb7fc93d1b7f563f6, 0xb7ee754bb7d977ab, 0xb7d6028fb7cce461, 0xb7ca5ca6b7c9e548, 0xb7c7c129b7c431e1, 0xb7c35cd5b7bb8160, 0xb7b003d3b7a21c43, 0xb79c80e5b7999929, 0xb7974f69b77a1c2f, 0xb767633ab756ed95, 0xb74d895eb742fa81, 0xb7358032b725ea04, 0xb723fbafb71ec19b, 0xb70def1eb6f2bbb1, 0xb6f1e8ccb6d9921d, 0xb6d10befb6c74654, 0xb6bfdf87b6968343, 0xb680f4bab64559f1, 0xb640ddd4b6350504, 0xb62cd8cfb6174924, 0xb6082fe0b5fe50b5, 0xb5f3524eb5f2da23], fw [0xbd585576bd31a4d4, 0xbd2f5b79bd2af400, 0xbd19eeafbd0a1927, 0xbd080e41bcfae42c, 0xbce7b784bce756c8, 0xbcdb391dbcccb11d, 0xbcc93e41bca2ad41, 0xbca1ed12bc913214, 0xbc87a112bc7cfa46, 0xbc62a507bc573881, 0xbc326a46bbffd654, 0xbbe7006bbbd7903d, 0xbbbe66b3bbbe5c33, 0xbbbd870bbbaa5540, 0xbba1adacbb91b14e, 0xbb8bf491bb83a3e3, 0xbb7e8a3bbb73a8ad, 0xbb734255bb6ccc01, 0xbb2acc9dbb23b7b4, 0xbb1e7bd1bb03edc2, 0xbafc3f40baf708b2, 0xbaecc591bae93f3e, 0xbac2bbdcba9d8a0f, 0xba9d4199ba917a57, 0xba7daf21ba6f563e, 0xba5b5b93ba4c5779, 0xba46dadcba37dcff, 0xba286f7cba256087, 0xba1b8de4ba0fb703, 0xb9f1a9a3b9ea12aa, 0xb9df5c8cb9ddbf54, 0xb9dd85a9b99d6824], fw [0xc13f363ec12e64d0, 0xc10fcab5c10c8291, 0xc0f39c3ac0e68605, 0xc0dcd5b4c0bd1be7, 0xc0a73e35c08e4c89, 0xc085d580c076e52c, 0xc06d387ac0574b6a, 0xc04acaf1c0477e81, 0xc0447086c03bd6af, 0xc0389568c036d774, 0xc00df61abfcdc853, 0xbfbedf9fbfb690ee, 0xbfa43b25bfa3b450, 0xbfa21811bf9263f7, 0xbf86fd41bf651278, 0xbf5ea4dabf3ba1e0, 0xbf39d5cfbf22ca4e, 0xbf176fb6bf084842, 0xbef9c7bdbee1dac7, 0xbebfbcffbebaf477, 0xbeaf5c4cbe8b5571, 0xbe7eedddbe752580, 0xbe4dfa30be4c32cb, 0xbe477a98be46e4f4, 0xbe35b7d2be28755c, 0xbe1603bebe143f93, 0xbdfddf2bbdf8f341, 0xbdf477b0bddbd1b9, 0xbdd68b45bdd65405, 0xbdd3a10bbdd0e35c, 0xbdca74a3bdbe5a79, 0xbd7c8cecbd74a364], fw [0xc53549f2c530cc4a, 0xc52b50f8c51720c8, 0xc50c7940c50c4e2f, 0xc5033a3ac4ed5de8, 0xc4e748d0c4d95735, 0xc4d3fb99c4c780ed, 0xc4b0d4d0c4aa4c10, 0xc4a8f546c4a4581f, 0xc49d7de0c481bd8f, 0xc4482333c446bae6, 0xc43961b8c41ba706, 0xc4095b1bc4064bd9, 0xc3d6af57c3cca684, 0xc3c3ca47c3c19086, 0xc3ba6005c3b4377f, 0xc39c477ec3925aa6, 0xc37d52f9c372ccc2, 0xc35b1256c3091dfb, 0xc304beaac30105bf, 0xc2ec7b8cc2ddb767, 0xc2d742a0c2d6d7b8, 0xc2a64f48c2994530, 0xc2394612c22d0bba, 0xc225032fc221fc0c, 0xc2202dcec20bec9a, 0xc20405c1c1fdd5da, 0xc1eeeecbc1e21d8a, 0xc1dfd3cac1a2b834, 0xc19d81a6c198d659, 0xc168637cc1648394, 0xc15df474c15bff94, 0xc145cfc4c143ba8d], fw [0xc9667a6fc953e500, 0xc94cd9f0c92468e7, 0xc911deb2c90ff165, 0xc90378d8c8f80c6c, 0xc8e12525c8d3d9d2, 0xc8d384aec8c6a6c2, 0xc8a44ecec875c171, 0xc8708ae3c86d2f81, 0xc8661695c85d5bb3, 0xc8573e09c84d6d39, 0xc83fe404c8222c16, 0xc81f0fa6c816c3ca, 0xc80bc92ec7ebcc43, 0xc7bd27c5c7b82481, 0xc7b0f863c79ee2b8, 0xc79e2fb4c793a2c4, 0xc78c8384c7834ea8, 0xc76df4f3c763e320, 0xc758debdc7025b50, 0xc6fa3ad1c6f9f160, 0xc6dd5068c6d9b675, 0xc6be7765c6addc6c, 0xc6a30eddc688080d, 0xc685eeb4c6774462, 0xc6622429c65a067e, 0xc62db642c626e319, 0xc6221918c5ca3eca, 0xc5b085adc5aef16e, 0xc5a040b1c5826589, 0xc581b73bc57c96cf, 0xc55fcfe1c55f8fbf, 0xc53f8d13c53cdf06], fw [0xcd34910ecd21ada5, 0xcd1dbd56cd1da837, 0xcd1b5e77cd0e0484, 0xccf9ec56ccf44cba, 0xccda4982cc9bda9d, 0xcc81ca73cc74ca7e, 0xcc7349eecc5a5ae5, 0xcc55c4f2cc525200, 0xcc4b5562cc306571, 0xcc263027cc1fb62e, 0xcbf79f70cbf0ce40, 0xcbea2801cbe60607, 0xcbe2c8e2cbcb61bf, 0xcbc238decbc06725, 0xcb965ef9cb8e05e4, 0xcb77615ccb6df9e1, 0xcb6893c8cb5506f2, 0xcb500d76cb3566f7, 0xcb2d4ac3cb19c423, 0xcaf9e80fcaf7303e, 0xcaf45b19cae3d9c3, 0xcadd4cafcac7f4d5, 0xcac28aa8cabcf1a0, 0xcaa51d03ca58df11, 0xca4b9559ca43d2ef, 0xca42c072ca2eb931, 0xc9fb47acc9dc2738, 0xc9d468d0c9d40efc, 0xc9b41be7c99daa73, 0xc984305bc981a390, 0xc980570fc97d50ac, 0xc9795885c971427f], fw [0xd1679288d162e775, 0xd1625181d14fd0d3, 0xd115c9afd1126b8d, 0xd0ec6e92d0d53225, 0xd0d08c6ed0ce7315, 0xd09ff7a7d08f3ca6, 0xd07b2cb4d07b17c0, 0xd07a87f0d070d49f, 0xd0573998d05059e9, 0xd03d21d1d026ee3d, 0xd01eea80d01cd6f7, 0xd009ec04cff64de7, 0xcfd71eeccfb991e7, 0xcfa68debcf99afff, 0xcf8a8b4dcf77580b, 0xcf73d559cf719399, 0xcf64f019cf5fa529, 0xcf58e787cf4bbe9b, 0xcf04c279ceed3ca2, 0xcee65cf8cedb0091, 0xcec8a50acec7310a, 0xcea0bd47ce92d635, 0xce924537ce8b2dbe, 0xce8b00a7ce73525f, 0xce5657e5ce44a8a8, 0xce4254b4ce2a743b, 0xce07cebace02ea97, 0xcdfb3e5bcdf602ee, 0xcdb74dd2cdb059a5, 0xcd9b916ccd98f84b, 0xcd5f22e9cd5d86b9, 0xcd4987d1cd477747], fw [0xd592ccefd5920528, 0xd5844509d58078c3, 0xd5654e74d561cd00, 0xd54bb5b9d5396c5a, 0xd517b1e5d51793db, 0xd50d24f5d4bee0eb, 0xd4a16372d498ca9e, 0xd48a55dbd4789044, 0xd4773d92d446bc4a, 0xd43f0385d4216d14, 0xd41c910ed40f647f, 0xd3f6dd40d3f0c693, 0xd3d3b904d3c9fb80, 0xd3c8db70d3c82699, 0xd3955e51d388f513, 0xd35a9a53d351c0c7, 0xd34ba040d341d138, 0xd3373611d332ca35, 0xd3284c38d319c2e2, 0xd3190b08d2f93964, 0xd2ebf60bd2e90f6d, 0xd2dc8a9fd2d8e36a, 0xd2d8a6e5d2d31616, 0xd2c75d5fd2b90f44, 0xd29bc507d2974734, 0xd295a069d2903068, 0xd274ace3d25fb667, 0xd25f482bd24de11d, 0xd241031ed23450a4, 0xd2282797d2154122, 0xd2087ec0d1e6b415, 0xd1927c89d185cdea], fw [0xd98f8861d984959e, 0xd976a6b7d96aa115, 0xd96a5071d96636c0, 0xd95abe65d92f504f, 0xd92549bbd90ff92e, 0xd905a8ced8ed326f, 0xd8dac998d8d44bb2, 0xd8b23a50d8aee928, 0xd8a6ccf4d88d2d09, 0xd870b26fd857ec64, 0xd8498f31d841e018, 0xd838f57dd8345933, 0xd80e94aed7e9c2c1, 0xd7de5f3bd7d96b68, 0xd7c5178ad7bd5520, 0xd7a83b62d7a161a9, 0xd79c6725d79206c2, 0xd78ffba8d78e62b9, 0xd781d3a4d763ea8d, 0xd755133ed74d912d, 0xd72190b4d704874b, 0xd6fdc38bd6db540c, 0xd6d51ab3d6cc2570, 0xd6c95724d6c81715, 0xd6c56374d6a47f81, 0xd687396cd67ee74a, 0xd6180c8dd605ab8c, 0xd603ef96d5d67103, 0xd5d1777dd5d0c03a, 0xd5c08e72d5b96635, 0xd5b0df5ad5ab3b6d, 0xd59bae47d59891d7], fw [0xdd95df9cdd8cfa1f, 0xdd6fdb51dd388cf7, 0xdd159859dd00ad56, 0xdcf9dbc5dcf83e6a, 0xdceefe51dceb15ca, 0xdce8c6b0dcd8b4c9, 0xdc9f78bbdc7e44aa, 0xdc721a24dc670766, 0xdc662e29dc63c4db, 0xdc59b3aadc398e0d, 0xdc27a1ecdc26f1b7, 0xdc1c5301dc0c171b, 0xdc09fdc2dbf5e818, 0xdbda29b9dbbbd6e5, 0xdbb2fef3db98178d, 0xdb8c6276db68a9f3, 0xdb64a881db477825, 0xdb34f2f3db2b8f02, 0xdb235b1bdb1db686, 0xdb12da92db0b2b83, 0xdaf77743daecb5f4, 0xdab0d6a5daaf6006, 0xda9b2fd6da90884e, 0xda8d19f9da874948, 0xda792fb3da707474, 0xda6dceebda5fe470, 0xda58cce9da574bb1, 0xda169181d9eccc1f, 0xd9cf0d13d9ca1826, 0xd9c6344dd9abeca7, 0xd9a9efe7d9a7177c, 0xd99fb258d99df320], fw [0xe2047fd3e1f0bfc3, 0xe1d6e71ae1cfad0f, 0xe19aef45e198deaf, 0xe19112efe1705f71, 0xe16f2f34e16be6d6, 0xe14647ece146207b, 0xe1437db1e1334496, 0xe1178122e0f7c735, 0xe0f78e24e0e34b5e, 0xe0d41c84e0af6ce2, 0xe0aac757e07dacba, 0xe07a20b9e072bb95, 0xe06f3ff5e062919e, 0xe054164ce050068c, 0xe02ee766e02d5110, 0xe01d1fabdfdb785b, 0xdfccc96adfc40775, 0xdfb2c83fdfadd2d5, 0xdf639bbcdf603646, 0xdf4cce7fdf4b8bfc, 0xdf2f7aafdf2b8389, 0xdf2abb65df0bfeba, 0xdf04661ddedad227, 0xded0e8feded07ba1, 0xdec94785de9ca098, 0xde701568de492cfb, 0xde461b28de3b01f6, 0xde27f9b0de21b616, 0xde1979d8de165d84, 0xde127fe1ddf499f1, 0xddd79088ddc8f5aa, 0xddbb3fe5dd986cb1], fw [0xe6ccff75e6aeb28a, 0xe6acf754e6a80597, 0xe69b5c09e6707da0, 0xe65f78bfe6594133, 0xe6567612e5f5fc23, 0xe5f53fffe5e0ab3b, 0xe5d5f3a3e5addb64, 0xe5ad3c50e58ffc86, 0xe558f517e504a477, 0xe4da3276e4da21f5, 0xe4d97dcde4d59e5a, 0xe4b8f8d5e49e884f, 0xe491b1a4e4902258, 0xe4738094e4488d57, 0xe436cdabe4354ada, 0xe4165445e3ec7b7b, 0xe3e220dce3c622b6, 0xe3bf2b18e3bc933a, 0xe3ac82c5e3a6c093, 0xe3a38d76e38db5ec, 0xe38367b9e36c9bcf, 0xe35d3ac3e33a10a3, 0xe3272aa5e3254d6e, 0xe31a9240e3189318, 0xe30ca71de2f9faf4, 0xe2f42002e2e88c4b, 0xe2e484f1e2daa547, 0xe2d922cae2d1580b, 0xe2d053e8e2a070c5, 0xe29fc4c8e29d4001, 0xe282c48be22c6850, 0xe21adf91e21881f6], fw [0xeadebca6eaca9c2b, 0xeab3ded2ea988aed, 0xea8f34b2ea776bc7, 0xea65a40cea52fbb9, 0xea4f25b0ea42eff9, 0xea3fa50cea331c85, 0xea29e0adea1fe9cc, 0xea1ecca7ea18faec, 0xea010c53e9fdb542, 0xe9eb9c55e9dfb05a, 0xe9dc30aee9d8ea27, 0xe9c7293fe9c41318, 0xe9b7040fe99ff011, 0xe994105de98f1c31, 0xe979a54ee95ceab4, 0xe952e0b4e94eb3d0, 0xe94e0a8ee91199be, 0xe8ebb52fe8c15885, 0xe8aa4f85e88c5cc3, 0xe88a524de8838657, 0xe86f50b6e869980e, 0xe867418ce84ec9f4, 0xe837e2e7e82e4a16, 0xe8143f76e80e273a, 0xe800815ae7f7f5fa, 0xe7ef3534e7ec996f, 0xe7d4aee3e7ac640b, 0xe790e9aee75438c9, 0xe750b5f7e72dc619, 0xe725673be700b51f, 0xe6f028e8e6da184d, 0xe6d5605ae6d3ca04], fw [0xefbd050def97f970, 0xef9461c2ef841804, 0xef7d58c2ef74fe62, 0xef612f08ef590be8, 0xef4d28d8ef22022e, 0xef21d331eefab5c5, 0xeeea45ceeecc0b4e, 0xeebfa2aceebb27c3, 0xee9f1309ee94f011, 0xee823d66ee7b27d7, 0xee4b3cf2ee1e77f6, 0xee1165b5ede48e1e, 0xedd63a4dedd0ee13, 0xedcbec1aeda86997, 0xeda6d341ed7ec598, 0xed7b0ed4ed79bddd, 0xed552b7eed47d055, 0xed2d0952ed2c4a70, 0xed1271c7ecfcb240, 0xecdf0c93eca8fce0, 0xec864f1bec772ea4, 0xec6fe8d2ec6363f2, 0xec61a21cec4e85f6, 0xec3e5559ebff6e0b, 0xebd6949aebd5a70e, 0xeb9b755aeb8fdfb5, 0xeb8fdeb5eb8c0212, 0xeb88ca61eb710383, 0xeb6e11d6eb488982, 0xeb2a07d6eb255e72, 0xeb0e44caeb085417, 0xeaf2f37aeae95d82], fw [0xf3d759eff3c8f35a, 0xf3bf1104f3a25dac, 0xf39c3d3ff39b6515, 0xf3840eb3f36aa7a1, 0xf3663722f35da784, 0xf35a8183f33e4c74, 0xf3218f33f312408c, 0xf3115e96f309dce6, 0xf3069202f2ffc0f1, 0xf2f2d3e6f2d27748, 0xf2b86e53f2b21c6f, 0xf28e9780f1ffed45, 0xf1f4e86cf1f2b681, 0xf1ea3d37f1dbf221, 0xf1c5fcb7f1bec0b7, 0xf19cbd2af166dc33, 0xf15818bcf146801a, 0xf138ad49f12c40d1, 0xf12b8c0ff12604f6, 0xf11de4bbf1126876, 0xf0fce9eaf0f667c7, 0xf0d41590f0cb8733, 0xf0c0c3bff0c06eca, 0xf0bb73d4f0b657fd, 0xf0acba2bf0a5ab5f, 0xf09dd07ef094b18b, 0xf0920882f08f3a91, 0xf0800096f04cae8b, 0xf04ada3cf02efb03, 0xf02aa246f02831cc, 0xf01946f9f0112907, 0xeffb8a11eff48382], fw [0xf83f9719f80b861d, 0xf7fd7d3bf7f8b5b8, 0xf7f0edf8f7dddda2, 0xf7ca2b30f7aeee54, 0xf7acd7c5f79eee9f, 0xf74c1e93f7221a39, 0xf71b4037f70c3706, 0xf6fdab83f6f3277f, 0xf6ced37cf6cc4b84, 0xf6c929b6f6c78cbf, 0xf6b2eb89f6ae3e7f, 0xf688c6f8f657d915, 0xf64c1740f6488fa6, 0xf6378fd2f62ddcb3, 0xf62c1525f61c77af, 0xf607a7fcf5e3f471, 0xf5c84c25f5bf9550, 0xf5b2f674f5a2c763, 0xf5a12eb9f58ab05d, 0xf57fa412f57d9331, 0xf57789aef5728c37, 0xf561a0b7f54e3114, 0xf532fda1f527c8f1, 0xf5228057f5018f1a, 0xf4f18133f4d2338e, 0xf4d1a9def4cf9b0a, 0xf4caa6def49ccecd, 0xf49440bbf472650e, 0xf46c4eeef463f040, 0xf45e25b4f42ef018, 0xf42834bbf419e03e, 0xf402fc47f3f73c7d], fw [0xfcf2fa75fcdd47be, 0xfcdab139fcd847d7, 0xfcc4270bfcaf4e05, 0xfc9b5562fc8f8e2c, 0xfc7437f6fc639e79, 0xfc596f68fc354d0d, 0xfc34a9f4fc1c3f84, 0xfbbb8b43fbaf6094, 0xfb871cf9fb70ce1f, 0xfb6c2f5cfb5df615, 0xfb5a47d5fb456e4b, 0xfb205e2efb1f3bb2, 0xfb0699edfb06583f, 0xfb049ea8faee30dd, 0xfaa5639cfa936cd1, 0xfa91f46bfa48bd39, 0xfa2d4c01fa0edc11, 0xf9ffd14cf9dce623, 0xf9ce221cf9cc9c65, 0xf9c80827f9c5dd23, 0xf9c002e4f9ba0112, 0xf9ad0af6f9a864ef, 0xf99e118cf98bd6d6, 0xf97aaeb3f967bfc5, 0xf95bef8ff9460570, 0xf9351074f911f07a, 0xf911c4faf908e4aa, 0xf90776c7f903ac24, 0xf8f548acf8df3850, 0xf8d5371ff8acbf62, 0xf8a46ee0f890b62b, 0xf86c75abf86893ff], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffef7b7affeb4bc4, 0xffc61792ffbc69ea, 0xffb10334ffadefbb, 0xffaa2518ff9f7aed, 0xff946ba5ff772c72, 0xff63bf68ff3f7ee8, 0xff3842e8ff30b6db, 0xff1dc527ff1d336a, 0xff132b3fff123de4, 0xff0df606fed6efc2, 0xfed67ed7fec1b289, 0xfebf9960fe9f2eac, 0xfe456793fe3b43ab, 0xfe358492fe2e5e93, 0xfe12e139fe07178e, 0xfdf982c7fdf29787, 0xfdeda71cfde63281, 0xfdd17776fdc630bc, 0xfdc36538fdc1b92b, 0xfdbd04a2fda62be5, 0xfd92f9c3fd32974d, 0xfd307319fd13b4c5, 0xfd0f99affcff7d78]]
set_option maxRecDepth 100000 in
def HTl7 : List ℕ := [fw [0x10cde05c101fe6f7, 0xff531fc0fe8aefb, 0xfa752e10f584476, 0xf110e060f014ad5, 0xe79d7740e4caefe, 0xe0d8d1a0e0a27b3, 0xdd823770d8d75b4, 0xd3092790cf02237, 0xc5d214f0c50cfce, 0xbaf06c80b8f8b39, 0xb792ed90b6aecc1, 0x995c1ba0915a5be, 0x913b530090413a8, 0x8cbb1cf08b3e63a, 0x8a003c7080e2227, 0x7a8fa5207a6ce37, 0x72d8fd306d571c5, 0x680f8fd067d2e5a, 0x5cc422005bd0227, 0x57dc691057237ee, 0x56ee73505660d64, 0x5332543051870d5, 0x511920504c5a0c9, 0x494c26d03ccf241, 0x394b39f037a1539, 0x32c78aa02f35890, 0x293ea5102121c9b, 0x21034f501f448ea, 0x1e9a00f01d7a7ea, 0x138940000f578ad, 0x9b11690090a582, 0x801438000819b6], fw [0x1f06e6b81f023b4d, 0x1ef273e61edd925e, 0x1ec83ca11ea65a62, 0x1de484d31de060fd, 0x1da928871d2c3bc8, 0x1d20d5121c8da637, 0x1c7bb2981c7a5ec8, 0x1c4e4a601c49341d, 0x1c23a3b11c104b12, 0x1bbd305c1b97b6fc, 0x1b4c02bc1b1664bd, 0x1b0e7b351b03d054, 0x1a8644dc1a6688ee, 0x19f1105219e06f4a, 0x19abe50c19aac868, 0x1980d83c19539fa4, 0x18afad80189dc593, 0x18877e131837196a, 0x17f5336417f4771f, 0x1754f7b91707bb86, 0x16f2f03416f0e7d8, 0x167a5c1e164dcbd5, 0x161b4f3f15a2bb29, 0x156198fa15509a74, 0x150609d91504efad, 0x15013b0b14494284, 0x142f69db142bbde2, 0x131227c712ffeafc, 0x12f07fbd12065596, 0x12014d3211b8b907, 0x11a56c47116e2aac, 0x11443ca1113c3670], fw [0x30b8b0f630928a43, 0x2ff91ffc2faf18f3, 0x2f808be62e8d83a7, 0x2e1976042e14ef91, 0x2e0aac702d60d4f0, 0x2d5ce5dc2ce2a0fa, 0x2c3568e42bde8079, 0x2af75e8a2ae14f18, 0x2ad9683f2abcab6a, 0x2ab780082ab53648, 0x2a85d80c2a4970b9, 0x29e52d3329d901b2, 0x297ca0b32911392d, 0x28eedec328e76668, 0x28e278e727e1ae86, 0x27ddaac02796ad41, 0x27951f7d2783426e, 0x270b1a5026abb683, 0x269f8bf92680b77c, 0x2651ef6a26433ce2, 0x2607075225e3584b, 0x25b09b9b2556ff96, 0x2538078525139aeb, 0x2507ccc424f17124, 0x24ddf07b2493c931, 0x246a0a1f2415f1c5, 0x240227d923f3de4f, 0x23eb634123c2a640, 0x2391300a236f871c, 0x233f2ec5231c3d5a, 0x223e2ff02140fe8f, 0x20e2b6b31f9520b2], fw [0x40b2fab540655e26, 0x4056353c401d01ba, 0x3f002f503ee2a71c, 0x3ee01fbd3e6df455, 0x3e60446e3dc53426, 0x3d88a3793d76c5f0, 0x3d4ca0103cfa0e17, 0x3cd3ca0b3cbe560f, 0x3c9e3dee3c79c03b, 0x3c6ac0cf3b8e71c2, 0x3b8247383b34aaa9, 0x3b19eddf3b09b322, 0x3abc16933a05f57a, 0x39a5eeec39a3d593, 0x38d5b11638d30515, 0x38ad629f384937d7, 0x383507a7382a666d, 0x382a601f38212119, 0x378d3b3137087b0e, 0x36f4963636baf2ed, 0x36a11a44362704da, 0x35e3670235726783, 0x35572cf13529d379, 0x34bb688534979b5c, 0x347805ff342a6970, 0x341ec27633be3724, 0x33b5aa37335cda7c, 0x332bdcf9332313c0, 0x32de094232b189b6, 0x327dbb3631d8db56, 0x31a93c5030f47224, 0x30e026d230bd9f8a], fw [0x4fb5128b4f841508, 0x4f5883164f3a376e, 0x4ea7194d4e9ef5af, 0x4e655f044e629679, 0x4e2912624dab00d8, 0x4d9e33cb4d9bc5ca, 0x4d8e5b534d6ee779, 0x4d1defd54d0d21ac, 0x4cc424d54cbbd9ff, 0x4cbb21224c948d96, 0x4c9129f24c841d9f, 0x4c5474f94b75d343, 0x4b503daa4b422b15, 0x4b0f3a204ac62241, 0x4aac49984a97b7ad, 0x4a1baa6a49c016b8, 0x492341f548f267e5, 0x48c42e2648a22be8, 0x4887def148833553, 0x48672e31483598c4, 0x47dcc7ca47607675, 0x46e7e25f46c8bc8d, 0x46b3fba346239a13, 0x4602e07345ae1747, 0x4582cb2c45639094, 0x455a88b8440a5571, 0x43f3190443c4ae70, 0x43a6d348437d9f4c, 0x42f5e7a342cf3253, 0x4273559e426b0146, 0x41b02c1641628f87, 0x40ce9f4740bf253f], fw [0x5b91859b5b877eed, 0x5b47617f5b4166bb, 0x5ae20e035aca4aea, 0x5a8f59ca5a89c752, 0x5a87ee295a721fa8, 0x5a63c8965a0e0fc7, 0x5a0ab25859f34739, 0x59cdf72a59556314, 0x58f615d858af8d45, 0x5845013b58228b56, 0x581139de57f764ac, 0x57e7fca057c42017, 0x57af825257667436, 0x573998e957328f30, 0x572ebc3856ab9ccb, 0x56a14e98562a8dfc, 0x560b63bf56026bd0, 0x55fad7e155b15a86, 0x557cd9525571feec, 0x5538c670552d5c9b, 0x549a5df754904abc, 0x54616490545f6783, 0x5457924c53d1f19e, 0x53c5625b536ded6b, 0x53673a39534cce45, 0x533b068a5324882e, 0x52db789c52b920a8, 0x526972db52647eaf, 0x523dd52952153452, 0x5158e8d5513e30a1, 0x513d935d50f6f4ba, 0x503864a34ffca91e], fw [0x6c48b8b56b1b641a, 0x6a79173a6a33eb90, 0x69e7109569d0d268, 0x69cfdbaf69afc7c5, 0x69942f916969fe1f, 0x695576b168dd7c2f, 0x68c0ae42689b7a10, 0x687f879668406736, 0x68362a4c67e88dbd, 0x67b14aba67825635, 0x66d4cae166cee545, 0x66a1f592667b8e63, 0x6667f68f6536593d, 0x653288606511cdb3, 0x6484c312642faa53, 0x64233078641ad0c9, 0x639de77563677a38, 0x630cb56f62ef9b72, 0x62b248a162a1fee3, 0x629b3fa1627dc76d, 0x6251a2b862324b20, 0x622b3ec362081ddc, 0x61d90ea2617f6857, 0x60d2dfb960c65076, 0x5fa435fa5e47eeb5, 0x5df7e2d55d47c78c, 0x5d3952be5d2e94bc, 0x5cfd97395cc39612, 0x5cad03105c70c793, 0x5c6253635c597131, 0x5c2c02735bfb064f, 0x5bdf3f645bc83664], fw [0x7c7c806d7c52f453, 0x7c4442de7c1b8c98, 0x7bedc7c97b32b695, 0x7b247d097b053dee, 0x7abfc3217a2132bb, 0x7a0155f079e8222c, 0x79c104c079b3b961, 0x791342bf78e77844, 0x789da820784440d5, 0x77ec75e677eb4290, 0x778d2f257769fd58, 0x76ead91b76e38050, 0x76cd137976b51727, 0x76a48b567690e36a, 0x7689538e76724505, 0x7656eec7763a3073, 0x760c7b6075b609da, 0x747a75e6746e09bc, 0x7414598973ecb9e4, 0x73d8d98873c98e72, 0x737bf1e372b25284, 0x72741489722b1cce, 0x71dd803f7169fb9f, 0x711769a670bb997d, 0x70881c5e6fe097e2, 0x6fabcd516f818558, 0x6f5290d36f270eb1, 0x6ed972226ecdcaaf, 0x6e782eb46dc34a7b, 0x6dc131226d1db82b, 0x6d155d916d0c925f, 0x6cbf63216c7181b0], fw [0x897d6e88895621ff, 0x88e4d46888cc5af9, 0x887ec01f8873400b, 0x885f9eb78843f058, 0x882f65ca88060cbd, 0x87a7d46187808c6d, 0x877abac8876a29d4, 0x875958d286a57eb4, 0x865c277185df852d, 0x85cb3bf1855468e6, 0x84c353218475ed73, 0x844abf0b83ebc736, 0x83e52d2283cdc5c2, 0x83c1dcd083b5f742, 0x83a170978349e24e, 0x82c0d1068282ba93, 0x8281478582741e6c, 0x82653d9a812b73f4, 0x811499ca8112b1f8, 0x810ee17d80b2dfde, 0x80b1e9258079456f, 0x801ce93a7fdd1dff, 0x7fa7bdaf7f945dc6, 0x7f7507c07f292175, 0x7f20a9f37f145cbb, 0x7ee37dd07ed95516, 0x7e9d66cb7e8736e8, 0x7e094c0b7db911e8, 0x7d63eca77d2da302, 0x7d1eaec07d18bdf9, 0x7cb08c327ca090e2, 0x7c8c4bb27c891317], fw [0x98509d19982207a3, 0x97c928f99778afda, 0x972c2cb5970be9ba, 0x96f0d72c96cfa430, 0x966a1c6f962efb54, 0x9619a11e95f66a31, 0x94fe801a94e3ac05, 0x94e266119472398f, 0x9430693e93c5f2e9, 0x93c1918993ad931e, 0x925a569492447113, 0x9220222791fb7938, 0x91f8e1b491c4413c, 0x9182e5229176db8e, 0x911af2c890fe47d7, 0x90d39ea49085b3c1, 0x8fd76c3b8fc60f52, 0x8fa4da7c8f0585cc, 0x8ee7a6798e7bb7d6, 0x8e7add9e8e2c620f, 0x8e2b6b568df8a1c0, 0x8d9df2ba8d0ef72c, 0x8ccb4ee18c9f6118, 0x8c5a301c8c21980e, 0x8c0ca9958bcd945a, 0x8b9031ce8b8c3064, 0x8b7be8098b550044, 0x8b4b52ec8b23b581, 0x8b1eed3c8b194aa8, 0x8af137ff8abeaa27, 0x8a6e37f189f8056c, 0x89f4069e89bef6f2], fw [0xa735a6e7a72fe3a9, 0xa7146312a6ce7466, 0xa65e05f2a5cf7090, 0xa5a59dcba5a0b04a, 0xa591c6a1a5886d3e, 0xa544c999a457b1d2, 0xa45356e0a4363099, 0xa3d50955a39ebc2f, 0xa36fec62a3017445, 0xa2fe41e3a2fd6860, 0xa2ee616da2184c09, 0xa20dfd6fa1f343ab, 0xa1e3542ca1a5a71c, 0xa1920713a1860d24, 0xa1782e6aa140ab14, 0xa0e278f9a0d0b170, 0xa0c05f3ca097b809, 0xa06f697aa0690a1f, 0xa0629daa9f4f1a25, 0x9f40d96d9f017d96, 0x9efc67539e582d55, 0x9dff35f29dee2df7, 0x9d8759ae9d73e6d6, 0x9d0200189cde09d1, 0x9cccf5a99b4542cc, 0x9b109dbc9aa3c8e7, 0x9a98e9f29a84a1f6, 0x9a6da1d79a68374c, 0x9a3c00059a02dea0, 0x99ea732b9929ae2e, 0x98fa784e98ce8275, 0x98911fe99855ee5f], fw [0xb7d6028fb7d4498a, 0xb7cce461b7b003d3, 0xb7923548b756ed95, 0xb66da591b5f3524e, 0xb5bc6322b5913c78, 0xb569e7d3b5598018, 0xb55634d3b4d03b6d, 0xb468151ab44b7294, 0xb3da1aa2b3c97c0b, 0xb3b36945b37e1e1f, 0xb33ae894b301ef6f, 0xb2dfd63fb2c2547e, 0xb292b4bcb26b1847, 0xb20d1d39b1773635, 0xb107c537b0d9f499, 0xb0d5f770b0b22a43, 0xb0328580affe567b, 0xafb54f59af9043f9, 0xaf322055aebe333b, 0xaeaef83baddf5708, 0xadd172e8add05f63, 0xadc101daad93aeb1, 0xac5301c5ac30a75b, 0xab2d4962aaef1c12, 0xaaea6f08aab6c8f8, 0xaa8fa094aa1b1d3f, 0xaa02ee33a90fab0f, 0xa8f67018a8f26433, 0xa898c82ea8904e5d, 0xa83337c4a8263504, 0xa817ba47a80dc838, 0xa7b58236a79fdcc6], fw [0xc6774462c65a067e, 0xc61e75a5c5e19ccb, 0xc5d00218c5a040b1, 0xc5826589c5530860, 0xc5480749c4c780ed, 0xc4a30f50c49d7de0, 0xc414db94c3ba6005, 0xc39c477ec34261d9, 0xc27669f0c249bd9e, 0xc221e855c21786be, 0xc1fdd5dac0bd1be7, 0xc04acaf1c03bd6af, 0xbfe5973fbfd499d0, 0xbfaa82acbf86fd41, 0xbf725bd3bf176fb6, 0xbef9c7bdbed03a5a, 0xbeba7ff6beaf5c4c, 0xbe1603bebe039869, 0xbdb22aebbd0a9a5b, 0xbd080e41bcdb391d, 0xbc913214bc7cfa46, 0xbc4db812bc2256f9, 0xbbbe66b3bbaa5540, 0xbb83a3e3bb6f9cc8, 0xbb6c28b7bb1e7bd1, 0xbac392b5ba4b2891, 0xba46dadcba365ece, 0xb9b2df7cb97e2d73, 0xb972bb2eb968cd72, 0xb8db3e87b881776e, 0xb86b9c11b8681a9a, 0xb80922c5b808e358], fw [0xd3f0c693d319c2e2, 0xd2b90f44d285d24a, 0xd2763cc8d241031e, 0xd21c9181d1ed8a17, 0xd1ae3155d16adafa, 0xd15f7444d14d72ef, 0xd115c9afd0baba30, 0xd08b22b8d07a87f0, 0xd0573998d05059e9, 0xcffda297cfc5e637, 0xcfa68debcf99afff, 0xcf7d568fcf77580b, 0xce595b94ce5657e5, 0xce07ead9cdb059a5, 0xcd1dbd56ccebde04, 0xcc7349eecc208bf5, 0xcbc4fdebcbc06725, 0xcbb5e4eacbb5c299, 0xcbb2c90dcb77615c, 0xcb6c2128cb56ec73, 0xcb1e9062cb19c423, 0xcaa74d47ca4ca312, 0xca42c072c9dc2738, 0xc9d40efcc9795885, 0xc9458f11c8f80c6c, 0xc8ea8ffbc8c2a008, 0xc8c29f2bc8a44ece, 0xc875c171c8708ae3, 0xc8646059c816c3ca, 0xc812ef06c7a71d6d, 0xc768772fc758debd, 0xc6efd878c6a7a30d], fw [0xe21b61b7e1f0bfc3, 0xe1437db1e0fde733, 0xe0d79597e0d6b65b, 0xe0a77b7ce085236e, 0xe072bb95e062919e, 0xe03f5fd1dfff1566, 0xdffeaca5dfeecba8, 0xdfadd2d5df603646, 0xdf3923f3df0bfeba, 0xdeeabe30dee4b938, 0xde423680de131d3b, 0xddf499f1dd986cb1, 0xdd5bd58edd4fd85f, 0xdceb15cadcdec23f, 0xdc7e44aadc3515d6, 0xdb6c3546db2204f3, 0xdab7ac08daa83cce, 0xda9b2fd6da7eefd5, 0xda4a63feda03ad1e, 0xd9ef3acdd9eccc1f, 0xd9eca41ed9a5c8cd, 0xd99fb258d99ba3ed, 0xd96a5071d877212e, 0xd8327d81d817b4f3, 0xd7a83b62d7a32d28, 0xd75adc8cd74d912d, 0xd69fedfcd5d5d26f, 0xd5b96635d59bae47, 0xd56f581bd5654e74, 0xd5443171d517b1e5, 0xd45f49c8d44efbb6, 0xd4428f96d41c910e], fw [0xf1b9f74cf138ad49, 0xf12604f6f0fce9ea, 0xf0d41590f0c8bea8, 0xf04cae8befcd10f4, 0xefbcd3edef9a6747, 0xef9461c2ef4f47bd, 0xef33bbd9ef2a4d04, 0xef21d331eebfa2ac, 0xee5d2cb2eda86997, 0xeda6d341ed79e6ff, 0xed76fe8ded2c4a70, 0xeca8fce0ec9f5d98, 0xec6a9df8ec263ee7, 0xeb8c0212eb822fce, 0xeb55f0a6eb36fa11, 0xeb344f94eae95d82, 0xea2065bde9eb9c55, 0xe9e3be2ae9dfb05a, 0xe9cbab43e9c7293f, 0xe9ae9807e955ca58, 0xe9477a93e92c1c59, 0xe9018c51e890260e, 0xe84e6760e79c7067, 0xe70f5d15e6f028e8, 0xe6dfb00de6a3f550, 0xe5f75892e5f41139, 0xe5addb64e5355a82, 0xe4f846e1e408190e, 0xe3fbfbcfe3e938e4, 0xe3b2927be36a0205, 0xe33a10a3e2f9faf4, 0xe2e1f76ae29373a7], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffb15bf7ff63bf68, 0xff3f7ee8ff371fb2, 0xff04c173fed9ad0a, 0xfdf16a8bfdc630bc, 0xfd98ae0efcdc3deb, 0xfcdab139fcc1d485, 0xfc9b5562fc7437f6, 0xfc5c22cefc34a9f4, 0xfbd1afa8fb456e4b, 0xfb3d2bb3faece70a, 0xfacef7bdfabdb12a, 0xfa949ff1fa43c43f, 0xfa123583f9f84164, 0xf9dce623f9c80827, 0xf99fc118f958163c, 0xf91f3f86f8e4dc7c, 0xf87149cef86c75ab, 0xf7f0edf8f7b9a30d, 0xf76f444af715294e, 0xf7008626f6c78cbf, 0xf68551a3f62c1525, 0xf61b3169f5c84c25, 0xf57a34c0f54e3114, 0xf4cb1ac4f459323e, 0xf42834bbf3da7794, 0xf3a3bb8cf398da7b, 0xf317234cf2d27748, 0xf2bc9866f294596b, 0xf23e90cdf1c5fcb7]]
set_option maxRecDepth 100000 in
def HTl8 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff3f7ee8fc9b5562, 0xd9eccc1fd74d912d, 0xd3f0c693d115c9af, 0xcf77580bcc7349ee, 0xc5826589c03bd6af, 0xb5913c78a5cf7090, 0x9efc67539dff35f2, 0x98ce82759855ee5f, 0x91c4413c8e2c620f, 0x83ebc7366f5290d3, 0x62b248a160c65076, 0x5cfd97395a0e0fc7, 0x546164904ac62241, 0x48833553483598c4, 0x3cfa0e173b8e71c2, 0x32b189b62911392d, 0x25b09b9b23f3de4f, 0x231c3d5a1d20d512]]
def NB : ℕ → ℕ
  | 5 => 13
  | 6 => 60
  | 7 => 17
  | 8 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 5 => fw [0xfa11158b, 0xe106bb7ec9dc2738, 0xb7717654a3e9b8c4, 0x8fe137087d687a30, 0x630d66694d58fe52, 0x3eadb1d32ab08d36, 0x14ec112a00cfffa3]
  | 6 => fw [0xfcff7d78f86893ff, 0xf3f73c7deff48382, 0xeae95d82e6d3ca04, 0xe21881f6dd986cb1, 0xd99df320d59891d7, 0xd185cdeacd477747, 0xc971427fc53cdf06, 0xc143ba8dbd74a364, 0xb99d6824b5f2da23, 0xb1912670add05f63, 0xa911ad6aa502d008, 0xa0d273e19c1b5830, 0x97506dda935f477b, 0x8ec95de489bcca5f, 0x85bf8d98810ee17d, 0x7c51bf4f772ad2aa, 0x72224cad6da2206f, 0x691ba7336463fe0e, 0x60c650765c597131, 0x57e7b96e549ef9c0, 0x505a83ec4c948d96, 0x4865bd09451d6578, 0x414a2e403cb30ac5, 0x384937d73461a16c, 0x30b940892ca500d1, 0x27e5ac5223ba21d3, 0x1f8a3c3e1ba4bb62, 0x17c2459213186550, 0xe634d670a1972ed, 0x4c5a0c900026888]
  | 7 => fw [0xf1c5fcb7, 0xe29373a7d41c910e, 0xc6a7a30db808e358, 0xa79fdcc69855ee5f, 0x89bef6f27c891317, 0x6c7181b05bc83664, 0x4ffca91e40bf253f, 0x30bd9f8a1f9520b2, 0x113c3670000819b6]
  | 8 => 0x1d20d512
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | 7 => HTl7.getD b 0
  | 8 => HTl8.getD b 0
  | _ => 0
set_option maxRecDepth 100000 in
def PTl5 : List ℕ := [fw [0xcfb350017710105, 0x852050c2c340015b, 0x10201ba1040a2034, 0x13710300253010, 0xd400006af321045, 0xb3510308350018c1, 0x4002b2100400204, 0x355621011f10300, 0xb8000017710203b1, 0x202030c252065310, 0x30ed935000a50000, 0xa4635101d01000bb, 0xe3400ea932007972, 0x40c5b340002f101, 0xea0320072822003, 0x89321008c2500137, 0x104074210402b030, 0x200d910300d41020, 0x4e234007672020a7, 0x7100060c10102681, 0x100b81030760202, 0x19825000a510200, 0x4f000045d20405df, 0x10300552500a4b10, 0x2f00006ee1010, 0xd9104081e350050, 0xc34006ee1020ab13, 0x50046d20503b8212], fw [0x2c71010c3a34007, 0x99350019c2100225, 0x231003e31006be20, 0x5024a00000fe2300, 0x5042050c9925103c, 0x1340023200002ef2, 0x5002b2120836103, 0x154210006a34002, 0x6810202c7102045d, 0x25003ff210012631, 0x2092e30202461030, 0x15b10101d2000017, 0xe230056725002321, 0x301c000001ba000, 0x74210202a735008, 0x4010001ac0000315, 0x35009d6202025430, 0x30200250018c0000, 0xc931202d8350028, 0x620502002040ed43, 0x3017700001d2104, 0x1d0104023210400, 0x7220300b322001c0, 0x103011b23101ba10, 0x2009a3010cd72200, 0x9e3204024720500b, 0x8101018c102011f0, 0x1861040177621], fw [0x20b301090e20508, 0xb1204000120109bc, 0x20406fa350037900, 0x19d2040d443400, 0xe7a3400ede100001, 0x92010d62250042e1, 0x308fe25101e2323, 0x1230007883400e, 0x38350008b250041e, 0x1020836100077935, 0x1094d10402102310, 0x9851000da035000d, 0x223000a620109221, 0x401d62050379102, 0xed020508be10002, 0xf800001a222005d8, 0x250035510101bc23, 0x1002d32002dd2400, 0xcf13200691204043, 0x135002c700003db2, 0x50784250084b205, 0x6dc320086425100, 0x931006b63500379, 0x104094d10206ec34, 0xd4935004c92510, 0x2f3103042e100002, 0x201092210302c76, 0x21026800008fb351], fw [0x75620301b32520c, 0x623300c712500a77, 0x102026721001e820, 0x30d10250008b2040, 0xcd93500b112050de, 0x9250053d10203cd2, 0x40a8a100076f350, 0xa1132102a930200, 0x81250000b3210435, 0x24103df225001f33, 0x20180323041e0000, 0x782350062a2030c1, 0x5330047b10302f31, 0xd33030944303, 0x95e10302a734001, 0x3435304a83500c85, 0x2020be3204003e35, 0x94d103066a3400, 0x4c53400a8a102036, 0x9204069a20504a63, 0x510a771010b88241, 0x88223068720509, 0x2210101d0b01041e, 0x62100b6340067722, 0x5033120403ad2400, 0x41e1010246100036, 0x3215047b10106802, 0x20d4225000db223], fw [0x1fd350088520300, 0x1d301010e3150726, 0x3400c70101067835, 0x1048232003782010, 0xb935009d2350057, 0xb242066d104059a2, 0x50040c350060a102, 0x4ed250077f25003, 0xb120507fd2250b92, 0x101039c351000531, 0x3047825000b03140, 0x1da30503d435009c, 0xa2010ba630306b72, 0x5005812040657215, 0x15c21506fb3500c, 0x122040a8a1040d9a, 0x3500a77104041421, 0x14a35005082010, 0xa335005e6351051, 0x6240096f20102e22, 0x2104bd2150b76220, 0x67b340042ea0100, 0x4c30401dc3500ba4, 0x204082535006c520, 0x3053d10100db2350, 0x299304062b25000d, 0x223209e32050a8a1, 0x305cd35000b6350], fw [0x2c0210032820400, 0x9c34006972210bb6, 0x341055e20405c832, 0x3085a3500c0d2500, 0x3d73500b3710107c, 0x910104482020afa2, 0x4069d1000806350, 0xc70103002f10001, 0x333030b6a3410311, 0x2250423323006d20, 0x4086c30204002050, 0x8af2500c2310309b, 0xa3500b16340053f3, 0x5100fd3120c03101, 0x30f341097c22006, 0x5b20408f72350e11, 0x350081f302085125, 0x308da204066d0000, 0x70a350093d3500c7, 0x102026f20500032, 0x130622204026f230, 0x364221082425001, 0x7830407353200c23, 0x10100f821507c910, 0x66d1030a032040, 0x6b035001ae330015, 0xc2120c0310403942, 0x5004202140074331], fw [0x895301069325008, 0xb2250036820500f4, 0x30100f321008b220, 0x4054520300d02210, 0x6371000a9c2510a5, 0xd25104e235008be1, 0x309d033104cb340, 0x6fd240016034000, 0x4e300096625003f4, 0x3400841101084010, 0x10d7e2210ce42500, 0x4cc2130923350054, 0x8223029c30100792, 0x10065310008a9304, 0xb9340040d2050b, 0xe320500162500987, 0x3410be71010e3834, 0xc6a30104543310, 0x24b35104852040e0, 0xf350029323004523, 0x4000532020311221, 0x390340084110208, 0x4010307593040466, 0x2040449340035510, 0x207c910309ad2510, 0x74735001db321092, 0x53410cef20304ac3, 0x5009a432108b3b30], fw [0xa5104047b10003, 0x9f30306dd2510013, 0x2100a1a10401b230, 0x30bfc25100f73400, 0xbdc340042e63000d, 0x4101000032100df2, 0x10092125000cf341, 0xb0a34001c82230b, 0x823500d6e21001bc, 0x21200d4104095e10, 0x40cfb34004202150, 0xcd9340002f104051, 0x4210005520400162, 0x4007535103df203, 0xa51030a2d25000, 0xe321091d10003cb, 0x2500a94340018022, 0x100a42200a1c1000, 0x474350014f2130af, 0xa25008f53010b4a2, 0x510e341000054302, 0x3c92150d203500b, 0x125208522050e13, 0x1030130221055e20, 0x503c2350004f1010, 0x71300082e2040b2, 0x625008be1040ed02, 0x408b31020a32331], fw [0xb3410000d83320d, 0x5320207823400ca9, 0x32001ac104012d24, 0x24610201aa3400, 0x442500993204018, 0x6103031e2100b2f1, 0x400d910200d4103, 0x30d21000b810201, 0x777230bb7220026a, 0x3510043203013710, 0xa51010cb03400, 0x4aa2510b5b100013, 0x7102093320401d21, 0x101d01030a47204, 0x6d205011f10409, 0xa520509ef251052e, 0x20501ba103099b21, 0x50b1e35009d23400, 0xb322040b65220018, 0xc1030a1c103004fb, 0x210a1a1030424340, 0xd9a340004f10201, 0x77104065e20100d9, 0x10109bc2500e7521, 0x2f10201f42040, 0x427350000820100d, 0x4100024c21009382, 0x5017710008a7350], fw [0xa5100051825002, 0x32102049724002e3, 0x101053b305021a10, 0x2040820504ad3120, 0x7e13500a0d35102c, 0x772402fd30203531, 0x40ce12500455301, 0x4f1000e7a35001, 0xf310202ef2040d5e, 0x10001d2103027710, 0x301d01020bc71020, 0x95e10001c010201b, 0xa10107e422001ac1, 0x3025610202f3104, 0x11c34001ba1000d, 0x7b32002e3104091d, 0x703024610106b831, 0x50c15340018c1010, 0x186102075121505f, 0x63500177103029a3, 0x50021a1030ae2250, 0xb5b10403ba24005, 0xbf34306b03400b83, 0x25001f3103072035, 0x1371010b2f1020, 0x8ba304065c314059, 0xd34101d210201d01, 0x1011f102039a204], fw [0x3c8330000e34100, 0x7d2010065252042e, 0x1010b8234009b221, 0x40c2a350026a3410, 0x42e73203802300e1, 0x2302007220500da2, 0x210c1535002c3340, 0x1f310100fc31304, 0x493500d7c1040b7a, 0x2500512310031a10, 0x20500330042c3020, 0x9b535200ab350020, 0xb351013f20402f31, 0x20c45330000c252, 0x2e3103000421205, 0xde350018610101a3, 0x310042e1040aaa34, 0x1000421503d73400, 0xa472050703350075, 0x935002ab10200452, 0x210a95350033c310, 0x246710027710200, 0x1b3010501101013d, 0x22000d9100025610, 0x1073b35005ea3510, 0x24a103024610402f, 0x3101094d1000d5c3, 0x4002e3102003b321], fw [0x5df101039a20502, 0x3251004f1040653, 0x10201bf25100c025, 0x6d432005f93500, 0x6371030a2725003d, 0x53510d7c10000243, 0x3101b52510c8a350, 0xd6a210000f23106, 0xc103011f1010111, 0x2510cf7320013b21, 0xd5f25005df1040, 0x6fd25003cd2500bf, 0xe203047b104059c3, 0x40004420400c2331, 0x52e2040a6f34001, 0x102520b9c220001a, 0x30201d7310081325, 0x100b1252042e1020, 0x44c2020460230097, 0xb210007d20300de2, 0x5003692500a49310, 0x663300c712400a, 0x7340018431000f5, 0x205016e2200a1320, 0x3053d104008b2020, 0x60c1000637620009, 0xa32103f9321007e2, 0x51021d32004d6350], fw [0x27b202, 0x24b331004f10307, 0x421000246a31009f, 0x230027d2200b5e30, 0x5002f10309713200, 0x1c0101053b3040c7, 0xa25003d82030dd32, 0x5093b3510086214]]
set_option maxRecDepth 100000 in
def PTl6 : List ℕ := [fw [0x3cb703014ca4100, 0x4205001100001eb, 0x10101b560300e5f0, 0x3020461000011000, 0x4410201fbb30000, 0xb5000aca4000f87, 0x402c97130170a50, 0x1e710301c610001, 0xa21000200615003f, 0x1050107321019110, 0x4000d000009a2230, 0x7e1000219b40035, 0x9350018661300291, 0x1018e10000b2f40, 0x2863600149a3101, 0x10750001322102f4, 0xb50031b20300e7f3, 0xe924001861000, 0x34e704035e713000, 0x6000001265000902, 0x2101ca3200097612, 0x1bb102003710500, 0x9462100ada13018e, 0x104000300000bbe4, 0x37b50009db210, 0x100000a3260018, 0xd10403c420502053, 0x20000000001e103], fw [0x13d330003f10403, 0xb0f0101d61010011, 0xa0201b2704036b60, 0x5000310002001040, 0x1aa103031274001a, 0x9101039560400447, 0x25003b102007ca02, 0x17f221025d10002, 0x8d70502596200006, 0xa500173221023950, 0x301f910100511030, 0x20000003d330007, 0xd330004d101000da, 0x30007e703018f704, 0x7823202a023101, 0xa31020099a30001e, 0xd2b5001a210, 0x300ef613001d0000, 0x1c00000dfb4000a, 0xc62103f9b40019f1, 0x300a432300c1203, 0x3de34000ef61200, 0x7e6050148a500047, 0x10100180000380a5, 0x1010510000140000, 0xaf10001c610200a, 0x7f3001ac35001981, 0x3002d1040005303], fw [0x7ea2102b5b3002, 0x1e2210413203004d, 0x105019fa500110a4, 0x1e7104018da210, 0x184a4001c710001b, 0x8305006a10500691, 0x101607120068102, 0x8f24101be10401, 0x9fa4001ebb500065, 0x6030131b20004761, 0x50065b5000661030, 0xd6f40012c21001b, 0xbb4102d610001e7f, 0x1300651050211103, 0xd70400be62100, 0x4710500a1a4000e7, 0xe40014c100007133, 0x2019aa5000cd2610, 0x2d0000239404018, 0xbb50020b103028fb, 0x4000c4b31019a703, 0x42720300e7e2003, 0x87204009b3030380, 0xb410221b3000ce60, 0x5004410501a13400, 0x1b0104005b102004, 0xdb02013b303042a6, 0x303f0b4000c5250], fw [0x4700000e926000, 0x6110300382510364, 0x620009b3230012a4, 0x136a0400332210, 0x1f9103006872502b, 0x5b50029d60502486, 0x1402752230180603, 0xfeb500073b5100, 0x5e1050044000007e, 0x10203c3604000e30, 0x3005c10501727200, 0x7b1010076610028, 0x5502007a10201d93, 0x21002da4201c7104, 0x2ff100001030101, 0xbc321041c30301b9, 0x34001c6104021934, 0x246360028d6030, 0x31f20303b760400c, 0x92520187a5000de2, 0x6001a37030076105, 0x88321003b00002, 0x2110101c4103012e, 0x100005ba50007310, 0x500dd62500b2f100, 0x5210503f1603035, 0x1603005110500201, 0x100a1b21007d331], fw [0x6b50009110300, 0xc2b31018f603013e, 0x6100215102013761, 0x2008e10501843300, 0x2f1604021110400f, 0xf340008f240003b1, 0x10073b500076103, 0x20b1001b4a4000, 0x977050003a50020b, 0x104031d60400b010, 0x1b2b310051a500, 0x73104005200000a, 0x7f4200510000148a, 0x4000d9b3003a9601, 0x239103038971002, 0x8d604009da50016a, 0xb400074321010c73, 0xa9b4100352030, 0x2f3b4001c4704006, 0xc105007cb0202d82, 0x200382313006a104, 0x69105006810503, 0x22a5002a7704007d, 0x23001bb604020010, 0x500213230432b400, 0x66102003d32101d, 0x110301b2705040c1, 0x6510100d6e03], fw [0x6c000027970400, 0xa51020065100006a, 0xafb21003530, 0x1004461002b31000, 0x2a0230003f620014, 0x220301e5304016a1, 0xb1a500066000, 0x1ebb31000672102, 0xc432101e7f04009f, 0x10301eb103006500, 0x10420402211040, 0x39c3600285503038, 0x100006110104303, 0x60009d10300d3a40, 0x61000029323201, 0xc9a5000ef10001e7, 0x101009c10501e610, 0x301d6614028d7030, 0x1d53400269614009, 0x9105007b61201996, 0x301c9a30004f221, 0x97103010126000, 0x6960401e170301b0, 0xa21019c212005c00, 0x7e10503903130, 0x102f400137613024, 0x81020054a5000941, 0x2007a10500e5f14], fw [0x991040364a5003, 0xb0e010097101023a, 0x6030389340007e00, 0x20010301efb500, 0x7c00000ada0300d, 0x6f030007205022e2, 0x50005b10100bcb50, 0x7a00002cc60300, 0x9410500931040102, 0xe0202b3e04009110, 0x50239f1301a3a400, 0xa560300c4a50008, 0xe10400b1105004e3, 0x30005ca5201bd302, 0x2a770500af10501, 0xee70400ad105005c, 0x6100076000001920, 0x1035eb400235a500, 0x2a9604005b604025, 0x100025f620003fa, 0x5002093400062203, 0xdc70500a910302, 0xfd10002851000020, 0xb2001fbb40008520, 0x3043320300b1b400, 0xa7104001a30400c, 0x9102032960401e7e, 0x43019c3020119206], fw [0x7b60401d7a2100, 0x7d2040131a410203, 0x22002776120186a4, 0x520100be1020, 0x221b4000a9105036, 0xe70400a7103024b1, 0x1001c7030215103, 0xbb403013c20602, 0x9d604024810401c6, 0x7050083000005c61, 0x402e530500a51050, 0x2f7a50010d223027, 0xe6040073a4101382, 0x6009f6320066704, 0x3db3500281a5000, 0x73a50036b1000061, 0x10001efa5000a110, 0x501af33100e01020, 0xa9b50009f10202e, 0xd260013171300b13, 0x50036461000df250, 0x86241009624000, 0x13223009d10500d6, 0xf10000062100d210, 0x9763101cc6050, 0x9c104009f60502a, 0x9605017ef010187a, 0x400066a210239104], fw [0x52610012b32300, 0xbbe43009760202ab, 0x60501cc71500b810, 0x500b7101005ca120, 0x39203025f10101e, 0x8a21006aa5102851, 0x300ce102014c732, 0x533103ed72002, 0x20304007e6030099, 0x60221018fa5, 0x9f610012eb300, 0x9700001d610001b, 0x3a50014cb5100c91, 0x500102010259104, 0x11e22302cf61203, 0x50100009400003ed, 0xb500093000022110, 0x3040320301322500, 0x51702027e10401c, 0x4603022322001a3b, 0x40008e0000097a02, 0xc4105025410402, 0x41340014220600c3, 0x10500b110403eda5, 0x2d71200b01010, 0xaf1020009201025, 0x9a5000ad10100ac1, 0x502791030198704], fw [0x14cb320200a0201, 0xba10000c91010279, 0x72102cab40029910, 0x10148b3100b20000, 0xe7f10010010000c, 0x4b50011072000fe1, 0x26a2500239e21, 0x1e7f2100c410400, 0x27212007821000af, 0xc310100e010, 0x5023910100df1050, 0x40203004921200d, 0xd10300dc10100413, 0x4001e072000d1b02, 0x16271303b933000, 0x3b7200102f020089, 0x20300be10501ff20, 0x400a9a4003bea020, 0x733010096241014, 0xca43026910402cc6, 0x500bd1040003b10, 0xa5000024334000, 0x7c61402b6a400154, 0x26000bb104026410, 0x4023d6040012b400, 0x31125002f3a40017, 0xef0200d5105008d2, 0x320148b500043203], fw [0x5932100be00000, 0xa9b40020c3300010, 0x332025f603036fb3, 0x726200d91010, 0x3bc22100f4102000, 0x601018472100697, 0x30254b3202f3621, 0x281103001023002, 0x85f130184a3000bb, 0x25410300d362, 0x501c831202b5a300, 0x16720400a9a5100d, 0x51040184b5002d66, 0x4024b6040250104, 0xd310501be70301, 0x98703001810200d2, 0x102010c6040001a5, 0x27910400527130, 0xb62300000b40018, 0x1b0101e7f2400be6, 0x4038860302e6100, 0x7ca1200e740202, 0x9f10402481030117, 0x721029e1030115b1, 0xce1050239e430, 0x69705024c23101b, 0x210001036120162a, 0x41025620300e5404], fw [0x18f62102df60400, 0x3b62300ce000018d, 0x604011ca01026e60, 0x300e71040037a210, 0x26410300acb4002b, 0x470503c325000163, 0x63012310001c4a50, 0xc3100000420301, 0xe0a50012c61000b8, 0xa520334b5000ada5, 0xc900002fa1000, 0x23d60500e7e4202e, 0x3a4000e510200e41, 0x5003f2010184a42, 0x10221031d10000, 0x93f20028a22102fd, 0x614025f1030187b5, 0x18d1000099a500, 0x159710000520300e, 0x5e240332100000e3, 0x2300da22103ed710, 0x8223000f910500, 0xdf10400dd1050028, 0x30402e06040259b3, 0x101a2a50018d2050, 0x384f1000b6241005, 0x571000e5e0302591, 0x3017b34000efa15], fw [0x1e6b4003f0b5000, 0xdf0000110105000f, 0x3040107323003c30, 0x300f9104028d6050, 0x2cf104001ca21042, 0xfb500133710005b1, 0x9470500f4625, 0x3c4206006570300, 0x66a31007735002cc, 0x104004b22100ca23, 0x101ee70300232400, 0x332310018a51024, 0x8100014b32100f41, 0x5010c10300f3105, 0x29910302eaa4002, 0x5f61300d1610026e, 0x10100d6000036e60, 0x402217200393a500, 0x148603012a603001, 0xf2210184b21018fa, 0x5200ef1030279620, 0xed105023223002, 0xd6605003d31300a1, 0x10100bda40010510, 0x1015e100023fa400, 0x39a3300070713003, 0x203026910300c26, 0x4006732100ea104], fw [0x121105003626002, 0x85e2101a860301b0, 0x10000e2223028510, 0x1014510202f36240, 0x23d703007ca52015, 0xd202003fb500110b, 0x30001320101c7a50, 0x3bdb300068b0400, 0x6aa100014b21010c, 0x73100e8101020471, 0x2563030052a510, 0x148b2100e7000022, 0x720602d610401a81, 0xd9730027e102, 0xbbe41017b32301, 0x50a5002be100009e, 0x203001c70401ab20, 0x60100101014eb300, 0x27f32101a820502c, 0xe350009723000037, 0x2000e400000fe102, 0x349100000172101, 0xc9b200073a5101a9, 0xb5000a910002a710, 0x400d971202b66030, 0xdd100023d60302a, 0x7604019aa4100f86, 0x20028a26000e0000], fw [0x2cb104011710202, 0x5f60402172200184, 0x73000b8710006b33, 0x1012ca15016ab300, 0xb770400eaa40016, 0x9260003234002ca1, 0x100b8b510058221, 0x404b40011510501, 0x70b3000935030040, 0x263026b20401b5a5, 0x2001c723023e3200, 0x89223002960401a, 0x2603012e102026ea, 0x40028f10202cab50, 0xbbe12007661400, 0xf9000011010203fa, 0x2030011b50001a32, 0x30209323035b3030, 0x7b10001b0604002, 0x9703031165000e7e, 0x13010e3030020a50, 0x131a4000f400001, 0xac340006c614011b, 0x221010c101024635, 0x8534000b77050, 0x2df10202e9203011, 0x761300002010319b, 0x50042fb4000bbf20], fw [0x2d6105014910300, 0x9350201a2b210191, 0x60402fd10202ef36, 0x102e1300377200, 0x2fc10401d3b50003, 0x7a500000a5002a71, 0x302fa10103e9a50, 0x32220032210000, 0x8361400c9a5200a7, 0x50201bf223014510, 0x5012310501dd2200, 0x25f704004e22300c, 0xeb31009631301211, 0x40150b40018b721, 0x2d673202fd60402, 0x9f103005110000be, 0x7050364704002971, 0x20148b4000eda500, 0x4520300c3750013, 0x160302f310301b3b, 0x3003e96030094a21, 0x2cf10500f860402, 0x59b40008d3210103, 0x100009ca12000722, 0x500e5e0401852210, 0x75612011c65003e, 0x32600102000000e2, 0x301ef6030250704], fw [0x1bb100000d31001, 0x87703016c6040139, 0x100007d214040410, 0x9962104313030, 0x2e110402b610202b, 0x572000f2e3000dda, 0x3001d71000000a21, 0x13910103ae35001, 0xce22300aca210097, 0x60402df104034260, 0x40137103028fa400, 0x2de1030020721000, 0x160401d820601150, 0x27e1000136101, 0x1f2a5001d720501, 0x45b5101a3b5000a9, 0xa310248b4002ea60, 0x30011a5000b71000, 0x3532300b2503036, 0xa10002b410000e7f, 0x1200d6e43006ab51, 0x255350018bb2100, 0x3b72300d6e1200db, 0x202014c10500ed72, 0x101043030239f030, 0x7122100e4610004, 0x4713001eb3100562, 0x6302f371003de100], fw [0xf2e0102cc10300, 0x1c100014e1050312, 0x35002cb103014c10, 0x40215703020f3040, 0x29a500093400019, 0xc202008ea400180b, 0x4000b43400277703, 0xb25020118e0203, 0xc2b5003f9b500000, 0x70301cc612031d10, 0x2000820100393030, 0xe7f410047a02016, 0xa1020298a4000622, 0x400e7e10019fb30, 0x14a0100bb40102, 0x64703014220403de, 0x74002e7103004d60, 0x502be10101c76040, 0x136a0501ef70401c, 0x12230316104009f6, 0x1500b8a4100a7501, 0xcf30303a860500, 0xdc604003b72500f1, 0x302031310300b0a5, 0x13e71502dab300, 0x7a703000e310002, 0x3206019872303e5b, 0x30020f33000b0b40], fw [0x36ea02009f70402, 0xd610200a750400d1, 0x710028420600d1a4, 0x10198a50003b7210, 0x93e12009c102006, 0x173201e0b3000557, 0x1502ca61202c4223, 0xb4330002073003, 0x4963400ad61200bb, 0x502015e103018ea5, 0x352e1001be6040, 0x38974002fd103015, 0x9b410093e32019c3, 0x120029b5002b3f03, 0x48321034ab3000, 0xe461202fa10402ae, 0xa400159105013900, 0x18010501963200, 0x17a7030036205011, 0x3221012ab21022d3, 0x2103e9b500007302, 0x279a50032a10400, 0x70a5100bea2102cf, 0x10203291020020b2, 0x100c650201a3b020, 0x1156130187b4001b, 0x5b5000bda5000b16, 0x210102f120052b51], fw [0x1ec262017a10000, 0xc300009c6120191, 0x70501b0605008132, 0x100e5501014c1010, 0x27302017a10102b, 0x6a50017c3030131a, 0x21037b321017ee41, 0x316105013361400, 0x643300014b010170, 0x615013f21202e110, 0x300757120001b210, 0xa7e21019aa40021, 0x32060100b1200d2a, 0x5003c92300303312, 0x2163020014b5100, 0xb25040199b40000b, 0x23000c6501009a20, 0x3025236002863500, 0x61a5101e6a40008, 0x72230091a500329a, 0x50005c7200105a40, 0x1704009220301, 0x45000016c10201ad, 0x2210102e42004023, 0x10099b5001727100, 0x18e10500aca50023, 0xfa5000d640101707, 0x150061b320215604], fw [0x2f4101004410101, 0xb0203039030300a7, 0xe430329104018e10, 0x3000060201e67200, 0x18d10101a9a4200b, 0x810101e7f03031b3, 0x20199703007d304, 0x56235021910000, 0x5cb5202f01030073, 0xa30003bb2100b2e1, 0x2007aa21003a3040, 0x65604027770401e, 0xe605007571400377, 0x3000bb4000009330, 0x7206003fa4000, 0xd650201eea0102d7, 0x3030181b4100b2e3, 0x20279703039d6500, 0x681000114330035, 0x1020349101021a1, 0x2031d1030052613, 0x5e60400e750300, 0x3bb31017ee400093, 0xf1302e710201e6b5, 0x9b363004e2310, 0xf032402e610100a, 0x7f4300b1b5000dfa, 0x50017e1040285e03], fw [0x359360004e35000, 0xbbf30007061301d6, 0xa50018f100010250, 0x30054b2003341030, 0xb2f13038b36000e, 0x4210009fb2101b41, 0x500e46320043204, 0xe5f0101b210303, 0xe960401931050004, 0x313026ea5002b970, 0x301642230162b400, 0x19f7150128b21019, 0x1100000170300262, 0x2002df10000e7401, 0x2ff102031210000, 0x9710002fd104007e, 0x62102fc102000720, 0x100b923001911010, 0x83a5102fa102023, 0xc22100e550300935, 0x1a91050115620, 0x332712031360304, 0x32b50018f10500a7, 0x5000348a4002b471, 0x2022c20601177030, 0x2f81030118f30018, 0xd621026960400eaa, 0x50005d221032a102], fw [0xa430401ebb4000, 0x7660400de230031d, 0x104005bb5001c610, 0x100edb40006aa410, 0x2fca50026460401e, 0x2a1000b240401a91, 0x401ab20401a8101, 0x6c710001c60403, 0x18b3201d7604009f, 0xa31031810300c132, 0x3012933003226040, 0x3171030316102021, 0x560303b6b3003421, 0x101792030386b30, 0x100b400187b2101, 0xd432300fea5000c6, 0xf430299b3000feb4, 0x36460402203130, 0x334b4000d1101018, 0xa50019f615000f3, 0x5201ee603030e103, 0x1a2101001b33000, 0xc6e0101841000003, 0xb20017a71200bcb4, 0xd650400f25010, 0x311a50018d704018, 0xda050060301014e7, 0x14017ef4000c6e21], fw [0xc270501be10100, 0x3030300ac7100002, 0x3010342605004d60, 0x300bb50000872360, 0xe5e13004d703008, 0x8360020322101727, 0x1501ba105035e104, 0x316704024922103, 0x4210000cf323010d, 0x2030024351000610, 0x14b4101185020, 0x3891030075b20003, 0xb6200198604036ea, 0x101b510500c6f02, 0x110350012b23003, 0x127500332b5001b0, 0x621012ab4001b410, 0x400af70401cc1010, 0xefa3200a572001b, 0x3105012031202733, 0x4002820402f4a21, 0x24ba51025f70301, 0x2860302a670402ea, 0xa5001b010100e740, 0x25620600ef6320, 0x10240100c3b4000b, 0xbf43038010200c6e, 0x430185206000d103], fw [0xafb5000acb5000, 0x10201c961500c4, 0xb4101b300001cc10, 0x3003c20300683040, 0x70b5100f2f4301d, 0xe102028160301025, 0x4001d60103c3a50, 0xe5e0201c710203, 0x8972003186130384, 0xf020187702025f61, 0xe6221007bb500, 0xe7f2001ba624000, 0xd6040160a50001c7, 0x5006960100f5212, 0xd3a2100b2f3000, 0xde26301383230105, 0xb3001c41050349b5, 0x298a500051b500, 0x117b5001c9715000, 0x6a010334100015e6, 0x5001b460300a5614, 0x186a5001d610303, 0x5eb50012a35001ef, 0x604023910001a8a0, 0x501c671301be1000, 0x22d34000ec10002b, 0x2020199a50030a3, 0x4001c532101d3105], fw [0x1d762102cbb4100, 0xfc20300ce60300f3, 0x610013f320015233, 0x38910403537120, 0x4770400fc321024, 0xb704003126001d71, 0x10352e320198621, 0x2bc36001e671003, 0x5210200e7f42002d, 0x6040184a50000db2, 0x101d610500067040, 0x976050399203009, 0xca40016f33002456, 0x100099a4000ed720, 0x38010300d510200, 0x1320401ef10100e5, 0xf2400f2e4301d310, 0x4004461303782210, 0x10e313005c710018, 0xbb4001362040250b, 0x5000d64040254704, 0xbbe13023d70400, 0x8f30201ba0000069, 0x60500eb36201e170, 0x5010010201cc6130, 0x39c350019fb40005, 0x5610000110101e61, 0x50014a020198a21], fw [0x1b0603004471501, 0xd7a0500e8b32011d, 0x221040e60300f870, 0x501ef105019ab210, 0x31110001fbb2101d, 0xf30301c760301ee1, 0x5024ba500102e10, 0x2436000e873203, 0xc36500001b2002b2, 0x304039d603030671, 0x2010422300ce6040, 0xd6e13012eb4001c, 0x67040312b4002cc6, 0x4023fb4001e1100, 0xe8b10010a23001, 0x3350007c6100069, 0x60301ef715013970, 0x300c374001e21050, 0x1e110101ad30101e, 0x105000670300132, 0x31036e705010a312, 0xff36300e750000, 0xfc213018f60401b3, 0xb2100bdb4001fb10, 0x5035e10301e87200, 0x1b3b50028b206009, 0x210034261400303, 0x2100b863201eeb21], fw [0x23c206028826200, 0x99b3001222200380, 0xa4000b0a30006130, 0x101e600003bd7210, 0x1bd312007232102f, 0x3720006c71402d96, 0x5009160400bbf10, 0x118e4300ed33001, 0xb310101a9a500389, 0xb30017e50203b6b5, 0x4073030054b500, 0x10240402ab10002f, 0x1100003b61401877, 0x13023fa300277b50, 0x12a75001c9b3003, 0xfea03005e1000283, 0x240011122300d163, 0x2009460501193230, 0xd2b21021a10100e, 0x8a510137a320118f, 0x43005e714009db31, 0x1de603014910003, 0x48620034b35002b5, 0xa5001f2102040070, 0x3023da01010e2210, 0x137632019ab2000e, 0x233000f3101023f1, 0x2820303cbb40], fw [0x1c4604011cb5001, 0x7a70402df605009b, 0x20303e96200102f3, 0x93f3200546030, 0x61b0101e6a21038, 0x5312011770402395, 0x3992040332713, 0x39da40023d10501, 0xe0b500130262017e, 0x50300ba230023a10, 0x5021a10003db3600, 0x1d222000c2603007, 0xa100002db500020b, 0x4001dd3210103a40, 0x235105009460400, 0x872040346a320200, 0x603021810500eab4, 0x3e910403302300, 0x1fbb50010b10101e, 0x7e03026960501da2, 0x302111010068101, 0x352e42001b22103, 0x48723012932001e7, 0xe010324a01007671, 0x403467130148a410, 0xdb312004c203006, 0xa610029d100005bb, 0x2100bbe100231610], fw [0x131b41003b71400, 0x1c62101ec321016c, 0x60303c126003ae75, 0x28f10002180000, 0x14726301dc31300a, 0x7e30009630300983, 0x4301761000221b50, 0x254603009232102, 0x54b50034a72302a6, 0xb50013d240021aa2, 0x5005c615011cb210, 0x11ab12036e70300c, 0xe70300be60501c22, 0x2300feb21011c721, 0xe4a51036fb5000, 0x93e43011a71201e7, 0x10003cba5000b1a4, 0x213400364a300, 0x352f320051b3100b, 0xb30021861400192, 0x30242360011f324, 0x3dc650019621201, 0x5612022910503f3, 0x2030093e30008371, 0x4018760200382030, 0x8c22101a3b01009, 0x11000075b5000ef2, 0x15000db2002f5223], fw [0x203321029023201, 0x2a70302d8221022e, 0x2030250102017ee2, 0x301b822302646030, 0x235a400131a5100a, 0x5101023161501293, 0x12024a105019a613, 0xd1a51008d33000, 0xad65002b9b500093, 0xf14000533300c262, 0x10128703019fb200, 0x24bb50017ef03014, 0x8a5101e750003177, 0x3015d20303ee724, 0x1b0a0300a435303, 0x24b41019a6030011, 0x10000b2f320162a4, 0x2986210364b500, 0x9f71503dc603025, 0xf105010423601917, 0x402ff704025d101, 0x187a41007c71003, 0xe972303a860401e2, 0x21000f1230014d25, 0x1d3a5002faa500, 0x37b400016331000, 0x4303027ba2100d2a, 0x4000152030088210], fw [0x3b624025d61500, 0xb22103cba4000c6, 0xf210115101006610, 0x29da050148b410, 0x11c604025f10203d, 0xeb400277105021b3, 0x21026e6210135221, 0x204a51038b35001, 0x8e7040061b5100af, 0x10100ef210006171, 0x400d2b4001317100, 0x19aa2000f860303f, 0xb1020050231028fb, 0x3101542210051704, 0x547030388a0202, 0xe861200476030225, 0x223023100000a223, 0x1e6a5000dc6050, 0x103b020094603004, 0xd7040114323025d7, 0x150318a320215a02, 0x3fb10000b2e3001, 0xbba3103a57050032, 0x341016d323036b20, 0x5026e10502062210, 0x23510000ed73000c, 0x130303f01040076b, 0x510393a41012e723], fw [0x6101001b30201, 0xc70502b57500387, 0x323002b33303edb4, 0x187a5102a83130, 0x16c203010bb0100a, 0x110000a1b4000031, 0x400011040240241, 0x30220017ef4102, 0x6e10400001010130, 0x225012360402b3f2, 0x40018a4001be7040, 0x12c2150014a41038, 0x4f32006870301db3, 0x31015060300c6e32, 0x2ae100007723000, 0x6322301d532302c2, 0x1000259a40001c60, 0x30277623001a3030, 0x47703005c101007, 0xcb51023422100812, 0x100093f120132230, 0x313a500083b5101, 0x506210115b410170, 0xa40026410101b462, 0xe62600099a310, 0x3c3100036b60403a, 0xeb40030723100862, 0x2101a9a30010e203], fw [0xbbf4103fb10401, 0x93a40006660501f8, 0x313014d20400e5e2, 0x101e0a2102187150, 0x14d71200e7e3002f, 0xfb50002f30300922, 0x20006603018eb31, 0x45301004760501, 0x4723502c9100007c, 0x101001410203a871, 0x500e7e1200393330, 0xb2f120311a31001, 0x2102029810502650, 0x3f0b210011102, 0x1a42210133b5101, 0x9c3620117b2103f0, 0x1020265e01018fa2, 0x1013910203066120, 0x32ab500055614004, 0xd70500e5f130239f, 0x20064340009fb31, 0x325232013310100, 0xd10400ce10000c2, 0x70300db30201bba3, 0xdb231028f1050, 0x2e6b40000d100031, 0x171402db203036d3, 0x202b5350029d205], fw [0x1de70503ae34001, 0xcc604001b23000ad, 0xb5001b5a500184b3, 0x10f32100c96230, 0x4c30302b4101002, 0x970402b310200117, 0x40279b50032b623, 0x19ab410110b5001, 0xaf36200291040063, 0x210008b22101a3a5, 0x3f0100029f6030, 0x18ea51028f104008, 0xf22101e7e0402ae1, 0x5027f2230193713, 0xfb3310014a3102, 0x8d61502cc10001cc, 0x100012360500d2b3, 0x32c33002a91010, 0x1eb400020103002, 0xda50017061201773, 0x40028d10500e7e43, 0x7734000dd10201, 0x8760300302130384, 0xe10005830202f3b5, 0x1e10102855000, 0xcd2600187b41031, 0xb3120177323003b6, 0x21001d102001c104], fw [0x210205001210101, 0xab20300111040219, 0x750000160303f9b3, 0x2ca105000b2400, 0x2c9105003710302a, 0x910500d310000b2e, 0x4100d3b4000af703, 0x1de604001eb5002, 0xa610201b6a51031c, 0x26202c2105000d10, 0x102ee231003ba210, 0xa7f4001b3a41029, 0xf10200762100133b, 0x3202be1030019304, 0x3cb6030199b2102, 0x6960302b2323012a, 0xb5002a9715031610, 0x610301efb040, 0x126020044624002, 0xd1020102e12015e6, 0x400523110298104, 0x2b91050319b4000, 0xf3732009db2001b9, 0x223012724102e3a5, 0x3b61000031010, 0x407304014970500e, 0x5500041fb3002b34, 0x4016d33003ef303], fw [0xa7503002910201, 0xb2605007930101d4, 0x363000b33002be10, 0x20115b5101b2a320, 0x1c9a400073b01011, 0xc6030180b5000471, 0x40076100002f250, 0x25da5002b562100, 0xeaa20012ab5200ef, 0x6100071301002031, 0x35c22601b82030, 0x1142420020104010, 0xb7320205202011c2, 0x500265f210162b50, 0x4410302b510102, 0xb36210385302009f, 0x1000215704002830, 0x3001e10200116020, 0x27ea50016ca03001, 0xd10300b633102b41, 0x302b310102d0101, 0x1ca31200f870303, 0x5e100002c20303ed, 0xa300141213002133, 0x2b3500019f7120, 0x18103003b10402b, 0x3e14001410302ae1, 0x40102e3000d1b51], fw [0x2e610501e532300, 0x5b1040006b21005e, 0x10200fea31002a20, 0x2009720200061020, 0x20a30040f223035, 0x2f1001be7230231a, 0x3201a36210103b50, 0x2ae10201f122103, 0x6a101000722102e3, 0x105005510400d6f4, 0x102e010500541030, 0x31d7040098302000, 0x3103001330300011, 0x3002d10301dd262, 0x23e312001225000, 0xbc60300521030188, 0x221009b331000010, 0x300b52210389b400, 0x36e603005110402c, 0xa10401b372102c91, 0x401a8a02000f302, 0x4d102000d62301, 0x362050200604040c, 0xa510118e32011e20, 0x4002d70302c31050, 0x1da240021871402b, 0xe632041eb3000dfb, 0x51007561002e3b40], fw [0x71203009830100, 0x1c101016c7040104, 0x2030389a5001e261, 0x285f0100c41000, 0x6c1040252350004, 0x771301e7f2302f71, 0x502cf60402c3000, 0x1f326201f723000, 0x3f101013ea100068, 0x10302e86030003b3, 0x1931010204b510, 0x181010139b1203b, 0xf3600002201018d6, 0x300a74030256323, 0x66101013820300, 0x24321001210302d6, 0x101001110302f110, 0x502b5b40003b1050, 0xa74010279603041, 0xeb400199b50025db, 0x5001c134002b9102, 0x6110403a810000, 0x7e624000331000b1, 0x75002f7604036a61, 0x400a421000371040, 0xa330202b6240005, 0x2710005e104010a2, 0x20005c10200a7e40], fw [0x5510502f110300, 0x3b4000541040000, 0xa40005b72301b4a5, 0x11c62001af2300, 0xb8610005210400a, 0x74020110b4000511, 0x101a81020154224, 0x2ea105004d10400, 0x4d604002910302ab, 0x6040265504007c10, 0x2007b1040317b500, 0x2e610301d6604003, 0x7a3000f47050258a, 0x21010cb3002fd605, 0x1cc7050180a4001, 0xcf3400115a510254, 0x70301d231200e8b5, 0x102e310403143030, 0x2ea725040c604009, 0x3e10004710201361, 0x761040020102, 0x7510302a6b3000, 0xdb23000e87140260, 0xb3002c910201b923, 0x6001eb410181b510, 0x73101001e104027, 0x9a01007010302faa, 0x4002b47040432b30], fw [0x62223008e10301, 0x99a4001c83020265, 0x5020395621006510, 0x40150102024d3130, 0x103a50010bb5100e, 0x550201b161000371, 0x10103b40012a721, 0x65b1000c260502, 0xa6b3100f72200061, 0x10500f3b510137a5, 0x101f260302733030, 0x1037030222221036, 0xba050167203009f7, 0x5008410201b5604, 0x5e101029032103, 0x1910303de350005c, 0x104036e203008310, 0x4005b1050093e130, 0x6a02021721201d, 0xf323002010001057, 0x2000a83600268a51, 0x42303038133002, 0xf410401b110102b3, 0xf04014cb4101a360, 0x300bbf1202c3a510, 0x16931302be704002, 0xd1010260b5002c3b, 0x10001ea500155b50], fw [0x7a10100b2e1300, 0x37100014da50024b, 0x1000229a10002f20, 0x100a7e10015e2500, 0x58203004710301c, 0xb10000d9624017ee, 0x4200d6f1200acb30, 0xb4240007a60300, 0x93e20027bb40009f, 0x1050033302007610, 0x10075104007b7130, 0x2b3e24008e703007, 0xa6040073103022c2, 0x23007010401ee620, 0x32a100013e61400, 0x3f10302ea24000df, 0x6500120320009710, 0x503b1b300159b510, 0x6c10102b6640008, 0x835000e41000065b, 0x2002cf1000016330, 0x30720400f460301, 0x7ef23006910402d6, 0x20501d0321006810, 0x4003b103025fb500, 0x224263009110403e, 0xc330042620601e6b, 0x3003221050066105], fw [0x10ba0100e550401, 0x11203032910101ce, 0x20400831010265f0, 0x10047623018e7120, 0x1413210055103009, 0xd704028fb5000541, 0x200ef1010322103, 0x169221026540102, 0xf3a3000521010168, 0x22103bf321001171, 0x2003f100011aa500, 0x124b5000e540200c, 0x224004461403ce2, 0x300a172100af103, 0x11ab40005bb3000, 0xf460400ad1040069, 0x1000150a21004d10, 0x300eb32003353020, 0x31d1010012100039, 0x5603014e614010c1, 0x3eeb3000e5403, 0x176b5000be60300, 0xfb22100a9101032b, 0xb3000c3350008624, 0xaf60400852400, 0x319102007e10400e, 0x5f04007c10402cd2, 0x20003f601007b105], fw [0x3fb21009710201, 0x8bb300285f400395, 0xa210011703014960, 0x2009f73400e54010, 0x3321050095103006, 0x6104010a3130322b, 0x5000af721003fa20, 0xff3310174a5000, 0x9310300651030091, 0x1020232313006110, 0x200dd740008e1020, 0x3b762003fda5000c, 0xb2300043303042fb, 0x30036a615001eb20, 0x1e2a5101a632100, 0xbe70300977340265, 0xe42009db50008a10, 0x4000d72101936130, 0x5cb3200b7105006, 0x1614019860300b17, 0x3005c103005b721, 0xe4714019622000, 0x5b10301b5704001c, 0x60102d6a0501f030, 0x3021872003713600, 0x35c2060344330016, 0x603033f7050239f, 0x23009763001f3225], fw [0x279604007b10300, 0xa9104007a104012c, 0xa100024350022961, 0x400ad60200a71020, 0x2172260342102021, 0x93500003a400215b, 0x50019bb400378206, 0x3fe203005820102, 0xea640003b71000c9, 0x10403eab3002b571, 0x2fc604010a2130, 0x23a70401ab205007, 0x61020075102023ab, 0x2009e2130073b21, 0xd5b3201bd20200, 0x5d30200a110400a1, 0xb100073102009f10, 0x1003f60300701010, 0xb0a40010c632007, 0xbb30017e50000f86, 0x5014970400b8a51, 0x9d102012872100, 0x1eb300235a30006c, 0x10303b76030265f3, 0x102f1b500093f400, 0x6ab32016723100a, 0x9a50010ba5100ae2, 0x50006a1030069103], fw [0xb7102022c23600, 0xe010400df103007a, 0x614011c704007a70, 0x502e92400259a300, 0x3561000044a10024, 0xa70202cf60501e6a, 0x30035c2210083103, 0x1a203016ca5003, 0x22a310119221040f, 0x33000a8321003122, 0x102b350300d91050, 0x349b4000c9100013, 0x7b51003a30301f62, 0x401223120076612, 0x25b3240068a5001, 0xb570300b2103039d, 0x250003b7240388a5, 0x5c61300d91020, 0x32b1000172b3202b, 0xc35000d310301937, 0x15034e101006a101, 0x331a0500b010400, 0xaf1040052a41008e, 0x60300ad103009410, 0x1b1614007cb320, 0xaf603007e103027, 0x532103e961002e07, 0x30068b50007c103], fw [0xbca400020a4000, 0xed1010149604009c, 0x1030076b50006a61, 0x3000923000e01000, 0xc3103014db50035, 0x3a050070a4101972, 0x200095b21000db50, 0xd2a300162a5002, 0x2972000ed102012c, 0x101005c71400bbf4, 0x9510202372360, 0x93e42009410401d, 0xe7040215a0100493, 0x2000931020336a30, 0xd9100024561500, 0x91101023db21011e, 0x20300c9652031160, 0x4008e101033ab200, 0x100021d203023, 0xab5000f3b4100e51, 0x4003f6500122212, 0x176b40001d60401, 0xef304001b33101ee, 0x70500ef715043860, 0x303aeb5002655010, 0x7120102e6b5003c, 0x2b40011c70300b16, 0x300b81040182321], fw [0x4522100e7f1300, 0x75a5100ad10200ac, 0x10300d5101013a33, 0x1018f70302733050, 0x2a910000d3104014, 0x9612000230000d97, 0x34028da020183321, 0xa910200a7e3102, 0x65f4000e06520090, 0x32102c3b31007b72, 0xd110400a71010, 0x19d22100d010300e, 0xca40007e70501a26, 0x21000db10033ab40, 0x24c23500a510300, 0xf810400a1a3000f3, 0x710013c221008e62, 0x2b350202f4b400, 0x10c63501c2204004, 0x771202e422000d37, 0x2003fdb4100f4103, 0x1b6b4000a110200, 0x75b51005ca42009f, 0x10400c6102013710, 0x1005571403893500, 0x356a25007c61303b, 0x6b4000ef104034a1, 0x12d301009d101], fw [0x1621000091a2103, 0x4733000ef614000b, 0x2010239e04010c10, 0x4007ca4200e51010, 0x6a65101b3b40013, 0x710003ae74000b81, 0x3003e330000da50, 0x6602036810001, 0xe7e240003a300096, 0x340009f6040239f0, 0x401ed232003a3130, 0x312b500087303014, 0xb21000e510000042, 0x100633210218615, 0xe5f3400df10102, 0x5fa5000a57150260, 0xb21009d604014d10, 0x2e0b50007c7140, 0x404b5002b3e0300d, 0xf603010310300193, 0x30128b400073a31, 0x17730300b210201, 0xb6b30036a7140257, 0x22602f4350009f61, 0x4025d704009c1000, 0x10a320002f20301e, 0x7f4100e831000991, 0x10bb4100b0103], fw [0x2da0200c910301, 0x1c103021861300c6, 0xe31029f7030250b3, 0x150a4000c61010, 0x73100037aa30011, 0x710400f4104009c6, 0x300df703017e100, 0xf3103040c60500, 0xc410100a1b500124, 0xb3000c310401b6b5, 0xa30000f87230, 0x11510300ef105010, 0x2f1300ed103017ee, 0x300c21030242350, 0x264a50004532302, 0x10206001160402f3, 0xa50005bb20000660, 0x4003bb5103661000, 0x2e86040044720017, 0xe504011ca5000aca, 0x30037da0100bdb30, 0x110a5002dab4001, 0xc0221011010402b3, 0xe2102d661200bd10, 0x300a1a51004d1000, 0xbbe420239e0300b, 0xc10300a5a1000bb1, 0x20115a41005e703], fw [0x30660403fb10100, 0x93f4202c3a400013, 0x203012a103000da5, 0x1032a71400dfa400, 0x139a520047604042, 0x204010310400052, 0x60031910000d3a30, 0x1d232000d610200, 0x1522601281030099, 0xa2101397120133a5, 0x103cb10500a7e410, 0xd2b410239f0100a, 0xdb5101e8b4000d31, 0x10095a31009d100, 0xb634002fc10000, 0xd2104007a70400b1, 0x7200012b50027c22, 0x1000434300d11030, 0x41eb5000d010202b, 0x6a4100ae2300012a, 0x500003a210038303, 0x3a810302c2b5002, 0x9f6040065a500019, 0x20400d6e100097a3, 0x10136605000b2360, 0x1c4b21012c71500f, 0x1202038860400503, 0x21009570300f8105], fw [0x10c70402f475000, 0xe8102010734002b5, 0xa4003fda40021022, 0x100dfb5000b1a210, 0x2e2030077330011, 0x10100a1b30006f3, 0x2100e8614014d704, 0x93f43009c65000, 0xe5e23015b2210068, 0x721023161402b3f2, 0xe510300996500, 0xa8350003830401e, 0x8b30018eb5000a1a, 0x5000c4b400010260, 0xc2a21013910400, 0x1c605002d60302f7, 0xa02010b10301b6a5, 0x13710402157210, 0x3e420303fe60300e, 0x10300df10200dd1, 0x1013610200ce705, 0x23d70500b2e4200, 0x8530300f460500a7, 0xe2003ff2030299b5, 0xf33202a83040, 0x8b323036ea03000, 0x926003962500020b, 0x300054b400105104], fw [0x2d9100012410200, 0xa57130239e2400d3, 0xb5003fd1000128b5, 0x1e8b5002ca7030, 0x9a30300f9102012, 0xc61400c6e4101d76, 0x302c271302beb50, 0x28632103a570400, 0xf8103002726100a7, 0xf320395a500037b3, 0x75b4003931000, 0x1eb102001e100015, 0x101014e10402291, 0x1014d10300ad100, 0x11c1040029a0200, 0xe7e3200f2e310366, 0xb4000f21010299b4, 0x105b50014e1010, 0x239f410261303000, 0xf20200ef10203cb1, 0x4000d6240311704, 0x1f260000826002, 0xf7603014960502dc, 0x213007832102c271, 0x2022c20401e0b400, 0x1a43320115104007, 0x43300003b50036fb, 0x4000a7f31009fb30], fw [0x3eda40013e10201, 0x7a1020020330029e, 0x10000446150073a2, 0x10102e3201bf2040, 0x1b070302f1a50027, 0xf305017210100ee2, 0x1202d73040139105, 0xf3a41016c10300, 0x7e60400163400105, 0x103013610400d6e4, 0x202e072002e07040, 0xdfa0200a7e42013, 0x1101028c2210102f, 0x1000f12310001b50, 0x364b3000c334000, 0xbbf4200686030260, 0xb400380a5003deb5, 0x162102005cb120, 0x5b70401bba50004, 0x3030279b2101001, 0x3029fa500103603, 0x160104002b20301, 0x3373200ac720003f, 0xb400137614011760, 0x30336a400313a400, 0x1281010336a50028, 0x5e4002c27040285f, 0x3005ca3200a7100], fw [0x28826002f3b3000, 0xc3b50015010301a8, 0xa03014e102014d10, 0x4027bb30014c1030, 0x117103007b70403e, 0xdb30007cb1201952, 0x2102ce36000d3b30, 0x160650034e10000, 0x1623000c6f3201ef, 0x7030031262007930, 0x202e36030317b400, 0x15ea50012eb50014, 0x81030265e41024c2, 0x4018610200c3a40, 0x11510200d3a5000, 0x51712007ca3200b2, 0xf200096203036e60, 0x500d2721036c3600, 0x3f25002e0a52026, 0x5f42002c25000917, 0x4011010301ff230, 0x34eb5002b020302, 0x7c260014d603033f, 0x703017a105003d26, 0x20105a3003b7a500, 0x2d960403cb710023, 0x426000c6f31002c3, 0x2300b2e430245101], fw [0x3232101b923000, 0x95a2101311030199, 0x103005e605030060, 0x30172734016c1040, 0x12e1040052b41012, 0xc102012a101005ea, 0x5101302200170713, 0x3cbb50004761400, 0x4e230036370302f4, 0x70301e7502007670, 0x40040260015d2120, 0x136604016110400c, 0x6e42026610000667, 0x500373300316705, 0xdb33101fb72100, 0x6ab4100eaa300044, 0x71400ad604032a70, 0x401901000093f300, 0x356703031da5000b, 0xbe230248b500265e, 0x4001de605010ba41, 0x1f3330006870400, 0xd565000f8b210051, 0xa5100f2e41002632, 0x102f720302ef3500, 0x219740018e102006, 0xab02002c303011c1, 0x1003b6250109221], fw [0x8ea50004133100, 0xfe72103de7500066, 0x6040186101013161, 0x30389a30028b2040, 0x18d7240033203031, 0x23400003105010f2, 0x30020060500d6e23, 0x110200a7f4100, 0xd6f2000212300329, 0x100006a251000010, 0x5023da02017a1030, 0x1eb2100e7f4301d, 0x3a21005561501937, 0x20012ea400148a20, 0x115a50006226000, 0xf2f31010cb3100ae, 0x330006b330017210, 0x200dd721003fb200, 0x1a51004a260013, 0x9103013e21001451, 0x389a400076712, 0x18ba50004d61200, 0x1470101ac3300068, 0xb210137102017010, 0x4006c610037aa400, 0x1b5612013373002a, 0x7703037aa5001361, 0x302c72200133102], fw [0x3e9703001160301, 0x91105001810500b5, 0x2030110a30033fa5, 0x200402040093f100, 0x141050012105039, 0xda50001110500657, 0x40200613033aa50, 0x18f102002db3201, 0xbb10101551020035, 0x22101e7503006426, 0x300c27040093e400, 0xbc7030131a50037, 0x233100aa30202553, 0x60031e60301ebb30, 0x70b4100fc30300, 0xd102005c62000f1, 0x331014c10203a420, 0x3007a60501923210, 0x18e10100b2f42008, 0x630203a510000dc1, 0x18d105000db30, 0x61b310366b5003, 0xcb72001491040148, 0x101005a2230219b5, 0x18c10402402200, 0x18b103000610501f, 0x623100f73210061b, 0x2100e8710014eb10], fw [0x1ee604000060300, 0x66010014a5100b2, 0xe100073a40002f34, 0x3017273001093210, 0xb0b50000d105009, 0x7a1200c6f4100291, 0x5017010301a3103, 0xb23103c210000, 0x8920402f7a0301a2, 0x104006a710021110, 0x9f71400cd2210, 0xb1b010006104001, 0xea4001c610503af3, 0x300065b21020b100, 0x2010501e740401, 0x70b4000bda300191, 0xb300166102000310, 0x201991040020b500, 0x393a400001105013, 0x1b21038975000edb, 0x30017f26000feb30, 0x1e105033270400, 0x104017ab030162, 0x10303e9704001d10, 0x5001c10202816040, 0x1a9a21006572103d, 0x603023a70301601, 0x300756140099b40], fw [0x6572300bbe3000a5, 0x61500ef615023950, 0x2001d104001c1050, 0x148a210105b4001e, 0xf6140118f3200296, 0x2020c3200018b30, 0xed10000ad25001, 0x8710100de250025b, 0x3040014b31002960, 0x300273600148a310, 0x181040014104009, 0xb260002d10501801, 0x2005833103ae100, 0x1aa104001210400, 0x9925003bf3500389, 0xb500047100009fa2, 0x10011101014ea500, 0x1c7250303302021, 0x5a50000d625014ea, 0x400110710012b330]]
set_option maxRecDepth 100000 in
def PTl7 : List ℕ := [fw [0x3b31000040300, 0x11e030002f540000, 0x105000be240001f5, 0x30019e540000a200, 0xc4000003f51002, 0x14000023f030010e, 0x5000df040003e04, 0x19f430002f5300, 0x3702000bf540001, 0xf520020405001ab4, 0xf5400115000, 0xbe030020400001, 0xde50000bf51001ff, 0x20000ae310017e10, 0x4f03000d60400, 0x1bb010007f410000, 0xf03000ae520000f5, 0x30006a21001ff140, 0x9e13001e402000, 0xf1020006f520006b, 0x3000037040003f31, 0x1d4050009e5400, 0x8e42000b400001e, 0xf14001f4000002f4, 0x3000af42000cf030, 0xf1000001f32001, 0xdf430000a40001c5, 0x7e400007f02], fw [0xe100005f4000, 0x1be4300031040000, 0xa500005f42000bf2, 0x10003e41000ee340, 0xc6040000000001, 0xbe02001db30001de, 0x30001bf310001104, 0x2e03000440300, 0xe40000041050001, 0xe4200111020003b5, 0x10008e400022e500, 0x1f7040005e03000, 0xde34001ae410006f, 0x310009750000ff30, 0x3500000e72100, 0x23f0400031050017, 0xe40000de51000fe5, 0x1af1200024030, 0xce130002105000, 0x101000140200011, 0x500106040000e13, 0x4f50000ce5400, 0x3a50000af530010, 0xf04000d400001250, 0x13e03001ab500, 0x9f510003f50001, 0x1010003f530004f, 0x53000be13000cf24], fw [0x21f420008f4100, 0x740200036030007, 0x10400064010020f4, 0x30006105000ea500, 0x1fe15001af50000, 0xe53000ff5200051, 0x300111000003a41, 0x8e30001ff5300, 0x1db400012100001e, 0xe15000ef23000b70, 0x30016e40001d3300, 0x40000013101001, 0xde42000af21001ef, 0x530014e100003e01, 0x1e6050006f5300, 0x136030006b310009, 0xf43000df530008f2, 0x1001df21000eb500, 0x1ce540003000000, 0x7f420005104000a5, 0xe703000de50, 0xef04001a70200, 0x1ce400013f05001a, 0xf4000001000006f5, 0x10009e40000cf510, 0x1ff03001cf42000, 0x100000041040004e, 0x430006e50000f400], fw [0x9e230008e3100, 0xbf240003503001a, 0xf02000ef14001a61, 0x1cb5000025040, 0xaf100001503000, 0x8f40000a10500070, 0x502000bf23, 0xc650002250000, 0xe62400017020009, 0x4030008401000df1, 0x4000910500081040, 0x22f40000d250001, 0x165000104000004e, 0x530006f50000d621, 0x1b703000cf4300, 0x13613000db500000, 0x5040023f50000ea5, 0x1000af520013f030, 0x7103000ab21000, 0x3e51001ca200007e, 0x3200061040003a01, 0x9f540008f4200, 0x11f400006e410002, 0xe530021e54000da2, 0x1000af510001e520, 0x5000000bf43001, 0x1603000aa400014f, 0x400009f530020e24], fw [0x4505000d10500, 0x3e320002f50000f, 0xf530000f13000b62, 0x50001f54000ca040, 0x6b400009f50000, 0x2e42000b1050010f, 0x430005502000c403, 0x1e300007e4200, 0xef21000c105000b, 0xe530007e01000350, 0x50008e020006e510, 0xe51000ff51000, 0x4603001070400025, 0x5001ba010001505, 0xef24000df5100, 0x45020009100001f, 0xf040001a400000f5, 0x100080000007e300, 0xb403000b102000, 0xe42000bf40001df, 0x30000cf54000d100, 0xb500000350200, 0xdf540010605000a, 0x1040000505000250, 0x20004500000ae410, 0x15000003a51000, 0xcf53000061200081, 0x3000ff310006a41], fw [0x22f03001125000, 0x10f240006502000f, 0xe41000e6250004f4, 0x30009e50000ae510, 0xb6030009f40000, 0x1b400009f03000e1, 0x500034050005504, 0xee54002340000, 0x9e530008f300002, 0x4050008e41001bf0, 0x30000f400010f230, 0x74000001405000, 0x4e540003f410006a, 0x30001c7100000714, 0x22e42000d70400, 0x6503000ff100003, 0xf030002f03000f10, 0x5000de240001f420, 0x13e050001a50001, 0xdf400004f540003e, 0x54000e4040008f01, 0x22400000e10200, 0x712001d730001e, 0xe050004e020019b5, 0x5501000ce230, 0x2e500016721000, 0x4050001e540003f, 0x540003e02000d404], fw [0x11f510007e4300, 0xa5030019e30000e, 0x7040012621000ce5, 0x30006e54000ae500, 0x14e40001aa50001, 0xa7030014e2000136, 0x500101050007f43, 0x9501000840000, 0x16f500010e530006, 0xf540005404001a61, 0x20010725000be500, 0x6e32000a502001, 0xcf5000061000003b, 0x41000be230000b10, 0x7504001ef0500, 0xaf4000095040001, 0x60200085020000b2, 0x5f0200104030, 0x65050019f50001, 0x140000101020006e, 0x400005e430004a50, 0x14f30002060400, 0x5f4300007100005, 0xe010004405000270, 0x4000af5000075010, 0xfb30000bf50000, 0x5e21001fe05001ce, 0x20000f1040017f10], fw [0x3f32000840400, 0xaf410011e410017, 0xe02000e501000662, 0x1000b5020002f420, 0x12f240009f23000, 0x1f30000c5010008f, 0x31000af30000ae54, 0x1ba50001910000, 0xe40000de030007, 0xe02000d501001140, 0x1001ca5000093500, 0x201000009e52000, 0xe14001240000111, 0x50008e43001ca30, 0xaf540017f4000, 0xc504000ae23000b, 0x5010000f420012e0, 0x40009f520008f430, 0x19b40000fe51000, 0x9e41001ba31000a5, 0x50007404000ce50, 0xee240011f5200, 0x64050016b500001, 0xb500009505000850, 0x4000b5040007f320, 0xda500011e50001, 0xcb40000ff500006f, 0x41000de540010f03], fw [0x5f21000f50500, 0x161000012f05000b, 0xf20001ba40000c25, 0xdf52000ce520, 0x195000017f02002, 0xf040023e50000e5, 0x20012105000de13, 0x12e51000bf5300, 0xe20000cf520013, 0x4040003f04001310, 0x20004703000cf500, 0x1bf01001ae50000, 0xce41000d505001af, 0x30000603000be25, 0x4e400019f4000, 0xf50200124010016, 0x500001ea210009a4, 0x12102000c5050, 0xe503000a100000, 0x4f02000bf25000ee, 0x40009b210020f03, 0x3e430010e2300, 0xa40500105000009, 0x721001af10000be4, 0x100134000002e040, 0xff40000f503001, 0x1104000d50300094, 0x50001e430000b50], fw [0x1be50000bb4000, 0xae30000cf040000, 0x6130012f04000b10, 0xf405001aa410, 0x164000000e50001, 0x5020006e43000ef, 0x200003e500000400, 0xff41001a71200, 0x1cf400011e510006, 0xf32000ef540003b5, 0x151040010e030, 0x4b500014104000, 0x5f03000d4050015e, 0x40000fe540014e42, 0x231000020e0400, 0x11a500010501000e, 0xe25000df24000070, 0x30012000000c4050, 0xff54000be40000, 0x36040011f500009e, 0x3000fe320005e32, 0xef25001540000, 0x3f02000cf230012, 0x60400144020012f0, 0x30006a50000de520, 0x23e040013105001, 0xcf10000ee13000c5, 0x13e540010504], fw [0x2404001e60300, 0x11e40000fe400001, 0x4030001300001da4, 0x2000a72100034000, 0x14f10001e100002, 0xa50001e205000ae, 0x4200025030011503, 0x10402001d72100, 0xce0300015020006, 0xb500002400001db5, 0x9e240005e400, 0x8e32000af23001, 0x3e240022f5000014, 0x400006100010f53, 0x7f30000bb2100, 0x1270500014000000, 0x4040009f410008e0, 0x1001bb3100170000, 0x115020002603001, 0x2e21001ce500010e, 0x250000503001ce30, 0x22603000050000, 0x1bb500013f040010, 0xf250006f30000040, 0x2000df03001c6100, 0xee03000c204001, 0xf050010e4100031, 0x5f010014000], fw [0x9a500012e4300, 0xab500009b40000e, 0xf130009703000de2, 0x10004103001bb400, 0x15a500011f41001, 0xa602001010000125, 0x200237030000104, 0x16e50000df1300, 0x16f40000ce240015, 0x503001cb200000f2, 0x3001450300031010, 0x206030011e54001, 0x3503001b702000cf, 0x410002103001aa40, 0xfb50000110200, 0xfe300003e030011, 0xf540017e420011b5, 0x12503000be540, 0xbb500016e51001, 0x1e23000440000135, 0x1000bf410012a21, 0x9b50001de4000, 0x115050007f400000, 0x103001b603001db2, 0x1000340300125040, 0x15e500020500001, 0xbe4000191020022a, 0x400000a10000e500], fw [0x1c615000210200, 0x10f4100134020001, 0xe400017504000110, 0x194000012e050, 0x14f200016505000, 0xaa500015f540022a, 0x50001c7150013f54, 0x15e32001240200, 0x1ae100000e430014, 0xe31000d603000fb4, 0x41000013e250, 0xe120012f51000, 0x102001550500237, 0x400144000004f23, 0xf500001750100, 0xab40000de040016, 0x5030013f25001e60, 0x400031030005e020, 0xca500012e25000, 0xfe430007f010016a, 0x500016b400003f21, 0x13e13000210400, 0x1bf500013e040001, 0x103000ee510002f2, 0x3000ff320012f250, 0x175030001f02001, 0x5502001650400135, 0x200114050014501], fw [0x2a50001740400, 0x61030002e52001e, 0xe03001cb30001640, 0x50020f500001e500, 0xce040000f12000, 0x64000002b50001bf, 0x2001e5000000713, 0x3602001d10000, 0x19504001ae02000c, 0xb50001ea050016f2, 0x10001a30001ce100, 0x136040004e03001, 0xf1000000a5100154, 0x500145000016e52, 0x4e420006a4000, 0x1df50001ef040000, 0xe5200041020019e5, 0x12e03001ae400, 0x1e6210003e31001, 0x5f400000b5100051, 0x20014f42000eb21, 0x16f520011a4000, 0x2e43001be030010, 0xe540017e31001060, 0x30003b210003e420, 0x31020001e32001, 0x6e43001be01001f7, 0x50015e540002e02], fw [0x16e30000a10200, 0x5e41000ef500019, 0xf250002e230003e5, 0x30006e310000b400, 0x1a6030004f40000, 0x1e02000ef03001a5, 0x20007e310007101, 0x19e43000ba4000, 0x2e540010e040006, 0xe420001e53000610, 0x20023b500011e420, 0x4f420012605000, 0x3f430016b2100195, 0x20000f100002f04, 0x11f23001a40000, 0x8f020023e030001, 0xf430000e230003f4, 0x2000bb200000f200, 0x1cf200017f30001, 0x35000019b30000bf, 0x30002f020000e54, 0x3a310004e5200, 0x1f400002703000a, 0xe400020e50000c10, 0x3703001bf400, 0x5e310019503000, 0x51010019e400000f, 0x140003e52000ab30], fw [0x1af430007f3100, 0x16b300003b01000d, 0x650001bf540014e3, 0x6f42000a4000, 0x15f320003a21000, 0xdf500003f52001be, 0x310014f31000c603, 0x1ae540005e4200, 0x131000009e430002, 0xf520008e21000e10, 0x1f500006e300, 0x1b5050007e41001, 0xaf54000950000094, 0x13e510009101, 0x6e52000960300, 0x1ae120005f32001f, 0xe04000b7210019f2, 0x16f3000235000, 0x19f30000ee50001, 0x3f13001ee040012e, 0x540019f510005f31, 0x1a5050000f5200, 0x1fe030004e230022, 0x100001b4000012f4, 0x30004e500003f010, 0x20e030019e25000, 0x6f40000c70400126, 0x30011f030003e21], fw [0x9f2, 0x40008f3200026040, 0x1ee21000af43002, 0x2e40001cf53001ca, 0x40001de54000d500, 0x1b6020009f2100, 0x1b30000c101001e, 0x4000005f41001f50, 0x1a7100000f430, 0x1ef03001ae03001, 0xdf54001ce1500065, 0xe03001d500, 0x7e120017e3000, 0x1b405000ae53001d, 0x400001cf300006e2, 0x10000614000e1010, 0x1cf150016e24000, 0x9e51001bf42000b1, 0x10006e53000e723, 0x1ce420017f3100, 0x1ff05001f7030016, 0xf43001a405000d10, 0x10000f50001be540, 0x22e03001c400000, 0xaa300006f430004f, 0x520015e430014e43]]
set_option maxRecDepth 100000 in
def PTl8 : List ℕ := [fw [0xe320000f, 0x2000004040000f31, 0xe430000f4300, 0xe2000005040000, 0x50000005020000e4, 0x1000000000001030, 0xe310000401000, 0x1040000f420000f, 0x410000f210000f40, 0xe010000e4200, 0xf320000f300000, 0xe400000e210000e3, 0x10000001020, 0xf010000101000, 0x402000050100004, 0x300004000000503]]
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
