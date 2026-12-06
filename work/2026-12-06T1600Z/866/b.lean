import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_clb_833
import PEqualNP.CircuitLowerBounds.L023

namespace PEqualNP.Outside.L_clb_866_aux

def r (n : ℕ) : ℕ := n * (n - 1) / 2

theorem r_succ (n : ℕ) : r (n + 1) = r n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold r
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

theorem r_mono {a b : ℕ} (h : a ≤ b) : r a ≤ r b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem idx_lt {i j M : ℕ} (hij : i < j) (hjM : j < M) : r j + i < r M := by
  have := r_mono (show j + 1 ≤ M by omega)
  rw [r_succ] at this
  omega

theorem idx_ge {i j M : ℕ} (hjM : M ≤ j) : r M ≤ r j + i := by
  have := r_mono hjM
  omega

def CQ (g : ℕ → Bool) (N k : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ i ∈ S, i < N) ∧ S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → g (r j + i) = true

theorem cq_iff (L : List Bool) (N k : ℕ) :
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      L.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    CQ (fun p => L.getD p false) N k := by
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S.map Fin.valEmbedding, ?_, by simp [hS], ?_⟩
    · intro i hi; simp only [Finset.mem_map, Fin.valEmbedding_apply] at hi
      obtain ⟨a, _, rfl⟩ := hi; exact a.2
    · intro i hi j hj hij
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hi hj
      obtain ⟨a, ha, rfl⟩ := hi
      obtain ⟨b, hb, rfl⟩ := hj
      exact h a ha b hb hij
  · rintro ⟨S, hlt, hS, h⟩
    classical
    let S' := (Finset.univ : Finset (Fin N)).filter (fun i => i.val ∈ S)
    have hmap : S'.map Fin.valEmbedding = S := by
      ext a
      simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact hb
      · intro ha; exact ⟨⟨a, hlt a ha⟩, ha, rfl⟩
    refine ⟨S', ?_, ?_⟩
    · rw [← hS, ← hmap, Finset.card_map]
    · intro i hi j hj hij
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact h i hi j hj hij

theorem cq_congr (g1 g2 : ℕ → Bool) (N k : ℕ)
    (h : ∀ i j, i < j → j < N → g1 (r j + i) = g2 (r j + i)) : CQ g1 N k ↔ CQ g2 N k := by
  constructor
  · rintro ⟨S, hlt, hS, hc⟩
    exact ⟨S, hlt, hS, fun i hi j hj hij => (h i j hij (hlt j hj)) ▸ hc i hi j hj hij⟩
  · rintro ⟨S, hlt, hS, hc⟩
    exact ⟨S, hlt, hS, fun i hi j hj hij => (h i j hij (hlt j hj)).symm ▸ hc i hi j hj hij⟩

theorem pad (g0 : ℕ → Bool) (N0 u n k : ℕ) (hk : 2 ≤ k) (hn : N0 + u ≤ n) :
    CQ (fun p => if p < r N0 then g0 p else decide (p < r (N0 + u))) n (k + u) ↔ CQ g0 N0 k := by
  classical
  constructor
  · rintro ⟨S, hlt, hS, hc⟩
    have hbig : ∀ j ∈ S, j < N0 + u := by
      intro j hj
      by_contra hc'
      push Not at hc'
      have h2 : 1 < S.card := by omega
      obtain ⟨i, hi, hne⟩ := Finset.exists_mem_ne h2 j
      rcases lt_or_gt_of_ne hne with h | h
      · have := hc i hi j hj h
        have h1 := idx_ge (i := i) hc'
        have h0 := r_mono (show N0 ≤ N0 + u by omega)
        simp only [show ¬ (r j + i < r N0) by omega, if_false, decide_eq_true_eq] at this
        omega
      · have := hc j hj i hi h
        have h1 := idx_ge (i := j) (show N0 + u ≤ i by omega)
        have h0 := r_mono (show N0 ≤ N0 + u by omega)
        simp only [show ¬ (r i + j < r N0) by omega, if_false, decide_eq_true_eq] at this
        omega
    let T := S.filter (fun i => i < N0)
    have hsub : S ⊆ T ∪ Finset.Ico N0 (N0 + u) := by
      intro z hz
      simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      have := hbig z hz
      by_cases h : z < N0
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨by omega, this⟩
    have hT : k ≤ T.card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simp only [Nat.card_Ico] at this
      omega
    obtain ⟨T', hT'T, hT'⟩ := Finset.exists_subset_card_eq hT
    refine ⟨T', fun i hi => (Finset.mem_filter.1 (hT'T hi)).2, hT', ?_⟩
    intro i hi j hj hij
    have hi' := Finset.mem_filter.1 (hT'T hi)
    have hj' := Finset.mem_filter.1 (hT'T hj)
    have := hc i hi'.1 j hj'.1 hij
    have hl := idx_lt hij hj'.2
    simpa only [hl, if_true] using this
  · rintro ⟨S, hlt, hS, hc⟩
    refine ⟨S ∪ Finset.Ico N0 (N0 + u), ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.1 hi with h | h
      · have := hlt i h; omega
      · have := Finset.mem_Ico.1 h; omega
    · rw [Finset.card_union_of_disjoint, hS, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]
        intro z hz hz'
        have := hlt z hz
        have := Finset.mem_Ico.1 hz'
        omega
    · intro i hi j hj hij
      by_cases hjN : j < N0
      · have hjS : j ∈ S := by
          rcases Finset.mem_union.1 hj with h | h
          · exact h
          · have := Finset.mem_Ico.1 h; omega
        have hiS : i ∈ S := by
          rcases Finset.mem_union.1 hi with h | h
          · exact h
          · have := Finset.mem_Ico.1 h; omega
        have hl := idx_lt hij hjN
        simp only [hl, if_true]
        exact hc i hiS j hjS hij
      · have hju : j < N0 + u := by
          rcases Finset.mem_union.1 hj with h | h
          · have := hlt j h; omega
          · exact (Finset.mem_Ico.1 h).2
        have h1 := idx_ge (i := i) (show N0 ≤ j by omega)
        have h2 := idx_lt hij hju
        simp only [show ¬ (r j + i < r N0) by omega, if_false, decide_eq_true_eq]
        exact h2


theorem term_bounds (d : Prop) [Decidable d] (w : ℤ) (β : Bool) :
    (if d then min 0 w else 0) ≤ (if d then w * (if β = true then 1 else 0) else 0) ∧
    (if d then w * (if β = true then 1 else 0) else 0) ≤ (if d then min 0 w else 0) + |w| := by
  rcases le_total 0 w with h | h
  · rw [min_eq_left h, abs_of_nonneg h]
    split_ifs <;> cases β <;> simp <;> omega
  · rw [min_eq_right h, abs_of_nonpos h]
    split_ifs <;> cases β <;> simp <;> omega

end PEqualNP.Outside.L_clb_866_aux

open PEqualNP.Outside.L_clb_866_aux in
theorem PEqualNP.Outside.L_clb_866 : (
  ∀ (b c u n s W : ℕ) (w : Fin s → Fin (n.choose 2) → ℤ) (t : Fin s → ℤ) (top : Fin s → ℤ) (t0 : ℤ),
    1 ≤ b → 1 ≤ c → 2 + b * 2 ^ (c + 1) + u ≤ n →
    (∀ l : Fin s, ∑ e : Fin (n.choose 2), |w l e| ≤ (W : ℤ)) →
    (∀ x : Fin (n.choose 2) → Bool,
      ((∃ S : Finset (Fin n), S.card = b + 2 + u ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        t0 ≤ ∑ l : Fin s, top l *
          (if t l ≤ ∑ e : Fin (n.choose 2), w l e * (if x e = true then 1 else 0) then 1 else 0))) →
    2 ^ (b * c) ≤ (s * (W + 1) + 1) ^ 2
  ) := by
  classical
  intro b c u n s W w t top t0 hb hc hn hW hX
  obtain ⟨e, _hlen, hind, hcl⟩ := PEqualNP.Outside.L_clb_833 b c hb hc
  let N0 := 2 + b * 2 ^ (c + 1)
  let g : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → ℕ → Bool := fun x y p =>
    if p < r N0 then (e x y).getD p false else decide (p < r (N0 + u))
  let X : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → Fin (n.choose 2) → Bool :=
    fun x y p => g x y p.val
  have hrn : n.choose 2 = r n := Nat.choose_two_right n
  have hclique : ∀ x y, (∃ S : Finset (Fin n), S.card = b + 2 + u ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      (List.ofFn (X x y)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      Odd (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card := by
    intro x y
    rw [cq_iff, cq_congr _ (g x y)]
    · rw [← hcl x y, cq_iff]
      exact pad (fun p => (e x y).getD p false) N0 u n (b + 2) (by omega) hn
    · intro i j hij hjn
      have hl : r j + i < (List.ofFn (X x y)).length := by
        rw [List.length_ofFn, hrn]; exact idx_lt hij hjn
      rw [List.getD_eq_getElem _ _ hl, List.getElem_ofFn]
  let dep : ℕ → Prop := fun p => ¬ ∀ x x' y, (e x y).getD p false = (e x' y).getD p false
  let x0 : Fin (b * c) → Bool := fun _ => false
  let A : Fin s → (Fin (b * c) → Bool) → ℤ := fun l x =>
    ∑ p : Fin (n.choose 2), if dep p.val then w l p * (if X x x0 p = true then 1 else 0) else 0
  let Bf : Fin s → (Fin (b * c) → Bool) → ℤ := fun l y =>
    ∑ p : Fin (n.choose 2), if dep p.val then 0 else w l p * (if X x0 y p = true then 1 else 0)
  have hsplit : ∀ l x y, A l x + Bf l y =
      ∑ p : Fin (n.choose 2), w l p * (if X x y p = true then 1 else 0) := by
    intro l x y
    simp only [A, Bf]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hd : dep p.val
    · have hy : ∀ x y y', (e x y).getD p.val false = (e x y').getD p.val false :=
        (hind p.val).resolve_left hd
      have : X x y p = X x x0 p := by
        simp only [X, g]; split_ifs
        · exact hy x y x0
        · rfl
      rw [if_pos hd, if_pos hd, this, add_zero]
    · have hx : ∀ x x' y, (e x y).getD p.val false = (e x' y).getD p.val false := by
        by_contra h'; exact hd h'
      have : X x y p = X x0 y p := by
        simp only [X, g]; split_ifs
        · exact hx x x0 y
        · rfl
      rw [if_neg hd, if_neg hd, this, zero_add]
  have hV : ∀ l : Fin s, (Finset.univ.image (A l)).card ≤ W + 1 := by
    intro l
    let Lo : ℤ := ∑ p : Fin (n.choose 2), if dep p.val then min 0 (w l p) else 0
    have hsub : Finset.univ.image (A l) ⊆ Finset.Icc Lo (Lo + W) := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_Icc]
      constructor
      · exact Finset.sum_le_sum (fun p _ => (term_bounds _ _ _).1)
      · calc A l x ≤ ∑ p : Fin (n.choose 2), ((if dep p.val then min 0 (w l p) else 0) + |w l p|) :=
              Finset.sum_le_sum (fun p _ => (term_bounds _ _ _).2)
          _ = Lo + ∑ p : Fin (n.choose 2), |w l p| := by rw [Finset.sum_add_distrib]
          _ ≤ Lo + W := by have := hW l; omega
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  apply PEqualNP.CircuitLowerBounds.L023 (b * c) s (W + 1) top t0 A Bf t hV
  intro x y
  simp only [hsplit]
  exact ((hX (X x y)).symm.trans (hclique x y)).trans Nat.odd_iff
