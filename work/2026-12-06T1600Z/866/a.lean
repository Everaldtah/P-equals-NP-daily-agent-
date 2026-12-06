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

end PEqualNP.Outside.L_clb_866_aux
