import Mathlib

namespace PEqualNP.Outside.L_lib_2982_aux

abbrev KK (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

def ends {m : ℕ} (p : KK m) : Finset (Fin m) := {p.val.1, p.val.2}

def fits {m : ℕ} (ban : Fin m → Fin 3) (p : KK m) : Prop :=
  ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : KK m,
    (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))

theorem disj_iff {m : ℕ} (e p : KK m) : Disjoint (ends e) (ends p) ↔
    (e.val.1 ≠ p.val.1 ∧ e.val.1 ≠ p.val.2 ∧ e.val.2 ≠ p.val.1 ∧ e.val.2 ≠ p.val.2) := by
  simp [ends, Finset.disjoint_left]
  tauto

theorem fits_of {m : ℕ} (ban : Fin m → Fin 3) (p : KK m) (α β γ : Fin 3)
    (hab : α ≠ β) (hag : α ≠ γ) (hbg : β ≠ γ) (h1 : ban p.val.1 ≠ α) (h2 : ban p.val.2 ≠ β)
    (h3 : ∀ z, z ≠ p.val.1 → z ≠ p.val.2 → ban z ≠ γ) : fits ban p := by
  have hp : p.val.1 ≠ p.val.2 := ne_of_lt p.2
  refine ⟨fun z => if z = p.val.1 then α else if z = p.val.2 then β else γ, ?_, ?_⟩
  · intro z
    by_cases e1 : z = p.val.1
    · subst e1; simpa using h1.symm
    · by_cases e2 : z = p.val.2
      · subst e2; simp [hp.symm]; exact h2.symm
      · simp [e1, e2]; exact (h3 z e1 e2).symm
  · intro e
    have he : e.val.1 ≠ e.val.2 := ne_of_lt e.2
    rw [disj_iff]
    by_cases a1 : e.val.1 = p.val.1 <;> by_cases a2 : e.val.1 = p.val.2 <;>
      by_cases b1 : e.val.2 = p.val.1 <;> by_cases b2 : e.val.2 = p.val.2 <;>
      simp_all [eq_comm]

theorem three_or {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) : ∃ z : Fin m, z ≠ a ∧ z ≠ b := by
  by_contra h
  push_neg at h
  have : (Finset.univ : Finset (Fin m)) ⊆ {a, b} := by
    intro z _; by_cases hz : z = a
    · simp [hz]
    · simp [h z hz]
  have := Finset.card_le_card this
  simp at this
  have := Finset.card_le_two (a := a) (b := b)
  omega

theorem mk_edge {m : ℕ} (x y : Fin m) (h : x ≠ y) : ∃ e : KK m,
    (e.val.1 = x ∧ e.val.2 = y) ∨ (e.val.1 = y ∧ e.val.2 = x) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨⟨(x, y), h⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(y, x), h⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem fits_data {m : ℕ} (hm : 3 ≤ m) (ban : Fin m → Fin 3) (p : KK m) (hf : fits ban p) :
    ∃ α β γ : Fin 3, α ≠ β ∧ α ≠ γ ∧ β ≠ γ ∧ ban p.val.1 ≠ α ∧ ban p.val.2 ≠ β ∧
      ∀ z, z ≠ p.val.1 → z ≠ p.val.2 → ban z ≠ γ := by
  obtain ⟨col, hcol, hedge⟩ := hf
  have hp : p.val.1 ≠ p.val.2 := ne_of_lt p.2
  obtain ⟨z0, hz1, hz2⟩ := three_or hm p.val.1 p.val.2
  have same : ∀ z, z ≠ p.val.1 → z ≠ p.val.2 → col z = col z0 := by
    intro z h1 h2
    by_cases hz : z = z0
    · rw [hz]
    obtain ⟨e, he⟩ := mk_edge z z0 hz
    have := (hedge e).2 ((disj_iff e p).2 (by rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> tauto))
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at this
    · exact this
    · exact this.symm
  have diff : ∀ x, (x = p.val.1 ∨ x = p.val.2) → ∀ y, y ≠ x → col x ≠ col y := by
    intro x hx y hxy
    obtain ⟨e, he⟩ := mk_edge x y hxy.symm
    have hnd : ¬ Disjoint (ends e) (ends p) := by
      rw [disj_iff]; rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> tauto
    intro hc
    apply hnd
    apply (hedge e).1
    rcases he with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact hc
    · exact hc.symm
  refine ⟨col p.val.1, col p.val.2, col z0, diff _ (Or.inl rfl) _ hp.symm,
    diff _ (Or.inl rfl) _ hz1, diff _ (Or.inr rfl) _ hz2,
    fun h => hcol _ h.symm, fun h => hcol _ h.symm, ?_⟩
  intro z h1 h2 h
  exact hcol z ((same z h1 h2).trans h.symm)

end PEqualNP.Outside.L_lib_2982_aux
