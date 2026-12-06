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
  push Not at h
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


theorem f3 (a b c d : Fin 3) : a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d = c := by
  intro h1 h2 h3 h4 h5; omega

theorem others (g : Fin 3) : ∃ a b : Fin 3, a ≠ b ∧ a ≠ g ∧ b ≠ g ∧ ∀ c, c = g ∨ c = a ∨ c = b := by
  revert g; decide

def B {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun z => ban z = c)

theorem mem_B {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) (z : Fin m) : z ∈ B ban c ↔ ban z = c := by
  simp [B]

theorem card_B_le {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) (x y : Fin m)
    (h : ∀ z, ban z = c → z = x ∨ z = y) : (B ban c).card ≤ 2 := by
  have : B ban c ⊆ {x, y} := by
    intro z hz; rw [mem_B] at hz; rcases h z hz with h | h <;> simp [h]
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem total {m : ℕ} (ban : Fin m → Fin 3) (g a b : Fin 3) (h : ∀ c, c = g ∨ c = a ∨ c = b) :
    m ≤ (B ban g).card + (B ban a).card + (B ban b).card := by
  have hs : (Finset.univ : Finset (Fin m)) ⊆ B ban g ∪ B ban a ∪ B ban b := by
    intro z _
    simp only [Finset.mem_union, mem_B]
    rcases h (ban z) with h | h | h <;> simp [h]
  have := Finset.card_le_card hs
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

theorem fits_sub {m : ℕ} (hm : 3 ≤ m) (ban : Fin m → Fin 3) (p : KK m) (hf : fits ban p) :
    ∃ γ, ∀ z, ban z = γ → z = p.val.1 ∨ z = p.val.2 := by
  obtain ⟨α, β, γ, _, _, _, _, _, h⟩ := fits_data hm ban p hf
  refine ⟨γ, fun z hz => ?_⟩
  by_contra hc; push Not at hc; exact h z hc.1 hc.2 hz

theorem fits_same {m : ℕ} (hm : 3 ≤ m) (ban : Fin m → Fin 3) (p : KK m) (hf : fits ban p)
    (he : ban p.val.1 = ban p.val.2) : ∀ z, ban z = ban p.val.1 → z = p.val.1 ∨ z = p.val.2 := by
  obtain ⟨α, β, γ, hab, hag, hbg, h1, h2, h⟩ := fits_data hm ban p hf
  have hc : ban p.val.1 = γ := f3 α β γ _ hab hag hbg h1 (he ▸ h2)
  intro z hz
  by_contra hc'; push Not at hc'; exact h z hc'.1 hc'.2 (hz.trans hc)

theorem classify {m : ℕ} (hm : 6 ≤ m) (ban : Fin m → Fin 3) :
    (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p, fits ban p → ∃ z ∈ D, z = p.val.1 ∨ z = p.val.2) ∨
    (∃ β : Fin m → Bool, ∀ p, fits ban p → β p.val.1 ≠ β p.val.2) := by
  classical
  have hm3 : 3 ≤ m := by omega
  by_cases hE : ∃ g, ∀ z, ban z ≠ g
  · obtain ⟨g, hg⟩ := hE
    have hBg : (B ban g).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; rw [mem_B] at hz; exact hg z hz
    obtain ⟨a, b, hab, hag, hbg, hcov⟩ := others g
    have hcov' : ∀ c, c = g ∨ c = b ∨ c = a := by
      intro c; rcases hcov c with h | h | h <;> simp [h]
    have side : ∀ a b : Fin 3, a ≠ b → a ≠ g → b ≠ g → (∀ c, c = g ∨ c = a ∨ c = b) →
        (B ban a).card ≤ 2 →
        ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p, fits ban p → ∃ z ∈ D, z = p.val.1 ∨ z = p.val.2 := by
      intro a b hab hag hbg hcov ha
      refine ⟨B ban a, ha, fun p hf => ?_⟩
      by_cases h1 : ban p.val.1 = a
      · exact ⟨p.val.1, (mem_B _ _ _).2 h1, Or.inl rfl⟩
      by_cases h2 : ban p.val.2 = a
      · exact ⟨p.val.2, (mem_B _ _ _).2 h2, Or.inr rfl⟩
      exfalso
      have e1 : ban p.val.1 = b := by
        rcases hcov (ban p.val.1) with h | h | h
        · exact absurd h (hg _)
        · exact absurd h h1
        · exact h
      have e2 : ban p.val.2 = b := by
        rcases hcov (ban p.val.2) with h | h | h
        · exact absurd h (hg _)
        · exact absurd h h2
        · exact h
      have hb := card_B_le ban b p.val.1 p.val.2
        (fun z hz => fits_same hm3 ban p hf (e1.trans e2.symm) z (hz.trans e1.symm))
      have := total ban g a b hcov
      omega
    by_cases ha : (B ban a).card ≤ 2
    · exact Or.inl (side a b hab hag hbg hcov ha)
    by_cases hb : (B ban b).card ≤ 2
    · exact Or.inl (side b a (Ne.symm hab) hbg hag hcov' hb)
    right
    refine ⟨fun z => decide (ban z = a), fun p hf => ?_⟩
    have hne : ban p.val.1 ≠ ban p.val.2 := by
      intro he
      have hc := card_B_le ban (ban p.val.1) p.val.1 p.val.2 (fits_same hm3 ban p hf he)
      rcases hcov (ban p.val.1) with h | h | h
      · exact hg _ h
      · rw [h] at hc; exact ha hc
      · rw [h] at hc; exact hb hc
    rcases hcov (ban p.val.1) with h | h | h
    · exact absurd h (hg _)
    · have : ban p.val.2 ≠ a := fun h' => hne (h.trans h'.symm)
      simp [h, this]
    · have : ban p.val.2 = a := by
        rcases hcov (ban p.val.2) with h' | h' | h'
        · exact absurd h' (hg _)
        · exact h'
        · exact absurd (h.trans h'.symm) hne
      simp [h, this, Ne.symm hab]
  · push Not at hE
    choose r hr using hE
    let S := Finset.univ.filter (fun c : Fin 3 => (B ban c).card ≤ 2)
    by_cases hD : (S.image r).card ≤ 2
    · refine Or.inl ⟨S.image r, hD, fun p hf => ?_⟩
      obtain ⟨γ, hγ⟩ := fits_sub hm3 ban p hf
      have hS : γ ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact card_B_le ban γ _ _ hγ
      exact ⟨r γ, Finset.mem_image_of_mem r hS, hγ _ (hr γ)⟩
    · right
      have hS3 : S = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := Finset.card_image_le (s := S) (f := r)
        have := Finset.card_le_univ S
        rw [Fintype.card_fin] at this ⊢
        omega
      have small : ∀ c, (B ban c).card ≤ 2 := by
        intro c
        have : c ∈ S := hS3 ▸ Finset.mem_univ c
        simpa [S] using this
      refine ⟨fun z => decide (z = r (ban z)), fun p hf => ?_⟩
      obtain ⟨γ, hγ⟩ := fits_sub hm3 ban p hf
      obtain ⟨a, b, hab, hag, hbg, hcov⟩ := others γ
      have htot := total ban γ a b hcov
      have hsa := small a
      have hsb := small b
      have e1 : ban p.val.1 = γ := by
        by_contra hc
        have : (B ban γ).card ≤ 1 := by
          have hsub : B ban γ ⊆ {p.val.2} := by
            intro z hz; rw [mem_B] at hz
            rcases hγ z hz with h | h
            · subst h; exact absurd hz hc
            · simp [h]
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have e2 : ban p.val.2 = γ := by
        by_contra hc
        have : (B ban γ).card ≤ 1 := by
          have hsub : B ban γ ⊆ {p.val.1} := by
            intro z hz; rw [mem_B] at hz
            rcases hγ z hz with h | h
            · simp [h]
            · subst h; exact absurd hz hc
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have hp : p.val.1 ≠ p.val.2 := ne_of_lt p.2
      simp only [e1, e2]
      rcases hγ (r γ) (hr γ) with h | h
      · rw [← h]; simp [Ne.symm (h ▸ hp)]
      · rw [← h]; simp [h ▸ hp]

end PEqualNP.Outside.L_lib_2982_aux
