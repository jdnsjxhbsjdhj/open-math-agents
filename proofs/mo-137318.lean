import OMAStatements.S_mo_137318

open OMA.S_mo_137318 Cardinal

universe u v w

namespace CovProof

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] {I : Type u}

theorem fmono {R : Type v} [Preorder R] {τ : I → Ordinal.{w} → R → Prop} {r s : R} {i a}
    (h : ForcesVal τ r i a) (hs : s ≤ r) : ForcesVal τ s i a :=
  fun t ht => h t (ht.trans hs)

/-- Labelled families whose fibres are antichains. -/
def Good (A : Set (I × P × Ordinal.{w})) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x.1 = y.1 → (∃ r, r ≤ x.2.1 ∧ r ≤ y.2.1) → x = y

theorem good_card {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hP : AntichainsLE P κ) (hI : #I ≤ κ)
    {A : Set (I × P × Ordinal.{w})} (hA : Good A) :
    lift.{u} #A ≤ lift.{max u (w + 1)} κ := by
  have hinj : Set.InjOn (fun x : I × P × Ordinal.{w} => (x.1, x.2.1)) A := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    exact hA x hx y hy hxy.1 ⟨x.2.1, le_rfl, hxy.2.le⟩
  have h1 := mk_image_eq_of_injOn_lift _ A hinj
  have h2 : #((fun x : I × P × Ordinal.{w} => (x.1, x.2.1)) '' A) ≤ κ := by
    have hsub : (fun x : I × P × Ordinal.{w} => (x.1, x.2.1)) '' A ⊆
        ⋃ i : I, (fun p : P => (i, p)) '' {p | ∃ a, (i, p, a) ∈ A} := by
      rintro _ ⟨⟨i, p, a⟩, hx, rfl⟩
      exact Set.mem_iUnion.2 ⟨i, p, ⟨a, hx⟩, rfl⟩
    refine (mk_le_mk_of_subset hsub).trans (mk_iUnion_le_sum_mk.trans ?_)
    refine (sum_le_sum _ (fun _ => κ) fun i => ?_).trans ?_
    · refine mk_image_le.trans (hP _ ?_)
      rintro p ⟨a, ha⟩ p' ⟨a', ha'⟩ hne hc
      have := hA _ ha _ ha' rfl hc
      simp only [Prod.mk.injEq] at this
      exact hne this.2.1
    · rw [sum_const']
      exact (mul_le_mul' hI le_rfl).trans (mul_eq_self hκ).le
  rw [← h1]
  exact lift_le.2 h2

structure St (τ : I → Ordinal.{w} → P × Q → Prop) (q₀ : Q) where
  A : Set (I × P × Ordinal.{w})
  q : Q
  good : Good A
  le : q ≤ q₀
  forces : ∀ x ∈ A, ForcesVal τ (x.2.1, q) x.1 x.2.2

def rel {τ : I → Ordinal.{w} → P × Q → Prop} {q₀ : Q} (x y : St τ q₀) : Prop :=
  x = y ∨ (x.A ⊂ y.A ∧ y.q ≤ x.q)

theorem product_case (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hP : AntichainsLE P κ)
    (hQ : ChainClosedLE Q κ) (hI : #I ≤ κ) (τ : I → Ordinal.{w} → P × Q → Prop)
    (hτ : IsFunctionName τ) (q₀ : Q) :
    ∃ q ≤ q₀, ∃ Y : Set Ordinal.{w},
        lift.{u} #Y ≤ lift.{w + 1} κ ∧ ∀ p : P, ForcesRangeIn τ (p, q) Y := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : St τ q₀, ∀ a, rel m a → rel a m := by
    apply exists_maximal_of_chains_bounded
    · intro c hc
      let B : Set (I × P × Ordinal.{w}) := ⋃ x ∈ c, x.A
      have hsub : ∀ x ∈ c, x.A ⊆ B := fun x hx => Set.subset_biUnion_of_mem (u := St.A) hx
      have hcmp : ∀ x ∈ c, ∀ y ∈ c, x.A ⊆ y.A ∨ y.A ⊆ x.A := by
        intro x hx y hy
        by_cases hxy : x = y
        · exact Or.inl (hxy ▸ subset_rfl)
        rcases hc hx hy hxy with (h | h) | (h | h)
        · exact Or.inl (h ▸ subset_rfl)
        · exact Or.inl h.1.subset
        · exact Or.inr (h ▸ subset_rfl)
        · exact Or.inr h.1.subset
      by_cases h1 : ∃ x ∈ c, x.A = B
      · obtain ⟨x, hx, hxB⟩ := h1
        refine ⟨x, fun a ha => ?_⟩
        by_cases hax : a = x
        · exact Or.inl hax
        rcases hc ha hx hax with h | (h | h)
        · exact h
        · exact Or.inl h.symm
        · exact absurd (hxB ▸ hsub a ha) h.1.2
      push Not at h1
      rcases c.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
      · exact ⟨⟨∅, q₀, by simp [Good], le_rfl, by simp⟩, by simp⟩
      have hB : Good B := by
        intro x hx y hy
        simp only [B, Set.mem_iUnion] at hx hy
        obtain ⟨a, ha, hxa⟩ := hx
        obtain ⟨b, hb, hyb⟩ := hy
        rcases hcmp a ha b hb with h | h
        · exact b.good x (h hxa) y hyb
        · exact a.good x hxa y (h hyb)
      have hex : ∀ x : B, ∃ a ∈ c, x.1 ∈ a.A := by
        rintro ⟨x, hx⟩
        simpa [B] using hx
      choose g hgc hgA using hex
      have hbig : ∀ a ∈ c, ∃ x : B, rel a (g x) ∧ (g x).q ≤ a.q := by
        intro a ha
        obtain ⟨x, hxB, hxa⟩ := Set.exists_of_ssubset ((hsub a ha).ssubset_of_ne (h1 a ha))
        have hne : a ≠ g ⟨x, hxB⟩ := by
          intro h
          exact hxa (h ▸ hgA ⟨x, hxB⟩)
        rcases hc ha (hgc ⟨x, hxB⟩) hne with (h | h) | (h | h)
        · exact absurd h hne
        · exact ⟨⟨x, hxB⟩, Or.inr h, h.2⟩
        · exact absurd h.symm hne
        · exact absurd (h.1.subset (hgA ⟨x, hxB⟩)) hxa
      obtain ⟨q, hq⟩ := hQ (Set.range fun x : B => (g x).q) (by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
        have hne' : g x ≠ g y := fun h => hne (by simp [h])
        rcases hc (hgc x) (hgc y) hne' with (h | h) | (h | h)
        · exact absurd h hne'
        · exact Or.inr h.2
        · exact absurd h.symm hne'
        · exact Or.inl h.2) (by
        have h2 := good_card hκ hP hI hB
        have h3 := mk_range_le_lift (f := fun x : B => (g x).q)
        rw [← lift_le.{max u v (w + 1)}] at h2 h3 ⊢
        simp only [lift_lift] at h2 h3 ⊢
        rw [← lift_le.{max u v (w + 1)}]
        simp only [lift_lift]
        rw [← lift_le.{max u v (w + 1)}] at h2 h3
        simp only [lift_lift] at h2 h3
        exact h3.trans h2)
      have hq' : ∀ a ∈ c, q ≤ a.q := fun a ha => by
        obtain ⟨x, -, hx⟩ := hbig a ha
        exact (hq _ ⟨x, rfl⟩).trans hx
      refine ⟨⟨B, q, hB, (hq' a₀ ha₀).trans a₀.le, fun x hx => ?_⟩, fun a ha =>
        Or.inr ⟨(hsub a ha).ssubset_of_ne (h1 a ha), hq' a ha⟩⟩
      exact fmono ((g ⟨x, hx⟩).forces x (hgA ⟨x, hx⟩)) ⟨le_rfl, hq' _ (hgc _)⟩
    · rintro a b c (rfl | h1) (rfl | h2)
      · exact Or.inl rfl
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inr ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  refine ⟨m.q, m.le, (fun x => x.2.2) '' m.A, ?_, ?_⟩
  · have h2 := good_card hκ hP hI m.good
    have h3 := mk_image_le_lift (f := fun x : I × P × Ordinal.{w} => x.2.2) (s := m.A)
    rw [← lift_le.{max u (w + 1)}] at h2 h3 ⊢
    simp only [lift_lift] at h2 h3 ⊢
    exact h3.trans h2
  · intro p i s hs a hsa
    by_cases h : ∃ x ∈ m.A, x.1 = i ∧ ∃ r, r ≤ x.2.1 ∧ r ≤ s.1
    · obtain ⟨x, hx, rfl, r, hr1, hr2⟩ := h
      refine ⟨x, hx, ?_⟩
      have e1 : ForcesVal τ (r, s.2) x.1 x.2.2 := fmono (m.forces x hx) ⟨hr1, hs.2⟩
      have e2 : ForcesVal τ (r, s.2) x.1 a := fmono hsa ⟨hr2, le_rfl⟩
      exact hτ.2 _ _ _ _ e1 e2
    · exfalso
      push Not at h
      let n : St τ q₀ := ⟨insert (i, s.1, a) m.A, s.2, by
        rintro x (rfl | hx) y (rfl | hy) hxy ⟨r, h1, h2⟩
        · rfl
        · exact absurd h1 (h y hy hxy.symm r h2)
        · exact absurd h2 (h x hx hxy r h1)
        · exact m.good x hx y hy hxy ⟨r, h1, h2⟩, hs.2.trans m.le, by
        rintro x (rfl | hx)
        · exact hsa
        · exact fmono (m.forces x hx) ⟨le_rfl, hs.2⟩⟩
      have hnot : (i, s.1, a) ∉ m.A := fun h' => h _ h' rfl s.1 le_rfl le_rfl
      have hmem : (i, s.1, a) ∈ n.A := Set.mem_insert _ _
      rcases hm n (Or.inr ⟨Set.ssubset_insert hnot, hs.2⟩) with h' | h'
      · exact hnot (h' ▸ hmem)
      · exact hnot (h'.1.subset hmem)

theorem single_case (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hP : AntichainsLE P κ) (hI : #I ≤ κ)
    (τ : I → Ordinal.{w} → P → Prop) (hτ : IsFunctionName τ) :
    ∃ Y : Set Ordinal.{w},
        lift.{u} #Y ≤ lift.{w + 1} κ ∧ ∀ p : P, ForcesRangeIn τ p Y := by
  let σ : I → Ordinal.{w} → P × PUnit.{1} → Prop := fun i a r => τ i a r.1
  have key : ∀ r i a, ForcesVal σ r i a ↔ ForcesVal τ r.1 i a := by
    intro r i a
    constructor
    · intro h s hs
      obtain ⟨t, ht, m, hm, h'⟩ := h (s, r.2) ⟨hs, le_rfl⟩
      exact ⟨t.1, ht.1, m.1, hm.1, h'⟩
    · intro h s hs
      obtain ⟨t, ht, m, hm, h'⟩ := h s.1 hs.1
      exact ⟨(t, s.2), ⟨ht, le_rfl⟩, (m, s.2), ⟨hm, le_rfl⟩, h'⟩
  obtain ⟨q, -, Y, hY, h⟩ := product_case (Q := PUnit.{1}) κ hκ hP
    (fun C _ _ => ⟨PUnit.unit, fun _ _ => le_rfl⟩) hI σ
    ⟨fun i r => by
      obtain ⟨s, hs, a, ha⟩ := hτ.1 i r.1
      exact ⟨(s, r.2), ⟨hs, le_rfl⟩, a, (key _ _ _).2 ha⟩,
     fun i r a b h1 h2 => hτ.2 i r.1 a b ((key _ _ _).1 h1) ((key _ _ _).1 h2)⟩ PUnit.unit
  exact ⟨Y, hY, fun p i s hs a ha => h p i (s, q) ⟨hs, le_rfl⟩ a ((key _ _ _).2 ha)⟩

end CovProof

open CovProof in
theorem OMA.solution : type_of% @OMA.S_mo_137318.main :=
  ⟨fun P Q _ _ κ hκ hP hQ I hI τ hτ q₀ => product_case κ hκ hP hQ hI τ hτ q₀,
    fun P _ κ hκ hP I hI τ hτ => single_case κ hκ hP hI τ hτ⟩
