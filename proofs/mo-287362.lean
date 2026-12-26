import OMAStatements.S_mo_287362

open OMA.S_mo_287362 Cardinal Order

universe u

theorem max_anti {P : Type u} [Preorder P] (A : Set P) :
    ∃ W ⊆ A, Anti W ∧ ∀ a ∈ A, ∃ w ∈ W, ∃ r, r ≤ a ∧ r ≤ w := by
  obtain ⟨W, hW⟩ := zorn_subset {W : Set P | W ⊆ A ∧ Anti W} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩ hab
    rcases hchain.total hs ht with h | h
    · exact (hc ht).2 a (h ha) b hb hab
    · exact (hc hs).2 a ha b (h hb) hab)
  refine ⟨W, hW.prop.1, hW.prop.2, fun a ha => ?_⟩
  by_contra hcon
  push Not at hcon
  have haW : a ∉ W := fun h => hcon a h a le_rfl le_rfl
  have hins : insert a W ⊆ A ∧ Anti (insert a W) := by
    refine ⟨Set.insert_subset ha hW.prop.1, ?_⟩
    rintro x (rfl | hx) y (rfl | hy) hxy
    · exact absurd rfl hxy
    · rintro ⟨r, h1, h2⟩; exact hcon y hy r h1 h2
    · rintro ⟨r, h1, h2⟩; exact hcon x hx r h2 h1
    · exact hW.prop.2 x hx y hy hxy
  exact haW (hW.le_of_ge hins (Set.subset_insert a W) (Set.mem_insert a W))

theorem count_aux {P K J : Type u} [Preorder P] (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (hcc : ∀ W : Set P, Anti W → #W ≤ κ) (p : P) (ν : J → K → Set P) (hK : #K = κ)
    (hν : ForcesDistinct p ν) (E : Set P) (hE : DenseIn E) : #J ≤ max #E ℵ₀ ^ κ := by
  have hm := fun (j : J) (a : K) => max_anti {e | e ∈ E ∧ ForcesMem e a (ν j)}
  choose W hW1 hW2 hW3 using hm
  let f : J → K → {t : Set P // t ⊆ E ∧ #t ≤ κ} := fun j a =>
    ⟨W j a, fun e he => (hW1 j a he).1, hcc _ (hW2 j a)⟩
  have key : ∀ i j, (∀ a, W i a = W j a) → ∀ r a, ForcesMem r a (ν i) → ForcesNotMem r a (ν j) → False := by
    intro i j hij r a h1 h2
    obtain ⟨e, he, her⟩ := hE r
    have h3 : ForcesMem e a (ν i) := fun q hq => h1 q (hq.trans her)
    obtain ⟨w, hw, s, hs1, hs2⟩ := hW3 i a e ⟨he, h3⟩
    rw [hij] at hw
    have h4 : ForcesMem s a (ν j) := fun q hq => (hW1 j a hw).2 q (hq.trans hs2)
    exact h2 s (hs1.trans her) h4
  have hinj : Function.Injective f := by
    intro i j e
    by_contra hne
    have hij : ∀ a, W i a = W j a := fun a => congrArg Subtype.val (congrFun e a)
    obtain ⟨r, _, a, h | h⟩ := hν i j hne p le_rfl
    · exact key i j hij r a h.1 h.2
    · exact key j i (fun a => (hij a).symm) r a h.1 h.2
  calc #J ≤ #(K → {t : Set P // t ⊆ E ∧ #t ≤ κ}) := Cardinal.mk_le_of_injective hinj
    _ = #{t : Set P // t ⊆ E ∧ #t ≤ κ} ^ #K := by simp
    _ ≤ (max #E ℵ₀ ^ κ) ^ κ := by
      rw [hK]
      exact Cardinal.power_le_power_right (Cardinal.mk_bounded_subset_le E κ)
    _ = max #E ℵ₀ ^ κ := by rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]

theorem small_aux (κ c : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hc : c ≤ 2 ^ κ) : max c ℵ₀ ^ κ ≤ 2 ^ κ := by
  have h1 : max c ℵ₀ ≤ 2 ^ κ := max_le hc (hκ.trans (Cardinal.cantor κ).le)
  refine (Cardinal.power_le_power_right h1).trans ?_
  rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]

theorem bound_aux {P : Type u} [Preorder P] (κ : Cardinal.{u}) (hreg : κ.IsRegular) (hκ : ℵ₀ < κ)
    (hcc : ∀ W : Set P, Anti W → #W < κ) (R : P → ℕ → κ.ord.ToType → Prop)
    (h1 : ∀ p q n v, q ≤ p → R p n v → R q n v) (h2 : ∀ p n v w, R p n v → R p n w → v = w) :
    ∃ b, ∀ p n v, R p n v → v < b := by
  let V : ULift.{u} ℕ → Set κ.ord.ToType := fun n => {v | ∃ p, R p n.down v}
  have hV : ∀ n, #(V n) < κ := by
    intro n
    choose g hg using fun v : V n => v.2
    have hinc : ∀ v w : V n, v ≠ w → ¬ ∃ r, r ≤ g v ∧ r ≤ g w := by
      rintro v w hvw ⟨r, hr1, hr2⟩
      exact hvw (Subtype.ext (h2 r _ _ _ (h1 _ _ _ _ hr1 (hg v)) (h1 _ _ _ _ hr2 (hg w))))
    have hinj : Function.Injective g := by
      intro v w e
      by_contra hne
      exact hinc v w hne ⟨g v, le_rfl, e ▸ le_rfl⟩
    rw [← Cardinal.mk_range_eq g hinj]
    refine hcc _ ?_
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hne
    exact hinc v w fun e => hne (by rw [e])
  have hU : #(⋃ n, V n) < κ := by
    rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg (by simpa using hκ)]
    exact hV
  by_contra hcon
  push Not at hcon
  have hcof : IsCofinal (⋃ n, V n) := by
    intro b
    obtain ⟨p, n, v, hR, hv⟩ := hcon b
    exact ⟨v, Set.mem_iUnion.2 ⟨⟨n⟩, p, hR⟩, hv⟩
  have := Order.cof_le hcof
  rw [Ordinal.cof_toType, hreg.cof_ord] at this
  exact absurd hU (not_lt.2 this)

theorem OMA.solution : type_of% @OMA.S_mo_287362.main := by
  intro P _ κ hκ
  refine ⟨?_, fun hreg h hcc R h1 h2 => bound_aux κ hreg h hcc R h1 h2⟩
  intro hcc K J p ν hK hν
  have hmain := count_aux κ hκ hcc p ν hK hν
  refine ⟨hmain, fun E hE h => (hmain E hE).trans (small_aux κ _ hκ h), ?_⟩
  intro hG hJ E hE
  by_contra hcon
  have h3 : #E ≤ 2 ^ κ := by rw [hG]; exact Order.lt_succ_iff.1 (not_le.1 hcon)
  have h4 := hJ.trans ((hmain E hE).trans (small_aux κ _ hκ h3))
  rw [hG] at h4
  exact absurd (Order.lt_succ (succ κ)) (not_lt.2 h4)
