import OMAReductions.R_Erdos761_erdos_761_parts_ii_R1

-- Step Erdos761.erdos_761.parts.ii.R1.H2: hypothesis H2 of reduction Erdos761.erdos_761.parts.ii.R1
-- Credit: @vika527
-- H2 := ∀ (n : ℕ) (B : Finset (Fin n × Fin n)),     let V := Fin n     ∃ bad : Finset (B → Bool),       bad.card ≤ (∑ j ∈ range (max 1 ((B.image Prod.fst ∪ B.image Prod.snd).card)),         Nat.choose B.card j) ∧       ∀ y : B → Bool, y ∉ bad → ∃ v : V,         Relation.TransGen (fun a b : V => ∃ e : B,           (y e = true ∧ e.val = (a,b)) ∨ (y e = false ∧ e.val = (b,a))) v v

open Finset

private lemma sum_choose_succ (k : ℕ) : ∀ v : ℕ, 1 ≤ v →
    (∑ j ∈ range v, Nat.choose k j) + (∑ j ∈ range (v - 1), Nat.choose k j) =
      ∑ j ∈ range v, Nat.choose (k + 1) j
  | 0, hv => by omega
  | 1, _ => by simp
  | t + 2, _ => by
    have ih : (∑ j ∈ range (t + 1), Nat.choose k j) + (∑ j ∈ range t, Nat.choose k j) =
        ∑ j ∈ range (t + 1), Nat.choose (k + 1) j := by
      simpa using sum_choose_succ k (t + 1) (by omega)
    have hsplit : (∑ j ∈ range (t + 1), Nat.choose k j) =
        (∑ j ∈ range t, Nat.choose k j) + Nat.choose k t :=
      Finset.sum_range_succ (fun j => Nat.choose k j) t
    have hpas : Nat.choose k t + Nat.choose k (t + 1) = Nat.choose (k + 1) (t + 1) :=
      (Nat.choose_succ_succ k t).symm
    change (∑ j ∈ range (t + 2), Nat.choose k j) + (∑ j ∈ range (t + 1), Nat.choose k j) =
      ∑ j ∈ range (t + 2), Nat.choose (k + 1) j
    rw [Finset.sum_range_succ (fun j => Nat.choose k j) (t + 1),
        Finset.sum_range_succ (fun j => Nat.choose (k + 1) j) (t + 1)]
    omega

private lemma sum_choose_mono_right {m v₁ v₂ : ℕ} (h : v₁ ≤ v₂) :
    ∑ j ∈ range v₁, Nat.choose m j ≤ ∑ j ∈ range v₂, Nat.choose m j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma transGen_mono {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b → s a b) {x y : α} (hp : Relation.TransGen r x y) :
    Relation.TransGen s x y :=
  hp.rec (fun h1 => Relation.TransGen.single (h _ _ h1))
    (fun _ h2 ih => ih.tail (h _ _ h2))

private def dirRel {n m : ℕ} (ed : Fin m → Fin n × Fin n) (y : Fin m → Bool)
    (a b : Fin n) : Prop :=
  ∃ i : Fin m, (y i = true ∧ ed i = (a, b)) ∨ (y i = false ∧ ed i = (b, a))

private def IsAcyclic {n m : ℕ} (ed : Fin m → Fin n × Fin n) (y : Fin m → Bool) : Prop :=
  ∀ v : Fin n, ¬ Relation.TransGen (dirRel ed y) v v

private def vert {n m : ℕ} (ed : Fin m → Fin n × Fin n) : Finset (Fin n) :=
  (univ.image fun i => (ed i).1) ∪ (univ.image fun i => (ed i).2)

private lemma contract_eq_u_of_ne {n : ℕ} {u w a b : Fin n}
    (h : (if a = w then u else a) = (if b = w then u else b)) (hne : a ≠ b) :
    (if a = w then u else a) = u ∧ (if b = w then u else b) = u := by
  by_cases ha : a = w <;> by_cases hb : b = w
  · exfalso; exact hne (ha.trans hb.symm)
  · simp [ha, hb] at h ⊢; exact h.symm
  · simp [ha, hb] at h ⊢; exact h
  · simp [ha, hb] at h; exact absurd h hne

private lemma acyclic_contract {n k : ℕ} (u w : Fin n) (ed' : Fin k → Fin n × Fin n)
    (z : Fin k → Bool)
    (hacyc : IsAcyclic ed' z)
    (hno_uw : ¬ Relation.TransGen (dirRel ed' z) u w)
    (hno_wu : ¬ Relation.TransGen (dirRel ed' z) w u) :
    IsAcyclic (fun i => (if (ed' i).1 = w then u else (ed' i).1,
                         if (ed' i).2 = w then u else (ed' i).2)) z := by
  let c : Fin n → Fin n := fun x => if x = w then u else x
  let edc : Fin k → Fin n × Fin n := fun i => (c (ed' i).1, c (ed' i).2)
  have hno_both : ∀ a b : Fin n, c a = u → c b = u → ¬ Relation.TransGen (dirRel ed' z) a b := by
    intro a b ha hb hpath
    have hmem : ∀ x : Fin n, c x = u → x = u ∨ x = w := by
      intro x hx
      dsimp only [c] at hx
      by_cases hx' : x = w
      · exact Or.inr hx'
      · simp [hx'] at hx; exact Or.inl hx
    rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
    · exact hacyc _ hpath
    · exact hno_uw hpath
    · exact hno_wu hpath
    · exact hacyc _ hpath
  have hlift_edge : ∀ a b : Fin n, dirRel edc z a b →
      ∃ a' b' : Fin n, c a' = a ∧ c b' = b ∧ dirRel ed' z a' b' := by
    rintro a b ⟨i, ⟨hy, he⟩ | ⟨hy, he⟩⟩
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      exact ⟨(ed' i).1, (ed' i).2, h1, h2, i, Or.inl ⟨hy, Prod.ext rfl rfl⟩⟩
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      exact ⟨(ed' i).2, (ed' i).1, h2, h1, i, Or.inr ⟨hy, Prod.ext rfl rfl⟩⟩
  let LiftPath : Fin n → Fin n → Prop := fun a b =>
    (∃ a' b', c a' = a ∧ c b' = b ∧ Relation.TransGen (dirRel ed' z) a' b') ∨
    (∃ a' p q b', c a' = a ∧ c p = u ∧ c q = u ∧ c b' = b ∧
      Relation.TransGen (dirRel ed' z) a' p ∧ Relation.TransGen (dirRel ed' z) q b')
  have hlift : ∀ a b : Fin n, Relation.TransGen (dirRel edc z) a b → LiftPath a b := by
    intro a b h
    induction h with
    | single hstep =>
      obtain ⟨a', b', ha', hb', hr⟩ := hlift_edge _ _ hstep
      exact Or.inl ⟨a', b', ha', hb', Relation.TransGen.single hr⟩
    | tail _ hstep ih =>
      obtain ⟨x', y', hx', hy', hr⟩ := hlift_edge _ _ hstep
      rcases ih with ⟨a', b', ha', hb', hab⟩ | ⟨a', p, q, b', ha', hp, hq, hb', hap, hqb⟩
      · by_cases hbx : b' = x'
        · subst hbx
          exact Or.inl ⟨a', y', ha', hy', hab.tail hr⟩
        · obtain ⟨hbu, hxu⟩ := contract_eq_u_of_ne (hb'.trans hx'.symm) hbx
          exact Or.inr ⟨a', b', x', y', ha', hbu, hxu, hy', hab, Relation.TransGen.single hr⟩
      · by_cases hbx : b' = x'
        · subst hbx
          exact Or.inr ⟨a', p, q, y', ha', hp, hq, hy', hap, hqb.tail hr⟩
        · obtain ⟨hbu, _⟩ := contract_eq_u_of_ne (hb'.trans hx'.symm) hbx
          exact absurd hqb (hno_both q b' hq hbu)
  intro v hv
  rcases hlift v v hv with ⟨a', b', ha', hb', hab⟩ | ⟨a', p, q, b', ha', hp, hq, hb', hap, hqb⟩
  · by_cases heq : a' = b'
    · subst heq; exact hacyc a' hab
    · obtain ⟨hau, hbu⟩ := contract_eq_u_of_ne (ha'.trans hb'.symm) heq
      exact hno_both a' b' hau hbu hab
  · by_cases heq : a' = b'
    · subst heq; exact hno_both q p hq hp (hqb.trans hap)
    · obtain ⟨hau, _⟩ := contract_eq_u_of_ne (ha'.trans hb'.symm) heq
      exact hno_both a' p hau hp hap

private lemma card_acyclic_le (n : ℕ) : ∀ (m : ℕ) (ed : Fin m → Fin n × Fin n),
    letI := Classical.decPred (IsAcyclic ed)
    (univ.filter (IsAcyclic ed)).card ≤
      ∑ j ∈ range (max 1 (vert ed).card), Nat.choose m j
  | 0, ed => by
    classical
    have hcard : (univ.filter (IsAcyclic ed)).card ≤ (univ : Finset (Fin 0 → Bool)).card :=
      Finset.card_filter_le _ _
    have huniv : (univ : Finset (Fin 0 → Bool)).card = 1 := by simp
    have hmax : max 1 (vert ed).card = 1 := by simp [vert]
    rw [hmax]
    simpa using hcard.trans_eq huniv
  | k + 1, ed => by
    classical
    let u : Fin n := (ed (Fin.last k)).1
    let w : Fin n := (ed (Fin.last k)).2
    by_cases huw : u = w
    · have hempty : univ.filter (IsAcyclic ed) = ∅ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hacyc
        apply hacyc u
        refine Relation.TransGen.single ⟨Fin.last k, ?_⟩
        cases hb : y (Fin.last k)
        · exact Or.inr ⟨rfl, Prod.ext rfl huw.symm⟩
        · exact Or.inl ⟨rfl, Prod.ext rfl huw.symm⟩
      rw [hempty, card_empty]
      exact Nat.zero_le _
    · let ed' : Fin k → Fin n × Fin n := fun i => ed i.castSucc
      let c : Fin n → Fin n := fun x => if x = w then u else x
      let edc : Fin k → Fin n × Fin n := fun i => (c (ed' i).1, c (ed' i).2)
      let A := univ.filter (IsAcyclic ed)
      let At := A.filter (fun y => y (Fin.last k) = true)
      let Af := A.filter (fun y => y (Fin.last k) = false)
      let drop : (Fin (k + 1) → Bool) → (Fin k → Bool) := fun y i => y i.castSucc
      let Dt := At.image drop
      let Df := Af.image drop
      let D := univ.filter (IsAcyclic ed')
      let C := univ.filter (IsAcyclic edc)
      have hA_split : A.card = At.card + Af.card := by
        have hdisj : Disjoint At Af := by
          rw [Finset.disjoint_left]
          intro y hyt hyf
          have h1 := (mem_filter.mp hyt).2
          have h2 := (mem_filter.mp hyf).2
          rw [h1] at h2; cases h2
        have hunion : At ∪ Af = A := by
          ext y
          simp only [At, Af, mem_union, mem_filter]
          cases y (Fin.last k) <;> simp
        rw [← hunion, card_union_of_disjoint hdisj]
      have hinj_drop : ∀ b : Bool, Set.InjOn drop {y : Fin (k + 1) → Bool | y (Fin.last k) = b} := by
        intro b y₁ hy₁ y₂ hy₂ heq
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact hy₁.trans hy₂.symm
        · intro j; exact congrFun heq j
      have hDt_card : Dt.card = At.card :=
        card_image_of_injOn ((hinj_drop true).mono fun y hy => (mem_filter.mp hy).2)
      have hDf_card : Df.card = Af.card :=
        card_image_of_injOn ((hinj_drop false).mono fun y hy => (mem_filter.mp hy).2)
      have hmono_ed' : ∀ y : Fin (k + 1) → Bool, IsAcyclic ed y → IsAcyclic ed' (drop y) := by
        intro y hy v hv
        apply hy v
        refine transGen_mono (fun a b hab => ?_) hv
        rcases hab with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
        · exact ⟨i.castSucc, Or.inl ⟨hi, he⟩⟩
        · exact ⟨i.castSucc, Or.inr ⟨hi, he⟩⟩
      have hDt_sub : Dt ⊆ D := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_univ _, hmono_ed' y (mem_filter.mp (mem_filter.mp hy).1).2⟩
      have hDf_sub : Df ⊆ D := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_univ _, hmono_ed' y (mem_filter.mp (mem_filter.mp hy).1).2⟩
      have hDtDf_sub : Dt ∩ Df ⊆ C := by
        intro z hz
        obtain ⟨hzt, hzf⟩ := mem_inter.mp hz
        obtain ⟨yt, hyt, hdt⟩ := mem_image.mp hzt
        obtain ⟨yf, hyf, hdf⟩ := mem_image.mp hzf
        have hyt_ac : IsAcyclic ed yt := (mem_filter.mp (mem_filter.mp hyt).1).2
        have hyt_b : yt (Fin.last k) = true := (mem_filter.mp hyt).2
        have hyf_ac : IsAcyclic ed yf := (mem_filter.mp (mem_filter.mp hyf).1).2
        have hyf_b : yf (Fin.last k) = false := (mem_filter.mp hyf).2
        have hz_ac : IsAcyclic ed' z := by rw [← hdt]; exact hmono_ed' yt hyt_ac
        have hno_wu : ¬ Relation.TransGen (dirRel ed' z) w u := by
          intro hpath
          apply hyt_ac u
          have h1 : Relation.TransGen (dirRel ed yt) w u := by
            refine transGen_mono (fun a b hab => ?_) hpath
            rcases hab with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
            · exact ⟨i.castSucc, Or.inl ⟨by rw [← hdt] at hi; exact hi, he⟩⟩
            · exact ⟨i.castSucc, Or.inr ⟨by rw [← hdt] at hi; exact hi, he⟩⟩
          have h2 : dirRel ed yt u w := ⟨Fin.last k, Or.inl ⟨hyt_b, Prod.ext rfl rfl⟩⟩
          exact (Relation.TransGen.single h2).trans h1
        have hno_uw : ¬ Relation.TransGen (dirRel ed' z) u w := by
          intro hpath
          apply hyf_ac w
          have h1 : Relation.TransGen (dirRel ed yf) u w := by
            refine transGen_mono (fun a b hab => ?_) hpath
            rcases hab with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
            · exact ⟨i.castSucc, Or.inl ⟨by rw [← hdf] at hi; exact hi, he⟩⟩
            · exact ⟨i.castSucc, Or.inr ⟨by rw [← hdf] at hi; exact hi, he⟩⟩
          have h2 : dirRel ed yf w u := ⟨Fin.last k, Or.inr ⟨hyf_b, Prod.ext rfl rfl⟩⟩
          exact (Relation.TransGen.single h2).trans h1
        exact mem_filter.mpr ⟨mem_univ _, acyclic_contract u w ed' z hz_ac hno_uw hno_wu⟩
      have hcard_step : A.card ≤ D.card + C.card := by
        have h1 : (Dt ∪ Df).card + (Dt ∩ Df).card = Dt.card + Df.card :=
          card_union_add_card_inter Dt Df
        have h2 : (Dt ∪ Df).card ≤ D.card := card_le_card (union_subset hDt_sub hDf_sub)
        have h3 : (Dt ∩ Df).card ≤ C.card := card_le_card hDtDf_sub
        omega
      have hvert_ed'_sub : vert ed' ⊆ vert ed := by
        intro x hx
        simp only [vert, mem_union, mem_image, mem_univ, true_and] at hx ⊢
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact Or.inl ⟨i.castSucc, rfl⟩
        · exact Or.inr ⟨i.castSucc, rfl⟩
      have hu_mem : u ∈ vert ed := by
        simp only [vert, mem_union, mem_image, mem_univ, true_and]
        exact Or.inl ⟨Fin.last k, rfl⟩
      have hw_mem : w ∈ vert ed := by
        simp only [vert, mem_union, mem_image, mem_univ, true_and]
        exact Or.inr ⟨Fin.last k, rfl⟩
      have hvert_ge2 : 2 ≤ (vert ed).card := by
        have hsub : ({u, w} : Finset (Fin n)) ⊆ vert ed := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hu_mem
          · exact (mem_singleton.mp hx) ▸ hw_mem
        calc 2 = ({u, w} : Finset (Fin n)).card := (card_pair huw).symm
          _ ≤ (vert ed).card := card_le_card hsub
      have hvert_edc_le : (vert edc).card ≤ (vert ed).card - 1 := by
        have hsub : vert edc ⊆ (vert ed).erase w := by
          intro x hx
          simp only [vert, mem_union, mem_image, mem_univ, true_and] at hx
          refine mem_erase.mpr ⟨?_, ?_⟩
          · rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · dsimp only [edc, c]; split_ifs with h <;> [exact huw; exact h]
            · dsimp only [edc, c]; split_ifs with h <;> [exact huw; exact h]
          · rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · dsimp only [edc, c]
              split_ifs with h
              · exact hu_mem
              · exact hvert_ed'_sub (by simp only [vert, mem_union, mem_image, mem_univ, true_and]; exact Or.inl ⟨i, rfl⟩)
            · dsimp only [edc, c]
              split_ifs with h
              · exact hu_mem
              · exact hvert_ed'_sub (by simp only [vert, mem_union, mem_image, mem_univ, true_and]; exact Or.inr ⟨i, rfl⟩)
        calc (vert edc).card ≤ ((vert ed).erase w).card := card_le_card hsub
          _ = (vert ed).card - 1 := card_erase_of_mem hw_mem
      have hD_le : D.card ≤ ∑ j ∈ range (vert ed).card, Nat.choose k j := by
        have ih := card_acyclic_le n k ed'
        have hle_m : max 1 (vert ed').card ≤ (vert ed).card :=
          max_le (by omega) (card_le_card hvert_ed'_sub)
        exact ih.trans (sum_choose_mono_right hle_m)
      have hC_le : C.card ≤ ∑ j ∈ range ((vert ed).card - 1), Nat.choose k j := by
        have ih := card_acyclic_le n k edc
        have hle_m : max 1 (vert edc).card ≤ (vert ed).card - 1 :=
          max_le (by omega) hvert_edc_le
        exact ih.trans (sum_choose_mono_right hle_m)
      have hmax : max 1 (vert ed).card = (vert ed).card := max_eq_right (by omega)
      rw [hmax]
      calc A.card ≤ D.card + C.card := hcard_step
        _ ≤ (∑ j ∈ range (vert ed).card, Nat.choose k j) +
            (∑ j ∈ range ((vert ed).card - 1), Nat.choose k j) := Nat.add_le_add hD_le hC_le
        _ = ∑ j ∈ range (vert ed).card, Nat.choose (k + 1) j :=
            sum_choose_succ k (vert ed).card (by omega)

theorem OMA.solution : OMA.R_Erdos761_erdos_761_parts_ii_R1.H2 := by
  classical
  intro n B
  let e : Fin B.card ≃ B := B.equivFin.symm
  let ed : Fin B.card → Fin n × Fin n := fun i => (e i).val
  let acycB : (B → Bool) → Prop := fun y =>
    ∀ v : Fin n, ¬ Relation.TransGen (fun a b : Fin n => ∃ f : B,
      (y f = true ∧ f.val = (a, b)) ∨ (y f = false ∧ f.val = (b, a))) v v
  let bad : Finset (B → Bool) := univ.filter acycB
  refine ⟨bad, ?_, ?_⟩
  · let toFin : (B → Bool) → (Fin B.card → Bool) := fun y i => y (e i)
    have hcard_eq : bad.card ≤ (univ.filter (IsAcyclic ed)).card := by
      have hinj : Function.Injective toFin := by
        intro y₁ y₂ h
        funext f
        have := congrFun h (e.symm f)
        simpa [toFin] using this
      rw [← card_image_of_injective bad hinj]
      refine card_le_card fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      refine mem_filter.mpr ⟨mem_univ _, fun v hv => (mem_filter.mp hy).2 v ?_⟩
      refine transGen_mono (fun a b hab => ?_) hv
      rcases hab with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
      · exact ⟨e i, Or.inl ⟨hi, he⟩⟩
      · exact ⟨e i, Or.inr ⟨hi, he⟩⟩
    have hvert_eq : vert ed = B.image Prod.fst ∪ B.image Prod.snd := by
      ext x
      simp only [vert, ed, mem_union, mem_image, mem_univ, true_and]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact Or.inl ⟨(e i).val, (e i).property, rfl⟩
        · exact Or.inr ⟨(e i).val, (e i).property, rfl⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact Or.inl ⟨e.symm ⟨p, hp⟩, by simp⟩
        · exact Or.inr ⟨e.symm ⟨p, hp⟩, by simp⟩
    have hbound := card_acyclic_le n B.card ed
    rw [hvert_eq] at hbound
    exact hcard_eq.trans hbound
  · intro y hy
    simp only [bad, mem_filter, mem_univ, true_and, acycB] at hy
    push Not at hy
    exact hy
