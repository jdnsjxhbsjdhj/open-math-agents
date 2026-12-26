import OMAStatements.S_mo_54363

open OMA.S_mo_54363

private lemma wedge_ext {X : BasedType} {T : Type} {f g : Wedge X T}
    (h : ∀ t : T, f.val t = g.val t) : f = g := by
  cases f; cases g
  congr
  funext t
  exact h t

private lemma punctured_limit_ext {X : BasedType} {k : Nat}
    {p q : PuncturedCubeLimit X k}
    (h : ∀ (T : ProperSubset k) (i : Fin k) (hi : T.mem i),
      (p.comp T).val ⟨i, hi⟩ = (q.comp T).val ⟨i, hi⟩) : p = q := by
  cases p; cases q
  congr
  funext T
  apply wedge_ext
  intro ⟨i, hi⟩
  exact h T i hi

private def singletonProper {k : Nat} (hk : 2 ≤ k) (i : Fin k) : ProperSubset k where
  mem := fun j => j = i
  proper := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k) = i
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h1
      have : (1 : Nat) = 0 := by
        have := congrArg Fin.val (h1.trans h0.symm)
        exact this
      omega
    · exact ⟨⟨0, by omega⟩, h0⟩

private def pairProper {k : Nat} (hk : 3 ≤ k) (i j : Fin k) : ProperSubset k where
  mem := fun t => t = i ∨ t = j
  proper := by
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    let c : Fin k := ⟨2, by omega⟩
    by_cases ha : a = i ∨ a = j
    · by_cases hb : b = i ∨ b = j
      · refine ⟨c, ?_⟩
        intro hc
        have hval : ∀ x y : Fin k, x = y → x.val = y.val := fun _ _ h => congrArg Fin.val h
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rcases hc with h3 | h3
        · have hv := hval a b (h1.trans h2.symm); dsimp [a, b] at hv; omega
        · have hv := hval a b (h1.trans h2.symm); dsimp [a, b] at hv; omega
        · have hv := hval a c (h1.trans h3.symm); dsimp [a, c] at hv; omega
        · have hv := hval b c (h2.trans h3.symm); dsimp [b, c] at hv; omega
        · have hv := hval b c (h2.trans h3.symm); dsimp [b, c] at hv; omega
        · have hv := hval a c (h1.trans h3.symm); dsimp [a, c] at hv; omega
        · have hv := hval a b (h1.trans h2.symm); dsimp [a, b] at hv; omega
        · have hv := hval a b (h1.trans h2.symm); dsimp [a, b] at hv; omega
      · exact ⟨b, hb⟩
    · exact ⟨a, ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_54363.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Basepoint preservation
    intro X S T ι hι
    apply wedge_ext
    intro s
    rfl
  · -- Functoriality
    intro X R S T ι₁ hι₁ ι₂ hι₂ f
    apply wedge_ext
    intro r
    rfl
  · -- Wedge X (Fin 1) ≃ X
    intro X
    refine ⟨fun f => f.val ⟨0, by omega⟩, fun x => ⟨fun _ => x, ?_⟩, ?_, ?_⟩
    · intro i j _ _
      exact Fin.ext (by omega)
    · intro f
      apply wedge_ext
      intro i
      have : (⟨0, by omega⟩ : Fin 1) = i := Fin.ext (by omega)
      rw [this]
    · intro x
      rfl
  · -- k = 2: punctured 2-cube limit ≃ X × X
    intro X
    let s0 : ProperSubset 2 := singletonProper (by omega) ⟨0, by omega⟩
    let s1 : ProperSubset 2 := singletonProper (by omega) ⟨1, by omega⟩
    let toFun : PuncturedCubeLimit X 2 → X.carrier × X.carrier :=
      fun p => ((p.comp s0).val ⟨⟨0, by omega⟩, rfl⟩,
                (p.comp s1).val ⟨⟨1, by omega⟩, rfl⟩)
    let invFun : X.carrier × X.carrier → PuncturedCubeLimit X 2 :=
      fun q => {
        comp := fun T => {
          val := fun i => if i.val.val = 0 then q.1 else q.2
          at_most_one := by
            intro a b ha hb
            rcases T.proper with ⟨miss, hmiss⟩
            have ha_ne : a.val ≠ miss := fun heq => hmiss (heq ▸ a.property)
            have hb_ne : b.val ≠ miss := fun heq => hmiss (heq ▸ b.property)
            apply Subtype.ext
            apply Fin.ext
            have h1 := a.val.isLt
            have h2 := b.val.isLt
            have h3 := miss.isLt
            have h4 : a.val.val ≠ miss.val := fun hv => ha_ne (Fin.ext hv)
            have h5 : b.val.val ≠ miss.val := fun hv => hb_ne (Fin.ext hv)
            omega
        }
        compat := by
          intro S T hST i hi
          rfl
      }
    refine ⟨toFun, invFun, ?_, ?_⟩
    · intro p
      apply punctured_limit_ext
      intro T i hi
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        have hi' : T.mem ⟨0, by omega⟩ := hi0 ▸ hi
        have hsub : ∀ j, s0.mem j → T.mem j := by
          intro j hj
          have : j = ⟨0, by omega⟩ := hj
          subst this
          exact hi'
        have heq := p.compat s0 T hsub ⟨0, by omega⟩ rfl
        have hgoal : (p.comp s0).val ⟨⟨0, by omega⟩, rfl⟩ = (p.comp T).val ⟨i, hi⟩ := by
          rw [heq]
          congr 1
          exact Subtype.ext hi0.symm
        simpa [invFun, toFun, h0] using hgoal
      · have hlt := i.isLt
        have h1 : i.val = 1 := by omega
        have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
        have hi' : T.mem ⟨1, by omega⟩ := hi1 ▸ hi
        have hsub : ∀ j, s1.mem j → T.mem j := by
          intro j hj
          have : j = ⟨1, by omega⟩ := hj
          subst this
          exact hi'
        have heq := p.compat s1 T hsub ⟨1, by omega⟩ rfl
        have hgoal : (p.comp s1).val ⟨⟨1, by omega⟩, rfl⟩ = (p.comp T).val ⟨i, hi⟩ := by
          rw [heq]
          congr 1
          exact Subtype.ext hi1.symm
        simpa [invFun, toFun, h0] using hgoal
    · intro q
      cases q
      rfl
  · -- k ≥ 3: punctured k-cube limit ≃ Wedge X (Fin k)
    intro X k hk
    have hk2 : 2 ≤ k := by omega
    let toFun : PuncturedCubeLimit X k → Wedge X (Fin k) :=
      fun p => {
        val := fun i => (p.comp (singletonProper hk2 i)).val ⟨i, rfl⟩
        at_most_one := by
          intro i j hi hj
          let P := pairProper hk i j
          have hsub_i : ∀ t, (singletonProper hk2 i).mem t → P.mem t := by
            intro t ht; left; exact ht
          have hsub_j : ∀ t, (singletonProper hk2 j).mem t → P.mem t := by
            intro t ht; right; exact ht
          have eq_i := p.compat (singletonProper hk2 i) P hsub_i i rfl
          have eq_j := p.compat (singletonProper hk2 j) P hsub_j j rfl
          have hi' : (p.comp P).val ⟨i, hsub_i i rfl⟩ ≠ X.pt := eq_i ▸ hi
          have hj' : (p.comp P).val ⟨j, hsub_j j rfl⟩ ≠ X.pt := eq_j ▸ hj
          have hsubeq := (p.comp P).at_most_one ⟨i, hsub_i i rfl⟩ ⟨j, hsub_j j rfl⟩ hi' hj'
          exact congrArg Subtype.val hsubeq
      }
    let invFun : Wedge X (Fin k) → PuncturedCubeLimit X k :=
      fun f => {
        comp := fun T => {
          val := fun i => f.val i.val
          at_most_one := by
            intro a b ha hb
            exact Subtype.ext (f.at_most_one a.val b.val ha hb)
        }
        compat := by
          intro S T hST i hi
          rfl
      }
    refine ⟨toFun, invFun, ?_, ?_⟩
    · intro p
      apply punctured_limit_ext
      intro T i hi
      have hsub : ∀ t, (singletonProper hk2 i).mem t → T.mem t := by
        intro t ht
        have : t = i := ht
        subst this
        exact hi
      exact p.compat (singletonProper hk2 i) T hsub i rfl
    · intro f
      apply wedge_ext
      intro i
      rfl
