import OMAStatements.S_gkat_finite_axioms_completeness

namespace GkatProof

open OMA.S_gkat_finite_axioms_completeness

/-! ### Part 1: Guarded-string language lemmas and soundness -/

private lemma firstAtom_append {T A : Type} (x y : GuardedString T A)
    (h : lastAtom x = firstAtom y) :
    firstAtom (x.1 ++ y.1, y.2) = firstAtom x := by
  rcases x with ⟨xs, α⟩
  cases xs with
  | nil =>
    simp [firstAtom, lastAtom] at h ⊢
    exact h.symm
  | cons hd tl =>
    simp [firstAtom]

private lemma mem_langSeq_iff {T A : Type} {X Y : Set (GuardedString T A)}
    {gs : GuardedString T A} :
    gs ∈ langSeq X Y ↔
      ∃ x ∈ X, ∃ y ∈ Y, lastAtom x = firstAtom y ∧ gs = (x.1 ++ y.1, y.2) :=
  Iff.rfl

private lemma langSeq_assoc {T A : Type} (X Y Z : Set (GuardedString T A)) :
    langSeq (langSeq X Y) Z = langSeq X (langSeq Y Z) := by
  ext gs
  constructor
  · rintro ⟨xy, ⟨x, hx, y, hy, hxy, rfl⟩, z, hz, hxyz, rfl⟩
    refine ⟨x, hx, (y.1 ++ z.1, z.2), ⟨y, hy, z, hz, hxyz, rfl⟩, ?_, ?_⟩
    · rw [firstAtom_append y z hxyz]
      exact hxy
    · simp [List.append_assoc]
  · rintro ⟨x, hx, yz, ⟨y, hy, z, hz, hyz, rfl⟩, hxyz, rfl⟩
    rw [firstAtom_append y z hyz] at hxyz
    refine ⟨(x.1 ++ y.1, y.2), ⟨x, hx, y, hy, hxyz, rfl⟩, z, hz, hyz, ?_⟩
    simp [List.append_assoc]

private lemma langSeq_test_left {T A : Type} (b : BExp T) (X : Set (GuardedString T A)) :
    langSeq (langTest b) X = { gs | evalB b (firstAtom gs) = true ∧ gs ∈ X } := by
  ext gs
  constructor
  · rintro ⟨x, ⟨hx1, hxb⟩, y, hy, hxy, rfl⟩
    rcases x with ⟨xs, α⟩
    simp at hx1
    subst hx1
    simp [lastAtom] at hxy
    simp [firstAtom, hxy] at hxb ⊢
    exact ⟨hxb, hy⟩
  · rintro ⟨hb, hgs⟩
    refine ⟨([], firstAtom gs), ⟨rfl, hb⟩, gs, hgs, rfl, ?_⟩
    cases gs
    rfl

private lemma langSeq_test_right {T A : Type} (X : Set (GuardedString T A)) (b : BExp T) :
    langSeq X (langTest b) = { gs | gs ∈ X ∧ evalB b (lastAtom gs) = true } := by
  ext gs
  constructor
  · rintro ⟨x, hx, y, ⟨hy1, hyb⟩, hxy, rfl⟩
    rcases y with ⟨ys, β⟩
    simp at hy1
    subst hy1
    simp [firstAtom, lastAtom] at hxy
    rcases x with ⟨xs, α⟩
    simp at hxy
    subst hxy
    simp [lastAtom]
    exact ⟨hx, hyb⟩
  · rintro ⟨hgs, hb⟩
    refine ⟨gs, hgs, ([], lastAtom gs), ⟨rfl, hb⟩, rfl, ?_⟩
    cases gs
    simp [lastAtom]

private lemma langSeq_mono {T A : Type} {X₁ X₂ Y₁ Y₂ : Set (GuardedString T A)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) : langSeq X₁ Y₁ ⊆ langSeq X₂ Y₂ := by
  rintro gs ⟨x, hx, y, hy, hxy, rfl⟩
  exact ⟨x, hX hx, y, hY hy, hxy, rfl⟩

private lemma langPow_mono {T A : Type} {X Y : Set (GuardedString T A)}
    (h : X ⊆ Y) : ∀ n, langPow X n ⊆ langPow Y n
  | 0 => fun _ hgs => hgs
  | n + 1 => langSeq_mono h (langPow_mono h n)

private lemma mem_L_loop_iff {T A : Type} (b : BExp T) (e : GExp T A)
    (gs : GuardedString T A) :
    gs ∈ L (.loop b e) ↔
      (∃ n : ℕ, gs ∈ langPow (langSeq (langTest b) (L e)) n) ∧
        evalB b (lastAtom gs) = false := by
  change gs ∈ langSeq (⋃ n : ℕ, langPow (langSeq (langTest b) (L e)) n) (langTest (.neg b)) ↔ _
  rw [langSeq_test_right]
  simp [evalB]

private lemma E_iff {T A : Type} (e : GExp T A) (α : Atom T) :
    ([], α) ∈ L e ↔ evalB (E e) α = true := by
  induction e generalizing α with
  | test b =>
    simp [L, langTest, E]
  | act p =>
    simp [L, E, evalB]
  | seq e f ihe ihf =>
    simp only [L, E, evalB, Bool.and_eq_true, ← ihe, ← ihf]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, heq⟩
      rcases x with ⟨xs, β⟩
      rcases y with ⟨ys, γ⟩
      simp at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      simp [lastAtom, firstAtom] at hxy
      subst hxy
      exact ⟨hx, hy⟩
    · rintro ⟨he, hf⟩
      exact ⟨([], α), he, ([], α), hf, rfl, rfl⟩
  | ite b e f ihe ihf =>
    simp only [L, E, evalB, Set.mem_ofPred_eq, firstAtom, ← ihe, ← ihf,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  | loop b e _ =>
    rw [mem_L_loop_iff]
    simp only [E, evalB, lastAtom, Bool.not_eq_true']
    constructor
    · exact fun h => h.2
    · intro hb
      exact ⟨⟨0, rfl⟩, hb⟩

private lemma L_w1_unroll {T A : Type} (b : BExp T) (e : GExp T A) :
    L (.loop b e) = L (.ite b (.seq e (.loop b e)) (.test .tt)) := by
  ext gs
  rw [mem_L_loop_iff]
  change _ ↔
    ((evalB b (firstAtom gs) = true ∧ gs ∈ langSeq (L e) (L (.loop b e))) ∨
     (evalB b (firstAtom gs) = false ∧ gs ∈ langTest .tt))
  constructor
  · rintro ⟨⟨n, hn⟩, hlast⟩
    cases n with
    | zero =>
      change gs.1 = [] at hn
      right
      rcases gs with ⟨xs, α⟩
      simp at hn
      subst hn
      exact ⟨hlast, rfl, rfl⟩
    | succ k =>
      rcases hn with ⟨x, hx, y, hy, hxy, rfl⟩
      rw [langSeq_test_left] at hx
      rcases hx with ⟨hbx, hxe⟩
      left
      refine ⟨?_, x, hxe, y, ?_, hxy, rfl⟩
      · rw [firstAtom_append x y hxy]
        exact hbx
      · rw [mem_L_loop_iff]
        exact ⟨⟨k, hy⟩, hlast⟩
  · rintro (⟨hb, x, hxe, y, hy, hxy, rfl⟩ | ⟨hb, hgs1, _⟩)
    · rw [mem_L_loop_iff] at hy
      rcases hy with ⟨⟨k, hyk⟩, hlast⟩
      rw [firstAtom_append x y hxy] at hb
      refine ⟨⟨k + 1, ?_⟩, hlast⟩
      refine ⟨x, ?_, y, hyk, hxy, rfl⟩
      rw [langSeq_test_left]
      exact ⟨hb, hxe⟩
    · refine ⟨⟨0, hgs1⟩, ?_⟩
      rcases gs with ⟨xs, α⟩
      simp at hgs1
      subst hgs1
      exact hb

private lemma L_w2_tight {T A : Type} (b c : BExp T) (e : GExp T A) :
    L (.loop b (.ite c e (.test .tt))) = L (.loop b (.seq (.test c) e)) := by
  let X₁ : Set (GuardedString T A) := langSeq (langTest b) (L (.ite c e (.test .tt)))
  let X₂ : Set (GuardedString T A) := langSeq (langTest b) (L (.seq (.test c) e))
  have hsub₂₁ : X₂ ⊆ X₁ := by
    intro gs hgs
    dsimp only [X₁, X₂] at hgs ⊢
    rw [langSeq_test_left] at hgs ⊢
    rcases hgs with ⟨hb, hce⟩
    change gs ∈ langSeq (langTest c) (L e) at hce
    rw [langSeq_test_left] at hce
    exact ⟨hb, Or.inl hce⟩
  have hsub₁₂ : ∀ n, langPow X₁ n ⊆ ⋃ m, langPow X₂ m := by
    intro n
    induction n with
    | zero =>
      intro gs hgs
      exact Set.mem_iUnion.mpr ⟨0, hgs⟩
    | succ k ih =>
      rintro gs ⟨x, hx, y, hy, hxy, rfl⟩
      rcases Set.mem_iUnion.mp (ih hy) with ⟨m, hym⟩
      dsimp only [X₁] at hx
      rw [langSeq_test_left] at hx
      rcases hx with ⟨hb, hcase⟩
      rcases hcase with ⟨hc, hxe⟩ | ⟨_, hxt⟩
      · refine Set.mem_iUnion.mpr ⟨m + 1, x, ?_, y, hym, hxy, rfl⟩
        dsimp only [X₂]
        rw [langSeq_test_left]
        refine ⟨hb, ?_⟩
        change x ∈ langSeq (langTest c) (L e)
        rw [langSeq_test_left]
        exact ⟨hc, hxe⟩
      · rcases hxt with ⟨hx1, _⟩
        rcases x with ⟨xs, α⟩
        simp at hx1
        subst hx1
        exact Set.mem_iUnion.mpr ⟨m, by simpa using hym⟩
  have hunion : (⋃ n, langPow X₁ n) = ⋃ n, langPow X₂ n := by
    ext gs
    constructor
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
      exact hsub₁₂ n hn
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, langPow_mono hsub₂₁ n hn⟩
  change langSeq (⋃ n, langPow X₁ n) (langTest (.neg b)) =
         langSeq (⋃ n, langPow X₂ n) (langTest (.neg b))
  rw [hunion]

private lemma L_u5_rdist {T A : Type} (b : BExp T) (e f g : GExp T A) :
    L (.seq (.ite b e f) g) = L (.ite b (.seq e g) (.seq f g)) := by
  ext gs
  simp only [L, mem_langSeq_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    rw [firstAtom_append x y hxy]
    rcases hx with ⟨hb, hxe⟩ | ⟨hb, hxf⟩
    · exact Or.inl ⟨hb, x, hxe, y, hy, hxy, rfl⟩
    · exact Or.inr ⟨hb, x, hxf, y, hy, hxy, rfl⟩
  · rintro (⟨hb, x, hxe, y, hy, hxy, rfl⟩ | ⟨hb, x, hxf, y, hy, hxy, rfl⟩)
    · rw [firstAtom_append x y hxy] at hb
      exact ⟨x, Or.inl ⟨hb, hxe⟩, y, hy, hxy, rfl⟩
    · rw [firstAtom_append x y hxy] at hb
      exact ⟨x, Or.inr ⟨hb, hxf⟩, y, hy, hxy, rfl⟩

private lemma L_s4_one_l {T A : Type} (e : GExp T A) :
    L (.seq (.test .tt) e) = L e := by
  change langSeq (langTest .tt) (L e) = L e
  rw [langSeq_test_left]
  ext gs
  simp [evalB]

private lemma L_ite_congr {T A : Type} {b₁ b₂ : BExp T} {e₁ e₂ f₁ f₂ : GExp T A}
    (hb : BEquiv b₁ b₂) (he : L e₁ = L e₂) (hf : L f₁ = L f₂) :
    L (.ite b₁ e₁ f₁) = L (.ite b₂ e₂ f₂) := by
  ext gs
  change ((evalB b₁ (firstAtom gs) = true ∧ gs ∈ L e₁) ∨
          (evalB b₁ (firstAtom gs) = false ∧ gs ∈ L f₁)) ↔
         ((evalB b₂ (firstAtom gs) = true ∧ gs ∈ L e₂) ∨
          (evalB b₂ (firstAtom gs) = false ∧ gs ∈ L f₂))
  rw [hb (firstAtom gs), he, hf]

private theorem soundness {T A : Type} {e f : GExp T A} (h : Deriv e f) : L e = L f := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | seq_congr _ _ ih1 ih2 => simp [L, ih1, ih2]
  | ite_congr hb _ _ ih1 ih2 => exact L_ite_congr hb ih1 ih2
  | @loop_congr b₁ b₂ e₁ e₂ hb _ ih =>
    have htb : (langTest b₁ : Set (GuardedString T A)) = langTest b₂ := by
      ext gs; simp [langTest, hb gs.2]
    have htnb : (langTest (.neg b₁) : Set (GuardedString T A)) = langTest (.neg b₂) := by
      ext gs; simp [langTest, evalB, hb gs.2]
    simp only [L, ih, htb, htnb]
  | ba_test hb =>
    ext gs
    simp [L, langTest, hb gs.2]
  | u1_idem b e =>
    ext gs
    simp only [L, Set.mem_ofPred_eq]
    cases evalB b (firstAtom gs) <;> simp
  | u2_comm b e f =>
    ext gs
    simp only [L, Set.mem_ofPred_eq, evalB]
    cases evalB b (firstAtom gs) <;> simp
  | u3_assoc b c e f g =>
    ext gs
    simp only [L, Set.mem_ofPred_eq, evalB]
    cases evalB b (firstAtom gs) <;> cases evalB c (firstAtom gs) <;> simp
  | u4_guard b e f =>
    ext gs
    change ((evalB b (firstAtom gs) = true ∧ gs ∈ L e) ∨
            (evalB b (firstAtom gs) = false ∧ gs ∈ L f)) ↔
           ((evalB b (firstAtom gs) = true ∧ gs ∈ langSeq (langTest b) (L e)) ∨
            (evalB b (firstAtom gs) = false ∧ gs ∈ L f))
    rw [langSeq_test_left]
    simp only [Set.mem_ofPred_eq]
    cases evalB b (firstAtom gs) <;> simp
  | u5_rdist b e f g => exact L_u5_rdist b e f g
  | s1_assoc e f g => exact langSeq_assoc (L e) (L f) (L g)
  | s2_zero_l e =>
    change langSeq (langTest .ff) (L e) = langTest .ff
    rw [langSeq_test_left]
    ext gs
    simp [langTest, evalB]
  | s3_zero_r e =>
    change langSeq (L e) (langTest .ff) = langTest .ff
    rw [langSeq_test_right]
    ext gs
    simp [langTest, evalB]
  | s4_one_l e => exact L_s4_one_l e
  | s5_one_r e =>
    change langSeq (L e) (langTest .tt) = L e
    rw [langSeq_test_right]
    ext gs
    simp [evalB]
  | s6_test_and b c =>
    change langSeq (langTest b) (langTest c) = langTest (.and b c)
    rw [langSeq_test_left]
    ext gs
    simp only [langTest, Set.mem_ofPred_eq, evalB, Bool.and_eq_true]
    constructor
    · rintro ⟨hb, h1, hc⟩
      rcases gs with ⟨xs, α⟩
      simp at h1
      subst h1
      exact ⟨rfl, hb, hc⟩
    · rintro ⟨h1, hb, hc⟩
      rcases gs with ⟨xs, α⟩
      simp at h1
      subst h1
      exact ⟨hb, rfl, hc⟩
  | s7_test_or b c =>
    ext gs
    simp only [L, langTest, Set.mem_ofPred_eq, evalB, Bool.or_eq_true]
    rcases gs with ⟨xs, α⟩
    cases xs with
    | nil =>
      simp only [firstAtom, true_and]
      cases evalB b α <;> simp
    | cons hd tl =>
      simp
  | w1_unroll b e => exact L_w1_unroll b e
  | w2_tight b c e => exact L_w2_tight b c e
  | @w3_unique b e f g _ _ ihg ihe =>
    have hEfalse : ∀ α : Atom T, evalB (E e) α = false := by
      intro α
      have hmem : (([], α) : GuardedString T A) ∈ L (.test (E e)) ↔
                  (([], α) : GuardedString T A) ∈ L (.test .ff) := by rw [ihe]
      simp [L, langTest, evalB] at hmem
      exact hmem
    have hpos : ∀ x ∈ L e, 0 < x.1.length := by
      intro x hx
      cases hxs : x.1 with
      | nil =>
        rcases x with ⟨xs, α⟩
        simp at hxs
        subst hxs
        have := (E_iff e α).mp hx
        rw [hEfalse α] at this
        cases this
      | cons _ _ => simp
    have hloop : L (.seq (.loop b e) f) = L (.ite b (.seq e (.seq (.loop b e) f)) f) := by
      calc
        L (.seq (.loop b e) f)
            = langSeq (L (.loop b e)) (L f) := rfl
        _ = langSeq (L (.ite b (.seq e (.loop b e)) (.test .tt))) (L f) := by
              rw [L_w1_unroll]
        _ = L (.ite b (.seq (.seq e (.loop b e)) f) (.seq (.test .tt) f)) :=
              L_u5_rdist b (.seq e (.loop b e)) (.test .tt) f
        _ = L (.ite b (.seq e (.seq (.loop b e) f)) f) :=
              L_ite_congr (fun _ => rfl)
                (langSeq_assoc (L e) (L (.loop b e)) (L f))
                (L_s4_one_l f)
    have hstrong : ∀ k : ℕ, ∀ gs : GuardedString T A, gs.1.length = k →
        (gs ∈ L g ↔ gs ∈ L (.seq (.loop b e) f)) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro gs hlen
        rw [ihg, hloop]
        change ((evalB b (firstAtom gs) = true ∧ gs ∈ L (.seq e g)) ∨
                (evalB b (firstAtom gs) = false ∧ gs ∈ L f)) ↔
               ((evalB b (firstAtom gs) = true ∧ gs ∈ L (.seq e (.seq (.loop b e) f))) ∨
                (evalB b (firstAtom gs) = false ∧ gs ∈ L f))
        cases hb : evalB b (firstAtom gs)
        · simp
        · simp only [Bool.true_eq_false, true_and, false_and, or_false]
          constructor
          · rintro ⟨x, hxe, y, hyg, hxy, rfl⟩
            have hxpos : 0 < x.1.length := hpos x hxe
            have hylt : y.1.length < k := by
              simp at hlen
              omega
            exact ⟨x, hxe, y, (ih y.1.length hylt y rfl).mp hyg, hxy, rfl⟩
          · rintro ⟨x, hxe, y, hyl, hxy, rfl⟩
            have hxpos : 0 < x.1.length := hpos x hxe
            have hylt : y.1.length < k := by
              simp at hlen
              omega
            exact ⟨x, hxe, y, (ih y.1.length hylt y rfl).mpr hyl, hxy, rfl⟩
    ext gs
    exact hstrong gs.1.length gs rfl

/-! ### Part 2: Derived GKAT laws and completeness for loop-free expressions -/

private lemma deriv_ite_tt_ff {T A : Type} (e : GExp T A) :
    Deriv (.ite .tt e (.test .ff)) e := by
  have h1 : Deriv (.ite .tt (.test .tt) (.test .ff) : GExp T A) (.test .tt) :=
    .trans (.s7_test_or .tt .ff) (.ba_test (fun _ => rfl))
  have h2 : Deriv (.seq (.ite .tt (.test .tt) (.test .ff)) e) (.ite .tt e (.test .ff)) :=
    .trans (.u5_rdist .tt (.test .tt) (.test .ff) e)
      (.ite_congr (fun _ => rfl) (.s4_one_l e) (.s2_zero_l e))
  have h3 : Deriv (.seq (.ite .tt (.test .tt) (.test .ff)) e) e :=
    .trans (.seq_congr h1 (.refl e)) (.s4_one_l e)
  exact .trans (.symm h2) h3

private lemma deriv_ite_tt {T A : Type} (e f : GExp T A) :
    Deriv (.ite .tt e f) e := by
  have h1 : Deriv (.ite .tt e f) (.ite (.neg .tt) f e) := .u2_comm .tt e f
  have h2 : Deriv (.ite (.neg .tt) f e) (.ite (.neg .tt) (.seq (.test (.neg .tt)) f) e) :=
    .u4_guard (.neg .tt) f e
  have h3 : Deriv (.ite (.neg .tt) (.seq (.test (.neg .tt)) f) e)
      (.ite (.neg .tt) (.seq (.test .ff) f) e) :=
    .ite_congr (fun _ => rfl) (.seq_congr (.ba_test (fun _ => rfl)) (.refl f)) (.refl e)
  have h4 : Deriv (.ite (.neg .tt) (.seq (.test .ff) f) e) (.ite (.neg .tt) (.test .ff) e) :=
    .ite_congr (fun _ => rfl) (.s2_zero_l f) (.refl e)
  have h5 : Deriv (.ite (.neg .tt) (.test .ff) e) (.ite (.neg (.neg .tt)) e (.test .ff)) :=
    .u2_comm (.neg .tt) (.test .ff) e
  have h6 : Deriv (.ite (.neg (.neg .tt)) e (.test .ff)) (.ite .tt e (.test .ff)) :=
    .ite_congr (fun _ => rfl) (.refl e) (.refl (.test .ff))
  exact .trans h1 (.trans h2 (.trans h3 (.trans h4 (.trans h5 (.trans h6 (deriv_ite_tt_ff e))))))

private lemma deriv_ite_ff {T A : Type} (e f : GExp T A) :
    Deriv (.ite .ff e f) f := by
  have h1 : Deriv (.ite .ff e f) (.ite (.neg .ff) f e) := .u2_comm .ff e f
  have h2 : Deriv (.ite (.neg .ff) f e) (.ite .tt f e) :=
    .ite_congr (fun _ => rfl) (.refl f) (.refl e)
  exact .trans h1 (.trans h2 (deriv_ite_tt f e))

private lemma deriv_test_seq {T A : Type} (c : BExp T) (e : GExp T A) :
    Deriv (.seq (.test c) e) (.ite c e (.test .ff)) := by
  have h1 : Deriv (.ite c (.test .tt) (.test .ff) : GExp T A) (.test c) :=
    .trans (.u4_guard c (.test .tt) (.test .ff))
      (.trans (.ite_congr (fun _ => rfl) (.s5_one_r (.test c)) (.refl (.test .ff)))
        (.trans (.s7_test_or c .ff)
          (.ba_test (fun α => by simp [evalB]))))
  exact .trans (.seq_congr (.symm h1) (.refl e))
    (.trans (.u5_rdist c (.test .tt) (.test .ff) e)
      (.ite_congr (fun _ => rfl) (.s4_one_l e) (.s2_zero_l e)))

private lemma deriv_ite_shadow {T A : Type} (c : BExp T) (X Y Z : GExp T A) :
    Deriv (.ite c X (.ite c Y Z)) (.ite c X Z) := by
  have h1 : Deriv (.ite c X (.ite c Y Z)) (.ite (.neg c) (.ite c Y Z) X) :=
    .u2_comm c X (.ite c Y Z)
  have h2 : Deriv (.ite (.neg c) (.ite c Y Z) X)
      (.ite (.and c (.neg c)) Y (.ite (.neg c) Z X)) :=
    .u3_assoc c (.neg c) Y Z X
  have h3 : Deriv (.ite (.and c (.neg c)) Y (.ite (.neg c) Z X))
      (.ite .ff Y (.ite (.neg c) Z X)) :=
    .ite_congr (fun α => by simp [evalB]) (.refl Y) (.refl _)
  have h4 : Deriv (.ite .ff Y (.ite (.neg c) Z X)) (.ite (.neg c) Z X) :=
    deriv_ite_ff Y (.ite (.neg c) Z X)
  have h5 : Deriv (.ite (.neg c) Z X) (.ite (.neg (.neg c)) X Z) :=
    .u2_comm (.neg c) Z X
  have h6 : Deriv (.ite (.neg (.neg c)) X Z) (.ite c X Z) :=
    .ite_congr (fun α => by simp [evalB]) (.refl X) (.refl Z)
  exact .trans h1 (.trans h2 (.trans h3 (.trans h4 (.trans h5 h6))))

private lemma deriv_test_ite_true {T A : Type} {b c : BExp T}
    (hbc : BEquiv (.and b c) c) (e₁ e₂ : GExp T A) :
    Deriv (.seq (.test c) (.ite b e₁ e₂)) (.seq (.test c) e₁) := by
  have h1 : Deriv (.seq (.test c) (.ite b e₁ e₂)) (.ite c (.ite b e₁ e₂) (.test .ff)) :=
    deriv_test_seq c (.ite b e₁ e₂)
  have h2 : Deriv (.ite c (.ite b e₁ e₂) (.test .ff))
      (.ite (.and b c) e₁ (.ite c e₂ (.test .ff))) :=
    .u3_assoc b c e₁ e₂ (.test .ff)
  have h3 : Deriv (.ite (.and b c) e₁ (.ite c e₂ (.test .ff)))
      (.ite c e₁ (.ite c e₂ (.test .ff))) :=
    .ite_congr hbc (.refl e₁) (.refl _)
  have h4 : Deriv (.ite c e₁ (.ite c e₂ (.test .ff))) (.ite c e₁ (.test .ff)) :=
    deriv_ite_shadow c e₁ e₂ (.test .ff)
  exact .trans h1 (.trans h2 (.trans h3 (.trans h4 (.symm (deriv_test_seq c e₁)))))

private lemma deriv_test_ite_false {T A : Type} {b c : BExp T}
    (hbc : BEquiv (.and b c) .ff) (e₁ e₂ : GExp T A) :
    Deriv (.seq (.test c) (.ite b e₁ e₂)) (.seq (.test c) e₂) := by
  have h1 : Deriv (.seq (.test c) (.ite b e₁ e₂)) (.ite c (.ite b e₁ e₂) (.test .ff)) :=
    deriv_test_seq c (.ite b e₁ e₂)
  have h2 : Deriv (.ite c (.ite b e₁ e₂) (.test .ff))
      (.ite (.and b c) e₁ (.ite c e₂ (.test .ff))) :=
    .u3_assoc b c e₁ e₂ (.test .ff)
  have h3 : Deriv (.ite (.and b c) e₁ (.ite c e₂ (.test .ff)))
      (.ite .ff e₁ (.ite c e₂ (.test .ff))) :=
    .ite_congr hbc (.refl e₁) (.refl _)
  have h4 : Deriv (.ite .ff e₁ (.ite c e₂ (.test .ff))) (.ite c e₂ (.test .ff)) :=
    deriv_ite_ff e₁ (.ite c e₂ (.test .ff))
  exact .trans h1 (.trans h2 (.trans h3 (.trans h4 (.symm (deriv_test_seq c e₂)))))

private lemma deriv_test_or_seq {T A : Type} (b₁ b₂ : BExp T) (e : GExp T A) :
    Deriv (.seq (.test (.or b₁ b₂)) e)
      (.ite b₁ (.seq (.test b₁) e) (.seq (.test b₂) e)) :=
  .trans (.seq_congr (.symm (.s7_test_or b₁ b₂)) (.refl e))
    (.u5_rdist b₁ (.test b₁) (.test b₂) e)

/-! ### Atom formulas and atomic expansion -/

private def atomExpAux {T : Type} (α : Atom T) : List T → BExp T
  | [] => .tt
  | t :: ts => .and (if α t then .var t else .neg (.var t)) (atomExpAux α ts)

private lemma evalB_atomExpAux {T : Type} (α β : Atom T) (ts : List T) :
    evalB (atomExpAux α ts) β = true ↔ ∀ t ∈ ts, β t = α t := by
  induction ts with
  | nil => simp [atomExpAux, evalB]
  | cons t ts ih =>
    simp only [atomExpAux, evalB, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨ht, hts⟩
      refine ⟨?_, hts⟩
      cases h : α t
      · simp [h, evalB] at ht
        exact ht
      · simp [h, evalB] at ht
        exact ht
    · rintro ⟨ht, hts⟩
      refine ⟨?_, hts⟩
      cases h : α t
      · simp [h, evalB, ht]
      · simp [h, evalB, ht]

private noncomputable def atomExp {T : Type} [Fintype T] (α : Atom T) : BExp T :=
  atomExpAux α (Finset.univ : Finset T).toList

private lemma evalB_atomExp_iff {T : Type} [Fintype T] (α β : Atom T) :
    evalB (atomExp α) β = true ↔ β = α := by
  unfold atomExp
  rw [evalB_atomExpAux]
  constructor
  · intro h
    funext t
    exact h t (Finset.mem_toList.mpr (Finset.mem_univ t))
  · rintro rfl t _
    rfl

private lemma evalB_atomExp_self {T : Type} [Fintype T] (α : Atom T) :
    evalB (atomExp α) α = true :=
  (evalB_atomExp_iff α α).mpr rfl

private lemma evalB_atomExp_ne {T : Type} [Fintype T] {α β : Atom T} (h : β ≠ α) :
    evalB (atomExp α) β = false := by
  cases hval : evalB (atomExp α) β
  · rfl
  · exact absurd ((evalB_atomExp_iff α β).mp hval) h

private lemma bequiv_and_atomExp_true {T : Type} [Fintype T] {b : BExp T} {α : Atom T}
    (hb : evalB b α = true) : BEquiv (.and b (atomExp α)) (atomExp α) := by
  intro β
  simp only [evalB]
  by_cases h : β = α
  · subst h
    simp [hb, evalB_atomExp_self]
  · simp [evalB_atomExp_ne h]

private lemma bequiv_and_atomExp_false {T : Type} [Fintype T] {b : BExp T} {α : Atom T}
    (hb : evalB b α = false) : BEquiv (.and b (atomExp α)) .ff := by
  intro β
  simp only [evalB]
  by_cases h : β = α
  · subst h
    simp [hb]
  · simp [evalB_atomExp_ne h]

private lemma bequiv_atomExp_and_true {T : Type} [Fintype T] {b : BExp T} {α : Atom T}
    (hb : evalB b α = true) : BEquiv (.and (atomExp α) b) (atomExp α) := by
  intro β
  simp only [evalB]
  by_cases h : β = α
  · subst h
    simp [hb, evalB_atomExp_self]
  · simp [evalB_atomExp_ne h]

private lemma bequiv_atomExp_and_false {T : Type} [Fintype T] {b : BExp T} {α : Atom T}
    (hb : evalB b α = false) : BEquiv (.and (atomExp α) b) .ff := by
  intro β
  simp only [evalB]
  by_cases h : β = α
  · subst h
    simp [hb]
  · simp [evalB_atomExp_ne h]

private noncomputable def disjList {T : Type} [Fintype T] : List (Atom T) → BExp T
  | [] => .ff
  | α :: l => .or (atomExp α) (disjList l)

private lemma evalB_disjList {T : Type} [Fintype T] (l : List (Atom T)) (β : Atom T) :
    evalB (disjList l) β = true ↔ β ∈ l := by
  induction l with
  | nil => simp [disjList, evalB]
  | cons α l ih =>
    simp [disjList, evalB, ih, evalB_atomExp_iff]

private noncomputable def ofAtoms {T A : Type} [Fintype T] :
    List (Atom T) → (Atom T → GExp T A) → GExp T A
  | [], _ => .test .ff
  | α :: l, f => .ite (atomExp α) (f α) (ofAtoms l f)

private lemma deriv_ofAtoms_congr {T A : Type} [Fintype T] (l : List (Atom T))
    {f g : Atom T → GExp T A} (h : ∀ α, Deriv (f α) (g α)) :
    Deriv (ofAtoms l f) (ofAtoms l g) := by
  induction l with
  | nil => exact .refl _
  | cons α l ih => exact .ite_congr (fun _ => rfl) (h α) ih

private lemma deriv_expand_list {T A : Type} [Fintype T] (l : List (Atom T)) (e : GExp T A) :
    Deriv (.seq (.test (disjList l)) e)
      (ofAtoms l (fun α => .seq (.test (atomExp α)) e)) := by
  induction l with
  | nil => exact .s2_zero_l e
  | cons α l ih =>
    exact .trans (deriv_test_or_seq (atomExp α) (disjList l) e)
      (.ite_congr (fun _ => rfl) (.refl _) ih)

private lemma deriv_of_all_atoms {T A : Type} [Fintype T] {e f : GExp T A}
    (h : ∀ α : Atom T, Deriv (.seq (.test (atomExp α)) e) (.seq (.test (atomExp α)) f)) :
    Deriv e f := by
  classical
  let l : List (Atom T) := (Finset.univ : Finset (Atom T)).toList
  have hdisj : BEquiv .tt (disjList l) := by
    intro β
    symm
    exact (evalB_disjList l β).mpr (Finset.mem_toList.mpr (Finset.mem_univ β))
  have he : Deriv e (ofAtoms l (fun α => .seq (.test (atomExp α)) e)) :=
    .trans (.symm (.s4_one_l e))
      (.trans (.seq_congr (.ba_test hdisj) (.refl e))
        (deriv_expand_list l e))
  have hf : Deriv f (ofAtoms l (fun α => .seq (.test (atomExp α)) f)) :=
    .trans (.symm (.s4_one_l f))
      (.trans (.seq_congr (.ba_test hdisj) (.refl f))
        (deriv_expand_list l f))
  exact .trans he (.trans (deriv_ofAtoms_congr l h) (.symm hf))

/-! ### Action depth and head normal form -/

private def depth {T A : Type} : GExp T A → ℕ
  | .test _ => 0
  | .act _ => 1
  | .seq e f => depth e + depth f
  | .ite _ e f => max (depth e) (depth f)
  | .loop _ _ => 0

private inductive HeadNF {T A : Type} [Fintype T] (α : Atom T) (e : GExp T A) : Prop where
  | fail : Deriv (.seq (.test (atomExp α)) e) (.test .ff) → HeadNF α e
  | skip : Deriv (.seq (.test (atomExp α)) e) (.test (atomExp α)) → HeadNF α e
  | step (p : A) (e' : GExp T A) :
      IsLoopFree e' → depth e' < depth e →
      Deriv (.seq (.test (atomExp α)) e) (.seq (.test (atomExp α)) (.seq (.act p) e')) →
      HeadNF α e

private lemma head_nf {T A : Type} [Fintype T] (e : GExp T A) (he : IsLoopFree e) (α : Atom T) :
    HeadNF α e := by
  induction e with
  | test b =>
    cases hb : evalB b α
    · exact .fail (.trans (.s6_test_and (atomExp α) b)
        (.ba_test (bequiv_atomExp_and_false hb)))
    · exact .skip (.trans (.s6_test_and (atomExp α) b)
        (.ba_test (bequiv_atomExp_and_true hb)))
  | act p =>
    exact .step p (.test .tt) trivial (by simp [depth])
      (.seq_congr (.refl _) (.symm (.s5_one_r (.act p))))
  | seq e₁ e₂ ih₁ ih₂ =>
    rcases he with ⟨he₁, he₂⟩
    rcases ih₁ he₁ with hfail | hskip | ⟨p, e₁', he₁', hlt, hstep⟩
    · refine .fail ?_
      exact .trans (.symm (.s1_assoc (.test (atomExp α)) e₁ e₂))
        (.trans (.seq_congr hfail (.refl e₂)) (.s2_zero_l e₂))
    · have hred : Deriv (.seq (.test (atomExp α)) (.seq e₁ e₂))
          (.seq (.test (atomExp α)) e₂) :=
        .trans (.symm (.s1_assoc (.test (atomExp α)) e₁ e₂))
          (.seq_congr hskip (.refl e₂))
      rcases ih₂ he₂ with hfail₂ | hskip₂ | ⟨p, e₂', he₂', hlt₂, hstep₂⟩
      · exact .fail (.trans hred hfail₂)
      · exact .skip (.trans hred hskip₂)
      · exact .step p e₂' he₂' (by simp [depth]; omega) (.trans hred hstep₂)
    · refine .step p (.seq e₁' e₂) ⟨he₁', he₂⟩ (by simp [depth]; omega) ?_
      exact .trans (.symm (.s1_assoc (.test (atomExp α)) e₁ e₂))
        (.trans (.seq_congr hstep (.refl e₂))
          (.trans (.s1_assoc (.test (atomExp α)) (.seq (.act p) e₁') e₂)
            (.seq_congr (.refl _) (.s1_assoc (.act p) e₁' e₂))))
  | ite b e₁ e₂ ih₁ ih₂ =>
    rcases he with ⟨he₁, he₂⟩
    cases hb : evalB b α
    · have hred : Deriv (.seq (.test (atomExp α)) (.ite b e₁ e₂))
          (.seq (.test (atomExp α)) e₂) :=
        deriv_test_ite_false (bequiv_and_atomExp_false hb) e₁ e₂
      rcases ih₂ he₂ with hfail | hskip | ⟨p, e₂', he₂', hlt, hstep⟩
      · exact .fail (.trans hred hfail)
      · exact .skip (.trans hred hskip)
      · exact .step p e₂' he₂' (by simp [depth]; omega) (.trans hred hstep)
    · have hred : Deriv (.seq (.test (atomExp α)) (.ite b e₁ e₂))
          (.seq (.test (atomExp α)) e₁) :=
        deriv_test_ite_true (bequiv_and_atomExp_true hb) e₁ e₂
      rcases ih₁ he₁ with hfail | hskip | ⟨p, e₁', he₁', hlt, hstep⟩
      · exact .fail (.trans hred hfail)
      · exact .skip (.trans hred hskip)
      · exact .step p e₁' he₁' (by simp [depth]; omega) (.trans hred hstep)
  | loop _ _ =>
    exact False.elim he

/-! ### Semantic signatures of head normal forms -/

private lemma L_test_ff {T A : Type} : (L (.test .ff) : Set (GuardedString T A)) = ∅ := by
  ext gs
  simp [L, langTest, evalB]

private lemma mem_L_test_atomExp {T A : Type} [Fintype T] (α : Atom T)
    (gs : GuardedString T A) :
    gs ∈ L (.test (atomExp α)) ↔ gs = ([], α) := by
  rcases gs with ⟨xs, β⟩
  simp [L, langTest, evalB_atomExp_iff]

private lemma mem_L_step {T A : Type} [Fintype T] (α : Atom T) (p : A) (e' : GExp T A)
    (gs : GuardedString T A) :
    gs ∈ L (.seq (.test (atomExp α)) (.seq (.act p) e')) ↔
      ∃ y ∈ L e', gs = ((α, p) :: y.1, y.2) := by
  change gs ∈ langSeq (langTest (atomExp α)) (langSeq (L (.act p)) (L e')) ↔ _
  rw [langSeq_test_left]
  simp only [Set.mem_ofPred_eq, evalB_atomExp_iff, mem_langSeq_iff, L]
  constructor
  · rintro ⟨hfa, x, ⟨γ, β, rfl⟩, y, hy, hxy, rfl⟩
    simp [firstAtom] at hfa
    subst hfa
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨rfl, ([(α, p)], firstAtom y), ⟨α, firstAtom y, rfl⟩, y, hy, rfl, rfl⟩

/-! ### Completeness for loop-free GKAT -/

private inductive PrunedNF {T A : Type} [Fintype T] (α : Atom T) (e : GExp T A) : Prop where
  | fail : Deriv (.seq (.test (atomExp α)) e) (.test .ff) → PrunedNF α e
  | skip : Deriv (.seq (.test (atomExp α)) e) (.test (atomExp α)) → PrunedNF α e
  | step (p : A) (e' : GExp T A) :
      IsLoopFree e' → depth e' < depth e → (L e').Nonempty →
      Deriv (.seq (.test (atomExp α)) e) (.seq (.test (atomExp α)) (.seq (.act p) e')) →
      PrunedNF α e

private theorem completeness_aux {T A : Type} [Fintype T] :
    ∀ n : ℕ, ∀ e f : GExp T A, depth e + depth f = n →
      IsLoopFree e → IsLoopFree f → L e = L f → Deriv e f := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e f hdepth he hf hL
    have prune : ∀ (g : GExp T A), IsLoopFree g → depth g ≤ n → ∀ α : Atom T, PrunedNF α g := by
      intro g hg hgd α
      rcases head_nf g hg α with hfail | hskip | ⟨p, g', hg', hlt, hstep⟩
      · exact .fail hfail
      · exact .skip hskip
      · by_cases hne : (L g').Nonempty
        · exact .step p g' hg' hlt hne hstep
        · have hempty : L g' = L (.test .ff) := by
            rw [Set.not_nonempty_iff_eq_empty.mp hne, L_test_ff]
          have hderiv0 : Deriv g' (.test .ff) :=
            ih (depth g' + depth (.test .ff)) (by simp [depth]; omega)
              g' (.test .ff) rfl hg' trivial hempty
          refine .fail ?_
          exact .trans hstep
            (.trans (.seq_congr (.refl _) (.seq_congr (.refl _) hderiv0))
              (.trans (.seq_congr (.refl _) (.s3_zero_r (.act p)))
                (.s3_zero_r (.test (atomExp α)))))
    have hbranch : ∀ α : Atom T,
        Deriv (.seq (.test (atomExp α)) e) (.seq (.test (atomExp α)) f) := by
      intro α
      have hLα : L (.seq (.test (atomExp α)) e) = L (.seq (.test (atomExp α)) f) := by
        simp [L, hL]
      rcases prune e he (by omega) α with he_fail | he_skip | ⟨p₁, e', he', hlte, hne_e, he_step⟩ <;>
      rcases prune f hf (by omega) α with hf_fail | hf_skip | ⟨p₂, f', hf', hltf, hne_f, hf_step⟩
      · exact .trans he_fail (.symm hf_fail)
      · have hEq : (L (.test .ff) : Set (GuardedString T A)) = L (.test (atomExp α)) := by
          rw [← soundness he_fail, hLα, soundness hf_skip]
        have hmem : (([], α) : GuardedString T A) ∈ L (.test .ff) := by
          rw [hEq, mem_L_test_atomExp]
        rw [L_test_ff] at hmem
        exact False.elim hmem
      · have hEq : (L (.test .ff) : Set (GuardedString T A)) =
            L (.seq (.test (atomExp α)) (.seq (.act p₂) f')) := by
          rw [← soundness he_fail, hLα, soundness hf_step]
        rcases hne_f with ⟨y, hy⟩
        have hmem : ((α, p₂) :: y.1, y.2) ∈ (L (.test .ff) : Set (GuardedString T A)) := by
          rw [hEq, mem_L_step]
          exact ⟨y, hy, rfl⟩
        rw [L_test_ff] at hmem
        exact False.elim hmem
      · have hEq : (L (.test (atomExp α)) : Set (GuardedString T A)) = L (.test .ff) := by
          rw [← soundness he_skip, hLα, soundness hf_fail]
        have hmem : (([], α) : GuardedString T A) ∈ L (.test .ff) := by
          rw [← hEq, mem_L_test_atomExp]
        rw [L_test_ff] at hmem
        exact False.elim hmem
      · exact .trans he_skip (.symm hf_skip)
      · have hEq : (L (.test (atomExp α)) : Set (GuardedString T A)) =
            L (.seq (.test (atomExp α)) (.seq (.act p₂) f')) := by
          rw [← soundness he_skip, hLα, soundness hf_step]
        have hmem : (([], α) : GuardedString T A) ∈
            L (.seq (.test (atomExp α)) (.seq (.act p₂) f')) := by
          rw [← hEq, mem_L_test_atomExp]
        rw [mem_L_step] at hmem
        rcases hmem with ⟨_, _, hcon⟩
        cases hcon
      · have hEq : L (.seq (.test (atomExp α)) (.seq (.act p₁) e')) =
            (L (.test .ff) : Set (GuardedString T A)) := by
          rw [← soundness he_step, hLα, soundness hf_fail]
        rcases hne_e with ⟨y, hy⟩
        have hmem : ((α, p₁) :: y.1, y.2) ∈ (L (.test .ff) : Set (GuardedString T A)) := by
          rw [← hEq, mem_L_step]
          exact ⟨y, hy, rfl⟩
        rw [L_test_ff] at hmem
        exact False.elim hmem
      · have hEq : L (.seq (.test (atomExp α)) (.seq (.act p₁) e')) =
            (L (.test (atomExp α)) : Set (GuardedString T A)) := by
          rw [← soundness he_step, hLα, soundness hf_skip]
        have hmem : (([], α) : GuardedString T A) ∈
            L (.seq (.test (atomExp α)) (.seq (.act p₁) e')) := by
          rw [hEq, mem_L_test_atomExp]
        rw [mem_L_step] at hmem
        rcases hmem with ⟨_, _, hcon⟩
        cases hcon
      · have hEq : L (.seq (.test (atomExp α)) (.seq (.act p₁) e')) =
            L (.seq (.test (atomExp α)) (.seq (.act p₂) f')) := by
          rw [← soundness he_step, hLα, soundness hf_step]
        have hp : p₁ = p₂ := by
          rcases hne_e with ⟨y, hy⟩
          have hmem : ((α, p₁) :: y.1, y.2) ∈
              L (.seq (.test (atomExp α)) (.seq (.act p₂) f')) := by
            rw [← hEq, mem_L_step]
            exact ⟨y, hy, rfl⟩
          rw [mem_L_step] at hmem
          rcases hmem with ⟨z, _, hzz⟩
          exact (Prod.mk.inj (List.cons.inj (Prod.mk.inj hzz).1).1).2
        subst hp
        have hL' : L e' = L f' := by
          ext y
          have hiff : ((α, p₁) :: y.1, y.2) ∈
              L (.seq (.test (atomExp α)) (.seq (.act p₁) e')) ↔
            ((α, p₁) :: y.1, y.2) ∈
              L (.seq (.test (atomExp α)) (.seq (.act p₁) f')) := by
            rw [hEq]
          rw [mem_L_step, mem_L_step] at hiff
          constructor
          · intro hy
            rcases hiff.mp ⟨y, hy, rfl⟩ with ⟨z, hz, hzz⟩
            have hz1 : y.1 = z.1 := (List.cons.inj (Prod.mk.inj hzz).1).2
            have hz2 : y.2 = z.2 := (Prod.mk.inj hzz).2
            have hyz : y = z := Prod.ext hz1 hz2
            rwa [hyz]
          · intro hy
            rcases hiff.mpr ⟨y, hy, rfl⟩ with ⟨z, hz, hzz⟩
            have hz1 : y.1 = z.1 := (List.cons.inj (Prod.mk.inj hzz).1).2
            have hz2 : y.2 = z.2 := (Prod.mk.inj hzz).2
            have hyz : y = z := Prod.ext hz1 hz2
            rwa [hyz]
        have hderiv' : Deriv e' f' :=
          ih (depth e' + depth f') (by omega) e' f' rfl he' hf' hL'
        exact .trans he_step
          (.trans (.seq_congr (.refl _) (.seq_congr (.refl _) hderiv'))
            (.symm hf_step))
    exact deriv_of_all_atoms hbranch

private theorem main_proved :
    (∀ {T A : Type} (e f : GExp T A), Deriv e f → L e = L f) ∧
    (∀ {T A : Type} [Fintype T] (e f : GExp T A),
      IsLoopFree e → IsLoopFree f → L e = L f → Deriv e f) :=
  ⟨fun _ _ h => soundness h,
   fun e f he hf hL => completeness_aux (depth e + depth f) e f rfl he hf hL⟩

end GkatProof

theorem OMA.solution : type_of% @OMA.S_gkat_finite_axioms_completeness.main :=
  GkatProof.main_proved
