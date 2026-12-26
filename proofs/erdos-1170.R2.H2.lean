import OMAReductions.R_erdos_1170_R2

-- Credit: @GusEllerm

/-!
# Downward monotonicity of the internal arrow relation `ω₂ → (α)²₂`

Fix a model `E` of ZFC with `ω`, `ω₁`, `ω₂`. Assume `ω₂ → (β)²₂` holds in `E` for every `β`
with `ω₁ ∈ β ∈ ω₂`. Let `α ∈ ω₂`.

* The successor `s = ω₁ ∪ {ω₁}` lies in `ω₂`. The ordinal `ω₂` contains `ω₁`, so `s ∈ ω₂` or
  `s = ω₂` (least element of `ω₂ \ s`, by Separation and Foundation). The second case is
  impossible: inside the model, `∅ ↦ ω₁`, `n + 1 ↦ n` (for `n ∈ ω`) and `x ↦ x` otherwise is a
  bijection from `ω₁` onto `s` (built with Replacement), and `ω₂` is a cardinal.
* If `ω₁ ∈ α`, take `β = α`. Otherwise `α ∈ s`, and we take `β = s`.
* From `ω₂ → (β)²₂` and `α ∈ β`, restrict the homogeneous set and its order isomorphism to the
  initial segment indexed by `α` (two more uses of Separation).
-/

open FirstOrder FirstOrder.Language

namespace OMA.E1170T
open OMA.S_erdos_1170

/-- Atomic membership between two variables. -/
def mm {n k : ℕ} (a b : Fin n ⊕ Fin k) : setLanguage.BoundedFormula (Fin n) k :=
  Relations.boundedFormula₂ (show setLanguage.Relations 2 from MembershipSymbol.mem)
    (Term.var a) (Term.var b)

/-- Equality between two variables. -/
def ee {n k : ℕ} (a b : Fin n ⊕ Fin k) : setLanguage.BoundedFormula (Fin n) k :=
  Term.bdEqual (Term.var a) (Term.var b)

theorem realize_mm (E : Membership) {n k : ℕ} (a b : Fin n ⊕ Fin k) (v : Fin n → ℕ)
    (xs : Fin k → ℕ) :
    @BoundedFormula.Realize setLanguage ℕ (setStructure E) (Fin n) k (mm a b) v xs ↔
      E (Sum.elim v xs a) (Sum.elim v xs b) := Iff.rfl

theorem realize_ee (E : Membership) {n k : ℕ} (a b : Fin n ⊕ Fin k) (v : Fin n → ℕ)
    (xs : Fin k → ℕ) :
    @BoundedFormula.Realize setLanguage ℕ (setStructure E) (Fin n) k (ee a b) v xs ↔
      Sum.elim v xs a = Sum.elim v xs b := Iff.rfl

/-! ## The formulas used with Separation and Replacement -/

/-- `x ∉ s` (variables `x, s`). -/
def φc : setLanguage.Formula (Fin 2) := ∼ (mm (Sum.inl 0) (Sum.inl 1))

theorem sat_c (E : Membership) (x s : ℕ) :
    Satisfies E φc (Fin.cons x (fun _ : Fin 1 => s)) ↔ ¬ E x s := Iff.rfl

/-- `x = ∅ ∨ ∃ m ∈ w, x = m ∪ {m}` (variables `x, w`). -/
def φi : setLanguage.Formula (Fin 2) :=
  (∀' ∼ (mm (Sum.inr 0) (Sum.inl 0))) ⊔
    ∃' (mm (Sum.inr 0) (Sum.inl 1) ⊓
      ∀' ((mm (Sum.inr 1) (Sum.inl 0)).iff
        (mm (Sum.inr 1) (Sum.inr 0) ⊔ ee (Sum.inr 1) (Sum.inr 0))))

theorem sat_i (E : Membership) (x w : ℕ) :
    Satisfies E φi (Fin.cons x (fun _ : Fin 1 => w)) ↔
      ((∀ z, ¬ E z x) ∨ ∃ m, E m w ∧ ∀ z, (E z x ↔ E z m ∨ z = m)) := by
  simp only [Satisfies, φi, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, realize_mm, realize_ee,
    Sum.elim_inl, Sum.elim_inr]
  rfl

/-- `∃ i ∈ α, (i, x) ∈ f` (variables `x, α, f`). -/
def φh : setLanguage.Formula (Fin 3) :=
  ∃' (mm (Sum.inr 0) (Sum.inl 1) ⊓
    ∃' (mm (Sum.inr 1) (Sum.inl 2) ⊓
      ∃' ∃' ((∀' (mm (Sum.inr 4) (Sum.inr 2)).iff
              (ee (Sum.inr 4) (Sum.inr 0) ⊔ ee (Sum.inr 4) (Sum.inr 0))) ⊓
            ((∀' (mm (Sum.inr 4) (Sum.inr 3)).iff
              (ee (Sum.inr 4) (Sum.inr 0) ⊔ ee (Sum.inr 4) (Sum.inl 0))) ⊓
             (∀' (mm (Sum.inr 4) (Sum.inr 1)).iff
              (ee (Sum.inr 4) (Sum.inr 2) ⊔ ee (Sum.inr 4) (Sum.inr 3)))))))

theorem sat_h (E : Membership) (x α f : ℕ) :
    Satisfies E φh (Fin.cons x ![α, f]) ↔ ∃ i, E i α ∧ GraphValue E f i x := by
  simp only [Satisfies, φh, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, realize_mm, realize_ee,
    Sum.elim_inl, Sum.elim_inr]
  rfl

/-- `∃ i ∈ α, ∃ x, p = (i, x)` (variables `p, α`). -/
def φf : setLanguage.Formula (Fin 2) :=
  ∃' (mm (Sum.inr 0) (Sum.inl 1) ⊓
    ∃' ∃' ∃' ((∀' (mm (Sum.inr 4) (Sum.inr 2)).iff
              (ee (Sum.inr 4) (Sum.inr 0) ⊔ ee (Sum.inr 4) (Sum.inr 0))) ⊓
            ((∀' (mm (Sum.inr 4) (Sum.inr 3)).iff
              (ee (Sum.inr 4) (Sum.inr 0) ⊔ ee (Sum.inr 4) (Sum.inr 1))) ⊓
             (∀' (mm (Sum.inr 4) (Sum.inl 0)).iff
              (ee (Sum.inr 4) (Sum.inr 2) ⊔ ee (Sum.inr 4) (Sum.inr 3))))))

theorem sat_f (E : Membership) (p α : ℕ) :
    Satisfies E φf (Fin.cons p (fun _ : Fin 1 => α)) ↔
      ∃ i, E i α ∧ ∃ x, IsOrderedPair E p i x := by
  simp only [Satisfies, φf, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, realize_mm, realize_ee,
    Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The value at `x` of the bijection `ω₁ → ω₁ ∪ {ω₁}`. -/
def gv (E : Membership) (ω ω₁ x w : ℕ) : Prop :=
  ((∀ z, ¬ E z x) ∧ w = ω₁) ∨
    ((∃ n, E n ω ∧ IsSuccessor E x n ∧ w = n) ∨
      (¬ (∀ z, ¬ E z x) ∧ ¬ (∃ n, E n ω ∧ IsSuccessor E x n) ∧ w = x))

/-- `y = (x, w)` with `w = g x` (variables `x, y, ω, ω₁`). -/
def φg : setLanguage.Formula (Fin 4) :=
  ∃' ∃' ∃' ((∀' (mm (Sum.inr 3) (Sum.inr 1)).iff
              (ee (Sum.inr 3) (Sum.inl 0) ⊔ ee (Sum.inr 3) (Sum.inl 0))) ⊓
            ((∀' (mm (Sum.inr 3) (Sum.inr 2)).iff
              (ee (Sum.inr 3) (Sum.inl 0) ⊔ ee (Sum.inr 3) (Sum.inr 0))) ⊓
             ((∀' (mm (Sum.inr 3) (Sum.inl 1)).iff
              (ee (Sum.inr 3) (Sum.inr 1) ⊔ ee (Sum.inr 3) (Sum.inr 2))) ⊓
              (((∀' ∼ (mm (Sum.inr 3) (Sum.inl 0))) ⊓ ee (Sum.inr 0) (Sum.inl 3)) ⊔
               ((∃' (mm (Sum.inr 3) (Sum.inl 2) ⊓
                  ((∀' (mm (Sum.inr 4) (Sum.inl 0)).iff
                    (mm (Sum.inr 4) (Sum.inr 3) ⊔ ee (Sum.inr 4) (Sum.inr 3))) ⊓
                   ee (Sum.inr 0) (Sum.inr 3)))) ⊔
                (∼ (∀' ∼ (mm (Sum.inr 3) (Sum.inl 0))) ⊓
                 (∼ (∃' (mm (Sum.inr 3) (Sum.inl 2) ⊓
                    ∀' (mm (Sum.inr 4) (Sum.inl 0)).iff
                      (mm (Sum.inr 4) (Sum.inr 3) ⊔ ee (Sum.inr 4) (Sum.inr 3)))) ⊓
                  ee (Sum.inr 0) (Sum.inl 0))))))))

theorem sat_g (E : Membership) (x y ω ω₁ : ℕ) :
    Satisfies E φg (Fin.cons x (Fin.cons y ![ω, ω₁])) ↔
      ∃ w l r, IsPair E l x x ∧ IsPair E r x w ∧ IsPair E y l r ∧ gv E ω ω₁ x w := by
  simp only [Satisfies, φg, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_iff, realize_mm, realize_ee,
    Sum.elim_inl, Sum.elim_inr]
  rfl

theorem sat_g' (E : Membership) (x y ω ω₁ : ℕ) :
    Satisfies E φg (Fin.cons x (Fin.cons y ![ω, ω₁])) ↔
      ∃ w, IsOrderedPair E y x w ∧ gv E ω ω₁ x w := by
  rw [sat_g]
  constructor
  · rintro ⟨w, l, r, h1, h2, h3, h4⟩
    exact ⟨w, ⟨l, r, h1, h2, h3⟩, h4⟩
  · rintro ⟨w, ⟨l, r, h1, h2, h3⟩, h4⟩
    exact ⟨w, l, r, h1, h2, h3, h4⟩

/-! ## Elementary set theory inside the model -/

section
variable {E : Membership}

theorem irrefl (hz : ModelsZFC E) (x : ℕ) : ¬ E x x := by
  obtain ⟨-, -, hpair, -, -, -, hfound, -⟩ := hz
  intro hxx
  obtain ⟨p, hp⟩ := hpair x x
  obtain ⟨y, hy, hmin⟩ := hfound p ⟨x, (hp x).2 (Or.inl rfl)⟩
  have hyx : y = x := by rcases (hp y).1 hy with h | h <;> exact h
  rw [hyx] at hy hmin
  exact hmin x hy hxx

theorem asym (hz : ModelsZFC E) {x y : ℕ} (hxy : E x y) (hyx : E y x) : False := by
  obtain ⟨-, -, hpair, -, -, -, hfound, -⟩ := hz
  obtain ⟨p, hp⟩ := hpair x y
  obtain ⟨z, hzp, hmin⟩ := hfound p ⟨x, (hp x).2 (Or.inl rfl)⟩
  rcases (hp z).1 hzp with h | h
  · rw [h] at hmin
    exact hmin y ((hp y).2 (Or.inr rfl)) hyx
  · rw [h] at hmin
    exact hmin x ((hp x).2 (Or.inl rfl)) hxy

theorem succ_exists (hz : ModelsZFC E) (a : ℕ) : ∃ s, IsSuccessor E s a := by
  obtain ⟨-, -, hpair, hunion, -⟩ := hz
  obtain ⟨p1, hp1⟩ := hpair a a
  obtain ⟨p2, hp2⟩ := hpair a p1
  obtain ⟨u, hu⟩ := hunion p2
  refine ⟨u, fun x => ?_⟩
  rw [hu x]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases (hp2 y).1 hy with h | h
    · rw [h] at hxy
      exact Or.inl hxy
    · rw [h] at hxy
      right
      rcases (hp1 x).1 hxy with h' | h' <;> exact h'
  · rintro (h | h)
    · exact ⟨a, (hp2 a).2 (Or.inl rfl), h⟩
    · rw [h]
      exact ⟨p1, (hp2 p1).2 (Or.inr rfl), (hp1 a).2 (Or.inl rfl)⟩

theorem succ_inj (hz : ModelsZFC E) {s a b : ℕ} (ha : IsSuccessor E s a)
    (hb : IsSuccessor E s b) : a = b := by
  by_contra hne
  have h1 : E a b := by
    rcases (hb a).1 ((ha a).2 (Or.inr rfl)) with h | h
    · exact h
    · exact absurd h hne
  have h2 : E b a := by
    rcases (ha b).1 ((hb b).2 (Or.inr rfl)) with h | h
    · exact h
    · exact absurd h.symm hne
  exact asym hz h1 h2

theorem succ_unique (hz : ModelsZFC E) {s t a : ℕ} (hs : IsSuccessor E s a)
    (ht : IsSuccessor E t a) : s = t :=
  hz.1 s t (fun x => (hs x).trans (ht x).symm)

theorem pair_unique (hz : ModelsZFC E) {p q a b : ℕ} (hp : IsPair E p a b)
    (hq : IsPair E q a b) : p = q :=
  hz.1 p q (fun x => (hp x).trans (hq x).symm)

theorem opair_exists (hz : ModelsZFC E) (a b : ℕ) : ∃ p, IsOrderedPair E p a b := by
  obtain ⟨-, -, hpair, -⟩ := hz
  obtain ⟨l, hl⟩ := hpair a a
  obtain ⟨r, hr⟩ := hpair a b
  obtain ⟨p, hp⟩ := hpair l r
  exact ⟨p, l, r, hl, hr, hp⟩

theorem opair_unique (hz : ModelsZFC E) {p q a b : ℕ} (hp : IsOrderedPair E p a b)
    (hq : IsOrderedPair E q a b) : p = q := by
  obtain ⟨l, r, hl, hr, hp⟩ := hp
  obtain ⟨l', r', hl', hr', hq⟩ := hq
  have e1 : l' = l := pair_unique hz hl' hl
  have e2 : r' = r := pair_unique hz hr' hr
  rw [e1, e2] at hq
  exact pair_unique hz hp hq

theorem opair_inj (_hz : ModelsZFC E) {p a b c d : ℕ} (h1 : IsOrderedPair E p a b)
    (h2 : IsOrderedPair E p c d) : a = c ∧ b = d := by
  obtain ⟨l, r, hl, hr, hp⟩ := h1
  obtain ⟨l', r', hl', hr', hp'⟩ := h2
  have hac : a = c := by
    rcases (hp' l).1 ((hp l).2 (Or.inl rfl)) with h | h
    · have hal : E a l' := by rw [← h]; exact (hl a).2 (Or.inl rfl)
      rcases (hl' a).1 hal with h' | h' <;> exact h'
    · have hcl : E c l := by rw [h]; exact (hr' c).2 (Or.inl rfl)
      rcases (hl c).1 hcl with h' | h' <;> exact h'.symm
  rw [← hac] at hl' hr'
  refine ⟨hac, ?_⟩
  rcases (hp' r).1 ((hp r).2 (Or.inr rfl)) with h | h
  · have hbl : E b l' := by rw [← h]; exact (hr b).2 (Or.inr rfl)
    have hba : b = a := by rcases (hl' b).1 hbl with h' | h' <;> exact h'
    have hdr : E d r' := (hr' d).2 (Or.inr rfl)
    rcases (hp r').1 ((hp' r').2 (Or.inr rfl)) with h2 | h2
    · have hdl : E d l := by rw [← h2]; exact hdr
      have hda : d = a := by rcases (hl d).1 hdl with h' | h' <;> exact h'
      rw [hba, hda]
    · have hdr' : E d r := by rw [← h2]; exact hdr
      rcases (hr d).1 hdr' with h3 | h3
      · rw [hba, h3]
      · exact h3.symm
  · have hbr : E b r' := by rw [← h]; exact (hr b).2 (Or.inr rfl)
    rcases (hr' b).1 hbr with h2 | h2
    · have hdr : E d r := by rw [h]; exact (hr' d).2 (Or.inr rfl)
      rcases (hr d).1 hdr with h3 | h3
      · rw [h2, h3]
      · exact h3.symm
    · exact h2

/-- The successor of an element of an ordinal `o` is in `o` or equal to `o`. -/
theorem succ_mem_or_eq (hz : ModelsZFC E) {o x s : ℕ} (ho : IsOrdinal E o) (hx : E x o)
    (hs : IsSuccessor E s x) : E s o ∨ s = o := by
  obtain ⟨hext, -, -, -, -, -, hfound, hsep, -⟩ := hz
  obtain ⟨htr, htrx, htri⟩ := ho
  have hsub : ∀ z, E z s → E z o := by
    intro z hzs
    rcases (hs z).1 hzs with h | h
    · exact htr x z hx h
    · rw [h]; exact hx
  obtain ⟨D, hD⟩ := hsep 1 φc (fun _ => s) o
  by_cases hne : ∃ z, E z D
  · obtain ⟨d, hd, hmin⟩ := hfound D hne
    obtain ⟨hdo, hds'⟩ := (hD d).1 hd
    have hds : ¬ E d s := (sat_c E d s).1 hds'
    left
    have hsd : s = d := by
      apply hext
      intro z
      constructor
      · intro hzs
        rcases htri z d (hsub z hzs) hdo with h | h | h
        · rw [h] at hzs
          exact absurd hzs hds
        · exact h
        · exfalso
          apply hds
          rcases (hs z).1 hzs with h' | h'
          · exact (hs d).2 (Or.inl (htrx x hx z d h' h))
          · have hdx : E d x := by rw [← h']; exact h
            exact (hs d).2 (Or.inl hdx)
      · intro hzd
        by_contra hzs
        exact hmin z ((hD z).2 ⟨htr d z hdo hzd, (sat_c E z s).2 hzs⟩) hzd
    rw [hsd]
    exact hdo
  · right
    apply hext
    intro z
    refine ⟨hsub z, fun hzo => ?_⟩
    by_contra hzs
    exact hne ⟨z, (hD z).2 ⟨hzo, (sat_c E z s).2 hzs⟩⟩

/-- Every element of `ω` is empty or a successor of an element of `ω`. -/
theorem omega_cases (hz : ModelsZFC E) {ω : ℕ} (hω : IsOmega E ω) (n : ℕ) (hn : E n ω) :
    (∀ z, ¬ E z n) ∨ ∃ m, E m ω ∧ IsSuccessor E n m := by
  obtain ⟨-, -, -, -, -, -, -, hsep, -⟩ := hz
  obtain ⟨-, ⟨⟨e, he, heω⟩, hsuc⟩, hmin⟩ := hω
  obtain ⟨T, hT⟩ := hsep 1 φi (fun _ => ω) ω
  have hind : IsInductive E T := by
    refine ⟨⟨e, he, (hT e).2 ⟨heω, (sat_i E e ω).2 (Or.inl he)⟩⟩, fun x hx => ?_⟩
    have hxω := ((hT x).1 hx).1
    obtain ⟨s, hs, hsω⟩ := hsuc x hxω
    exact ⟨s, hs, (hT s).2 ⟨hsω, (sat_i E s ω).2 (Or.inr ⟨x, hxω, hs⟩)⟩⟩
  exact (sat_i E n ω).1 ((hT n).1 (hmin T hind n hn)).2

theorem gv_total {ω ω₁ : ℕ} (x : ℕ) : ∃ w, gv E ω ω₁ x w := by
  classical
  by_cases h1 : ∀ z, ¬ E z x
  · exact ⟨ω₁, Or.inl ⟨h1, rfl⟩⟩
  · by_cases h2 : ∃ n, E n ω ∧ IsSuccessor E x n
    · obtain ⟨n, hn, hs⟩ := h2
      exact ⟨n, Or.inr (Or.inl ⟨n, hn, hs, rfl⟩)⟩
    · exact ⟨x, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩

theorem gv_func (hz : ModelsZFC E) {ω ω₁ x w w' : ℕ} (h : gv E ω ω₁ x w)
    (h' : gv E ω ω₁ x w') : w = w' := by
  rcases h with ⟨he, hw⟩ | ⟨n, hn, hs, hw⟩ | ⟨hne, hns, hw⟩ <;>
    rcases h' with ⟨he', hw'⟩ | ⟨n', hn', hs', hw'⟩ | ⟨hne', hns', hw'⟩
  · rw [hw, hw']
  · exact absurd ((hs' n').2 (Or.inr rfl)) (he n')
  · exact absurd he hne'
  · exact absurd ((hs n).2 (Or.inr rfl)) (he' n)
  · rw [hw, hw', succ_inj hz hs hs']
  · exact absurd ⟨n, hn, hs⟩ hns'
  · exact absurd he' hne
  · exact absurd ⟨n', hn', hs'⟩ hns
  · rw [hw, hw']

/-- Inside the model, `ω₁` is in bijection with its successor. -/
theorem bij (hz : ModelsZFC E) {ω ω₁ s : ℕ} (hω : IsOmega E ω)
    (hω₁ : IsNextCardinal E ω ω₁) (hs : IsSuccessor E s ω₁) : HasBijection E ω₁ s := by
  have hz0 := hz
  obtain ⟨hext, -, -, -, -, -, -, -, hrep, -⟩ := hz0
  have hω' := hω
  obtain ⟨⟨⟨hω₁tr, -, -⟩, -⟩, hωω₁, -⟩ := hω₁
  obtain ⟨-, ⟨⟨e, he, heω⟩, hsuc⟩, -⟩ := hω
  have hsubω : ∀ n, E n ω → E n ω₁ := fun n hn => hω₁tr ω n hωω₁ hn
  have hR := hrep 2 φg ![ω, ω₁] ω₁ (by
    intro x _
    obtain ⟨w, hw⟩ := gv_total (E := E) (ω := ω) (ω₁ := ω₁) x
    obtain ⟨p, hp⟩ := opair_exists hz x w
    refine ⟨p, (sat_g' E x p ω ω₁).2 ⟨w, hp, hw⟩, fun y hy => ?_⟩
    obtain ⟨w', hp', hw'⟩ := (sat_g' E x y ω ω₁).1 hy
    rw [gv_func hz hw hw'] at hp
    exact opair_unique hz hp' hp)
  obtain ⟨f, hf⟩ := hR
  have hgv : ∀ x w, GraphValue E f x w ↔ E x ω₁ ∧ gv E ω ω₁ x w := by
    intro x w
    constructor
    · rintro ⟨p, hpf, hp⟩
      obtain ⟨x', hx', hsat⟩ := (hf p).1 hpf
      obtain ⟨w', hp', hw'⟩ := (sat_g' E x' p ω ω₁).1 hsat
      obtain ⟨h1, h2⟩ := opair_inj hz hp hp'
      rw [h1, h2]
      exact ⟨hx', hw'⟩
    · rintro ⟨hx, hw⟩
      obtain ⟨p, hp⟩ := opair_exists hz x w
      exact ⟨p, (hf p).2 ⟨x, hx, (sat_g' E x p ω ω₁).2 ⟨w, hp, hw⟩⟩, hp⟩
  have hgs : ∀ x w, E x ω₁ → gv E ω ω₁ x w → E w s := by
    intro x w hx hw
    rcases hw with ⟨-, hw⟩ | ⟨n, hn, -, hw⟩ | ⟨-, -, hw⟩
    · rw [hw]; exact (hs ω₁).2 (Or.inr rfl)
    · rw [hw]; exact (hs n).2 (Or.inl (hsubω n hn))
    · rw [hw]; exact (hs x).2 (Or.inl hx)
  have hempty_eq : ∀ x, (∀ z, ¬ E z x) → x = e := fun x hx =>
    hext x e (fun z => ⟨fun h => absurd h (hx z), fun h => absurd h (he z)⟩)
  have heω₁ := hsubω e heω
  refine ⟨f, ⟨fun p hp => ?_, fun x hx => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨x, hx, hsat⟩ := (hf p).1 hp
    obtain ⟨w, hpw, hw⟩ := (sat_g' E x p ω ω₁).1 hsat
    exact ⟨x, w, hx, hgs x w hx hw, hpw⟩
  · obtain ⟨w, hw⟩ := gv_total (E := E) (ω := ω) (ω₁ := ω₁) x
    refine ⟨w, ⟨hgs x w hx hw, (hgv x w).2 ⟨hx, hw⟩⟩, fun w' hw' => ?_⟩
    exact gv_func hz ((hgv x w').1 hw'.2).2 hw
  · rcases (hs y).1 hy with hyω₁ | hyeq
    · by_cases hyω : E y ω
      · obtain ⟨t, ht, htω⟩ := hsuc y hyω
        refine ⟨t, ⟨hsubω t htω, (hgv t y).2 ⟨hsubω t htω,
          Or.inr (Or.inl ⟨y, hyω, ht, rfl⟩)⟩⟩, ?_⟩
        rintro x ⟨hx, hgx⟩
        rcases ((hgv x y).1 hgx).2 with ⟨-, hw⟩ | ⟨n, hn, hxs, hw⟩ | ⟨hne, hns, hw⟩
        · exfalso
          have h1 : E ω₁ ω := by rw [← hw]; exact hyω
          exact asym hz hωω₁ h1
        · rw [← hw] at hxs
          exact succ_unique hz hxs ht
        · exfalso
          have hxω : E x ω := by rw [← hw]; exact hyω
          rcases omega_cases hz hω' x hxω with h | ⟨m, hm, hxm⟩
          · exact hne h
          · exact hns ⟨m, hm, hxm⟩
      · refine ⟨y, ⟨hyω₁, (hgv y y).2 ⟨hyω₁, Or.inr (Or.inr ⟨?_, ?_, rfl⟩)⟩⟩, ?_⟩
        · intro hemp
          apply hyω
          rw [hempty_eq y hemp]
          exact heω
        · rintro ⟨n, hn, hyn⟩
          obtain ⟨t, ht, htω⟩ := hsuc n hn
          apply hyω
          rw [← succ_unique hz ht hyn]
          exact htω
        · rintro x ⟨hx, hgx⟩
          rcases ((hgv x y).1 hgx).2 with ⟨-, hw⟩ | ⟨n, hn, -, hw⟩ | ⟨-, -, hw⟩
          · exfalso
            rw [hw] at hyω₁
            exact irrefl hz ω₁ hyω₁
          · exfalso
            apply hyω
            rw [hw]
            exact hn
          · exact hw.symm
    · refine ⟨e, ⟨heω₁, (hgv e y).2 ⟨heω₁, Or.inl ⟨he, hyeq⟩⟩⟩, ?_⟩
      rintro x ⟨hx, hgx⟩
      rcases ((hgv x y).1 hgx).2 with ⟨hemp, -⟩ | ⟨n, hn, -, hw⟩ | ⟨-, -, hw⟩
      · exact hempty_eq x hemp
      · exfalso
        rw [hyeq] at hw
        have h1 : E ω₁ ω := by rw [hw]; exact hn
        exact asym hz hωω₁ h1
      · exfalso
        rw [hyeq] at hw
        have h1 : E ω₁ ω₁ := by rw [hw] at hx ⊢; exact hx
        exact irrefl hz ω₁ h1

/-- Restriction of a homogeneous set of order type `β` to an initial segment `α ∈ β`. -/
theorem restrict (hz : ModelsZFC E) {κ α β : ℕ} (hp : PairPartition E κ β) (hαβ : E α β)
    (hβtr : IsTransitiveSet E β) : PairPartition E κ α := by
  have hz0 := hz
  obtain ⟨-, -, -, -, -, -, -, hsep, -⟩ := hz0
  intro red hred
  obtain ⟨H, hHκ, ⟨f, ⟨hf1, hf2⟩, hfinj, hford⟩, color, hcol⟩ := hp red hred
  have hsubα : ∀ i, E i α → E i β := fun i hi => hβtr α i hαβ hi
  obtain ⟨H', hH'⟩ := hsep 2 φh ![α, f] H
  obtain ⟨f', hf'⟩ := hsep 1 φf (fun _ => α) f
  have hgv' : ∀ i x, GraphValue E f' i x ↔ GraphValue E f i x ∧ E i α := by
    intro i x
    constructor
    · rintro ⟨p, hpf', hpix⟩
      obtain ⟨hpf, hsat⟩ := (hf' p).1 hpf'
      obtain ⟨i', hi', x', hp'⟩ := (sat_f E p α).1 hsat
      have hii : i = i' := (opair_inj hz hpix hp').1
      refine ⟨⟨p, hpf, hpix⟩, ?_⟩
      rw [hii]
      exact hi'
    · rintro ⟨⟨p, hpf, hpix⟩, hi⟩
      exact ⟨p, (hf' p).2 ⟨hpf, (sat_f E p α).2 ⟨i, hi, x, hpix⟩⟩, hpix⟩
  refine ⟨H', fun x hx => hHκ x ((hH' x).1 hx).1,
    ⟨f', ⟨fun p hp => ?_, fun i hi => ?_⟩, fun x hx => ?_,
      fun i j x y hi hj hix hjy => ?_⟩,
    color, fun x y hx hy hxy => hcol x y ((hH' x).1 hx).1 ((hH' y).1 hy).1 hxy⟩
  · obtain ⟨hpf, hsat⟩ := (hf' p).1 hp
    obtain ⟨i, hi, x, hpix⟩ := (sat_f E p α).1 hsat
    obtain ⟨i', x', -, hx', hp'⟩ := hf1 p hpf
    obtain ⟨-, e2⟩ := opair_inj hz hpix hp'
    refine ⟨i, x, hi, (hH' x).2 ⟨?_, (sat_h E x α f).2 ⟨i, hi, p, hpf, hpix⟩⟩, hpix⟩
    rw [e2]
    exact hx'
  · obtain ⟨y, ⟨hyH, hgy⟩, huniq⟩ := hf2 i (hsubα i hi)
    refine ⟨y, ⟨(hH' y).2 ⟨hyH, (sat_h E y α f).2 ⟨i, hi, hgy⟩⟩, (hgv' i y).2 ⟨hgy, hi⟩⟩,
      fun y' hy' => ?_⟩
    exact huniq y' ⟨((hH' y').1 hy'.1).1, ((hgv' i y').1 hy'.2).1⟩
  · obtain ⟨hxH, hsat⟩ := (hH' x).1 hx
    obtain ⟨i, hi, hgi⟩ := (sat_h E x α f).1 hsat
    refine ⟨i, ⟨hi, (hgv' i x).2 ⟨hgi, hi⟩⟩, fun i' hi' => ?_⟩
    obtain ⟨hgi', hi'α⟩ := (hgv' i' x).1 hi'.2
    exact (hfinj x hxH).unique ⟨hsubα i' hi'α, hgi'⟩ ⟨hsubα i hi, hgi⟩
  · exact hford i j x y (hsubα i hi) (hsubα j hj) ((hgv' i x).1 hix).1 ((hgv' j y).1 hjy).1

end

end OMA.E1170T

open OMA.S_erdos_1170 OMA.E1170T in
theorem OMA.solution : OMA.R_erdos_1170_R2.H2 := by
  intro E hz ω ω₁ ω₂ hω hω₁ hω₂ hpart α hα
  obtain ⟨s, hs⟩ := succ_exists hz ω₁
  have hω₂c : IsCardinal E ω₂ := hω₂.1
  have hω₁ω₂ : E ω₁ ω₂ := hω₂.2.1
  have hω₂ord : IsOrdinal E ω₂ := hω₂c.1
  have hso : E s ω₂ := by
    rcases succ_mem_or_eq hz hω₂ord hω₁ω₂ hs with h | h
    · exact h
    · exfalso
      apply hω₂c.2 ω₁ hω₁ω₂
      rw [← h]
      exact bij hz hω hω₁ hs
  have hω₁s : E ω₁ s := (hs ω₁).2 (Or.inr rfl)
  have hstr : IsTransitiveSet E s := hω₂ord.2.1 s hso
  rcases hω₂ord.2.2 α ω₁ hα hω₁ω₂ with h | h | h
  · have hαs : E α s := by rw [h]; exact hω₁s
    exact restrict hz (hpart s hω₁s hso) hαs hstr
  · exact restrict hz (hpart s hω₁s hso) ((hs α).2 (Or.inl h)) hstr
  · exact hpart α h hα
