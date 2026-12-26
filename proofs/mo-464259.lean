import OMAStatements.S_mo_464259

/-!
# Proof of MO 464259: Hypercubes of chain complexes as functors from `(Δ¹)ⁿ` to `N_dg(Ch_k)`

Constructs Lurie's differential graded nerve `N_dg(Ch_k)`, proves every realization satisfies the
inner horn-filling condition (`IsQuasicategory`), builds the universal dg-nerve map `Psi` and
proves permutohedral reciprocity `ThetaVec (Psi) = single [] 1`, constructs `toFunctor` and
`ofFunctor` with `ofFunctor (toFunctor H) = H`, and establishes the explicit `n = 2` equivalence
with homotopy-commutative squares of chain complexes on `Δ¹ ⊗ Δ¹`.
-/

namespace OMA.P_mo_464259

universe u

open scoped DirectSum
open OMA.S_mo_464259

section GradedAlgebra

variable {k : Type u} [CommRing k]

lemma shiftsDegree_zero {A B : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] (d : ℤ) :
    ShiftsDegree (0 : Total A →ₗ[k] Total B) d := by
  intro i x
  simp

lemma shiftsDegree_id {A : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] :
    ShiftsDegree (LinearMap.id : Total A →ₗ[k] Total A) 0 := by
  intro i x
  simp only [LinearMap.id_apply]
  have h : ∀ j : ℤ, i = j → DirectSum.of A i x = DirectSum.of A j ((DirectSum.of A i x) j) := by
    rintro _ rfl; simp [DirectSum.of_eq_same]
  exact h (i + 0) (add_zero i).symm

lemma shiftsDegree_add {A B : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    {f g : Total A →ₗ[k] Total B} {d : ℤ}
    (hf : ShiftsDegree f d) (hg : ShiftsDegree g d) :
    ShiftsDegree (f + g) d := by
  intro i x
  simp only [LinearMap.add_apply, DirectSum.add_apply, map_add]
  rw [← hf i x, ← hg i x]

lemma shiftsDegree_neg {A B : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    {f : Total A →ₗ[k] Total B} {d : ℤ}
    (hf : ShiftsDegree f d) :
    ShiftsDegree (-f) d := by
  intro i x
  change -f (DirectSum.of A i x) =
    DirectSum.of B (i + d) (-(f (DirectSum.of A i x) (i + d)))
  rw [map_neg, ← hf i x]

lemma shiftsDegree_sub {A B : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    {f g : Total A →ₗ[k] Total B} {d : ℤ}
    (hf : ShiftsDegree f d) (hg : ShiftsDegree g d) :
    ShiftsDegree (f - g) d := by
  rw [sub_eq_add_neg]
  exact shiftsDegree_add hf (shiftsDegree_neg hg)

lemma shiftsDegree_zsmul {A B : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    {f : Total A →ₗ[k] Total B} {d : ℤ} (c : ℤ)
    (hf : ShiftsDegree f d) :
    ShiftsDegree (c • f) d := by
  intro i x
  simp only [LinearMap.smul_apply, DirectSum.smul_apply, map_zsmul]
  rw [← hf i x]

lemma shiftsDegree_sum {ι : Type*} (s : Finset ι) {A B : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    {f : ι → Total A →ₗ[k] Total B} {d : ℤ}
    (hf : ∀ a ∈ s, ShiftsDegree (f a) d) :
    ShiftsDegree (∑ a ∈ s, f a) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using shiftsDegree_zero d
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact shiftsDegree_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma shiftsDegree_comp {A B C : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
    {f : Total A →ₗ[k] Total B} {g : Total B →ₗ[k] Total C} {d₁ d₂ : ℤ}
    (hf : ShiftsDegree f d₁) (hg : ShiftsDegree g d₂) :
    ShiftsDegree (g.comp f) (d₁ + d₂) := by
  intro i x
  simp only [LinearMap.comp_apply]
  have h1 := hf i x
  have h2 := hg (i + d₁) (f (DirectSum.of A i x) (i + d₁))
  rw [h1, h2, add_assoc, DirectSum.of_eq_same]

lemma parityOp_of {A : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] (i : ℤ) (x : A i) :
    parityOp (k := k) A (DirectSum.of A i x) =
      (if i % 2 = 0 then (1 : ℤ) else -1) • DirectSum.of A i x := by
  rw [parityOp, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  split_ifs <;> simp [DirectSum.lof_eq_of]

lemma shiftsDegree_parityOp {A : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] :
    ShiftsDegree (parityOp (k := k) A) 0 := by
  intro i x
  rw [parityOp_of, add_zero]
  simp only [DirectSum.smul_apply, DirectSum.of_eq_same, map_zsmul]

lemma linearMap_ext_of {A : ℤ → Type u} {N : Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [AddCommGroup N] [Module k N]
    {f g : Total A →ₗ[k] N}
    (h : ∀ (i : ℤ) (x : A i), f (DirectSum.of A i x) = g (DirectSum.of A i x)) :
    f = g := by
  apply DirectSum.linearMap_ext
  intro i
  ext x
  exact h i x

lemma parityOp_comp_parityOp {A : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] :
    (parityOp (k := k) A).comp (parityOp (k := k) A) = LinearMap.id := by
  apply linearMap_ext_of
  intro i x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, parityOp_of, map_zsmul]
  split_ifs <;> simp

@[simp] lemma castHom_rfl {A B : ChainComplex k} (g : Total A.C →ₗ[k] Total B.C) :
    castHom (k := k) rfl rfl g = g := rfl

lemma castHom_comp {A B C A' B' C' : ChainComplex k}
    (hA : A = A') (hB : B = B') (hC : C = C')
    (g : Total B.C →ₗ[k] Total C.C) (f : Total A.C →ₗ[k] Total B.C) :
    (castHom hB hC g).comp (castHom hA hB f) = castHom hA hC (g.comp f) := by
  subst hA; subst hB; subst hC; rfl

lemma castHom_castHom {A B A' B' A'' B'' : ChainComplex k}
    (hA : A = A') (hB : B = B') (hA' : A' = A'') (hB' : B' = B'')
    (g : Total A.C →ₗ[k] Total B.C) :
    castHom hA' hB' (castHom hA hB g) = castHom (hA.trans hA') (hB.trans hB') g := by
  subst hA; subst hB; subst hA'; subst hB'; rfl

lemma castHom_sub {A B A' B' : ChainComplex k}
    (hA : A = A') (hB : B = B') (f g : Total A.C →ₗ[k] Total B.C) :
    castHom hA hB (f - g) = castHom hA hB f - castHom hA hB g := by
  subst hA; subst hB; rfl

lemma castHom_zsmul {A B A' B' : ChainComplex k}
    (hA : A = A') (hB : B = B') (c : ℤ) (f : Total A.C →ₗ[k] Total B.C) :
    castHom hA hB (c • f) = c • castHom hA hB f := by
  subst hA; subst hB; rfl

lemma castHom_dHom {A B A' B' : ChainComplex k}
    (hA : A = A') (hB : B = B') (m : ℕ) (f : Total A.C →ₗ[k] Total B.C) :
    dHom A' B' m (castHom hA hB f) = castHom hA hB (dHom A B m f) := by
  subst hA; subst hB; rfl

lemma castHom_shifts {A B A' B' : ChainComplex k}
    (hA : A = A') (hB : B = B') {f : Total A.C →ₗ[k] Total B.C} {d : ℤ}
    (hf : ShiftsDegree f d) :
    ShiftsDegree (castHom hA hB f) d := by
  subst hA; subst hB; exact hf

lemma dHom_zero (A B : ChainComplex k) (m : ℕ) : dHom A B m 0 = 0 := by
  simp [dHom]

lemma dHom_add (A B : ChainComplex k) (m : ℕ) (f g : Total A.C →ₗ[k] Total B.C) :
    dHom A B m (f + g) = dHom A B m f + dHom A B m g := by
  simp only [dHom, LinearMap.comp_add, LinearMap.add_comp, smul_add]
  abel

lemma dHom_sub (A B : ChainComplex k) (m : ℕ) (f g : Total A.C →ₗ[k] Total B.C) :
    dHom A B m (f - g) = dHom A B m f - dHom A B m g := by
  simp only [dHom, LinearMap.comp_sub, LinearMap.sub_comp, smul_sub]
  abel

lemma dHom_zsmul (A B : ChainComplex k) (m : ℕ) (c : ℤ) (f : Total A.C →ₗ[k] Total B.C) :
    dHom A B m (c • f) = c • dHom A B m f := by
  simp only [dHom, LinearMap.comp_smul, LinearMap.smul_comp, smul_sub, smul_comm c]

lemma dHom_sum {ι : Type*} (s : Finset ι) (A B : ChainComplex k) (m : ℕ)
    (f : ι → Total A.C →ₗ[k] Total B.C) :
    dHom A B m (∑ a ∈ s, f a) = ∑ a ∈ s, dHom A B m (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dHom_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, dHom_add, ih, Finset.sum_insert ha]

lemma dHom_id (A : ChainComplex k) :
    dHom A A 0 LinearMap.id = 0 := by
  simp [dHom]

lemma dHom_comp (A B C : ChainComplex k) (m₁ m₂ : ℕ)
    (g : Total B.C →ₗ[k] Total C.C) (f : Total A.C →ₗ[k] Total B.C) :
    dHom A C (m₂ + m₁) (g.comp f) =
      (dHom B C m₂ g).comp f + ((-1 : ℤ) ^ m₂) • g.comp (dHom A B m₁ f) := by
  simp only [dHom, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.comp_assoc, smul_sub, smul_smul, ← pow_add]
  abel

end GradedAlgebra

section DGNerve

open CategoryTheory Simplicial Opposite MonoidalCategory

variable {k : Type u} [CommRing k]

lemma dgNerveSimplex_ext {r : ℕ} {σ₁ σ₂ : DGNerveSimplex k r}
    (h : σ₁.toDGNerveRaw = σ₂.toDGNerveRaw) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; cases h; rfl

lemma isStrictChain_eraseIdx {α : Type*} [Preorder α] {a b : α} {mid : List α}
    (h : IsStrictChain a b mid) (j : Fin mid.length) :
    IsStrictChain a b (mid.eraseIdx j.val) := by
  have hsub : (a :: (mid.eraseIdx j.val ++ [b])).Sublist (a :: (mid ++ [b])) := by
    apply List.Sublist.cons_cons
    apply List.Sublist.append_right
    exact List.eraseIdx_sublist mid j.val
  exact h.sublist hsub

lemma sublist_take_of_get {α : Type*} (a b : α) (mid : List α) (j : Fin mid.length) :
    (a :: (mid.take j.val ++ [mid.get j])).Sublist (a :: (mid ++ [b])) := by
  have hsplit : mid = mid.take j.val ++ mid.get j :: mid.drop (j.val + 1) := by
    simpa [List.get_eq_getElem] using (List.take_append_getElem_cons_drop j.isLt).symm
  conv_rhs => rw [hsplit]
  apply List.Sublist.cons_cons
  rw [List.append_assoc]
  apply List.Sublist.append_left
  exact List.Sublist.cons_cons _ (List.nil_sublist _)

lemma sublist_drop_of_get {α : Type*} (a b : α) (mid : List α) (j : Fin mid.length) :
    (mid.get j :: (mid.drop (j.val + 1) ++ [b])).Sublist (a :: (mid ++ [b])) := by
  have hsplit : mid = mid.take j.val ++ mid.get j :: mid.drop (j.val + 1) := by
    simpa [List.get_eq_getElem] using (List.take_append_getElem_cons_drop j.isLt).symm
  conv_rhs => rw [hsplit]
  rw [List.append_assoc]
  apply List.Sublist.cons
  exact List.sublist_append_right _ _

lemma isStrictChain_take {α : Type*} [Preorder α] {a b : α} {mid : List α}
    (h : IsStrictChain a b mid) (j : Fin mid.length) :
    IsStrictChain a (mid.get j) (mid.take j.val) :=
  h.sublist (sublist_take_of_get a b mid j)

lemma isStrictChain_drop {α : Type*} [Preorder α] {a b : α} {mid : List α}
    (h : IsStrictChain a b mid) (j : Fin mid.length) :
    IsStrictChain (mid.get j) b (mid.drop (j.val + 1)) :=
  h.sublist (sublist_drop_of_get a b mid j)

lemma isStrictChain_lt_of_nil {α : Type*} [LT α] {a b : α} :
    IsStrictChain a b [] ↔ a < b := by
  simp [IsStrictChain]

lemma pairwise_lt_of_monotone_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    {g : α → β} (hg : Monotone g) :
    ∀ l : List α, l.Pairwise (· < ·) →
      ((l.map g).Pairwise (· < ·) ↔ ∀ (i : ℕ) (hi : i + 1 < l.length),
        g (l[i]'(Nat.lt_of_succ_lt hi)) ≠ g (l[i + 1]'hi)) := by
  intro l hl
  constructor
  · intro hmap i hi
    have hlt : (l.map g)[i]'(by simp; omega) < (l.map g)[i + 1]'(by simp; omega) :=
      List.pairwise_iff_getElem.mp hmap i (i + 1) (by simp; omega) (by simp; omega)
        (Nat.lt_succ_self i)
    simp only [List.getElem_map] at hlt
    exact ne_of_lt hlt
  · intro hne
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hj' : j < l.length := by simpa using hj
    have hi1 : i + 1 < l.length := by omega
    simp only [List.getElem_map]
    have hli : l[i]'(Nat.lt_of_succ_lt hi1) < l[i + 1]'hi1 :=
      List.pairwise_iff_getElem.mp hl i (i + 1) (Nat.lt_of_succ_lt hi1) hi1 (Nat.lt_succ_self i)
    have hle1 : g (l[i]'(Nat.lt_of_succ_lt hi1)) ≤ g (l[i + 1]'hi1) := hg (le_of_lt hli)
    have hlt1 : g (l[i]'(Nat.lt_of_succ_lt hi1)) < g (l[i + 1]'hi1) :=
      lt_of_le_of_ne hle1 (hne i hi1)
    have hle2 : g (l[i + 1]'hi1) ≤ g (l[j]'hj') := by
      by_cases heq : i + 1 = j
      · subst heq; exact le_rfl
      · exact hg (le_of_lt (List.pairwise_iff_getElem.mp hl (i + 1) j hi1 hj' (by omega)))
    exact lt_of_lt_of_le hlt1 hle2

lemma isStrictChain_map_sublist {α β : Type*} [PartialOrder α] [PartialOrder β]
    {g : α → β} {a b : α} {mid : List α}
    (h : IsStrictChain (g a) (g b) (mid.map g)) :
    ∀ {l : List α}, l.Sublist (a :: (mid ++ [b])) → (l.map g).Pairwise (· < ·) := by
  intro l hl
  have h' : ((a :: (mid ++ [b])).map g).Pairwise (· < ·) := by
    simpa [IsStrictChain] using h
  exact h'.sublist (hl.map g)

lemma eqRec_id_shifts {α : Type*} {X : α → ChainComplex k} {a b : α}
    (hab : a = b) :
    ShiftsDegree
      (Eq.rec (motive := fun x _ => Total (X a).C →ₗ[k] Total (X x).C) LinearMap.id hab) 0 := by
  cases hab
  exact shiftsDegree_id

lemma eqRec_id_comp_left {α : Type*} {X : α → ChainComplex k} {a b c : α}
    (hab : a = b) (g : Total (X b).C →ₗ[k] Total (X c).C) :
    g.comp (Eq.rec (motive := fun x _ => Total (X a).C →ₗ[k] Total (X x).C) LinearMap.id hab) =
      Eq.rec (motive := fun x _ => Total (X x).C →ₗ[k] Total (X c).C) g hab.symm := by
  cases hab; simp

lemma eqRec_id_comp_right {α : Type*} {X : α → ChainComplex k} {a b c : α}
    (hbc : b = c) (f : Total (X a).C →ₗ[k] Total (X b).C) :
    (Eq.rec (motive := fun x _ => Total (X b).C →ₗ[k] Total (X x).C) LinearMap.id hbc).comp f =
      Eq.rec (motive := fun x _ => Total (X a).C →ₗ[k] Total (X x).C) f hbc := by
  cases hbc; simp

lemma eqRec_id_comp_id {α : Type*} {X : α → ChainComplex k} {a b c : α}
    (hab : a = b) (hbc : b = c) :
    (Eq.rec (motive := fun x _ => Total (X b).C →ₗ[k] Total (X x).C) LinearMap.id hbc).comp
      (Eq.rec (motive := fun x _ => Total (X a).C →ₗ[k] Total (X x).C) LinearMap.id hab) =
    Eq.rec (motive := fun x _ => Total (X a).C →ₗ[k] Total (X x).C)
      LinearMap.id (hab.trans hbc) := by
  cases hab; cases hbc; simp

lemma eqRec_f_left {α : Type*} {X : α → ChainComplex k}
    (f : ∀ (a b : α), List α → Total (X a).C →ₗ[k] Total (X b).C)
    {a a' b : α} (h : a = a') (l : List α) :
    Eq.rec (motive := fun x _ => Total (X x).C →ₗ[k] Total (X b).C) (f a' b l) h.symm =
      f a b l := by
  cases h; rfl

lemma eqRec_f_right {α : Type*} {X : α → ChainComplex k}
    (f : ∀ (a b : α), List α → Total (X a).C →ₗ[k] Total (X b).C)
    {a b b' : α} (h : b = b') (l : List α) :
    Eq.rec (motive := fun x _ => Total (X a).C →ₗ[k] Total (X x).C) (f a b l) h =
      f a b' l := by
  cases h; rfl

lemma dHom_eqRec_id {α : Type*} {X : α → ChainComplex k} {a b : α} (hab : a = b) :
    dHom (X a) (X b) 0
      (Eq.rec (motive := fun x _ => Total (X a).C →ₗ[k] Total (X x).C) LinearMap.id hab) = 0 := by
  cases hab; exact dHom_id (X a)

structure DGPoset (k : Type u) [CommRing k] (α : Type*) [PartialOrder α] where
  X : α → ChainComplex k
  f : ∀ (a b : α), List α → (Total (X a).C →ₗ[k] Total (X b).C)
  f_shifts : ∀ a b mid, IsStrictChain a b mid → ShiftsDegree (f a b mid) (mid.length : ℤ)
  dg_eq : ∀ a b mid, IsStrictChain a b mid →
    dHom (X a) (X b) mid.length (f a b mid) =
      ∑ j : Fin mid.length,
        ((-1 : ℤ) ^ (mid.length - j.val)) •
          (f a b (mid.eraseIdx j.val) -
            (f (mid.get j) b (mid.drop (j.val + 1))).comp
              (f a (mid.get j) (mid.take j.val)))

abbrev simplexToDGPoset {r : ℕ} (σ : DGNerveSimplex k r) : DGPoset k (Fin (r + 1)) where
  X := σ.X
  f := σ.f
  f_shifts := σ.f_shifts
  dg_eq := σ.dg_eq

noncomputable abbrev dgPosetPullbackRaw {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {s : ℕ} (g : Fin (s + 1) →o α) : DGNerveRaw k s :=
  open Classical in
  { X := fun i => P.X (g i)
    f := fun a b mid =>
      if IsStrictChain a b mid then
        if IsStrictChain (g a) (g b) (mid.map g) then
          P.f (g a) (g b) (mid.map g)
        else if h : mid = [] ∧ g a = g b then
          Eq.rec (motive := fun x _ => Total (P.X (g a)).C →ₗ[k] Total (P.X x).C)
            LinearMap.id h.2
        else 0
      else 0 }

lemma dgPosetPullbackRaw_eq_dgNervePullbackRaw {r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (σ : DGNerveSimplex k r) :
    dgPosetPullbackRaw (simplexToDGPoset σ) α.toOrderHom = dgNervePullbackRaw α σ.toDGNerveRaw := by
  classical
  refine congrArg (DGNerveRaw.mk (k := k) _) (funext fun a => funext fun b => funext fun mid => ?_)
  dsimp only [dgPosetPullbackRaw, dgNervePullbackRaw, simplexToDGPoset]
  by_cases h1 : IsStrictChain a b mid
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : IsStrictChain (α.toOrderHom a) (α.toOrderHom b) (mid.map α.toOrderHom)
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : mid = [] ∧ α.toOrderHom a = α.toOrderHom b
      · rw [dif_pos h3, dif_pos h3]
      · rw [dif_neg h3, dif_neg h3]
  · rw [if_neg h1, if_neg h1]

lemma posetPb_f_strict {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {s : ℕ} (g : Fin (s + 1) →o α)
    {a b : Fin (s + 1)} {mid : List (Fin (s + 1))}
    (h1 : IsStrictChain a b mid)
    (h2 : IsStrictChain (g a) (g b) (mid.map g)) :
    (dgPosetPullbackRaw P g).f a b mid = P.f (g a) (g b) (mid.map g) := by
  change (if IsStrictChain a b mid then _ else 0) = _
  rw [if_pos h1, if_pos h2]

lemma posetPb_f_id {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {s : ℕ} (g : Fin (s + 1) →o α)
    {a b : Fin (s + 1)} (h1 : a < b) (h2 : g a = g b) :
    (dgPosetPullbackRaw P g).f a b [] =
      Eq.rec (motive := fun x _ => Total (P.X (g a)).C →ₗ[k] Total (P.X x).C)
        LinearMap.id h2 := by
  change (if IsStrictChain a b [] then _ else 0) = _
  have hns : ¬ IsStrictChain (g a) (g b) ([] : List α) := by
    rw [isStrictChain_lt_of_nil, h2]; exact lt_irrefl _
  rw [if_pos (isStrictChain_lt_of_nil.mpr h1), if_neg (by simpa using hns), dif_pos ⟨rfl, h2⟩]

lemma posetPb_f_zero_nonnil {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {s : ℕ} (g : Fin (s + 1) →o α)
    {a b : Fin (s + 1)} {mid : List (Fin (s + 1))}
    (hne : mid ≠ [])
    (hns : ¬ IsStrictChain (g a) (g b) (mid.map g)) :
    (dgPosetPullbackRaw P g).f a b mid = 0 := by
  change (if IsStrictChain a b mid then _ else 0) = 0
  by_cases h1 : IsStrictChain a b mid
  · rw [if_pos h1, if_neg hns, dif_neg (fun hc => hne hc.1)]
  · rw [if_neg h1]

lemma dgPosetPullbackRaw_zero_of_not_strict {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {s : ℕ} (g : Fin (s + 1) →o α)
    (a b : Fin (s + 1)) (mid : List (Fin (s + 1))) (h : ¬ IsStrictChain a b mid) :
    (dgPosetPullbackRaw P g).f a b mid = 0 := by
  change (if IsStrictChain a b mid then _ else 0) = 0
  rw [if_neg h]

lemma dgPosetPullbackRaw_shifts {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {s : ℕ} (g : Fin (s + 1) →o α)
    (a b : Fin (s + 1)) (mid : List (Fin (s + 1))) (h : IsStrictChain a b mid) :
    ShiftsDegree ((dgPosetPullbackRaw P g).f a b mid) (mid.length : ℤ) := by
  change ShiftsDegree (if IsStrictChain a b mid then _ else 0) (mid.length : ℤ)
  rw [if_pos h]
  split_ifs with h1 h2
  · have := P.f_shifts (g a) (g b) (mid.map g) h1
    simpa [List.length_map] using this
  · rcases h2 with ⟨rfl, hab⟩
    exact eqRec_id_shifts (X := P.X) hab
  · exact shiftsDegree_zero _

lemma dgPosetPullbackRaw_dg_eq {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {s : ℕ} (gHom : Fin (s + 1) →o α)
    (a b : Fin (s + 1)) (mid : List (Fin (s + 1))) (h : IsStrictChain a b mid) :
    let τ := dgPosetPullbackRaw P gHom
    dHom (τ.X a) (τ.X b) mid.length (τ.f a b mid) =
      ∑ j : Fin mid.length,
        ((-1 : ℤ) ^ (mid.length - j.val)) •
          (τ.f a b (mid.eraseIdx j.val) -
            (τ.f (mid.get j) b (mid.drop (j.val + 1))).comp
              (τ.f a (mid.get j) (mid.take j.val))) := by
  intro τ
  set g : Fin (s + 1) → α := ⇑gHom
  have hg : Monotone g := gHom.monotone
  by_cases hstrict : IsStrictChain (g a) (g b) (mid.map g)
  · have hLHS : τ.f a b mid = P.f (g a) (g b) (mid.map g) := posetPb_f_strict P gHom h hstrict
    rw [hLHS]
    have hσ := P.dg_eq (g a) (g b) (mid.map g) hstrict
    change dHom (P.X (g a)) (P.X (g b)) mid.length (P.f (g a) (g b) (mid.map g)) = _
    conv_lhs => rw [← List.length_map g (as := mid)]
    rw [hσ]
    refine Fintype.sum_equiv (finCongr (List.length_map g)) _ _ ?_
    intro x
    set j : Fin mid.length := finCongr (List.length_map g) x
    have hjx : x.val = j.val := rfl
    have her : IsStrictChain a b (mid.eraseIdx j.val) := isStrictChain_eraseIdx h j
    have htk : IsStrictChain a (mid.get j) (mid.take j.val) := isStrictChain_take h j
    have hdr : IsStrictChain (mid.get j) b (mid.drop (j.val + 1)) := isStrictChain_drop h j
    have her_g : IsStrictChain (g a) (g b) ((mid.eraseIdx j.val).map g) := by
      have hsub : (a :: (mid.eraseIdx j.val ++ [b])).Sublist (a :: (mid ++ [b])) :=
        List.Sublist.cons_cons _ (List.Sublist.append_right (List.eraseIdx_sublist _ _) _)
      simpa [IsStrictChain] using isStrictChain_map_sublist hstrict hsub
    have htk_g : IsStrictChain (g a) (g (mid.get j)) ((mid.take j.val).map g) := by
      have ht := isStrictChain_map_sublist hstrict (sublist_take_of_get a b mid j)
      rwa [List.map_cons, List.map_append, List.map_singleton] at ht
    have hdr_g : IsStrictChain (g (mid.get j)) (g b) ((mid.drop (j.val + 1)).map g) := by
      have hd := isStrictChain_map_sublist hstrict (sublist_drop_of_get a b mid j)
      rwa [List.map_cons, List.map_append, List.map_singleton] at hd
    have hf_er : τ.f a b (mid.eraseIdx j.val) = P.f (g a) (g b) ((mid.map g).eraseIdx x.val) := by
      rw [posetPb_f_strict P gHom her her_g, ← List.eraseIdx_map, hjx]
    have hget : (mid.map g).get x = g (mid.get j) := by
      simp [List.get_eq_getElem, hjx]
    have hf_tk : τ.f a (mid.get j) (mid.take j.val) =
        P.f (g a) (g (mid.get j)) ((mid.map g).take x.val) := by
      rw [posetPb_f_strict P gHom htk htk_g, List.map_take, hjx]
    have hf_dr : τ.f (mid.get j) b (mid.drop (j.val + 1)) =
        P.f (g (mid.get j)) (g b) ((mid.map g).drop (x.val + 1)) := by
      rw [posetPb_f_strict P gHom hdr hdr_g, List.map_drop, hjx]
    rw [hf_er, hf_tk, hf_dr]
    have hpow : ((-1 : ℤ) ^ ((mid.map g).length - x.val)) = ((-1 : ℤ) ^ (mid.length - j.val)) := by
      rw [hjx, List.length_map]
    rw [hpow]
    congr 2
    have : ∀ (u : α) (hu : u = g (mid.get j)),
        (P.f u (g b) ((mid.map g).drop (x.val + 1))).comp
          (P.f (g a) u ((mid.map g).take x.val)) =
        (P.f (g (mid.get j)) (g b) ((mid.map g).drop (x.val + 1))).comp
          (P.f (g a) (g (mid.get j)) ((mid.map g).take x.val)) := by
      rintro _ rfl; rfl
    exact this _ hget
  · cases hmid : mid with
    | nil =>
      subst hmid
      have hab_lt : a < b := isStrictChain_lt_of_nil.mp h
      have hab_eq : g a = g b := by
        by_contra hne
        exact hstrict (isStrictChain_lt_of_nil.mpr (lt_of_le_of_ne (hg (le_of_lt hab_lt)) hne))
      simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
      rw [posetPb_f_id P gHom hab_lt hab_eq]
      exact dHom_eqRec_id (X := P.X) hab_eq
    | cons c rest =>
      subst hmid
      have hLHS : τ.f a b (c :: rest) = 0 := posetPb_f_zero_nonnil P gHom (by simp) hstrict
      rw [hLHS, dHom_zero]
      symm
      cases rest with
      | nil =>
        simp only [List.length_singleton, Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero,
          pow_one, List.eraseIdx_zero, List.tail_cons, List.get_eq_getElem,
          List.getElem_cons_zero, Nat.zero_add, List.drop_one, List.take_zero]
        have hac : a < c := by simpa [IsStrictChain] using (List.pairwise_cons.mp h).1 c (by simp)
        have hcb : c < b := by
          have h2 := (List.pairwise_cons.mp h).2
          simpa using (List.pairwise_cons.mp h2).1 b (by simp)
        have hab : a < b := lt_trans hac hcb
        have hgac : g a ≤ g c := hg (le_of_lt hac)
        have hgcb : g c ≤ g b := hg (le_of_lt hcb)
        have hnotboth : ¬ (g a < g c ∧ g c < g b) := by
          rintro ⟨h1, h2⟩
          apply hstrict
          simp [IsStrictChain, h1, h2, lt_trans h1 h2]
        have hcases : g a = g c ∨ g c = g b := by
          by_contra hne
          push Not at hne
          exact hnotboth ⟨lt_of_le_of_ne hgac hne.1, lt_of_le_of_ne hgcb hne.2⟩
        rcases hcases with h1 | h2
        · by_cases h2' : g c = g b
          · have h3 : g a = g b := h1.trans h2'
            rw [posetPb_f_id P gHom hab h3, posetPb_f_id P gHom hac h1,
              posetPb_f_id P gHom hcb h2', eqRec_id_comp_id h1 h2', sub_self, smul_zero]
          · have hcb_lt : g c < g b := lt_of_le_of_ne hgcb h2'
            have hab_lt : g a < g b := h1 ▸ hcb_lt
            rw [posetPb_f_strict P gHom (isStrictChain_lt_of_nil.mpr hab)
              (isStrictChain_lt_of_nil.mpr hab_lt),
              posetPb_f_id P gHom hac h1,
              posetPb_f_strict P gHom (isStrictChain_lt_of_nil.mpr hcb)
                (isStrictChain_lt_of_nil.mpr hcb_lt),
              eqRec_id_comp_left h1, eqRec_f_left P.f h1, sub_self, smul_zero]
        · by_cases h1' : g a = g c
          · have h3 : g a = g b := h1'.trans h2
            rw [posetPb_f_id P gHom hab h3, posetPb_f_id P gHom hac h1',
              posetPb_f_id P gHom hcb h2, eqRec_id_comp_id h1' h2, sub_self, smul_zero]
          · have hac_lt : g a < g c := lt_of_le_of_ne hgac h1'
            have hab_lt : g a < g b := h2 ▸ hac_lt
            rw [posetPb_f_strict P gHom (isStrictChain_lt_of_nil.mpr hab)
              (isStrictChain_lt_of_nil.mpr hab_lt),
              posetPb_f_strict P gHom (isStrictChain_lt_of_nil.mpr hac)
                (isStrictChain_lt_of_nil.mpr hac_lt),
              posetPb_f_id P gHom hcb h2,
              eqRec_id_comp_right h2, eqRec_f_right P.f h2, sub_self, smul_zero]
      | cons c2 rest2 =>
        set M := c :: c2 :: rest2 with hM_def
        have hm2 : 2 ≤ M.length := by simp [M]
        set v := a :: (M ++ [b])
        have hv_len : v.length = M.length + 2 := by simp [v]
        have hex : ∃ (t : ℕ) (ht : t + 1 < v.length),
            g (v[t]'(Nat.lt_of_succ_lt ht)) = g (v[t + 1]'ht) := by
          by_contra hno
          push Not at hno
          have hpw : (v.map g).Pairwise (· < ·) :=
            (pairwise_lt_of_monotone_iff hg v h).mpr hno
          exact hstrict (by simpa [v, IsStrictChain] using hpw)
        obtain ⟨t, ht, hgt⟩ := hex
        have hzero_len : ∀ (u w : Fin (s + 1)) (l : List (Fin (s + 1))),
            l ≠ [] → ¬ IsStrictChain (g u) (g w) (l.map g) → τ.f u w l = 0 :=
          fun _ _ _ hl hns => posetPb_f_zero_nonnil P gHom hl hns
        by_cases hother : ∃ (t' : ℕ) (ht' : t' + 1 < v.length),
            t' ≠ t ∧ g (v[t']'(Nat.lt_of_succ_lt ht')) = g (v[t' + 1]'ht')
        · obtain ⟨t', ht', hne, hgt'⟩ := hother
          apply Finset.sum_eq_zero
          intro j _
          have hsub_zero : ∀ (u w : Fin (s + 1)) (l : List (Fin (s + 1))),
              (u :: (l ++ [w])).length = M.length + 1 →
              u :: (l ++ [w]) = v.eraseIdx (j.val + 1) →
              τ.f u w l = 0 := by
            intro u w l hlu hdel
            apply hzero_len u w l (by intro hl; simp [hl] at hlu; omega)
            intro hstr
            have hpw : ((v.eraseIdx (j.val + 1)).map g).Pairwise (· < ·) := by
              rw [← hdel]; simpa [IsStrictChain] using hstr
            have hsurv : (t + 1 < j.val + 1 ∨ j.val + 1 < t) ∨
                (t' + 1 < j.val + 1 ∨ j.val + 1 < t') ∨
                (g (v[j.val]'(by omega)) = g (v[j.val + 2]'(by omega))) := by
              by_cases h1 : t + 1 < j.val + 1 ∨ j.val + 1 < t
              · exact Or.inl h1
              · by_cases h2 : t' + 1 < j.val + 1 ∨ j.val + 1 < t'
                · exact Or.inr (Or.inl h2)
                · right; right
                  have ht_cases : t = j.val ∨ t = j.val + 1 := by omega
                  have ht'_cases : t' = j.val ∨ t' = j.val + 1 := by omega
                  rcases ht_cases with rfl | rfl <;> rcases ht'_cases with rfl | rfl
                  · exact absurd rfl hne
                  · exact hgt.trans hgt'
                  · exact hgt'.trans hgt
                  · exact absurd rfl hne
            have hcontra : ∀ (p : ℕ) (hp : p + 1 < v.length),
                g (v[p]'(Nat.lt_of_succ_lt hp)) = g (v[p + 1]'hp) →
                (p + 1 < j.val + 1 ∨ j.val + 1 < p) → False := by
              intro p hp hgp hdisj
              rcases hdisj with hlt | hgt_j
              · have hlen_er : (v.eraseIdx (j.val + 1)).length = v.length - 1 :=
                  List.length_eraseIdx_of_lt (by omega)
                have h1 : (v.eraseIdx (j.val + 1))[p]'(by omega) = v[p]'(Nat.lt_of_succ_lt hp) :=
                  List.getElem_eraseIdx_of_lt (by omega) (by omega)
                have h2 : (v.eraseIdx (j.val + 1))[p + 1]'(by omega) = v[p + 1]'hp :=
                  List.getElem_eraseIdx_of_lt (by omega) hlt
                have hltp := List.pairwise_iff_getElem.mp hpw p (p + 1)
                  (by simp [hlen_er]; omega) (by simp [hlen_er]; omega) (Nat.lt_succ_self p)
                simp only [List.getElem_map, h1, h2, hgp] at hltp
                exact lt_irrefl _ hltp
              · have hlen_er : (v.eraseIdx (j.val + 1)).length = v.length - 1 :=
                  List.length_eraseIdx_of_lt (by omega)
                have h1 : (v.eraseIdx (j.val + 1))[p - 1]'(by omega) =
                    v[p]'(Nat.lt_of_succ_lt hp) := by
                  rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
                  congr 1; omega
                have h2 : (v.eraseIdx (j.val + 1))[p]'(by omega) = v[p + 1]'hp :=
                  List.getElem_eraseIdx_of_ge (by omega) (by omega)
                have hltp := List.pairwise_iff_getElem.mp hpw (p - 1) p
                  (by simp [hlen_er]; omega) (by simp [hlen_er]; omega) (by omega)
                simp only [List.getElem_map, h1, h2, hgp] at hltp
                exact lt_irrefl _ hltp
            rcases hsurv with hs | hs | htriple
            · exact hcontra t ht hgt hs
            · exact hcontra t' ht' hgt' hs
            · have hlen_er : (v.eraseIdx (j.val + 1)).length = v.length - 1 :=
                List.length_eraseIdx_of_lt (by omega)
              have h1 : (v.eraseIdx (j.val + 1))[j.val]'(by omega) = v[j.val]'(by omega) :=
                List.getElem_eraseIdx_of_lt (by omega) (Nat.lt_succ_self _)
              have h2 : (v.eraseIdx (j.val + 1))[j.val + 1]'(by omega) = v[j.val + 2]'(by omega) :=
                List.getElem_eraseIdx_of_ge (by omega) le_rfl
              have hltp := List.pairwise_iff_getElem.mp hpw j.val (j.val + 1)
                (by simp [hlen_er]; omega) (by simp [hlen_er]; omega) (Nat.lt_succ_self _)
              simp only [List.getElem_map, h1, h2, htriple] at hltp
              exact lt_irrefl _ hltp
          have her0 : τ.f a b (M.eraseIdx j.val) = 0 := by
            apply hsub_zero a b (M.eraseIdx j.val)
            · simp [List.length_eraseIdx_of_lt j.isLt]; omega
            · simp [v, List.eraseIdx_cons_succ, List.eraseIdx_append_of_lt_length j.isLt]
          have hcomp0 : (τ.f (M.get j) b (M.drop (j.val + 1))).comp
              (τ.f a (M.get j) (M.take j.val)) = 0 := by
            have hside : (t + 1 ≤ j.val + 1 ∧ 1 ≤ j.val) ∨
                (j.val + 1 ≤ t ∧ j.val + 1 < M.length) ∨
                (t' + 1 ≤ j.val + 1 ∧ 1 ≤ j.val) ∨
                (j.val + 1 ≤ t' ∧ j.val + 1 < M.length) := by omega
            have htk_eq : a :: (M.take j.val ++ [M.get j]) = v.take (j.val + 2) := by
              simp only [v, List.take_succ_cons]
              congr 1
              rw [List.take_append_of_le_length (by omega)]
              simpa [List.get_eq_getElem] using (List.take_succ_eq_append_getElem j.isLt).symm
            have hdr_eq : M.get j :: (M.drop (j.val + 1) ++ [b]) = v.drop (j.val + 1) := by
              simp only [v, List.drop_succ_cons]
              rw [List.drop_append_of_le_length (by omega), ← List.cons_append]
              congr 1
              simpa [List.get_eq_getElem] using (List.cons_getElem_drop_succ (h := j.isLt))
            have hleft0 : ∀ (p : ℕ) (hp : p + 1 < v.length),
                g (v[p]'(Nat.lt_of_succ_lt hp)) = g (v[p + 1]'hp) →
                p + 1 ≤ j.val + 1 → 1 ≤ j.val → τ.f a (M.get j) (M.take j.val) = 0 := by
              intro p hp hgp hle hj1
              apply hzero_len _ _ _
                (by intro h0; have := congrArg List.length h0
                    rw [List.length_take_of_le (le_of_lt j.isLt), List.length_nil] at this; omega)
              intro hstr
              have hpw : ((v.take (j.val + 2)).map g).Pairwise (· < ·) := by
                rw [← htk_eq, List.map_cons, List.map_append, List.map_singleton]; exact hstr
              have hltp := List.pairwise_iff_getElem.mp hpw p (p + 1)
                (by simp; omega) (by simp; omega) (Nat.lt_succ_self p)
              simp only [List.getElem_map, List.getElem_take, hgp] at hltp
              exact lt_irrefl _ hltp
            have hright0 : ∀ (p : ℕ) (hp : p + 1 < v.length),
                g (v[p]'(Nat.lt_of_succ_lt hp)) = g (v[p + 1]'hp) →
                j.val + 1 ≤ p → j.val + 1 < M.length →
                τ.f (M.get j) b (M.drop (j.val + 1)) = 0 := by
              intro p hp hgp hge hjlt
              apply hzero_len _ _ _
                (by intro h0; have := congrArg List.length h0
                    rw [List.length_drop] at this; simp at this; omega)
              intro hstr
              have hpw : ((v.drop (j.val + 1)).map g).Pairwise (· < ·) := by
                rw [← hdr_eq]; simpa [IsStrictChain] using hstr
              have hltp := List.pairwise_iff_getElem.mp hpw (p - (j.val + 1)) (p - (j.val + 1) + 1)
                (by simp; omega) (by simp; omega) (Nat.lt_succ_self _)
              simp only [List.getElem_map, List.getElem_drop] at hltp
              have hi1 : j.val + 1 + (p - (j.val + 1)) = p := by omega
              have hi2 : j.val + 1 + (p - (j.val + 1) + 1) = p + 1 := by omega
              simp only [hi1, hi2, hgp] at hltp
              exact lt_irrefl _ hltp
            rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hleft0 t ht hgt h1 h2, LinearMap.comp_zero]
            · rw [hright0 t ht hgt h1 h2, LinearMap.zero_comp]
            · rw [hleft0 t' ht' hgt' h1 h2, LinearMap.comp_zero]
            · rw [hright0 t' ht' hgt' h1 h2, LinearMap.zero_comp]
          rw [her0, hcomp0, sub_self, smul_zero]
        · push Not at hother
          have huniq : ∀ (p : ℕ) (hp : p + 1 < v.length), p ≠ t →
              g (v[p]'(Nat.lt_of_succ_lt hp)) ≠ g (v[p + 1]'hp) :=
            fun p hp hne => hother p hp hne
          by_cases ht0 : t = 0
          · subst ht0
            have hga : g a = g (M.get ⟨0, by omega⟩) := by
              simpa [v, M] using hgt
            apply Finset.sum_eq_zero
            intro j _
            by_cases hj0 : j.val = 0
            · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hj_eq]
              have htail_strict : IsStrictChain (g (M.get ⟨0, by omega⟩)) (g b)
                  ((M.drop 1).map g) := by
                have hpw : ((v.drop 1).map g).Pairwise (· < ·) := by
                  rw [pairwise_lt_of_monotone_iff hg (v.drop 1) (h.sublist (List.drop_sublist 1 v))]
                  intro i hi
                  simp only [List.getElem_drop]
                  exact huniq (1 + i) (by simp at hi; omega) (by omega)
                simpa [v, M, IsStrictChain] using hpw
              have her_eq : M.eraseIdx 0 = M.drop 1 := by simp [M]
              have her_strict : IsStrictChain (g a) (g b) ((M.eraseIdx 0).map g) := by
                rw [hga, her_eq]; exact htail_strict
              have her_lt : IsStrictChain a b (M.eraseIdx 0) :=
                isStrictChain_eraseIdx h ⟨0, by omega⟩
              have hdr_lt : IsStrictChain (M.get ⟨0, by omega⟩) b (M.drop 1) :=
                isStrictChain_drop h ⟨0, by omega⟩
              have htk_lt : IsStrictChain a (M.get ⟨0, by omega⟩) [] :=
                isStrictChain_take h ⟨0, by omega⟩
              have hf1 : τ.f a b (M.eraseIdx 0) = P.f (g a) (g b) ((M.drop 1).map g) := by
                rw [posetPb_f_strict P gHom her_lt her_strict, her_eq]
              have hf2 : τ.f (M.get ⟨0, by omega⟩) b (M.drop 1) =
                  P.f (g (M.get ⟨0, by omega⟩)) (g b) ((M.drop 1).map g) :=
                posetPb_f_strict P gHom hdr_lt htail_strict
              have hf3 : τ.f a (M.get ⟨0, by omega⟩) [] =
                  Eq.rec (motive := fun x _ => Total (P.X (g a)).C →ₗ[k] Total (P.X x).C)
                    LinearMap.id hga :=
                posetPb_f_id P gHom (isStrictChain_lt_of_nil.mp htk_lt) hga
              simp only [Fin.val_zero, Nat.zero_add, List.take_zero]
              rw [hf1, hf2, hf3, eqRec_id_comp_left hga, eqRec_f_left P.f hga, sub_self, smul_zero]
            · have her0 : τ.f a b (M.eraseIdx j.val) = 0 := by
                apply hzero_len _ _ _
                  (by intro h0; have := congrArg List.length h0
                      rw [List.length_eraseIdx_of_lt j.isLt] at this; simp at this; omega)
                intro hstr
                have h1 : (M.eraseIdx j.val)[0]'(by rw [List.length_eraseIdx_of_lt j.isLt]; omega) =
                    M.get ⟨0, by omega⟩ := by
                  simpa [List.get_eq_getElem] using List.getElem_eraseIdx_of_lt (l := M) (i :=
                    j.val) (j := 0) (by rw [List.length_eraseIdx_of_lt j.isLt]; omega) (by omega)
                have hltp := (List.pairwise_cons.mp hstr).1 (g (M.get ⟨0, by omega⟩))
                  (by
                    rw [← h1]
                    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
                rw [hga] at hltp; exact lt_irrefl _ hltp
              have htk0 : τ.f a (M.get j) (M.take j.val) = 0 := by
                apply hzero_len _ _ _
                  (by intro h0; have := congrArg List.length h0
                      rw [List.length_take_of_le (le_of_lt j.isLt), List.length_nil] at this; omega)
                intro hstr
                have h1 :
                  (M.take j.val)[0]'(by rw [List.length_take_of_le (le_of_lt j.isLt)]; omega) =
                    M.get ⟨0, by omega⟩ := by
                  simp [List.get_eq_getElem]
                have hltp := (List.pairwise_cons.mp hstr).1 (g (M.get ⟨0, by omega⟩))
                  (by
                    rw [← h1]
                    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
                rw [hga] at hltp; exact lt_irrefl _ hltp
              rw [her0, htk0, LinearMap.comp_zero, sub_self, smul_zero]
          · by_cases htm : t = M.length
            · subst htm
              have hgb : g (M.get ⟨M.length - 1, by omega⟩) = g b := by
                have h1 : v[M.length]'(by omega) = M.get ⟨M.length - 1, by omega⟩ := by
                  obtain ⟨m0, hm0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M.length ≠ 0)
                  simp only [v, List.get_eq_getElem]
                  have : (a :: (M ++ [b]))[m0 + 1]'(by simp; omega) = M[m0]'(by omega) := by
                    simp [List.getElem_append_left (by omega : m0 < M.length)]
                  simpa [hm0] using this
                have h2 : v[M.length + 1]'(by omega) = b := by
                  simp [v, List.getElem_append_right (le_refl M.length)]
                exact (congrArg g h1).symm.trans (hgt.trans (congrArg g h2))
              apply Finset.sum_eq_zero
              intro j _
              by_cases hjm : j.val = M.length - 1
              · have hj_eq : j = ⟨M.length - 1, by omega⟩ := Fin.ext hjm
                rw [hj_eq]
                have hinit_strict : IsStrictChain (g a) (g (M.get ⟨M.length - 1, by omega⟩))
                    ((M.take (M.length - 1)).map g) := by
                  have hpw : ((v.take (M.length + 1)).map g).Pairwise (· < ·) := by
                    rw [pairwise_lt_of_monotone_iff hg (v.take (M.length + 1))
                      (h.sublist (List.take_sublist _ v))]
                    intro i hi
                    simp only [List.getElem_take]
                    exact huniq i (by simp at hi; omega) (by simp at hi; omega)
                  have hveq : v.take (M.length + 1) =
                      a :: (M.take (M.length - 1) ++ [M.get ⟨M.length - 1, by omega⟩]) := by
                    simp only [v, List.take_succ_cons]
                    congr 1
                    rw [List.take_append_of_le_length le_rfl, List.take_length]
                    have hm_eq : (M.length - 1) + 1 = M.length := by omega
                    have := List.take_succ_eq_append_getElem (l := M) (i := M.length - 1) (by omega)
                    rw [hm_eq, List.take_length] at this
                    simpa [List.get_eq_getElem] using this
                  rw [hveq, List.map_cons, List.map_append, List.map_singleton] at hpw
                  exact hpw
                have her_eq : M.eraseIdx (M.length - 1) = M.take (M.length - 1) := by
                  have hm_eq : (M.length - 1) + 1 = M.length := by omega
                  have hsplit : M = M.take (M.length - 1) ++
                      [M[M.length - 1]'(by omega)] := by
                    have := List.take_succ_eq_append_getElem (l := M) (i := M.length - 1) (by omega)
                    rwa [hm_eq, List.take_length] at this
                  conv_lhs => rw [hsplit]
                  rw [List.eraseIdx_append_of_length_le (by simp; omega)]
                  simp [List.length_take_of_le (by omega : M.length - 1 ≤ M.length)]
                have her_strict : IsStrictChain (g a) (g b)
                    ((M.eraseIdx (M.length - 1)).map g) := by
                  rw [← hgb, her_eq]; exact hinit_strict
                have her_lt : IsStrictChain a b (M.eraseIdx (M.length - 1)) :=
                  isStrictChain_eraseIdx h ⟨M.length - 1, by omega⟩
                have htk_lt : IsStrictChain a (M.get ⟨M.length - 1, by omega⟩)
                    (M.take (M.length - 1)) :=
                  isStrictChain_take h ⟨M.length - 1, by omega⟩
                have hdr_nil : M.drop (M.length - 1 + 1) = [] := by
                  rw [Nat.sub_add_cancel (by omega)]; exact List.drop_length
                have hdr_lt : IsStrictChain (M.get ⟨M.length - 1, by omega⟩) b [] := by
                  rw [← hdr_nil]; exact isStrictChain_drop h ⟨M.length - 1, by omega⟩
                have hf1 : τ.f a b (M.eraseIdx (M.length - 1)) =
                    P.f (g a) (g b) ((M.take (M.length - 1)).map g) := by
                  rw [posetPb_f_strict P gHom her_lt her_strict, her_eq]
                have hf2 : τ.f a (M.get ⟨M.length - 1, by omega⟩) (M.take (M.length - 1)) =
                    P.f (g a) (g (M.get ⟨M.length - 1, by omega⟩))
                      ((M.take (M.length - 1)).map g) :=
                  posetPb_f_strict P gHom htk_lt hinit_strict
                have hf3 : τ.f (M.get ⟨M.length - 1, by omega⟩) b (M.drop (M.length - 1 + 1)) =
                    Eq.rec (motive := fun x _ =>
                      Total (P.X (g (M.get ⟨M.length - 1, by omega⟩))).C →ₗ[k] Total (P.X x).C)
                      LinearMap.id hgb := by
                  rw [hdr_nil]
                  exact posetPb_f_id P gHom (isStrictChain_lt_of_nil.mp hdr_lt) hgb
                rw [hf1, hf2, hf3, eqRec_id_comp_right hgb, eqRec_f_right P.f hgb, sub_self,
                  smul_zero]
              · have her0 : τ.f a b (M.eraseIdx j.val) = 0 := by
                  apply hzero_len _ _ _
                    (by intro h0; have := congrArg List.length h0
                        rw [List.length_eraseIdx_of_lt j.isLt] at this; simp at this; omega)
                  intro hstr
                  have hmem : M.get ⟨M.length - 1, by omega⟩ ∈ M.eraseIdx j.val := by
                    have hlen : (M.eraseIdx j.val).length = M.length - 1 :=
                      List.length_eraseIdx_of_lt j.isLt
                    have hget : (M.eraseIdx j.val)[M.length - 2]'(by omega) =
                        M.get ⟨M.length - 1, by omega⟩ := by
                      rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
                      simp [List.get_eq_getElem]
                      have : M.length - 2 + 1 = M.length - 1 := by omega
                      simp only [this]
                    rw [← hget]; exact List.getElem_mem _
                  have hpw2 := (List.pairwise_cons.mp hstr).2
                  have hltp := (List.pairwise_append.mp hpw2).2.2
                    (g (M.get ⟨M.length - 1, by omega⟩)) (List.mem_map_of_mem hmem)
                    (g b) (by simp)
                  rw [hgb] at hltp; exact lt_irrefl _ hltp
                have hdr0 : τ.f (M.get j) b (M.drop (j.val + 1)) = 0 := by
                  apply hzero_len _ _ _
                    (by intro h0; have := congrArg List.length h0; simp at this; omega)
                  intro hstr
                  have hmem : M.get ⟨M.length - 1, by omega⟩ ∈ M.drop (j.val + 1) := by
                    have hget : (M.drop (j.val + 1))[M.length - 1 - (j.val + 1)]'(by simp; omega) =
                        M.get ⟨M.length - 1, by omega⟩ := by
                      rw [List.getElem_drop]; simp [List.get_eq_getElem]; congr 1; omega
                    rw [← hget]; exact List.getElem_mem _
                  have hpw2 := (List.pairwise_cons.mp hstr).2
                  have hltp := (List.pairwise_append.mp hpw2).2.2
                    (g (M.get ⟨M.length - 1, by omega⟩)) (List.mem_map_of_mem hmem)
                    (g b) (by simp)
                  rw [hgb] at hltp; exact lt_irrefl _ hltp
                rw [her0, hdr0, LinearMap.zero_comp, sub_self, smul_zero]
            · have hgm : g (M.get ⟨t - 1, by omega⟩) = g (M.get ⟨t, by omega⟩) := by
                have h1 : v[t]'(by omega) = M.get ⟨t - 1, by omega⟩ := by
                  cases t with
                  | zero => omega
                  | succ t0 =>
                    simp [v, List.get_eq_getElem,
                      List.getElem_append_left (by omega : t0 < M.length)]
                have h2 : v[t + 1]'(by omega) = M.get ⟨t, by omega⟩ := by
                  simp [v, List.get_eq_getElem, List.getElem_append_left (by omega : t < M.length)]
                rw [← h1, ← h2]; exact hgt
              have hcomp_all : ∀ j : Fin M.length,
                  (τ.f (M.get j) b (M.drop (j.val + 1))).comp
                    (τ.f a (M.get j) (M.take j.val)) = 0 := by
                intro j
                by_cases hj : j.val < t
                · have hdr0 : τ.f (M.get j) b (M.drop (j.val + 1)) = 0 := by
                    apply hzero_len _ _ _
                      (by intro h0; have := congrArg List.length h0; simp at this; omega)
                    intro hstr
                    by_cases hjt : j.val = t - 1
                    · have hmem : M.get ⟨t, by omega⟩ ∈ M.drop (j.val + 1) := by
                        have hget : (M.drop (j.val + 1))[0]'(by simp; omega) = M.get ⟨t,
                          by omega⟩ := by
                          rw [List.getElem_drop]; simp [List.get_eq_getElem]; congr 1; omega
                        rw [← hget]; exact List.getElem_mem _
                      have hltp := (List.pairwise_cons.mp hstr).1 (g (M.get ⟨t, by omega⟩))
                        (List.mem_append_left _ (List.mem_map_of_mem hmem))
                      have hjeq : M.get j = M.get ⟨t - 1, by omega⟩ := by congr 1; ext; exact hjt
                      rw [hjeq, hgm] at hltp; exact lt_irrefl _ hltp
                    · have hpw2 := (List.pairwise_append.mp (List.pairwise_cons.mp hstr).2).1
                      have hltp := List.pairwise_iff_getElem.mp hpw2
                        (t - 1 - (j.val + 1)) (t - (j.val + 1))
                        (by simp; omega) (by simp; omega) (by omega)
                      simp only [List.getElem_map, List.getElem_drop] at hltp
                      have he1 : j.val + 1 + (t - 1 - (j.val + 1)) = t - 1 := by omega
                      have he2 : j.val + 1 + (t - (j.val + 1)) = t := by omega
                      simp only [he1, he2] at hltp
                      simp only [List.get_eq_getElem] at hgm
                      rw [hgm] at hltp; exact lt_irrefl _ hltp
                  rw [hdr0, LinearMap.zero_comp]
                · have htk0 : τ.f a (M.get j) (M.take j.val) = 0 := by
                    apply hzero_len _ _ _
                      (by intro h0; have := congrArg List.length h0
                          rw [List.length_take_of_le (le_of_lt j.isLt),
                            List.length_nil] at this; omega)
                    intro hstr
                    by_cases hjt : j.val = t
                    · have hmem : M.get ⟨t - 1, by omega⟩ ∈ M.take j.val := by
                        have hget : (M.take j.val)[t -
                          1]'(by rw [List.length_take_of_le (le_of_lt j.isLt)]; omega) =
                            M.get ⟨t - 1, by omega⟩ := by
                          simp [List.get_eq_getElem]
                        rw [← hget]; exact List.getElem_mem _
                      have hpw2 := (List.pairwise_cons.mp hstr).2
                      have hltp := (List.pairwise_append.mp hpw2).2.2
                        (g (M.get ⟨t - 1, by omega⟩)) (List.mem_map_of_mem hmem)
                        (g (M.get j)) (by simp)
                      have hjeq : M.get j = M.get ⟨t, by omega⟩ := by congr 1; ext; exact hjt
                      rw [hjeq, hgm] at hltp; exact lt_irrefl _ hltp
                    · have hpw2 := (List.pairwise_append.mp (List.pairwise_cons.mp hstr).2).1
                      have hltp := List.pairwise_iff_getElem.mp hpw2
                        (t - 1) t (by simp [List.length_take_of_le (le_of_lt j.isLt)]; omega)
                        (by simp [List.length_take_of_le (le_of_lt j.isLt)]; omega) (by omega)
                      simp only [List.getElem_map, List.getElem_take] at hltp
                      simp only [List.get_eq_getElem] at hgm
                      rw [hgm] at hltp; exact lt_irrefl _ hltp
                  rw [htk0, LinearMap.comp_zero]
              set j1 : Fin M.length := ⟨t - 1, by omega⟩
              set j2 : Fin M.length := ⟨t, by omega⟩
              have hjne : j1 ≠ j2 := by
                intro heq; have := congrArg Fin.val heq; dsimp [j1, j2] at this; omega
              have her_other : ∀ j : Fin M.length,
                j ≠ j1 → j ≠ j2 → τ.f a b (M.eraseIdx j.val) = 0 := by
                intro j h1 h2
                have hj1 : j.val ≠ t - 1 := fun e => h1 (Fin.ext e)
                have hj2 : j.val ≠ t := fun e => h2 (Fin.ext e)
                apply hzero_len _ _ _
                  (by
                    intro h0; have := congrArg List.length h0
                    simp [List.length_eraseIdx_of_lt j.isLt] at this; omega)
                intro hstr
                have hpw2 := (List.pairwise_append.mp (List.pairwise_cons.mp hstr).2).1
                by_cases hltj : j.val < t - 1
                · have hltp := List.pairwise_iff_getElem.mp hpw2 (t - 2) (t - 1)
                    (by simp [List.length_eraseIdx_of_lt j.isLt]; omega)
                    (by simp [List.length_eraseIdx_of_lt j.isLt]; omega) (by omega)
                  simp only [List.getElem_map,
                    List.getElem_eraseIdx_of_ge
                      (by rw [List.length_eraseIdx_of_lt j.isLt]; omega) (by omega : j.val ≤ t - 2),
                    List.getElem_eraseIdx_of_ge
                      (by rw [List.length_eraseIdx_of_lt j.isLt]; omega)
                      (by omega : j.val ≤ t - 1)] at hltp
                  have he1 : t - 2 + 1 = t - 1 := by omega
                  have he2 : t - 1 + 1 = t := by omega
                  simp only [he1, he2] at hltp
                  simp only [List.get_eq_getElem] at hgm
                  rw [hgm] at hltp; exact lt_irrefl _ hltp
                · have hgtj : t < j.val := by omega
                  have hltp := List.pairwise_iff_getElem.mp hpw2 (t - 1) t
                    (by simp [List.length_eraseIdx_of_lt j.isLt]; omega)
                    (by simp [List.length_eraseIdx_of_lt j.isLt]; omega) (by omega)
                  have he1 : (M.eraseIdx j.val)[t -
                    1]'(by rw [List.length_eraseIdx_of_lt j.isLt]; omega) =
                      M[t - 1]'(by omega) :=
                    List.getElem_eraseIdx_of_lt
                      (by rw [List.length_eraseIdx_of_lt j.isLt]; omega) (by omega)
                  have he2 :
                    (M.eraseIdx j.val)[t]'(by rw [List.length_eraseIdx_of_lt j.isLt]; omega) =
                      M[t]'(by omega) :=
                    List.getElem_eraseIdx_of_lt
                      (by rw [List.length_eraseIdx_of_lt j.isLt]; omega) hgtj
                  simp only [List.getElem_map, he1, he2] at hltp
                  simp only [List.get_eq_getElem] at hgm
                  rw [hgm] at hltp; exact lt_irrefl _ hltp
              have hmap_eq : (M.eraseIdx j1.val).map g = (M.eraseIdx j2.val).map g := by
                apply List.ext_getElem
                · simp [List.length_eraseIdx_of_lt j1.isLt, List.length_eraseIdx_of_lt j2.isLt]
                · intro i hi1 hi2
                  simp only [List.getElem_map]
                  have hi1' : i < (M.eraseIdx j1.val).length := by simpa using hi1
                  have hi2' : i < (M.eraseIdx j2.val).length := by simpa using hi2
                  by_cases hi : i < t - 1
                  · rw [List.getElem_eraseIdx_of_lt hi1' hi,
                      List.getElem_eraseIdx_of_lt hi2' (by dsimp [j2]; omega)]
                  · by_cases hi' : i = t - 1
                    · subst hi'
                      rw [List.getElem_eraseIdx_of_ge hi1' (by dsimp [j1]; omega),
                        List.getElem_eraseIdx_of_lt hi2' (by dsimp [j2]; omega)]
                      have : t - 1 + 1 = t := by omega
                      simp only [this]
                      simpa [List.get_eq_getElem] using hgm.symm
                    · rw [List.getElem_eraseIdx_of_ge hi1' (by dsimp [j1]; omega),
                        List.getElem_eraseIdx_of_ge hi2' (by dsimp [j2]; omega)]
              have hf_eq : τ.f a b (M.eraseIdx j1.val) = τ.f a b (M.eraseIdx j2.val) := by
                have h1 := isStrictChain_eraseIdx h j1
                have h2 := isStrictChain_eraseIdx h j2
                have hne1 : M.eraseIdx j1.val ≠ [] := by
                  intro h0; have := congrArg List.length h0
                  simp [List.length_eraseIdx_of_lt j1.isLt] at this; omega
                have hne2 : M.eraseIdx j2.val ≠ [] := by
                  intro h0; have := congrArg List.length h0
                  simp [List.length_eraseIdx_of_lt j2.isLt] at this; omega
                by_cases hstr1 : IsStrictChain (g a) (g b) ((M.eraseIdx j1.val).map g)
                · have hstr2 : IsStrictChain (g a) (g b) ((M.eraseIdx j2.val).map g) := by
                    rwa [← hmap_eq]
                  rw [posetPb_f_strict P gHom h1 hstr1, posetPb_f_strict P gHom h2 hstr2, hmap_eq]
                · have hstr2 : ¬ IsStrictChain (g a) (g b) ((M.eraseIdx j2.val).map g) := by
                    rwa [← hmap_eq]
                  rw [posetPb_f_zero_nonnil P gHom hne1 hstr1,
                    posetPb_f_zero_nonnil P gHom hne2 hstr2]
              have hsum_eq : ∑ j : Fin M.length,
                  ((-1 : ℤ) ^ (M.length - j.val)) •
                    (τ.f a b (M.eraseIdx j.val) -
                      (τ.f (M.get j) b (M.drop (j.val + 1))).comp
                        (τ.f a (M.get j) (M.take j.val))) =
                  ((-1 : ℤ) ^ (M.length - j1.val)) • τ.f a b (M.eraseIdx j1.val) +
                  ((-1 : ℤ) ^ (M.length - j2.val)) • τ.f a b (M.eraseIdx j2.val) := by
                trans ∑ j : Fin M.length,
                    ((-1 : ℤ) ^ (M.length - j.val)) • τ.f a b (M.eraseIdx j.val)
                · apply Finset.sum_congr rfl; intro j _; rw [hcomp_all j, sub_zero]
                · rw [← Finset.sum_subset (s₁ := {j1, j2}) (Finset.subset_univ _)]
                  · rw [Finset.sum_pair hjne]
                  · intro j _ hjmem
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjmem
                    rw [her_other j hjmem.1 hjmem.2, smul_zero]
              rw [hsum_eq, hf_eq]
              have hexp : M.length - j1.val = (M.length - j2.val) + 1 := by dsimp [j1, j2]; omega
              rw [hexp, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

noncomputable def dgPosetPullback {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {s : ℕ} (g : Fin (s + 1) →o α) : DGNerveSimplex k s where
  toDGNerveRaw := dgPosetPullbackRaw P g
  f_zero_of_not_strict := dgPosetPullbackRaw_zero_of_not_strict P g
  f_shifts := dgPosetPullbackRaw_shifts P g
  dg_eq := dgPosetPullbackRaw_dg_eq P g

noncomputable def dgNervePullback {r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (σ : DGNerveSimplex k r) :
    DGNerveSimplex k s :=
  dgPosetPullback (simplexToDGPoset σ) α.toOrderHom

lemma dgNervePullback_id {r : ℕ} (σ : DGNerveSimplex k r) :
    dgNervePullback (𝟙 ⦋r⦌) σ = σ := by
  apply dgNerveSimplex_ext
  cases σ with | mk raw h0 hsh hdg =>
  cases raw with | mk X f =>
  refine congrArg (DGNerveRaw.mk (k := k) X) (funext fun a => funext fun b => funext fun mid => ?_)
  change (dgPosetPullbackRaw (simplexToDGPoset ⟨⟨X, f⟩, h0, hsh, hdg⟩)
    (𝟙 ⦋r⦌ : ⦋r⦌ ⟶ ⦋r⦌).toOrderHom).f a b mid = f a b mid
  by_cases h : IsStrictChain a b mid
  · have h2 : IsStrictChain ((𝟙 ⦋r⦌ : ⦋r⦌ ⟶ ⦋r⦌).toOrderHom a)
        ((𝟙 ⦋r⦌ : ⦋r⦌ ⟶ ⦋r⦌).toOrderHom b) (mid.map (𝟙 ⦋r⦌ : ⦋r⦌ ⟶ ⦋r⦌).toOrderHom) := by
      simpa using h
    rw [posetPb_f_strict _ _ h h2]
    change f a b (mid.map id) = f a b mid
    rw [List.map_id]
  · rw [dgPosetPullbackRaw_zero_of_not_strict _ _ a b mid h]
    exact (h0 a b mid h).symm

lemma dgPosetPullback_comp {α : Type*} [PartialOrder α] (P : DGPoset k α)
    {r s : ℕ} (β : ⦋s⦌ ⟶ ⦋r⦌) (g : Fin (r + 1) →o α) :
    dgPosetPullback P (g.comp β.toOrderHom) = dgNervePullback β (dgPosetPullback P g) := by
  apply dgNerveSimplex_ext
  refine congrArg (DGNerveRaw.mk (k := k) _) (funext fun a => funext fun b => funext fun mid => ?_)
  change (dgPosetPullbackRaw P (g.comp β.toOrderHom)).f a b mid =
    (dgPosetPullbackRaw (simplexToDGPoset (dgPosetPullback P g)) β.toOrderHom).f a b mid
  by_cases h : IsStrictChain a b mid
  · by_cases hβ : IsStrictChain (β.toOrderHom a) (β.toOrderHom b) (mid.map β.toOrderHom)
    · by_cases hαβ : IsStrictChain ((g.comp β.toOrderHom) a) ((g.comp β.toOrderHom) b)
          (mid.map (g.comp β.toOrderHom))
      · have hαβ' : IsStrictChain (g (β.toOrderHom a)) (g (β.toOrderHom b))
            ((mid.map β.toOrderHom).map g) := by
          simpa [List.map_map] using hαβ
        rw [posetPb_f_strict P (g.comp β.toOrderHom) h hαβ,
          posetPb_f_strict (simplexToDGPoset (dgPosetPullback P g)) β.toOrderHom h hβ]
        change P.f (g (β.toOrderHom a)) (g (β.toOrderHom b)) (mid.map (⇑g ∘ ⇑β.toOrderHom)) =
          (dgPosetPullbackRaw P g).f (β.toOrderHom a) (β.toOrderHom b) (mid.map β.toOrderHom)
        rw [posetPb_f_strict P g hβ hαβ', ← List.map_map]
      · have hαβ' : ¬ IsStrictChain (g (β.toOrderHom a)) (g (β.toOrderHom b))
            ((mid.map β.toOrderHom).map g) := by
          simpa [List.map_map] using hαβ
        cases mid with
        | nil =>
          have hab_lt : a < b := isStrictChain_lt_of_nil.mp h
          have hβ_lt : β.toOrderHom a < β.toOrderHom b := isStrictChain_lt_of_nil.mp hβ
          have hαeq : (g.comp β.toOrderHom) a = (g.comp β.toOrderHom) b := by
            by_contra hne
            exact hαβ (isStrictChain_lt_of_nil.mpr
              (lt_of_le_of_ne ((g.comp β.toOrderHom).monotone (le_of_lt hab_lt)) hne))
          rw [posetPb_f_id P (g.comp β.toOrderHom) hab_lt hαeq,
            posetPb_f_strict (simplexToDGPoset (dgPosetPullback P g)) β.toOrderHom h hβ,
              List.map_nil]
          exact (posetPb_f_id P g hβ_lt hαeq).symm
        | cons c rest =>
          rw [posetPb_f_zero_nonnil P (g.comp β.toOrderHom) (by simp) hαβ,
            posetPb_f_strict (simplexToDGPoset (dgPosetPullback P g)) β.toOrderHom h hβ]
          exact (posetPb_f_zero_nonnil P g (by simp) hαβ').symm
    · have hαβ : ¬ IsStrictChain ((g.comp β.toOrderHom) a) ((g.comp β.toOrderHom) b)
          (mid.map (g.comp β.toOrderHom)) := by
        intro hstr
        apply hβ
        have hv : ((a :: (mid ++ [b])).map β.toOrderHom).Pairwise (· < ·) := by
          rw [pairwise_lt_of_monotone_iff β.toOrderHom.monotone _ h]
          intro i hi heq
          have hpw : (((a :: (mid ++ [b])).map β.toOrderHom).map g).Pairwise (· < ·) := by
            simpa [IsStrictChain, List.map_map] using hstr
          have hlen1 : i < (((a :: (mid ++ [b])).map β.toOrderHom).map g).length := by
            simp; simp at hi; omega
          have hlen2 : i + 1 < (((a :: (mid ++ [b])).map β.toOrderHom).map g).length := by
            simp; simp at hi; omega
          have hlt := List.pairwise_iff_getElem.mp hpw i (i + 1) hlen1 hlen2 (Nat.lt_succ_self i)
          simp only [List.getElem_map, heq] at hlt
          exact lt_irrefl _ hlt
        simpa [IsStrictChain] using hv
      cases mid with
      | nil =>
        have hab_lt : a < b := isStrictChain_lt_of_nil.mp h
        have hβeq : β.toOrderHom a = β.toOrderHom b := by
          by_contra hne
          exact hβ (isStrictChain_lt_of_nil.mpr
            (lt_of_le_of_ne (β.toOrderHom.monotone (le_of_lt hab_lt)) hne))
        have hαeq : (g.comp β.toOrderHom) a = (g.comp β.toOrderHom) b := congrArg g hβeq
        rw [posetPb_f_id P (g.comp β.toOrderHom) hab_lt hαeq,
          posetPb_f_id (simplexToDGPoset (dgPosetPullback P g)) β.toOrderHom hab_lt hβeq]
        have hEq : ∀ {u v : Fin (r + 1)} (huv : u = v),
            Eq.rec (motive := fun x _ => Total (P.X (g u)).C →ₗ[k] Total (P.X x).C)
              LinearMap.id (congrArg g huv) =
            Eq.rec (motive := fun x _ => Total (P.X (g u)).C →ₗ[k] Total (P.X (g x)).C)
              LinearMap.id huv := by
          intro u v huv; cases huv; rfl
        exact hEq hβeq
      | cons c rest =>
        rw [posetPb_f_zero_nonnil P (g.comp β.toOrderHom) (by simp) hαβ,
          posetPb_f_zero_nonnil (simplexToDGPoset (dgPosetPullback P g)) β.toOrderHom (by simp) hβ]
        rfl
  · rw [dgPosetPullbackRaw_zero_of_not_strict P (g.comp β.toOrderHom) a b mid h,
      dgPosetPullbackRaw_zero_of_not_strict (simplexToDGPoset
        (dgPosetPullback P g)) β.toOrderHom a b mid h]
    rfl

lemma dgNervePullback_comp {r s t : ℕ} (β : ⦋t⦌ ⟶ ⦋s⦌) (α : ⦋s⦌ ⟶ ⦋r⦌)
    (σ : DGNerveSimplex k r) :
    dgNervePullback (β ≫ α) σ = dgNervePullback β (dgNervePullback α σ) :=
  dgPosetPullback_comp (simplexToDGPoset σ) β α.toOrderHom

noncomputable def dgNerveSSet (k : Type u) [CommRing k] : SSet.{u + 1} where
  obj m := DGNerveSimplex k m.unop.len
  map α := TypeCat.ofHom fun σ => dgNervePullback α.unop σ
  map_id _ := ConcreteCategory.ext_apply fun σ => dgNervePullback_id σ
  map_comp α β := ConcreteCategory.ext_apply fun σ => dgNervePullback_comp β.unop α.unop σ

theorem exists_isDgNerve (k : Type u) [CommRing k] :
    ∃ N : SSet.{u + 1}, IsDgNerve k N :=
  ⟨dgNerveSSet k, fun _ => Equiv.refl _, fun α σ => dgPosetPullbackRaw_eq_dgNervePullbackRaw α σ⟩

end DGNerve

section Quasicategory

open CategoryTheory Simplicial Opposite MonoidalCategory
variable {k : Type u} [CommRing k]

lemma dgNerveRaw_ext {r : ℕ} {σ τ : DGNerveRaw k r}
    (hX : ∀ p, σ.X p = τ.X p)
    (hf : ∀ a b mid, castHom (hX a) (hX b) (σ.f a b mid) = τ.f a b mid) :
    σ = τ := by
  cases σ with | mk X₁ f₁ =>
  cases τ with | mk X₂ f₂ =>
  have hXfun : X₁ = X₂ := funext hX
  subst hXfun
  have hffun : f₁ = f₂ := by
    funext a b mid
    exact hf a b mid
  subst hffun
  rfl

lemma castHom_sum {ι : Type*} (s : Finset ι) {A B A' B' : ChainComplex k}
    (hA : A = A') (hB : B = B') (f : ι → Total A.C →ₗ[k] Total B.C) :
    castHom hA hB (∑ a ∈ s, f a) = ∑ a ∈ s, castHom hA hB (f a) := by subst hA; subst hB; rfl
lemma castHom_trans {A B A' B' A'' B'' : ChainComplex k}
    (hA₁ : A = A') (hB₁ : B = B') (hA₂ : A' = A'') (hB₂ : B' = B'')
    (f : Total A.C →ₗ[k] Total B.C) :
    castHom hA₂ hB₂ (castHom hA₁ hB₁ f) = castHom (hA₁.trans hA₂) (hB₁.trans hB₂) f := by
  subst hA₁; subst hB₁; subst hA₂; subst hB₂; rfl

lemma dgNerveRaw_eq_f_cast {r : ℕ} {σ τ : DGNerveRaw k r} (h : σ = τ)
    (a b : Fin (r + 1)) (mid : List (Fin (r + 1))) :
    castHom (congrArg (fun ρ => ρ.X a) h) (congrArg (fun ρ => ρ.X b) h) (σ.f a b mid) =
      τ.f a b mid := by
  subst h; rfl

def dgBoundary {r : ℕ} (σ : DGNerveRaw k r) (a b : Fin (r + 1)) (mid : List (Fin (r + 1))) :
    Total (σ.X a).C →ₗ[k] Total (σ.X b).C :=
  ∑ j : Fin mid.length,
    ((-1 : ℤ) ^ (mid.length - j.val)) •
      (σ.f a b (mid.eraseIdx j.val) -
        (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
          (σ.f a (mid.get j) (mid.take j.val)))

private lemma eraseIdx_eraseIdx_comm {α : Type*} (mid : List α) {p q : Fin mid.length}
    (hpq : p < q) :
    (mid.eraseIdx p.val).eraseIdx (q.val - 1) = (mid.eraseIdx q.val).eraseIdx p.val := by
  have hlp : (mid.eraseIdx p.val).length = mid.length - 1 := List.length_eraseIdx_of_lt p.isLt
  have hlq : (mid.eraseIdx q.val).length = mid.length - 1 := List.length_eraseIdx_of_lt q.isLt
  have hlp2 : ((mid.eraseIdx p.val).eraseIdx (q.val - 1)).length = mid.length - 2 := by
    rw [List.length_eraseIdx_of_lt (by omega), hlp]; omega
  have hlq2 : ((mid.eraseIdx q.val).eraseIdx p.val).length = mid.length - 2 := by
    rw [List.length_eraseIdx_of_lt (by omega), hlq]; omega
  apply List.ext_getElem
  · omega
  · intro i hi1 hi2
    by_cases h1 : i < p.val
    · rw [List.getElem_eraseIdx_of_lt hi1 (by omega),
        List.getElem_eraseIdx_of_lt (by omega) h1,
        List.getElem_eraseIdx_of_lt hi2 h1,
        List.getElem_eraseIdx_of_lt (by omega) (by omega)]
    · by_cases h2 : i < q.val - 1
      · rw [List.getElem_eraseIdx_of_lt hi1 h2,
          List.getElem_eraseIdx_of_ge (by omega) (by omega),
          List.getElem_eraseIdx_of_ge hi2 (by omega),
          List.getElem_eraseIdx_of_lt (by omega) (by omega)]
      · rw [List.getElem_eraseIdx_of_ge hi1 (by omega),
          List.getElem_eraseIdx_of_ge (by omega) (by omega),
          List.getElem_eraseIdx_of_ge hi2 (by omega),
          List.getElem_eraseIdx_of_ge (by omega) (by omega)]

private lemma dgBoundary_E1_zero {r : ℕ} (σ : DGNerveRaw k r)
    (a b : Fin (r + 1)) (mid : List (Fin (r + 1))) :
    ∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
      (∑ l : Fin (mid.eraseIdx j.val).length,
        ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
          σ.f a b ((mid.eraseIdx j.val).eraseIdx l.val)) = 0 := by
  let m := mid.length
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun pq => pq.1 < pq.2
  have hsplit : ∀ j : Fin m,
      ((-1 : ℤ) ^ (m - j.val)) •
        (∑ l : Fin (mid.eraseIdx j.val).length,
          ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
            σ.f a b ((mid.eraseIdx j.val).eraseIdx l.val)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin m => p < j),
        ((-1 : ℤ) ^ (m - j.val + (m - 1 - p.val))) •
          σ.f a b ((mid.eraseIdx j.val).eraseIdx p.val)) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
        ((-1 : ℤ) ^ (m - j.val + (m - q.val))) •
          σ.f a b ((mid.eraseIdx j.val).eraseIdx (q.val - 1))) := by
    intro j
    rw [Finset.smul_sum]
    have hlen : (mid.eraseIdx j.val).length = m - 1 := List.length_eraseIdx_of_lt j.isLt
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l : Fin (mid.eraseIdx j.val).length => l.val < j.val)]
    congr 1
    · refine Finset.sum_bij (fun l _ => ⟨l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl
      · intro l₁ _ l₂ _ heq; ext; exact congrArg (Fin.val (n := m)) heq
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.val, by omega⟩, by simp [hp], rfl⟩
      · intro l _
        have hexp : (mid.eraseIdx j.val).length - l.val = m - 1 - l.val := by omega
        rw [smul_smul, ← pow_add, hexp]
    · refine Finset.sum_bij (fun l _ => ⟨l.val + 1, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        change j.val < l.val + 1; omega
      · intro l₁ _ l₂ _ heq; ext; have := congrArg (Fin.val (n := m)) heq; dsimp at this; omega
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hqp : j.val < q.val := hq
        refine ⟨⟨q.val - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hexp : (mid.eraseIdx j.val).length - l.val = m - (l.val + 1) := by omega
        rw [smul_smul, ← pow_add, hexp, Nat.add_sub_cancel]
  dsimp only [m] at hsplit
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsumA : ∑ j : Fin m, ∑ p ∈ Finset.univ.filter (fun p : Fin m => p < j),
      ((-1 : ℤ) ^ (m - j.val + (m - 1 - p.val))) • σ.f a b ((mid.eraseIdx j.val).eraseIdx p.val) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.1.val))) •
        σ.f a b ((mid.eraseIdx pq.2.val).eraseIdx pq.1.val) := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
  have hsumB : ∑ j : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
      ((-1 : ℤ) ^ (m - j.val + (m - q.val))) • σ.f a b ((mid.eraseIdx j.val).eraseIdx (q.val - 1)) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        σ.f a b ((mid.eraseIdx pq.2.val).eraseIdx pq.1.val) := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    split_ifs with hpq
    · rw [eraseIdx_eraseIdx_comm mid hpq]
    · rfl
  rw [hsumA, hsumB, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro ⟨p, q⟩ hpq
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
  have hpv : p.val < q.val := hpq
  have hodd : m - p.val + (m - q.val) = (m - q.val + (m - 1 - p.val)) + 1 := by omega
  rw [hodd, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

private lemma dgBoundary_EC_zero {r : ℕ} (σ : DGNerveRaw k r)
    (a b : Fin (r + 1)) (mid : List (Fin (r + 1))) :
    -(∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        ∑ l : Fin (mid.eraseIdx j.val).length,
          ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
            (σ.f ((mid.eraseIdx j.val).get l) b ((mid.eraseIdx j.val).drop (l.val + 1))).comp
              (σ.f a ((mid.eraseIdx j.val).get l) ((mid.eraseIdx j.val).take l.val))) -
      (∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        ∑ l : Fin (mid.drop (j.val + 1)).length,
          ((-1 : ℤ) ^ ((mid.drop (j.val + 1)).length - l.val)) •
            (σ.f (mid.get j) b ((mid.drop (j.val + 1)).eraseIdx l.val)).comp
              (σ.f a (mid.get j) (mid.take j.val))) -
      (∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        (((-1 : ℤ) ^ (mid.length - 1 - j.val)) •
          ∑ l : Fin (mid.take j.val).length,
            ((-1 : ℤ) ^ ((mid.take j.val).length - l.val)) •
              (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
                (σ.f a (mid.get j) ((mid.take j.val).eraseIdx l.val)))) = 0 := by
  let m := mid.length
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun pq => pq.1 < pq.2
  have hsplit_c1 : ∀ j : Fin m,
      ((-1 : ℤ) ^ (m - j.val)) •
        (∑ l : Fin (mid.eraseIdx j.val).length,
          ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
            (σ.f ((mid.eraseIdx j.val).get l) b ((mid.eraseIdx j.val).drop (l.val + 1))).comp
              (σ.f a ((mid.eraseIdx j.val).get l) ((mid.eraseIdx j.val).take l.val))) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin m => p < j),
        ((-1 : ℤ) ^ (m - j.val + (m - 1 - p.val))) •
          (σ.f (mid.get p) b ((mid.drop (p.val + 1)).eraseIdx (j.val - p.val - 1))).comp
            (σ.f a (mid.get p) (mid.take p.val))) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
        ((-1 : ℤ) ^ (m - j.val + (m - q.val))) •
          (σ.f (mid.get q) b (mid.drop (q.val + 1))).comp
            (σ.f a (mid.get q) ((mid.take q.val).eraseIdx j.val))) := by
    intro j
    rw [Finset.smul_sum]
    have hlen : (mid.eraseIdx j.val).length = m - 1 := List.length_eraseIdx_of_lt j.isLt
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l : Fin (mid.eraseIdx j.val).length => l.val < j.val)]
    congr 1
    · refine Finset.sum_bij (fun l _ => ⟨l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl
      · intro l₁ _ l₂ _ heq; ext; exact congrArg (Fin.val (n := m)) heq
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.val, by omega⟩, by simp [hp], rfl⟩
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hlt_l : l.val < m - 1 := by have := l.isLt; omega
        have hexp : (mid.eraseIdx j.val).length - l.val = m - 1 - l.val := by omega
        rw [smul_smul, ← pow_add, hexp]
        congr 1
        have hget : (mid.eraseIdx j.val).get l = mid.get ⟨l.val, by omega⟩ := by
          simp only [List.get_eq_getElem]; exact List.getElem_eraseIdx_of_lt l.isLt hl
        have htk : (mid.eraseIdx j.val).take l.val = mid.take l.val := by
          apply List.ext_getElem
          · simp only [List.length_take]; omega
          · intro i hi1 hi2
            have hi_lt : i < l.val := by simp only [List.length_take] at hi1; omega
            simp only [List.getElem_take]
            exact List.getElem_eraseIdx_of_lt (by omega) (by omega)
        have hdr : (mid.eraseIdx j.val).drop (l.val + 1) =
            (mid.drop (l.val + 1)).eraseIdx (j.val - l.val - 1) := by
          have hlen_d : (mid.drop (l.val + 1)).length = m - (l.val + 1) := List.length_drop
          have hlen_e : ((mid.drop (l.val + 1)).eraseIdx (j.val - l.val - 1)).length =
              m - (l.val + 1) - 1 := by
            rw [List.length_eraseIdx_of_lt (by omega), hlen_d]
          apply List.ext_getElem
          · simp only [List.length_drop]; omega
          · intro i hi1 hi2
            rw [List.getElem_drop]
            have hi_lt : i < m - (l.val + 1) - 1 := by omega
            by_cases hlt : i < j.val - l.val - 1
            · rw [List.getElem_eraseIdx_of_lt (by omega) (by omega),
                List.getElem_eraseIdx_of_lt hi2 hlt, List.getElem_drop]
            · rw [List.getElem_eraseIdx_of_ge (by omega) (by omega),
                List.getElem_eraseIdx_of_ge hi2 (by omega), List.getElem_drop]
              simp only [Nat.add_assoc]
        have hcomp_eq : ∀ (u : Fin (r + 1)) (_hu : u = mid.get ⟨l.val, by omega⟩),
            (σ.f u b ((mid.eraseIdx j.val).drop (l.val + 1))).comp
              (σ.f a u ((mid.eraseIdx j.val).take l.val)) =
            (σ.f (mid.get ⟨l.val, by omega⟩) b
                ((mid.drop (l.val + 1)).eraseIdx (j.val - l.val - 1))).comp
              (σ.f a (mid.get ⟨l.val, by omega⟩) (mid.take l.val)) := by
          rintro _ rfl; rw [htk, hdr]
        exact hcomp_eq _ hget
    · refine Finset.sum_bij (fun l _ => ⟨l.val + 1, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        change j.val < l.val + 1; omega
      · intro l₁ _ l₂ _ heq; ext; have := congrArg (Fin.val (n := m)) heq; dsimp at this; omega
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hqp : j.val < q.val := hq
        refine ⟨⟨q.val - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hlt_l : l.val < m - 1 := by have := l.isLt; omega
        have hexp : (mid.eraseIdx j.val).length - l.val = m - (l.val + 1) := by omega
        rw [smul_smul, ← pow_add, hexp]
        congr 1
        have hget : (mid.eraseIdx j.val).get l = mid.get ⟨l.val + 1, by omega⟩ := by
          simp only [List.get_eq_getElem]; exact List.getElem_eraseIdx_of_ge l.isLt (by omega)
        have htk : (mid.eraseIdx j.val).take l.val = (mid.take (l.val + 1)).eraseIdx j.val := by
          have hlen_t1 : (mid.take (l.val + 1)).length = l.val + 1 :=
            List.length_take_of_le (by omega)
          have hlen_et : ((mid.take (l.val + 1)).eraseIdx j.val).length = l.val := by
            rw [List.length_eraseIdx_of_lt (by omega), hlen_t1]; omega
          apply List.ext_getElem
          · simp only [List.length_take]; omega
          · intro i hi1 hi2
            have hi_lt : i < l.val := by omega
            rw [List.getElem_take]
            by_cases hlt : i < j.val
            · rw [List.getElem_eraseIdx_of_lt (by omega) hlt,
                List.getElem_eraseIdx_of_lt hi2 hlt, List.getElem_take]
            · rw [List.getElem_eraseIdx_of_ge (by omega) (by omega),
                List.getElem_eraseIdx_of_ge hi2 (by omega), List.getElem_take]
        have hdr : (mid.eraseIdx j.val).drop (l.val + 1) = mid.drop (l.val + 1 + 1) := by
          apply List.ext_getElem
          · simp only [List.length_drop]; omega
          · intro i hi1 hi2
            have hi_lt : i < m - (l.val + 2) := by simp only [List.length_drop] at hi2; omega
            rw [List.getElem_drop, List.getElem_drop,
              List.getElem_eraseIdx_of_ge (by omega) (by omega)]
            congr 1; omega
        have hcomp_eq : ∀ (u : Fin (r + 1)) (_hu : u = mid.get ⟨l.val + 1, by omega⟩),
            (σ.f u b ((mid.eraseIdx j.val).drop (l.val + 1))).comp
              (σ.f a u ((mid.eraseIdx j.val).take l.val)) =
            (σ.f (mid.get ⟨l.val + 1, by omega⟩) b (mid.drop (l.val + 1 + 1))).comp
              (σ.f a (mid.get ⟨l.val + 1, by omega⟩) ((mid.take (l.val + 1)).eraseIdx j.val)) := by
          rintro _ rfl; rw [htk, hdr]
        exact hcomp_eq _ hget
  have hsum_e2 : ∑ p : Fin m, ((-1 : ℤ) ^ (m - p.val)) •
      (∑ l : Fin (mid.drop (p.val + 1)).length,
        ((-1 : ℤ) ^ ((mid.drop (p.val + 1)).length - l.val)) •
          (σ.f (mid.get p) b ((mid.drop (p.val + 1)).eraseIdx l.val)).comp
            (σ.f a (mid.get p) (mid.take p.val))) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        (σ.f (mid.get pq.1) b
            ((mid.drop (pq.1.val + 1)).eraseIdx (pq.2.val - pq.1.val - 1))).comp
          (σ.f a (mid.get pq.1) (mid.take pq.1.val)) := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.smul_sum, ← Finset.sum_filter]
    have hlen_d : (mid.drop (p.val + 1)).length = m - (p.val + 1) := List.length_drop
    refine Finset.sum_bij (fun l _ => ⟨p.val + 1 + l.val, by have := l.isLt; omega⟩)
      ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change p.val < p.val + 1 + l.val; omega
    · intro l₁ _ l₂ _ heq; ext; have := congrArg (Fin.val (n := m)) heq; dsimp at this; omega
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqp : p.val < q.val := hq
      refine ⟨⟨q.val - p.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
    · intro l _
      have h1 : p.val + 1 + l.val - p.val - 1 = l.val := by omega
      have h2 : (mid.drop (p.val + 1)).length - l.val = m - (p.val + 1 + l.val) := by omega
      rw [smul_smul, ← pow_add, h1, h2]
  have hsum_e3 : ∑ q : Fin m, ((-1 : ℤ) ^ (m - q.val)) •
      (((-1 : ℤ) ^ (m - 1 - q.val)) •
        ∑ l : Fin (mid.take q.val).length,
          ((-1 : ℤ) ^ ((mid.take q.val).length - l.val)) •
            (σ.f (mid.get q) b (mid.drop (q.val + 1))).comp
              (σ.f a (mid.get q) ((mid.take q.val).eraseIdx l.val))) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.2.val) + (pq.2.val - pq.1.val))) •
        (σ.f (mid.get pq.2) b (mid.drop (pq.2.val + 1))).comp
          (σ.f a (mid.get pq.2) ((mid.take pq.2.val).eraseIdx pq.1.val)) := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
    apply Finset.sum_congr rfl; intro q _
    rw [smul_smul, ← pow_add, Finset.smul_sum, ← Finset.sum_filter]
    have hlen_t : (mid.take q.val).length = q.val := List.length_take_of_le (le_of_lt q.isLt)
    refine Finset.sum_bij (fun l _ => ⟨l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change l.val < q.val; have := l.isLt; omega
    · intro l₁ _ l₂ _ heq; ext; exact congrArg (Fin.val (n := m)) heq
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · intro l _
      have hexp : (mid.take q.val).length - l.val = q.val - l.val := by omega
      rw [smul_smul, ← pow_add, hexp]
  dsimp only [m] at hsplit_c1
  simp_rw [hsplit_c1, Finset.sum_add_distrib]
  have hsum_c1A : ∑ j : Fin m, ∑ p ∈ Finset.univ.filter (fun p : Fin m => p < j),
      ((-1 : ℤ) ^ (m - j.val + (m - 1 - p.val))) •
        (σ.f (mid.get p) b ((mid.drop (p.val + 1)).eraseIdx (j.val - p.val - 1))).comp
          (σ.f a (mid.get p) (mid.take p.val)) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.1.val))) •
        (σ.f (mid.get pq.1) b
            ((mid.drop (pq.1.val + 1)).eraseIdx (pq.2.val - pq.1.val - 1))).comp
          (σ.f a (mid.get pq.1) (mid.take pq.1.val)) := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
  have hsum_c1B : ∑ j : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
      ((-1 : ℤ) ^ (m - j.val + (m - q.val))) •
        (σ.f (mid.get q) b (mid.drop (q.val + 1))).comp
          (σ.f a (mid.get q) ((mid.take q.val).eraseIdx j.val)) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        (σ.f (mid.get pq.2) b (mid.drop (pq.2.val + 1))).comp
          (σ.f a (mid.get pq.2) ((mid.take pq.2.val).eraseIdx pq.1.val)) := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum_c1A, hsum_c1B, hsum_e2, hsum_e3]
  have hA0 : -(∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.1.val))) •
      (σ.f (mid.get pq.1) b
          ((mid.drop (pq.1.val + 1)).eraseIdx (pq.2.val - pq.1.val - 1))).comp
        (σ.f a (mid.get pq.1) (mid.take pq.1.val))) -
      (∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        (σ.f (mid.get pq.1) b
            ((mid.drop (pq.1.val + 1)).eraseIdx (pq.2.val - pq.1.val - 1))).comp
          (σ.f a (mid.get pq.1) (mid.take pq.1.val))) = 0 := by
    rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, neg_eq_zero]
    apply Finset.sum_eq_zero; intro ⟨p, q⟩ hpq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    have hpv : p.val < q.val := hpq
    have hodd : m - p.val + (m - q.val) = (m - q.val + (m - 1 - p.val)) + 1 := by omega
    rw [hodd, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  have hB0 : -(∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
      (σ.f (mid.get pq.2) b (mid.drop (pq.2.val + 1))).comp
        (σ.f a (mid.get pq.2) ((mid.take pq.2.val).eraseIdx pq.1.val))) -
      (∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.2.val) + (pq.2.val - pq.1.val))) •
        (σ.f (mid.get pq.2) b (mid.drop (pq.2.val + 1))).comp
          (σ.f a (mid.get pq.2) ((mid.take pq.2.val).eraseIdx pq.1.val))) = 0 := by
    rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, neg_eq_zero]
    apply Finset.sum_eq_zero; intro ⟨p, q⟩ hpq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    have hpv : p.val < q.val := hpq
    set e1 := m - p.val + (m - q.val)
    set e2 := m - q.val + (m - 1 - q.val) + (q.val - p.val)
    have hpar : (-1 : ℤ) ^ e2 = -((-1 : ℤ) ^ e1) := by
      rcases Nat.mod_two_eq_zero_or_one e1 with h1 | h1
      · have h2 : e2 % 2 = 1 := by omega
        rw [(Nat.even_iff.mpr h1).neg_one_pow, (Nat.odd_iff.mpr h2).neg_one_pow]
      · have h2 : e2 % 2 = 0 := by omega
        rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.even_iff.mpr h2).neg_one_pow]; simp
    rw [hpar, neg_smul, add_neg_cancel]
  have hrearr : ∀ (A B C D : Total (σ.X a).C →ₗ[k] Total (σ.X b).C),
      -(A + B) - C - D = (-A - C) + (-B - D) := by intro A B C D; abel
  rw [hrearr, hA0, hB0, add_zero]

private lemma dgBoundary_CC_zero {r : ℕ} (σ : DGNerveRaw k r)
    (a b : Fin (r + 1)) (mid : List (Fin (r + 1))) :
    (∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        ∑ l : Fin (mid.drop (j.val + 1)).length,
          ((-1 : ℤ) ^ ((mid.drop (j.val + 1)).length - l.val)) •
            ((σ.f ((mid.drop (j.val + 1)).get l) b
                ((mid.drop (j.val + 1)).drop (l.val + 1))).comp
              (σ.f (mid.get j) ((mid.drop (j.val + 1)).get l)
                ((mid.drop (j.val + 1)).take l.val))).comp
              (σ.f a (mid.get j) (mid.take j.val))) +
      (∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        (((-1 : ℤ) ^ (mid.length - 1 - j.val)) •
          ∑ l : Fin (mid.take j.val).length,
            ((-1 : ℤ) ^ ((mid.take j.val).length - l.val)) •
              (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
                ((σ.f ((mid.take j.val).get l) (mid.get j)
                    ((mid.take j.val).drop (l.val + 1))).comp
                  (σ.f a ((mid.take j.val).get l) ((mid.take j.val).take l.val))))) = 0 := by
  let m := mid.length
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun pq => pq.1 < pq.2
  have hsum_c2 : ∑ p : Fin m, ((-1 : ℤ) ^ (m - p.val)) •
      (∑ l : Fin (mid.drop (p.val + 1)).length,
        ((-1 : ℤ) ^ ((mid.drop (p.val + 1)).length - l.val)) •
          ((σ.f ((mid.drop (p.val + 1)).get l) b
              ((mid.drop (p.val + 1)).drop (l.val + 1))).comp
            (σ.f (mid.get p) ((mid.drop (p.val + 1)).get l)
              ((mid.drop (p.val + 1)).take l.val))).comp
            (σ.f a (mid.get p) (mid.take p.val))) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        ((σ.f (mid.get pq.2) b (mid.drop (pq.2.val + 1))).comp
          (σ.f (mid.get pq.1) (mid.get pq.2)
            ((mid.drop (pq.1.val + 1)).take (pq.2.val - pq.1.val - 1)))).comp
          (σ.f a (mid.get pq.1) (mid.take pq.1.val)) := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.smul_sum, ← Finset.sum_filter]
    have hlen_d : (mid.drop (p.val + 1)).length = m - (p.val + 1) := List.length_drop
    refine Finset.sum_bij (fun l _ => ⟨p.val + 1 + l.val, by have := l.isLt; omega⟩)
      ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change p.val < p.val + 1 + l.val; omega
    · intro l₁ _ l₂ _ heq; ext; have := congrArg (Fin.val (n := m)) heq; dsimp at this; omega
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqp : p.val < q.val := hq
      refine ⟨⟨q.val - p.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
    · intro l _
      have hlt_l : l.val < m - (p.val + 1) := by have := l.isLt; omega
      have h1 : p.val + 1 + l.val - p.val - 1 = l.val := by omega
      have h2 : (mid.drop (p.val + 1)).length - l.val = m - (p.val + 1 + l.val) := by omega
      rw [smul_smul, ← pow_add, h1, h2]
      congr 1
      have hget : (mid.drop (p.val + 1)).get l = mid.get ⟨p.val + 1 + l.val, by omega⟩ := by
        simp [List.get_eq_getElem]
      have hdr : (mid.drop (p.val + 1)).drop (l.val + 1) = mid.drop (p.val + 1 + l.val + 1) := by
        rw [List.drop_drop, ← Nat.add_assoc]
      have hcomp_eq : ∀ (u : Fin (r + 1)) (_hu : u = mid.get ⟨p.val + 1 + l.val, by omega⟩),
          ((σ.f u b ((mid.drop (p.val + 1)).drop (l.val + 1))).comp
            (σ.f (mid.get p) u ((mid.drop (p.val + 1)).take l.val))).comp
              (σ.f a (mid.get p) (mid.take p.val)) =
          ((σ.f (mid.get ⟨p.val + 1 + l.val, by omega⟩) b (mid.drop (p.val + 1 + l.val + 1))).comp
            (σ.f (mid.get p) (mid.get ⟨p.val + 1 + l.val, by omega⟩)
              ((mid.drop (p.val + 1)).take l.val))).comp
              (σ.f a (mid.get p) (mid.take p.val)) := by
        rintro _ rfl; rw [hdr]
      exact hcomp_eq _ hget
  have hsum_c3 : ∑ q : Fin m, ((-1 : ℤ) ^ (m - q.val)) •
      (((-1 : ℤ) ^ (m - 1 - q.val)) •
        ∑ l : Fin (mid.take q.val).length,
          ((-1 : ℤ) ^ ((mid.take q.val).length - l.val)) •
            (σ.f (mid.get q) b (mid.drop (q.val + 1))).comp
              ((σ.f ((mid.take q.val).get l) (mid.get q)
                  ((mid.take q.val).drop (l.val + 1))).comp
                (σ.f a ((mid.take q.val).get l) ((mid.take q.val).take l.val)))) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.2.val) + (pq.2.val - pq.1.val))) •
        ((σ.f (mid.get pq.2) b (mid.drop (pq.2.val + 1))).comp
          (σ.f (mid.get pq.1) (mid.get pq.2)
            ((mid.drop (pq.1.val + 1)).take (pq.2.val - pq.1.val - 1)))).comp
          (σ.f a (mid.get pq.1) (mid.take pq.1.val)) := by
    simp only [S, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
    apply Finset.sum_congr rfl; intro q _
    rw [smul_smul, ← pow_add, Finset.smul_sum, ← Finset.sum_filter]
    have hlen_t : (mid.take q.val).length = q.val := List.length_take_of_le (le_of_lt q.isLt)
    refine Finset.sum_bij (fun l _ => ⟨l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change l.val < q.val; have := l.isLt; omega
    · intro l₁ _ l₂ _ heq; ext; exact congrArg (Fin.val (n := m)) heq
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · intro l _
      have hlt_l : l.val < q.val := by have := l.isLt; omega
      have hexp : (mid.take q.val).length - l.val = q.val - l.val := by omega
      rw [smul_smul, ← pow_add, hexp]
      congr 1
      have hget : (mid.take q.val).get l = mid.get ⟨l.val, by omega⟩ := by
        simp [List.get_eq_getElem]
      have htk : (mid.take q.val).take l.val = mid.take l.val := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hdr : (mid.take q.val).drop (l.val + 1) =
          (mid.drop (l.val + 1)).take (q.val - l.val - 1) := by
        rw [List.drop_take, Nat.sub_add_eq]
      have hcomp_eq : ∀ (u : Fin (r + 1)) (_hu : u = mid.get ⟨l.val, by omega⟩),
          (σ.f (mid.get q) b (mid.drop (q.val + 1))).comp
            ((σ.f u (mid.get q) ((mid.take q.val).drop (l.val + 1))).comp
              (σ.f a u ((mid.take q.val).take l.val))) =
          ((σ.f (mid.get q) b (mid.drop (q.val + 1))).comp
            (σ.f (mid.get ⟨l.val, by omega⟩) (mid.get q)
              ((mid.drop (l.val + 1)).take (q.val - l.val - 1)))).comp
            (σ.f a (mid.get ⟨l.val, by omega⟩) (mid.take l.val)) := by
        rintro _ rfl; rw [htk, hdr, LinearMap.comp_assoc]
      exact hcomp_eq _ hget
  rw [hsum_c2, hsum_c3, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro ⟨p, q⟩ hpq
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
  have hpv : p.val < q.val := hpq
  set e1 := m - p.val + (m - q.val)
  set e2 := m - q.val + (m - 1 - q.val) + (q.val - p.val)
  have hpar : (-1 : ℤ) ^ e2 = -((-1 : ℤ) ^ e1) := by
    rcases Nat.mod_two_eq_zero_or_one e1 with h1 | h1
    · have h2 : e2 % 2 = 1 := by omega
      rw [(Nat.even_iff.mpr h1).neg_one_pow, (Nat.odd_iff.mpr h2).neg_one_pow]
    · have h2 : e2 % 2 = 0 := by omega
      rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.even_iff.mpr h2).neg_one_pow]; simp
  rw [hpar, neg_smul, add_neg_cancel]

lemma dgBoundary_double_zero {r : ℕ} (σ : DGNerveRaw k r)
    (a b : Fin (r + 1)) (mid : List (Fin (r + 1))) :
    ∑ j : Fin mid.length,
      ((-1 : ℤ) ^ (mid.length - j.val)) •
        (dgBoundary σ a b (mid.eraseIdx j.val) -
          ((dgBoundary σ (mid.get j) b (mid.drop (j.val + 1))).comp
              (σ.f a (mid.get j) (mid.take j.val)) +
            ((-1 : ℤ) ^ (mid.length - 1 - j.val)) •
              (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
                (dgBoundary σ a (mid.get j) (mid.take j.val)))) = 0 := by
  let m := mid.length
  let T_er (j : Fin m) :=
    ∑ l : Fin (mid.eraseIdx j.val).length,
      ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
        σ.f a b ((mid.eraseIdx j.val).eraseIdx l.val)
  let T_c1 (j : Fin m) :=
    ∑ l : Fin (mid.eraseIdx j.val).length,
      ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
        (σ.f ((mid.eraseIdx j.val).get l) b ((mid.eraseIdx j.val).drop (l.val + 1))).comp
          (σ.f a ((mid.eraseIdx j.val).get l) ((mid.eraseIdx j.val).take l.val))
  let T_e2 (j : Fin m) :=
    ∑ l : Fin (mid.drop (j.val + 1)).length,
      ((-1 : ℤ) ^ ((mid.drop (j.val + 1)).length - l.val)) •
        (σ.f (mid.get j) b ((mid.drop (j.val + 1)).eraseIdx l.val)).comp
          (σ.f a (mid.get j) (mid.take j.val))
  let T_c2 (j : Fin m) :=
    ∑ l : Fin (mid.drop (j.val + 1)).length,
      ((-1 : ℤ) ^ ((mid.drop (j.val + 1)).length - l.val)) •
        ((σ.f ((mid.drop (j.val + 1)).get l) b ((mid.drop (j.val + 1)).drop (l.val + 1))).comp
          (σ.f (mid.get j) ((mid.drop (j.val + 1)).get l)
            ((mid.drop (j.val + 1)).take l.val))).comp
          (σ.f a (mid.get j) (mid.take j.val))
  let T_e3 (j : Fin m) :=
    ∑ l : Fin (mid.take j.val).length,
      ((-1 : ℤ) ^ ((mid.take j.val).length - l.val)) •
        (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
          (σ.f a (mid.get j) ((mid.take j.val).eraseIdx l.val))
  let T_c3 (j : Fin m) :=
    ∑ l : Fin (mid.take j.val).length,
      ((-1 : ℤ) ^ ((mid.take j.val).length - l.val)) •
        (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
          ((σ.f ((mid.take j.val).get l) (mid.get j) ((mid.take j.val).drop (l.val + 1))).comp
            (σ.f a ((mid.take j.val).get l) ((mid.take j.val).take l.val)))
  have hdecomp : ∀ j : Fin m,
      dgBoundary σ a b (mid.eraseIdx j.val) -
        ((dgBoundary σ (mid.get j) b (mid.drop (j.val + 1))).comp
            (σ.f a (mid.get j) (mid.take j.val)) +
          ((-1 : ℤ) ^ (m - 1 - j.val)) •
            (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
              (dgBoundary σ a (mid.get j) (mid.take j.val))) =
      T_er j - T_c1 j - T_e2 j + T_c2 j -
        ((-1 : ℤ) ^ (m - 1 - j.val)) • T_e3 j +
        ((-1 : ℤ) ^ (m - 1 - j.val)) • T_c3 j := by
    intro j
    have h1 : dgBoundary σ a b (mid.eraseIdx j.val) = T_er j - T_c1 j := by
      simp only [dgBoundary, T_er, T_c1, smul_sub, Finset.sum_sub_distrib]
    have h2 : (dgBoundary σ (mid.get j) b (mid.drop (j.val + 1))).comp
        (σ.f a (mid.get j) (mid.take j.val)) = T_e2 j - T_c2 j := by
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, dgBoundary, T_e2, T_c2, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.sub_apply, smul_sub, Finset.sum_sub_distrib]
    have h3 : (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
        (dgBoundary σ a (mid.get j) (mid.take j.val)) = T_e3 j - T_c3 j := by
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, dgBoundary, T_e3, T_c3, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.sub_apply, map_sum, map_zsmul, map_sub, smul_sub,
        Finset.sum_sub_distrib]
    rw [h1, h2, h3, smul_sub]; abel
  have hsum_split :
      (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) •
        (dgBoundary σ a b (mid.eraseIdx j.val) -
          ((dgBoundary σ (mid.get j) b (mid.drop (j.val + 1))).comp
              (σ.f a (mid.get j) (mid.take j.val)) +
            ((-1 : ℤ) ^ (m - 1 - j.val)) •
              (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
                (dgBoundary σ a (mid.get j) (mid.take j.val))))) =
      (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • T_er j) +
      (-(∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • T_c1 j) -
        (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • T_e2 j) -
        (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • (((-1 : ℤ) ^ (m - 1 - j.val)) • T_e3 j))) +
      ((∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • T_c2 j) +
        (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • (((-1 : ℤ) ^ (m - 1 - j.val)) • T_c3 j))) := by
    simp only [hdecomp, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel
  rw [hsum_split, dgBoundary_E1_zero σ a b mid, dgBoundary_EC_zero σ a b mid,
    dgBoundary_CC_zero σ a b mid, add_zero, add_zero]

lemma dHom_dgBoundary_except {r : ℕ} (σ : DGNerveRaw k r)
    (a b : Fin (r + 1)) (mid : List (Fin (r + 1))) (hstrict : IsStrictChain a b mid)
    (i₀ : Fin mid.length)
    (h_sub : ∀ (u v : Fin (r + 1)) (l : List (Fin (r + 1))),
      (u :: (l ++ [v])).Sublist (a :: (mid ++ [b])) →
      l.length < mid.length →
      ¬ (u = a ∧ v = b ∧ l = mid.eraseIdx i₀.val) →
      dHom (σ.X u) (σ.X v) l.length (σ.f u v l) = dgBoundary σ u v l) :
    dHom (σ.X a) (σ.X b) (mid.length - 1) (dgBoundary σ a b mid) =
      ((-1 : ℤ) ^ (mid.length - i₀.val)) •
        (dHom (σ.X a) (σ.X b) (mid.length - 1) (σ.f a b (mid.eraseIdx i₀.val)) -
          dgBoundary σ a b (mid.eraseIdx i₀.val)) := by
  let m := mid.length
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ i₀))
  have hterm : ∀ j : Fin m,
      dHom (σ.X a) (σ.X b) (m - 1)
        (σ.f a b (mid.eraseIdx j.val) -
          (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
            (σ.f a (mid.get j) (mid.take j.val))) =
      (if j = i₀ then
        dHom (σ.X a) (σ.X b) (m - 1) (σ.f a b (mid.eraseIdx i₀.val)) -
          dgBoundary σ a b (mid.eraseIdx i₀.val)
      else 0) +
      (dgBoundary σ a b (mid.eraseIdx j.val) -
        ((dgBoundary σ (mid.get j) b (mid.drop (j.val + 1))).comp
            (σ.f a (mid.get j) (mid.take j.val)) +
          ((-1 : ℤ) ^ (m - 1 - j.val)) •
            (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
              (dgBoundary σ a (mid.get j) (mid.take j.val)))) := by
    intro j
    rw [dHom_sub]
    have hsplit : mid = mid.take j.val ++ mid.get j :: mid.drop (j.val + 1) := by
      simp only [List.get_eq_getElem]; rw [List.cons_getElem_drop_succ, List.take_append_drop]
    have htk_sub : (a :: (mid.take j.val ++ [mid.get j])).Sublist (a :: (mid ++ [b])) := by
      conv_rhs => rw [hsplit]
      apply List.Sublist.cons_cons; rw [List.append_assoc]
      apply List.Sublist.append_left; exact List.Sublist.cons_cons _ (List.nil_sublist _)
    have hdr_sub : (mid.get j :: (mid.drop (j.val + 1) ++ [b])).Sublist (a :: (mid ++ [b])) := by
      conv_rhs => rw [hsplit]
      rw [List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
    have her_sub : (a :: (mid.eraseIdx j.val ++ [b])).Sublist (a :: (mid ++ [b])) :=
      List.Sublist.cons_cons _ (List.Sublist.append_right (List.eraseIdx_sublist _ _) _)
    have htk_len : (mid.take j.val).length = j.val := List.length_take_of_le (le_of_lt j.isLt)
    have hdr_len : (mid.drop (j.val + 1)).length = m - 1 - j.val := by rw [List.length_drop]; omega
    have her_len : (mid.eraseIdx j.val).length = m - 1 := List.length_eraseIdx_of_lt j.isLt
    have hmj_lt_b : mid.get j < b := by
      have hpw2 := (List.pairwise_cons.mp hstrict).2
      exact (List.pairwise_append.mp hpw2).2.2 (mid.get j) (List.get_mem _ _) b (by simp)
    have ha_lt_mj : a < mid.get j :=
      (List.pairwise_cons.mp hstrict).1 (mid.get j) (List.mem_append_left _ (List.get_mem _ _))
    have htk_eq := h_sub a (mid.get j) (mid.take j.val) htk_sub (by omega)
      (fun hc => ne_of_lt hmj_lt_b hc.2.1)
    have hdr_eq := h_sub (mid.get j) b (mid.drop (j.val + 1)) hdr_sub (by omega)
      (fun hc => ne_of_gt ha_lt_mj hc.1)
    rw [htk_len] at htk_eq
    rw [hdr_len] at hdr_eq
    have hdeg_add : m - 1 = (m - 1 - j.val) + j.val := by omega
    have hcomp_d : dHom (σ.X a) (σ.X b) (m - 1)
        ((σ.f (mid.get j) b (mid.drop (j.val + 1))).comp (σ.f a (mid.get j) (mid.take j.val))) =
        (dgBoundary σ (mid.get j) b (mid.drop (j.val + 1))).comp
          (σ.f a (mid.get j) (mid.take j.val)) +
        ((-1 : ℤ) ^ (m - 1 - j.val)) •
          (σ.f (mid.get j) b (mid.drop (j.val + 1))).comp
            (dgBoundary σ a (mid.get j) (mid.take j.val)) := by
      rw [hdeg_add, dHom_comp, hdr_eq, htk_eq, Nat.add_sub_cancel]
    rw [hcomp_d]
    by_cases hji : j = i₀
    · subst hji; simp only [↓reduceIte]; abel
    · simp only [hji, ↓reduceIte, zero_add]
      have her_ne : mid.eraseIdx j.val ≠ mid.eraseIdx i₀.val := by
        intro heq
        have hnd : mid.Nodup :=
          (List.pairwise_append.mp (List.pairwise_cons.mp hstrict).2).1.imp ne_of_lt
        have hmem_j : mid.get j ∈ mid.eraseIdx i₀.val := by
          have : (mid.eraseIdx i₀.val).length = m - 1 := List.length_eraseIdx_of_lt i₀.isLt
          by_cases hlt : j.val < i₀.val
          · have hg : (mid.eraseIdx i₀.val)[j.val]'(by omega) = mid.get j := by
              rw [List.getElem_eraseIdx_of_lt (by omega) hlt]; simp [List.get_eq_getElem]
            rw [← hg]; exact List.getElem_mem _
          · have hgt : i₀.val < j.val := by
              have : j.val ≠ i₀.val := fun e => hji (Fin.ext e); omega
            have hg : (mid.eraseIdx i₀.val)[j.val - 1]'(by omega) = mid.get j := by
              rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
              simp [List.get_eq_getElem]; congr 1; omega
            rw [← hg]; exact List.getElem_mem _
        rw [← heq] at hmem_j
        obtain ⟨t, ht, hgetk⟩ := List.getElem_of_mem hmem_j
        have hnodup_get := List.nodup_iff_injective_getElem.mp hnd
        by_cases hkj : t < j.val
        · rw [List.getElem_eraseIdx_of_lt ht hkj] at hgetk
          have : t = j.val := congrArg Fin.val
            (@hnodup_get ⟨t, by omega⟩ ⟨j.val, j.isLt⟩ (by simpa [List.get_eq_getElem] using hgetk))
          omega
        · rw [List.getElem_eraseIdx_of_ge ht (by omega)] at hgetk
          have : t + 1 = j.val := congrArg Fin.val
            (@hnodup_get ⟨t + 1, by omega⟩ ⟨j.val, j.isLt⟩
              (by simpa [List.get_eq_getElem] using hgetk))
          omega
      have her_d := h_sub a b (mid.eraseIdx j.val) her_sub (by omega) (fun hc => her_ne hc.2.2)
      rw [← her_len, her_d]
  conv_lhs => unfold dgBoundary
  rw [dHom_sum]
  have hsum_eq :
      (∑ x : Fin m, dHom (σ.X a) (σ.X b) (m - 1)
        (((-1 : ℤ) ^ (m - x.val)) • (σ.f a b (mid.eraseIdx x.val) -
          (σ.f (mid.get x) b (mid.drop (x.val + 1))).comp
            (σ.f a (mid.get x) (mid.take x.val))))) =
      (∑ x : Fin m, ((-1 : ℤ) ^ (m - x.val)) •
        (if x = i₀ then
          dHom (σ.X a) (σ.X b) (m - 1) (σ.f a b (mid.eraseIdx i₀.val)) -
            dgBoundary σ a b (mid.eraseIdx i₀.val)
        else 0)) +
      (∑ x : Fin m, ((-1 : ℤ) ^ (m - x.val)) •
        (dgBoundary σ a b (mid.eraseIdx x.val) -
          ((dgBoundary σ (mid.get x) b (mid.drop (x.val + 1))).comp
              (σ.f a (mid.get x) (mid.take x.val)) +
            ((-1 : ℤ) ^ (m - 1 - x.val)) •
              (σ.f (mid.get x) b (mid.drop (x.val + 1))).comp
                (dgBoundary σ a (mid.get x) (mid.take x.val))))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [dHom_zsmul, hterm x, smul_add]
  rw [hsum_eq, dgBoundary_double_zero, add_zero]
  rw [Finset.sum_eq_single i₀]
  · simp; rfl
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

def canonMid (d : ℕ) : List (Fin (d + 2)) :=
  (List.finRange d).map (fun t => ⟨t.val + 1, by omega⟩)

lemma canonMid_length (d : ℕ) : (canonMid d).length = d := by
  simp [canonMid]

lemma canonMid_strict (d : ℕ) :
    IsStrictChain (0 : Fin (d + 2)) (Fin.last (d + 1)) (canonMid d) := by
  rw [IsStrictChain, List.pairwise_iff_getElem]
  intro p q hp hq hpq
  have hp' : p < d + 2 := by simp [canonMid] at hp; omega
  have hq' : q < d + 2 := by simp [canonMid] at hq; omega
  have hval : ∀ (t : ℕ) (ht : t < (0 :: (canonMid d ++ [Fin.last (d + 1)])).length),
      ((0 :: (canonMid d ++ [Fin.last (d + 1)]))[t]'ht).val = t := by
    intro t ht
    cases t with
    | zero => rfl
    | succ t =>
      simp only [List.getElem_cons_succ]
      by_cases htd : t < d
      · rw [List.getElem_append_left (by simp [canonMid, htd])]
        simp [canonMid]
      · have hteq : t = d := by simp [canonMid] at ht; omega
        subst hteq
        rw [List.getElem_append_right (by simp [canonMid])]
        simp [canonMid]
  change ((0 :: (canonMid d ++ [Fin.last (d + 1)]))[p]'hp).val <
    ((0 :: (canonMid d ++ [Fin.last (d + 1)]))[q]'hq).val
  rw [hval p hp, hval q hq]
  exact hpq

def chainHom {r : ℕ} (a b : Fin (r + 1)) (mid : List (Fin (r + 1)))
    (h : IsStrictChain a b mid) : ⦋mid.length + 1⦌ ⟶ ⦋r⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => (a :: (mid ++ [b]))[t.val]'(by simp; omega), by
    intro t₁ t₂ ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · have ht₁ : t₁.val < mid.length + 2 := t₁.isLt
      have ht₂ : t₂.val < mid.length + 2 := t₂.isLt
      exact le_of_lt ((List.pairwise_iff_getElem.mp h) t₁.val t₂.val
        (by simp; omega) (by simp; omega) hlt)⟩

lemma chainHom_zero {r : ℕ} (a b : Fin (r + 1)) (mid : List (Fin (r + 1)))
    (h : IsStrictChain a b mid) : (chainHom a b mid h).toOrderHom 0 = a := rfl

lemma chainHom_last {r : ℕ} (a b : Fin (r + 1)) (mid : List (Fin (r + 1)))
    (h : IsStrictChain a b mid) :
    (chainHom a b mid h).toOrderHom (Fin.last (mid.length + 1)) = b := by
  change (a :: (mid ++ [b]))[mid.length + 1]'(by simp) = b
  simp [List.getElem_append_right]

lemma chainHom_map_canonMid {r : ℕ} (a b : Fin (r + 1)) (mid : List (Fin (r + 1)))
    (h : IsStrictChain a b mid) :
    (canonMid mid.length).map (chainHom a b mid h).toOrderHom = mid := by
  apply List.ext_getElem
  · simp [canonMid]
  · intro t ht1 ht2
    simp only [canonMid, List.map_map, List.getElem_map, List.getElem_finRange]
    change (a :: (mid ++ [b]))[t + 1]'(by simp; omega) = mid[t]'ht2
    simp [List.getElem_append_left ht2]

lemma chainHom_comp {r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (u v : Fin (s + 1)) (l : List (Fin (s + 1)))
    (hl : IsStrictChain u v l)
    (himg : IsStrictChain (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom)) :
    chainHom u v l hl ≫ α =
      (eqToHom (by rw [List.length_map])) ≫
        chainHom (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom) himg := by
  have heq_t : ∀ t : Fin (l.length + 2),
      ((eqToHom (by rw [List.length_map]) :
        ⦋l.length + 1⦌ ⟶ ⦋(l.map α.toOrderHom).length + 1⦌).toOrderHom t).val = t.val := by
    intro t
    have hlen : (l.map α.toOrderHom).length = l.length := List.length_map _
    generalize_proofs h1
    revert h1; rw [hlen]; intro _; rfl
  ext ⟨tv, htv⟩ : 3
  have ht_lt : tv < l.length + 2 := htv
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  change α.toOrderHom ((u :: (l ++ [v]))[tv]'(by simp; omega)) =
    (α.toOrderHom u :: (l.map α.toOrderHom ++ [α.toOrderHom v]))[
      ((eqToHom (by rw [List.length_map]) :
        ⦋l.length + 1⦌ ⟶ ⦋(l.map α.toOrderHom).length + 1⦌).toOrderHom ⟨tv, htv⟩).val]'(by
      rw [heq_t]; simp; omega)
  simp only [heq_t]
  cases tv with
  | zero => rfl
  | succ j =>
    simp only [List.getElem_cons_succ]
    by_cases hjl : j < l.length
    · rw [List.getElem_append_left hjl, List.getElem_append_left (by simp [hjl]), List.getElem_map]
    · have hj_eq : j = l.length := by omega
      subst hj_eq
      rw [List.getElem_append_right (le_refl _), List.getElem_append_right (by simp)]
      simp

lemma range_chainHom_map_subset {r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (u v : Fin (s + 1)) (l : List (Fin (s +
  1)))
    (hl : IsStrictChain u v l)
    (himg : IsStrictChain (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom)) :
    Set.range (chainHom (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom) himg).toOrderHom ⊆
      Set.range α.toOrderHom := by
  rintro w ⟨⟨tv, htv⟩, rfl⟩
  have htv' : tv < l.length + 2 := by
    have : (l.map α.toOrderHom).length = l.length := List.length_map _
    have h1 : tv < (l.map α.toOrderHom).length + 2 := htv
    omega
  refine ⟨(chainHom u v l hl).toOrderHom ⟨tv, htv'⟩, ?_⟩
  change α.toOrderHom ((u :: (l ++ [v]))[tv]'(by simp; omega)) =
    (α.toOrderHom u :: (l.map α.toOrderHom ++ [α.toOrderHom v]))[tv]'(by simp; omega)
  cases tv with
  | zero => rfl
  | succ j =>
    simp only [List.getElem_cons_succ]
    by_cases hjl : j < l.length
    · rw [List.getElem_append_left hjl, List.getElem_append_left (by simp [hjl]), List.getElem_map]
    · have hj_eq : j = l.length := by omega
      subst hj_eq
      rw [List.getElem_append_right (le_refl _), List.getElem_append_right (by simp)]; simp

lemma strictChain_of_full_eq {m : ℕ} (a b : Fin (m + 3)) (mid : List (Fin (m + 3)))
    (h : IsStrictChain a b mid) (hlen : mid.length = m + 1) :
    a = 0 ∧ b = Fin.last (m + 2) ∧ mid = canonMid (m + 1) := by
  have hLlen : (a :: (mid ++ [b])).length = m + 3 := by simp [hlen]
  let L := a :: (mid ++ [b])
  have hmono : StrictMono (fun t : Fin (m + 3) =>
    L[t.val]'(by change t.val < (a :: (mid ++ [b])).length; omega)) := by
    intro p q hpq
    exact (List.pairwise_iff_getElem.mp h) p.val q.val
      (by have := p.isLt; omega) (by have := q.isLt; omega) hpq
  have hge : ∀ t : Fin (m + 3),
    t.val ≤ (L[t.val]'(by change t.val < (a :: (mid ++ [b])).length; omega)).val := by
    intro ⟨t, ht⟩
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      simp only
      have h1 : t ≤ (L[t]'(by change t < (a :: (mid ++ [b])).length; omega)).val := ih (by omega)
      have hlt : (L[t]'(by change t < (a :: (mid ++ [b])).length; omega)).val <
          (L[t + 1]'(by change t + 1 < (a :: (mid ++ [b])).length; omega)).val :=
        hmono (show (⟨t, by omega⟩ : Fin (m + 3)) < ⟨t + 1, ht⟩ from Nat.lt_succ_self t)
      omega
  have hle : ∀ t : Fin (m + 3),
    (L[t.val]'(by change t.val < (a :: (mid ++ [b])).length; omega)).val ≤ t.val := by
    intro ⟨t, ht⟩
    have hdesc : ∀ k : ℕ, k ≤ m + 2 →
        (L[m + 2 - k]'(by change m + 2 - k < (a :: (mid ++ [b])).length; omega)).val ≤ m +
          2 - k := by
      intro k hk
      induction k with
      | zero =>
        exact Nat.le_of_lt_succ (L[m +
        2]'(by change m + 2 < (a :: (mid ++ [b])).length; omega)).isLt
      | succ k ih =>
        have h1 := ih (by omega)
        have hlt : (L[m + 2 - (k +
          1)]'(by change m + 2 - (k + 1) < (a :: (mid ++ [b])).length; omega)).val <
            (L[m + 2 - k]'(by change m + 2 - k < (a :: (mid ++ [b])).length; omega)).val :=
          hmono (show (⟨m + 2 - (k + 1), by omega⟩ : Fin (m + 3)) < ⟨m + 2 - k, by omega⟩
            from by change m + 2 - (k + 1) < m + 2 - k; omega)
        omega
    have := hdesc (m + 2 - t) (by omega)
    have hsub : m + 2 - (m + 2 - t) = t := by omega
    simpa [hsub] using this
  have heq : ∀ (t : ℕ) (ht : t < m + 3),
      (L[t]'(by change t < (a :: (mid ++ [b])).length; omega)).val = t := fun t ht =>
    le_antisymm (hle ⟨t, ht⟩) (hge ⟨t, ht⟩)
  refine ⟨?_, ?_, ?_⟩
  · ext; exact heq 0 (by omega)
  · ext
    have hlast := heq (m + 2) (by omega)
    simpa [L, hlen, List.getElem_append_right] using hlast
  · apply List.ext_getElem
    · simp [canonMid, hlen]
    · intro t ht1 ht2
      ext
      have ht := heq (t + 1) (by omega)
      simp only [L, List.getElem_cons_succ, List.getElem_append_left ht1] at ht
      simpa [canonMid] using ht

lemma strictChain_codim1_missing {m : ℕ} {i : Fin (m + 3)}
    (hi0 : 0 < i) (hilast : i < Fin.last (m + 2))
    (a b : Fin (m + 3)) (mid : List (Fin (m + 3)))
    (h : IsStrictChain a b mid) (hlen : mid.length = m)
    (hnot : ∀ j : Fin (m + 3), j ≠ i → j ∈ Set.range (chainHom a b mid h).toOrderHom) :
    a = 0 ∧ b = Fin.last (m + 2) ∧ mid = (canonMid (m + 1)).eraseIdx (i.val - 1) := by
  have hLlen : (a :: (mid ++ [b])).length = m + 2 := by simp [hlen]
  let L := a :: (mid ++ [b])
  have hmono : StrictMono (fun t : Fin (m + 2) =>
    L[t.val]'(by change t.val < (a :: (mid ++ [b])).length; omega)) := by
    intro p q hpq
    exact (List.pairwise_iff_getElem.mp h) p.val q.val
      (by have := p.isLt; omega) (by have := q.isLt; omega) hpq
  have hi_not_mem : ∀ t : Fin (m + 2),
      L[t.val]'(by change t.val < (a :: (mid ++ [b])).length; omega) ≠ i := by
    intro t ht
    have ht' : (chainHom a b mid h).toOrderHom (t.cast (by simp [hlen])) = i := ht
    have hsurj : Function.Surjective (chainHom a b mid h).toOrderHom := by
      intro j
      by_cases hji : j = i
      · subst hji; exact ⟨t.cast (by simp [hlen]), ht'⟩
      · exact hnot j hji
    have hcard := Fintype.card_le_of_surjective _ hsurj
    simp [Fintype.card_fin, hlen] at hcard
  have hval : ∀ t : Fin (m + 2),
      (L[t.val]'(by change t.val < (a :: (mid ++ [b])).length; omega)).val =
        if t.val < i.val then t.val else t.val + 1 := by
    let f : Fin (m + 2) → Fin (m + 3) := fun t =>
      L[t.val]'(by change t.val < (a :: (mid ++ [b])).length; omega)
    let g : Fin (m + 2) → ℕ := fun t => if t.val < i.val then t.val else t.val + 1
    have h1 : ∀ k : ℕ, (hk : k < m + 2) → (f ⟨k, hk⟩).val ≥ g ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : 0 < i.val := hi0
        simp [g, h0]
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val :=
          hmono (show (⟨k, by omega⟩ : Fin (m + 2)) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
        have hne : (f ⟨k + 1, hk⟩).val ≠ i.val :=
          fun e => hi_not_mem ⟨k + 1, hk⟩ (Fin.ext e)
        dsimp only [g] at hprev ⊢; split_ifs at hprev ⊢ <;> omega
    have h2 : ∀ d : ℕ, d ≤ m + 1 →
        (f ⟨m + 1 - d, by omega⟩).val ≤ g ⟨m + 1 - d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have hlast : ¬ (m + 1 < i.val) := by
          have : i.val < m + 2 := hilast; omega
        simp only [Nat.sub_zero, g, hlast, ↓reduceIte]
        exact Nat.le_of_lt_succ (f ⟨m + 1, by omega⟩).isLt
      | succ d ih =>
        intro hd
        have hnext := ih (by omega)
        have hlt : (f ⟨m + 1 - (d + 1), by omega⟩).val < (f ⟨m + 1 - d, by omega⟩).val :=
          hmono (show (⟨m + 1 - (d + 1), by omega⟩ : Fin (m + 2)) < ⟨m + 1 - d, by omega⟩
            from by change m + 1 - (d + 1) < m + 1 - d; omega)
        have hne : (f ⟨m + 1 - (d + 1), by omega⟩).val ≠ i.val :=
          fun e => hi_not_mem ⟨m + 1 - (d + 1), by omega⟩ (Fin.ext e)
        dsimp only [g] at hnext ⊢; split_ifs at hnext ⊢ <;> omega
    intro ⟨t, ht⟩
    have ha := h1 t ht
    have hb := h2 (m + 1 - t) (by omega)
    have hsub : m + 1 - (m + 1 - t) = t := by omega
    simp only [hsub] at hb
    exact le_antisymm hb ha
  have hi0' : 0 < i.val := hi0
  have hilast' : i.val < m + 2 := hilast
  refine ⟨?_, ?_, ?_⟩
  · ext; simpa [L, hi0'] using hval 0
  · ext
    have hl := hval (Fin.last (m + 1))
    have hnotlt : ¬ (m + 1 < i.val) := by omega
    simpa [L, hlen, List.getElem_append_right, hnotlt] using hl
  · apply List.ext_getElem
    · rw [List.length_eraseIdx_of_lt (by simp [canonMid]; omega), canonMid_length]; omega
    · intro t ht1 ht2
      ext
      have ht := hval ⟨t + 1, by omega⟩
      simp only [L, List.getElem_cons_succ, List.getElem_append_left ht1] at ht
      rw [ht]
      by_cases hlt : t < i.val - 1
      · rw [List.getElem_eraseIdx_of_lt ht2 hlt]
        have hlt2 : t + 1 < i.val := by omega
        simp [canonMid, hlt2]
      · rw [List.getElem_eraseIdx_of_ge ht2 (by omega)]
        have hnotlt : ¬ (t + 1 < i.val) := by omega
        simp [canonMid, hnotlt]

theorem isQuasicategory_of_isDgNerve (N : SSet.{u + 1})
    (e : ∀ r : ℕ, N _⦋r⦌ ≃ DGNerveSimplex k r)
    (he : ∀ {r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (σ : N _⦋r⦌),
      (e s (N.map α.op σ)).toDGNerveRaw = dgNervePullbackRaw α (e r σ).toDGNerveRaw) :
    IsQuasicategory N := by
  classical
  intro m i σ₀ hi0 hilast
  have hi0' : 0 < i.val := hi0
  have hilast' : i.val < m + 2 := hilast
  let i₀ : Fin (m + 1) := ⟨i.val - 1, by omega⟩
  let inHorn {s : ℕ} (α : ⦋s⦌ ⟶ ⦋m + 2⦌) : Prop :=
    SSet.stdSimplex.objEquiv.{u + 1}.symm α ∈ (SSet.horn.{u + 1} (m + 2) i).obj (op ⦋s⦌)
  let evalH {s : ℕ} (α : ⦋s⦌ ⟶ ⦋m + 2⦌) (hα : inHorn α) : DGNerveSimplex k s :=
    e s (σ₀.app (op ⦋s⦌) ⟨SSet.stdSimplex.objEquiv.symm α, hα⟩)
  have hnat : ∀ {s t : ℕ} (α : ⦋s⦌ ⟶ ⦋m + 2⦌) (hα : inHorn α) (β : ⦋t⦌ ⟶ ⦋s⦌)
      (hβα : inHorn (β ≫ α)),
      (evalH (β ≫ α) hβα).toDGNerveRaw = dgNervePullbackRaw β (evalH α hα).toDGNerveRaw := by
    intro s t α hα β hβα
    have hmap : (Λ[m + 2, i] : SSet.{u + 1}).map β.op ⟨SSet.stdSimplex.objEquiv.symm α, hα⟩ =
        ⟨SSet.stdSimplex.objEquiv.symm (β ≫ α), hβα⟩ := Subtype.ext rfl
    have hσ := ConcreteCategory.congr_hom (σ₀.naturality β.op)
      ⟨SSet.stdSimplex.objEquiv.symm α, hα⟩
    dsimp only [evalH]
    change (e t (σ₀.app (op ⦋t⦌) ⟨SSet.stdSimplex.objEquiv.symm (β ≫ α), hβα⟩)).toDGNerveRaw = _
    rw [← hmap]
    have hσ' : σ₀.app (op ⦋t⦌) ((Λ[m + 2, i] : SSet.{u + 1}).map β.op
        ⟨SSet.stdSimplex.objEquiv.symm α, hα⟩) =
        N.map β.op (σ₀.app (op ⦋s⦌) ⟨SSet.stdSimplex.objEquiv.symm α, hα⟩) :=
      (ConcreteCategory.comp_apply _ _ _).symm.trans (hσ.trans (ConcreteCategory.comp_apply _ _ _))
    rw [hσ', he β]
  let vHom (p : Fin (m + 3)) : ⦋0⦌ ⟶ ⦋m + 2⦌ :=
    SimplexCategory.Hom.mk (OrderHom.const (Fin 1) p)
  have hvHorn : ∀ p : Fin (m + 3), inHorn (vHom p) := by
    intro p
    change _ ∈ (SSet.horn.{u + 1} (m + 2) i).obj (op ⦋0⦌)
    rw [SSet.mem_horn_iff_notMem_range]
    by_cases hp0 : p = 0
    · refine ⟨Fin.last (m + 2), ne_of_gt hilast, ?_⟩
      rintro ⟨t, ht⟩
      have : p = Fin.last (m + 2) := ht
      rw [hp0] at this
      have := congrArg Fin.val this; simp at this
    · refine ⟨0, ne_of_lt hi0, ?_⟩
      rintro ⟨t, ht⟩
      exact hp0 ht
  let Xv (p : Fin (m + 3)) : ChainComplex k := (evalH (vHom p) (hvHorn p)).X 0
  have hX_eval : ∀ {s : ℕ} (α : ⦋s⦌ ⟶ ⦋m + 2⦌) (hα : inHorn α) (t : Fin (s + 1)),
      (evalH α hα).X t = Xv (α.toOrderHom t) := by
    intro s α hα t
    let β : ⦋0⦌ ⟶ ⦋s⦌ := SimplexCategory.Hom.mk (OrderHom.const (Fin 1) t)
    have hcomp : β ≫ α = vHom (α.toOrderHom t) := by ext x : 3; rfl
    have hβα : inHorn (β ≫ α) := by rw [hcomp]; exact hvHorn _
    have hraw := hnat α hα β hβα
    have h0 := congrArg (fun ρ => ρ.X 0) hraw
    have h0' : (evalH (β ≫ α) hβα).X 0 = Xv (α.toOrderHom t) := by
      dsimp [Xv, evalH]; congr 2
    exact h0.symm.trans h0'
  let hornF (a b : Fin (m + 3)) (mid : List (Fin (m + 3)))
      (h : IsStrictChain a b mid) (hH : inHorn (chainHom a b mid h)) :
      Total (Xv a).C →ₗ[k] Total (Xv b).C :=
    castHom
      ((hX_eval (chainHom a b mid h) hH 0).trans (by rw [chainHom_zero]))
      ((hX_eval (chainHom a b mid h) hH (Fin.last (mid.length + 1))).trans (by rw [chainHom_last]))
      ((evalH (chainHom a b mid h) hH).f 0 (Fin.last (mid.length + 1)) (canonMid mid.length))
  have hhornF_agree : ∀ {s : ℕ} (α : ⦋s⦌ ⟶ ⦋m + 2⦌) (hα : inHorn α)
      (u v : Fin (s + 1)) (l : List (Fin (s + 1))) (hl : IsStrictChain u v l)
      (himg : IsStrictChain (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom))
      (hH : inHorn (chainHom (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom) himg)),
      hornF (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom) himg hH =
        castHom (hX_eval α hα u) (hX_eval α hα v) ((evalH α hα).f u v l) := by
    intro s α hα u v l hl himg hH
    let β := chainHom u v l hl
    have hcomp := chainHom_comp α u v l hl himg
    have hβα : inHorn (β ≫ α) :=
      (SSet.horn.{u + 1} (m + 2) i).map β.op hα
    have hraw := hnat α hα β hβα
    have hpb : (dgNervePullbackRaw β (evalH α hα).toDGNerveRaw).f
        0 (Fin.last (l.length + 1)) (canonMid l.length) =
        castHom
          (congrArg (evalH α hα).X (chainHom_zero u v l hl).symm)
          (congrArg (evalH α hα).X (chainHom_last u v l hl).symm)
          ((evalH α hα).f u v l) := by
      dsimp only [dgNervePullbackRaw]
      have hst1 := canonMid_strict l.length
      have hst2 : IsStrictChain (β.toOrderHom 0) (β.toOrderHom (Fin.last (l.length + 1)))
          ((canonMid l.length).map β.toOrderHom) := by
        rw [chainHom_zero, chainHom_last, chainHom_map_canonMid]; exact hl
      rw [if_pos hst1, if_pos hst2]
      generalize_proofs
      have h0 : β.toOrderHom 0 = u := chainHom_zero u v l hl
      have h1 : β.toOrderHom (Fin.last (l.length + 1)) = v := chainHom_last u v l hl
      have hm : (canonMid l.length).map β.toOrderHom = l := chainHom_map_canonMid u v l hl
      rw [hm]
      have hcast : ∀ (x y : Fin (s + 1)) (hx : u = x) (hy : v = y),
          (evalH α hα).f x y l =
            castHom (congrArg (evalH α hα).X hx) (congrArg (evalH α hα).X hy)
              ((evalH α hα).f u v l) := by
        rintro _ _ rfl rfl; rfl
      exact hcast _ _ h0.symm h1.symm
    have hlen : (l.map α.toOrderHom).length = l.length := List.length_map _
    have hgen : ∀ (d : ℕ) (hd : d = l.length)
        (γ : ⦋d + 1⦌ ⟶ ⦋m + 2⦌) (hγ : inHorn γ)
        (hγ_eq : (eqToHom (by rw [hd])) ≫ β ≫ α = γ)
        (hγ0 : γ.toOrderHom 0 = α.toOrderHom u)
        (hγ1 : γ.toOrderHom (Fin.last (d + 1)) = α.toOrderHom v),
        castHom
          ((hX_eval γ hγ 0).trans (by rw [hγ0]))
          ((hX_eval γ hγ (Fin.last (d + 1))).trans (by rw [hγ1]))
          ((evalH γ hγ).f 0 (Fin.last (d + 1)) (canonMid d)) =
        castHom (hX_eval α hα u) (hX_eval α hα v) ((evalH α hα).f u v l) := by
      rintro _ rfl γ hγ hγ_eq hγ0 hγ1
      simp only [eqToHom_refl, Category.id_comp] at hγ_eq
      subst hγ_eq
      have hf := dgNerveRaw_eq_f_cast hraw 0 (Fin.last (l.length + 1)) (canonMid l.length)
      rw [hpb] at hf
      have hf' := congrArg
        (castHom
          ((congrArg (evalH α hα).X (chainHom_zero u v l hl)).trans (hX_eval α hα u))
          ((congrArg (evalH α hα).X (chainHom_last u v l hl)).trans (hX_eval α hα v))) hf
      rw [castHom_trans, castHom_trans] at hf'
      convert hf' using 1
    exact hgen (l.map α.toOrderHom).length hlen
      (chainHom (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom) himg) hH
      (by rw [hcomp, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
      (chainHom_zero _ _ _ _) (chainHom_last _ _ _ _)
  have hclassify : ∀ (a b : Fin (m + 3)) (mid : List (Fin (m + 3))) (h : IsStrictChain a b mid),
      inHorn (chainHom a b mid h) ∨
      (a = 0 ∧ b = Fin.last (m + 2) ∧ mid = canonMid (m + 1)) ∨
      (a = 0 ∧ b = Fin.last (m + 2) ∧ mid = (canonMid (m + 1)).eraseIdx i₀.val) := by
    intro a b mid h
    by_cases hH : inHorn (chainHom a b mid h)
    · exact Or.inl hH
    · right
      have hnot : ∀ j : Fin (m + 3), j ≠ i → j ∈ Set.range (chainHom a b mid h).toOrderHom := by
        intro j hj
        by_contra hnm
        exact hH ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, hj, hnm⟩)
      have hlen_le : mid.length + 2 ≤ m + 3 := by
        have hnd : (a :: (mid ++ [b])).Nodup := h.imp ne_of_lt
        have hle := List.Nodup.length_le_card hnd
        simpa [Fintype.card_fin] using hle
      have hlen_ge : m + 2 ≤ mid.length + 2 := by
        have hsub : (Finset.univ.erase i : Finset (Fin (m + 3))) ⊆
            Finset.univ.image (chainHom a b mid h).toOrderHom := by
          intro j hj
          rw [Finset.mem_image]
          obtain ⟨t, ht⟩ := hnot j (Finset.mem_erase.mp hj).1
          exact ⟨t, Finset.mem_univ _, ht⟩
        have hc := Finset.card_le_card hsub
        have hc1 : (Finset.univ.erase i : Finset (Fin (m + 3))).card = m + 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
        have hc2 : (Finset.univ.image (chainHom a b mid h).toOrderHom).card ≤ mid.length + 2 :=
          (Finset.card_image_le).trans (by simp [Fintype.card_fin])
        omega
      by_cases hfull : mid.length = m + 1
      · exact Or.inl (strictChain_of_full_eq a b mid h hfull)
      · have hcodim1 : mid.length = m := by omega
        exact Or.inr (strictChain_codim1_missing hi0 hilast a b mid h hcodim1 hnot)
  let σ₀_raw : DGNerveRaw k (m + 2) :=
    { X := Xv
      f := fun a b mid =>
        if h : IsStrictChain a b mid then
          if hH : inHorn (chainHom a b mid h) then hornF a b mid h hH else 0
        else 0 }
  let fullMid : List (Fin (m + 3)) := canonMid (m + 1)
  have hfull_len : fullMid.length = m + 1 := canonMid_length (m + 1)
  let missMid : List (Fin (m + 3)) := fullMid.eraseIdx i₀.val
  let i₀' : Fin fullMid.length := ⟨i₀.val, by rw [hfull_len]; exact i₀.isLt⟩
  let fMiss : Total (Xv 0).C →ₗ[k] Total (Xv (Fin.last (m + 2))).C :=
    (σ₀_raw.f (fullMid.get i₀') (Fin.last (m + 2)) (fullMid.drop (i₀'.val + 1))).comp
        (σ₀_raw.f 0 (fullMid.get i₀') (fullMid.take i₀'.val)) -
      ((-1 : ℤ) ^ (fullMid.length - i₀'.val)) •
        (∑ j ∈ Finset.univ.erase i₀',
          ((-1 : ℤ) ^ (fullMid.length - j.val)) •
            (σ₀_raw.f 0 (Fin.last (m + 2)) (fullMid.eraseIdx j.val) -
              (σ₀_raw.f (fullMid.get j) (Fin.last (m + 2)) (fullMid.drop (j.val + 1))).comp
                (σ₀_raw.f 0 (fullMid.get j) (fullMid.take j.val))))
  let σ_raw : DGNerveRaw k (m + 2) :=
    { X := Xv
      f := fun a b mid =>
        if h : IsStrictChain a b mid then
          if hH : inHorn (chainHom a b mid h) then hornF a b mid h hH
          else if hm : a = 0 ∧ b = Fin.last (m + 2) ∧ mid = missMid then
            castHom (congrArg Xv hm.1.symm) (congrArg Xv hm.2.1.symm) fMiss
          else 0
        else 0 }
  have hσ_horn : ∀ a b mid (h : IsStrictChain a b mid) (hH : inHorn (chainHom a b mid h)),
      σ_raw.f a b mid = hornF a b mid h hH := by
    intro a b mid h hH; simp [σ_raw, h, hH]
  have hσ_eq_σ0 : ∀ a b mid, ¬ (a = 0 ∧ b = Fin.last (m + 2) ∧ mid = missMid) →
      σ_raw.f a b mid = σ₀_raw.f a b mid := by
    intro a b mid hne; dsimp [σ_raw, σ₀_raw]
    split_ifs <;> first | rfl | exact absurd ‹_› hne
  have hmiss_not_horn : ∀ h : IsStrictChain 0 (Fin.last (m + 2)) missMid,
      ¬ inHorn (chainHom 0 (Fin.last (m + 2)) missMid h) := by
    intro h hH
    obtain ⟨j, hji, hjnm⟩ := (SSet.mem_horn_iff_notMem_range _ i).mp hH
    apply hjnm
    have hmlen : missMid.length = m := by
      rw [List.length_eraseIdx_of_lt (by rw [hfull_len]; exact i₀.isLt), hfull_len]; omega
    by_cases hj0 : j = 0
    · refine ⟨0, ?_⟩
      change (chainHom 0 (Fin.last (m + 2)) missMid h).toOrderHom 0 = j
      rw [chainHom_zero, hj0]
    · by_cases hjl : j = Fin.last (m + 2)
      · refine ⟨Fin.last (missMid.length + 1), ?_⟩
        change (chainHom 0 (Fin.last (m + 2)) missMid h).toOrderHom (Fin.last (missMid.length +
          1)) = j
        rw [chainHom_last, hjl]
      · have hj_gt : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj0 (Fin.ext e))
        have hj_lt : j.val < m + 2 := by
          have : j.val ≠ m + 2 := fun e => hjl (Fin.ext e); have := j.isLt; omega
        by_cases hlt : j.val < i.val
        · refine ⟨⟨j.val, by omega⟩, ?_⟩
          change (0 :: (missMid ++ [Fin.last (m + 2)]))[j.val]'(by simp; omega) = j
          have hj1 : (0 :: (missMid ++ [Fin.last (m + 2)]))[j.val]'(by simp; omega) =
              (0 :: (missMid ++ [Fin.last (m + 2)]))[(j.val - 1) + 1]'(by simp; omega) := by
            congr 1; omega
          have hjm : j.val - 1 < missMid.length := by omega
          rw [hj1, List.getElem_cons_succ, List.getElem_append_left hjm]
          rw [List.getElem_eraseIdx_of_lt (by simpa [missMid] using hjm) (by dsimp [i₀]; omega)]
          ext; simp [fullMid, canonMid]; omega
        · have hgt : i.val < j.val := by
            have : j.val ≠ i.val := fun e => hji (Fin.ext e); omega
          refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          change (0 :: (missMid ++ [Fin.last (m + 2)]))[j.val - 1]'(by simp; omega) = j
          have hj1 : (0 :: (missMid ++ [Fin.last (m + 2)]))[j.val - 1]'(by simp; omega) =
              (0 :: (missMid ++ [Fin.last (m + 2)]))[(j.val - 2) + 1]'(by simp; omega) := by
            congr 1; omega
          have hjm : j.val - 2 < missMid.length := by omega
          rw [hj1, List.getElem_cons_succ, List.getElem_append_left hjm]
          rw [List.getElem_eraseIdx_of_ge (by simpa [missMid] using hjm) (by dsimp [i₀]; omega)]
          ext; simp [fullMid, canonMid]; omega
  have hfull_not_horn : ∀ h : IsStrictChain 0 (Fin.last (m + 2)) fullMid,
      ¬ inHorn (chainHom 0 (Fin.last (m + 2)) fullMid h) := by
    intro h hH
    obtain ⟨⟨jv, hjv⟩, _, hjnm⟩ := (SSet.mem_horn_iff_notMem_range _ i).mp hH
    apply hjnm
    refine ⟨⟨jv, by rw [hfull_len]; omega⟩, ?_⟩
    have hlt_j : jv < (0 :: (fullMid ++ [Fin.last (m + 2)])).length := by
      simp [hfull_len]; omega
    change (0 :: (fullMid ++ [Fin.last (m + 2)]))[jv]'hlt_j = ⟨jv, hjv⟩
    cases jv with
    | zero => rfl
    | succ t =>
      simp only [List.getElem_cons_succ]
      by_cases htm : t < m + 1
      · rw [List.getElem_append_left (by rw [hfull_len]; exact htm)]
        ext; simp [fullMid, canonMid]
      · have hteq : t = m + 1 := by omega
        subst hteq
        rw [List.getElem_append_right (by rw [hfull_len])]
        ext; simp [hfull_len]
  have hσ_full : σ_raw.f 0 (Fin.last (m + 2)) fullMid = 0 := by
    have hst := canonMid_strict (m + 1)
    have hne : fullMid ≠ missMid := by
      intro heq
      have := congrArg List.length heq
      rw [List.length_eraseIdx_of_lt (by rw [hfull_len]; exact i₀.isLt), hfull_len] at this
      omega
    simp [σ_raw, hfull_not_horn hst, hne]
  have hσ_miss : σ_raw.f 0 (Fin.last (m + 2)) missMid = fMiss := by
    have hst : IsStrictChain 0 (Fin.last (m + 2)) missMid :=
      (canonMid_strict (m + 1)).sublist
        (List.Sublist.cons_cons _ (List.Sublist.append_right (List.eraseIdx_sublist _ _) _))
    simp [σ_raw, hst, hmiss_not_horn hst, castHom_rfl]
  have hbdry_full : dgBoundary σ_raw 0 (Fin.last (m + 2)) fullMid = 0 := by
    unfold dgBoundary
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀')]
    have hmiss_eq : fullMid.eraseIdx i₀'.val = missMid := rfl
    have htake_ne : ¬ ((0 : Fin (m + 3)) = 0 ∧ fullMid.get i₀' = Fin.last (m + 2) ∧
        fullMid.take i₀'.val = missMid) := by
      rintro ⟨_, h1, _⟩
      have hlt : fullMid.get i₀' < Fin.last (m + 2) := by
        have hpw2 := (List.pairwise_cons.mp (canonMid_strict (m + 1))).2
        exact (List.pairwise_append.mp hpw2).2.2 _ (List.get_mem _ _) _ (by simp)
      exact ne_of_lt hlt h1
    have hdrop_ne : ¬ (fullMid.get i₀' = 0 ∧ Fin.last (m + 2) = Fin.last (m + 2) ∧
        fullMid.drop (i₀'.val + 1) = missMid) := by
      rintro ⟨h1, _, _⟩
      have hgt : 0 < fullMid.get i₀' :=
        (List.pairwise_cons.mp (canonMid_strict (m + 1))).1 _
          (List.mem_append_left _ (List.get_mem _ _))
      exact ne_of_gt hgt h1
    rw [hmiss_eq, hσ_miss, hσ_eq_σ0 _ _ _ hdrop_ne, hσ_eq_σ0 _ _ _ htake_ne]
    have hsum_eq :
        ∑ j ∈ Finset.univ.erase i₀',
          ((-1 : ℤ) ^ (fullMid.length - j.val)) •
            (σ_raw.f 0 (Fin.last (m + 2)) (fullMid.eraseIdx j.val) -
              (σ_raw.f (fullMid.get j) (Fin.last (m + 2)) (fullMid.drop (j.val + 1))).comp
                (σ_raw.f 0 (fullMid.get j) (fullMid.take j.val))) =
        ∑ j ∈ Finset.univ.erase i₀',
          ((-1 : ℤ) ^ (fullMid.length - j.val)) •
            (σ₀_raw.f 0 (Fin.last (m + 2)) (fullMid.eraseIdx j.val) -
              (σ₀_raw.f (fullMid.get j) (Fin.last (m + 2)) (fullMid.drop (j.val + 1))).comp
                (σ₀_raw.f 0 (fullMid.get j) (fullMid.take j.val))) := by
      apply Finset.sum_congr rfl; intro j hj
      have hjne : j ≠ i₀' := (Finset.mem_erase.mp hj).1
      have her_ne : fullMid.eraseIdx j.val ≠ missMid := by
        intro heq
        have hnd : fullMid.Nodup :=
          (List.pairwise_append.mp (List.pairwise_cons.mp (canonMid_strict (m + 1))).2).1.imp
            ne_of_lt
        have hmem_j : fullMid.get j ∈ missMid := by
          have hl : missMid.length = m := by
            rw [List.length_eraseIdx_of_lt (by rw [hfull_len]; exact i₀.isLt), hfull_len]; omega
          have hi0_eq : i₀'.val = i₀.val := rfl
          by_cases hlt : j.val < i₀'.val
          · have hlt' : j.val < missMid.length := by omega
            have hg : missMid[j.val]'hlt' = fullMid.get j := by
              rw [List.getElem_eraseIdx_of_lt (by simpa [missMid] using hlt') (by omega)]
              simp [List.get_eq_getElem]
            rw [← hg]; exact List.getElem_mem _
          · have hgt : i₀'.val < j.val := by
              have : j.val ≠ i₀'.val := fun e => hjne (Fin.ext e); omega
            have hlt' : j.val - 1 < missMid.length := by have := j.isLt; omega
            have hg : missMid[j.val - 1]'hlt' = fullMid.get j := by
              rw [List.getElem_eraseIdx_of_ge (by simpa [missMid] using hlt') (by omega)]
              simp only [List.get_eq_getElem]; congr 1; omega
            rw [← hg]; exact List.getElem_mem _
        rw [← heq] at hmem_j
        obtain ⟨t, ht, hgetk⟩ := List.getElem_of_mem hmem_j
        have hlen_ej : (fullMid.eraseIdx j.val).length = fullMid.length - 1 :=
          List.length_eraseIdx_of_lt j.isLt
        have hnodup_get := List.nodup_iff_injective_getElem.mp hnd
        by_cases hkj : t < j.val
        · rw [List.getElem_eraseIdx_of_lt ht hkj] at hgetk
          have hteq := congrArg Fin.val (@hnodup_get ⟨t, by omega⟩ ⟨j.val, j.isLt⟩
            (by simpa [List.get_eq_getElem] using hgetk))
          simp only at hteq; omega
        · rw [List.getElem_eraseIdx_of_ge ht (by omega)] at hgetk
          have hteq := congrArg Fin.val (@hnodup_get ⟨t + 1, by omega⟩ ⟨j.val, j.isLt⟩
            (by simpa [List.get_eq_getElem] using hgetk))
          simp only at hteq; omega
      have htk_ne : ¬ ((0 : Fin (m + 3)) = 0 ∧ fullMid.get j = Fin.last (m + 2) ∧
          fullMid.take j.val = missMid) := by
        rintro ⟨_, h1, _⟩
        have hpw2 := (List.pairwise_cons.mp (canonMid_strict (m + 1))).2
        exact ne_of_lt ((List.pairwise_append.mp hpw2).2.2 _ (List.get_mem _ _) _ (by simp)) h1
      have hdr_ne : ¬ (fullMid.get j = 0 ∧ Fin.last (m + 2) = Fin.last (m + 2) ∧
          fullMid.drop (j.val + 1) = missMid) := by
        rintro ⟨h1, _, _⟩
        exact ne_of_gt ((List.pairwise_cons.mp (canonMid_strict (m + 1))).1 _
          (List.mem_append_left _ (List.get_mem _ _))) h1
      rw [hσ_eq_σ0 _ _ _ (fun hc => her_ne hc.2.2), hσ_eq_σ0 _ _ _ hdr_ne,
        hσ_eq_σ0 _ _ _ htk_ne]
    rw [hsum_eq]
    dsimp only [fMiss]
    set Srest := ∑ j ∈ Finset.univ.erase i₀',
      ((-1 : ℤ) ^ (fullMid.length - j.val)) •
        (σ₀_raw.f 0 (Fin.last (m + 2)) (fullMid.eraseIdx j.val) -
          (σ₀_raw.f (fullMid.get j) (Fin.last (m + 2)) (fullMid.drop (j.val + 1))).comp
            (σ₀_raw.f 0 (fullMid.get j) (fullMid.take j.val)))
    set C0 := (σ₀_raw.f (fullMid.get i₀') (Fin.last (m + 2)) (fullMid.drop (i₀'.val + 1))).comp
        (σ₀_raw.f 0 (fullMid.get i₀') (fullMid.take i₀'.val))
    have hsq : ((-1 : ℤ) ^ (fullMid.length - i₀'.val)) * ((-1 : ℤ) ^ (fullMid.length -
      i₀'.val)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hcancel : C0 - ((-1 : ℤ) ^ (fullMid.length - i₀'.val)) • Srest - C0 =
        -(((-1 : ℤ) ^ (fullMid.length - i₀'.val)) • Srest) := by abel
    rw [hcancel, smul_neg, smul_smul, hsq, one_smul, neg_add_cancel]
  have hσ0_shifts : ∀ a b mid, IsStrictChain a b mid →
      ShiftsDegree (σ₀_raw.f a b mid) (mid.length : ℤ) := by
    intro a b mid h
    dsimp only [σ₀_raw]
    rw [dif_pos h]
    split_ifs with hH
    · apply castHom_shifts
      have hs := (evalH (chainHom a b mid h) hH).f_shifts
        0 (Fin.last (mid.length + 1)) (canonMid mid.length) (canonMid_strict mid.length)
      simpa [canonMid_length] using hs
    · exact shiftsDegree_zero _
  have hfMiss_shifts : ShiftsDegree fMiss (m : ℤ) := by
    dsimp only [fMiss]
    have hst_full : IsStrictChain (0 : Fin (m + 3)) (Fin.last (m + 2)) fullMid :=
      canonMid_strict (m + 1)
    have hsub_tk : ∀ j : Fin fullMid.length,
        IsStrictChain 0 (fullMid.get j) (fullMid.take j.val) := by
      intro j
      have hsp : fullMid = fullMid.take j.val ++ fullMid.get j :: fullMid.drop (j.val + 1) := by
        simp only [List.get_eq_getElem]; rw [List.cons_getElem_drop_succ, List.take_append_drop]
      refine List.Pairwise.sublist ?_ hst_full
      conv_rhs => rw [hsp]
      apply List.Sublist.cons_cons; rw [List.append_assoc]
      apply List.Sublist.append_left; exact List.Sublist.cons_cons _ (List.nil_sublist _)
    have hsub_dr : ∀ j : Fin fullMid.length,
        IsStrictChain (fullMid.get j) (Fin.last (m + 2)) (fullMid.drop (j.val + 1)) := by
      intro j
      have hsp : fullMid = fullMid.take j.val ++ fullMid.get j :: fullMid.drop (j.val + 1) := by
        simp only [List.get_eq_getElem]; rw [List.cons_getElem_drop_succ, List.take_append_drop]
      refine List.Pairwise.sublist ?_ hst_full
      conv_rhs => rw [hsp]
      rw [List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
    have hsub_er : ∀ j : Fin fullMid.length,
        IsStrictChain 0 (Fin.last (m + 2)) (fullMid.eraseIdx j.val) := fun j =>
      hst_full.sublist
        (List.Sublist.cons_cons _ (List.Sublist.append_right (List.eraseIdx_sublist _ _) _))
    have hcomp_sh : ∀ j : Fin fullMid.length,
        ShiftsDegree
          ((σ₀_raw.f (fullMid.get j) (Fin.last (m + 2)) (fullMid.drop (j.val + 1))).comp
            (σ₀_raw.f 0 (fullMid.get j) (fullMid.take j.val))) (m : ℤ) := by
      intro j
      have h1 := hσ0_shifts _ _ _ (hsub_tk j)
      have h2 := hσ0_shifts _ _ _ (hsub_dr j)
      have hd : ((fullMid.take j.val).length : ℤ) + ((fullMid.drop (j.val + 1)).length : ℤ) =
          (m : ℤ) := by
        have ht : (fullMid.take j.val).length = j.val := List.length_take_of_le (le_of_lt j.isLt)
        have hdr : (fullMid.drop (j.val + 1)).length = m - j.val := by
          have := j.isLt; simp only [List.length_drop]; omega
        have hjle : j.val ≤ m := by have := j.isLt; omega
        omega
      rw [← hd]; exact shiftsDegree_comp h1 h2
    apply shiftsDegree_sub (hcomp_sh i₀')
    apply shiftsDegree_zsmul
    apply shiftsDegree_sum
    intro j _
    apply shiftsDegree_zsmul
    apply shiftsDegree_sub _ (hcomp_sh j)
    have h1 := hσ0_shifts _ _ _ (hsub_er j)
    have hl : (fullMid.eraseIdx j.val).length = m := by
      rw [List.length_eraseIdx_of_lt j.isLt, hfull_len]; omega
    rwa [hl] at h1
  have hdg_horn : ∀ a b mid (h : IsStrictChain a b mid) (hH : inHorn (chainHom a b mid h)),
      dHom (Xv a) (Xv b) mid.length (σ_raw.f a b mid) = dgBoundary σ_raw a b mid := by
    intro a b mid h hH
    rw [hσ_horn a b mid h hH]
    let α := chainHom a b mid h
    let sα := evalH α hH
    have h0 : α.toOrderHom 0 = a := chainHom_zero a b mid h
    have h1 : α.toOrderHom (Fin.last (mid.length + 1)) = b := chainHom_last a b mid h
    have hm : (canonMid mid.length).map α.toOrderHom = mid := chainHom_map_canonMid a b mid h
    have hXa : sα.X 0 = Xv a := (hX_eval α hH 0).trans (by rw [h0])
    have hXb : sα.X (Fin.last (mid.length + 1)) = Xv b :=
      (hX_eval α hH (Fin.last (mid.length + 1))).trans (by rw [h1])
    change dHom (Xv a) (Xv b) mid.length
      (castHom hXa hXb (sα.f 0 (Fin.last (mid.length + 1)) (canonMid mid.length))) = _
    have hdg_s := sα.dg_eq 0 (Fin.last (mid.length + 1)) (canonMid mid.length)
      (canonMid_strict mid.length)
    conv_lhs at hdg_s => rw [canonMid_length]
    rw [castHom_dHom, hdg_s]
    rw [castHom_sum]
    unfold dgBoundary
    have hcl_len : (canonMid mid.length).length = mid.length := canonMid_length mid.length
    refine Finset.sum_bij (fun j _ => ⟨j.val, by have := j.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ heq => Fin.ext (congrArg (Fin.val (n := mid.length)) heq))
      (fun j _ => ⟨⟨j.val, by rw [hcl_len]; exact j.isLt⟩, Finset.mem_univ _, rfl⟩) ?_
    intro j _
    have hcl : (canonMid mid.length).length = mid.length := canonMid_length mid.length
    have hj_lt : j.val < mid.length := by omega
    have hexp : (canonMid mid.length).length - j.val = mid.length - j.val := by omega
    rw [castHom_zsmul, castHom_sub, hexp]
    have hst_α : StrictMono α.toOrderHom := by
      intro p q hpq
      have hp : p.val < mid.length + 2 := p.isLt
      have hq : q.val < mid.length + 2 := q.isLt
      exact (List.pairwise_iff_getElem.mp h) p.val q.val (by simp; omega) (by simp; omega) hpq
    have hsub_horn : ∀ (u v : Fin (mid.length + 2)) (l : List (Fin (mid.length + 2)))
        (hl : IsStrictChain u v l),
        ∃ himg : IsStrictChain (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom),
          inHorn (chainHom (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom) himg) := by
      intro u v l hl
      have himg : IsStrictChain (α.toOrderHom u) (α.toOrderHom v) (l.map α.toOrderHom) := by
        have hmap_eq : α.toOrderHom u :: (l.map α.toOrderHom ++ [α.toOrderHom v]) =
            (u :: (l ++ [v])).map α.toOrderHom := by simp
        rw [IsStrictChain, hmap_eq, List.pairwise_map]
        exact hl.imp fun {x y} hxy => hst_α hxy
      refine ⟨himg, ?_⟩
      obtain ⟨w, hwi, hwnm⟩ := (SSet.mem_horn_iff_notMem_range _ i).mp hH
      change _ ∈ (SSet.horn.{u + 1} (m + 2) i).obj _
      rw [SSet.mem_horn_iff_notMem_range]
      exact ⟨w, hwi, fun hw => hwnm (range_chainHom_map_subset α u v l hl himg hw)⟩
    have hcm_get : α.toOrderHom ((canonMid mid.length).get j) = mid.get ⟨j.val, hj_lt⟩ := by
      have := congrArg (fun l : List (Fin (m + 3)) => l[j.val]?) hm
      simpa [List.getElem?_eq_getElem hj_lt, List.get_eq_getElem] using this
    have hcm_er : ((canonMid mid.length).eraseIdx j.val).map α.toOrderHom =
        mid.eraseIdx j.val := by
      rw [← List.eraseIdx_map, hm]
    have hcm_tk : ((canonMid mid.length).take j.val).map α.toOrderHom = mid.take j.val := by
      rw [List.map_take, hm]
    have hcm_dr : ((canonMid mid.length).drop (j.val + 1)).map α.toOrderHom =
        mid.drop (j.val + 1) := by
      rw [List.map_drop, hm]
    have hst_cm := canonMid_strict mid.length
    have hsp_cm : canonMid mid.length =
        (canonMid mid.length).take j.val ++
          (canonMid mid.length).get j :: (canonMid mid.length).drop (j.val + 1) := by
      simp only [List.get_eq_getElem]; rw [List.cons_getElem_drop_succ, List.take_append_drop]
    have hl_er : IsStrictChain 0 (Fin.last (mid.length + 1))
        ((canonMid mid.length).eraseIdx j.val) :=
      hst_cm.sublist
        (List.Sublist.cons_cons _ (List.Sublist.append_right (List.eraseIdx_sublist _ _) _))
    have hl_tk : IsStrictChain 0 ((canonMid mid.length).get j)
        ((canonMid mid.length).take j.val) := by
      refine List.Pairwise.sublist ?_ hst_cm; conv_rhs => rw [hsp_cm]
      apply List.Sublist.cons_cons; rw [List.append_assoc]
      apply List.Sublist.append_left; exact List.Sublist.cons_cons _ (List.nil_sublist _)
    have hl_dr : IsStrictChain ((canonMid mid.length).get j) (Fin.last (mid.length + 1))
        ((canonMid mid.length).drop (j.val + 1)) := by
      refine List.Pairwise.sublist ?_ hst_cm; conv_rhs => rw [hsp_cm]
      rw [List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
    obtain ⟨himg_er, hH_er⟩ := hsub_horn _ _ _ hl_er
    obtain ⟨himg_tk, hH_tk⟩ := hsub_horn _ _ _ hl_tk
    obtain ⟨himg_dr, hH_dr⟩ := hsub_horn _ _ _ hl_dr
    have hag_er := hhornF_agree α hH _ _ _ hl_er himg_er hH_er
    have hag_tk := hhornF_agree α hH _ _ _ hl_tk himg_tk hH_tk
    have hag_dr := hhornF_agree α hH _ _ _ hl_dr himg_dr hH_dr
    have hXmj : sα.X ((canonMid mid.length).get j) = Xv (mid.get ⟨j.val, hj_lt⟩) :=
      (hX_eval α hH _).trans (by rw [hcm_get])
    have hterm_er : castHom hXa hXb
        (sα.f 0 (Fin.last (mid.length + 1)) ((canonMid mid.length).eraseIdx j.val)) =
        σ_raw.f a b (mid.eraseIdx j.val) := by
      have hcast_er : ∀ (a' b' : Fin (m + 3)) (l' : List (Fin (m + 3)))
          (ha' : a' = a) (hb' : b' = b) (hl' : l' = mid.eraseIdx j.val)
          (hst' : IsStrictChain a' b' l') (hH' : inHorn (chainHom a' b' l' hst')),
          castHom (congrArg Xv ha') (congrArg Xv hb') (hornF a' b' l' hst' hH') =
            σ_raw.f a b (mid.eraseIdx j.val) := by
        rintro _ _ _ rfl rfl rfl hst' hH'
        rw [castHom_rfl, hσ_horn _ _ _ hst' hH']
      rw [← hcast_er _ _ _ h0 h1 hcm_er himg_er hH_er, hag_er, castHom_trans]
    have hterm_comp : castHom hXa hXb
        ((sα.f ((canonMid mid.length).get j) (Fin.last (mid.length + 1))
            ((canonMid mid.length).drop (j.val + 1))).comp
          (sα.f 0 ((canonMid mid.length).get j) ((canonMid mid.length).take j.val))) =
        (σ_raw.f (mid.get ⟨j.val, hj_lt⟩) b (mid.drop (j.val + 1))).comp
          (σ_raw.f a (mid.get ⟨j.val, hj_lt⟩) (mid.take j.val)) := by
      rw [← castHom_comp hXa hXmj hXb]
      have h1tk : ∀ (a' c' : Fin (m + 3)) (l' : List (Fin (m + 3)))
          (ha' : a' = a) (hc' : c' = mid.get ⟨j.val, hj_lt⟩) (hl' : l' = mid.take j.val)
          (hst' : IsStrictChain a' c' l') (hH' : inHorn (chainHom a' c' l' hst')),
          castHom (congrArg Xv ha') (congrArg Xv hc') (hornF a' c' l' hst' hH') =
            σ_raw.f a (mid.get ⟨j.val, hj_lt⟩) (mid.take j.val) := by
        rintro _ _ _ rfl rfl rfl hst' hH'; rw [castHom_rfl, hσ_horn _ _ _ hst' hH']
      have h1dr : ∀ (c' b' : Fin (m + 3)) (l' : List (Fin (m + 3)))
          (hc' : c' = mid.get ⟨j.val, hj_lt⟩) (hb' : b' = b) (hl' : l' = mid.drop (j.val + 1))
          (hst' : IsStrictChain c' b' l') (hH' : inHorn (chainHom c' b' l' hst')),
          castHom (congrArg Xv hc') (congrArg Xv hb') (hornF c' b' l' hst' hH') =
            σ_raw.f (mid.get ⟨j.val, hj_lt⟩) b (mid.drop (j.val + 1)) := by
        rintro _ _ _ rfl rfl rfl hst' hH'; rw [castHom_rfl, hσ_horn _ _ _ hst' hH']
      rw [← h1tk _ _ _ h0 hcm_get hcm_tk himg_tk hH_tk,
        ← h1dr _ _ _ hcm_get h1 hcm_dr himg_dr hH_dr, hag_tk, hag_dr, castHom_trans,
        castHom_trans]
    rw [hterm_er, hterm_comp]
  have hdg_miss : dHom (Xv 0) (Xv (Fin.last (m + 2))) missMid.length
      (σ_raw.f 0 (Fin.last (m + 2)) missMid) =
      dgBoundary σ_raw 0 (Fin.last (m + 2)) missMid := by
    have hmlen : missMid.length = fullMid.length - 1 := by
      rw [List.length_eraseIdx_of_lt i₀'.isLt]
    have hsub_all : ∀ (u v : Fin (m + 3)) (l : List (Fin (m + 3))),
        (u :: (l ++ [v])).Sublist (0 :: (fullMid ++ [Fin.last (m + 2)])) →
        l.length < fullMid.length →
        ¬ (u = 0 ∧ v = Fin.last (m + 2) ∧ l = fullMid.eraseIdx i₀'.val) →
        dHom (σ_raw.X u) (σ_raw.X v) l.length (σ_raw.f u v l) = dgBoundary σ_raw u v l := by
      intro u v l hsub hlt hne
      have hst : IsStrictChain u v l := (canonMid_strict (m + 1)).sublist hsub
      rcases hclassify u v l hst with hH | ⟨rfl, rfl, rfl⟩ | hmiss
      · exact hdg_horn u v l hst hH
      · exact absurd hlt (by simp [fullMid, canonMid_length])
      · exact absurd hmiss hne
    have hex := dHom_dgBoundary_except σ_raw 0 (Fin.last (m + 2)) fullMid
      (canonMid_strict (m + 1)) i₀' hsub_all
    rw [hbdry_full, dHom_zero] at hex
    have hex' := congrArg (fun g => ((-1 : ℤ) ^ (fullMid.length - i₀'.val)) • g) hex
    have hsq : ((-1 : ℤ) ^ (fullMid.length - i₀'.val)) * ((-1 : ℤ) ^ (fullMid.length -
      i₀'.val)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [smul_zero, smul_smul, hsq, one_smul] at hex'
    rw [hmlen]
    exact sub_eq_zero.mp hex'.symm
  let σ : DGNerveSimplex k (m + 2) :=
    { toDGNerveRaw := σ_raw
      f_zero_of_not_strict := fun a b mid h => by simp [σ_raw, h]
      f_shifts := fun a b mid h => by
        rcases hclassify a b mid h with hH | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [hσ_horn a b mid h hH]
          apply castHom_shifts
          have hs := (evalH (chainHom a b mid h) hH).f_shifts
            0 (Fin.last (mid.length + 1)) (canonMid mid.length) (canonMid_strict mid.length)
          simpa [canonMid_length] using hs
        · rw [hσ_full]; exact shiftsDegree_zero _
        · rw [hσ_miss]
          have hmlen : missMid.length = m := by
            rw [List.length_eraseIdx_of_lt (by rw [hfull_len]; exact i₀.isLt), hfull_len]; omega
          rw [hmlen]; exact hfMiss_shifts
      dg_eq := fun a b mid h => by
        rcases hclassify a b mid h with hH | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact hdg_horn a b mid h hH
        · rw [hσ_full, dHom_zero]; exact hbdry_full.symm
        · exact hdg_miss }
  refine ⟨SSet.yonedaEquiv.symm ((e (m + 2)).symm σ), ?_⟩
  apply SSet.horn.hom_ext
  intro j hj
  apply (e (m + 1)).injective
  apply dgNerveSimplex_ext
  have hface_ι : (SSet.horn.{u + 1} (m + 2) i).ι.app (op ⦋m + 1⦌) (SSet.horn.face i j hj) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) := by
    have h1 := congrArg SSet.yonedaEquiv (SSet.horn.ι_ι i j hj)
    have h2 : SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ (SSet.horn.{u + 1} (m + 2) i).ι) =
        (SSet.horn.{u + 1} (m + 2) i).ι.app (op ⦋m + 1⦌) (SSet.horn.face i j hj) := by
      rw [← SSet.horn.yonedaEquiv_ι (i := i) (j := j) (hij := hj)]
      have := SSet.yonedaEquiv_symm_comp (SSet.horn.face i j hj) (SSet.horn.{u + 1} (m + 2) i).ι
      rw [← SSet.horn.ι] at this
      exact (congrArg SSet.yonedaEquiv this).trans (Equiv.apply_symm_apply _ _)
    rw [← h2, h1]; rfl
  have hrhs_app :
      ((SSet.horn.{u + 1} (m + 2) i).ι ≫ SSet.yonedaEquiv.symm ((e (m + 2)).symm σ)).app
        (op ⦋m + 1⦌) (SSet.horn.face i j hj) =
      N.map (SimplexCategory.δ j).op ((e (m + 2)).symm σ) := by
    change (SSet.yonedaEquiv.symm ((e (m + 2)).symm σ)).app (op ⦋m + 1⦌)
      ((SSet.horn.{u + 1} (m + 2) i).ι.app (op ⦋m + 1⦌) (SSet.horn.face i j hj)) = _
    rw [hface_ι]; rfl
  rw [hrhs_app, he (SimplexCategory.δ j), Equiv.apply_symm_apply]
  have hδH : inHorn (SimplexCategory.δ j) := by
    change _ ∈ (SSet.horn.{u + 1} (m + 2) i).obj (op ⦋m + 1⦌)
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨t, ht⟩
    exact Fin.succAbove_ne j t ht
  have hface_eq : SSet.horn.face i j hj =
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), hδH⟩ :=
    Subtype.ext hface_ι
  rw [hface_eq]
  change (evalH (SimplexCategory.δ j) hδH).toDGNerveRaw =
    dgNervePullbackRaw (SimplexCategory.δ j) σ_raw
  refine dgNerveRaw_ext (fun p => hX_eval (SimplexCategory.δ j) hδH p) ?_
  intro u v l
  dsimp only [dgNervePullbackRaw]
  by_cases hl : IsStrictChain u v l
  · have hδ_mono : StrictMono (SimplexCategory.δ j).toOrderHom := Fin.strictMono_succAbove j
    have himg : IsStrictChain ((SimplexCategory.δ j).toOrderHom u)
        ((SimplexCategory.δ j).toOrderHom v) (l.map (SimplexCategory.δ j).toOrderHom) := by
      have hmap_eq : (SimplexCategory.δ j).toOrderHom u ::
          (l.map (SimplexCategory.δ j).toOrderHom ++ [(SimplexCategory.δ j).toOrderHom v]) =
          (u :: (l ++ [v])).map (SimplexCategory.δ j).toOrderHom := by simp
      rw [IsStrictChain, hmap_eq, List.pairwise_map]
      exact hl.imp fun {x y} hxy => hδ_mono hxy
    have hH_img : inHorn (chainHom ((SimplexCategory.δ j).toOrderHom u)
        ((SimplexCategory.δ j).toOrderHom v) (l.map (SimplexCategory.δ j).toOrderHom) himg) := by
      change _ ∈ (SSet.horn.{u + 1} (m + 2) i).obj _
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨j, hj, fun hjmem => ?_⟩
      obtain ⟨t, ht⟩ := range_chainHom_map_subset (SimplexCategory.δ j) u v l hl himg hjmem
      exact Fin.succAbove_ne j t ht
    rw [if_pos hl, if_pos himg, hσ_horn _ _ _ himg hH_img]
    exact (hhornF_agree (SimplexCategory.δ j) hδH u v l hl himg hH_img).symm
  · rw [if_neg hl, (evalH (SimplexCategory.δ j) hδH).f_zero_of_not_strict u v l hl]
    have h0 : ∀ {A B A' B' : ChainComplex k} (hA : A = A') (hB : B = B'),
        castHom hA hB (0 : Total A.C →ₗ[k] Total B.C) = 0 := by rintro _ _ _ _ rfl rfl; rfl
    exact h0 _ _

end Quasicategory

def invCount {n : ℕ} (a c b : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    a p.1 < c p.1 ∧ c p.2 < b p.2 ∧ p.2 < p.1).card

def sgnCube {n : ℕ} (a c b : Fin n → Fin 2) : ℤ :=
  -((-1 : ℤ) ^ (l1Dist c b + invCount a c b))

abbrev ChainVec (n : ℕ) := List (Fin n → Fin 2) →₀ ℤ

def ValidVec {n : ℕ} (ε ε' : Fin n → Fin 2) (v : ChainVec n) : Prop :=
  ∀ mid ∈ v.support, IsStrictChain ε ε' mid

def HomogLen {n : ℕ} (r : ℕ) (v : ChainVec n) : Prop :=
  ∀ mid ∈ v.support, mid.length = r

lemma fin2_lt_iff {x y : Fin 2} : x < y ↔ x = 0 ∧ y = 1 := by
  fin_cases x <;> fin_cases y <;> decide

lemma l1Dist_self {n : ℕ} (ε : Fin n → Fin 2) : l1Dist ε ε = 0 := by
  simp [l1Dist]

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma l1Dist_add {n : ℕ} {a c b : Fin n → Fin 2} (hac : a ≤ c) (hcb : c ≤ b) :
    l1Dist a c + l1Dist c b = l1Dist a b := by
  unfold l1Dist
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hac i; have h2 := hcb i
    rcases fin2_eq_zero_or_one (a i) with ha | ha <;>
      rcases fin2_eq_zero_or_one (c i) with hc | hc <;>
      rcases fin2_eq_zero_or_one (b i) with hb | hb <;>
      simp_all
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    have h1' := fin2_lt_iff.mp h1
    have h2' := fin2_lt_iff.mp h2
    rw [h1'.2] at h2'
    exact absurd h2'.1 (by decide)

lemma l1Dist_pos_of_lt {n : ℕ} {a b : Fin n → Fin 2} (h : a < b) : 0 < l1Dist a b := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have hex : ∃ i, a i < b i := by
    by_contra hall; push Not at hall
    apply hne; funext i; exact le_antisymm (hle i) (hall i)
  obtain ⟨i, hi⟩ := hex
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

lemma strictChain_len_le_l1Dist {n : ℕ} :
    ∀ (mid : List (Fin n → Fin 2)) (a b : Fin n → Fin 2),
      IsStrictChain a b mid → mid.length + 1 ≤ l1Dist a b
  | [], a, b, h => by
    have hab : a < b := by simpa [IsStrictChain] using h
    have := l1Dist_pos_of_lt hab
    simp; omega
  | c :: rest, a, b, h => by
    have hac : a < c := (List.pairwise_cons.mp h).1 c (by simp)
    have hrest : IsStrictChain c b rest := (List.pairwise_cons.mp h).2
    have h1 : 1 ≤ l1Dist a c := l1Dist_pos_of_lt hac
    have h2 : rest.length + 1 ≤ l1Dist c b := strictChain_len_le_l1Dist rest c b hrest
    have hcb : c ≤ b := by
      have : c < b := (List.pairwise_cons.mp hrest).1 b (by simp)
      exact le_of_lt this
    have hadd := l1Dist_add (le_of_lt hac) hcb
    simp only [List.length_cons]
    omega

lemma invCount_cocycle {n : ℕ} {a c d b : Fin n → Fin 2}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    invCount a c b + invCount c d b = invCount a d b + invCount a c d := by
  have hright : invCount a c b = invCount a c d +
      (Finset.univ.filter fun p : Fin n × Fin n =>
        a p.1 < c p.1 ∧ d p.2 < b p.2 ∧ p.2 < p.1).card := by
    unfold invCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hc := hcd j; have hd := hdb j
      rcases fin2_eq_zero_or_one (c j) with h_c | h_c <;>
        rcases fin2_eq_zero_or_one (d j) with h_d | h_d <;>
        rcases fin2_eq_zero_or_one (b j) with h_b | h_b <;> simp_all
    · rw [Finset.disjoint_filter]
      intro ⟨i, j⟩ _ h1 h2
      have h1' := fin2_lt_iff.mp h1.2.1
      have h2' := fin2_lt_iff.mp h2.2.1
      rw [h1'.2] at h2'; exact absurd h2'.1 (by decide)
  have hleft : invCount a d b =
      (Finset.univ.filter fun p : Fin n × Fin n => a p.1 < c p.1 ∧ d p.2 < b p.2 ∧ p.2 < p.1).card +
      invCount c d b := by
    unfold invCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have ha := hac i; have hc := hcd i
      rcases fin2_eq_zero_or_one (a i) with h_a | h_a <;>
        rcases fin2_eq_zero_or_one (c i) with h_c | h_c <;>
        rcases fin2_eq_zero_or_one (d i) with h_d | h_d <;> simp_all
    · rw [Finset.disjoint_filter]
      intro ⟨i, j⟩ _ h1 h2
      have h1' := fin2_lt_iff.mp h1.1
      have h2' := fin2_lt_iff.mp h2.1
      rw [h1'.2] at h2'; exact absurd h2'.1 (by decide)
  omega

lemma sgnCube_cocycle {n : ℕ} {a c d b : Fin n → Fin 2}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hdb_pos : 1 ≤ l1Dist d b) :
    sgnCube a c b * sgnCube c d b +
      ((-1 : ℤ) ^ (l1Dist d b - 1)) * sgnCube a d b * sgnCube a c d = 0 := by
  unfold sgnCube
  have hinv := invCount_cocycle hac hcd hdb
  have hl1 := l1Dist_add hcd hdb
  simp only [neg_mul, mul_neg, neg_neg]
  rw [← pow_add, mul_assoc, ← pow_add, ← pow_add]
  have hmod : (l1Dist c b + invCount a c b + (l1Dist d b + invCount c d b)) % 2 =
      (l1Dist d b - 1 + (l1Dist d b + invCount a d b + (l1Dist c d + invCount a c d)) + 1) % 2 := by
    omega
  have hneg : (-1 : ℤ) ^ (l1Dist d b - 1 + (l1Dist d b + invCount a d b + (l1Dist c d +
    invCount a c d))) =
      -((-1 : ℤ) ^ (l1Dist c b + invCount a c b + (l1Dist d b + invCount c d b))) := by
    set e1 := l1Dist c b + invCount a c b + (l1Dist d b + invCount c d b)
    set e2 := l1Dist d b - 1 + (l1Dist d b + invCount a d b + (l1Dist c d + invCount a c d))
    have hodd : e1 % 2 ≠ e2 % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one e1 with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one e2 with h2 | h2
    · omega
    · rw [(Nat.even_iff.mpr h1).neg_one_pow, (Nat.odd_iff.mpr h2).neg_one_pow]
    · rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.even_iff.mpr h2).neg_one_pow]; simp
    · omega
  rw [hneg]; ring

lemma sgnCube_sq {n : ℕ} (a c b : Fin n → Fin 2) : sgnCube a c b * sgnCube a c b = 1 := by
  unfold sgnCube
  rw [neg_mul_neg, ← pow_add]
  exact (Even.add_self _).neg_one_pow

def stepL {n : ℕ} (ε : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) (k : ℕ) : Fin n → Fin 2 :=
  if k = 0 then ε else mid.getD (k - 1) ε

def stepR {n : ℕ} (ε' : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) (k : ℕ) : Fin n → Fin 2 :=
  mid.getD k ε'

lemma stepL_eq_getElem {n : ℕ} (ε ε' : Fin n → Fin 2) (mid : List (Fin n → Fin 2))
    (k : ℕ) (hk : k ≤ mid.length) :
    stepL ε mid k = (ε :: (mid ++ [ε']))[k]'(by simp; omega) := by
  unfold stepL
  cases k with
  | zero => simp
  | succ k0 =>
    simp only [Nat.succ_ne_zero, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [List.getElem_append_left (by omega : k0 < mid.length)]

lemma stepR_eq_getElem {n : ℕ} (ε ε' : Fin n → Fin 2) (mid : List (Fin n → Fin 2))
    (k : ℕ) (hk : k ≤ mid.length) :
    stepR ε' mid k = (ε :: (mid ++ [ε']))[k + 1]'(by simp; omega) := by
  unfold stepR
  by_cases hlt : k < mid.length
  · rw [List.getD_eq_getElem _ _ hlt]
    simp [List.getElem_append_left hlt]
  · have hkeq : k = mid.length := by omega
    subst hkeq
    rw [List.getD_eq_default _ _ le_rfl]
    simp [List.getElem_append_right le_rfl]

noncomputable def dSingle {n : ℕ} (ε ε' : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) :
    ChainVec n :=
  ∑ k : Fin (mid.length + 1),
    let a := stepL ε mid k.val
    let b := stepR ε' mid k.val
    let leftDeg := l1Dist b ε' - (mid.length - k.val)
    ∑ c ∈ Finset.Ioo a b,
      Finsupp.single (mid.take k.val ++ c :: mid.drop k.val)
        (((-1 : ℤ) ^ leftDeg) * sgnCube a c b)

noncomputable def dVec {n : ℕ} (ε ε' : Fin n → Fin 2) : ChainVec n →ₗ[ℤ] ChainVec n :=
  Finsupp.lsum ℤ fun mid => LinearMap.smulRight LinearMap.id (dSingle ε ε' mid)

lemma dVec_single {n : ℕ} (ε ε' : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) (z : ℤ) :
    dVec ε ε' (Finsupp.single mid z) = z • dSingle ε ε' mid := by
  simp [dVec]

noncomputable def compVec {n : ℕ} (δ : Fin n → Fin 2) :
    ChainVec n →ₗ[ℤ] ChainVec n →ₗ[ℤ] ChainVec n :=
  Finsupp.lsum ℤ fun mid₂ =>
    LinearMap.smulRight LinearMap.id
      (Finsupp.lsum ℤ fun mid₁ =>
        LinearMap.smulRight LinearMap.id (Finsupp.single (mid₁ ++ δ :: mid₂) (1 : ℤ)))

lemma compVec_single {n : ℕ} (δ : Fin n → Fin 2) (mid₂ mid₁ : List (Fin n → Fin 2)) (z₂ z₁ : ℤ) :
    compVec δ (Finsupp.single mid₂ z₂) (Finsupp.single mid₁ z₁) =
      Finsupp.single (mid₁ ++ δ :: mid₂) (z₂ * z₁) := by
  simp [compVec, Finsupp.smul_single]

noncomputable def augVec {n : ℕ} : ChainVec n →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => LinearMap.id

lemma augVec_single {n : ℕ} (mid : List (Fin n → Fin 2)) (z : ℤ) :
    augVec (Finsupp.single mid z) = z := by
  simp [augVec]

lemma augVec_compVec {n : ℕ} (δ : Fin n → Fin 2) (v₂ v₁ : ChainVec n) :
    augVec (compVec δ v₂ v₁) = augVec v₂ * augVec v₁ := by
  induction v₂ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_mul]
  | single mid₂ z₂ =>
    induction v₁ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, mul_add]
    | single mid₁ z₁ => rw [compVec_single, augVec_single, augVec_single, augVec_single]

lemma isStrictChain_insert {n : ℕ} {ε ε' : Fin n → Fin 2} {mid : List (Fin n → Fin 2)}
    (h : IsStrictChain ε ε' mid) (k : Fin (mid.length + 1)) {c : Fin n → Fin 2}
    (hc : c ∈ Finset.Ioo (stepL ε mid k.val) (stepR ε' mid k.val)) :
    IsStrictChain ε ε' (mid.take k.val ++ c :: mid.drop k.val) := by
  rw [Finset.mem_Ioo] at hc
  have hL : stepL ε mid k.val = (ε :: (mid ++ [ε']))[k.val]'(by simp) :=
    stepL_eq_getElem ε ε' mid k.val (Nat.le_of_lt_succ k.isLt)
  have hR : stepR ε' mid k.val = (ε :: (mid ++ [ε']))[k.val + 1]'(by simp; omega) :=
    stepR_eq_getElem ε ε' mid k.val (Nat.le_of_lt_succ k.isLt)
  rw [hL, hR] at hc
  set v := ε :: (mid ++ [ε'])
  have hvlen : v.length = mid.length + 2 := by simp [v]
  have hv_pw : v.Pairwise (· < ·) := h
  have hveq : ε :: ((mid.take k.val ++ c :: mid.drop k.val) ++ [ε']) =
      v.take (k.val + 1) ++ c :: v.drop (k.val + 1) := by
    simp only [v, List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.append_assoc]
    congr 1
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ k.isLt),
      List.drop_append_of_le_length (Nat.le_of_lt_succ k.isLt)]
  change (ε :: ((mid.take k.val ++ c :: mid.drop k.val) ++ [ε'])).Pairwise (· < ·)
  rw [hveq, List.pairwise_append]
  refine ⟨h.sublist (List.take_sublist _ v), ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, h.sublist (List.drop_sublist _ v)⟩
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop]
    have hj' : k.val + 1 + j < v.length := by rw [List.length_drop] at hj; omega
    have hle : v[k.val + 1]'(by omega) ≤ v[k.val + 1 + j]'hj' := by
      by_cases hj0 : j = 0
      · subst hj0; exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hv_pw (k.val + 1) (k.val + 1 + j)
          (by omega) hj' (by omega))
    exact lt_of_lt_of_le hc.2 hle
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_take]
    have hi' : i < k.val + 1 := by rw [List.length_take] at hi; omega
    have hle_x : v[i]'(by omega) ≤ v[k.val]'(by omega) := by
      by_cases hik : i = k.val
      · subst hik; exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hv_pw i k.val (by omega) (by omega) (by omega))
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact lt_of_le_of_lt hle_x hc.1
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'
      rw [List.getElem_drop]
      have hj' : k.val + 1 + j < v.length := by rw [List.length_drop] at hj; omega
      have hle_y : v[k.val + 1]'(by omega) ≤ v[k.val + 1 + j]'hj' := by
        by_cases hj0 : j = 0
        · subst hj0; exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hv_pw (k.val + 1) (k.val + 1 + j)
            (by omega) hj' (by omega))
      exact lt_of_le_of_lt hle_x (lt_trans hc.1 (lt_of_lt_of_le hc.2 hle_y))

lemma validVec_dSingle {n : ℕ} {ε ε' : Fin n → Fin 2} {mid : List (Fin n → Fin 2)}
    (h : IsStrictChain ε ε' mid) :
    ValidVec ε ε' (dSingle ε ε' mid) := by
  intro m hm
  unfold dSingle at hm
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm)
  obtain ⟨c, hc, hcm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hk)
  have heq : m = mid.take k.val ++ c :: mid.drop k.val :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hcm)
  rw [heq]
  exact isStrictChain_insert h k hc

lemma homogLen_dSingle {n : ℕ} (ε ε' : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) :
    HomogLen (mid.length + 1) (dSingle ε ε' mid) := by
  intro m hm
  unfold dSingle at hm
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm)
  obtain ⟨c, _, hcm⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hk)
  have heq : m = mid.take k.val ++ c :: mid.drop k.val :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hcm)
  rw [heq, List.length_append, List.length_cons, List.length_take_of_le (Nat.le_of_lt_succ k.isLt),
    List.length_drop]
  omega

lemma dSingle_eq_zero_of_max {n : ℕ} {ε ε' : Fin n → Fin 2} {mid : List (Fin n → Fin 2)}
    (h : IsStrictChain ε ε' mid) (hmax : mid.length + 1 = l1Dist ε ε') :
    dSingle ε ε' mid = 0 := by
  unfold dSingle
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro c hc
  exfalso
  have hins := isStrictChain_insert h k hc
  have hlen := strictChain_len_le_l1Dist _ ε ε' hins
  rw [List.length_append, List.length_cons, List.length_take_of_le (Nat.le_of_lt_succ k.isLt),
    List.length_drop] at hlen
  omega

lemma augVec_dSingle_of_deg_one {n : ℕ} {ε ε' : Fin n → Fin 2} {mid : List (Fin n → Fin 2)}
    (h : IsStrictChain ε ε' mid) (hdeg : mid.length + 2 = l1Dist ε ε') :
    augVec (dSingle ε ε' mid) = 0 := by
  unfold dSingle
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_sum]
  set a := stepL ε mid k.val
  set b := stepR ε' mid k.val
  have hL : a = (ε :: (mid ++ [ε']))[k.val]'(by simp) :=
    stepL_eq_getElem ε ε' mid k.val (Nat.le_of_lt_succ k.isLt)
  have hR : b = (ε :: (mid ++ [ε']))[k.val + 1]'(by simp; omega) :=
    stepR_eq_getElem ε ε' mid k.val (Nat.le_of_lt_succ k.isLt)
  have hab : a < b := by
    rw [hL, hR]
    exact List.pairwise_iff_getElem.mp h k.val (k.val + 1) (by simp) (by simp; omega)
      (Nat.lt_succ_self _)
  by_cases h1 : l1Dist a b ≤ 1
  · apply Finset.sum_eq_zero; intro c hc
    exfalso; rw [Finset.mem_Ioo] at hc
    have := l1Dist_pos_of_lt hc.1
    have := l1Dist_pos_of_lt hc.2
    have := l1Dist_add (le_of_lt hc.1) (le_of_lt hc.2)
    omega
  · have h2 : l1Dist a b = 2 := by
      have hεa : ε ≤ a := by
        rw [hL]
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · exact le_of_lt (List.pairwise_iff_getElem.mp h 0 k.val (by simp) (by simp) (by omega))
      have hbε' : b ≤ ε' := by
        rw [hR]
        by_cases hkm : k.val = mid.length
        · simp [hkm, List.getElem_append_right le_rfl]
        · have := List.pairwise_iff_getElem.mp h (k.val + 1) (mid.length + 1)
            (by simp; omega) (by simp) (by omega)
          simpa [List.getElem_append_right le_rfl] using le_of_lt this
      have htk_le : k.val ≤ l1Dist ε a := by
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · have htk : IsStrictChain ε a (mid.take (k.val - 1)) := by
            have hsub : (ε :: (mid.take (k.val - 1) ++ [a])).Sublist (ε :: (mid ++ [ε'])) := by
              rw [hL]
              have hk' : k.val - 1 < mid.length := by omega
              have hsplit : mid =
                mid.take (k.val - 1) ++ mid[k.val - 1]'hk' :: mid.drop (k.val - 1 + 1) := by
                rw [List.cons_getElem_drop_succ, List.take_append_drop]
              have hget : (ε :: (mid ++ [ε']))[k.val]'(by simp) = mid[k.val - 1]'hk' := by
                obtain ⟨k0, hk0'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
                simp [hk0', List.getElem_append_left (by omega : k0 < mid.length)]
              rw [hget]
              conv_rhs => rw [hsplit]
              apply List.Sublist.cons_cons
              rw [List.append_assoc]
              apply List.Sublist.append_left
              exact List.Sublist.cons_cons _ (List.nil_sublist _)
            exact h.sublist hsub
          have := strictChain_len_le_l1Dist _ ε a htk
          rw [List.length_take_of_le (by omega)] at this; omega
      have hdr_le : mid.length - k.val ≤ l1Dist b ε' := by
        by_cases hkm : k.val = mid.length
        · simp [hkm]
        · have hdr : IsStrictChain b ε' (mid.drop (k.val + 1)) := by
            have hsub : (b :: (mid.drop (k.val + 1) ++ [ε'])).Sublist (ε :: (mid ++ [ε'])) := by
              rw [hR]
              have hk' : k.val < mid.length := by omega
              have hsplit : mid = mid.take k.val ++ mid[k.val]'hk' :: mid.drop (k.val + 1) := by
                rw [List.cons_getElem_drop_succ, List.take_append_drop]
              have hget : (ε :: (mid ++ [ε']))[k.val + 1]'(by simp; omega) = mid[k.val]'hk' := by
                simp [List.getElem_append_left hk']
              rw [hget]
              conv_rhs => rw [hsplit]
              rw [List.append_assoc]
              apply List.Sublist.cons
              exact List.sublist_append_right _ _
            exact h.sublist hsub
          have := strictChain_len_le_l1Dist _ b ε' hdr
          rw [List.length_drop] at this; omega
      have htot1 := l1Dist_add hεa (le_of_lt hab)
      have htot2 := l1Dist_add (le_trans hεa (le_of_lt hab)) hbε'
      omega
    have hcard : (Finset.univ.filter fun i : Fin n => a i < b i).card = 2 := h2
    obtain ⟨i, j, hij_ne, hset⟩ := Finset.card_eq_two.mp hcard
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm (by rw [Finset.pair_comm]; exact hset)
        (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
    have hi_mem : i ∈ Finset.univ.filter (fun t : Fin n => a t < b t) := by rw [hset]; simp
    have hj_mem : j ∈ Finset.univ.filter (fun t : Fin n => a t < b t) := by rw [hset]; simp
    have hai : a i = 0 ∧ b i = 1 := fin2_lt_iff.mp (Finset.mem_filter.mp hi_mem).2
    have haj : a j = 0 ∧ b j = 1 := fin2_lt_iff.mp (Finset.mem_filter.mp hj_mem).2
    have hother : ∀ t : Fin n, t ≠ i → t ≠ j → a t = b t := by
      intro t hti htj
      have hnot : ¬ (a t < b t) := by
        intro hlt
        have hmem : t ∈ ({i, j} : Finset (Fin n)) :=
          hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        simp [hti, htj] at hmem
      exact le_antisymm (le_of_lt hab t) (not_lt.mp hnot)
    set c1 : Fin n → Fin 2 := Function.update a i 1
    set c2 : Fin n → Fin 2 := Function.update a j 1
    have hc12 : c1 ≠ c2 := by
      intro heq
      have := congrFun heq i
      simp [c1, c2, hij_ne, hai.1] at this
    have hIoo : Finset.Ioo a b = {c1, c2} := by
      ext c; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hac, hcb⟩
        have hci : c i = 0 ∨ c i = 1 := fin2_eq_zero_or_one (c i)
        have hcj : c j = 0 ∨ c j = 1 := fin2_eq_zero_or_one (c j)
        have hco : ∀ t, t ≠ i → t ≠ j → c t = a t := fun t h1 h2 =>
          le_antisymm (by rw [hother t h1 h2]; exact le_of_lt hcb t) (le_of_lt hac t)
        rcases hci with hci | hci <;> rcases hcj with hcj | hcj
        · exfalso; apply ne_of_lt hac; funext t
          by_cases ht1 : t = i
          · subst ht1; exact hai.1.trans hci.symm
          · by_cases ht2 : t = j
            · subst ht2; exact haj.1.trans hcj.symm
            · exact (hco t ht1 ht2).symm
        · right; funext t
          by_cases ht2 : t = j
          · subst ht2; simp [c2, hcj]
          · by_cases ht1 : t = i
            · subst ht1; simp [c2, hij_ne, hai.1, hci]
            · simp [c2, ht2, hco t ht1 ht2]
        · left; funext t
          by_cases ht1 : t = i
          · subst ht1; simp [c1, hci]
          · by_cases ht2 : t = j
            · subst ht2; simp [c1, ht1, haj.1, hcj]
            · simp [c1, ht1, hco t ht1 ht2]
        · exfalso; apply ne_of_lt hcb; funext t
          by_cases ht1 : t = i
          · subst ht1; exact hci.trans hai.2.symm
          · by_cases ht2 : t = j
            · subst ht2; exact hcj.trans haj.2.symm
            · exact (hco t ht1 ht2).trans (hother t ht1 ht2)
      · rintro (rfl | rfl)
        · refine ⟨lt_iff_le_and_ne.mpr ⟨fun t => ?_, fun heq => ?_⟩,
              lt_iff_le_and_ne.mpr ⟨fun t => ?_, fun heq => ?_⟩⟩
          · by_cases ht : t = i <;> simp [c1, ht, hai.1]
          · have := congrFun heq i; simp [c1, hai.1] at this
          · by_cases ht : t = i
            · subst ht; simp [c1, hai.2]
            · simp [c1, ht, le_of_lt hab t]
          · have := congrFun heq j; simp [c1, hij_ne.symm, haj.1, haj.2] at this
        · refine ⟨lt_iff_le_and_ne.mpr ⟨fun t => ?_, fun heq => ?_⟩,
              lt_iff_le_and_ne.mpr ⟨fun t => ?_, fun heq => ?_⟩⟩
          · by_cases ht : t = j <;> simp [c2, ht, haj.1]
          · have := congrFun heq j; simp [c2, haj.1] at this
          · by_cases ht : t = j
            · subst ht; simp [c2, haj.2]
            · simp [c2, ht, le_of_lt hab t]
          · have := congrFun heq i; simp [c2, hij_ne, hai.1, hai.2] at this
    rw [hIoo, Finset.sum_pair hc12, augVec_single, augVec_single]
    have hl1_c1 : l1Dist c1 b = 1 := by
      have : Finset.univ.filter (fun t : Fin n => c1 t < b t) = {j} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hlt
          by_cases ht1 : t = i
          · subst ht1; simp [c1, hai.2] at hlt
          · by_cases ht2 : t = j
            · exact ht2
            · simp [c1, ht1, hother t ht1 ht2] at hlt
        · rintro rfl; simp [c1, hij_ne.symm, haj.1, haj.2]
      simp [l1Dist, this]
    have hl1_c2 : l1Dist c2 b = 1 := by
      have : Finset.univ.filter (fun t : Fin n => c2 t < b t) = {i} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hlt
          by_cases ht2 : t = j
          · subst ht2; simp [c2, haj.2] at hlt
          · by_cases ht1 : t = i
            · exact ht1
            · simp [c2, ht2, hother t ht1 ht2] at hlt
        · rintro rfl; simp [c2, hij_ne, hai.1, hai.2]
      simp [l1Dist, this]
    have hinv_c1 : invCount a c1 b = 0 := by
      unfold invCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨p1, p2⟩ _; rintro ⟨h1, h2, hlt⟩
      have hp1 : p1 = i := by
        by_contra hne; simp [c1, hne] at h1
      have hp2 : p2 = j := by
        by_contra hne
        by_cases hpi : p2 = i
        · subst hpi; simp [c1, hai.2] at h2
        · simp [c1, hpi, hother p2 hpi hne] at h2
      subst hp1; subst hp2; exact not_lt_of_gt hij hlt
    have hinv_c2 : invCount a c2 b = 1 := by
      unfold invCount
      have : Finset.univ.filter (fun p : Fin n × Fin n =>
        a p.1 < c2 p.1 ∧ c2 p.2 < b p.2 ∧ p.2 < p.1) =
          {(j, i)} := by
        ext ⟨p1, p2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, _⟩
          have hp1 : p1 = j := by by_contra hne; simp [c2, hne] at h1
          have hp2 : p2 = i := by
            by_contra hne
            by_cases hpj : p2 = j
            · subst hpj; simp [c2, haj.2] at h2
            · simp [c2, hpj, hother p2 hne hpj] at h2
          exact ⟨hp1, hp2⟩
        · rintro ⟨rfl, rfl⟩
          simp [c2, hij_ne, hai.1, hai.2, haj.1, hij]
      rw [this, Finset.card_singleton]
    simp [sgnCube, hl1_c1, hl1_c2, hinv_c1, hinv_c2]

lemma validVec_zero {n : ℕ} (ε ε' : Fin n → Fin 2) : ValidVec ε ε' (0 : ChainVec n) := by
  intro m hm; simp at hm

lemma validVec_single {n : ℕ} {ε ε' : Fin n → Fin 2} {mid : List (Fin n → Fin 2)}
    (h : IsStrictChain ε ε' mid) (z : ℤ) : ValidVec ε ε' (Finsupp.single mid z) := by
  intro m hm
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hm)]
  exact h

lemma validVec_add {n : ℕ} {ε ε' : Fin n → Fin 2} {u v : ChainVec n}
    (hu : ValidVec ε ε' u) (hv : ValidVec ε ε' v) : ValidVec ε ε' (u + v) := by
  intro m hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hu m h
  · exact hv m h

lemma validVec_neg {n : ℕ} {ε ε' : Fin n → Fin 2} {u : ChainVec n}
    (hu : ValidVec ε ε' u) : ValidVec ε ε' (-u) := by
  intro m hm; rw [Finsupp.support_neg] at hm; exact hu m hm

lemma validVec_sub {n : ℕ} {ε ε' : Fin n → Fin 2} {u v : ChainVec n}
    (hu : ValidVec ε ε' u) (hv : ValidVec ε ε' v) : ValidVec ε ε' (u - v) := by
  rw [sub_eq_add_neg]; exact validVec_add hu (validVec_neg hv)

lemma validVec_smul {n : ℕ} {ε ε' : Fin n → Fin 2} {u : ChainVec n} (c : ℤ)
    (hu : ValidVec ε ε' u) : ValidVec ε ε' (c • u) := by
  intro m hm; exact hu m (Finsupp.support_smul hm)

lemma validVec_dVec {n : ℕ} {ε ε' : Fin n → Fin 2} {v : ChainVec n}
    (hv : ValidVec ε ε' v) : ValidVec ε ε' (dVec ε ε' v) := by
  intro m hm
  rw [dVec, Finsupp.lsum_apply, Finsupp.sum] at hm
  obtain ⟨mid, hmid, hmem⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm)
  exact validVec_dSingle (hv mid hmid) m (Finsupp.support_smul hmem)

lemma validVec_compVec {n : ℕ} {ε δ ε' : Fin n → Fin 2} {v₂ v₁ : ChainVec n}
    (hv₂ : ValidVec δ ε' v₂) (hv₁ : ValidVec ε δ v₁) :
    ValidVec ε ε' (compVec δ v₂ v₁) := by
  intro m hm
  have hmem : ∃ mid₂ ∈ v₂.support, ∃ mid₁ ∈ v₁.support, m = mid₁ ++ δ :: mid₂ := by
    rw [compVec, Finsupp.lsum_apply, Finsupp.sum] at hm
    simp only [LinearMap.coe_sum, Finset.sum_apply] at hm
    obtain ⟨mid₂, h2, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm)
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply] at hm2
    have hm2' := Finsupp.support_smul hm2
    rw [Finsupp.lsum_apply, Finsupp.sum] at hm2'
    obtain ⟨mid₁, h1, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm2')
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply] at hm1
    have hsm := Finsupp.support_smul hm1
    exact ⟨mid₂, h2, mid₁, h1, Finset.mem_singleton.mp (Finsupp.support_single_subset hsm)⟩
  obtain ⟨mid₂, h2, mid₁, h1, rfl⟩ := hmem
  have hp1 := hv₁ mid₁ h1
  have hp2 := hv₂ mid₂ h2
  change (ε :: ((mid₁ ++ δ :: mid₂) ++ [ε'])).Pairwise (· < ·)
  have heq : ε :: ((mid₁ ++ δ :: mid₂) ++ [ε']) = (ε :: mid₁) ++ (δ :: (mid₂ ++ [ε'])) := by
    simp [List.append_assoc]
  rw [heq, List.pairwise_append]
  refine ⟨hp1.sublist (by apply List.Sublist.cons_cons; exact List.sublist_append_left _ _), hp2,
    ?_⟩
  intro x hx y hy
  have hxd : x < δ := by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (List.pairwise_cons.mp hp1).1 δ (by simp)
    · exact (List.pairwise_append.mp (List.pairwise_cons.mp hp1).2).2.2 x hx' δ (by simp)
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact hxd
  · exact lt_trans hxd ((List.pairwise_cons.mp hp2).1 y hy')

lemma homogLen_zero {n : ℕ} (r : ℕ) : HomogLen r (0 : ChainVec n) := by
  intro m hm; simp at hm

lemma homogLen_single {n : ℕ} (mid : List (Fin n → Fin 2)) (z : ℤ) :
    HomogLen mid.length (Finsupp.single mid z) := by
  intro m hm; rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hm)]

lemma homogLen_add {n : ℕ} {r : ℕ} {u v : ChainVec n}
    (hu : HomogLen r u) (hv : HomogLen r v) : HomogLen r (u + v) := by
  intro m hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hu m h
  · exact hv m h

lemma homogLen_sub {n : ℕ} {r : ℕ} {u v : ChainVec n}
    (hu : HomogLen r u) (hv : HomogLen r v) : HomogLen r (u - v) := by
  intro m hm
  rw [sub_eq_add_neg] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hu m h
  · rw [Finsupp.support_neg] at h; exact hv m h

lemma homogLen_smul {n : ℕ} {r : ℕ} {u : ChainVec n} (c : ℤ)
    (hu : HomogLen r u) : HomogLen r (c • u) := by
  intro m hm; exact hu m (Finsupp.support_smul hm)

lemma homogLen_dVec {n : ℕ} {r : ℕ} {ε ε' : Fin n → Fin 2} {v : ChainVec n}
    (hv : HomogLen r v) : HomogLen (r + 1) (dVec ε ε' v) := by
  intro m hm
  rw [dVec, Finsupp.lsum_apply, Finsupp.sum] at hm
  obtain ⟨mid, hmid, hmem⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm)
  rw [← hv mid hmid]
  exact homogLen_dSingle ε ε' mid m (Finsupp.support_smul hmem)

lemma homogLen_compVec {n : ℕ} {r₁ r₂ : ℕ} {δ : Fin n → Fin 2} {v₂ v₁ : ChainVec n}
    (hv₂ : HomogLen r₂ v₂) (hv₁ : HomogLen r₁ v₁) :
    HomogLen (r₁ + r₂ + 1) (compVec δ v₂ v₁) := by
  intro m hm
  rw [compVec, Finsupp.lsum_apply, Finsupp.sum] at hm
  simp only [LinearMap.coe_sum, Finset.sum_apply] at hm
  obtain ⟨mid₂, h2, hm2⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm)
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply] at hm2
  have hm2' := Finsupp.support_smul hm2
  rw [Finsupp.lsum_apply, Finsupp.sum] at hm2'
  obtain ⟨mid₁, h1, hm1⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hm2')
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply] at hm1
  have hsm := Finsupp.support_smul hm1
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hsm)]
  simp [hv₁ mid₁ h1, hv₂ mid₂ h2]; omega

lemma augVec_dVec_of_deg_one {n : ℕ} {ε ε' : Fin n → Fin 2} {v : ChainVec n}
    (hv : ValidVec ε ε' v) (hh : HomogLen (l1Dist ε ε' - 2) v) (h2 : 2 ≤ l1Dist ε ε') :
    augVec (dVec ε ε' v) = 0 := by
  rw [dVec, Finsupp.lsum_apply, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro mid hmid
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, map_zsmul]
  rw [augVec_dSingle_of_deg_one (hv mid hmid) (by have := hh mid hmid; omega), smul_zero]

lemma dSingle_append_cons {n : ℕ} {ε δ ε' : Fin n → Fin 2} {mid₁ mid₂ : List (Fin n → Fin 2)}
    (h1 : IsStrictChain ε δ mid₁) (h2 : IsStrictChain δ ε' mid₂) :
    dSingle ε ε' (mid₁ ++ δ :: mid₂) =
      compVec δ (dSingle δ ε' mid₂) (Finsupp.single mid₁ 1) +
        ((-1 : ℤ) ^ (l1Dist δ ε' - (mid₂.length + 1))) •
          compVec δ (Finsupp.single mid₂ 1) (dSingle ε δ mid₁) := by
  have hlen : (mid₁ ++ δ :: mid₂).length + 1 = (mid₁.length + 1) + (mid₂.length + 1) := by
    simp; omega
  have hδε' : δ ≤ ε' := le_of_lt ((List.pairwise_cons.mp h2).1 ε' (by simp))
  have hm2_le : mid₂.length + 1 ≤ l1Dist δ ε' := strictChain_len_le_l1Dist mid₂ δ ε' h2
  unfold dSingle
  have hreindex :
      (∑ k : Fin ((mid₁ ++ δ :: mid₂).length + 1),
        let a := stepL ε (mid₁ ++ δ :: mid₂) k.val
        let b := stepR ε' (mid₁ ++ δ :: mid₂) k.val
        let leftDeg := l1Dist b ε' - ((mid₁ ++ δ :: mid₂).length - k.val)
        ∑ c ∈ Finset.Ioo a b,
          Finsupp.single ((mid₁ ++ δ :: mid₂).take k.val ++ c :: (mid₁ ++ δ :: mid₂).drop k.val)
            (((-1 : ℤ) ^ leftDeg) * sgnCube a c b)) =
      ∑ k : Fin ((mid₁.length + 1) + (mid₂.length + 1)),
        let a := stepL ε (mid₁ ++ δ :: mid₂) k.val
        let b := stepR ε' (mid₁ ++ δ :: mid₂) k.val
        let leftDeg := l1Dist b ε' - ((mid₁ ++ δ :: mid₂).length - k.val)
        ∑ c ∈ Finset.Ioo a b,
          Finsupp.single ((mid₁ ++ δ :: mid₂).take k.val ++ c :: (mid₁ ++ δ :: mid₂).drop k.val)
            (((-1 : ℤ) ^ leftDeg) * sgnCube a c b) :=
    Fintype.sum_equiv (finCongr hlen) _ _ (fun _ => rfl)
  rw [hreindex, Fin.sum_univ_add, add_comm]
  congr 1
  · rw [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro k₂ _
    rw [map_sum, LinearMap.sum_apply]
    have hk_val : (Fin.natAdd (mid₁.length + 1) k₂).val = mid₁.length + 1 + k₂.val := rfl
    have hL : stepL ε (mid₁ ++ δ :: mid₂) (mid₁.length + 1 + k₂.val) = stepL δ mid₂ k₂.val := by
      unfold stepL
      cases hk2 : k₂.val with
      | zero =>
        simp only [Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp [List.getElem_append_right le_rfl]
      | succ j =>
        simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.succ_ne_zero]
        have hsub : mid₁.length + 1 + (j + 1) - 1 = mid₁.length + (j + 1) := by omega
        rw [hsub, Nat.add_sub_cancel]
        by_cases hj : j < mid₂.length
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
            List.getElem_append_right (by omega)]
          simp
        · omega
    have hR : stepR ε' (mid₁ ++ δ :: mid₂) (mid₁.length + 1 + k₂.val) = stepR ε' mid₂ k₂.val := by
      unfold stepR
      by_cases hk : k₂.val < mid₂.length
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk,
          List.getElem_append_right (by omega)]
        have : mid₁.length + 1 + k₂.val - mid₁.length = k₂.val + 1 := by omega
        simp [this]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    have hdeg : (mid₁ ++ δ :: mid₂).length - (mid₁.length + 1 + k₂.val) = mid₂.length - k₂.val := by
      simp; omega
    simp only [hk_val, hL, hR, hdeg]
    apply Finset.sum_congr rfl
    intro c _
    rw [compVec_single, mul_one]
    congr 1
    rw [List.take_append, List.drop_append]
    have h1' : mid₁.length + 1 + k₂.val - mid₁.length = k₂.val + 1 := by omega
    have hge : mid₁.length ≤ mid₁.length + 1 + k₂.val := by omega
    rw [List.take_of_length_le hge, List.drop_eq_nil_of_le hge, h1']
    simp [List.take_succ_cons, List.drop_succ_cons, List.append_assoc]
  · -- Left half: k = k₁
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k₁ _
    rw [map_sum, Finset.smul_sum]
    have hk_val : (Fin.castAdd (mid₂.length + 1) k₁).val = k₁.val := rfl
    have hL : stepL ε (mid₁ ++ δ :: mid₂) k₁.val = stepL ε mid₁ k₁.val := by
      unfold stepL
      cases hk1 : k₁.val with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hj : j < mid₁.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
          List.getElem_append_left hj]
    have hR : stepR ε' (mid₁ ++ δ :: mid₂) k₁.val = stepR δ mid₁ k₁.val := by
      unfold stepR
      by_cases hk : k₁.val < mid₁.length
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk,
          List.getElem_append_left hk]
      · have hkeq : k₁.val = mid₁.length := by omega
        rw [hkeq, List.getD_eq_getElem _ _ (by simp), List.getD_eq_default _ _ le_rfl,
          List.getElem_append_right le_rfl]
        simp
    have hb_le_δ : stepR δ mid₁ k₁.val ≤ δ := by
      rw [stepR_eq_getElem ε δ mid₁ k₁.val (Nat.le_of_lt_succ k₁.isLt)]
      by_cases hkm : k₁.val = mid₁.length
      · simp [hkm, List.getElem_append_right le_rfl]
      · have := List.pairwise_iff_getElem.mp h1 (k₁.val + 1) (mid₁.length + 1)
          (by simp; omega) (by simp) (by omega)
        simpa [List.getElem_append_right le_rfl] using le_of_lt this
    have hstep_le : mid₁.length - k₁.val ≤ l1Dist (stepR δ mid₁ k₁.val) δ := by
      by_cases hkm : k₁.val = mid₁.length
      · simp [hkm]
      · have hdr : IsStrictChain (stepR δ mid₁ k₁.val) δ (mid₁.drop (k₁.val + 1)) := by
          have hk' : k₁.val < mid₁.length := by omega
          have hsub : (stepR δ mid₁ k₁.val :: (mid₁.drop (k₁.val + 1) ++ [δ])).Sublist
              (ε :: (mid₁ ++ [δ])) := by
            rw [stepR_eq_getElem ε δ mid₁ k₁.val (Nat.le_of_lt_succ k₁.isLt)]
            have hsplit : mid₁ =
              mid₁.take k₁.val ++ mid₁[k₁.val]'hk' :: mid₁.drop (k₁.val + 1) := by
              rw [List.cons_getElem_drop_succ, List.take_append_drop]
            have hget : (ε :: (mid₁ ++ [δ]))[k₁.val + 1]'(by simp; omega) = mid₁[k₁.val]'hk' := by
              simp [List.getElem_append_left hk']
            rw [hget]; conv_rhs => rw [hsplit]
            rw [List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
          exact h1.sublist hsub
        have := strictChain_len_le_l1Dist _ _ _ hdr
        rw [List.length_drop] at this; omega
    have hdeg_add :
        l1Dist (stepR δ mid₁ k₁.val) ε' - ((mid₁ ++ δ :: mid₂).length - k₁.val) =
        (l1Dist δ ε' - (mid₂.length + 1)) +
          (l1Dist (stepR δ mid₁ k₁.val) δ - (mid₁.length - k₁.val)) := by
      have hl1 := l1Dist_add hb_le_δ hδε'
      simp only [List.length_append, List.length_cons]
      omega
    simp only [hk_val, hL, hR, hdeg_add]
    apply Finset.sum_congr rfl
    intro c _
    rw [compVec_single, one_mul, Finsupp.smul_single, pow_add, mul_assoc]
    congr 1
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ k₁.isLt),
      List.drop_append_of_le_length (Nat.le_of_lt_succ k₁.isLt)]
    simp [List.append_assoc]

lemma dVec_compVec {n : ℕ} {ε δ ε' : Fin n → Fin 2} {r₂ : ℕ} {v₂ v₁ : ChainVec n}
    (hv₂ : ValidVec δ ε' v₂) (hv₁ : ValidVec ε δ v₁) (hh₂ : HomogLen r₂ v₂) :
    dVec ε ε' (compVec δ v₂ v₁) =
      compVec δ (dVec δ ε' v₂) v₁ +
        ((-1 : ℤ) ^ (l1Dist δ ε' - (r₂ + 1))) • compVec δ v₂ (dVec ε δ v₁) := by
  have hmain : ∀ m₂ ∈ v₂.support, ∀ m₁ ∈ v₁.support,
      dVec ε ε' (compVec δ (Finsupp.single m₂ (v₂ m₂)) (Finsupp.single m₁ (v₁ m₁))) =
      compVec δ (dVec δ ε' (Finsupp.single m₂ (v₂ m₂))) (Finsupp.single m₁ (v₁ m₁)) +
        ((-1 : ℤ) ^ (l1Dist δ ε' - (r₂ + 1))) •
          compVec δ (Finsupp.single m₂ (v₂ m₂)) (dVec ε δ (Finsupp.single m₁ (v₁ m₁))) := by
    intro m₂ hm₂ m₁ hm₁
    rw [compVec_single, dVec_single, dVec_single, dVec_single,
      dSingle_append_cons (hv₁ m₁ hm₁) (hv₂ m₂ hm₂), hh₂ m₂ hm₂,
      map_zsmul, LinearMap.smul_apply, map_zsmul]
    have h1 : compVec δ (dSingle δ ε' m₂) (Finsupp.single m₁ (v₁ m₁)) =
        v₁ m₁ • compVec δ (dSingle δ ε' m₂) (Finsupp.single m₁ 1) := by
      rw [show Finsupp.single m₁ (v₁ m₁) = v₁ m₁ • Finsupp.single m₁ 1 by simp, map_zsmul]
    have h2 : compVec δ (Finsupp.single m₂ (v₂ m₂)) (dSingle ε δ m₁) =
        v₂ m₂ • compVec δ (Finsupp.single m₂ 1) (dSingle ε δ m₁) := by
      rw [show Finsupp.single m₂ (v₂ m₂) = v₂ m₂ • Finsupp.single m₂ 1 by simp,
        map_zsmul, LinearMap.smul_apply]
    rw [h1, h2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    ring_nf
  conv_lhs => rw [← Finsupp.sum_single v₂, ← Finsupp.sum_single v₁]
  conv_rhs => rw [← Finsupp.sum_single v₂, ← Finsupp.sum_single v₁]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro m₁ hm₁
  apply Finset.sum_congr rfl; intro m₂ hm₂
  exact hmain m₂ hm₂ m₁ hm₁

lemma dSingle_nil {n : ℕ} (ε ε' : Fin n → Fin 2) :
    dSingle ε ε' [] = ∑ c ∈ Finset.Ioo ε ε', Finsupp.single [c] (sgnCube ε c ε') := by
  simp [dSingle, stepL, stepR, l1Dist_self]

lemma dVec_dSingle_nil {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε') :
    dVec ε ε' (dSingle ε ε' []) = 0 := by
  classical
  rw [dSingle_nil, map_sum]
  have hterm : ∀ c ∈ Finset.Ioo ε ε',
      dVec ε ε' (Finsupp.single [c] (sgnCube ε c ε')) =
        ∑ d ∈ Finset.Ioo c ε', Finsupp.single [c, d] (sgnCube ε c ε' * sgnCube c d ε') +
        ∑ d ∈ Finset.Ioo ε c,
          Finsupp.single [d,
            c] (((-1 : ℤ) ^ (l1Dist c ε' - 1)) * sgnCube ε c ε' * sgnCube ε d c) := by
    intro c hc
    rw [Finset.mem_Ioo] at hc
    have h1 : IsStrictChain ε c [] := by simp [IsStrictChain, hc.1]
    have h2 : IsStrictChain c ε' [] := by simp [IsStrictChain, hc.2]
    have heq : Finsupp.single [c] (sgnCube ε c ε') =
        sgnCube ε c ε' • compVec c (Finsupp.single [] 1) (Finsupp.single [] 1) := by
      simp [compVec_single, Finsupp.smul_single]
    rw [heq, map_zsmul, compVec_single, mul_one, dVec_single, one_smul,
      dSingle_append_cons h1 h2, dSingle_nil, dSingle_nil]
    simp only [List.length_nil, map_sum, LinearMap.sum_apply, Finset.smul_sum, smul_add]
    congr 1
    · apply Finset.sum_congr rfl; intro d _
      rw [compVec_single, mul_one, Finsupp.smul_single]
      simp
    · apply Finset.sum_congr rfl; intro d _
      rw [compVec_single, one_mul, Finsupp.smul_single, Finsupp.smul_single]
      congr 1; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  set S := (Finset.Ioo ε ε' ×ˢ Finset.Ioo ε ε').filter fun p => p.1 < p.2
  have hsum1 : ∑ c ∈ Finset.Ioo ε ε', ∑ d ∈ Finset.Ioo c ε',
      Finsupp.single [c, d] (sgnCube ε c ε' * sgnCube c d ε') =
      ∑ p ∈ S, Finsupp.single [p.1, p.2] (sgnCube ε p.1 ε' * sgnCube p.1 p.2 ε') := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro c hc
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d; simp only [Finset.mem_Ioo, Finset.mem_filter]
    rw [Finset.mem_Ioo] at hc
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨lt_trans hc.1 h1, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  have hsum2 : ∑ c ∈ Finset.Ioo ε ε', ∑ d ∈ Finset.Ioo ε c,
      Finsupp.single [d, c] (((-1 : ℤ) ^ (l1Dist c ε' - 1)) * sgnCube ε c ε' * sgnCube ε d c) =
      ∑ p ∈ S, Finsupp.single [p.1, p.2]
        (((-1 : ℤ) ^ (l1Dist p.2 ε' - 1)) * sgnCube ε p.2 ε' * sgnCube ε p.1 p.2) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    apply Finset.sum_congr rfl; intro c hc
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d; simp only [Finset.mem_Ioo, Finset.mem_filter]
    rw [Finset.mem_Ioo] at hc
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_trans h2 hc.2⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro ⟨c, d⟩ hp
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hp
  rw [← Finsupp.single_add,
    sgnCube_cocycle (le_of_lt hp.1.1.1) (le_of_lt hp.2) (le_of_lt hp.1.2.2)
      (l1Dist_pos_of_lt hp.1.2.2),
    Finsupp.single_zero]

lemma dVec_dSingle_eq_zero {n : ℕ} :
    ∀ (mid : List (Fin n → Fin 2)) (ε ε' : Fin n → Fin 2),
      IsStrictChain ε ε' mid → dVec ε ε' (dSingle ε ε' mid) = 0
  | [], ε, ε', h => dVec_dSingle_nil (by simpa [IsStrictChain] using h)
  | δ :: rest, ε, ε', h => by
    have h1 : IsStrictChain ε δ [] := by
      simp [IsStrictChain, (List.pairwise_cons.mp h).1 δ (by simp)]
    have h2 : IsStrictChain δ ε' rest := (List.pairwise_cons.mp h).2
    have hlen_le : rest.length + 1 ≤ l1Dist δ ε' := strictChain_len_le_l1Dist rest δ ε' h2
    have hcomp : Finsupp.single (δ :: rest) (1 : ℤ) =
        compVec δ (Finsupp.single rest 1) (Finsupp.single [] 1) := by
      simp [compVec_single]
    have hstep1 : dSingle ε ε' (δ :: rest) =
        compVec δ (dSingle δ ε' rest) (Finsupp.single [] 1) +
        ((-1 : ℤ) ^ (l1Dist δ ε' - (rest.length + 1))) •
          compVec δ (Finsupp.single rest 1) (dSingle ε δ []) := by
      simpa using dSingle_append_cons h1 h2
    rw [hstep1, map_add, map_zsmul]
    have hv_rest : ValidVec δ ε' (Finsupp.single rest (1 : ℤ)) := validVec_single h2 1
    have hv_nil : ValidVec ε δ (Finsupp.single [] (1 : ℤ)) := validVec_single h1 1
    have hA := dVec_compVec (validVec_dSingle h2) hv_nil (homogLen_dSingle δ ε' rest)
    have hB := dVec_compVec hv_rest (validVec_dSingle h1) (homogLen_single rest 1)
    rw [hA, hB]
    have hd_rest : dVec δ ε' (dSingle δ ε' rest) = 0 := dVec_dSingle_eq_zero rest δ ε' h2
    have hd_nil : dVec ε δ (dSingle ε δ []) = 0 :=
      dVec_dSingle_nil (by simpa [IsStrictChain] using h1)
    have hd_s1 : dVec ε δ (Finsupp.single [] 1) = dSingle ε δ [] := by rw [dVec_single, one_smul]
    have hd_s2 : dVec δ ε' (Finsupp.single rest 1) = dSingle δ ε' rest := by rw [dVec_single,
      one_smul]
    rw [hd_rest, hd_nil, hd_s1, hd_s2, map_zero, LinearMap.zero_apply, map_zero, smul_zero,
      zero_add, add_zero]
    by_cases hmax : rest.length + 1 = l1Dist δ ε'
    · rw [dSingle_eq_zero_of_max h2 hmax, map_zero, LinearMap.zero_apply, smul_zero, smul_zero,
        add_zero]
    · have hlt : rest.length + 2 ≤ l1Dist δ ε' := by omega
      have hexp : l1Dist δ ε' - (rest.length + 1) = (l1Dist δ ε' - (rest.length + 1 + 1)) + 1 := by
        omega
      rw [hexp, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

lemma dVec_dVec {n : ℕ} {ε ε' : Fin n → Fin 2} {v : ChainVec n} (hv : ValidVec ε ε' v) :
    dVec ε ε' (dVec ε ε' v) = 0 := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro mid hmid
  rw [dVec_single, map_zsmul, dVec_dSingle_eq_zero mid ε ε' (hv mid hmid), smul_zero]

def flipBit {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) : Fin n → Fin 2 :=
  Function.update x i 1

def unflipBit {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) : Fin n → Fin 2 :=
  Function.update x i 0

lemma lt_flipBit {n : ℕ} {x : Fin n → Fin 2} {i : Fin n} (h : x i = 0) :
    x < flipBit x i := by
  refine lt_iff_le_and_ne.mpr ⟨fun j => ?_, fun heq => ?_⟩
  · by_cases hj : j = i <;> simp [flipBit, hj, h]
  · have := congrFun heq i; simp [flipBit, h] at this

lemma unflipBit_lt {n : ℕ} {x : Fin n → Fin 2} {i : Fin n} (h : x i = 1) :
    unflipBit x i < x := by
  refine lt_iff_le_and_ne.mpr ⟨fun j => ?_, fun heq => ?_⟩
  · by_cases hj : j = i <;> simp [unflipBit, hj, h]
  · have := congrFun heq i; simp [unflipBit, h] at this

lemma l1Dist_unflipBit {n : ℕ} {x : Fin n → Fin 2} {i : Fin n} (h : x i = 1) :
    l1Dist (unflipBit x i) x = 1 := by
  have : Finset.univ.filter (fun j : Fin n => unflipBit x i j < x j) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj; simp [unflipBit, h]
    · simp [unflipBit, hj]
  simp [l1Dist, this]

lemma l1Dist_flipBit {n : ℕ} {x : Fin n → Fin 2} {i : Fin n} (h : x i = 0) :
    l1Dist x (flipBit x i) = 1 := by
  have : Finset.univ.filter (fun j : Fin n => x j < flipBit x i j) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj; simp [flipBit, h]
    · simp [flipBit, hj]
  simp [l1Dist, this]

def chainOfBits {n : ℕ} (ε : Fin n → Fin 2) : List (Fin n) → List (Fin n → Fin 2)
  | [] => []
  | [_] => []
  | b :: b2 :: rest =>
    let ε₁ := flipBit ε b
    ε₁ :: chainOfBits ε₁ (b2 :: rest)

def diffList {n : ℕ} (ε ε' : Fin n → Fin 2) : List (Fin n) :=
  (Finset.univ.filter fun i : Fin n => ε i < ε' i).sort (· ≤ ·)

def lexMid {n : ℕ} (ε ε' : Fin n → Fin 2) : List (Fin n → Fin 2) :=
  chainOfBits ε (diffList ε ε')

lemma length_chainOfBits {n : ℕ} (ε : Fin n → Fin 2) (bs : List (Fin n)) :
    (chainOfBits ε bs).length = bs.length - 1 := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | b :: b2 :: rest =>
    simp only [chainOfBits, List.length_cons]
    rw [length_chainOfBits (flipBit ε b) (b2 :: rest)]
    simp

lemma length_diffList {n : ℕ} (ε ε' : Fin n → Fin 2) :
    (diffList ε ε').length = l1Dist ε ε' := by
  simp [diffList, l1Dist]

lemma length_lexMid {n : ℕ} (ε ε' : Fin n → Fin 2) :
    (lexMid ε ε').length = l1Dist ε ε' - 1 := by
  rw [lexMid, length_chainOfBits, length_diffList]

lemma isStrictChain_chainOfBits {n : ℕ} :
    ∀ (bs : List (Fin n)) (ε ε' : Fin n → Fin 2),
      bs.Nodup → bs ≠ [] →
      (∀ i : Fin n, i ∈ bs ↔ ε i < ε' i) → ε ≤ ε' →
      IsStrictChain ε ε' (chainOfBits ε bs)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [b], ε, ε', _, _, hmem, hle => by
    have hb : ε b < ε' b := (hmem b).mp (by simp)
    have hlt : ε < ε' := lt_iff_le_and_ne.mpr ⟨hle, fun heq => ne_of_lt hb (congrFun heq b)⟩
    simp [chainOfBits, IsStrictChain, hlt]
  | b :: b2 :: rest, ε, ε', hnd, _, hmem, hle => by
    have hb : ε b = 0 ∧ ε' b = 1 := fin2_lt_iff.mp ((hmem b).mp (by simp))
    set ε₁ := flipBit ε b
    have hεε₁ : ε < ε₁ := lt_flipBit hb.1
    have hε₁ε' : ε₁ ≤ ε' := fun j => by
      by_cases hj : j = b
      · subst hj; simp [ε₁, flipBit, hb.2]
      · simp [ε₁, flipBit, hj, hle j]
    have hnd' : (b2 :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hbnot : b ∉ (b2 :: rest) := (List.nodup_cons.mp hnd).1
    have hmem' : ∀ i : Fin n, i ∈ (b2 :: rest) ↔ ε₁ i < ε' i := by
      intro i
      by_cases hi : i = b
      · subst hi; simp [hbnot, ε₁, flipBit, hb.2]
      · simp only [ε₁, flipBit, Function.update_of_ne hi, ← hmem i, List.mem_cons, hi, false_or]
    have ih := isStrictChain_chainOfBits (b2 :: rest) ε₁ ε' hnd' (by simp) hmem' hε₁ε'
    change (ε :: (ε₁ :: chainOfBits ε₁ (b2 :: rest) ++ [ε'])).Pairwise (· < ·)
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hεε₁
    · exact lt_trans hεε₁ ((List.pairwise_cons.mp ih).1 y hy')

lemma isStrictChain_lexMid {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε') :
    IsStrictChain ε ε' (lexMid ε ε') := by
  apply isStrictChain_chainOfBits (diffList ε ε') ε ε'
  · exact Finset.sort_nodup _ _
  · intro h0
    have := congrArg List.length h0
    rw [length_diffList, List.length_nil] at this
    have := l1Dist_pos_of_lt h
    omega
  · intro i; simp [diffList]
  · exact le_of_lt h

lemma lexMid_cons_min {n : ℕ} {ε ε' : Fin n → Fin 2} (h2 : 2 ≤ l1Dist ε ε') (h : ε ≤ ε') :
    let S := Finset.univ.filter fun i : Fin n => ε i < ε' i
    let a0 := S.min' (Finset.card_pos.mp (by change 0 < l1Dist ε ε'; omega))
    lexMid ε ε' = flipBit ε a0 :: lexMid (flipBit ε a0) ε' := by
  intro S a0
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by change 0 < l1Dist ε ε'; omega)
  have ha0_mem : a0 ∈ S := Finset.min'_mem S hS_ne
  have ha0 : ε a0 = 0 ∧ ε' a0 = 1 := fin2_lt_iff.mp (Finset.mem_filter.mp ha0_mem).2
  have hdl_len : 2 ≤ (diffList ε ε').length := by rw [length_diffList]; exact h2
  have hdl_eq : diffList ε ε' = a0 :: diffList (flipBit ε a0) ε' := by
    have hS' : Finset.univ.filter (fun i : Fin n => flipBit ε a0 i < ε' i) = S.erase a0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
      by_cases hi : i = a0
      · subst hi; simp [flipBit, ha0.2]
      · simp [flipBit, hi]
    have hsort : S.sort (· ≤ ·) = a0 :: (S.erase a0).sort (· ≤ ·) := by
      have h1 : S = insert a0 (S.erase a0) := (Finset.insert_erase ha0_mem).symm
      conv_lhs => rw [h1]
      exact Finset.sort_insert (r := (· ≤ ·))
        (fun b hb => Finset.min'_le S b (Finset.mem_of_mem_erase hb))
        (Finset.notMem_erase a0 S)
    simpa [diffList, hS'] using hsort
  have htl_ne : diffList (flipBit ε a0) ε' ≠ [] := by
    intro h0; rw [hdl_eq, h0] at hdl_len; simp at hdl_len
  cases htl : diffList (flipBit ε a0) ε' with
  | nil => exact absurd htl htl_ne
  | cons b2 rest =>
    simp only [lexMid, hdl_eq, htl, chainOfBits]

def prefA {n : ℕ} (a0 : Fin n) (mid : List (Fin n → Fin 2)) : List (Fin n → Fin 2) :=
  mid.takeWhile (fun x => decide (x a0 = 0))

def restA {n : ℕ} (a0 : Fin n) (mid : List (Fin n → Fin 2)) : List (Fin n → Fin 2) :=
  mid.dropWhile (fun x => decide (x a0 = 0))

lemma prefA_append_restA {n : ℕ} (a0 : Fin n) (mid : List (Fin n → Fin 2)) :
    prefA a0 mid ++ restA a0 mid = mid :=
  List.takeWhile_append_dropWhile

lemma mem_prefA_zero {n : ℕ} {a0 : Fin n} {mid : List (Fin n → Fin 2)} {x : Fin n → Fin 2}
    (hx : x ∈ prefA a0 mid) : x a0 = 0 := by
  induction mid with
  | nil => simp [prefA] at hx
  | cons y ys ih =>
    simp only [prefA, List.takeWhile_cons] at hx
    split_ifs at hx with hy
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact of_decide_eq_true hy
      · exact ih hmem
    · simp at hx

lemma head_restA_one {n : ℕ} {a0 : Fin n} {mid : List (Fin n → Fin 2)}
    {b : Fin n → Fin 2} {suff : List (Fin n → Fin 2)} (h : restA a0 mid = b :: suff) :
    b a0 = 1 := by
  induction mid with
  | nil => simp [restA] at h
  | cons y ys ih =>
    simp only [restA, List.dropWhile_cons] at h
    split_ifs at h with hy
    · exact ih h
    · have hby : b = y := (List.cons.inj h).1.symm
      subst hby
      rcases fin2_eq_zero_or_one (b a0) with h0 | h1
      · simp [h0] at hy
      · exact h1

lemma prefA_append_cons {n : ℕ} {a0 : Fin n} {pref suff : List (Fin n → Fin 2)}
    {b : Fin n → Fin 2} (hpref : ∀ x ∈ pref, x a0 = 0) (hb : b a0 = 1) :
    prefA a0 (pref ++ b :: suff) = pref ∧ restA a0 (pref ++ b :: suff) = b :: suff := by
  have hp : ∀ x ∈ pref, decide (x a0 = 0) = true := fun x hx => decide_eq_true (hpref x hx)
  have hb' : decide (b a0 = 0) = false := by simp [hb]
  constructor
  · unfold prefA
    induction pref with
    | nil => simp [hb']
    | cons y ys ih =>
      simp only [List.cons_append, List.takeWhile_cons, hp y (by simp), ↓reduceIte]
      congr 1; exact ih (fun x hx => hpref x (by simp [hx])) (fun x hx => hp x (by simp [hx]))
  · unfold restA
    induction pref with
    | nil => simp [hb']
    | cons y ys ih =>
      simp only [List.cons_append, List.dropWhile_cons, hp y (by simp), ↓reduceIte]
      exact ih (fun x hx => hpref x (by simp [hx])) (fun x hx => hp x (by simp [hx]))

def firstAVert {n : ℕ} (a0 : Fin n) (ε' : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) :
    Fin n → Fin 2 :=
  (restA a0 mid).headD ε'

def weightA {n : ℕ} (a0 : Fin n) (ε ε' : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) : ℕ :=
  l1Dist ε (firstAVert a0 ε' mid)

noncomputable def hStepTop {n : ℕ} (a0 : Fin n) (ε b : Fin n → Fin 2)
    (pref : List (Fin n → Fin 2)) : ChainVec n :=
  if pref ≠ [] ∧ pref.getLastD ε = unflipBit b a0 then
    let pref₀ := pref.dropLast
    let prev := pref₀.getLastD ε
    Finsupp.single pref₀ (sgnCube prev (unflipBit b a0) b)
  else 0

noncomputable def hStepSingle {n : ℕ} (a0 : Fin n) (ε ε' : Fin n → Fin 2)
    (mid : List (Fin n → Fin 2)) : ChainVec n :=
  match restA a0 mid with
  | [] => hStepTop a0 ε ε' (prefA a0 mid)
  | b :: suff =>
    ((-1 : ℤ) ^ (l1Dist b ε' - (suff.length + 1))) •
      compVec b (Finsupp.single suff 1) (hStepTop a0 ε b (prefA a0 mid))

noncomputable def hStep {n : ℕ} (a0 : Fin n) (ε ε' : Fin n → Fin 2) :
    ChainVec n →ₗ[ℤ] ChainVec n :=
  Finsupp.lsum ℤ fun mid => LinearMap.smulRight LinearMap.id (hStepSingle a0 ε ε' mid)

lemma hStep_single {n : ℕ} (a0 : Fin n) (ε ε' : Fin n → Fin 2)
    (mid : List (Fin n → Fin 2)) (z : ℤ) :
    hStep a0 ε ε' (Finsupp.single mid z) = z • hStepSingle a0 ε ε' mid := by
  simp [hStep]

lemma hStepTop_valid {n : ℕ} {a0 : Fin n} {ε b : Fin n → Fin 2} {pref : List (Fin n → Fin 2)}
    (h : IsStrictChain ε b pref) : ValidVec ε b (hStepTop a0 ε b pref) := by
  unfold hStepTop
  split_ifs with hc
  · apply validVec_single
    have hsub : (ε :: (pref.dropLast ++ [b])).Sublist (ε :: (pref ++ [b])) :=
      List.Sublist.cons_cons _ (List.Sublist.append_right (List.dropLast_sublist pref) _)
    exact h.sublist hsub
  · exact validVec_zero _ _

lemma hStepTop_homogLen {n : ℕ} {a0 : Fin n} {ε b : Fin n → Fin 2} {pref : List (Fin n → Fin 2)} :
    HomogLen (pref.length - 1) (hStepTop a0 ε b pref) := by
  unfold hStepTop
  split_ifs with hc
  · simpa [List.length_dropLast] using homogLen_single pref.dropLast _
  · exact homogLen_zero _

lemma hStepSingle_valid {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2}
    {mid : List (Fin n → Fin 2)} (h : IsStrictChain ε ε' mid) :
    ValidVec ε ε' (hStepSingle a0 ε ε' mid) := by
  unfold hStepSingle
  cases hrest : restA a0 mid with
  | nil =>
    have hp : prefA a0 mid = mid := by
      have := prefA_append_restA a0 mid; rw [hrest, List.append_nil] at this; exact this
    rw [hp]; exact hStepTop_valid h
  | cons b suff =>
    have hsplit : mid = prefA a0 mid ++ b :: suff := by
      rw [← hrest, prefA_append_restA]
    have hsub1 : (ε :: (prefA a0 mid ++ [b])).Sublist (ε :: (mid ++ [ε'])) := by
      have h1 : (ε :: (prefA a0 mid ++ [b])).Sublist
          (ε :: ((prefA a0 mid ++ b :: suff) ++ [ε'])) := by
        apply List.Sublist.cons_cons; rw [List.append_assoc]
        apply List.Sublist.append_left; exact List.Sublist.cons_cons _ (List.nil_sublist _)
      rwa [← hsplit] at h1
    have hsub2 : (b :: (suff ++ [ε'])).Sublist (ε :: (mid ++ [ε'])) := by
      rw [hsplit, List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
    exact validVec_smul _ (validVec_compVec (validVec_single (h.sublist hsub2) 1)
      (hStepTop_valid (h.sublist hsub1)))

lemma hStepSingle_homogLen {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2}
    {mid : List (Fin n → Fin 2)} (_hne : mid ≠ []) :
    HomogLen (mid.length - 1) (hStepSingle a0 ε ε' mid) := by
  unfold hStepSingle
  cases hrest : restA a0 mid with
  | nil =>
    have hp : prefA a0 mid = mid := by
      have := prefA_append_restA a0 mid; rw [hrest, List.append_nil] at this; exact this
    rw [hp]; exact hStepTop_homogLen
  | cons b suff =>
    have hsplit : mid = prefA a0 mid ++ b :: suff := by
      rw [← hrest, prefA_append_restA]
    by_cases hp0 : prefA a0 mid = []
    · simp [hStepTop, hp0]; exact homogLen_zero _
    · have hlen_eq : (prefA a0 mid).length - 1 + suff.length + 1 = mid.length - 1 := by
        have hlen := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at hlen
        have hp_pos : 1 ≤ (prefA a0 mid).length := List.length_pos_of_ne_nil hp0
        omega
      rw [← hlen_eq]
      exact homogLen_smul _ (homogLen_compVec (homogLen_single suff 1) hStepTop_homogLen)

lemma hStepSingle_nil {n : ℕ} (a0 : Fin n) (ε ε' : Fin n → Fin 2) :
    hStepSingle a0 ε ε' [] = 0 := by
  simp [hStepSingle, prefA, restA, hStepTop]

lemma hStepSingle_W1 {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2}
    {mid : List (Fin n → Fin 2)} (_h : ε a0 = 0) (h1 : mid.head? = some (flipBit ε a0)) :
    hStepSingle a0 ε ε' mid = 0 := by
  cases mid with
  | nil => simp at h1
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hy1 : flipBit ε a0 a0 = 1 := by simp [flipBit]
    have hpr := prefA_append_cons (pref := []) (suff := ys) (b := flipBit ε a0) (by simp) hy1
    simp only [List.nil_append] at hpr
    simp [hStepSingle, hpr.2, hpr.1, hStepTop]

lemma compVec_assoc {n : ℕ} (b c : Fin n → Fin 2) (v₃ v₂ v₁ : ChainVec n) :
    compVec b v₃ (compVec c v₂ v₁) = compVec c (compVec b v₃ v₂) v₁ := by
  conv_lhs => rw [← Finsupp.sum_single v₃, ← Finsupp.sum_single v₂, ← Finsupp.sum_single v₁]
  conv_rhs => rw [← Finsupp.sum_single v₃, ← Finsupp.sum_single v₂, ← Finsupp.sum_single v₁]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl; intro m₃ _
  apply Finset.sum_congr rfl; intro m₂ _
  apply Finset.sum_congr rfl; intro m₁ _
  simp only [compVec_single, List.append_assoc, List.cons_append, mul_assoc]

lemma validVec_sum {n : ℕ} {ι : Type*} {s : Finset ι} {ε ε' : Fin n → Fin 2}
    {f : ι → ChainVec n} (hf : ∀ a ∈ s, ValidVec ε ε' (f a)) :
    ValidVec ε ε' (∑ a ∈ s, f a) := by
  intro m hm
  have hmem := Finsupp.support_finsetSum hm
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨a, ha, hma⟩ := hmem
  exact hf a ha m hma

lemma homogLen_sum {n : ℕ} {ι : Type*} {s : Finset ι} {r : ℕ}
    {f : ι → ChainVec n} (hf : ∀ a ∈ s, HomogLen r (f a)) :
    HomogLen r (∑ a ∈ s, f a) := by
  intro m hm
  have hmem := Finsupp.support_finsetSum hm
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨a, ha, hma⟩ := hmem
  exact hf a ha m hma

lemma strictChain_lt_endpoints {n : ℕ} {ε ε' : Fin n → Fin 2} {mid : List (Fin n → Fin 2)}
    (h : IsStrictChain ε ε' mid) : ε < ε' :=
  (List.pairwise_cons.mp h).1 ε' (by simp)

lemma l1Dist_lt_of_lt {n : ℕ} {a b c : Fin n → Fin 2} (hab : a ≤ b) (hbc : b < c) :
    l1Dist a b < l1Dist a c := by
  have h1 := l1Dist_add hab (le_of_lt hbc)
  have h2 := l1Dist_pos_of_lt hbc
  omega

lemma l1Dist_unflipBit_right {n : ℕ} {b : Fin n → Fin 2} {a0 : Fin n} (hb : b a0 = 1) :
    l1Dist (unflipBit b a0) b = 1 :=
  l1Dist_unflipBit hb

lemma le_unflipBit_of_zero {n : ℕ} {x b : Fin n → Fin 2} {a0 : Fin n}
    (hxb : x ≤ b) (hx : x a0 = 0) : x ≤ unflipBit b a0 := by
  intro i
  by_cases hi : i = a0
  · subst hi; simp [unflipBit, hx]
  · simp [unflipBit, hi, hxb i]

lemma lt_unflipBit_of_zero_ne {n : ℕ} {x b : Fin n → Fin 2} {a0 : Fin n}
    (hxb : x ≤ b) (hx : x a0 = 0) (hne : x ≠ unflipBit b a0) : x < unflipBit b a0 :=
  lt_of_le_of_ne (le_unflipBit_of_zero hxb hx) hne

lemma l1Dist_to_unflipBit {n : ℕ} {ε b : Fin n → Fin 2} {a0 : Fin n}
    (h : ε ≤ b) (hε : ε a0 = 0) (hb : b a0 = 1) :
    l1Dist ε (unflipBit b a0) + 1 = l1Dist ε b := by
  rw [← l1Dist_unflipBit_right hb]
  exact l1Dist_add (le_unflipBit_of_zero h hε) (le_of_lt (unflipBit_lt hb))

lemma sgnCube_unflip_cancel {n : ℕ} {prev δ u b : Fin n → Fin 2}
    (h1 : prev ≤ δ) (h2 : δ ≤ u) (h3 : u ≤ b) (hl1 : l1Dist u b = 1) :
    sgnCube prev u b * sgnCube prev δ b + sgnCube prev δ u * sgnCube δ u b = 0 := by
  have hc := sgnCube_cocycle h1 h2 h3 (by omega)
  rw [hl1, Nat.sub_self, pow_zero, one_mul] at hc
  have hmul := congrArg (fun z => z * sgnCube prev u b * sgnCube δ u b) hc
  have hsq1 := sgnCube_sq prev u b
  have hsq2 := sgnCube_sq δ u b
  have hL : (sgnCube prev δ b * sgnCube δ u b + sgnCube prev u b * sgnCube prev δ u) *
      sgnCube prev u b * sgnCube δ u b =
      sgnCube prev u b * sgnCube prev δ b * (sgnCube δ u b * sgnCube δ u b) +
      sgnCube prev δ u * sgnCube δ u b * (sgnCube prev u b * sgnCube prev u b) := by ring
  rw [hL, hsq1, hsq2, mul_one, mul_one, zero_mul, zero_mul] at hmul
  exact hmul

lemma hStep_valid {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {v : ChainVec n}
    (hv : ValidVec ε ε' v) : ValidVec ε ε' (hStep a0 ε ε' v) := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  apply validVec_sum; intro m hm
  rw [hStep_single]
  exact validVec_smul _ (hStepSingle_valid (hv m hm))

lemma hStep_homogLen {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {r : ℕ} {v : ChainVec n}
    (hh : HomogLen r v) : HomogLen (r - 1) (hStep a0 ε ε' v) := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  apply homogLen_sum; intro m hm
  rw [hStep_single]
  by_cases hm0 : m = []
  · subst hm0; rw [hStepSingle_nil, smul_zero]; exact homogLen_zero _
  · have hlen := hh m hm
    rw [← hlen]
    exact homogLen_smul _ (hStepSingle_homogLen hm0)

lemma hStep_compVec_right {n : ℕ} {a0 : Fin n} {ε b ε' : Fin n → Fin 2}
    {suff : List (Fin n → Fin 2)} {v₁ : ChainVec n}
    (hb : b a0 = 1) (hsuff : IsStrictChain b ε' suff) (hv₁ : ValidVec ε b v₁) :
    hStep a0 ε ε' (compVec b (Finsupp.single suff 1) v₁) =
      ((-1 : ℤ) ^ (l1Dist b ε' - (suff.length + 1))) •
        compVec b (Finsupp.single suff 1) (hStep a0 ε b v₁) := by
  have hsingle : ∀ m₁ ∈ v₁.support,
      hStepSingle a0 ε ε' (m₁ ++ b :: suff) =
        ((-1 : ℤ) ^ (l1Dist b ε' - (suff.length + 1))) •
          compVec b (Finsupp.single suff 1) (hStepSingle a0 ε b m₁) := by
    intro m₁ hm₁
    have hst1 : IsStrictChain ε b m₁ := hv₁ m₁ hm₁
    unfold hStepSingle
    cases hrest : restA a0 m₁ with
    | nil =>
      have hp : prefA a0 m₁ = m₁ := by
        have := prefA_append_restA a0 m₁; rw [hrest, List.append_nil] at this; exact this
      have hall0 : ∀ x ∈ m₁, x a0 = 0 := fun x hx => mem_prefA_zero (hp ▸ hx)
      have hpr := prefA_append_cons (suff := suff) hall0 hb
      rw [hpr.2, hpr.1, hp]
    | cons c t₁ =>
      have hsp : m₁ = prefA a0 m₁ ++ c :: t₁ := by rw [← hrest, prefA_append_restA]
      have hc1 : c a0 = 1 := head_restA_one hrest
      have hpr := prefA_append_cons (pref := prefA a0 m₁) (suff := t₁ ++ b :: suff)
        (fun x hx => mem_prefA_zero hx) hc1
      have happ : m₁ ++ b :: suff = prefA a0 m₁ ++ c :: (t₁ ++ b :: suff) := by
        conv_lhs => rw [hsp]
        rw [List.append_assoc, List.cons_append]
      rw [happ, hpr.2, hpr.1]
      have hsub_cb : (c :: (t₁ ++ [b])).Sublist (ε :: (m₁ ++ [b])) := by
        have h1 : (c :: (t₁ ++ [b])).Sublist (ε :: ((prefA a0 m₁ ++ c :: t₁) ++ [b])) := by
          rw [List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
        rwa [← hsp] at h1
      have hst_cb : IsStrictChain c b t₁ := hst1.sublist hsub_cb
      have hcb_le : c ≤ b := le_of_lt (strictChain_lt_endpoints hst_cb)
      have hbε'_le : b ≤ ε' := le_of_lt (strictChain_lt_endpoints hsuff)
      have ht1_le : t₁.length + 1 ≤ l1Dist c b := strictChain_len_le_l1Dist t₁ c b hst_cb
      have hsuff_le : suff.length + 1 ≤ l1Dist b ε' := strictChain_len_le_l1Dist suff b ε' hsuff
      have hl1 := l1Dist_add hcb_le hbε'_le
      have hexp : l1Dist c ε' - ((t₁ ++ b :: suff).length + 1) =
          (l1Dist b ε' - (suff.length + 1)) + (l1Dist c b - (t₁.length + 1)) := by
        simp only [List.length_append, List.length_cons]; omega
      dsimp only
      rw [hexp, pow_add, ← smul_smul, map_zsmul]
      congr 1
      have hcomp_s : Finsupp.single (t₁ ++ b :: suff) (1 : ℤ) =
          compVec b (Finsupp.single suff 1) (Finsupp.single t₁ 1) := by
        simp [compVec_single]
      rw [hcomp_s, ← compVec_assoc]
  rw [← Finsupp.sum_single v₁]
  simp only [Finsupp.sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro m₁ hm₁
  rw [compVec_single, one_mul, hStep_single, hStep_single, map_zsmul, hsingle m₁ hm₁]
  rw [smul_comm]

lemma firstAVert_of_pref_cons {n : ℕ} {a0 : Fin n} {ε' b : Fin n → Fin 2}
    {pref suff : List (Fin n → Fin 2)} (hpref : ∀ x ∈ pref, x a0 = 0) (hb : b a0 = 1) :
    firstAVert a0 ε' (pref ++ b :: suff) = b := by
  unfold firstAVert
  rw [(prefA_append_cons hpref hb).2]; rfl

lemma hStep_dSingle_nil_eq_self {n : ℕ} {a0 : Fin n} {ε b : Fin n → Fin 2}
    (h2 : 2 ≤ l1Dist ε b) (hεb : ε ≤ b) (hε0 : ε a0 = 0) (hb1 : b a0 = 1) :
    hStep a0 ε b (dSingle ε b []) = Finsupp.single [] 1 := by
  let u := unflipBit b a0
  have hu_lt : u < b := unflipBit_lt hb1
  have hεu_lt : ε < u := by
    have hl1 : l1Dist ε u + 1 = l1Dist ε b := l1Dist_to_unflipBit hεb hε0 hb1
    exact lt_of_le_of_ne (le_unflipBit_of_zero hεb hε0)
      (fun heq => by rw [← heq, l1Dist_self] at hl1; omega)
  have hu_mem : u ∈ Finset.Ioo ε b := Finset.mem_Ioo.mpr ⟨hεu_lt, hu_lt⟩
  rw [dSingle_nil, map_sum, Finset.sum_eq_single u]
  · rw [hStep_single]
    have hu0 : u a0 = 0 := by simp [u, unflipBit]
    have hpr : prefA a0 [u] = [u] ∧ restA a0 [u] = [] := by
      simp [prefA, restA, hu0]
    simp [hStepSingle, hpr.2, hpr.1, hStepTop, Finsupp.smul_single, sgnCube_sq, u]
  · intro δ hδ hδu
    rw [hStep_single]
    rcases fin2_eq_zero_or_one (δ a0) with h0 | h1
    · have hpr : prefA a0 [δ] = [δ] ∧ restA a0 [δ] = [] := by simp [prefA, restA, h0]
      simp [hStepSingle, hpr.2, hpr.1, hStepTop, hδu, u]
    · have hpr := prefA_append_cons (pref := []) (suff := []) (b := δ) (by simp) h1
      simp only [List.nil_append] at hpr
      simp [hStepSingle, hpr.2, hpr.1, hStepTop]
  · intro h; exact absurd hu_mem h

lemma hStepTop_W_drop {n : ℕ} {a0 : Fin n} {ε b : Fin n → Fin 2} {pref : List (Fin n → Fin 2)}
    (h2 : 2 ≤ l1Dist ε b) (hε0 : ε a0 = 0) (hb1 : b a0 = 1)
    (hpref : IsStrictChain ε b pref) (hall0 : ∀ x ∈ pref, x a0 = 0) :
    ∀ m ∈ (Finsupp.single pref 1 -
        (dVec ε b (hStepTop a0 ε b pref) + hStep a0 ε b (dSingle ε b pref))).support,
      weightA a0 ε b m < l1Dist ε b := by
  let u := unflipBit b a0
  have hεb : ε ≤ b := le_of_lt (strictChain_lt_endpoints hpref)
  have hu_lt : u < b := unflipBit_lt hb1
  have hu_l1 : l1Dist u b = 1 := l1Dist_unflipBit_right hb1
  have hu0 : u a0 = 0 := by simp [u, unflipBit]
  have hd_ub : dSingle u b [] = 0 :=
    dSingle_eq_zero_of_max (by simp [IsStrictChain, hu_lt]) (by simp [hu_l1])
  cases hrev : pref.reverse with
  | nil =>
    have hp0 : pref = [] := List.reverse_eq_nil_iff.mp hrev
    subst hp0
    have htop0 : hStepTop a0 ε b [] = 0 := by simp [hStepTop]
    rw [htop0, map_zero, zero_add, hStep_dSingle_nil_eq_self h2 hεb hε0 hb1, sub_self]
    simp
  | cons last rev0 =>
    let pref₀ := rev0.reverse
    have hp_eq : pref = pref₀ ++ [last] := by
      have := congrArg List.reverse hrev
      simpa [pref₀] using this
    have hlast_mem : last ∈ pref := by rw [hp_eq]; simp
    have hlast0 : last a0 = 0 := hall0 last hlast_mem
    have hpref₀_0 : ∀ x ∈ pref₀, x a0 = 0 := fun x hx => hall0 x (by rw [hp_eq]; simp [hx])
    have hsub1 : (ε :: (pref₀ ++ [last])).Sublist (ε :: (pref ++ [b])) := by
      rw [hp_eq]; apply List.Sublist.cons_cons; rw [List.append_assoc]
      exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
    have hst_p0 : IsStrictChain ε last pref₀ := hpref.sublist hsub1
    have hlast_lt_b : last < b := by
      have hpw2 := (List.pairwise_cons.mp hpref).2
      exact (List.pairwise_append.mp hpw2).2.2 last hlast_mem b (by simp)
    have hst_lb : IsStrictChain last b [] := by simp [IsStrictChain, hlast_lt_b]
    have hlast_get : pref.getLastD ε = last := by rw [hp_eq, List.getLastD_concat]
    have hp_ne : pref ≠ [] := by rw [hp_eq]; simp
    have hd_pref : dSingle ε b pref =
        compVec last (dSingle last b []) (Finsupp.single pref₀ 1) +
        ((-1 : ℤ) ^ (l1Dist last b - 1)) •
          compVec last (Finsupp.single [] 1) (dSingle ε last pref₀) := by
      have h1 := dSingle_append_cons hst_p0 hst_lb
      simpa [hp_eq] using h1
    by_cases hlast_u : last = u
    · -- CASE B: last = u!
      subst hlast_u
      let prev := pref₀.getLastD ε
      have htop_eq : hStepTop a0 ε b pref =
          Finsupp.single pref₀ (sgnCube prev u b) := by
        simp [hStepTop, hp_eq, prev, u]
      have hd_pref_B : dSingle ε b pref =
          compVec u (Finsupp.single [] 1) (dSingle ε u pref₀) := by
        rw [hd_pref, hd_ub, map_zero, LinearMap.zero_apply, zero_add, hu_l1, Nat.sub_self,
          pow_zero, one_smul]
      have hd_p0_valid : ValidVec ε u (dSingle ε u pref₀) := validVec_dSingle hst_p0
      have hall0_of_valid_u : ∀ m' ∈ (dSingle ε u pref₀).support, ∀ x ∈ m', x a0 = 0 := by
        intro m' hm' x hx
        have hst' := hd_p0_valid m' hm'
        have hx_le : x ≤ u := le_of_lt ((List.pairwise_append.mp (List.pairwise_cons.mp hst').2).2.2
          x hx u (by simp))
        have hx0 := hx_le a0
        rw [hu0] at hx0
        exact le_antisymm hx0 (Fin.zero_le _)
      have hstep_append_u : ∀ (m' : List (Fin n → Fin 2)), (∀ x ∈ m', x a0 = 0) →
          hStepSingle a0 ε b (m' ++ [u]) = Finsupp.single m' (sgnCube (m'.getLastD ε) u b) := by
        intro m' hm'0
        have hall_mu : ∀ x ∈ m' ++ [u], x a0 = 0 := by
          intro x hx; rcases List.mem_append.mp hx with h1 | h2
          · exact hm'0 x h1
          · simp at h2; subst h2; exact hu0
        have hpr : prefA a0 (m' ++ [u]) = m' ++ [u] ∧ restA a0 (m' ++ [u]) = [] := by
          have hp : prefA a0 (m' ++ [u]) = m' ++ [u] := by
            unfold prefA
            rw [List.takeWhile_eq_self_iff]
            exact fun x hx => decide_eq_true (hall_mu x hx)
          have hr : restA a0 (m' ++ [u]) = [] := by
            have := prefA_append_restA a0 (m' ++ [u])
            rw [hp] at this
            simpa using this
          exact ⟨hp, hr⟩
        simp [hStepSingle, hpr.2, hpr.1, hStepTop, u]
      cases hrev0 : pref₀.reverse with
      | nil =>
        have hp0_nil : pref₀ = [] := List.reverse_eq_nil_iff.mp hrev0
        have hprev_eq : prev = ε := by simp [prev, hp0_nil]
        have hp_u : pref = [u] := by rw [hp_eq, hp0_nil]; rfl
        have h1 : dVec ε b (hStepTop a0 ε b pref) =
            ∑ δ ∈ Finset.Ioo ε b, Finsupp.single [δ] (sgnCube ε u b * sgnCube ε δ b) := by
          rw [htop_eq, hp0_nil, hprev_eq, dVec_single, dSingle_nil, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro δ _; simp [Finsupp.smul_single]
        have h2' : hStep a0 ε b (dSingle ε b pref) =
            ∑ δ ∈ Finset.Ioo ε u, Finsupp.single [δ] (sgnCube ε δ u * sgnCube δ u b) := by
          rw [hd_pref_B, hp0_nil, dSingle_nil, map_sum, map_sum]
          apply Finset.sum_congr rfl; intro δ hδ
          rw [compVec_single, one_mul, hStep_single]
          have hδ_lt : δ < u := (Finset.mem_Ioo.mp hδ).2
          have hδ0 : δ a0 = 0 :=
            le_antisymm (by simpa [hu0] using le_of_lt hδ_lt a0) (Fin.zero_le _)
          have hstep := hstep_append_u [δ] (by simpa using hδ0)
          rw [hstep, Finsupp.smul_single, smul_eq_mul]
          rfl
        have hsum_eq : Finsupp.single pref 1 -
            (dVec ε b (hStepTop a0 ε b pref) + hStep a0 ε b (dSingle ε b pref)) =
            -(∑ δ ∈ (Finset.Ioo ε b).filter (fun δ => δ a0 = 1),
              Finsupp.single [δ] (sgnCube ε u b * sgnCube ε δ b)) := by
          rw [h1, h2', hp_u]
          have hu_mem : u ∈ Finset.Ioo ε b :=
            Finset.mem_Ioo.mpr ⟨strictChain_lt_endpoints (hp0_nil ▸ hst_p0), hu_lt⟩
          rw [← Finset.add_sum_erase _ _ hu_mem]
          have hsplit_er : (Finset.Ioo ε b).erase u =
              Finset.Ioo ε u ∪ (Finset.Ioo ε b).filter (fun δ => δ a0 = 1) := by
            ext δ; simp only [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hδu, hεδ, hδb⟩
              rcases fin2_eq_zero_or_one (δ a0) with h0 | h1
              · exact Or.inl ⟨hεδ, lt_unflipBit_of_zero_ne (le_of_lt hδb) h0 hδu⟩
              · exact Or.inr ⟨⟨hεδ, hδb⟩, h1⟩
            · rintro (⟨hεδ, hδu⟩ | ⟨⟨hεδ, hδb⟩, h1⟩)
              · exact ⟨ne_of_lt hδu, hεδ, lt_trans hδu hu_lt⟩
              · exact ⟨fun e => by rw [e, hu0] at h1; exact absurd h1 (by decide), hεδ, hδb⟩
          have hdisj : Disjoint (Finset.Ioo ε u)
              ((Finset.Ioo ε b).filter (fun δ => δ a0 = 1)) := by
            rw [Finset.disjoint_left]; intro δ hδ1 hδ2
            have hδu := (Finset.mem_Ioo.mp hδ1).2
            have h1 := (Finset.mem_filter.mp hδ2).2
            have h0 : (1 : Fin 2) ≤ 0 := by simpa [h1, hu0] using le_of_lt hδu a0
            exact absurd h0 (by decide)
          rw [hsplit_er, Finset.sum_union hdisj, sgnCube_sq]
          have hcancel : (∑ δ ∈ Finset.Ioo ε u,
            Finsupp.single [δ] (sgnCube ε u b * sgnCube ε δ b)) +
              (∑ δ ∈ Finset.Ioo ε u, Finsupp.single [δ] (sgnCube ε δ u * sgnCube δ u b)) = 0 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_eq_zero; intro δ hδ
            have hδ' := Finset.mem_Ioo.mp hδ
            rw [← Finsupp.single_add,
              sgnCube_unflip_cancel (le_of_lt hδ'.1) (le_of_lt hδ'.2) (le_of_lt hu_lt) hu_l1,
              Finsupp.single_zero]
          have hrearr : ∀ (A B C D : ChainVec n), B + D = 0 → A - (A + (B + C) + D) = -C := by
            intro A B C D hBD
            calc A - (A + (B + C) + D) = -(B + D) - C := by abel
            _ = -C := by rw [hBD, neg_zero, zero_sub]
          exact hrearr _ _ _ _ hcancel
        rw [hsum_eq, Finsupp.support_neg]
        intro m hm
        have hmem := Finsupp.support_finsetSum hm
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨δ, hδ, hmδ⟩ := hmem
        have hm_eq : m = [δ] := Finset.mem_singleton.mp (Finsupp.support_single_subset hmδ)
        subst hm_eq
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hδ
        have hfav : firstAVert a0 b [δ] = δ :=
          firstAVert_of_pref_cons (pref := []) (suff := []) (by simp) hδ.2
        unfold weightA; rw [hfav]
        exact l1Dist_lt_of_lt (le_of_lt hδ.1.1) hδ.1.2
      | cons prev' rev00 =>
        let pref₀₀ := rev00.reverse
        have hp0_eq : pref₀ = pref₀₀ ++ [prev'] := by
          have := congrArg List.reverse hrev0; simpa [pref₀₀] using this
        have hprev_eq : prev = prev' := by simp [prev, hp0_eq]
        have hprev0 : prev' a0 = 0 := hpref₀_0 prev' (by rw [hp0_eq]; simp)
        have hpref₀₀_0 : ∀ x ∈ pref₀₀, x a0 = 0 :=
          fun x hx => hpref₀_0 x (by rw [hp0_eq]; simp [hx])
        have hsub00 : (ε :: (pref₀₀ ++ [prev'])).Sublist (ε :: (pref₀ ++ [u])) := by
          rw [hp0_eq]; apply List.Sublist.cons_cons; rw [List.append_assoc]
          exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
        have hst_p00 : IsStrictChain ε prev' pref₀₀ := hst_p0.sublist hsub00
        have hprev_lt_u : prev' < u := by
          have hpw2 := (List.pairwise_cons.mp hst_p0).2
          exact (List.pairwise_append.mp hpw2).2.2 prev' (by rw [hp0_eq]; simp) u (by simp)
        have hprev_lt_b : prev' < b := lt_trans hprev_lt_u hu_lt
        have hst_pu : IsStrictChain prev' u [] := by simp [IsStrictChain, hprev_lt_u]
        have hst_pb : IsStrictChain prev' b [] := by simp [IsStrictChain, hprev_lt_b]
        have hd_p0_b : dSingle ε b pref₀ =
            compVec prev' (dSingle prev' b []) (Finsupp.single pref₀₀ 1) +
            ((-1 : ℤ) ^ (l1Dist prev' b - 1)) •
              compVec prev' (Finsupp.single [] 1) (dSingle ε prev' pref₀₀) := by
          simpa [hp0_eq] using dSingle_append_cons hst_p00 hst_pb
        have hd_p0_u : dSingle ε u pref₀ =
            compVec prev' (dSingle prev' u []) (Finsupp.single pref₀₀ 1) +
            ((-1 : ℤ) ^ (l1Dist prev' u - 1)) •
              compVec prev' (Finsupp.single [] 1) (dSingle ε prev' pref₀₀) := by
          simpa [hp0_eq] using dSingle_append_cons hst_p00 hst_pu
        have h1 : dVec ε b (hStepTop a0 ε b pref) =
            (∑ δ ∈ Finset.Ioo prev' b,
              Finsupp.single (pref₀ ++ [δ]) (sgnCube prev' u b * sgnCube prev' δ b)) +
            (sgnCube prev' u b * (-1 : ℤ) ^ (l1Dist prev' b - 1)) •
              compVec prev' (Finsupp.single [] 1) (dSingle ε prev' pref₀₀) := by
          rw [htop_eq, hprev_eq, dVec_single, hd_p0_b, smul_add, smul_smul]
          congr 1
          rw [dSingle_nil, map_sum, LinearMap.sum_apply, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro δ _
          rw [compVec_single, mul_one, Finsupp.smul_single]
          simp [hp0_eq]
        have h2' : hStep a0 ε b (dSingle ε b pref) =
            (∑ δ ∈ Finset.Ioo prev' u,
              Finsupp.single (pref₀ ++ [δ]) (sgnCube prev' δ u * sgnCube δ u b)) +
            (((-1 : ℤ) ^ (l1Dist prev' u - 1)) * sgnCube prev' u b) •
              compVec prev' (Finsupp.single [] 1) (dSingle ε prev' pref₀₀) := by
          rw [hd_pref_B, hd_p0_u, map_add, map_zsmul, map_add, map_zsmul]
          congr 1
          · rw [dSingle_nil, map_sum, LinearMap.sum_apply, map_sum, map_sum]
            apply Finset.sum_congr rfl; intro δ hδ
            rw [compVec_single, mul_one, compVec_single, one_mul, hStep_single]
            have hδ_lt : δ < u := (Finset.mem_Ioo.mp hδ).2
            have hδ0 : δ a0 = 0 :=
              le_antisymm (by simpa [hu0] using le_of_lt hδ_lt a0) (Fin.zero_le _)
            have hall_pδ : ∀ x ∈ pref₀ ++ [δ], x a0 = 0 := by
              intro x hx; rcases List.mem_append.mp hx with h1 | h2
              · exact hpref₀_0 x h1
              · simp at h2; subst h2; exact hδ0
            have hstep := hstep_append_u (pref₀ ++ [δ]) hall_pδ
            have happ : pref₀₀ ++ prev' :: [δ] ++ u :: [] = (pref₀ ++ [δ]) ++ [u] := by
              simp [hp0_eq, List.append_assoc]
            rw [happ, hstep, List.getLastD_concat, Finsupp.smul_single, smul_eq_mul]
          · rw [← Finsupp.sum_single (dSingle ε prev' pref₀₀)]
            simp only [Finsupp.sum, map_sum]
            rw [Finset.smul_sum]
            conv_rhs => rw [mul_comm, ← smul_smul, Finset.smul_sum, Finset.smul_sum]
            apply Finset.sum_congr rfl; intro m0 hm0
            rw [compVec_single, one_mul, compVec_single, one_mul, hStep_single]
            have hst_m0 := validVec_dSingle hst_p00 m0 hm0
            have hall_m0p : ∀ x ∈ m0 ++ [prev'], x a0 = 0 := by
              intro x hx; rcases List.mem_append.mp hx with h1 | h2
              · have hx_le : x ≤ prev' := le_of_lt
                  ((List.pairwise_append.mp
                    (List.pairwise_cons.mp hst_m0).2).2.2 x h1 prev' (by simp))
                exact le_antisymm (by simpa [hprev0] using hx_le a0) (Fin.zero_le _)
              · simp at h2; subst h2; exact hprev0
            have hstep := hstep_append_u (m0 ++ [prev']) hall_m0p
            have happ : m0 ++ prev' :: [] ++ u :: [] = (m0 ++ [prev']) ++ [u] := by
              simp [List.append_assoc]
            rw [happ, hstep, List.getLastD_concat, Finsupp.smul_single, Finsupp.smul_single,
              Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              smul_eq_mul]
            congr 1; ring
        have htail_cancel :
            (sgnCube prev' u b * (-1 : ℤ) ^ (l1Dist prev' b - 1)) •
              compVec prev' (Finsupp.single [] 1) (dSingle ε prev' pref₀₀) +
            (((-1 : ℤ) ^ (l1Dist prev' u - 1)) * sgnCube prev' u b) •
              compVec prev' (Finsupp.single [] 1) (dSingle ε prev' pref₀₀) = 0 := by
          have hl1 : l1Dist prev' u + 1 = l1Dist prev' b :=
            l1Dist_to_unflipBit (le_of_lt hprev_lt_b) hprev0 hb1
          have hpos : 1 ≤ l1Dist prev' u := l1Dist_pos_of_lt hprev_lt_u
          have hexp : l1Dist prev' b - 1 = (l1Dist prev' u - 1) + 1 := by omega
          rw [hexp, pow_succ, mul_neg_one, ← add_smul]
          have : sgnCube prev' u b * -(-1 : ℤ) ^ (l1Dist prev' u - 1) +
              (-1 : ℤ) ^ (l1Dist prev' u - 1) * sgnCube prev' u b = 0 := by ring
          rw [this, zero_smul]
        have hsum_eq : Finsupp.single pref 1 -
            (dVec ε b (hStepTop a0 ε b pref) + hStep a0 ε b (dSingle ε b pref)) =
            -(∑ δ ∈ (Finset.Ioo prev' b).filter (fun δ => δ a0 = 1),
              Finsupp.single (pref₀ ++ [δ]) (sgnCube prev' u b * sgnCube prev' δ b)) := by
          rw [h1, h2', hp_eq]
          have hu_mem : u ∈ Finset.Ioo prev' b := Finset.mem_Ioo.mpr ⟨hprev_lt_u, hu_lt⟩
          rw [← Finset.add_sum_erase _ _ hu_mem]
          have hsplit_er : (Finset.Ioo prev' b).erase u =
              Finset.Ioo prev' u ∪ (Finset.Ioo prev' b).filter (fun δ => δ a0 = 1) := by
            ext δ; simp only [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hδu, h1, h2⟩
              rcases fin2_eq_zero_or_one (δ a0) with h0 | h1'
              · exact Or.inl ⟨h1, lt_unflipBit_of_zero_ne (le_of_lt h2) h0 hδu⟩
              · exact Or.inr ⟨⟨h1, h2⟩, h1'⟩
            · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h1'⟩)
              · exact ⟨ne_of_lt h2, h1, lt_trans h2 hu_lt⟩
              · exact ⟨fun e => by rw [e, hu0] at h1'; exact absurd h1' (by decide), h1, h2⟩
          have hdisj : Disjoint (Finset.Ioo prev' u)
              ((Finset.Ioo prev' b).filter (fun δ => δ a0 = 1)) := by
            rw [Finset.disjoint_left]; intro δ hδ1 hδ2
            have hδu := (Finset.mem_Ioo.mp hδ1).2
            have h1' := (Finset.mem_filter.mp hδ2).2
            have h0 : (1 : Fin 2) ≤ 0 := by simpa [h1', hu0] using le_of_lt hδu a0
            exact absurd h0 (by decide)
          rw [hsplit_er, Finset.sum_union hdisj, sgnCube_sq]
          have hcancel : (∑ δ ∈ Finset.Ioo prev' u,
                Finsupp.single (pref₀ ++ [δ]) (sgnCube prev' u b * sgnCube prev' δ b)) +
              (∑ δ ∈ Finset.Ioo prev' u,
                Finsupp.single (pref₀ ++ [δ]) (sgnCube prev' δ u * sgnCube δ u b)) = 0 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_eq_zero; intro δ hδ
            have hδ' := Finset.mem_Ioo.mp hδ
            rw [← Finsupp.single_add,
              sgnCube_unflip_cancel (le_of_lt hδ'.1) (le_of_lt hδ'.2) (le_of_lt hu_lt) hu_l1,
              Finsupp.single_zero]
          have hrearr : ∀ (A B C D E F : ChainVec n), B + D = 0 → E + F = 0 →
              A - ((A + (B + C) + E) + (D + F)) = -C := by
            intro A B C D E F hBD hEF
            calc A - ((A + (B + C) + E) + (D + F)) = -(B + D) - (E + F) - C := by abel
            _ = -C := by rw [hBD, hEF]; abel
          exact hrearr _ _ _ _ _ _ hcancel htail_cancel
        rw [hsum_eq, Finsupp.support_neg]
        intro m hm
        have hmem := Finsupp.support_finsetSum hm
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨δ, hδ, hmδ⟩ := hmem
        have hm_eq : m = pref₀ ++ [δ] := Finset.mem_singleton.mp (Finsupp.support_single_subset hmδ)
        subst hm_eq
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hδ
        have hfav : firstAVert a0 b (pref₀ ++ [δ]) = δ :=
          firstAVert_of_pref_cons hpref₀_0 hδ.2
        unfold weightA; rw [hfav]
        exact l1Dist_lt_of_lt (le_trans (le_of_lt (strictChain_lt_endpoints hst_p00))
          (le_of_lt hδ.1.1)) hδ.1.2
    · -- CASE C2: last ≠ u (so last < u)!
      have htop0 : hStepTop a0 ε b pref = 0 := by
        unfold hStepTop; rw [if_neg]; rintro ⟨_, h2⟩; exact hlast_u (hlast_get.symm.trans h2)
      have hlast_lt_u : last < u := lt_unflipBit_of_zero_ne (le_of_lt hlast_lt_b) hlast0 hlast_u
      have hpart2_zero : hStep a0 ε b (compVec last (Finsupp.single [] 1)
        (dSingle ε last pref₀)) = 0 := by
        rw [← Finsupp.sum_single (dSingle ε last pref₀)]
        simp only [Finsupp.sum, map_sum]
        apply Finset.sum_eq_zero; intro m0 hm0
        rw [compVec_single, one_mul, hStep_single]
        have hst_m0 := validVec_dSingle hst_p0 m0 hm0
        have hall_m0l : ∀ x ∈ m0 ++ [last], x a0 = 0 := by
          intro x hx; rcases List.mem_append.mp hx with h1 | h2
          · have hx_le : x ≤ last := le_of_lt
              ((List.pairwise_append.mp (List.pairwise_cons.mp hst_m0).2).2.2 x h1 last (by simp))
            exact le_antisymm (by simpa [hlast0] using hx_le a0) (Fin.zero_le _)
          · simp at h2; subst h2; exact hlast0
        have hpr : prefA a0 (m0 ++ [last]) = m0 ++ [last] ∧ restA a0 (m0 ++ [last]) = [] := by
          have hp : prefA a0 (m0 ++ [last]) = m0 ++ [last] := by
            unfold prefA; rw [List.takeWhile_eq_self_iff]
            exact fun x hx => decide_eq_true (hall_m0l x hx)
          have hr : restA a0 (m0 ++ [last]) = [] := by
            have := prefA_append_restA a0 (m0 ++ [last]); rw [hp] at this; simpa using this
          exact ⟨hp, hr⟩
        simp [hStepSingle, hpr.2, hpr.1, hStepTop, hlast_u, u]
      have hpart1 : hStep a0 ε b (compVec last (dSingle last b []) (Finsupp.single pref₀ 1)) =
          Finsupp.single pref 1 +
          ∑ δ ∈ (Finset.Ioo last b).filter (fun δ => δ a0 = 1),
            sgnCube last δ b • hStepSingle a0 ε b (pref ++ [δ]) := by
        rw [dSingle_nil, map_sum, LinearMap.sum_apply, map_sum]
        have hu_mem : u ∈ Finset.Ioo last b := Finset.mem_Ioo.mpr ⟨hlast_lt_u, hu_lt⟩
        rw [← Finset.add_sum_erase _ _ hu_mem]
        congr 1
        · rw [compVec_single, mul_one, hStep_single]
          have happ : pref₀ ++ last :: [u] = pref ++ [u] := by simp [hp_eq]
          rw [happ]
          have hall_pu : ∀ x ∈ pref ++ [u], x a0 = 0 := by
            intro x hx; rcases List.mem_append.mp hx with h1 | h2
            · exact hall0 x h1
            · simp at h2; subst h2; exact hu0
          have hpr : prefA a0 (pref ++ [u]) = pref ++ [u] ∧ restA a0 (pref ++ [u]) = [] := by
            have hp : prefA a0 (pref ++ [u]) = pref ++ [u] := by
              unfold prefA; rw [List.takeWhile_eq_self_iff]
              exact fun x hx => decide_eq_true (hall_pu x hx)
            have hr : restA a0 (pref ++ [u]) = [] := by
              have := prefA_append_restA a0 (pref ++ [u]); rw [hp] at this; simpa using this
            exact ⟨hp, hr⟩
          simp only [hStepSingle, hpr.2, hpr.1, hStepTop, ne_eq, List.append_eq_nil_iff,
            List.cons_ne_self, and_false, not_false_eq_true, List.getLastD_concat, true_and,
            ↓reduceIte, List.dropLast_concat, hlast_get, Finsupp.smul_single, smul_eq_mul,
            sgnCube_sq, u]
        · have hsub_f : (Finset.Ioo last b).filter (fun δ => δ a0 = 1) ⊆
              (Finset.Ioo last b).erase u := by
            intro δ hδ
            simp only [Finset.mem_filter, Finset.mem_erase] at hδ ⊢
            exact ⟨fun e => by rw [e, hu0] at hδ; exact absurd hδ.2 (by decide), hδ.1⟩
          symm
          rw [Finset.sum_subset hsub_f]
          · apply Finset.sum_congr rfl; intro δ _
            rw [compVec_single, mul_one, hStep_single]
            have happ : pref₀ ++ last :: [δ] = pref ++ [δ] := by simp [hp_eq]
            rw [happ]
          · intro δ hδ hnot
            simp only [Finset.mem_erase, Finset.mem_Ioo] at hδ
            simp only [Finset.mem_filter, Finset.mem_Ioo, not_and] at hnot
            have hδ0 : δ a0 = 0 := by
              rcases fin2_eq_zero_or_one (δ a0) with h0 | h1
              · exact h0
              · exact absurd h1 (hnot hδ.2)
            have hall_pδ : ∀ x ∈ pref ++ [δ], x a0 = 0 := by
              intro x hx; rcases List.mem_append.mp hx with h1 | h2
              · exact hall0 x h1
              · simp at h2; subst h2; exact hδ0
            have hpr : prefA a0 (pref ++ [δ]) = pref ++ [δ] ∧ restA a0 (pref ++ [δ]) = [] := by
              have hp : prefA a0 (pref ++ [δ]) = pref ++ [δ] := by
                unfold prefA; rw [List.takeWhile_eq_self_iff]
                exact fun x hx => decide_eq_true (hall_pδ x hx)
              have hr : restA a0 (pref ++ [δ]) = [] := by
                have := prefA_append_restA a0 (pref ++ [δ]); rw [hp] at this; simpa using this
              exact ⟨hp, hr⟩
            simp [hStepSingle, hpr.2, hpr.1, hStepTop, hδ.1, u]
      have hsum_eq : Finsupp.single pref 1 -
          (dVec ε b (hStepTop a0 ε b pref) + hStep a0 ε b (dSingle ε b pref)) =
          -(∑ δ ∈ (Finset.Ioo last b).filter (fun δ => δ a0 = 1),
            sgnCube last δ b • hStepSingle a0 ε b (pref ++ [δ])) := by
        rw [htop0, map_zero, zero_add, hd_pref, map_add, map_zsmul, hpart2_zero, smul_zero,
          add_zero, hpart1]
        abel
      rw [hsum_eq, Finsupp.support_neg]
      intro m hm
      have hmem := Finsupp.support_finsetSum hm
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨δ, hδ, hmδ⟩ := hmem
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hδ
      have hmδ' : m ∈ (hStepSingle a0 ε b (pref ++ [δ])).support :=
        Finsupp.support_smul hmδ
      have hpr := prefA_append_cons (pref := pref) (suff := []) hall0 hδ.2
      simp only [hStepSingle, hpr.2, hpr.1] at hmδ'
      have hmδ'' : m ∈ (compVec δ (Finsupp.single [] 1) (hStepTop a0 ε δ pref)).support :=
        Finsupp.support_smul hmδ'
      unfold hStepTop at hmδ''
      split_ifs at hmδ'' with htop_c
      · rw [compVec_single, one_mul] at hmδ''
        have hm_eq : m = pref.dropLast ++ [δ] :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hmδ'')
        subst hm_eq
        have hdl0 : ∀ x ∈ pref.dropLast, x a0 = 0 := fun x hx =>
          hall0 x ((List.dropLast_sublist pref).subset hx)
        have hfav : firstAVert a0 b (pref.dropLast ++ [δ]) = δ :=
          firstAVert_of_pref_cons hdl0 hδ.2
        unfold weightA; rw [hfav]
        exact l1Dist_lt_of_lt (le_trans (le_of_lt (strictChain_lt_endpoints hst_p0))
          (le_of_lt hδ.1.1)) hδ.1.2
      · simp at hmδ''

noncomputable def PStep {n : ℕ} (a0 : Fin n) (ε ε' : Fin n → Fin 2) :
    ChainVec n →ₗ[ℤ] ChainVec n :=
  LinearMap.id - (dVec ε ε' ∘ₗ hStep a0 ε ε' + hStep a0 ε ε' ∘ₗ dVec ε ε')

lemma PStep_apply {n : ℕ} (a0 : Fin n) (ε ε' : Fin n → Fin 2) (v : ChainVec n) :
    PStep a0 ε ε' v = v - (dVec ε ε' (hStep a0 ε ε' v) + hStep a0 ε ε' (dVec ε ε' v)) := rfl

lemma PStep_valid {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {v : ChainVec n}
    (hv : ValidVec ε ε' v) : ValidVec ε ε' (PStep a0 ε ε' v) := by
  rw [PStep_apply]
  exact validVec_sub hv (validVec_add (validVec_dVec (hStep_valid hv)) (hStep_valid
    (validVec_dVec hv)))

lemma PStep_homogLen {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {r : ℕ} {v : ChainVec n}
    (hh : HomogLen r v) : HomogLen r (PStep a0 ε ε' v) := by
  rw [PStep_apply]
  refine homogLen_sub hh (homogLen_add ?_ ?_)
  · by_cases hr : r = 0
    · subst hr
      have h0 : hStep a0 ε ε' v = 0 := by
        rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
        apply Finset.sum_eq_zero; intro m hm
        have hm0 : m = [] := List.eq_nil_of_length_eq_zero (hh m hm)
        subst hm0; rw [hStep_single, hStepSingle_nil, smul_zero]
      rw [h0, map_zero]; exact homogLen_zero _
    · have h1 := homogLen_dVec (ε := ε) (ε' := ε') (hStep_homogLen (a0 := a0) (ε := ε) (ε' :=
        ε') hh)
      have heq : r - 1 + 1 = r := by omega
      rwa [heq] at h1
  · have h1 := hStep_homogLen (a0 := a0) (ε := ε) (ε' := ε') (homogLen_dVec (ε := ε) (ε' := ε') hh)
    simpa using h1

lemma dVec_PStep {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {v : ChainVec n}
    (hv : ValidVec ε ε' v) :
    dVec ε ε' (PStep a0 ε ε' v) = PStep a0 ε ε' (dVec ε ε' v) := by
  rw [PStep_apply, PStep_apply, map_sub, map_add, dVec_dVec (hStep_valid hv), dVec_dVec hv,
    map_zero, zero_add, add_zero]

lemma augVec_PStep_of_deg_zero {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {v : ChainVec n}
    (h2 : 2 ≤ l1Dist ε ε') (hv : ValidVec ε ε' v) (hh : HomogLen (l1Dist ε ε' - 1) v) :
    augVec (PStep a0 ε ε' v) = augVec v := by
  rw [PStep_apply, map_sub, map_add]
  have hdv : dVec ε ε' v = 0 := by
    rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero; intro m hm
    rw [dVec_single, dSingle_eq_zero_of_max (hv m hm) (by have := hh m hm; omega), smul_zero]
  rw [hdv, map_zero, map_zero, add_zero]
  have hh_hs : HomogLen (l1Dist ε ε' - 2) (hStep a0 ε ε' v) := by
    have := hStep_homogLen (a0 := a0) (ε := ε) (ε' := ε') hh
    have heq : l1Dist ε ε' - 1 - 1 = l1Dist ε ε' - 2 := by omega
    rwa [heq] at this
  rw [augVec_dVec_of_deg_one (hStep_valid hv) hh_hs h2, sub_zero]

lemma PStep_single_nil {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2}
    (h2 : 2 ≤ l1Dist ε ε') (hεε' : ε ≤ ε') (hε0 : ε a0 = 0) (hε'1 : ε' a0 = 1) :
    PStep a0 ε ε' (Finsupp.single [] 1) = 0 := by
  rw [PStep_apply, hStep_single, hStepSingle_nil, smul_zero, map_zero, zero_add,
    dVec_single, one_smul, hStep_dSingle_nil_eq_self h2 hεε' hε0 hε'1, sub_self]

lemma PStep_single_W1 {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {suff : List (Fin n → Fin 2)}
    (hε0 : ε a0 = 0) (hsuff : IsStrictChain (flipBit ε a0) ε' suff) :
    PStep a0 ε ε' (Finsupp.single (flipBit ε a0 :: suff) 1) =
      Finsupp.single (flipBit ε a0 :: suff) 1 := by
  let ε₁ := flipBit ε a0
  have h1 : IsStrictChain ε ε₁ [] := by simp [IsStrictChain]; exact lt_flipBit hε0
  have hl1 : l1Dist ε ε₁ = 1 := l1Dist_flipBit hε0
  have hd_nil : dSingle ε ε₁ [] = 0 := dSingle_eq_zero_of_max h1 (by simp [hl1])
  rw [PStep_apply, hStep_single, hStepSingle_W1 hε0 (by simp), smul_zero, map_zero, zero_add,
    dVec_single, one_smul]
  have hd_eq : dSingle ε ε' (ε₁ :: suff) =
    compVec ε₁ (dSingle ε₁ ε' suff) (Finsupp.single [] 1) := by
    have := dSingle_append_cons h1 hsuff
    simpa [hd_nil] using this
  rw [hd_eq]
  have hstep0 : hStep a0 ε ε' (compVec ε₁ (dSingle ε₁ ε' suff) (Finsupp.single [] 1)) = 0 := by
    rw [← Finsupp.sum_single (dSingle ε₁ ε' suff)]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero; intro m2 _
    rw [compVec_single, mul_one, List.nil_append, hStep_single,
      hStepSingle_W1 hε0 (by simp [ε₁]), smul_zero]
  rw [hstep0, sub_zero]

lemma weightA_eq_one_iff {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2}
    {mid : List (Fin n → Fin 2)} (h2 : 2 ≤ l1Dist ε ε') (hε0 : ε a0 = 0) (hε'1 : ε' a0 = 1)
    (hmid : IsStrictChain ε ε' mid) (hw : weightA a0 ε ε' mid = 1) :
    ∃ suff, mid = flipBit ε a0 :: suff ∧ IsStrictChain (flipBit ε a0) ε' suff := by
  cases hrest : restA a0 mid with
  | nil =>
    have : weightA a0 ε ε' mid = l1Dist ε ε' := by simp [weightA, firstAVert, hrest]
    omega
  | cons b suff =>
    have hb1 : b a0 = 1 := head_restA_one hrest
    have hsp : mid = prefA a0 mid ++ b :: suff := by rw [← hrest, prefA_append_restA]
    have hsub1 : (ε :: (prefA a0 mid ++ [b])).Sublist (ε :: (mid ++ [ε'])) := by
      have h1 : (ε :: (prefA a0 mid ++ [b])).Sublist
          (ε :: ((prefA a0 mid ++ b :: suff) ++ [ε'])) := by
        apply List.Sublist.cons_cons; rw [List.append_assoc]
        exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
      rwa [← hsp] at h1
    have hsub2 : (b :: (suff ++ [ε'])).Sublist (ε :: (mid ++ [ε'])) := by
      rw [hsp, List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
    have hst1 : IsStrictChain ε b (prefA a0 mid) := hmid.sublist hsub1
    have hst2 : IsStrictChain b ε' suff := hmid.sublist hsub2
    have hεb : ε ≤ b := le_of_lt (strictChain_lt_endpoints hst1)
    have hl1_b : l1Dist ε b = 1 := by simpa [weightA, firstAVert, hrest] using hw
    have hb_eq : b = flipBit ε a0 := by
      have hS : (Finset.univ.filter fun i : Fin n => ε i < b i) = {a0} := by
        have ha0_mem : a0 ∈ Finset.univ.filter (fun i : Fin n => ε i < b i) := by
          simp [hε0, hb1]
        exact Finset.eq_singleton_iff_unique_mem.mpr ⟨ha0_mem, fun i hi => by
          by_contra hne
          have hsub : ({a0, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => ε j < b j) := by
            intro j hj; simp at hj; rcases hj with rfl | rfl <;> assumption
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hne)] at hcard
          change (Finset.univ.filter (fun j => ε j < b j)).card = 1 at hl1_b
          omega⟩
      funext i
      by_cases hi : i = a0
      · subst hi; simp [flipBit, hb1]
      · simp only [flipBit, Function.update_of_ne hi]
        have hnotlt : ¬ (ε i < b i) := by
          intro hlt
          have hmem : i ∈ Finset.univ.filter (fun j : Fin n => ε j < b j) := by simp [hlt]
          rw [hS, Finset.mem_singleton] at hmem
          exact hi hmem
        exact (le_antisymm (hεb i) (not_lt.mp hnotlt)).symm
    subst hb_eq
    have hp_nil : prefA a0 mid = [] := by
      have hle := strictChain_len_le_l1Dist (prefA a0 mid) ε (flipBit ε a0) hst1
      have : (prefA a0 mid).length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero this
    rw [hp_nil, List.nil_append] at hsp
    exact ⟨suff, hsp, hst2⟩

lemma PStep_single_W_drop {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2}
    {mid : List (Fin n → Fin 2)} (hε0 : ε a0 = 0) (hε'1 : ε' a0 = 1)
    (hmid : IsStrictChain ε ε' mid) (hw : 2 ≤ weightA a0 ε ε' mid) :
    ∀ m ∈ (PStep a0 ε ε' (Finsupp.single mid 1)).support,
      weightA a0 ε ε' m < weightA a0 ε ε' mid := by
  cases hrest : restA a0 mid with
  | nil =>
    have hp : prefA a0 mid = mid := by
      have := prefA_append_restA a0 mid; rw [hrest, List.append_nil] at this; exact this
    have hall0 : ∀ x ∈ mid, x a0 = 0 := fun x hx => mem_prefA_zero (hp ▸ hx)
    have h2 : 2 ≤ l1Dist ε ε' := by simpa [weightA, firstAVert, hrest] using hw
    have hw_eq : weightA a0 ε ε' mid = l1Dist ε ε' := by simp [weightA, firstAVert, hrest]
    rw [hw_eq, PStep_apply, hStep_single, one_smul, dVec_single, one_smul]
    simp only [hStepSingle, hrest, hp]
    exact hStepTop_W_drop h2 hε0 hε'1 hmid hall0
  | cons b suff =>
    let pref := prefA a0 mid
    have hb1 : b a0 = 1 := head_restA_one hrest
    have hsp : mid = pref ++ b :: suff := by rw [← hrest, prefA_append_restA]
    have hall0 : ∀ x ∈ pref, x a0 = 0 := fun x hx => mem_prefA_zero hx
    have hsub1 : (ε :: (pref ++ [b])).Sublist (ε :: (mid ++ [ε'])) := by
      have h1 : (ε :: (pref ++ [b])).Sublist (ε :: ((pref ++ b :: suff) ++ [ε'])) := by
        apply List.Sublist.cons_cons; rw [List.append_assoc]
        exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
      rwa [← hsp] at h1
    have hsub2 : (b :: (suff ++ [ε'])).Sublist (ε :: (mid ++ [ε'])) := by
      rw [hsp, List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
    have hst1 : IsStrictChain ε b pref := hmid.sublist hsub1
    have hst2 : IsStrictChain b ε' suff := hmid.sublist hsub2
    have h2b : 2 ≤ l1Dist ε b := by simpa [weightA, firstAVert, hrest] using hw
    have hw_eq : weightA a0 ε ε' mid = l1Dist ε b := by simp [weightA, firstAVert, hrest]
    let sdeg := l1Dist b ε' - (suff.length + 1)
    have hP_eq : PStep a0 ε ε' (Finsupp.single mid 1) =
        compVec b (Finsupp.single suff 1)
          (Finsupp.single pref 1 -
            (dVec ε b (hStepTop a0 ε b pref) + hStep a0 ε b (dSingle ε b pref))) := by
      rw [PStep_apply, hStep_single, one_smul, dVec_single, one_smul]
      simp only [hStepSingle, hrest]
      have hcomp_mid : Finsupp.single mid (1 : ℤ) =
          compVec b (Finsupp.single suff 1) (Finsupp.single pref 1) := by
        simp [compVec_single, hsp]
      have hd_mid : dSingle ε ε' mid =
          compVec b (dSingle b ε' suff) (Finsupp.single pref 1) +
          ((-1 : ℤ) ^ sdeg) • compVec b (Finsupp.single suff 1) (dSingle ε b pref) := by
        simpa [hsp, sdeg] using dSingle_append_cons hst1 hst2
      have hd_hstep : dVec ε ε' (((-1 : ℤ) ^ sdeg) •
            compVec b (Finsupp.single suff 1) (hStepTop a0 ε b pref)) =
          ((-1 : ℤ) ^ sdeg) • compVec b (dSingle b ε' suff) (hStepTop a0 ε b pref) +
          compVec b (Finsupp.single suff 1) (dVec ε b (hStepTop a0 ε b pref)) := by
        rw [map_zsmul, dVec_compVec (validVec_single hst2 1) (hStepTop_valid hst1)
          (homogLen_single suff 1), dVec_single, one_smul, smul_add, smul_smul]
        have hsq : ((-1 : ℤ) ^ sdeg) * ((-1 : ℤ) ^ sdeg) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        simp only [sdeg] at hsq ⊢
        rw [hsq, one_smul]
      have hstep_d1 : hStep a0 ε ε' (compVec b (dSingle b ε' suff) (Finsupp.single pref 1)) =
          -((-1 : ℤ) ^ sdeg) • compVec b (dSingle b ε' suff) (hStepTop a0 ε b pref) := by
        by_cases hmax : suff.length + 1 = l1Dist b ε'
        · rw [dSingle_eq_zero_of_max hst2 hmax]
          simp
        · have hs_le := strictChain_len_le_l1Dist suff b ε' hst2
          have hs_pos : 1 ≤ sdeg := by dsimp [sdeg]; omega
          rw [← Finsupp.sum_single (dSingle b ε' suff)]
          simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro suff' hsuff'
          have hlen' : suff'.length = suff.length + 1 := homogLen_dSingle b ε' suff suff' hsuff'
          rw [compVec_single, mul_one, hStep_single]
          have hpr' := prefA_append_cons (suff := suff') hall0 hb1
          simp only [hStepSingle, hpr'.2, hpr'.1]
          have hexp : sdeg = (l1Dist b ε' - (suff'.length + 1)) + 1 := by
            dsimp [sdeg]; omega
          have hcomp_z : compVec b (Finsupp.single suff' ((dSingle b ε' suff) suff'))
              (hStepTop a0 ε b pref) =
              (dSingle b ε' suff) suff' • compVec b (Finsupp.single suff' 1)
                (hStepTop a0 ε b pref) := by
            rw [show Finsupp.single suff' ((dSingle b ε' suff) suff') =
              (dSingle b ε' suff) suff' • Finsupp.single suff' 1 by simp, map_zsmul,
              LinearMap.smul_apply]
          rw [hcomp_z, hexp, pow_succ, mul_neg_one, neg_neg, smul_comm]
      have hstep_d2 : hStep a0 ε ε'
            (((-1 : ℤ) ^ sdeg) • compVec b (Finsupp.single suff 1) (dSingle ε b pref)) =
          compVec b (Finsupp.single suff 1) (hStep a0 ε b (dSingle ε b pref)) := by
        rw [map_zsmul, hStep_compVec_right hb1 hst2 (validVec_dSingle hst1), smul_smul]
        have hsq : ((-1 : ℤ) ^ sdeg) * ((-1 : ℤ) ^ sdeg) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        simp only [sdeg] at hsq ⊢
        rw [hsq, one_smul]
      rw [hd_mid, map_add, hstep_d1, hstep_d2]
      have hcomp_sub : compVec b (Finsupp.single suff 1)
          (Finsupp.single pref 1 -
            (dVec ε b (hStepTop a0 ε b pref) + hStep a0 ε b (dSingle ε b pref))) =
          Finsupp.single mid 1 -
            (compVec b (Finsupp.single suff 1) (dVec ε b (hStepTop a0 ε b pref)) +
             compVec b (Finsupp.single suff 1) (hStep a0 ε b (dSingle ε b pref))) := by
        rw [map_sub, map_add, hcomp_mid]
      rw [hcomp_sub]
      change Finsupp.single mid 1 -
          (dVec ε ε' (((-1 : ℤ) ^ sdeg) •
              compVec b (Finsupp.single suff 1) (hStepTop a0 ε b pref)) +
            (-((-1 : ℤ) ^ sdeg) • compVec b (dSingle b ε' suff) (hStepTop a0 ε b pref) +
              compVec b (Finsupp.single suff 1) (hStep a0 ε b (dSingle ε b pref)))) = _
      rw [hd_hstep, neg_smul]
      abel
    rw [hw_eq, hP_eq]
    intro m hm
    let w := Finsupp.single pref 1 -
      (dVec ε b (hStepTop a0 ε b pref) + hStep a0 ε b (dSingle ε b pref))
    change m ∈ (compVec b (Finsupp.single suff 1) w).support at hm
    rw [← Finsupp.sum_single w, Finsupp.sum, map_sum] at hm
    have hmem := Finsupp.support_finsetSum hm
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨m1, hm1, hmm1⟩ := hmem
    rw [compVec_single, one_mul] at hmm1
    have hm_eq : m = m1 ++ b :: suff := Finset.mem_singleton.mp (Finsupp.support_single_subset hmm1)
    subst hm_eq
    have hw1 : weightA a0 ε b m1 < l1Dist ε b := hStepTop_W_drop h2b hε0 hb1 hst1 hall0 m1 hm1
    cases hr1 : restA a0 m1 with
    | nil =>
      have : weightA a0 ε b m1 = l1Dist ε b := by simp [weightA, firstAVert, hr1]
      omega
    | cons c t1 =>
      have hc1 : c a0 = 1 := head_restA_one hr1
      have hsp1 : m1 = prefA a0 m1 ++ c :: t1 := by rw [← hr1, prefA_append_restA]
      have hfav : firstAVert a0 ε' (m1 ++ b :: suff) = c := by
        rw [hsp1, List.append_assoc, List.cons_append]
        exact firstAVert_of_pref_cons (fun x hx => mem_prefA_zero hx) hc1
      have hfav_b : firstAVert a0 b m1 = c := by simp [firstAVert, hr1]
      unfold weightA at hw1 ⊢
      rw [hfav, ← hfav_b]; exact hw1

lemma weightA_le_l1Dist {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {mid : List (Fin n → Fin 2)}
    (h : IsStrictChain ε ε' mid) : weightA a0 ε ε' mid ≤ l1Dist ε ε' := by
  unfold weightA firstAVert
  cases hrest : restA a0 mid with
  | nil => exact le_rfl
  | cons b suff =>
    have hb_mem : b ∈ mid := by
      have := prefA_append_restA a0 mid; rw [hrest] at this; rw [← this]; simp
    have hpw := List.pairwise_cons.mp h
    have hεb : ε ≤ b := le_of_lt (hpw.1 b (List.mem_append_left _ hb_mem))
    have hbε' : b < ε' := (List.pairwise_append.mp hpw.2).2.2 b hb_mem ε' (by simp)
    exact le_of_lt (l1Dist_lt_of_lt hεb hbε')

lemma weightA_pos {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {mid : List (Fin n → Fin 2)}
    (h : IsStrictChain ε ε' mid) : 1 ≤ weightA a0 ε ε' mid := by
  unfold weightA firstAVert
  cases hrest : restA a0 mid with
  | nil => exact l1Dist_pos_of_lt (strictChain_lt_endpoints h)
  | cons b suff =>
    have hb_mem : b ∈ mid := by
      have := prefA_append_restA a0 mid; rw [hrest] at this; rw [← this]; simp
    exact l1Dist_pos_of_lt ((List.pairwise_cons.mp h).1 b (List.mem_append_left _ hb_mem))

lemma PStep_pow_W_bound {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2}
    (h2 : 2 ≤ l1Dist ε ε') (hε0 : ε a0 = 0) (hε'1 : ε' a0 = 1) :
    ∀ (t W : ℕ) (v : ChainVec n),
      ValidVec ε ε' v →
      (∀ m ∈ v.support, weightA a0 ε ε' m ≤ W) →
      ValidVec ε ε' (((PStep a0 ε ε') ^ t) v) ∧
      (∀ m ∈ (((PStep a0 ε ε') ^ t) v).support, weightA a0 ε ε' m ≤ max 1 (W - t))
  | 0, W, v, hv, hW => ⟨hv, fun m hm => le_trans (hW m hm) (le_max_right _ _)⟩
  | t + 1, W, v, hv, hW => by
    have ⟨hv1, hW1⟩ : ValidVec ε ε' (PStep a0 ε ε' v) ∧
        ∀ m ∈ (PStep a0 ε ε' v).support, weightA a0 ε ε' m ≤ max 1 (W - 1) := by
      refine ⟨PStep_valid hv, ?_⟩
      intro m hm
      rw [← Finsupp.sum_single v, Finsupp.sum, map_sum] at hm
      have hmem := Finsupp.support_finsetSum hm
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨m0, hm0, hmm0⟩ := hmem
      rw [show Finsupp.single m0 (v m0) = v m0 • Finsupp.single m0 1 by simp, map_zsmul] at hmm0
      have hmm0' : m ∈ (PStep a0 ε ε' (Finsupp.single m0 1)).support := Finsupp.support_smul hmm0
      have hst0 := hv m0 hm0
      have hw0_pos := weightA_pos (a0 := a0) hst0
      have hw0_le := hW m0 hm0
      by_cases hw1 : weightA a0 ε ε' m0 = 1
      · obtain ⟨suff, rfl, hsuff⟩ := weightA_eq_one_iff h2 hε0 hε'1 hst0 hw1
        rw [PStep_single_W1 hε0 hsuff] at hmm0'
        have hm_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hmm0')
        subst hm_eq; rw [hw1]; exact le_max_left _ _
      · have hw2 : 2 ≤ weightA a0 ε ε' m0 := by omega
        have hdrop := PStep_single_W_drop hε0 hε'1 hst0 hw2 m hmm0'
        have : weightA a0 ε ε' m ≤ W - 1 := by omega
        exact le_trans this (le_max_right _ _)
    have hstep : ((PStep a0 ε ε') ^ (t + 1)) v = ((PStep a0 ε ε') ^ t) (PStep a0 ε ε' v) := by
      rw [pow_succ, Module.End.mul_apply]
    rw [hstep]
    have ⟨hv2, hW2⟩ := PStep_pow_W_bound h2 hε0 hε'1 t (max 1 (W - 1)) (PStep a0 ε ε' v) hv1 hW1
    refine ⟨hv2, fun m hm => le_trans (hW2 m hm) ?_⟩
    omega

lemma PStep_pow_valid {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} :
    ∀ (t : ℕ) {v : ChainVec n}, ValidVec ε ε' v → ValidVec ε ε' (((PStep a0 ε ε') ^ t) v)
  | 0, _, hv => hv
  | t + 1, v, hv => by
    rw [pow_succ', Module.End.mul_apply]
    exact PStep_valid (PStep_pow_valid t hv)

lemma PStep_pow_homogLen {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} :
    ∀ (t r : ℕ) {v : ChainVec n}, HomogLen r v → HomogLen r (((PStep a0 ε ε') ^ t) v)
  | 0, _, _, hh => hh
  | t + 1, r, v, hh => by
    rw [pow_succ', Module.End.mul_apply]
    exact PStep_homogLen (PStep_pow_homogLen t r hh)

lemma dVec_PStep_pow {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} :
    ∀ (t : ℕ) {v : ChainVec n}, ValidVec ε ε' v →
      dVec ε ε' (((PStep a0 ε ε') ^ t) v) = ((PStep a0 ε ε') ^ t) (dVec ε ε' v)
  | 0, _, _ => rfl
  | t + 1, v, hv => by
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      dVec_PStep (PStep_pow_valid t hv), dVec_PStep_pow t hv]

lemma augVec_PStep_pow_deg_zero {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2}
    (h2 : 2 ≤ l1Dist ε ε') :
    ∀ (t : ℕ) {v : ChainVec n}, ValidVec ε ε' v → HomogLen (l1Dist ε ε' - 1) v →
      augVec (((PStep a0 ε ε') ^ t) v) = augVec v
  | 0, _, _, _ => rfl
  | t + 1, v, hv, hh => by
    rw [pow_succ', Module.End.mul_apply,
      augVec_PStep_of_deg_zero h2 (PStep_pow_valid t hv) (PStep_pow_homogLen t _ hh),
      augVec_PStep_pow_deg_zero h2 t hv hh]

noncomputable def stripHead {n : ℕ} (ε₁ : Fin n → Fin 2) : ChainVec n →ₗ[ℤ] ChainVec n :=
  Finsupp.lsum ℤ fun mid =>
    LinearMap.smulRight LinearMap.id
      (match mid with
       | x :: suff => if x = ε₁ then Finsupp.single suff 1 else 0
       | [] => 0)

noncomputable def prependHead {n : ℕ} (ε₁ : Fin n → Fin 2) : ChainVec n →ₗ[ℤ] ChainVec n :=
  Finsupp.lsum ℤ fun suff => LinearMap.smulRight LinearMap.id (Finsupp.single (ε₁ :: suff) 1)

lemma stripHead_single_cons {n : ℕ} (ε₁ : Fin n → Fin 2) (suff : List (Fin n → Fin 2)) (z : ℤ) :
    stripHead ε₁ (Finsupp.single (ε₁ :: suff) z) = Finsupp.single suff z := by
  simp [stripHead, Finsupp.smul_single]

lemma prependHead_single {n : ℕ} (ε₁ : Fin n → Fin 2) (suff : List (Fin n → Fin 2)) (z : ℤ) :
    prependHead ε₁ (Finsupp.single suff z) = Finsupp.single (ε₁ :: suff) z := by
  simp [prependHead, Finsupp.smul_single]

lemma prependHead_eq_compVec {n : ℕ} (ε₁ : Fin n → Fin 2) (v : ChainVec n) :
    prependHead ε₁ v = compVec ε₁ v (Finsupp.single [] 1) := by
  rw [← Finsupp.sum_single v]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, prependHead_single, compVec_single,
    mul_one, List.nil_append]

lemma dVec_prependHead {n : ℕ} {ε ε₁ ε' : Fin n → Fin 2} {v : ChainVec n}
    (h1 : ε < ε₁) (hl1 : l1Dist ε ε₁ = 1) (hv : ValidVec ε₁ ε' v) :
    dVec ε ε' (prependHead ε₁ v) = prependHead ε₁ (dVec ε₁ ε' v) := by
  have hst1 : IsStrictChain ε ε₁ [] := by simp [IsStrictChain, h1]
  have hd_nil : dSingle ε ε₁ [] = 0 := dSingle_eq_zero_of_max hst1 (by simp [hl1])
  rw [← Finsupp.sum_single v]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl; intro m hm
  rw [prependHead_single, dVec_single, dVec_single, map_zsmul]
  have hstep := dSingle_append_cons hst1 (hv m hm)
  simp only [List.nil_append, hd_nil, map_zero, smul_zero, add_zero] at hstep
  rw [hstep, prependHead_eq_compVec]

lemma stripHead_valid_and_inv {n : ℕ} {a0 : Fin n} {ε ε' : Fin n → Fin 2} {w : ChainVec n}
    (h2 : 2 ≤ l1Dist ε ε') (hε0 : ε a0 = 0) (hε'1 : ε' a0 = 1)
    (hw : ValidVec ε ε' w) (hW1 : ∀ m ∈ w.support, weightA a0 ε ε' m ≤ 1) :
    ValidVec (flipBit ε a0) ε' (stripHead (flipBit ε a0) w) ∧
    prependHead (flipBit ε a0) (stripHead (flipBit ε a0) w) = w ∧
    augVec (stripHead (flipBit ε a0) w) = augVec w := by
  have hrec : ∀ m ∈ w.support,
      ∃ suff, m = flipBit ε a0 :: suff ∧ IsStrictChain (flipBit ε a0) ε' suff := by
    intro m hm
    have hst := hw m hm
    have hpos := weightA_pos (a0 := a0) hst
    have hle := hW1 m hm
    exact weightA_eq_one_iff h2 hε0 hε'1 hst (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
    apply validVec_sum; intro m hm
    obtain ⟨suff, rfl, hsuff⟩ := hrec m hm
    rw [stripHead_single_cons]; exact validVec_single hsuff _
  · conv_rhs => rw [← Finsupp.sum_single w]
    conv_lhs => rw [← Finsupp.sum_single w]
    simp only [Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl; intro m hm
    obtain ⟨suff, rfl, _⟩ := hrec m hm
    rw [stripHead_single_cons, prependHead_single]
  · conv_rhs => rw [← Finsupp.sum_single w]
    conv_lhs => rw [← Finsupp.sum_single w]
    simp only [Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl; intro m hm
    obtain ⟨suff, rfl, _⟩ := hrec m hm
    rw [stripHead_single_cons, augVec_single, augVec_single]

lemma stripHead_homogLen {n : ℕ} {ε₁ : Fin n → Fin 2} {r : ℕ} {w : ChainVec n}
    (hh : HomogLen (r + 1) w) : HomogLen r (stripHead ε₁ w) := by
  rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
  apply homogLen_sum; intro m hm
  have hlen := hh m hm
  cases m with
  | nil => simp at hlen
  | cons x suff =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    by_cases hx : x = ε₁
    · subst hx; rw [stripHead_single_cons, ← hlen]; exact homogLen_single _ _
    · have h0 : stripHead ε₁ (Finsupp.single (x :: suff) (w (x :: suff))) = 0 := by
        simp [stripHead, hx]
      rw [h0]; exact homogLen_zero _

lemma prependHead_valid {n : ℕ} {ε ε₁ ε' : Fin n → Fin 2} {v : ChainVec n}
    (h1 : ε < ε₁) (hv : ValidVec ε₁ ε' v) : ValidVec ε ε' (prependHead ε₁ v) := by
  rw [prependHead_eq_compVec]
  exact validVec_compVec hv (validVec_single (by simp [IsStrictChain, h1]) 1)

lemma prependHead_homogLen {n : ℕ} {ε₁ : Fin n → Fin 2} {r : ℕ} {v : ChainVec n}
    (hh : HomogLen r v) : HomogLen (r + 1) (prependHead ε₁ v) := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  apply homogLen_sum; intro m hm
  rw [prependHead_single, ← hh m hm]
  exact homogLen_single _ _

noncomputable def hVec {n : ℕ} (ε ε' : Fin n → Fin 2) : ChainVec n →ₗ[ℤ] ChainVec n :=
  if h2 : 2 ≤ l1Dist ε ε' then
    let S := Finset.univ.filter fun i : Fin n => ε i < ε' i
    let a0 := S.min' (Finset.card_pos.mp (by change 0 < l1Dist ε ε'; omega))
    let ε₁ := flipBit ε a0
    let P := PStep a0 ε ε'
    let H₁ := hStep a0 ε ε' ∘ₗ (∑ t ∈ Finset.range (l1Dist ε ε' - 1), P ^ t)
    let H_tail := (prependHead ε₁ ∘ₗ hVec ε₁ ε' ∘ₗ stripHead ε₁) ∘ₗ (P ^ (l1Dist ε ε' - 1))
    H₁ + H_tail
  else 0
termination_by l1Dist ε ε'
decreasing_by
  have hS_ne : (Finset.univ.filter fun i : Fin n => ε i < ε' i).Nonempty :=
    Finset.card_pos.mp (by change 0 < l1Dist ε ε'; omega)
  let S0 := Finset.univ.filter fun i : Fin n => ε i < ε' i
  let a0' := S0.min' hS_ne
  have ha0 := fin2_lt_iff.mp (Finset.mem_filter.mp (Finset.min'_mem S0 hS_ne)).2
  have hl1 : l1Dist (flipBit ε a0') ε' + 1 = l1Dist ε ε' := by
    unfold l1Dist
    have hS' : (Finset.univ.filter fun i : Fin n => flipBit ε a0' i < ε' i) = S0.erase a0' := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S0]
      by_cases hi : i = a0'
      · subst hi
        have ha02 : ε' a0' = 1 := ha0.2
        simp [flipBit, ha02]
      · simp [flipBit, hi]
    rw [hS', Finset.card_erase_of_mem (Finset.min'_mem S0 hS_ne)]
    change l1Dist ε ε' - 1 + 1 = l1Dist ε ε'; omega
  change l1Dist (flipBit ε a0') ε' < l1Dist ε ε'
  omega

lemma hVec_props {n : ℕ} :
    ∀ (m : ℕ) (ε ε' : Fin n → Fin 2), ε < ε' → l1Dist ε ε' = m →
      (∀ v, ValidVec ε ε' v → ValidVec ε ε' (hVec ε ε' v)) ∧
      (∀ r v, ValidVec ε ε' v → HomogLen r v → HomogLen (r - 1) (hVec ε ε' v)) ∧
      (hVec ε ε' (Finsupp.single [] 1) = 0) ∧
      (∀ r v, ValidVec ε ε' v → HomogLen r v → r + 1 < m →
        dVec ε ε' (hVec ε ε' v) + hVec ε ε' (dVec ε ε' v) = v) ∧
      (∀ v, ValidVec ε ε' v → HomogLen (m - 1) v →
        dVec ε ε' (hVec ε ε' v) + hVec ε ε' (dVec ε ε' v) =
          v - augVec v • Finsupp.single (lexMid ε ε') 1) := by
  intro m
  induction m with
  | zero =>
    intro ε ε' hlt hm
    have := l1Dist_pos_of_lt hlt; omega
  | succ m ih =>
    intro ε ε' hlt hm
    by_cases hm0 : m = 0
    · -- Base case: l1Dist ε ε' = 1!
      subst hm0
      have hnot2 : ¬ (2 ≤ l1Dist ε ε') := by omega
      have hh0 : hVec ε ε' = 0 := by rw [hVec]; exact dif_neg hnot2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro v _; rw [hh0, LinearMap.zero_apply]; exact validVec_zero _ _
      · intro r v _ _; rw [hh0, LinearMap.zero_apply]; exact homogLen_zero _
      · rw [hh0, LinearMap.zero_apply]
      · intro r v _ _ hr; omega
      · intro v hv hh
        rw [hh0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]
        have hlex : lexMid ε ε' = [] := by
          have := length_lexMid ε ε'; exact List.eq_nil_of_length_eq_zero (by omega)
        rw [hlex]
        have hv_eq : v = augVec v • Finsupp.single [] 1 := by
          conv_lhs => rw [← Finsupp.sum_single v]
          conv_rhs => rw [← Finsupp.sum_single v]
          simp only [Finsupp.sum, map_sum, Finset.sum_smul]
          apply Finset.sum_congr rfl; intro mid hmid
          have hnil : mid = [] := List.eq_nil_of_length_eq_zero (hh mid hmid)
          subst hnil; simp [augVec_single, Finsupp.smul_single]
        rw [hv_eq, map_zsmul, augVec_single, smul_eq_mul, mul_one, sub_self]
    · -- Inductive step: l1Dist ε ε' = m + 1 ≥ 2!
      have h2 : 2 ≤ l1Dist ε ε' := by omega
      let S := Finset.univ.filter fun i : Fin n => ε i < ε' i
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by change 0 < l1Dist ε ε'; omega)
      let a0 := S.min' hS_ne
      have ha0_mem : a0 ∈ S := Finset.min'_mem S hS_ne
      have ha0 := fin2_lt_iff.mp (Finset.mem_filter.mp ha0_mem).2
      let ε₁ := flipBit ε a0
      have hε_lt_ε₁ : ε < ε₁ := lt_flipBit ha0.1
      have hε₁_le_ε' : ε₁ ≤ ε' := by
        intro i
        by_cases hi : i = a0
        · subst hi; simp [ε₁, flipBit, ha0.2]
        · simp [ε₁, flipBit, hi, le_of_lt hlt i]
      have hl1_ε_ε₁ : l1Dist ε ε₁ = 1 := l1Dist_flipBit ha0.1
      have hl1_ε₁_ε' : l1Dist ε₁ ε' = m := by
        have := l1Dist_add (le_of_lt hε_lt_ε₁) hε₁_le_ε'
        omega
      have hε₁_lt_ε' : ε₁ < ε' := lt_of_le_of_ne hε₁_le_ε'
        (fun heq => by rw [heq, l1Dist_self] at hl1_ε₁_ε'; omega)
      obtain ⟨ih_val, ih_hom, ih_nil, ih_pos, ih_zero⟩ := ih ε₁ ε' hε₁_lt_ε' hl1_ε₁_ε'
      let P := PStep a0 ε ε'
      let H₁ := hStep a0 ε ε' ∘ₗ (∑ t ∈ Finset.range m, P ^ t)
      let H_tail := (prependHead ε₁ ∘ₗ hVec ε₁ ε' ∘ₗ stripHead ε₁) ∘ₗ (P ^ m)
      have hh_eq : hVec ε ε' = H₁ + H_tail := by
        conv_lhs => rw [hVec]
        rw [dif_pos h2]
        have hsub : l1Dist ε ε' - 1 = m := by omega
        simp only [hsub, H₁, H_tail, P, ε₁, a0, S]
      have hPpow_W1 : ∀ v, ValidVec ε ε' v →
          ValidVec ε ε' ((P ^ m) v) ∧ ∀ mid ∈ ((P ^ m) v).support, weightA a0 ε ε' mid ≤ 1 := by
        intro v hv
        have ⟨hv', hW'⟩ := PStep_pow_W_bound h2 ha0.1 ha0.2 m (m + 1) v hv
          (fun mid hmid => by have := weightA_le_l1Dist (a0 := a0) (hv mid hmid); omega)
        refine ⟨hv', fun mid hmid => ?_⟩
        have := hW' mid hmid; omega
      have hH1_tele : ∀ v, ValidVec ε ε' v →
          dVec ε ε' (H₁ v) + H₁ (dVec ε ε' v) = v - (P ^ m) v := by
        intro v hv
        have hsum_comm : ∀ t : ℕ, dVec ε ε' ((P ^ t) v) = (P ^ t) (dVec ε ε' v) :=
          fun t => dVec_PStep_pow t hv
        simp only [H₁, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ t ∈ Finset.range m,
            dVec ε ε' (hStep a0 ε ε' ((P ^ t) v)) +
              hStep a0 ε ε' ((P ^ t) (dVec ε ε' v)) =
            (P ^ t) v - (P ^ (t + 1)) v := by
          intro t _
          rw [← hsum_comm t, pow_succ', Module.End.mul_apply, PStep_apply]; abel
        rw [Finset.sum_congr rfl hterm]
        have htele : ∀ k : ℕ, ∑ t ∈ Finset.range k, ((P ^ t) v - (P ^ (t + 1)) v) =
            v - (P ^ k) v := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk => rw [Finset.sum_range_succ, ihk]; abel
        exact htele m
      have hHtail_eq : ∀ v, ValidVec ε ε' v →
          dVec ε ε' (H_tail v) + H_tail (dVec ε ε' v) =
            prependHead ε₁
              (dVec ε₁ ε' (hVec ε₁ ε' (stripHead ε₁ ((P ^ m) v))) +
                hVec ε₁ ε' (dVec ε₁ ε' (stripHead ε₁ ((P ^ m) v)))) := by
        intro v hv
        let w := (P ^ m) v
        obtain ⟨hw_val, hw_W1⟩ := hPpow_W1 v hv
        obtain ⟨hsw_val, hprep_sw, _⟩ := stripHead_valid_and_inv h2 ha0.1 ha0.2 hw_val hw_W1
        have hdw_eq : (P ^ m) (dVec ε ε' v) = dVec ε ε' w := (dVec_PStep_pow m hv).symm
        have hd_sw : stripHead ε₁ (dVec ε ε' w) = dVec ε₁ ε' (stripHead ε₁ w) := by
          have h1 : dVec ε ε' w = prependHead ε₁ (dVec ε₁ ε' (stripHead ε₁ w)) := by
            have hprep_w : prependHead ε₁ (stripHead ε₁ w) = w := hprep_sw
            conv_lhs => rw [← hprep_w]
            exact dVec_prependHead hε_lt_ε₁ hl1_ε_ε₁ hsw_val
          rw [h1]
          have hdw_v := validVec_dVec hsw_val
          rw [← Finsupp.sum_single (dVec ε₁ ε' (stripHead ε₁ w))]
          simp only [Finsupp.sum, map_sum, prependHead_single, stripHead_single_cons]
        simp only [H_tail, LinearMap.comp_apply, map_add]
        change dVec ε ε' (prependHead ε₁ (hVec ε₁ ε' (stripHead ε₁ w))) +
          prependHead ε₁ (hVec ε₁ ε' (stripHead ε₁ ((P ^ m) (dVec ε ε' v)))) = _
        rw [hdw_eq, hd_sw, dVec_prependHead hε_lt_ε₁ hl1_ε_ε₁ (ih_val _ hsw_val)]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- 1. ValidVec
        intro v hv
        rw [hh_eq, LinearMap.add_apply]
        apply validVec_add
        · simp only [H₁, LinearMap.comp_apply, LinearMap.sum_apply]
          apply hStep_valid; apply validVec_sum; intro t _; exact PStep_pow_valid t hv
        · simp only [H_tail, LinearMap.comp_apply]
          obtain ⟨hw_val, hw_W1⟩ := hPpow_W1 v hv
          obtain ⟨hsw_val, _, _⟩ := stripHead_valid_and_inv h2 ha0.1 ha0.2 hw_val hw_W1
          exact prependHead_valid hε_lt_ε₁ (ih_val _ hsw_val)
      · -- 2. HomogLen
        intro r v hv hh
        rw [hh_eq, LinearMap.add_apply]
        apply homogLen_add
        · simp only [H₁, LinearMap.comp_apply, LinearMap.sum_apply]
          apply hStep_homogLen; apply homogLen_sum; intro t _; exact PStep_pow_homogLen t r hh
        · simp only [H_tail, LinearMap.comp_apply]
          obtain ⟨hw_val, hw_W1⟩ := hPpow_W1 v hv
          have hw_hom : HomogLen r ((P ^ m) v) := PStep_pow_homogLen m r hh
          cases r with
          | zero =>
            have hw0 : (P ^ m) v = 0 := by
              ext mid
              by_contra hne
              have hmem : mid ∈ ((P ^ m) v).support := Finsupp.mem_support_iff.mpr hne
              have hlen0 : mid.length = 0 := hw_hom mid hmem
              have hpos := weightA_pos (a0 := a0) (hw_val mid hmem)
              have hle := hw_W1 mid hmem
              obtain ⟨suff, rfl,
                _⟩ := weightA_eq_one_iff h2 ha0.1 ha0.2 (hw_val mid hmem) (by omega)
              simp at hlen0
            rw [hw0, map_zero, map_zero, map_zero]; exact homogLen_zero _
          | succ r0 =>
            cases r0 with
            | zero =>
              have hsw_hom : HomogLen 0 (stripHead ε₁ ((P ^ m) v)) := stripHead_homogLen hw_hom
              have h0 : hVec ε₁ ε' (stripHead ε₁ ((P ^ m) v)) = 0 := by
                rw [← Finsupp.sum_single (stripHead ε₁ ((P ^ m) v)), Finsupp.sum, map_sum]
                apply Finset.sum_eq_zero; intro mid hmid
                have hnil := List.eq_nil_of_length_eq_zero (hsw_hom mid hmid)
                subst hnil
                rw [show Finsupp.single [] ((stripHead ε₁ ((P ^ m) v)) []) =
                  ((stripHead ε₁ ((P ^ m) v)) []) • Finsupp.single [] 1 by simp,
                  map_zsmul, ih_nil, smul_zero]
              rw [h0, map_zero]; exact homogLen_zero _
            | succ r1 =>
              obtain ⟨hsw_val, _, _⟩ := stripHead_valid_and_inv h2 ha0.1 ha0.2 hw_val hw_W1
              have hsw_hom : HomogLen (r1 + 1) (stripHead ε₁ ((P ^ m) v)) :=
                stripHead_homogLen hw_hom
              have hih := ih_hom (r1 + 1) _ hsw_val hsw_hom
              simpa using prependHead_homogLen (ε₁ := ε₁) hih
      · -- 3. hVec (single [] 1) = 0
        rw [hh_eq, LinearMap.add_apply]
        have hP1 : P (Finsupp.single [] 1) = 0 := PStep_single_nil h2 (le_of_lt hlt) ha0.1 ha0.2
        have hPt : ∀ t : ℕ, 1 ≤ t → (P ^ t) (Finsupp.single [] 1) = 0 := by
          intro t ht
          cases t with
          | zero => omega
          | succ t0 => rw [pow_succ, Module.End.mul_apply, hP1, map_zero]
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        simp only [H₁, H_tail, LinearMap.comp_apply, LinearMap.sum_apply]
        rw [hPt m hm_pos, map_zero, map_zero, map_zero, add_zero]
        rw [Finset.sum_eq_single 0]
        · simp [hStep_single, hStepSingle_nil]
        · intro t _ ht0; rw [hPt t (Nat.pos_of_ne_zero ht0)]
        · intro h; exact absurd (Finset.mem_range.mpr hm_pos) h
      · -- 4. Contracting homotopy in positive degree (r + 1 < m + 1, i.e., r < m)
        intro r v hv hh hr
        rw [hh_eq, LinearMap.add_apply, LinearMap.add_apply, map_add]
        have hrearr : (dVec ε ε' (H₁ v) + dVec ε ε' (H_tail v)) + (H₁ (dVec ε ε' v) +
          H_tail (dVec ε ε' v)) =
            (dVec ε ε' (H₁ v) + H₁ (dVec ε ε' v)) + (dVec ε ε' (H_tail v) +
              H_tail (dVec ε ε' v)) := by
          abel
        rw [hrearr, hH1_tele v hv, hHtail_eq v hv]
        obtain ⟨hw_val, hw_W1⟩ := hPpow_W1 v hv
        have hw_hom : HomogLen r ((P ^ m) v) := PStep_pow_homogLen m r hh
        obtain ⟨hsw_val, hprep_sw, _⟩ := stripHead_valid_and_inv h2 ha0.1 ha0.2 hw_val hw_W1
        cases r with
        | zero =>
          have hw0 : (P ^ m) v = 0 := by
            ext mid; by_contra hne
            have hmem : mid ∈ ((P ^ m) v).support := Finsupp.mem_support_iff.mpr hne
            have hlen0 : mid.length = 0 := hw_hom mid hmem
            have hpos := weightA_pos (a0 := a0) (hw_val mid hmem)
            have hle := hw_W1 mid hmem
            obtain ⟨suff, rfl, _⟩ := weightA_eq_one_iff h2 ha0.1 ha0.2 (hw_val mid hmem) (by omega)
            simp at hlen0
          rw [hw0, map_zero, map_zero, map_zero, map_zero, add_zero, map_zero, sub_zero, add_zero]
        | succ r0 =>
          have hsw_hom : HomogLen r0 (stripHead ε₁ ((P ^ m) v)) := stripHead_homogLen hw_hom
          rw [ih_pos r0 _ hsw_val hsw_hom (by omega), hprep_sw, sub_add_cancel]
      · -- 5. Contracting homotopy in degree 0 (r = m)
        intro v hv hh
        rw [hh_eq, LinearMap.add_apply, LinearMap.add_apply, map_add]
        have hrearr : (dVec ε ε' (H₁ v) + dVec ε ε' (H_tail v)) + (H₁ (dVec ε ε' v) +
          H_tail (dVec ε ε' v)) =
            (dVec ε ε' (H₁ v) + H₁ (dVec ε ε' v)) + (dVec ε ε' (H_tail v) +
              H_tail (dVec ε ε' v)) := by
          abel
        rw [hrearr, hH1_tele v hv, hHtail_eq v hv]
        obtain ⟨hw_val, hw_W1⟩ := hPpow_W1 v hv
        have hw_hom : HomogLen m ((P ^ m) v) := by
          have := PStep_pow_homogLen (a0 := a0) (ε := ε) (ε' := ε') m m hh
          exact this
        obtain ⟨hsw_val, hprep_sw, haug_sw⟩ := stripHead_valid_and_inv h2 ha0.1 ha0.2 hw_val hw_W1
        have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hm_eq : m = (m - 1) + 1 := by omega
        have hsw_hom : HomogLen (m - 1) (stripHead ε₁ ((P ^ m) v)) :=
          stripHead_homogLen (hm_eq ▸ hw_hom)
        rw [ih_zero _ hsw_val hsw_hom, map_sub, map_zsmul, hprep_sw, haug_sw,
          augVec_PStep_pow_deg_zero h2 m hv (by simpa [hm] using hh), prependHead_single]
        have hlex := lexMid_cons_min h2 (le_of_lt hlt)
        simp only [S, a0, ε₁] at hlex ⊢
        rw [← hlex]
        abel

noncomputable def Psi {n : ℕ} (a b : Fin n → Fin 2) : List (Fin n → Fin 2) → ChainVec n
  | [] => Finsupp.single (lexMid a b) 1
  | mid =>
    hVec a b (∑ j : Fin mid.length,
      ((-1 : ℤ) ^ (mid.length - j.val)) •
        (Psi a b (mid.eraseIdx j.val) -
          compVec (mid.get j)
            (Psi (mid.get j) b (mid.drop (j.val + 1)))
            (Psi a (mid.get j) (mid.take j.val))))
termination_by mid => mid.length
decreasing_by
  · rw [List.length_eraseIdx_of_lt j.isLt]; have := j.isLt; omega
  · rw [List.length_drop]; have := j.isLt; omega
  · rw [List.length_take_of_le (le_of_lt j.isLt)]; exact j.isLt

noncomputable def B_Psi {n : ℕ} (a b : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) : ChainVec n :=
  ∑ j : Fin mid.length,
    ((-1 : ℤ) ^ (mid.length - j.val)) •
      (Psi a b (mid.eraseIdx j.val) -
        compVec (mid.get j)
          (Psi (mid.get j) b (mid.drop (j.val + 1)))
          (Psi a (mid.get j) (mid.take j.val)))

lemma Psi_nil {n : ℕ} (a b : Fin n → Fin 2) :
    Psi a b [] = Finsupp.single (lexMid a b) 1 := by
  rw [Psi]

lemma Psi_of_ne_nil {n : ℕ} (a b : Fin n → Fin 2) {mid : List (Fin n → Fin 2)} (h : mid ≠ []) :
    Psi a b mid = hVec a b (B_Psi a b mid) := by
  cases mid with
  | nil => exact absurd rfl h
  | cons x xs => rw [Psi.eq_def]; simp [B_Psi]

private lemma eraseIdx_eraseIdx_comm_vec {α : Type*} (mid : List α) {p q : Fin mid.length}
    (hpq : p < q) :
    (mid.eraseIdx p.val).eraseIdx (q.val - 1) = (mid.eraseIdx q.val).eraseIdx p.val := by
  have hlp : (mid.eraseIdx p.val).length = mid.length - 1 := List.length_eraseIdx_of_lt p.isLt
  have hlq : (mid.eraseIdx q.val).length = mid.length - 1 := List.length_eraseIdx_of_lt q.isLt
  have hlp2 : ((mid.eraseIdx p.val).eraseIdx (q.val - 1)).length = mid.length - 2 := by
    rw [List.length_eraseIdx_of_lt (by omega), hlp]; omega
  have hlq2 : ((mid.eraseIdx q.val).eraseIdx p.val).length = mid.length - 2 := by
    rw [List.length_eraseIdx_of_lt (by omega), hlq]; omega
  apply List.ext_getElem
  · omega
  · intro i hi1 hi2
    by_cases h1 : i < p.val
    · rw [List.getElem_eraseIdx_of_lt hi1 (by omega), List.getElem_eraseIdx_of_lt (by omega) h1,
        List.getElem_eraseIdx_of_lt hi2 h1, List.getElem_eraseIdx_of_lt (by omega) (by omega)]
    · by_cases h2 : i < q.val - 1
      · rw [List.getElem_eraseIdx_of_lt hi1 h2, List.getElem_eraseIdx_of_ge (by omega) (by omega),
          List.getElem_eraseIdx_of_ge hi2 (by omega),
          List.getElem_eraseIdx_of_lt (by omega) (by omega)]
      · rw [List.getElem_eraseIdx_of_ge hi1 (by omega),
          List.getElem_eraseIdx_of_ge (by omega) (by omega),
          List.getElem_eraseIdx_of_ge hi2 (by omega),
          List.getElem_eraseIdx_of_ge (by omega) (by omega)]

private lemma B_Psi_E1_zero {n : ℕ} (a b : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) :
    ∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
      (∑ l : Fin (mid.eraseIdx j.val).length,
        ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
          Psi a b ((mid.eraseIdx j.val).eraseIdx l.val)) = 0 := by
  let m := mid.length
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun pq => pq.1 < pq.2
  have hsplit : ∀ j : Fin m,
      ((-1 : ℤ) ^ (m - j.val)) •
        (∑ l : Fin (mid.eraseIdx j.val).length,
          ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
            Psi a b ((mid.eraseIdx j.val).eraseIdx l.val)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin m => p < j),
        ((-1 : ℤ) ^ (m - j.val + (m - 1 - p.val))) •
          Psi a b ((mid.eraseIdx j.val).eraseIdx p.val)) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
        ((-1 : ℤ) ^ (m - j.val + (m - q.val))) •
          Psi a b ((mid.eraseIdx j.val).eraseIdx (q.val - 1))) := by
    intro j
    rw [Finset.smul_sum]
    have hlen : (mid.eraseIdx j.val).length = m - 1 := List.length_eraseIdx_of_lt j.isLt
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l : Fin (mid.eraseIdx j.val).length => l.val < j.val)]
    congr 1
    · refine Finset.sum_bij (fun l _ => ⟨l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl
      · intro l₁ _ l₂ _ heq; ext; exact congrArg (Fin.val (n := m)) heq
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.val, by omega⟩, by simp [hp], rfl⟩
      · intro l _
        have hexp : (mid.eraseIdx j.val).length - l.val = m - 1 - l.val := by omega
        rw [smul_smul, ← pow_add, hexp]
    · refine Finset.sum_bij (fun l _ => ⟨l.val + 1, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        change j.val < l.val + 1; omega
      · intro l₁ _ l₂ _ heq; ext; have := congrArg (Fin.val (n := m)) heq; dsimp at this; omega
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hqp : j.val < q.val := hq
        refine ⟨⟨q.val - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hexp : (mid.eraseIdx j.val).length - l.val = m - (l.val + 1) := by omega
        rw [smul_smul, ← pow_add, hexp, Nat.add_sub_cancel]
  dsimp only [m] at hsplit
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsumA : ∑ j : Fin m, ∑ p ∈ Finset.univ.filter (fun p : Fin m => p < j),
      ((-1 : ℤ) ^ (m - j.val + (m - 1 - p.val))) • Psi a b ((mid.eraseIdx j.val).eraseIdx p.val) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.1.val))) •
        Psi a b ((mid.eraseIdx pq.2.val).eraseIdx pq.1.val) := by
    simp only [S, Finset.sum_filter]; rw [← Finset.univ_product_univ, Finset.sum_product_right]
  have hsumB : ∑ j : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
      ((-1 : ℤ) ^ (m - j.val + (m - q.val))) • Psi a b ((mid.eraseIdx j.val).eraseIdx (q.val - 1)) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        Psi a b ((mid.eraseIdx pq.2.val).eraseIdx pq.1.val) := by
    simp only [S, Finset.sum_filter]; rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    split_ifs with hpq
    · rw [eraseIdx_eraseIdx_comm_vec mid hpq]
    · rfl
  rw [hsumA, hsumB, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro ⟨p, q⟩ hpq
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
  have hpv : p.val < q.val := hpq
  have hodd : m - p.val + (m - q.val) = (m - q.val + (m - 1 - p.val)) + 1 := by omega
  rw [hodd, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

private lemma B_Psi_EC_zero {n : ℕ} (a b : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) :
    -(∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        ∑ l : Fin (mid.eraseIdx j.val).length,
          ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
            compVec ((mid.eraseIdx j.val).get l)
              (Psi ((mid.eraseIdx j.val).get l) b ((mid.eraseIdx j.val).drop (l.val + 1)))
              (Psi a ((mid.eraseIdx j.val).get l) ((mid.eraseIdx j.val).take l.val))) -
      (∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        ∑ l : Fin (mid.drop (j.val + 1)).length,
          ((-1 : ℤ) ^ ((mid.drop (j.val + 1)).length - l.val)) •
            compVec (mid.get j)
              (Psi (mid.get j) b ((mid.drop (j.val + 1)).eraseIdx l.val))
              (Psi a (mid.get j) (mid.take j.val))) -
      (∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        (((-1 : ℤ) ^ (mid.length - 1 - j.val)) •
          ∑ l : Fin (mid.take j.val).length,
            ((-1 : ℤ) ^ ((mid.take j.val).length - l.val)) •
              compVec (mid.get j)
                (Psi (mid.get j) b (mid.drop (j.val + 1)))
                (Psi a (mid.get j) ((mid.take j.val).eraseIdx l.val)))) = 0 := by
  let m := mid.length
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun pq => pq.1 < pq.2
  have hsplit_c1 : ∀ j : Fin m,
      ((-1 : ℤ) ^ (m - j.val)) •
        (∑ l : Fin (mid.eraseIdx j.val).length,
          ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
            compVec ((mid.eraseIdx j.val).get l)
              (Psi ((mid.eraseIdx j.val).get l) b ((mid.eraseIdx j.val).drop (l.val + 1)))
              (Psi a ((mid.eraseIdx j.val).get l) ((mid.eraseIdx j.val).take l.val))) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin m => p < j),
        ((-1 : ℤ) ^ (m - j.val + (m - 1 - p.val))) •
          compVec (mid.get p)
            (Psi (mid.get p) b ((mid.drop (p.val + 1)).eraseIdx (j.val - p.val - 1)))
            (Psi a (mid.get p) (mid.take p.val))) +
      (∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
        ((-1 : ℤ) ^ (m - j.val + (m - q.val))) •
          compVec (mid.get q)
            (Psi (mid.get q) b (mid.drop (q.val + 1)))
            (Psi a (mid.get q) ((mid.take q.val).eraseIdx j.val))) := by
    intro j
    rw [Finset.smul_sum]
    have hlen : (mid.eraseIdx j.val).length = m - 1 := List.length_eraseIdx_of_lt j.isLt
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l : Fin (mid.eraseIdx j.val).length => l.val < j.val)]
    congr 1
    · refine Finset.sum_bij (fun l _ => ⟨l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl
      · intro l₁ _ l₂ _ heq; ext; exact congrArg (Fin.val (n := m)) heq
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.val, by omega⟩, by simp [hp], rfl⟩
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hlt_l : l.val < m - 1 := by have := l.isLt; omega
        have hexp : (mid.eraseIdx j.val).length - l.val = m - 1 - l.val := by omega
        rw [smul_smul, ← pow_add, hexp]; congr 1
        have hget : (mid.eraseIdx j.val).get l = mid.get ⟨l.val, by omega⟩ := by
          simp only [List.get_eq_getElem]; exact List.getElem_eraseIdx_of_lt l.isLt hl
        have htk : (mid.eraseIdx j.val).take l.val = mid.take l.val := by
          apply List.ext_getElem
          · simp only [List.length_take]; omega
          · intro i hi1 _; have hi_lt : i < l.val := by simp only [List.length_take] at hi1; omega
            simp only [List.getElem_take]; exact List.getElem_eraseIdx_of_lt (by omega) (by omega)
        have hdr : (mid.eraseIdx j.val).drop (l.val + 1) =
            (mid.drop (l.val + 1)).eraseIdx (j.val - l.val - 1) := by
          have hlen_d : (mid.drop (l.val + 1)).length = m - (l.val + 1) := List.length_drop
          have hlen_e : ((mid.drop (l.val + 1)).eraseIdx (j.val - l.val - 1)).length =
              m - (l.val + 1) - 1 := by rw [List.length_eraseIdx_of_lt (by omega), hlen_d]
          apply List.ext_getElem
          · simp only [List.length_drop]; omega
          · intro i _ hi2
            rw [List.getElem_drop]; have hi_lt : i < m - (l.val + 1) - 1 := by omega
            by_cases hlt : i < j.val - l.val - 1
            · rw [List.getElem_eraseIdx_of_lt (by omega) (by omega),
                List.getElem_eraseIdx_of_lt hi2 hlt, List.getElem_drop]
            · rw [List.getElem_eraseIdx_of_ge (by omega) (by omega),
                List.getElem_eraseIdx_of_ge hi2 (by omega), List.getElem_drop]
              simp only [Nat.add_assoc]
        rw [hget, htk, hdr]
    · refine Finset.sum_bij (fun l _ => ⟨l.val + 1, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        change j.val < l.val + 1; omega
      · intro l₁ _ l₂ _ heq; ext; have := congrArg (Fin.val (n := m)) heq; dsimp at this; omega
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hqp : j.val < q.val := hq
        refine ⟨⟨q.val - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext; dsimp; omega
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hlt_l : l.val < m - 1 := by have := l.isLt; omega
        have hexp : (mid.eraseIdx j.val).length - l.val = m - (l.val + 1) := by omega
        rw [smul_smul, ← pow_add, hexp]; congr 1
        have hget : (mid.eraseIdx j.val).get l = mid.get ⟨l.val + 1, by omega⟩ := by
          simp only [List.get_eq_getElem]; exact List.getElem_eraseIdx_of_ge l.isLt (by omega)
        have htk : (mid.eraseIdx j.val).take l.val = (mid.take (l.val + 1)).eraseIdx j.val := by
          have hlen_t1 : (mid.take (l.val + 1)).length = l.val + 1 :=
            List.length_take_of_le (by omega)
          have hlen_et : ((mid.take (l.val + 1)).eraseIdx j.val).length = l.val := by
            rw [List.length_eraseIdx_of_lt (by omega), hlen_t1]; omega
          apply List.ext_getElem
          · simp only [List.length_take]; omega
          · intro i _ hi2; have hi_lt : i < l.val := by omega
            rw [List.getElem_take]
            by_cases hlt : i < j.val
            · rw [List.getElem_eraseIdx_of_lt (by omega) hlt,
                List.getElem_eraseIdx_of_lt hi2 hlt, List.getElem_take]
            · rw [List.getElem_eraseIdx_of_ge (by omega) (by omega),
                List.getElem_eraseIdx_of_ge hi2 (by omega), List.getElem_take]
        have hdr : (mid.eraseIdx j.val).drop (l.val + 1) = mid.drop (l.val + 1 + 1) := by
          apply List.ext_getElem
          · simp only [List.length_drop]; omega
          · intro i _ hi2
            have hi_lt : i < m - (l.val + 2) := by simp only [List.length_drop] at hi2; omega
            rw [List.getElem_drop, List.getElem_drop,
              List.getElem_eraseIdx_of_ge (by omega) (by omega)]
            congr 1; omega
        rw [hget, htk, hdr]
  have hsum_e2 : ∑ p : Fin m, ((-1 : ℤ) ^ (m - p.val)) •
      (∑ l : Fin (mid.drop (p.val + 1)).length,
        ((-1 : ℤ) ^ ((mid.drop (p.val + 1)).length - l.val)) •
          compVec (mid.get p)
            (Psi (mid.get p) b ((mid.drop (p.val + 1)).eraseIdx l.val))
            (Psi a (mid.get p) (mid.take p.val))) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        compVec (mid.get pq.1)
          (Psi (mid.get pq.1) b ((mid.drop (pq.1.val + 1)).eraseIdx (pq.2.val - pq.1.val - 1)))
          (Psi a (mid.get pq.1) (mid.take pq.1.val)) := by
    simp only [S, Finset.sum_filter]; rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.smul_sum, ← Finset.sum_filter]
    have hlen_d : (mid.drop (p.val + 1)).length = m - (p.val + 1) := List.length_drop
    refine Finset.sum_bij (fun l _ => ⟨p.val + 1 + l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change p.val < p.val + 1 + l.val; omega
    · intro l₁ _ l₂ _ heq; ext; have := congrArg (Fin.val (n := m)) heq; dsimp at this; omega
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqp : p.val < q.val := hq
      refine ⟨⟨q.val - p.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩; ext; dsimp; omega
    · intro l _
      have h1 : p.val + 1 + l.val - p.val - 1 = l.val := by omega
      have h2 : (mid.drop (p.val + 1)).length - l.val = m - (p.val + 1 + l.val) := by omega
      rw [smul_smul, ← pow_add, h1, h2]
  have hsum_e3 : ∑ q : Fin m, ((-1 : ℤ) ^ (m - q.val)) •
      (((-1 : ℤ) ^ (m - 1 - q.val)) •
        ∑ l : Fin (mid.take q.val).length,
          ((-1 : ℤ) ^ ((mid.take q.val).length - l.val)) •
            compVec (mid.get q)
              (Psi (mid.get q) b (mid.drop (q.val + 1)))
              (Psi a (mid.get q) ((mid.take q.val).eraseIdx l.val))) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.2.val) + (pq.2.val - pq.1.val))) •
        compVec (mid.get pq.2)
          (Psi (mid.get pq.2) b (mid.drop (pq.2.val + 1)))
          (Psi a (mid.get pq.2) ((mid.take pq.2.val).eraseIdx pq.1.val)) := by
    simp only [S, Finset.sum_filter]; rw [← Finset.univ_product_univ, Finset.sum_product_right]
    apply Finset.sum_congr rfl; intro q _
    rw [smul_smul, ← pow_add, Finset.smul_sum, ← Finset.sum_filter]
    have hlen_t : (mid.take q.val).length = q.val := List.length_take_of_le (le_of_lt q.isLt)
    refine Finset.sum_bij (fun l _ => ⟨l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change l.val < q.val; have := l.isLt; omega
    · intro l₁ _ l₂ _ heq; ext; exact congrArg (Fin.val (n := m)) heq
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · intro l _
      have hexp : (mid.take q.val).length - l.val = q.val - l.val := by omega
      rw [smul_smul, ← pow_add, hexp]
  dsimp only [m] at hsplit_c1
  simp_rw [hsplit_c1, Finset.sum_add_distrib]
  have hsum_c1A : ∑ j : Fin m, ∑ p ∈ Finset.univ.filter (fun p : Fin m => p < j),
      ((-1 : ℤ) ^ (m - j.val + (m - 1 - p.val))) •
        compVec (mid.get p)
          (Psi (mid.get p) b ((mid.drop (p.val + 1)).eraseIdx (j.val - p.val - 1)))
          (Psi a (mid.get p) (mid.take p.val)) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.1.val))) •
        compVec (mid.get pq.1)
          (Psi (mid.get pq.1) b ((mid.drop (pq.1.val + 1)).eraseIdx (pq.2.val - pq.1.val - 1)))
          (Psi a (mid.get pq.1) (mid.take pq.1.val)) := by
    simp only [S, Finset.sum_filter]; rw [← Finset.univ_product_univ, Finset.sum_product_right]
  have hsum_c1B : ∑ j : Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
      ((-1 : ℤ) ^ (m - j.val + (m - q.val))) •
        compVec (mid.get q)
          (Psi (mid.get q) b (mid.drop (q.val + 1)))
          (Psi a (mid.get q) ((mid.take q.val).eraseIdx j.val)) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        compVec (mid.get pq.2)
          (Psi (mid.get pq.2) b (mid.drop (pq.2.val + 1)))
          (Psi a (mid.get pq.2) ((mid.take pq.2.val).eraseIdx pq.1.val)) := by
    simp only [S, Finset.sum_filter]; rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum_c1A, hsum_c1B, hsum_e2, hsum_e3]
  have hA0 : -(∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.1.val))) •
      compVec (mid.get pq.1)
        (Psi (mid.get pq.1) b ((mid.drop (pq.1.val + 1)).eraseIdx (pq.2.val - pq.1.val - 1)))
        (Psi a (mid.get pq.1) (mid.take pq.1.val))) -
      (∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        compVec (mid.get pq.1)
          (Psi (mid.get pq.1) b ((mid.drop (pq.1.val + 1)).eraseIdx (pq.2.val - pq.1.val - 1)))
          (Psi a (mid.get pq.1) (mid.take pq.1.val))) = 0 := by
    rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, neg_eq_zero]
    apply Finset.sum_eq_zero; intro ⟨p, q⟩ hpq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    have hpv : p.val < q.val := hpq
    have hodd : m - p.val + (m - q.val) = (m - q.val + (m - 1 - p.val)) + 1 := by omega
    rw [hodd, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  have hB0 : -(∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
      compVec (mid.get pq.2)
        (Psi (mid.get pq.2) b (mid.drop (pq.2.val + 1)))
        (Psi a (mid.get pq.2) ((mid.take pq.2.val).eraseIdx pq.1.val))) -
      (∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.2.val) + (pq.2.val - pq.1.val))) •
        compVec (mid.get pq.2)
          (Psi (mid.get pq.2) b (mid.drop (pq.2.val + 1)))
          (Psi a (mid.get pq.2) ((mid.take pq.2.val).eraseIdx pq.1.val))) = 0 := by
    rw [sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, neg_eq_zero]
    apply Finset.sum_eq_zero; intro ⟨p, q⟩ hpq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    have hpv : p.val < q.val := hpq
    set e1 := m - p.val + (m - q.val)
    set e2 := m - q.val + (m - 1 - q.val) + (q.val - p.val)
    have hpar : (-1 : ℤ) ^ e2 = -((-1 : ℤ) ^ e1) := by
      rcases Nat.mod_two_eq_zero_or_one e1 with h1 | h1
      · have h2 : e2 % 2 = 1 := by omega
        rw [(Nat.even_iff.mpr h1).neg_one_pow, (Nat.odd_iff.mpr h2).neg_one_pow]
      · have h2 : e2 % 2 = 0 := by omega
        rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.even_iff.mpr h2).neg_one_pow]; simp
    rw [hpar, neg_smul, add_neg_cancel]
  have hrearr : ∀ (A B C D : ChainVec n), -(A + B) - C - D = (-A - C) + (-B - D) := by
    intro A B C D; abel
  rw [hrearr, hA0, hB0, add_zero]

private lemma B_Psi_CC_zero {n : ℕ} (a b : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) :
    (∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        ∑ l : Fin (mid.drop (j.val + 1)).length,
          ((-1 : ℤ) ^ ((mid.drop (j.val + 1)).length - l.val)) •
            compVec (mid.get j)
              (compVec ((mid.drop (j.val + 1)).get l)
                (Psi ((mid.drop (j.val + 1)).get l) b ((mid.drop (j.val + 1)).drop (l.val + 1)))
                (Psi (mid.get j) ((mid.drop (j.val + 1)).get l)
                  ((mid.drop (j.val + 1)).take l.val)))
              (Psi a (mid.get j) (mid.take j.val))) +
      (∑ j : Fin mid.length, ((-1 : ℤ) ^ (mid.length - j.val)) •
        (((-1 : ℤ) ^ (mid.length - 1 - j.val)) •
          ∑ l : Fin (mid.take j.val).length,
            ((-1 : ℤ) ^ ((mid.take j.val).length - l.val)) •
              compVec (mid.get j)
                (Psi (mid.get j) b (mid.drop (j.val + 1)))
                (compVec ((mid.take j.val).get l)
                  (Psi ((mid.take j.val).get l) (mid.get j) ((mid.take j.val).drop (l.val + 1)))
                  (Psi a ((mid.take j.val).get l) ((mid.take j.val).take l.val))))) = 0 := by
  let m := mid.length
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun pq => pq.1 < pq.2
  have hsum_c2 : ∑ p : Fin m, ((-1 : ℤ) ^ (m - p.val)) •
      (∑ l : Fin (mid.drop (p.val + 1)).length,
        ((-1 : ℤ) ^ ((mid.drop (p.val + 1)).length - l.val)) •
          compVec (mid.get p)
            (compVec ((mid.drop (p.val + 1)).get l)
              (Psi ((mid.drop (p.val + 1)).get l) b ((mid.drop (p.val + 1)).drop (l.val + 1)))
              (Psi (mid.get p) ((mid.drop (p.val + 1)).get l)
                ((mid.drop (p.val + 1)).take l.val)))
            (Psi a (mid.get p) (mid.take p.val))) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.1.val + (m - pq.2.val))) •
        compVec (mid.get pq.1)
          (compVec (mid.get pq.2)
            (Psi (mid.get pq.2) b (mid.drop (pq.2.val + 1)))
            (Psi (mid.get pq.1) (mid.get pq.2)
              ((mid.drop (pq.1.val + 1)).take (pq.2.val - pq.1.val - 1))))
          (Psi a (mid.get pq.1) (mid.take pq.1.val)) := by
    simp only [S, Finset.sum_filter]; rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.smul_sum, ← Finset.sum_filter]
    have hlen_d : (mid.drop (p.val + 1)).length = m - (p.val + 1) := List.length_drop
    refine Finset.sum_bij (fun l _ => ⟨p.val + 1 + l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change p.val < p.val + 1 + l.val; omega
    · intro l₁ _ l₂ _ heq; ext; have := congrArg (Fin.val (n := m)) heq; dsimp at this; omega
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqp : p.val < q.val := hq
      refine ⟨⟨q.val - p.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩; ext; dsimp; omega
    · intro l _
      have hlt_l : l.val < m - (p.val + 1) := by have := l.isLt; omega
      have h1 : p.val + 1 + l.val - p.val - 1 = l.val := by omega
      have h2 : (mid.drop (p.val + 1)).length - l.val = m - (p.val + 1 + l.val) := by omega
      rw [smul_smul, ← pow_add, h1, h2]; congr 1
      have hget : (mid.drop (p.val + 1)).get l = mid.get ⟨p.val + 1 + l.val, by omega⟩ := by
        simp [List.get_eq_getElem]
      have hdr : (mid.drop (p.val + 1)).drop (l.val + 1) = mid.drop (p.val + 1 + l.val + 1) := by
        rw [List.drop_drop, ← Nat.add_assoc]
      rw [hget, hdr]
  have hsum_c3 : ∑ q : Fin m, ((-1 : ℤ) ^ (m - q.val)) •
      (((-1 : ℤ) ^ (m - 1 - q.val)) •
        ∑ l : Fin (mid.take q.val).length,
          ((-1 : ℤ) ^ ((mid.take q.val).length - l.val)) •
            compVec (mid.get q)
              (Psi (mid.get q) b (mid.drop (q.val + 1)))
              (compVec ((mid.take q.val).get l)
                (Psi ((mid.take q.val).get l) (mid.get q) ((mid.take q.val).drop (l.val + 1)))
                (Psi a ((mid.take q.val).get l) ((mid.take q.val).take l.val)))) =
      ∑ pq ∈ S, ((-1 : ℤ) ^ (m - pq.2.val + (m - 1 - pq.2.val) + (pq.2.val - pq.1.val))) •
        compVec (mid.get pq.1)
          (compVec (mid.get pq.2)
            (Psi (mid.get pq.2) b (mid.drop (pq.2.val + 1)))
            (Psi (mid.get pq.1) (mid.get pq.2)
              ((mid.drop (pq.1.val + 1)).take (pq.2.val - pq.1.val - 1))))
          (Psi a (mid.get pq.1) (mid.take pq.1.val)) := by
    simp only [S, Finset.sum_filter]; rw [← Finset.univ_product_univ, Finset.sum_product_right]
    apply Finset.sum_congr rfl; intro q _
    rw [smul_smul, ← pow_add, Finset.smul_sum, ← Finset.sum_filter]
    have hlen_t : (mid.take q.val).length = q.val := List.length_take_of_le (le_of_lt q.isLt)
    refine Finset.sum_bij (fun l _ => ⟨l.val, by have := l.isLt; omega⟩) ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change l.val < q.val; have := l.isLt; omega
    · intro l₁ _ l₂ _ heq; ext; exact congrArg (Fin.val (n := m)) heq
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · intro l _
      have hlt_l : l.val < q.val := by have := l.isLt; omega
      have hexp : (mid.take q.val).length - l.val = q.val - l.val := by omega
      rw [smul_smul, ← pow_add, hexp]; congr 1
      have hget : (mid.take q.val).get l = mid.get ⟨l.val, by omega⟩ := by
        simp [List.get_eq_getElem]
      have htk : (mid.take q.val).take l.val = mid.take l.val := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hdr : (mid.take q.val).drop (l.val + 1) =
          (mid.drop (l.val + 1)).take (q.val - l.val - 1) := by
        rw [List.drop_take, Nat.sub_add_eq]
      rw [hget, htk, hdr, compVec_assoc]
  rw [hsum_c2, hsum_c3, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro ⟨p, q⟩ hpq
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
  have hpv : p.val < q.val := hpq
  set e1 := m - p.val + (m - q.val)
  set e2 := m - q.val + (m - 1 - q.val) + (q.val - p.val)
  have hpar : (-1 : ℤ) ^ e2 = -((-1 : ℤ) ^ e1) := by
    rcases Nat.mod_two_eq_zero_or_one e1 with h1 | h1
    · have h2 : e2 % 2 = 1 := by omega
      rw [(Nat.even_iff.mpr h1).neg_one_pow, (Nat.odd_iff.mpr h2).neg_one_pow]
    · have h2 : e2 % 2 = 0 := by omega
      rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.even_iff.mpr h2).neg_one_pow]; simp
  rw [hpar, neg_smul, add_neg_cancel]

lemma B_Psi_double_zero {n : ℕ} (a b : Fin n → Fin 2) (mid : List (Fin n → Fin 2)) :
    ∑ j : Fin mid.length,
      ((-1 : ℤ) ^ (mid.length - j.val)) •
        (B_Psi a b (mid.eraseIdx j.val) -
          (compVec (mid.get j) (B_Psi (mid.get j) b (mid.drop (j.val + 1)))
              (Psi a (mid.get j) (mid.take j.val)) +
            ((-1 : ℤ) ^ (mid.length - 1 - j.val)) •
              compVec (mid.get j) (Psi (mid.get j) b (mid.drop (j.val + 1)))
                (B_Psi a (mid.get j) (mid.take j.val)))) = 0 := by
  let m := mid.length
  let T_er (j : Fin m) :=
    ∑ l : Fin (mid.eraseIdx j.val).length,
      ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
        Psi a b ((mid.eraseIdx j.val).eraseIdx l.val)
  let T_c1 (j : Fin m) :=
    ∑ l : Fin (mid.eraseIdx j.val).length,
      ((-1 : ℤ) ^ ((mid.eraseIdx j.val).length - l.val)) •
        compVec ((mid.eraseIdx j.val).get l)
          (Psi ((mid.eraseIdx j.val).get l) b ((mid.eraseIdx j.val).drop (l.val + 1)))
          (Psi a ((mid.eraseIdx j.val).get l) ((mid.eraseIdx j.val).take l.val))
  let T_e2 (j : Fin m) :=
    ∑ l : Fin (mid.drop (j.val + 1)).length,
      ((-1 : ℤ) ^ ((mid.drop (j.val + 1)).length - l.val)) •
        compVec (mid.get j)
          (Psi (mid.get j) b ((mid.drop (j.val + 1)).eraseIdx l.val))
          (Psi a (mid.get j) (mid.take j.val))
  let T_c2 (j : Fin m) :=
    ∑ l : Fin (mid.drop (j.val + 1)).length,
      ((-1 : ℤ) ^ ((mid.drop (j.val + 1)).length - l.val)) •
        compVec (mid.get j)
          (compVec ((mid.drop (j.val + 1)).get l)
            (Psi ((mid.drop (j.val + 1)).get l) b ((mid.drop (j.val + 1)).drop (l.val + 1)))
            (Psi (mid.get j) ((mid.drop (j.val + 1)).get l)
              ((mid.drop (j.val + 1)).take l.val)))
          (Psi a (mid.get j) (mid.take j.val))
  let T_e3 (j : Fin m) :=
    ∑ l : Fin (mid.take j.val).length,
      ((-1 : ℤ) ^ ((mid.take j.val).length - l.val)) •
        compVec (mid.get j)
          (Psi (mid.get j) b (mid.drop (j.val + 1)))
          (Psi a (mid.get j) ((mid.take j.val).eraseIdx l.val))
  let T_c3 (j : Fin m) :=
    ∑ l : Fin (mid.take j.val).length,
      ((-1 : ℤ) ^ ((mid.take j.val).length - l.val)) •
        compVec (mid.get j)
          (Psi (mid.get j) b (mid.drop (j.val + 1)))
          (compVec ((mid.take j.val).get l)
            (Psi ((mid.take j.val).get l) (mid.get j) ((mid.take j.val).drop (l.val + 1)))
            (Psi a ((mid.take j.val).get l) ((mid.take j.val).take l.val)))
  have hdecomp : ∀ j : Fin m,
      B_Psi a b (mid.eraseIdx j.val) -
        (compVec (mid.get j) (B_Psi (mid.get j) b (mid.drop (j.val + 1)))
            (Psi a (mid.get j) (mid.take j.val)) +
          ((-1 : ℤ) ^ (m - 1 - j.val)) •
            compVec (mid.get j) (Psi (mid.get j) b (mid.drop (j.val + 1)))
              (B_Psi a (mid.get j) (mid.take j.val))) =
      T_er j - T_c1 j - T_e2 j + T_c2 j -
        ((-1 : ℤ) ^ (m - 1 - j.val)) • T_e3 j +
        ((-1 : ℤ) ^ (m - 1 - j.val)) • T_c3 j := by
    intro j
    have h1 : B_Psi a b (mid.eraseIdx j.val) = T_er j - T_c1 j := by
      simp only [B_Psi, T_er, T_c1, smul_sub, Finset.sum_sub_distrib]
    have h2 : compVec (mid.get j) (B_Psi (mid.get j) b (mid.drop (j.val + 1)))
        (Psi a (mid.get j) (mid.take j.val)) = T_e2 j - T_c2 j := by
      simp only [B_Psi, T_e2, T_c2, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
        map_sub, LinearMap.sub_apply, smul_sub, Finset.sum_sub_distrib]
    have h3 : compVec (mid.get j) (Psi (mid.get j) b (mid.drop (j.val + 1)))
        (B_Psi a (mid.get j) (mid.take j.val)) = T_e3 j - T_c3 j := by
      simp only [B_Psi, T_e3, T_c3, map_sum, map_zsmul, map_sub, smul_sub, Finset.sum_sub_distrib]
    rw [h1, h2, h3, smul_sub]; abel
  have hsum_split :
      (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) •
        (B_Psi a b (mid.eraseIdx j.val) -
          (compVec (mid.get j) (B_Psi (mid.get j) b (mid.drop (j.val + 1)))
              (Psi a (mid.get j) (mid.take j.val)) +
            ((-1 : ℤ) ^ (m - 1 - j.val)) •
              compVec (mid.get j) (Psi (mid.get j) b (mid.drop (j.val + 1)))
                (B_Psi a (mid.get j) (mid.take j.val))))) =
      (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • T_er j) +
      (-(∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • T_c1 j) -
        (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • T_e2 j) -
        (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • (((-1 : ℤ) ^ (m - 1 - j.val)) • T_e3 j))) +
      ((∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • T_c2 j) +
        (∑ j : Fin m, ((-1 : ℤ) ^ (m - j.val)) • (((-1 : ℤ) ^ (m - 1 - j.val)) • T_c3 j))) := by
    simp only [hdecomp, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel
  rw [hsum_split, B_Psi_E1_zero a b mid, B_Psi_EC_zero a b mid, B_Psi_CC_zero a b mid,
    add_zero, add_zero]

lemma Psi_props {n : ℕ} :
    ∀ (d : ℕ) (a b : Fin n → Fin 2) (mid : List (Fin n → Fin 2)),
      mid.length = d → IsStrictChain a b mid →
      ValidVec a b (Psi a b mid) ∧
      HomogLen (l1Dist a b - 1 - d) (Psi a b mid) ∧
      dVec a b (Psi a b mid) = B_Psi a b mid := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b mid hlen hst
    have hab : a < b := strictChain_lt_endpoints hst
    have hd_le : d + 1 ≤ l1Dist a b := by rw [← hlen]; exact strictChain_len_le_l1Dist mid a b hst
    cases d with
    | zero =>
      have hnil : mid = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      rw [Psi_nil]
      refine ⟨validVec_single (isStrictChain_lexMid hab) 1, ?_, ?_⟩
      · have := length_lexMid a b; simpa [this] using homogLen_single (lexMid a b) (1 : ℤ)
      · rw [dVec_single, one_smul,
          dSingle_eq_zero_of_max (isStrictChain_lexMid hab) (by rw [length_lexMid]; omega)]
        simp [B_Psi]
    | succ d0 =>
      have hne : mid ≠ [] := fun e => by rw [e] at hlen; simp at hlen
      have hsub_props : ∀ j : Fin mid.length,
          (ValidVec a b (Psi a b (mid.eraseIdx j.val)) ∧
            HomogLen (l1Dist a b - 1 - d0) (Psi a b (mid.eraseIdx j.val)) ∧
            dVec a b (Psi a b (mid.eraseIdx j.val)) = B_Psi a b (mid.eraseIdx j.val)) ∧
          (ValidVec a (mid.get j) (Psi a (mid.get j) (mid.take j.val)) ∧
            HomogLen (l1Dist a (mid.get j) - 1 - j.val) (Psi a (mid.get j) (mid.take j.val)) ∧
            dVec a (mid.get j) (Psi a (mid.get j) (mid.take j.val)) =
              B_Psi a (mid.get j) (mid.take j.val)) ∧
          (ValidVec (mid.get j) b (Psi (mid.get j) b (mid.drop (j.val + 1))) ∧
            HomogLen (l1Dist (mid.get j) b - 1 - (d0 - j.val))
              (Psi (mid.get j) b (mid.drop (j.val + 1))) ∧
            dVec (mid.get j) b (Psi (mid.get j) b (mid.drop (j.val + 1))) =
              B_Psi (mid.get j) b (mid.drop (j.val + 1))) ∧
          l1Dist a (mid.get j) + l1Dist (mid.get j) b = l1Dist a b ∧
          j.val + 1 ≤ l1Dist a (mid.get j) ∧
          (d0 - j.val) + 1 ≤ l1Dist (mid.get j) b := by
        intro j
        have hsp : mid = mid.take j.val ++ mid.get j :: mid.drop (j.val + 1) := by
          simp only [List.get_eq_getElem]; rw [List.cons_getElem_drop_succ, List.take_append_drop]
        have hst_er : IsStrictChain a b (mid.eraseIdx j.val) :=
          hst.sublist (List.Sublist.cons_cons _ (List.Sublist.append_right
            (List.eraseIdx_sublist _ _) _))
        have hst_tk : IsStrictChain a (mid.get j) (mid.take j.val) := by
          refine List.Pairwise.sublist ?_ hst; conv_rhs => rw [hsp]
          apply List.Sublist.cons_cons; rw [List.append_assoc]
          exact List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _
        have hst_dr : IsStrictChain (mid.get j) b (mid.drop (j.val + 1)) := by
          refine List.Pairwise.sublist ?_ hst; conv_rhs => rw [hsp]
          rw [List.append_assoc]; apply List.Sublist.cons; exact List.sublist_append_right _ _
        have hlen_er : (mid.eraseIdx j.val).length = d0 := by
          rw [List.length_eraseIdx_of_lt j.isLt, hlen]; omega
        have hlen_tk : (mid.take j.val).length = j.val := List.length_take_of_le (le_of_lt j.isLt)
        have hlen_dr : (mid.drop (j.val + 1)).length = d0 - j.val := by
          rw [List.length_drop]; omega
        have hjlt : j.val < d0 + 1 := by have := j.isLt; omega
        refine ⟨ih d0 (by omega) a b _ hlen_er hst_er,
          ih j.val (by omega) a (mid.get j) _ hlen_tk hst_tk,
          ih (d0 - j.val) (by omega) (mid.get j) b _ hlen_dr hst_dr,
          l1Dist_add (le_of_lt (strictChain_lt_endpoints hst_tk))
            (le_of_lt (strictChain_lt_endpoints hst_dr)),
          by have := strictChain_len_le_l1Dist _ _ _ hst_tk; omega,
          by have := strictChain_len_le_l1Dist _ _ _ hst_dr; omega⟩
      have hB_val : ValidVec a b (B_Psi a b mid) := by
        unfold B_Psi; apply validVec_sum; intro j _
        obtain ⟨⟨hv_er, _, _⟩, ⟨hv_tk, _, _⟩, ⟨hv_dr, _, _⟩, _, _, _⟩ := hsub_props j
        exact validVec_smul _ (validVec_sub hv_er (validVec_compVec hv_dr hv_tk))
      have hB_hom : HomogLen (l1Dist a b - 1 - d0) (B_Psi a b mid) := by
        unfold B_Psi; apply homogLen_sum; intro j _
        obtain ⟨⟨_, hh_er, _⟩, ⟨_, hh_tk, _⟩, ⟨_, hh_dr, _⟩, hl_add, htk_le, hdr_le⟩ := hsub_props j
        apply homogLen_smul; apply homogLen_sub hh_er
        have hcomp_h := homogLen_compVec (δ := mid.get j) hh_dr hh_tk
        have hlen_eq :
            (l1Dist a (mid.get j) - 1 - j.val) + (l1Dist (mid.get j) b - 1 - (d0 - j.val)) + 1 =
              l1Dist a b - 1 - d0 := by
          have hjlt : j.val ≤ d0 := by have := j.isLt; omega
          omega
        rwa [hlen_eq] at hcomp_h
      have hdB : dVec a b (B_Psi a b mid) = 0 := by
        unfold B_Psi; rw [map_sum]
        have hterm : ∀ j : Fin mid.length,
            dVec a b (((-1 : ℤ) ^ (mid.length - j.val)) •
              (Psi a b (mid.eraseIdx j.val) -
                compVec (mid.get j) (Psi (mid.get j) b (mid.drop (j.val + 1)))
                  (Psi a (mid.get j) (mid.take j.val)))) =
            ((-1 : ℤ) ^ (mid.length - j.val)) •
              (B_Psi a b (mid.eraseIdx j.val) -
                (compVec (mid.get j) (B_Psi (mid.get j) b (mid.drop (j.val + 1)))
                    (Psi a (mid.get j) (mid.take j.val)) +
                  ((-1 : ℤ) ^ (mid.length - 1 - j.val)) •
                    compVec (mid.get j) (Psi (mid.get j) b (mid.drop (j.val + 1)))
                      (B_Psi a (mid.get j) (mid.take j.val)))) := by
          intro j
          obtain ⟨⟨_, _, hd_er⟩, ⟨hv_tk, _, hd_tk⟩, ⟨hv_dr, hh_dr, hd_dr⟩, _, _, hdr_le⟩ :=
            hsub_props j
          rw [map_zsmul, map_sub, hd_er, dVec_compVec hv_dr hv_tk hh_dr, hd_dr, hd_tk]
          have hdeg : l1Dist (mid.get j) b - (l1Dist (mid.get j) b - 1 - (d0 - j.val) + 1) =
              mid.length - 1 - j.val := by
            have hjlt : j.val ≤ d0 := by have := j.isLt; omega
            omega
          rw [hdeg]
        rw [Finset.sum_congr rfl (fun j _ => hterm j)]
        exact B_Psi_double_zero a b mid
      obtain ⟨hh_val, hh_hom, _, hh_pos, hh_zero⟩ := hVec_props (l1Dist a b) a b hab rfl
      rw [Psi_of_ne_nil a b hne]
      refine ⟨hh_val _ hB_val, ?_, ?_⟩
      · have h1 := hh_hom _ _ hB_val hB_hom
        have heq : l1Dist a b - 1 - d0 - 1 = l1Dist a b - 1 - (d0 + 1) := by omega
        rwa [heq] at h1
      · cases d0 with
        | zero =>
          rcases List.length_eq_one_iff.mp hlen with ⟨c, rfl⟩
          have h0 := hh_zero (B_Psi a b [c]) hB_val (by simpa using hB_hom)
          rw [hdB, map_zero, add_zero] at h0
          have haug0 : augVec (B_Psi a b [c]) = 0 := by
            unfold B_Psi
            rw [Finset.sum_eq_single (⟨0, by simp⟩ : Fin [c].length)]
            · simp only [List.length_singleton, Nat.sub_zero, pow_one,
                List.eraseIdx_zero, List.tail_cons, List.get_eq_getElem, List.getElem_cons_zero,
                List.drop_succ_cons, List.drop_zero, List.take_zero, Psi_nil, map_zsmul, map_sub,
                augVec_single, augVec_compVec]
              ring
            · intro j _ hj
              exfalso; apply hj; apply Fin.ext; have := j.isLt; simp at this; omega
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [haug0, zero_smul, sub_zero] at h0
          exact h0
        | succ d1 =>
          have hpos := hh_pos (l1Dist a b - 1 - (d1 + 1)) (B_Psi a b mid) hB_val hB_hom (by omega)
          rw [hdB, map_zero, add_zero] at hpos
          exact hpos

def invPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun pq : Fin m × Fin m => pq.1 < pq.2 ∧ σ pq.2 < σ pq.1).card

lemma invPerm_one (m : ℕ) : invPerm (1 : Equiv.Perm (Fin m)) = 0 := by
  unfold invPerm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨p, q⟩ _; simp only [Equiv.Perm.coe_one, id_eq, not_and]; intro h1 h2
  exact absurd (lt_trans h1 h2) (lt_irrefl _)

lemma neg_one_pow_invPerm_mul_adj {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    (-1 : ℤ) ^ (invPerm (σ * Equiv.swap i.castSucc i.succ)) = -((-1 : ℤ) ^ (invPerm σ)) := by
  let τ := Equiv.swap i.castSucc i.succ
  let p0 : Fin (m + 1) × Fin (m + 1) := (i.castSucc, i.succ)
  let A := Finset.univ.filter fun pq : Fin (m + 1) × Fin (m + 1) => pq.1 < pq.2 ∧ σ pq.2 < σ pq.1
  let B := Finset.univ.filter fun pq : Fin (m + 1) × Fin (m + 1) =>
    pq.1 < pq.2 ∧ (σ * τ) pq.2 < (σ * τ) pq.1
  have hswap_lt : ∀ {p q : Fin (m + 1)}, p < q → (p, q) ≠ (i.castSucc, i.succ) → τ p < τ q := by
    intro p q hpq_lt hne
    have hcs : i.castSucc.val = i.val := rfl
    have hsc : i.succ.val = i.val + 1 := rfl
    have hlt_v : p.val < q.val := hpq_lt
    change (τ p).val < (τ q).val
    by_cases hp1 : p = i.castSucc
    · subst hp1
      have hqne1 : q ≠ i.castSucc := ne_of_gt hpq_lt
      have hqne2 : q ≠ i.succ := fun e => hne (Prod.ext rfl e)
      have hqv : i.val + 1 < q.val := by
        have : q.val ≠ i.val + 1 := fun e => hqne2 (Fin.ext (e.trans hsc.symm))
        omega
      rw [show τ i.castSucc = i.succ from Equiv.swap_apply_left _ _,
        show τ q = q from Equiv.swap_apply_of_ne_of_ne hqne1 hqne2]
      omega
    · by_cases hp2 : p = i.succ
      · subst hp2
        have hqne1 : q ≠ i.castSucc := fun e => by rw [e] at hlt_v; omega
        have hqne2 : q ≠ i.succ := ne_of_gt hpq_lt
        rw [show τ i.succ = i.castSucc from Equiv.swap_apply_right _ _,
          show τ q = q from Equiv.swap_apply_of_ne_of_ne hqne1 hqne2]
        omega
      · by_cases hq1 : q = i.castSucc
        · subst hq1
          rw [show τ p = p from Equiv.swap_apply_of_ne_of_ne hp1 hp2,
            show τ i.castSucc = i.succ from Equiv.swap_apply_left _ _]
          omega
        · by_cases hq2 : q = i.succ
          · subst hq2
            have hpv : p.val < i.val := by
              have : p.val ≠ i.val := fun e => hp1 (Fin.ext (e.trans hcs.symm))
              omega
            rw [show τ p = p from Equiv.swap_apply_of_ne_of_ne hp1 hp2,
              show τ i.succ = i.castSucc from Equiv.swap_apply_right _ _]
            omega
          · rw [show τ p = p from Equiv.swap_apply_of_ne_of_ne hp1 hp2,
              show τ q = q from Equiv.swap_apply_of_ne_of_ne hq1 hq2]
            exact hlt_v
  have hbij_card : (A.erase p0).card = (B.erase p0).card := by
    refine Finset.card_bij (fun pq _ => (τ pq.1, τ pq.2)) ?_ ?_ ?_
    · intro ⟨p, q⟩ hpq
      simp only [A, B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, p0] at hpq ⊢
      have hne : (p, q) ≠ (i.castSucc, i.succ) := hpq.1
      have hpq_lt : p < q := hpq.2.1
      have hσ_lt : σ q < σ p := hpq.2.2
      have hτ_lt : τ p < τ q := hswap_lt hpq_lt hne
      have hτ_ne : (τ p, τ q) ≠ (i.castSucc, i.succ) := by
        intro heq
        have hp_eq : p = i.succ := by
          have := congrArg τ (congrArg Prod.fst heq); simpa [τ] using this
        have hq_eq : q = i.castSucc := by
          have := congrArg τ (congrArg Prod.snd heq); simpa [τ] using this
        rw [hp_eq, hq_eq] at hpq_lt
        have : i.val + 1 < i.val := hpq_lt; omega
      refine ⟨hτ_ne, hτ_lt, ?_⟩
      simpa [Equiv.Perm.mul_apply, τ] using hσ_lt
    · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      exact Prod.ext (τ.injective (congrArg Prod.fst heq)) (τ.injective (congrArg Prod.snd heq))
    · intro ⟨p, q⟩ hpq
      simp only [B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, p0] at hpq
      have hne : (p, q) ≠ (i.castSucc, i.succ) := hpq.1
      have hpq_lt : p < q := hpq.2.1
      have hστ_lt : σ (τ q) < σ (τ p) := hpq.2.2
      have hτ_lt : τ p < τ q := hswap_lt hpq_lt hne
      have hτ_ne : (τ p, τ q) ≠ (i.castSucc, i.succ) := by
        intro heq
        have hp_eq : p = i.succ := by
          have := congrArg τ (congrArg Prod.fst heq); simpa [τ] using this
        have hq_eq : q = i.castSucc := by
          have := congrArg τ (congrArg Prod.snd heq); simpa [τ] using this
        rw [hp_eq, hq_eq] at hpq_lt; have : i.val + 1 < i.val := hpq_lt; omega
      refine ⟨(τ p, τ q), ?_, ?_⟩
      · simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, p0]
        exact ⟨hτ_ne, hτ_lt, hστ_lt⟩
      · simp [τ]
  have hp0_lt : i.castSucc < i.succ := Fin.castSucc_lt_succ (i := i)
  have hne_σ : σ i.castSucc ≠ σ i.succ := fun e => ne_of_lt hp0_lt (σ.injective e)
  rcases lt_or_gt_of_ne hne_σ with hlt | hgt
  · have hp0_nA : p0 ∉ A := by simp [A, p0, not_lt.mpr (le_of_lt hlt)]
    have hp0_B : p0 ∈ B := by
      dsimp only [B, p0]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply, τ, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact ⟨hp0_lt, hlt⟩
    have hcard : B.card = A.card + 1 := by
      have h1 := Finset.card_erase_of_mem hp0_B
      have h2 := Finset.erase_eq_of_notMem hp0_nA
      have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨p0, hp0_B⟩
      rw [h2] at hbij_card; omega
    change (-1 : ℤ) ^ B.card = -((-1 : ℤ) ^ A.card)
    rw [hcard, pow_succ, mul_neg_one]
  · have hp0_A : p0 ∈ A := by simp [A, p0, hp0_lt, hgt]
    have hp0_nB : p0 ∉ B := by
      dsimp only [B, p0]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply, τ, Equiv.swap_apply_left,
        Equiv.swap_apply_right, not_and]
      intro _; exact not_lt.mpr (le_of_lt hgt)
    have hcard : A.card = B.card + 1 := by
      have h1 := Finset.card_erase_of_mem hp0_A
      have h2 := Finset.erase_eq_of_notMem hp0_nB
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨p0, hp0_A⟩
      rw [h2] at hbij_card; omega
    change (-1 : ℤ) ^ B.card = -((-1 : ℤ) ^ A.card)
    rw [hcard, pow_succ, mul_neg_one, neg_neg]

lemma sign_eq_neg_one_pow_invPerm : ∀ {m : ℕ} (σ : Equiv.Perm (Fin m)),
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (invPerm σ)
  | 0, σ => by
    have : σ = 1 := Subsingleton.elim _ _
    subst this; simp [invPerm_one]
  | m + 1, σ => by
    have hmem : σ ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    have hgen : ∀ ρ, ρ ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) →
        ∀ π : Equiv.Perm (Fin (m + 1)),
          (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ (invPerm π) →
          (Equiv.Perm.sign (π * ρ) : ℤ) = (-1 : ℤ) ^ (invPerm (π * ρ)) := by
      intro ρ hρ
      induction hρ using Submonoid.closure_induction with
      | mem τ hτ =>
        obtain ⟨i, rfl⟩ := hτ
        intro π hπ
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (ne_of_lt (Fin.castSucc_lt_succ (i := i))),
          Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, hπ,
          neg_one_pow_invPerm_mul_adj]
      | one => intro π hπ; simpa using hπ
      | mul ρ₁ ρ₂ _ _ ih1 ih2 =>
        intro π hπ; rw [← mul_assoc]; exact ih2 (π * ρ₁) (ih1 π hπ)
    have h1 := hgen σ hmem 1 (by simp [invPerm_one])
    simpa using h1

def flipBits {n : ℕ} (ε : Fin n → Fin 2) (bs : List (Fin n)) : Fin n → Fin 2 :=
  bs.foldl flipBit ε

lemma flipBit_comm {n : ℕ} (x : Fin n → Fin 2) (a b : Fin n) :
    flipBit (flipBit x a) b = flipBit (flipBit x b) a := by
  by_cases hab : a = b
  · subst hab; rfl
  · funext i
    by_cases ha : i = a
    · subst ha; simp [flipBit, hab]
    · by_cases hb : i = b
      · subst hb; simp [flipBit, Ne.symm hab]
      · simp [flipBit, ha, hb]

lemma flipBits_perm {n : ℕ} (ε : Fin n → Fin 2) {bs₁ bs₂ : List (Fin n)} (hp : bs₁.Perm bs₂) :
    flipBits ε bs₁ = flipBits ε bs₂ := by
  induction hp generalizing ε with
  | nil => rfl
  | cons a _ ih => exact ih (flipBit ε a)
  | swap a b l => simp [flipBits, flipBit_comm]
  | trans _ _ ih1 ih2 => exact (ih1 ε).trans (ih2 ε)

lemma flipBits_apply {n : ℕ} (ε : Fin n → Fin 2) (bs : List (Fin n)) (i : Fin n) :
    flipBits ε bs i = if i ∈ bs then 1 else ε i := by
  induction bs generalizing ε with
  | nil => simp [flipBits]
  | cons b rest ih =>
    simp only [flipBits, List.foldl_cons] at ih ⊢
    rw [ih (flipBit ε b)]
    by_cases hi : i = b
    · subst hi; simp [flipBit]
    · simp [flipBit, hi]

lemma chainOfBits_getElem {n : ℕ} :
    ∀ (bs : List (Fin n)) (ε : Fin n → Fin 2) (t : ℕ) (ht : t < (chainOfBits ε bs).length),
      (chainOfBits ε bs)[t]'ht = flipBits ε (bs.take (t + 1))
  | [], _, _, ht => by simp [chainOfBits] at ht
  | [_], _, _, ht => by simp [chainOfBits] at ht
  | b :: b2 :: rest, ε, t, ht => by
    cases t with
    | zero => simp [chainOfBits, flipBits]
    | succ t0 =>
      simp only [chainOfBits, List.getElem_cons_succ, List.take_succ_cons, flipBits,
        List.foldl_cons]
      exact chainOfBits_getElem (b2 :: rest) (flipBit ε b) t0 (by simpa [chainOfBits] using ht)

lemma chainOfBits_append {n : ℕ} :
    ∀ (bs₁ bs₂ : List (Fin n)) (ε : Fin n → Fin 2), bs₁ ≠ [] → bs₂ ≠ [] →
      chainOfBits ε (bs₁ ++ bs₂) =
        chainOfBits ε bs₁ ++ flipBits ε bs₁ :: chainOfBits (flipBits ε bs₁) bs₂
  | [], _, _, h1, _ => absurd rfl h1
  | [b], bs₂, ε, _, h2 => by
    cases bs₂ with
    | nil => exact absurd rfl h2
    | cons c cs => simp [chainOfBits, flipBits]
  | b :: b2 :: rest, bs₂, ε, _, h2 => by
    simp only [List.cons_append, chainOfBits, flipBits, List.foldl_cons]
    have ih := chainOfBits_append (b2 :: rest) bs₂ (flipBit ε b) (by simp) h2
    simpa [flipBits] using ih

def permBits {n : ℕ} (ε ε' : Fin n → Fin 2) (π : Equiv.Perm (Fin (l1Dist ε ε'))) : List (Fin n) :=
  List.ofFn fun t : Fin (l1Dist ε ε') =>
    (diffList ε ε')[π t]'(by rw [length_diffList]; exact (π t).isLt)

def permChain {n : ℕ} (ε ε' : Fin n → Fin 2) (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    List (Fin n → Fin 2) :=
  chainOfBits ε (permBits ε ε' π)

lemma length_permBits {n : ℕ} (ε ε' : Fin n → Fin 2) (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    (permBits ε ε' π).length = l1Dist ε ε' := by simp [permBits]

lemma length_permChain {n : ℕ} (ε ε' : Fin n → Fin 2) (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    (permChain ε ε' π).length = l1Dist ε ε' - 1 := by
  rw [permChain, length_chainOfBits, length_permBits]

lemma permChain_eraseIdx_swap {n : ℕ} {ε ε' : Fin n → Fin 2}
    (π : Equiv.Perm (Fin (l1Dist ε ε'))) (j : Fin (l1Dist ε ε' - 1)) :
    let m := l1Dist ε ε'
    let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val + 1,
      by have := j.isLt; omega⟩
    (permChain ε ε' (π * τ)).eraseIdx j.val = (permChain ε ε' π).eraseIdx j.val := by
  intro m τ
  have hlen1 : ((permChain ε ε' (π * τ)).eraseIdx j.val).length = m - 2 := by
    rw [List.length_eraseIdx_of_lt (by rw [length_permChain]; exact j.isLt),
      length_permChain]; omega
  have hlen2 : ((permChain ε ε' π).eraseIdx j.val).length = m - 2 := by
    rw [List.length_eraseIdx_of_lt (by rw [length_permChain]; exact j.isLt),
      length_permChain]; omega
  apply List.ext_getElem
  · omega
  · intro t ht1 ht2
    by_cases htj : t < j.val
    · rw [List.getElem_eraseIdx_of_lt ht1 htj, List.getElem_eraseIdx_of_lt ht2 htj]
      have hc1 : (permChain ε ε' (π * τ))[t]'(by rw [length_permChain]; omega) =
          flipBits ε ((permBits ε ε' (π * τ)).take (t + 1)) :=
        chainOfBits_getElem (permBits ε ε' (π * τ)) ε t
          (by rw [length_chainOfBits, length_permBits]; omega)
      have hc2 : (permChain ε ε' π)[t]'(by rw [length_permChain]; omega) =
          flipBits ε ((permBits ε ε' π).take (t + 1)) :=
        chainOfBits_getElem (permBits ε ε' π) ε t
          (by rw [length_chainOfBits, length_permBits]; omega)
      rw [hc1, hc2]
      congr 1
      apply List.ext_getElem
      · simp [length_permBits]
      · intro s hs1 hs2
        simp only [List.getElem_take, permBits, List.getElem_ofFn, Equiv.Perm.mul_apply]
        have hs_lt : s < j.val := by simp [List.length_take] at hs1; omega
        have hτs : τ ⟨s, by omega⟩ = ⟨s, by omega⟩ :=
          Equiv.swap_apply_of_ne_of_ne (by intro e; have := congrArg Fin.val e; simp at this; omega)
            (by intro e; have := congrArg Fin.val e; simp at this; omega)
        simp [hτs]
    · rw [List.getElem_eraseIdx_of_ge ht1 (by omega), List.getElem_eraseIdx_of_ge ht2 (by omega)]
      have hc1 : (permChain ε ε' (π * τ))[t + 1]'(by rw [length_permChain]; omega) =
          flipBits ε ((permBits ε ε' (π * τ)).take (t + 2)) :=
        chainOfBits_getElem (permBits ε ε' (π * τ)) ε (t +
          1) (by rw [length_chainOfBits, length_permBits]; omega)
      have hc2 : (permChain ε ε' π)[t + 1]'(by rw [length_permChain]; omega) =
          flipBits ε ((permBits ε ε' π).take (t + 2)) :=
        chainOfBits_getElem (permBits ε ε' π) ε (t +
          1) (by rw [length_chainOfBits, length_permBits]; omega)
      rw [hc1, hc2]
      apply flipBits_perm
      have ht_le : t + 2 ≤ m := by omega
      have htake_eq : ∀ σ : Equiv.Perm (Fin m),
          (permBits ε ε' σ).take (t + 2) =
            List.ofFn fun s : Fin (t + 2) =>
              (diffList ε ε')[σ ⟨s.val, by omega⟩]'(by rw [length_diffList]; exact (σ _).isLt) := by
        intro σ
        apply List.ext_getElem
        · rw [List.length_take, length_permBits, List.length_ofFn]
          exact Nat.min_eq_left ht_le
        · intro s hs1 _
          simp only [List.getElem_take, permBits, List.getElem_ofFn]
      rw [htake_eq (π * τ), htake_eq π]
      let τ' : Equiv.Perm (Fin (t + 2)) :=
        Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
      have hτ_restrict : ∀ s : Fin (t + 2),
          τ ⟨s.val, by omega⟩ = ⟨(τ' s).val, by have := (τ' s).isLt; omega⟩ := by
        intro s
        by_cases hs1 : s.val = j.val
        · have h2 : s = ⟨j.val, by omega⟩ := Fin.ext hs1
          simp [τ, τ', h2, Equiv.swap_apply_left]
        · by_cases hs2 : s.val = j.val + 1
          · have h2 : s = ⟨j.val + 1, by omega⟩ := Fin.ext hs2
            simp [τ, τ', h2, Equiv.swap_apply_right]
          · have h1 : (⟨s.val, by omega⟩ : Fin m) ≠ ⟨j.val,
              by omega⟩ := fun e => hs1 (congrArg Fin.val e)
            have h2 : (⟨s.val, by omega⟩ : Fin m) ≠ ⟨j.val + 1,
              by omega⟩ := fun e => hs2 (congrArg Fin.val e)
            have h3 : s ≠ ⟨j.val, by omega⟩ := fun e => hs1 (congrArg Fin.val e)
            have h4 : s ≠ ⟨j.val + 1, by omega⟩ := fun e => hs2 (congrArg Fin.val e)
            simp [τ, τ', Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      have hfn_eq : (fun s : Fin (t + 2) =>
            (diffList ε ε')[(π * τ) ⟨s.val,
              by omega⟩]'(by rw [length_diffList]; exact ((π * τ) _).isLt)) =
          (fun s : Fin (t + 2) =>
            (diffList ε ε')[π ⟨(τ' s).val,
              by have := (τ' s).isLt; omega⟩]'(by rw [length_diffList]; exact (π _).isLt)) := by
        funext s; simp only [Equiv.Perm.mul_apply, hτ_restrict s]
      rw [hfn_eq]
      have hperm_fin : ((List.finRange (t + 2)).map τ').Perm (List.finRange (t + 2)) := by
        rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map τ'.injective)
          (List.nodup_finRange _)]
        intro s; simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨τ'.symm s, by simp⟩
      have hmap := hperm_fin.map (fun s : Fin (t + 2) =>
        (diffList ε ε')[π ⟨s.val, by omega⟩]'(by rw [length_diffList]; exact (π _).isLt))
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      rw [List.map_map] at hmap
      exact hmap

lemma mem_diffList {n : ℕ} {x y : Fin n → Fin 2} {i : Fin n} :
    i ∈ diffList x y ↔ x i < y i := by
  simp [diffList]

lemma nodup_diffList {n : ℕ} (x y : Fin n → Fin 2) : (diffList x y).Nodup :=
  Finset.sort_nodup _ _

lemma sorted_diffList {n : ℕ} (x y : Fin n → Fin 2) : (diffList x y).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro p q hp hq hpq
  have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (Finset.univ.filter fun i =>
    x i < y i) (· ≤ ·)) p q hp hq hpq
  have hne := List.pairwise_iff_getElem.mp (nodup_diffList x y) p q hp hq hpq
  exact lt_of_le_of_ne hle hne

lemma diffList_get_lt_iff {n : ℕ} (x y : Fin n → Fin 2) (p q : Fin (l1Dist x y)) :
    (diffList x y)[p.val]'(by rw [length_diffList]; exact p.isLt) <
      (diffList x y)[q.val]'(by rw [length_diffList]; exact q.isLt) ↔ p < q := by
  constructor
  · intro h
    rcases lt_or_ge p q with hlt | hge
    · exact hlt
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact absurd h (lt_irrefl _)
      · have h2 := List.pairwise_iff_getElem.mp (sorted_diffList x y) q.val p.val
          (by rw [length_diffList]; exact q.isLt) (by rw [length_diffList]; exact p.isLt) hgt
        exact absurd (lt_trans h h2) (lt_irrefl _)
  · intro h
    exact List.pairwise_iff_getElem.mp (sorted_diffList x y) p.val q.val
      (by rw [length_diffList]; exact p.isLt) (by rw [length_diffList]; exact q.isLt) h

lemma length_diffList_concat {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε ≤ δ) (h2 : δ ≤ ε') :
    (diffList ε δ ++ diffList δ ε').length = l1Dist ε ε' := by
  rw [List.length_append, length_diffList, length_diffList, l1Dist_add h1 h2]

lemma nodup_diffList_concat {n : ℕ} {ε δ ε' : Fin n → Fin 2} :
    (diffList ε δ ++ diffList δ ε').Nodup := by
  rw [List.nodup_append]
  refine ⟨nodup_diffList _ _, nodup_diffList _ _, ?_⟩
  intro i hi1 j hj2 hij
  subst hij
  have h1 := fin2_lt_iff.mp (mem_diffList.mp hi1)
  have h2 := fin2_lt_iff.mp (mem_diffList.mp hj2)
  rw [h1.2] at h2; exact absurd h2.1 (by decide)

lemma mem_diffList_concat_iff {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε ≤ δ) (h2 : δ ≤ ε')
    (i : Fin n) : i ∈ diffList ε δ ++ diffList δ ε' ↔ i ∈ diffList ε ε' := by
  simp only [List.mem_append, mem_diffList]
  have ha := h1 i; have hb := h2 i
  rcases fin2_eq_zero_or_one (ε i) with hε | hε <;>
    rcases fin2_eq_zero_or_one (δ i) with hδ | hδ <;>
    rcases fin2_eq_zero_or_one (ε' i) with hε' | hε' <;> simp_all

noncomputable def shufflePerm {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε ≤ δ) (h2 : δ ≤ ε') :
    Equiv.Perm (Fin (l1Dist ε ε')) :=
  let concat := diffList ε δ ++ diffList δ ε'
  let f : Fin (l1Dist ε ε') → Fin (l1Dist ε ε') := fun t =>
    ⟨(diffList ε ε').idxOf (concat[t.val]'(by rw [length_diffList_concat h1 h2]; exact t.isLt)),
      by
        have hlt_l := List.idxOf_lt_length_of_mem
          ((mem_diffList_concat_iff h1 h2 _).mp (List.getElem_mem
            (by rw [length_diffList_concat h1 h2]; exact t.isLt)))
        rwa [length_diffList] at hlt_l⟩
  have hf_get : ∀ t : Fin (l1Dist ε ε'),
      (diffList ε ε')[(f t).val]'(by rw [length_diffList]; exact (f t).isLt) =
        concat[t.val]'(by rw [length_diffList_concat h1 h2]; exact t.isLt) := fun t =>
    List.getElem_idxOf _
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ heq
    have hget : concat[t₁.val]'(by rw [length_diffList_concat h1 h2]; exact t₁.isLt) =
        concat[t₂.val]'(by rw [length_diffList_concat h1 h2]; exact t₂.isLt) := by
      rw [← hf_get t₁, ← hf_get t₂, heq]
    exact Fin.ext ((nodup_diffList_concat.getElem_inj_iff).mp hget)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

lemma diffList_get_shufflePerm {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε ≤ δ) (h2 : δ ≤ ε')
    (t : Fin (l1Dist ε ε')) :
    (diffList ε ε')[(shufflePerm h1 h2
      t).val]'(by rw [length_diffList]; exact (shufflePerm h1 h2 t).isLt) =
      (diffList ε δ ++ diffList δ ε')[t.val]'(by rw [length_diffList_concat h1 h2]; exact t.isLt) :=
  List.getElem_idxOf _

lemma invPerm_shufflePerm {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε ≤ δ) (h2 : δ ≤ ε') :
    invPerm (shufflePerm h1 h2) = invCount ε δ ε' := by
  unfold invPerm invCount
  let a := l1Dist ε δ
  let b := l1Dist δ ε'
  let concat := diffList ε δ ++ diffList δ ε'
  have hclen : concat.length = l1Dist ε ε' := length_diffList_concat h1 h2
  have ha_len : (diffList ε δ).length = a := length_diffList ε δ
  have hb_len : (diffList δ ε').length = b := length_diffList δ ε'
  refine Finset.card_bij
    (fun (p : Fin (l1Dist ε ε') × Fin (l1Dist ε ε')) _ =>
      (concat[p.1.val]'(by rw [hclen]; exact p.1.isLt),
       concat[p.2.val]'(by rw [hclen]; exact p.2.isLt))) ?_ ?_ ?_
  · intro ⟨p, q⟩ hpq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
    have hlt_c : concat[q.val]'(by rw [hclen]; exact q.isLt) <
        concat[p.val]'(by rw [hclen]; exact p.isLt) := by
      rw [← diffList_get_shufflePerm h1 h2 q, ← diffList_get_shufflePerm h1 h2 p]
      exact (diffList_get_lt_iff ε ε' _ _).mpr hpq.2
    have hp_lt_a : p.val < a := by
      by_contra hge; push Not at hge
      have hq_ge : a ≤ q.val := by have : p.val < q.val := hpq.1; omega
      have h1' : concat[p.val]'(by rw [hclen]; exact p.isLt) =
          (diffList δ ε')[p.val - a]'(by rw [hb_len]; have := l1Dist_add h1 h2; omega) := by
        dsimp only [concat]
        rw [List.getElem_append_right (by rw [ha_len]; exact hge)]
        simp only [ha_len]
      have h2' : concat[q.val]'(by rw [hclen]; exact q.isLt) =
          (diffList δ ε')[q.val - a]'(by rw [hb_len]; have := l1Dist_add h1 h2; omega) := by
        dsimp only [concat]
        rw [List.getElem_append_right (by rw [ha_len]; exact hq_ge)]
        simp only [ha_len]
      rw [h1', h2'] at hlt_c
      have hlt_ord := (diffList_get_lt_iff δ ε'
        ⟨q.val - a, by have := l1Dist_add h1 h2; omega⟩
        ⟨p.val - a, by have := l1Dist_add h1 h2; omega⟩).mp hlt_c
      have : p.val < q.val := hpq.1; have : q.val - a < p.val - a := hlt_ord; omega
    have hq_ge_a : a ≤ q.val := by
      by_contra hlt_q; push Not at hlt_q
      have h1' : concat[p.val]'(by rw [hclen]; exact p.isLt) =
          (diffList ε δ)[p.val]'(by rw [ha_len]; exact hp_lt_a) := by
        simp [concat, List.getElem_append_left (by rw [ha_len]; exact hp_lt_a)]
      have h2' : concat[q.val]'(by rw [hclen]; exact q.isLt) =
          (diffList ε δ)[q.val]'(by rw [ha_len]; exact hlt_q) := by
        simp [concat, List.getElem_append_left (by rw [ha_len]; exact hlt_q)]
      rw [h1', h2'] at hlt_c
      have hlt_ord := (diffList_get_lt_iff ε δ ⟨q.val, hlt_q⟩ ⟨p.val, hp_lt_a⟩).mp hlt_c
      have : p.val < q.val := hpq.1; have : q.val < p.val := hlt_ord; omega
    have hmem1 : concat[p.val]'(by rw [hclen]; exact p.isLt) ∈ diffList ε δ := by
      rw [show concat[p.val]'(by rw [hclen]; exact p.isLt) =
        (diffList ε δ)[p.val]'(by rw [ha_len]; exact hp_lt_a) by
          simp [concat, List.getElem_append_left (by rw [ha_len]; exact hp_lt_a)]]
      exact List.getElem_mem _
    have hmem2 : concat[q.val]'(by rw [hclen]; exact q.isLt) ∈ diffList δ ε' := by
      have h2' : concat[q.val]'(by rw [hclen]; exact q.isLt) =
          (diffList δ ε')[q.val - a]'(by rw [hb_len]; have := l1Dist_add h1 h2; omega) := by
        dsimp only [concat]
        rw [List.getElem_append_right (by rw [ha_len]; exact hq_ge_a)]
        simp only [ha_len]
      rw [h2']
      exact List.getElem_mem _
    exact ⟨mem_diffList.mp hmem1, mem_diffList.mp hmem2, hlt_c⟩
  · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
    have h1' : p₁ = p₂ :=
      Fin.ext ((nodup_diffList_concat.getElem_inj_iff).mp (congrArg Prod.fst heq))
    have h2' : q₁ = q₂ :=
      Fin.ext ((nodup_diffList_concat.getElem_inj_iff).mp (congrArg Prod.snd heq))
    exact Prod.ext h1' h2'
  · intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    obtain ⟨p1, hp1, rfl⟩ := List.getElem_of_mem (mem_diffList.mpr hij.1)
    obtain ⟨p2, hp2, rfl⟩ := List.getElem_of_mem (mem_diffList.mpr hij.2.1)
    have hadd := l1Dist_add h1 h2
    have hp1' : p1 < a := by rw [← ha_len]; exact hp1
    have hp2' : p2 < b := by rw [← hb_len]; exact hp2
    let P : Fin (l1Dist ε ε') := ⟨p1, by omega⟩
    let Q : Fin (l1Dist ε ε') := ⟨a + p2, by omega⟩
    have hcP : concat[P.val]'(by rw [hclen]; exact P.isLt) = (diffList ε δ)[p1]'hp1 := by
      simp [concat, P, List.getElem_append_left hp1]
    have hcQ : concat[Q.val]'(by rw [hclen]; exact Q.isLt) = (diffList δ ε')[p2]'hp2 := by
      dsimp only [concat, Q]
      rw [List.getElem_append_right (by rw [ha_len]; omega)]
      simp only [ha_len, Nat.add_sub_cancel_left]
    refine ⟨(P, Q), ?_, Prod.ext hcP hcQ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨show p1 < a + p2 by omega, ?_⟩
    rw [← diffList_get_lt_iff ε ε', diffList_get_shufflePerm h1 h2 Q,
      diffList_get_shufflePerm h1 h2 P, hcQ, hcP]
    exact hij.2.2

lemma sign_shufflePerm {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε ≤ δ) (h2 : δ ≤ ε') :
    (Equiv.Perm.sign (shufflePerm h1 h2) : ℤ) = (-1 : ℤ) ^ (invCount ε δ ε') := by
  rw [sign_eq_neg_one_pow_invPerm, invPerm_shufflePerm]

def blockPerm {a b m : ℕ} (hab : a + b = m)
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin m) :=
  let e : Fin a ⊕ Fin b ≃ Fin m := finSumFinEquiv.trans (finCongr hab)
  e.symm.trans ((Equiv.Perm.sumCongr π₁ π₂).trans e)

lemma blockPerm_apply_lt {a b m : ℕ} (hab : a + b = m)
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) (t : Fin m) (ht : t.val < a) :
    (blockPerm hab π₁ π₂ t).val = (π₁ ⟨t.val, ht⟩).val := by
  let e : Fin a ⊕ Fin b ≃ Fin m := finSumFinEquiv.trans (finCongr hab)
  have he : e (Sum.inl ⟨t.val, ht⟩) = t := by
    apply Fin.ext; simp [e, finSumFinEquiv]
  have hsymm : e.symm t = Sum.inl ⟨t.val, ht⟩ := e.symm_apply_eq.mpr he.symm
  change (e (Equiv.Perm.sumCongr π₁ π₂ (e.symm t))).val = _
  rw [hsymm]; simp [e, finSumFinEquiv]

lemma blockPerm_apply_ge {a b m : ℕ} (hab : a + b = m)
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) (t : Fin m) (ht : a ≤ t.val) :
    (blockPerm hab π₁ π₂ t).val = a + (π₂ ⟨t.val - a, by omega⟩).val := by
  let e : Fin a ⊕ Fin b ≃ Fin m := finSumFinEquiv.trans (finCongr hab)
  have he : e (Sum.inr ⟨t.val - a, by omega⟩) = t := by
    apply Fin.ext; simp [e, finSumFinEquiv]; omega
  have hsymm : e.symm t = Sum.inr ⟨t.val - a, by omega⟩ := e.symm_apply_eq.mpr he.symm
  change (e (Equiv.Perm.sumCongr π₁ π₂ (e.symm t))).val = _
  rw [hsymm]; simp [e, finSumFinEquiv]

lemma invPerm_blockPerm {a b m : ℕ} (hab : a + b = m)
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) :
    invPerm (blockPerm hab π₁ π₂) = invPerm π₁ + invPerm π₂ := by
  unfold invPerm
  let S := Finset.univ.filter fun p : Fin m × Fin m =>
    p.1 < p.2 ∧ blockPerm hab π₁ π₂ p.2 < blockPerm hab π₁ π₂ p.1
  let S₁ := S.filter fun p => p.2.val < a
  let S₂ := S.filter fun p => a ≤ p.1.val
  have hS_eq : S = S₁ ∪ S₂ := by
    ext ⟨p, q⟩
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpq
      by_cases hqa : q.val < a
      · exact Or.inl ⟨hpq, hqa⟩
      · by_cases hpa : a ≤ p.val
        · exact Or.inr ⟨hpq, hpa⟩
        · exfalso
          have hp_lt : p.val < a := by omega
          have hq_ge : a ≤ q.val := by omega
          have h1 := blockPerm_apply_lt hab π₁ π₂ p hp_lt
          have h2 := blockPerm_apply_ge hab π₁ π₂ q hq_ge
          have hinv : (blockPerm hab π₁ π₂ q).val < (blockPerm hab π₁ π₂ p).val :=
            (Finset.mem_filter.mp hpq).2.2
          have := (π₁ ⟨p.val, hp_lt⟩).isLt
          omega
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro ⟨p, q⟩ h1 h2
    have hlt : p.val < q.val := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
    have hqa : q.val < a := (Finset.mem_filter.mp h1).2
    have hpa : a ≤ p.val := (Finset.mem_filter.mp h2).2
    omega
  have hc1 : S₁.card = (Finset.univ.filter fun p : Fin a × Fin a =>
    p.1 < p.2 ∧ π₁ p.2 < π₁ p.1).card := by
    refine Finset.card_bij
      (fun (p : Fin m × Fin m) hp =>
        (⟨p.1.val, by
          have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have hqa : p.2.val < a := (Finset.mem_filter.mp hp).2
          omega⟩,
         ⟨p.2.val, (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_
    · intro ⟨p, q⟩ hpq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).2
      have hqa : q.val < a := (Finset.mem_filter.mp hpq).2
      have hpa : p.val < a := lt_trans h1.1 hqa
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h1.1, ?_⟩
      change (π₁ ⟨q.val, hqa⟩).val < (π₁ ⟨p.val, hpa⟩).val
      rw [← blockPerm_apply_lt hab π₁ π₂ q hqa, ← blockPerm_apply_lt hab π₁ π₂ p hpa]
      exact h1.2
    · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      exact Prod.ext (Fin.ext (congrArg (fun x : Fin a × Fin a => x.1.val) heq))
        (Fin.ext (congrArg (fun x : Fin a × Fin a => x.2.val) heq))
    · intro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      refine ⟨(⟨p.val, by omega⟩, ⟨q.val, by omega⟩), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hpq.1, ?_⟩, q.isLt⟩
      change (blockPerm hab π₁ π₂ ⟨q.val, by omega⟩).val < (blockPerm hab π₁ π₂ ⟨p.val,
        by omega⟩).val
      rw [blockPerm_apply_lt hab π₁ π₂ _ q.isLt, blockPerm_apply_lt hab π₁ π₂ _ p.isLt]
      exact hpq.2
  have hc2 : S₂.card = (Finset.univ.filter fun p : Fin b × Fin b =>
    p.1 < p.2 ∧ π₂ p.2 < π₂ p.1).card := by
    refine Finset.card_bij
      (fun (p : Fin m × Fin m) hp =>
        (⟨p.1.val - a, by
          have hpa : a ≤ p.1.val := (Finset.mem_filter.mp hp).2
          have := p.1.isLt; omega⟩,
         ⟨p.2.val - a, by
          have hpa : a ≤ p.1.val := (Finset.mem_filter.mp hp).2
          have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have := p.2.isLt; omega⟩)) ?_ ?_ ?_
    · intro ⟨p, q⟩ hpq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpq).1).2
      have hpa : a ≤ p.val := (Finset.mem_filter.mp hpq).2
      have hqa : a ≤ q.val := le_of_lt (lt_of_le_of_lt hpa h1.1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt_sub : p.val - a < q.val - a := by have : p.val < q.val := h1.1; omega
      refine ⟨hlt_sub, ?_⟩
      have hinv : (blockPerm hab π₁ π₂ q).val < (blockPerm hab π₁ π₂ p).val := h1.2
      rw [blockPerm_apply_ge hab π₁ π₂ q hqa, blockPerm_apply_ge hab π₁ π₂ p hpa] at hinv
      change (π₂ ⟨q.val - a, by have := q.isLt; omega⟩).val < (π₂ ⟨p.val - a,
        by have := p.isLt; omega⟩).val
      omega
    · intro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 heq
      have hp1 : a ≤ p₁.val := (Finset.mem_filter.mp h1).2
      have hq1 : a ≤ q₁.val :=
        le_of_lt (lt_of_le_of_lt hp1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1)
      have hp2 : a ≤ p₂.val := (Finset.mem_filter.mp h2).2
      have hq2 : a ≤ q₂.val :=
        le_of_lt (lt_of_le_of_lt hp2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1)
      have e1 : p₁.val - a = p₂.val - a := congrArg (fun x : Fin b × Fin b => x.1.val) heq
      have e2 : q₁.val - a = q₂.val - a := congrArg (fun x : Fin b × Fin b => x.2.val) heq
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · change p₁.val = p₂.val; omega
      · change q₁.val = q₂.val; omega
    · intro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
      refine ⟨(⟨a + p.val, by have := p.isLt; omega⟩, ⟨a + q.val, by have := q.isLt; omega⟩), ?_,
        Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))⟩
      simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨show a + p.val < a + q.val by have : p.val < q.val := hpq.1; omega, ?_⟩, by omega⟩
      change (blockPerm hab π₁ π₂ ⟨a + q.val, by have := q.isLt; omega⟩).val <
        (blockPerm hab π₁ π₂ ⟨a + p.val, by have := p.isLt; omega⟩).val
      rw [blockPerm_apply_ge hab π₁ π₂ _ (by simp), blockPerm_apply_ge hab π₁ π₂ _ (by simp)]
      simp only [Nat.add_sub_cancel_left]
      have hq_eq : (⟨q.val, by have := q.isLt; omega⟩ : Fin b) = q := Fin.ext rfl
      have hp_eq : (⟨p.val, by have := p.isLt; omega⟩ : Fin b) = p := Fin.ext rfl
      rw [hq_eq, hp_eq]
      have : (π₂ q).val < (π₂ p).val := hpq.2
      omega
  change S.card = _
  rw [hS_eq, Finset.card_union_of_disjoint hdisj, hc1, hc2]

lemma sign_blockPerm {a b m : ℕ} (hab : a + b = m)
    (π₁ : Equiv.Perm (Fin a)) (π₂ : Equiv.Perm (Fin b)) :
    (Equiv.Perm.sign (blockPerm hab π₁ π₂) : ℤ) =
      (Equiv.Perm.sign π₁ : ℤ) * (Equiv.Perm.sign π₂ : ℤ) := by
  rw [sign_eq_neg_one_pow_invPerm, sign_eq_neg_one_pow_invPerm, sign_eq_neg_one_pow_invPerm,
    invPerm_blockPerm, pow_add]

lemma mem_permBits_iff {n : ℕ} (ε ε' : Fin n → Fin 2) (π : Equiv.Perm (Fin (l1Dist ε ε')))
    (i : Fin n) : i ∈ permBits ε ε' π ↔ ε i < ε' i := by
  rw [← mem_diffList]
  constructor
  · intro hi
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hi
    simp only [permBits, List.getElem_ofFn]
    exact List.getElem_mem _
  · intro hi
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hi
    have hs' : s < l1Dist ε ε' := by rw [← length_diffList]; exact hs
    let t : Fin (l1Dist ε ε') := π.symm ⟨s, hs'⟩
    have hget : (permBits ε ε' π)[t.val]'(by rw [length_permBits]; exact t.isLt) =
        (diffList ε ε')[s]'hs := by
      simp [permBits, t]
    rw [← hget]
    exact List.getElem_mem _

lemma nodup_permBits {n : ℕ} (ε ε' : Fin n → Fin 2) (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    (permBits ε ε' π).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨p, hp⟩ ⟨q, hq⟩ heq
  simp only [permBits, List.getElem_ofFn] at heq
  have h1 : (π ⟨p, by rw [length_permBits] at hp; exact hp⟩).val =
      (π ⟨q, by rw [length_permBits] at hq; exact hq⟩).val :=
    ((nodup_diffList ε ε').getElem_inj_iff).mp heq
  have h2 := π.injective (Fin.ext h1)
  exact Fin.ext (congrArg (Fin.val (n := l1Dist ε ε')) h2)

lemma flipBits_permBits {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε ≤ ε')
    (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    flipBits ε (permBits ε ε' π) = ε' := by
  funext i
  simp only [flipBits_apply, mem_permBits_iff]
  have hi := h i
  rcases fin2_eq_zero_or_one (ε i) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (ε' i) with h1 | h1 <;> simp_all

lemma isStrictChain_permChain {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε')
    (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    IsStrictChain ε ε' (permChain ε ε' π) :=
  isStrictChain_chainOfBits (permBits ε ε' π) ε ε' (nodup_permBits ε ε' π)
    (by
      intro hnil
      have := congrArg List.length hnil
      rw [length_permBits, List.length_nil] at this
      have := l1Dist_pos_of_lt h; omega)
    (mem_permBits_iff ε ε' π) (le_of_lt h)

lemma permBits_shuffle_mul_block {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε ≤ δ) (h2 : δ ≤ ε')
    (π₁ : Equiv.Perm (Fin (l1Dist ε δ))) (π₂ : Equiv.Perm (Fin (l1Dist δ ε'))) :
    permBits ε ε' (shufflePerm h1 h2 * blockPerm (l1Dist_add h1 h2) π₁ π₂) =
      permBits ε δ π₁ ++ permBits δ ε' π₂ := by
  have hab := l1Dist_add h1 h2
  apply List.ext_getElem
  · rw [length_permBits, List.length_append, length_permBits, length_permBits, hab]
  · intro t ht1 ht2
    rw [length_permBits] at ht1
    have hL :
      (permBits ε ε' (shufflePerm h1 h2 * blockPerm hab π₁
      π₂))[t]'(by rw [length_permBits]; exact ht1) =
        (diffList ε δ ++ diffList δ ε')[(blockPerm hab π₁ π₂ ⟨t, ht1⟩).val]'(by
          rw [length_diffList_concat h1 h2]; exact (blockPerm hab π₁ π₂ ⟨t, ht1⟩).isLt) := by
      simp only [permBits, List.getElem_ofFn, Equiv.Perm.mul_apply]
      exact diffList_get_shufflePerm h1 h2 (blockPerm hab π₁ π₂ ⟨t, ht1⟩)
    rw [hL]
    by_cases hta : t < l1Dist ε δ
    · have hb := blockPerm_apply_lt hab π₁ π₂ ⟨t, ht1⟩ hta
      rw [List.getElem_append_left (by rw [length_diffList, hb]; exact (π₁ ⟨t, hta⟩).isLt),
        List.getElem_append_left (by rw [length_permBits]; exact hta)]
      simp only [permBits, List.getElem_ofFn, hb]; rfl
    · have hge : l1Dist ε δ ≤ t := by omega
      have hb := blockPerm_apply_ge hab π₁ π₂ ⟨t, ht1⟩ hge
      rw [List.getElem_append_right (by rw [length_diffList, hb]; omega),
        List.getElem_append_right (by rw [length_permBits]; exact hge)]
      simp only [permBits, List.getElem_ofFn, length_diffList, List.length_ofFn, hb,
        Nat.add_sub_cancel_left]; rfl

lemma permChain_shuffle_mul_block {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε < δ) (h2 : δ < ε')
    (π₁ : Equiv.Perm (Fin (l1Dist ε δ))) (π₂ : Equiv.Perm (Fin (l1Dist δ ε'))) :
    permChain ε ε'
        (shufflePerm (le_of_lt h1) (le_of_lt h2) *
          blockPerm (l1Dist_add (le_of_lt h1) (le_of_lt h2)) π₁ π₂) =
      permChain ε δ π₁ ++ δ :: permChain δ ε' π₂ := by
  unfold permChain
  rw [permBits_shuffle_mul_block (le_of_lt h1) (le_of_lt h2) π₁ π₂,
    chainOfBits_append _ _ _
      (by
        intro e; have := congrArg List.length e; rw [length_permBits, List.length_nil] at this
        have := l1Dist_pos_of_lt h1; omega)
      (by
        intro e; have := congrArg List.length e; rw [length_permBits, List.length_nil] at this
        have := l1Dist_pos_of_lt h2; omega),
    flipBits_permBits (le_of_lt h1) π₁]

lemma sum_perm_fin_eq_sum_Ioo {n : ℕ} {β : Type*} [AddCommMonoid β]
    {ε ε' : Fin n → Fin 2} (hlt : ε < ε')
    (f : Equiv.Perm (Fin (l1Dist ε ε')) → Fin (l1Dist ε ε' - 1) → β) :
    (∑ π : Equiv.Perm (Fin (l1Dist ε ε')), ∑ j : Fin (l1Dist ε ε' - 1), f π j) =
    ∑ δ ∈ (Finset.Ioo ε ε').attach,
      ∑ π₁ : Equiv.Perm (Fin (l1Dist ε δ.1)),
        ∑ π₂ : Equiv.Perm (Fin (l1Dist δ.1 ε')),
          f (shufflePerm (le_of_lt (Finset.mem_Ioo.mp δ.2).1)
                (le_of_lt (Finset.mem_Ioo.mp δ.2).2) *
              blockPerm (l1Dist_add (le_of_lt (Finset.mem_Ioo.mp δ.2).1)
                (le_of_lt (Finset.mem_Ioo.mp δ.2).2)) π₁ π₂)
            ⟨l1Dist ε δ.1 - 1, by
              have h1 := l1Dist_pos_of_lt (Finset.mem_Ioo.mp δ.2).1
              have h2 := l1Dist_pos_of_lt (Finset.mem_Ioo.mp δ.2).2
              have ha := l1Dist_add (le_of_lt (Finset.mem_Ioo.mp δ.2).1)
                (le_of_lt (Finset.mem_Ioo.mp δ.2).2)
              omega⟩ := by
  symm
  let T := Σ δ : {x // x ∈ Finset.Ioo ε ε'},
    Equiv.Perm (Fin (l1Dist ε δ.1)) × Equiv.Perm (Fin (l1Dist δ.1 ε'))
  have hL :
      (∑ δ ∈ (Finset.Ioo ε ε').attach,
        ∑ π₁ : Equiv.Perm (Fin (l1Dist ε δ.1)),
          ∑ π₂ : Equiv.Perm (Fin (l1Dist δ.1 ε')),
            f (shufflePerm (le_of_lt (Finset.mem_Ioo.mp δ.2).1)
                  (le_of_lt (Finset.mem_Ioo.mp δ.2).2) *
                blockPerm (l1Dist_add (le_of_lt (Finset.mem_Ioo.mp δ.2).1)
                  (le_of_lt (Finset.mem_Ioo.mp δ.2).2)) π₁ π₂)
              ⟨l1Dist ε δ.1 - 1, by
                have h1 := l1Dist_pos_of_lt (Finset.mem_Ioo.mp δ.2).1
                have h2 := l1Dist_pos_of_lt (Finset.mem_Ioo.mp δ.2).2
                have ha := l1Dist_add (le_of_lt (Finset.mem_Ioo.mp δ.2).1)
                  (le_of_lt (Finset.mem_Ioo.mp δ.2).2)
                omega⟩) =
      ∑ x : T,
        f (shufflePerm (le_of_lt (Finset.mem_Ioo.mp x.1.2).1)
              (le_of_lt (Finset.mem_Ioo.mp x.1.2).2) *
            blockPerm (l1Dist_add (le_of_lt (Finset.mem_Ioo.mp x.1.2).1)
              (le_of_lt (Finset.mem_Ioo.mp x.1.2).2)) x.2.1 x.2.2)
          ⟨l1Dist ε x.1.1 - 1, by
            have h1 := l1Dist_pos_of_lt (Finset.mem_Ioo.mp x.1.2).1
            have h2 := l1Dist_pos_of_lt (Finset.mem_Ioo.mp x.1.2).2
            have ha := l1Dist_add (le_of_lt (Finset.mem_Ioo.mp x.1.2).1)
              (le_of_lt (Finset.mem_Ioo.mp x.1.2).2)
            omega⟩ := by
    rw [Fintype.sum_sigma]
    have huniv : (Finset.univ : Finset {x // x ∈ Finset.Ioo ε ε'}) = (Finset.Ioo ε ε').attach := rfl
    rw [huniv]
    apply Finset.sum_congr rfl; intro δ _
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hR :
      (∑ π : Equiv.Perm (Fin (l1Dist ε ε')), ∑ j : Fin (l1Dist ε ε' - 1), f π j) =
      ∑ p : Equiv.Perm (Fin (l1Dist ε ε')) × Fin (l1Dist ε ε' - 1), f p.1 p.2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hL, hR]
  let φ : T → Equiv.Perm (Fin (l1Dist ε ε')) × Fin (l1Dist ε ε' - 1) := fun x =>
    (shufflePerm (le_of_lt (Finset.mem_Ioo.mp x.1.2).1)
        (le_of_lt (Finset.mem_Ioo.mp x.1.2).2) *
      blockPerm (l1Dist_add (le_of_lt (Finset.mem_Ioo.mp x.1.2).1)
        (le_of_lt (Finset.mem_Ioo.mp x.1.2).2)) x.2.1 x.2.2,
     ⟨l1Dist ε x.1.1 - 1, by
       have h1 := l1Dist_pos_of_lt (Finset.mem_Ioo.mp x.1.2).1
       have h2 := l1Dist_pos_of_lt (Finset.mem_Ioo.mp x.1.2).2
       have ha := l1Dist_add (le_of_lt (Finset.mem_Ioo.mp x.1.2).1)
         (le_of_lt (Finset.mem_Ioo.mp x.1.2).2)
       omega⟩)
  refine Finset.sum_bij (fun x _ => φ x) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · -- Injectivity of φ
    intro ⟨δ₁, π₁, π₂⟩ _ ⟨δ₂, ρ₁, ρ₂⟩ _ heq
    have hπ : (φ ⟨δ₁, π₁, π₂⟩).1 = (φ ⟨δ₂, ρ₁, ρ₂⟩).1 := congrArg Prod.fst heq
    have hj : ((φ ⟨δ₁, π₁, π₂⟩).2).val = ((φ ⟨δ₂, ρ₁, ρ₂⟩).2).val :=
      congrArg (fun p => p.2.val) heq
    have hδ1_pos := l1Dist_pos_of_lt (Finset.mem_Ioo.mp δ₁.2).1
    have hδ2_pos := l1Dist_pos_of_lt (Finset.mem_Ioo.mp δ₂.2).1
    have hlen_eq : l1Dist ε δ₁.1 = l1Dist ε δ₂.1 := by dsimp [φ] at hj; omega
    have hchain_eq : permChain ε ε' (φ ⟨δ₁, π₁, π₂⟩).1 = permChain ε ε' (φ ⟨δ₂, ρ₁, ρ₂⟩).1 :=
      congrArg (permChain ε ε') hπ
    rw [permChain_shuffle_mul_block (Finset.mem_Ioo.mp δ₁.2).1 (Finset.mem_Ioo.mp δ₁.2).2 π₁ π₂,
      permChain_shuffle_mul_block (Finset.mem_Ioo.mp δ₂.2).1 (Finset.mem_Ioo.mp δ₂.2).2 ρ₁ ρ₂]
      at hchain_eq
    have hδ_sub : δ₁ = δ₂ := by
      have hget := congrArg (fun l : List (Fin n → Fin 2) =>
        l[l1Dist ε δ₁.1 - 1]?.getD ε) hchain_eq
      have hL1 : (permChain ε δ₁.1 π₁).length = l1Dist ε δ₁.1 - 1 := length_permChain _ _ _
      have hL2 : (permChain ε δ₂.1 ρ₁).length = l1Dist ε δ₁.1 - 1 := by
        rw [length_permChain, hlen_eq]
      simp [hL1, hL2] at hget
      exact hget
    subst hδ_sub
    dsimp only [φ] at hπ
    have hblk := mul_left_cancel hπ
    have hπ1 : π₁ = ρ₁ := by
      ext t
      have ha := l1Dist_add (le_of_lt (Finset.mem_Ioo.mp δ₁.2).1)
        (le_of_lt (Finset.mem_Ioo.mp δ₁.2).2)
      have h := congrArg (fun σ : Equiv.Perm (Fin (l1Dist ε ε')) =>
        (σ ⟨t.val, by have := t.isLt; omega⟩).val) hblk
      rw [blockPerm_apply_lt ha π₁ π₂ _ t.isLt, blockPerm_apply_lt ha ρ₁ ρ₂ _ t.isLt] at h
      exact h
    have hπ2 : π₂ = ρ₂ := by
      ext t
      have ha := l1Dist_add (le_of_lt (Finset.mem_Ioo.mp δ₁.2).1)
        (le_of_lt (Finset.mem_Ioo.mp δ₁.2).2)
      have h := congrArg (fun σ : Equiv.Perm (Fin (l1Dist ε ε')) =>
        (σ ⟨l1Dist ε δ₁.1 + t.val, by have := t.isLt; omega⟩).val) hblk
      rw [blockPerm_apply_ge ha π₁ π₂ _ (by simp), blockPerm_apply_ge ha ρ₁ ρ₂ _ (by simp)] at h
      simp only [Nat.add_sub_cancel_left] at h
      have ht_eq : (⟨t.val, by have := t.isLt; omega⟩ : Fin (l1Dist δ₁.1 ε')) = t := Fin.ext rfl
      rw [ht_eq] at h; omega
    subst hπ1; subst hπ2; rfl
  · -- Surjectivity of φ
    intro ⟨π, j⟩ _
    have hsc := isStrictChain_permChain hlt π
    have hj_lt : j.val < (permChain ε ε' π).length := by rw [length_permChain]; exact j.isLt
    let δ : Fin n → Fin 2 := (permChain ε ε' π)[j.val]'hj_lt
    have hδ_mem_chain : δ ∈ permChain ε ε' π := List.getElem_mem hj_lt
    have hδ_Ioo : δ ∈ Finset.Ioo ε ε' := by
      rw [Finset.mem_Ioo]
      have h1 : ε < δ := (List.pairwise_cons.mp hsc).1 δ (by simp [hδ_mem_chain])
      have h2 : δ < ε' := (List.pairwise_append.mp (List.pairwise_cons.mp hsc).2).2.2 δ
        hδ_mem_chain ε' (by simp)
      exact ⟨h1, h2⟩
    have hδ_eq : δ = flipBits ε ((permBits ε ε' π).take (j.val + 1)) :=
      chainOfBits_getElem (permBits ε ε' π) ε j.val hj_lt
    have htake_mem : ∀ i : Fin n, i ∈ (permBits ε ε' π).take (j.val + 1) ↔ ε i < δ i := by
      intro i
      rw [hδ_eq, flipBits_apply]
      constructor
      · intro hi
        have hmem_all : i ∈ permBits ε ε' π := List.mem_of_mem_take hi
        have hε0 : ε i = 0 := (fin2_lt_iff.mp ((mem_permBits_iff ε ε' π i).mp hmem_all)).1
        simp [hi, hε0]
      · intro hlt_i
        by_contra hnot
        simp [hnot] at hlt_i
    have htake_len : ((permBits ε ε' π).take (j.val + 1)).length = j.val + 1 := by
      rw [List.length_take, length_permBits]; omega
    have htake_nd : ((permBits ε ε' π).take (j.val + 1)).Nodup :=
      (nodup_permBits ε ε' π).sublist (List.take_sublist _ _)
    have hl1_δ : l1Dist ε δ = j.val + 1 := by
      have hfs : ((permBits ε ε' π).take (j.val + 1)).toFinset =
          Finset.univ.filter fun i : Fin n => ε i < δ i := by
        ext i; simp [htake_mem]
      unfold l1Dist
      rw [← hfs, List.toFinset_card_of_nodup htake_nd, htake_len]
    have h1 := (Finset.mem_Ioo.mp hδ_Ioo).1
    have h2 := (Finset.mem_Ioo.mp hδ_Ioo).2
    have hab := l1Dist_add (le_of_lt h1) (le_of_lt h2)
    let sh := shufflePerm (le_of_lt h1) (le_of_lt h2)
    let σ : Equiv.Perm (Fin (l1Dist ε ε')) := sh⁻¹ * π
    have hσ_lt : ∀ t : Fin (l1Dist ε ε'), t.val < l1Dist ε δ → (σ t).val < l1Dist ε δ := by
      intro t ht
      have hc : (diffList ε δ ++ diffList δ ε')[(σ t).val]'(by
          rw [length_diffList_concat (le_of_lt h1) (le_of_lt h2)]; exact (σ t).isLt) =
        (permBits ε ε' π)[t.val]'(by rw [length_permBits]; exact t.isLt) := by
        rw [← diffList_get_shufflePerm (le_of_lt h1) (le_of_lt h2) (σ t)]
        simp [σ, sh, permBits]
      have hmem_take : (permBits ε ε' π)[t.val]'(by rw [length_permBits]; exact t.isLt) ∈
          (permBits ε ε' π).take (j.val + 1) := by
        have ht' : t.val < ((permBits ε ε' π).take (j.val + 1)).length := by omega
        have := List.getElem_mem ht'
        simpa [List.getElem_take] using this
      have hmem_l : (diffList ε δ ++ diffList δ ε')[(σ t).val]'(by
          rw [length_diffList_concat (le_of_lt h1) (le_of_lt h2)]; exact
            (σ t).isLt) ∈ diffList ε δ := by
        rw [hc, mem_diffList]; exact (htake_mem _).mp hmem_take
      by_contra hge; push Not at hge
      have hmem_r : (diffList ε δ ++ diffList δ ε')[(σ t).val]'(by
          rw [length_diffList_concat (le_of_lt h1) (le_of_lt h2)]; exact
            (σ t).isLt) ∈ diffList δ ε' := by
        rw [List.getElem_append_right (by rw [length_diffList]; exact hge)]
        exact List.getElem_mem _
      have h_1 := fin2_lt_iff.mp (mem_diffList.mp hmem_l)
      have h_2 := fin2_lt_iff.mp (mem_diffList.mp hmem_r)
      rw [h_1.2] at h_2; exact absurd h_2.1 (by decide)
    let f1 : Fin (l1Dist ε δ) → Fin (l1Dist ε δ) := fun t =>
      ⟨(σ ⟨t.val, by have := t.isLt; omega⟩).val, hσ_lt ⟨t.val, by have := t.isLt; omega⟩ t.isLt⟩
    have hf1_inj : Function.Injective f1 := by
      intro t₁ t₂ heq
      have hval : (σ ⟨t₁.val, by have := t₁.isLt; omega⟩).val =
          (σ ⟨t₂.val, by have := t₂.isLt; omega⟩).val := congrArg (Fin.val (n := l1Dist ε δ)) heq
      have h2 := congrArg (Fin.val (n := l1Dist ε ε')) (σ.injective (Fin.ext hval))
      exact Fin.ext h2
    let π₁ : Equiv.Perm (Fin (l1Dist ε δ)) :=
      Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
    have hσ_ge : ∀ t : Fin (l1Dist ε ε'), l1Dist ε δ ≤ t.val → l1Dist ε δ ≤ (σ t).val := by
      intro t ht
      by_contra hlt_σ; push Not at hlt_σ
      obtain ⟨s, hs⟩ := π₁.surjective ⟨(σ t).val, hlt_σ⟩
      have hval : (σ ⟨s.val, by have := s.isLt; omega⟩).val = (σ t).val :=
        congrArg (Fin.val (n := l1Dist ε δ)) hs
      have heq := σ.injective (Fin.ext hval)
      have : s.val = t.val := congrArg (Fin.val (n := l1Dist ε ε')) heq
      have := s.isLt; omega
    let f2 : Fin (l1Dist δ ε') → Fin (l1Dist δ ε') := fun t =>
      ⟨(σ ⟨l1Dist ε δ + t.val, by have := t.isLt; omega⟩).val - l1Dist ε δ, by
        have := (σ ⟨l1Dist ε δ + t.val, by have := t.isLt; omega⟩).isLt; omega⟩
    have hf2_inj : Function.Injective f2 := by
      intro t₁ t₂ heq
      have h1' := hσ_ge ⟨l1Dist ε δ + t₁.val, by have := t₁.isLt; omega⟩ (by simp)
      have h2' := hσ_ge ⟨l1Dist ε δ + t₂.val, by have := t₂.isLt; omega⟩ (by simp)
      have hval : (σ ⟨l1Dist ε δ + t₁.val, by have := t₁.isLt; omega⟩).val =
          (σ ⟨l1Dist ε δ + t₂.val, by have := t₂.isLt; omega⟩).val := by
        have := congrArg (Fin.val (n := l1Dist δ ε')) heq; dsimp [f2] at this; omega
      have heq' := congrArg (Fin.val (n := l1Dist ε ε')) (σ.injective (Fin.ext hval))
      dsimp only at heq'
      exact Fin.ext (by omega)
    let π₂ : Equiv.Perm (Fin (l1Dist δ ε')) :=
      Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2_inj)
    have hblk_eq : blockPerm hab π₁ π₂ = σ := by
      ext t
      by_cases hta : t.val < l1Dist ε δ
      · rw [blockPerm_apply_lt hab π₁ π₂ t hta]; rfl
      · have hge : l1Dist ε δ ≤ t.val := by omega
        rw [blockPerm_apply_ge hab π₁ π₂ t hge]
        have hσg := hσ_ge t hge
        have hsub : (⟨l1Dist ε δ + (t.val - l1Dist ε δ), by have := t.isLt; omega⟩ :
            Fin (l1Dist ε ε')) = t := Fin.ext (by simp; omega)
        change l1Dist ε δ +
            ((σ ⟨l1Dist ε δ + (t.val - l1Dist ε δ), by have := t.isLt; omega⟩).val - l1Dist ε δ) =
          (σ t).val
        rw [hsub]; omega
    refine ⟨⟨⟨δ, hδ_Ioo⟩, π₁, π₂⟩, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · dsimp only [φ]; rw [hblk_eq]; simp [σ, sh]
    · apply Fin.ext; dsimp only [φ]; omega

lemma sum_perm_sign_eq_zero_of_mul_swap {m : ℕ} {β : Type*} [AddCommGroup β]
    (τ : Equiv.Perm (Fin m)) (hτ : Equiv.Perm.sign τ = -1)
    (g : Equiv.Perm (Fin m) → β) (hg : ∀ π, g (π * τ) = g π) :
    ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) • g π = 0 := by
  let A : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter fun π => Equiv.Perm.sign π = 1
  let B : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter fun π => Equiv.Perm.sign π = -1
  have hU : (Finset.univ : Finset (Equiv.Perm (Fin m))) = A ∪ B := by
    ext π; simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    exact Int.units_eq_one_or (Equiv.Perm.sign π)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro π hA hB
    have h1 := (Finset.mem_filter.mp hA).2
    have h2 := (Finset.mem_filter.mp hB).2
    rw [h1] at h2; exact absurd (congrArg Units.val h2) (by decide)
  have hsumA : ∑ π ∈ A, (Equiv.Perm.sign π : ℤ) • g π = ∑ π ∈ A, g π :=
    Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2, Units.val_one, one_smul]
  have hsumB : ∑ π ∈ B, (Equiv.Perm.sign π : ℤ) • g π = -(∑ π ∈ A, g π) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun π _ => π * τ⁻¹) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_ ?_
    · intro π hπ
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have hB := (Finset.mem_filter.mp hπ).2
      rw [Equiv.Perm.sign_mul, map_inv, hB, hτ]; simp
    · intro π hπ
      refine ⟨π * τ, ?_, by simp [mul_assoc]⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      have hA := (Finset.mem_filter.mp hπ).2
      rw [Equiv.Perm.sign_mul, hA, hτ, one_mul]
    · intro π hπ
      have hB := (Finset.mem_filter.mp hπ).2
      rw [hB, Units.val_neg, Units.val_one, neg_one_smul]
      have hEq := hg (π * τ⁻¹)
      simp only [mul_assoc, inv_mul_cancel, mul_one] at hEq
      rw [hEq]
  rw [hU, Finset.sum_union hdisj, hsumA, hsumB, add_neg_cancel]

noncomputable def ThetaVec {n : ℕ} (ε ε' : Fin n → Fin 2) : ChainVec n :=
  ∑ π : Equiv.Perm (Fin (l1Dist ε ε')),
    (Equiv.Perm.sign π : ℤ) • Psi ε ε' (permChain ε ε' π)

theorem ThetaVec_eq_single_nil {n : ℕ} :
    ∀ (m : ℕ) (ε ε' : Fin n → Fin 2), ε < ε' → l1Dist ε ε' = m →
      ThetaVec ε ε' = Finsupp.single [] 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ε ε' hlt hm
    have hm_pos : 1 ≤ m := by rw [← hm]; exact l1Dist_pos_of_lt hlt
    by_cases hm1 : m = 1
    · -- Base case m = 1: single trivial permutation!
      unfold ThetaVec
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (l1Dist ε ε')))]
      · have hnil : permChain ε ε' 1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_permChain, hm, hm1])
        have hlex : lexMid ε ε' = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_lexMid, hm, hm1])
        rw [hnil, Psi_nil, hlex]; simp
      · intro π _ hne
        exfalso; apply hne; ext ⟨t, ht⟩
        have h1 : t = 0 := by omega
        have h2 : (π ⟨t, ht⟩).val = 0 := by have := (π ⟨t, ht⟩).isLt; omega
        subst h1; exact h2
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Inductive step m ≥ 2!
      have hm2 : 2 ≤ m := by omega
      have hne_pc : ∀ π : Equiv.Perm (Fin (l1Dist ε ε')), permChain ε ε' π ≠ [] := by
        intro π h0
        have := congrArg List.length h0
        rw [length_permChain, List.length_nil] at this; omega
      have hpull : ThetaVec ε ε' =
          hVec ε ε' (∑ π : Equiv.Perm (Fin (l1Dist ε ε')),
            (Equiv.Perm.sign π : ℤ) • B_Psi ε ε' (permChain ε ε' π)) := by
        unfold ThetaVec
        rw [map_sum]
        apply Finset.sum_congr rfl; intro π _
        rw [Psi_of_ne_nil ε ε' (hne_pc π), map_zsmul]
      rw [hpull]
      let F_er (π : Equiv.Perm (Fin (l1Dist ε ε'))) (j : Fin (l1Dist ε ε' - 1)) : ChainVec n :=
        ((-1 : ℤ) ^ (l1Dist ε ε' - 1 - j.val)) •
          Psi ε ε' ((permChain ε ε' π).eraseIdx j.val)
      let F_cp (π : Equiv.Perm (Fin (l1Dist ε ε'))) (j : Fin (l1Dist ε ε' - 1)) : ChainVec n :=
        -((-1 : ℤ) ^ (l1Dist ε ε' - 1 - j.val)) •
          compVec ((permChain ε ε' π).get ⟨j.val, by rw [length_permChain]; exact j.isLt⟩)
            (Psi ((permChain ε ε' π).get ⟨j.val, by rw [length_permChain]; exact j.isLt⟩) ε'
              ((permChain ε ε' π).drop (j.val + 1)))
            (Psi ε ((permChain ε ε' π).get ⟨j.val, by rw [length_permChain]; exact j.isLt⟩)
              ((permChain ε ε' π).take j.val))
      have hsplit_B :
          (∑ π : Equiv.Perm (Fin (l1Dist ε ε')),
            (Equiv.Perm.sign π : ℤ) • B_Psi ε ε' (permChain ε ε' π)) =
          (∑ j : Fin (l1Dist ε ε' - 1), ∑ π : Equiv.Perm (Fin (l1Dist ε ε')),
            (Equiv.Perm.sign π : ℤ) • F_er π j) +
          (∑ π : Equiv.Perm (Fin (l1Dist ε ε')), ∑ j : Fin (l1Dist ε ε' - 1),
            (Equiv.Perm.sign π : ℤ) • F_cp π j) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j π => (Equiv.Perm.sign π : ℤ) • F_er π j)]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro π _
        rw [← Finset.sum_add_distrib, B_Psi, Finset.smul_sum]
        refine Finset.sum_bij
          (fun j _ => ⟨j.val, by have := length_permChain ε ε' π; have := j.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ heq => Fin.ext (congrArg (Fin.val (n := l1Dist ε ε' - 1)) heq))
          (fun j _ => ⟨⟨j.val, by rw [length_permChain]; exact j.isLt⟩, Finset.mem_univ _, rfl⟩) ?_
        intro j _
        have hlen_pc : (permChain ε ε' π).length = l1Dist ε ε' - 1 := length_permChain ε ε' π
        have hexp : (permChain ε ε' π).length - j.val = l1Dist ε ε' - 1 - j.val := by omega
        dsimp only [F_er, F_cp]
        rw [hexp, smul_sub, smul_sub, neg_smul, smul_neg, sub_eq_add_neg]
      have hEr_zero :
          (∑ j : Fin (l1Dist ε ε' - 1), ∑ π : Equiv.Perm (Fin (l1Dist ε ε')),
            (Equiv.Perm.sign π : ℤ) • F_er π j) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        let τ : Equiv.Perm (Fin (l1Dist ε ε')) :=
          Equiv.swap ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩
        have hτ_ne : (⟨j.val, by have := j.isLt; omega⟩ : Fin (l1Dist ε ε')) ≠
            ⟨j.val + 1, by have := j.isLt; omega⟩ := by
          intro e; have := congrArg Fin.val e; simp at this
        exact sum_perm_sign_eq_zero_of_mul_swap τ (Equiv.Perm.sign_swap hτ_ne)
          (fun π => F_er π j) (fun π => by dsimp only [F_er]; rw [permChain_eraseIdx_swap π j])
      have hCp_eq :
          (∑ π : Equiv.Perm (Fin (l1Dist ε ε')), ∑ j : Fin (l1Dist ε ε' - 1),
            (Equiv.Perm.sign π : ℤ) • F_cp π j) = dSingle ε ε' [] := by
        rw [sum_perm_fin_eq_sum_Ioo hlt (fun π j => (Equiv.Perm.sign π : ℤ) • F_cp π j),
          dSingle_nil, ← Finset.sum_attach (Finset.Ioo ε ε')]
        apply Finset.sum_congr rfl; intro δ _
        have h1 := (Finset.mem_Ioo.mp δ.2).1
        have h2 := (Finset.mem_Ioo.mp δ.2).2
        have ha_pos := l1Dist_pos_of_lt h1
        have hb_pos := l1Dist_pos_of_lt h2
        have hab := l1Dist_add (le_of_lt h1) (le_of_lt h2)
        have hterm : ∀ (π₁ : Equiv.Perm (Fin (l1Dist ε δ.1))) (π₂ : Equiv.Perm (Fin
          (l1Dist δ.1 ε'))),
            (Equiv.Perm.sign (shufflePerm (le_of_lt h1) (le_of_lt h2) * blockPerm hab π₁ π₂) : ℤ) •
              F_cp (shufflePerm (le_of_lt h1) (le_of_lt h2) * blockPerm hab π₁ π₂)
                ⟨l1Dist ε δ.1 - 1, by omega⟩ =
            sgnCube ε δ.1 ε' •
              compVec δ.1
                ((Equiv.Perm.sign π₂ : ℤ) • Psi δ.1 ε' (permChain δ.1 ε' π₂))
                ((Equiv.Perm.sign π₁ : ℤ) • Psi ε δ.1 (permChain ε δ.1 π₁)) := by
          intro π₁ π₂
          dsimp only [F_cp]
          have hpc := permChain_shuffle_mul_block h1 h2 π₁ π₂
          have hL1 : (permChain ε δ.1 π₁).length = l1Dist ε δ.1 - 1 := length_permChain _ _ _
          have hget : (permChain ε ε' (shufflePerm (le_of_lt h1)
            (le_of_lt h2) * blockPerm hab π₁ π₂)).get
              ⟨l1Dist ε δ.1 - 1, by rw [length_permChain]; omega⟩ = δ.1 := by
            simp [hpc, List.get_eq_getElem, List.getElem_append_right (le_of_eq hL1), hL1]
          have htake : (permChain ε ε' (shufflePerm (le_of_lt h1)
            (le_of_lt h2) * blockPerm hab π₁ π₂)).take
              (l1Dist ε δ.1 - 1) = permChain ε δ.1 π₁ := by
            rw [hpc, List.take_append_of_le_length (le_of_eq hL1.symm), ← hL1, List.take_length]
          have hdrop : (permChain ε ε' (shufflePerm (le_of_lt h1)
            (le_of_lt h2) * blockPerm hab π₁ π₂)).drop
              (l1Dist ε δ.1 - 1 + 1) = permChain δ.1 ε' π₂ := by
            have hadd1 : l1Dist ε δ.1 - 1 + 1 = (permChain ε δ.1 π₁).length + 1 := by omega
            rw [hpc, hadd1, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
            simp
          rw [hget, htake, hdrop]
          rw [Equiv.Perm.sign_mul, Units.val_mul, sign_shufflePerm, sign_blockPerm]
          rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, smul_smul, smul_smul]
          congr 1
          have hexp : l1Dist ε ε' - 1 - (l1Dist ε δ.1 - 1) = l1Dist δ.1 ε' := by omega
          rw [hexp, sgnCube, pow_add]
          ring
        simp_rw [hterm, ← Finset.smul_sum]
        have hsum_comp :
            (∑ π₁ : Equiv.Perm (Fin (l1Dist ε δ.1)),
              ∑ π₂ : Equiv.Perm (Fin (l1Dist δ.1 ε')),
                compVec δ.1 ((Equiv.Perm.sign π₂ : ℤ) • Psi δ.1 ε' (permChain δ.1 ε' π₂))
                  ((Equiv.Perm.sign π₁ : ℤ) • Psi ε δ.1 (permChain ε δ.1 π₁))) =
            compVec δ.1 (ThetaVec δ.1 ε') (ThetaVec ε δ.1) := by
          unfold ThetaVec
          rw [map_sum]
          apply Finset.sum_congr rfl; intro π₁ _
          rw [map_sum, LinearMap.sum_apply]
        rw [hsum_comp]
        have hT1 : ThetaVec ε δ.1 = Finsupp.single [] 1 :=
          ih (l1Dist ε δ.1) (by omega) ε δ.1 h1 rfl
        have hT2 : ThetaVec δ.1 ε' = Finsupp.single [] 1 :=
          ih (l1Dist δ.1 ε') (by omega) δ.1 ε' h2 rfl
        rw [hT1, hT2, compVec_single, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one,
          List.nil_append]
      rw [hsplit_B, hEr_zero, zero_add, hCp_eq]
      obtain ⟨_, _, hh_nil, hh_pos, _⟩ := hVec_props m ε ε' hlt hm
      have h1 := hh_pos 0 (Finsupp.single [] 1) (validVec_single (by simp [IsStrictChain, hlt]) 1)
        (homogLen_single [] 1) (by omega)
      rw [hh_nil, map_zero, zero_add, dVec_single, one_smul] at h1
      exact h1

section SignAlgebra

variable {k : Type u} [CommRing k]

lemma parityOp_comp_of_shifts {A B : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    {f : Total A →ₗ[k] Total B} {d : ℤ} (hf : ShiftsDegree f d) :
    (parityOp (k := k) B).comp f =
      (if d % 2 = 0 then (1 : ℤ) else -1) • f.comp (parityOp (k := k) A) := by
  apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.lof_eq_of, parityOp_of,
    map_zsmul]
  rw [hf i x, parityOp_of, smul_smul]
  congr 1
  have hmod : (i + d) % 2 = (i % 2 + d % 2) % 2 := Int.add_emod i d 2
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hd with hd | hd <;> simp [hmod, hi, hd]

lemma tauSign_sq {n : ℕ} (ε ε' : Fin n → Fin 2) : tauSign ε ε' * tauSign ε ε' = 1 := by
  unfold tauSign
  rw [← pow_add]
  exact (Even.add_self _).neg_one_pow

lemma tauSign_self {n : ℕ} (ε : Fin n → Fin 2) : tauSign ε ε = 1 := by
  unfold tauSign
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n =>
      ε p.1 = 1 ∧ ε p.2 = 0 ∧ ε p.2 = 1 ∧ p.2 < p.1) = ∅ := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  simp [h1, l1Dist_self]

lemma baseInv_cocycle {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε ≤ δ) (h2 : δ ≤ ε') :
    (Finset.univ.filter fun p : Fin n × Fin n =>
      ε p.1 = 1 ∧ ε p.2 = 0 ∧ δ p.2 = 1 ∧ p.2 < p.1).card +
    (Finset.univ.filter fun p : Fin n × Fin n =>
      δ p.1 = 1 ∧ δ p.2 = 0 ∧ ε' p.2 = 1 ∧ p.2 < p.1).card =
    (Finset.univ.filter fun p : Fin n × Fin n =>
      ε p.1 = 1 ∧ ε p.2 = 0 ∧ ε' p.2 = 1 ∧ p.2 < p.1).card +
    invCount ε δ ε' := by
  let S_ε := Finset.univ.filter fun p : Fin n × Fin n =>
    ε p.1 = 1 ∧ ε p.2 = 0 ∧ δ p.2 = 1 ∧ p.2 < p.1
  let S_0B := Finset.univ.filter fun p : Fin n × Fin n =>
    ε p.1 = 1 ∧ δ p.2 = 0 ∧ ε' p.2 = 1 ∧ p.2 < p.1
  let S_AB := Finset.univ.filter fun p : Fin n × Fin n => ε p.1 < δ p.1 ∧ δ p.2 < ε' p.2 ∧ p.2 < p.1
  have hL : (Finset.univ.filter fun p : Fin n × Fin n =>
    δ p.1 = 1 ∧ δ p.2 = 0 ∧ ε' p.2 = 1 ∧ p.2 < p.1).card =
      S_0B.card + S_AB.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨i, j⟩
      simp only [S_0B, S_AB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        fin2_lt_iff]
      have h1i := h1 i; have h1j := h1 j; have h2j := h2 j
      rcases fin2_eq_zero_or_one (ε i) with hεi | hεi <;>
        rcases fin2_eq_zero_or_one (δ i) with hδi | hδi <;>
        rcases fin2_eq_zero_or_one (δ j) with hδj | hδj <;>
        rcases fin2_eq_zero_or_one (ε' j) with hε'j | hε'j <;> simp_all
    · rw [Finset.disjoint_filter]
      intro ⟨i, j⟩ _ ha hb
      have hb1 := fin2_lt_iff.mp hb.1
      rw [ha.1] at hb1; exact absurd hb1.1 (by decide)
  have hR : (Finset.univ.filter fun p : Fin n × Fin n =>
    ε p.1 = 1 ∧ ε p.2 = 0 ∧ ε' p.2 = 1 ∧ p.2 < p.1).card =
      S_ε.card + S_0B.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨i, j⟩
      simp only [S_ε, S_0B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1j := h1 j; have h2j := h2 j
      rcases fin2_eq_zero_or_one (ε j) with hεj | hεj <;>
        rcases fin2_eq_zero_or_one (δ j) with hδj | hδj <;>
        rcases fin2_eq_zero_or_one (ε' j) with hε'j | hε'j <;> simp_all
    · rw [Finset.disjoint_filter]
      intro ⟨i, j⟩ _ ha hb
      rw [ha.2.2.1] at hb; exact absurd hb.2.1 (by decide)
  change S_ε.card + _ = _ + S_AB.card
  omega

lemma tri_add (a b : ℕ) : (a + b) * (a + b - 1) / 2 =
  a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have h2 : ∀ m : ℕ, 2 ∣ m * (m - 1) := by
    intro m; rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · refine ⟨(2 * r + 1) * r, ?_⟩
      have : 2 * r + 1 - 1 = 2 * r := by omega
      rw [this]; ring
  have hmul : 2 * ((a + b) * (a + b - 1) / 2) =
      2 * (a * (a - 1) / 2 + b * (b - 1) / 2 + a * b) := by
    rw [Nat.mul_div_cancel' (h2 (a + b)), mul_add, mul_add,
      Nat.mul_div_cancel' (h2 a), Nat.mul_div_cancel' (h2 b)]
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        have h1 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
        have h2' : a + 1 - 1 = a := by omega
        have h3' : b + 1 - 1 = b := by omega
        rw [h1, h2', h3']; ring
  omega

lemma signedComp_eq {n : ℕ} {ε δ ε' : Fin n → Fin 2}
    {C : (Fin n → Fin 2) → ℤ → Type u}
    [∀ x i, AddCommGroup (C x i)] [∀ x i, Module k (C x i)]
    (h1 : ε ≤ δ) (h2 : δ ≤ ε')
    (D₁ : Total (C ε) →ₗ[k] Total (C δ))
    (D₂ : Total (C δ) →ₗ[k] Total (C ε'))
    (hsh1 : ShiftsDegree D₁ ((l1Dist ε δ : ℤ) - 1)) :
    (tauSign δ ε' • D₂.comp (if l1Dist δ ε' % 2 = 1 then parityOp (C δ) else LinearMap.id)).comp
      (tauSign ε δ • D₁.comp (if l1Dist ε δ % 2 = 1 then parityOp (C ε) else LinearMap.id)) =
    ((-1 : ℤ) ^ (l1Dist δ ε' + invCount ε δ ε')) •
      (tauSign ε ε' • (D₂.comp D₁).comp
        (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id)) := by
  let a := l1Dist ε δ
  let b := l1Dist δ ε'
  have hm : l1Dist ε ε' = a + b := (l1Dist_add h1 h2).symm
  have hE_comm :
      (if b % 2 = 1 then parityOp (k := k) (C δ) else LinearMap.id).comp
        (D₁.comp (if a % 2 = 1 then parityOp (k := k) (C ε) else LinearMap.id)) =
      ((-1 : ℤ) ^ ((a + 1) * b)) •
        D₁.comp (if (a + b) % 2 = 1 then parityOp (k := k) (C ε) else LinearMap.id) := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have hab : (a + b) % 2 = 0 := by omega
      have hev : Even ((a + 1) * b) := by
        rw [Nat.even_iff, Nat.mul_mod, Nat.add_mod, ha, hb]
      simp [ha, hb, hab, hev.neg_one_pow]
    · have hab : (a + b) % 2 = 1 := by omega
      have hodd : Odd ((a + 1) * b) := by
        rw [Nat.odd_iff, Nat.mul_mod, Nat.add_mod, ha, hb]
      have hsh_mod : (((l1Dist ε δ : ℤ) - 1) % 2) = 1 := by change (((a : ℤ) - 1) % 2) = 1; omega
      simp only [ha, hb, hab, zero_ne_one, ↓reduceIte, LinearMap.comp_id, hodd.neg_one_pow]
      rw [parityOp_comp_of_shifts hsh1, hsh_mod]
      simp
    · have hab : (a + b) % 2 = 1 := by omega
      have hev : Even ((a + 1) * b) := by
        rw [Nat.even_iff, Nat.mul_mod, Nat.add_mod, ha, hb]
      simp [ha, hb, hab, hev.neg_one_pow]
    · have hab : (a + b) % 2 = 0 := by omega
      have hev : Even ((a + 1) * b) := by
        rw [Nat.even_iff, Nat.mul_mod, Nat.add_mod, ha, hb]
      have hsh_mod : (((a : ℤ) - 1) % 2) = 0 := by omega
      simp only [ha, hb, hab, ↓reduceIte, hev.neg_one_pow, one_smul]
      rw [← LinearMap.comp_assoc, parityOp_comp_of_shifts hsh1, hsh_mod]
      simp [LinearMap.comp_assoc, parityOp_comp_parityOp]
  have hsign : tauSign δ ε' * tauSign ε δ * (-1 : ℤ) ^ ((a + 1) * b) =
      (-1 : ℤ) ^ (b + invCount ε δ ε') * tauSign ε ε' := by
    unfold tauSign
    rw [← pow_add, ← pow_add, ← pow_add]
    have hbi := baseInv_cocycle h1 h2
    have htri := tri_add a b
    have hmod :
        ((Finset.univ.filter fun p : Fin n × Fin n =>
          δ p.1 = 1 ∧ δ p.2 = 0 ∧ ε' p.2 = 1 ∧ p.2 < p.1).card +
          b * (b - 1) / 2 +
        ((Finset.univ.filter fun p : Fin n × Fin n =>
          ε p.1 = 1 ∧ ε p.2 = 0 ∧ δ p.2 = 1 ∧ p.2 < p.1).card +
          a * (a - 1) / 2) + (a + 1) * b) % 2 =
        (b + invCount ε δ ε' +
        ((Finset.univ.filter fun p : Fin n × Fin n =>
          ε p.1 = 1 ∧ ε p.2 = 0 ∧ ε' p.2 = 1 ∧ p.2 < p.1).card +
          l1Dist ε ε' * (l1Dist ε ε' - 1) / 2)) % 2 := by
      have hmul : (a + 1) * b = a * b + b := by ring
      rw [hm, htri, hmul]; omega
    rcases Nat.mod_two_eq_zero_or_one _ with h0 | h0
    · rw [(Nat.even_iff.mpr h0).neg_one_pow, (Nat.even_iff.mpr (hmod.symm.trans h0)).neg_one_pow]
    · rw [(Nat.odd_iff.mpr h0).neg_one_pow, (Nat.odd_iff.mpr (hmod.symm.trans h0)).neg_one_pow]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc]
  rw [smul_comm (tauSign ε δ)]
  change tauSign δ ε' • (tauSign ε δ • (D₂.comp ((if b % 2 =
    1 then parityOp (C δ) else LinearMap.id).comp
    (D₁.comp (if a % 2 = 1 then parityOp (C ε) else LinearMap.id))))) = _
  rw [hE_comm, LinearMap.comp_smul, smul_smul, smul_smul, smul_smul, hsign, hm]

lemma signedRaw_dHom_sub_sum {n : ℕ}
    (C : (Fin n → Fin 2) → ℤ → Type u)
    [∀ ε i, AddCommGroup (C ε i)] [∀ ε i, Module k (C ε i)]
    (D : ∀ (ε ε' : Fin n → Fin 2), ε ≤ ε' → Total (C ε) →ₗ[k] Total (C ε'))
    (hsh : ∀ ε ε' (h : ε ≤ ε'), ShiftsDegree (D ε ε' h) ((l1Dist ε ε' : ℤ) - 1))
    {ε ε' : Fin n → Fin 2} (h : ε < ε') :
    let sD := fun (x y : Fin n → Fin 2) (hxy : x ≤ y) =>
      tauSign x y • (D x y hxy).comp (if l1Dist x y % 2 = 1 then parityOp (C x) else LinearMap.id)
    ((D ε' ε' le_rfl).comp (sD ε ε' (le_of_lt h)) -
      ((-1 : ℤ) ^ (l1Dist ε ε' - 1)) • (sD ε ε' (le_of_lt h)).comp (D ε ε le_rfl)) -
      ∑ δ ∈ (Finset.Ioo ε ε').attach,
        sgnCube ε δ.1 ε' •
          (sD δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
            (sD ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1)) =
    tauSign ε ε' •
      (∑ δ ∈ (Finset.Icc ε ε').attach,
        (D δ.1 ε' (Finset.mem_Icc.mp δ.2).2).comp (D ε δ.1 (Finset.mem_Icc.mp δ.2).1)).comp
        (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) := by
  intro sD
  have hm_pos : 1 ≤ l1Dist ε ε' := l1Dist_pos_of_lt h
  have hle : ε ≤ ε' := le_of_lt h
  have hIcc_split :
      (∑ δ ∈ (Finset.Icc ε ε').attach,
        (D δ.1 ε' (Finset.mem_Icc.mp δ.2).2).comp (D ε δ.1 (Finset.mem_Icc.mp δ.2).1)) =
      (D ε' ε' le_rfl).comp (D ε ε' hle) + (D ε ε' hle).comp (D ε ε le_rfl) +
      ∑ δ ∈ (Finset.Ioo ε ε').attach,
        (D δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
          (D ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1)) := by
    let p_last : {δ // δ ∈ Finset.Icc ε ε'} := ⟨ε', Finset.mem_Icc.mpr ⟨hle, le_rfl⟩⟩
    let p_first : {δ // δ ∈ Finset.Icc ε ε'} := ⟨ε, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩
    have hne : p_first ≠ p_last := fun e => ne_of_lt h (congrArg Subtype.val e)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ p_last)]
    have hmem_first : p_first ∈ (Finset.Icc ε ε').attach.erase p_last :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_attach _ _⟩
    rw [← Finset.add_sum_erase _ _ hmem_first, ← add_assoc]
    congr 1
    refine Finset.sum_bij (fun x hx =>
      ⟨x.1, by
        have hx1 := (Finset.mem_erase.mp hx).1
        have hx2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hIcc := Finset.mem_Icc.mp x.2
        exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne hIcc.1 (fun e => hx1 (Subtype.ext e.symm)),
          lt_of_le_of_ne hIcc.2 (fun e => hx2 (Subtype.ext e))⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun x₁ _ x₂ _ heq =>
        Subtype.ext (congrArg (Subtype.val : {δ // δ ∈ Finset.Ioo ε ε'} → _) heq))
      (fun y _ =>
        let hy := Finset.mem_Ioo.mp y.2
        ⟨⟨y.1, Finset.mem_Icc.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩,
          Finset.mem_erase.mpr ⟨fun e => ne_of_gt hy.1 (congrArg Subtype.val e),
            Finset.mem_erase.mpr ⟨fun e => ne_of_lt hy.2 (congrArg Subtype.val e),
              Finset.mem_attach _ _⟩⟩,
          Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  have htop : (D ε' ε' le_rfl).comp (sD ε ε' hle) =
      tauSign ε ε' • ((D ε' ε' le_rfl).comp (D ε ε' hle)).comp
        (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) := by
    have hsc := signedComp_eq (k := k) (C := C) hle le_rfl (D ε ε' hle) (D ε' ε' le_rfl)
      (hsh ε ε' hle)
    have hinv0 : invCount ε ε' ε' = 0 := by simp [invCount]
    simpa [sD, tauSign_self, l1Dist_self, hinv0] using hsc
  have hbot : -((-1 : ℤ) ^ (l1Dist ε ε' - 1)) • (sD ε ε' hle).comp (D ε ε le_rfl) =
      tauSign ε ε' • ((D ε ε' hle).comp (D ε ε le_rfl)).comp
        (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) := by
    have hsc := signedComp_eq (k := k) (C := C) le_rfl hle (D ε ε le_rfl) (D ε ε' hle)
      (hsh ε ε le_rfl)
    have hinv0 : invCount ε ε ε' = 0 := by simp [invCount]
    simp only [tauSign_self, l1Dist_self, Nat.zero_mod, zero_ne_one, ↓reduceIte, LinearMap.comp_id,
      one_smul, add_zero, hinv0] at hsc
    dsimp only [sD] at hsc ⊢
    rw [hsc, smul_smul]
    have hpow : -((-1 : ℤ) ^ (l1Dist ε ε' - 1)) * ((-1 : ℤ) ^ l1Dist ε ε') = 1 := by
      have hm_eq : l1Dist ε ε' = (l1Dist ε ε' - 1) + 1 := by omega
      rw [hm_eq, pow_succ, mul_neg_one, neg_mul_neg, ← pow_add]
      exact (Even.add_self _).neg_one_pow
    rw [hpow, one_smul]
  have hmid : ∀ δ : {x // x ∈ Finset.Ioo ε ε'},
      -(sgnCube ε δ.1 ε' •
        (sD δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
          (sD ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1))) =
      tauSign ε ε' •
        ((D δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
          (D ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1))).comp
          (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) := by
    intro δ
    have hδ := Finset.mem_Ioo.mp δ.2
    have hsc := signedComp_eq (k := k) (C := C) (le_of_lt hδ.1) (le_of_lt hδ.2)
      (D ε δ.1 (le_of_lt hδ.1)) (D δ.1 ε' (le_of_lt hδ.2)) (hsh ε δ.1 (le_of_lt hδ.1))
    dsimp only [sD]
    rw [hsc, ← neg_smul, smul_smul, sgnCube, neg_neg, ← pow_add,
      (Even.add_self _).neg_one_pow, one_smul]
  rw [hIcc_split]
  have hcomp_sum :
      ((D ε' ε' le_rfl).comp (D ε ε' hle) + (D ε ε' hle).comp (D ε ε le_rfl) +
        ∑ δ ∈ (Finset.Ioo ε ε').attach,
          (D δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
            (D ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1))).comp
        (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) =
      ((D ε' ε' le_rfl).comp (D ε ε' hle)).comp
          (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) +
      ((D ε ε' hle).comp (D ε ε le_rfl)).comp
          (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) +
      ∑ δ ∈ (Finset.Ioo ε ε').attach,
        ((D δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
          (D ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1))).comp
          (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) := by
    apply LinearMap.ext; intro x
    simp [LinearMap.sum_apply]
  rw [hcomp_sum, smul_add, smul_add, Finset.smul_sum, ← htop, ← hbot]
  have hmid_sum :
      ∑ δ ∈ (Finset.Ioo ε ε').attach,
        tauSign ε ε' •
          ((D δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
            (D ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1))).comp
            (if l1Dist ε ε' % 2 = 1 then parityOp (C ε) else LinearMap.id) =
      -(∑ δ ∈ (Finset.Ioo ε ε').attach,
        sgnCube ε δ.1 ε' •
          (sD δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
            (sD ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun δ _ => (hmid δ).symm
  rw [hmid_sum, neg_smul]
  abel

lemma signedD_dHom_eq {n : ℕ} (H : Hypercube k n) {ε ε' : Fin n → Fin 2} (h : ε < ε') :
    dHom (H.vertexComplex ε) (H.vertexComplex ε') (l1Dist ε ε' - 1) (signedD H ε ε' (le_of_lt h)) =
      ∑ δ ∈ (Finset.Ioo ε ε').attach,
        sgnCube ε δ.1 ε' •
          (signedD H δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
            (signedD H ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1)) := by
  have heq := signedRaw_dHom_sub_sum H.C H.D H.shifts h
  dsimp only at heq
  rw [H.hypercube_eq ε ε' (le_of_lt h), LinearMap.zero_comp, smul_zero] at heq
  exact sub_eq_zero.mp heq

lemma signedD_shifts {n : ℕ} (H : Hypercube k n) {ε ε' : Fin n → Fin 2} (h : ε ≤ ε') :
    ShiftsDegree (signedD H ε ε' h) ((l1Dist ε ε' : ℤ) - 1) := by
  unfold signedD
  apply shiftsDegree_zsmul
  have hE : ShiftsDegree (if l1Dist ε ε' % 2 = 1 then parityOp (k :=
    k) (H.C ε) else LinearMap.id) 0 := by
    split_ifs
    · exact shiftsDegree_parityOp
    · exact shiftsDegree_id
  simpa using shiftsDegree_comp hE (H.shifts ε ε' h)

noncomputable def hypercubeOfSigned {n : ℕ}
    (X : (Fin n → Fin 2) → ChainComplex k)
    (Dtilde : ∀ (ε ε' : Fin n → Fin 2), ε < ε' → Total (X ε).C →ₗ[k] Total (X ε').C)
    (hsh : ∀ ε ε' (h : ε < ε'), ShiftsDegree (Dtilde ε ε' h) ((l1Dist ε ε' : ℤ) - 1))
    (hd : ∀ ε ε' (h : ε < ε'),
      dHom (X ε) (X ε') (l1Dist ε ε' - 1) (Dtilde ε ε' h) =
        ∑ δ ∈ (Finset.Ioo ε ε').attach,
          sgnCube ε δ.1 ε' •
            (Dtilde δ.1 ε' (Finset.mem_Ioo.mp δ.2).2).comp
              (Dtilde ε δ.1 (Finset.mem_Ioo.mp δ.2).1)) :
    Hypercube k n := by
  classical
  let D_raw : ∀ (ε ε' : Fin n → Fin 2), ε ≤ ε' → Total (X ε).C →ₗ[k] Total (X ε').C :=
    fun ε ε' h =>
      if hlt : ε < ε' then
        tauSign ε ε' •
          (Dtilde ε ε' hlt).comp (if l1Dist ε ε' % 2 = 1 then parityOp (X ε).C else LinearMap.id)
      else
        Eq.rec (motive := fun y _ => Total (X ε).C →ₗ[k] Total (X y).C) (X ε).d
          (eq_of_le_of_not_lt h hlt)
  have hD_self : ∀ ε, D_raw ε ε le_rfl = (X ε).d := by
    intro ε; simp [D_raw]
  have hD_shifts : ∀ ε ε' (h : ε ≤ ε'), ShiftsDegree (D_raw ε ε' h) ((l1Dist ε ε' : ℤ) - 1) := by
    intro ε ε' h
    dsimp only [D_raw]
    by_cases hlt : ε < ε'
    · rw [dif_pos hlt]
      apply shiftsDegree_zsmul
      have hE : ShiftsDegree
          (if l1Dist ε ε' % 2 = 1 then parityOp (k := k) (X ε).C else LinearMap.id) 0 := by
        split_ifs
        · exact shiftsDegree_parityOp
        · exact shiftsDegree_id
      simpa using shiftsDegree_comp hE (hsh ε ε' hlt)
    · rw [dif_neg hlt]
      have heq : ε = ε' := eq_of_le_of_not_lt h hlt
      subst heq; simpa [l1Dist_self] using (X ε).d_shifts
  have hD_signed : ∀ ε ε' (h : ε < ε'),
      tauSign ε ε' • (D_raw ε ε' (le_of_lt h)).comp
        (if l1Dist ε ε' % 2 = 1 then parityOp (X ε).C else LinearMap.id) = Dtilde ε ε' h := by
    intro ε ε' h
    dsimp only [D_raw]
    rw [dif_pos h, LinearMap.smul_comp, smul_smul, tauSign_sq, one_smul, LinearMap.comp_assoc]
    split_ifs
    · rw [parityOp_comp_parityOp, LinearMap.comp_id]
    · simp only [LinearMap.comp_id]
  exact
    { C := fun ε => (X ε).C
      instAdd := fun ε => (X ε).instAdd
      instMod := fun ε => (X ε).instMod
      D := D_raw
      shifts := hD_shifts
      hypercube_eq := by
        intro ε ε' hle
        by_cases hlt : ε < ε'
        · have heq := signedRaw_dHom_sub_sum (fun x => (X x).C) D_raw hD_shifts hlt
          dsimp only at heq
          have hLHS0 :
              ((D_raw ε' ε' le_rfl).comp
                (tauSign ε ε' • (D_raw ε ε' (le_of_lt hlt)).comp
                  (if l1Dist ε ε' % 2 = 1 then parityOp (X ε).C else LinearMap.id)) -
                ((-1 : ℤ) ^ (l1Dist ε ε' - 1)) •
                  (tauSign ε ε' • (D_raw ε ε' (le_of_lt hlt)).comp
                    (if l1Dist ε ε' % 2 = 1 then parityOp (X ε).C else LinearMap.id)).comp
                    (D_raw ε ε le_rfl)) -
              ∑ δ ∈ (Finset.Ioo ε ε').attach,
                sgnCube ε δ.1 ε' •
                  (tauSign δ.1 ε' • (D_raw δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
                    (if l1Dist δ.1 ε' % 2 = 1 then parityOp (X δ.1).C else LinearMap.id)).comp
                  (tauSign ε δ.1 • (D_raw ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1)).comp
                    (if l1Dist ε δ.1 % 2 = 1 then parityOp (X ε).C else LinearMap.id)) = 0 := by
            rw [hD_self ε', hD_self ε, hD_signed ε ε' hlt]
            have hsum_eq :
                ∑ δ ∈ (Finset.Ioo ε ε').attach,
                  sgnCube ε δ.1 ε' •
                    (tauSign δ.1 ε' • (D_raw δ.1 ε' (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
                      (if l1Dist δ.1 ε' % 2 = 1 then parityOp (X δ.1).C else LinearMap.id)).comp
                    (tauSign ε δ.1 • (D_raw ε δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1)).comp
                      (if l1Dist ε δ.1 % 2 = 1 then parityOp (X ε).C else LinearMap.id)) =
                ∑ δ ∈ (Finset.Ioo ε ε').attach,
                  sgnCube ε δ.1 ε' •
                    (Dtilde δ.1 ε' (Finset.mem_Ioo.mp δ.2).2).comp
                      (Dtilde ε δ.1 (Finset.mem_Ioo.mp δ.2).1) := by
              apply Finset.sum_congr rfl; intro δ _
              rw [hD_signed δ.1 ε' (Finset.mem_Ioo.mp δ.2).2,
                hD_signed ε δ.1 (Finset.mem_Ioo.mp δ.2).1]
            rw [hsum_eq, ← dHom, hd ε ε' hlt, sub_self]
          rw [hLHS0] at heq
          let E := if l1Dist ε ε' % 2 = 1 then parityOp (k := k) (X ε).C else LinearMap.id
          have hEE : E.comp E = LinearMap.id := by
            dsimp only [E]; split_ifs
            · exact parityOp_comp_parityOp
            · exact LinearMap.comp_id _
          have hstep := congrArg (fun g => (tauSign ε ε' • g).comp E) heq.symm
          change (tauSign ε ε' • (tauSign ε ε' • (∑ δ ∈ (Finset.Icc ε ε').attach,
            (D_raw δ.1 ε' (Finset.mem_Icc.mp δ.2).2).comp
              (D_raw ε δ.1 (Finset.mem_Icc.mp δ.2).1)).comp E)).comp E =
            (tauSign ε ε' • (0 : Total (X ε).C →ₗ[k] Total (X ε').C)).comp E at hstep
          rw [smul_zero, LinearMap.zero_comp, smul_smul, tauSign_sq, one_smul,
            LinearMap.comp_assoc, hEE, LinearMap.comp_id] at hstep
          exact hstep
        · have heq : ε = ε' := eq_of_le_of_not_lt hle hlt
          subst heq
          rw [Finset.sum_eq_single ⟨ε, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩]
          · rw [hD_self]; exact (X ε).d_comp_d
          · intro δ _ hne
            exact absurd (Subtype.ext (le_antisymm (Finset.mem_Icc.mp δ.2).2
              (Finset.mem_Icc.mp δ.2).1)) hne
          · intro h; exact absurd (Finset.mem_attach _ _) h }

lemma chainComplex_eq_of_d {A B : ChainComplex k} (hC : A.C = B.C)
    (hA : HEq A.instAdd B.instAdd) (hM : HEq A.instMod B.instMod) (hd : HEq A.d B.d) :
    A = B := by
  cases A; cases B; simp only at hC; subst hC; cases hA; cases hM; cases hd; rfl

lemma hypercubeOfSigned_vertexComplex {n : ℕ}
    (X : (Fin n → Fin 2) → ChainComplex k)
    (Dtilde : ∀ (ε ε' : Fin n → Fin 2), ε < ε' → Total (X ε).C →ₗ[k] Total (X ε').C)
    (hsh : ∀ ε ε' (h : ε < ε'), ShiftsDegree (Dtilde ε ε' h) ((l1Dist ε ε' : ℤ) - 1))
    (hd : ∀ ε ε' (h : ε < ε'),
      dHom (X ε) (X ε') (l1Dist ε ε' - 1) (Dtilde ε ε' h) =
        ∑ δ ∈ (Finset.Ioo ε ε').attach,
          sgnCube ε δ.1 ε' •
            (Dtilde δ.1 ε' (Finset.mem_Ioo.mp δ.2).2).comp
              (Dtilde ε δ.1 (Finset.mem_Ioo.mp δ.2).1))
    (ε : Fin n → Fin 2) :
    (hypercubeOfSigned X Dtilde hsh hd).vertexComplex ε = X ε := by
  have hd_eq : (hypercubeOfSigned X Dtilde hsh hd).D ε ε le_rfl = (X ε).d := by
    dsimp only [hypercubeOfSigned]; rw [dif_neg (lt_irrefl ε)]
  refine chainComplex_eq_of_d rfl HEq.rfl HEq.rfl (heq_of_eq ?_)
  exact hd_eq

lemma hypercubeOfSigned_signedD {n : ℕ}
    (X : (Fin n → Fin 2) → ChainComplex k)
    (Dtilde : ∀ (ε ε' : Fin n → Fin 2), ε < ε' → Total (X ε).C →ₗ[k] Total (X ε').C)
    (hsh : ∀ ε ε' (h : ε < ε'), ShiftsDegree (Dtilde ε ε' h) ((l1Dist ε ε' : ℤ) - 1))
    (hd : ∀ ε ε' (h : ε < ε'),
      dHom (X ε) (X ε') (l1Dist ε ε' - 1) (Dtilde ε ε' h) =
        ∑ δ ∈ (Finset.Ioo ε ε').attach,
          sgnCube ε δ.1 ε' •
            (Dtilde δ.1 ε' (Finset.mem_Ioo.mp δ.2).2).comp
              (Dtilde ε δ.1 (Finset.mem_Ioo.mp δ.2).1))
    {ε ε' : Fin n → Fin 2} (h : ε < ε') :
    signedD (hypercubeOfSigned X Dtilde hsh hd) ε ε' (le_of_lt h) = Dtilde ε ε' h := by
  dsimp only [signedD, hypercubeOfSigned]
  rw [dif_pos h, LinearMap.smul_comp, smul_smul, tauSign_sq, one_smul, LinearMap.comp_assoc]
  split_ifs
  · rw [parityOp_comp_parityOp, LinearMap.comp_id]
  · simp only [LinearMap.comp_id]; rfl

lemma hypercube_eq_of_D {n : ℕ} {H₁ H₂ : Hypercube k n} (hC : H₁.C = H₂.C)
    (hA : HEq H₁.instAdd H₂.instAdd) (hM : HEq H₁.instMod H₂.instMod)
    (hD : HEq H₁.D H₂.D) : H₁ = H₂ := by
  cases H₁; cases H₂; simp only at hC; subst hC; cases hA; cases hM; cases hD; rfl

lemma hypercubeOfSigned_of_hypercube {n : ℕ} (H : Hypercube k n) :
    hypercubeOfSigned H.vertexComplex (fun ε ε' h => signedD H ε ε' (le_of_lt h))
      (fun _ _ h => signedD_shifts H (le_of_lt h))
      (fun _ _ h => signedD_dHom_eq H h) = H := by
  refine hypercube_eq_of_D rfl HEq.rfl HEq.rfl ?_
  refine Function.hfunext rfl fun ε _ hε => ?_; subst hε
  refine Function.hfunext rfl fun ε' _ hε' => ?_; subst hε'
  refine Function.hfunext rfl fun h _ hh => ?_; subst hh
  refine heq_of_eq ?_
  dsimp only [hypercubeOfSigned]
  by_cases hlt : ε < ε'
  · rw [dif_pos hlt]
    change tauSign ε ε' •
      ((tauSign ε ε' • (H.D ε ε' (le_of_lt hlt)).comp
        (if l1Dist ε ε' % 2 = 1 then parityOp (H.C ε) else LinearMap.id)).comp
        (if l1Dist ε ε' % 2 = 1 then parityOp (H.C ε) else LinearMap.id)) = H.D ε ε' h
    rw [LinearMap.smul_comp, smul_smul, tauSign_sq, one_smul, LinearMap.comp_assoc]
    split_ifs
    · rw [parityOp_comp_parityOp, LinearMap.comp_id]
    · simp only [LinearMap.comp_id]
  · rw [dif_neg hlt]
    have heq : ε = ε' := eq_of_le_of_not_lt h hlt
    subst heq; rfl

abbrev v00 : Fin 2 → Fin 2 := ![0, 0]
abbrev v10 : Fin 2 → Fin 2 := ![1, 0]
abbrev v01 : Fin 2 → Fin 2 := ![0, 1]
abbrev v11 : Fin 2 → Fin 2 := ![1, 1]

lemma fin2_cube_cases (ε : Fin 2 → Fin 2) :
    ε = v00 ∨ ε = v10 ∨ ε = v01 ∨ ε = v11 := by
  rcases fin2_eq_zero_or_one (ε 0) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (ε 1) with h1 | h1
  · left; funext i; fin_cases i <;> simp [v00, h0, h1]
  · right; right; left; funext i; fin_cases i <;> simp [v01, h0, h1]
  · right; left; funext i; fin_cases i <;> simp [v10, h0, h1]
  · right; right; right; funext i; fin_cases i <;> simp [v11, h0, h1]

lemma v00_lt_v10 : v00 < v10 := lt_iff_le_and_ne.mpr ⟨fun i => by fin_cases i <;> decide, by decide⟩
lemma v10_lt_v11 : v10 < v11 := lt_iff_le_and_ne.mpr ⟨fun i => by fin_cases i <;> decide, by decide⟩
lemma v00_lt_v01 : v00 < v01 := lt_iff_le_and_ne.mpr ⟨fun i => by fin_cases i <;> decide, by decide⟩
lemma v01_lt_v11 : v01 < v11 := lt_iff_le_and_ne.mpr ⟨fun i => by fin_cases i <;> decide, by decide⟩
lemma v00_lt_v11 : v00 < v11 := lt_iff_le_and_ne.mpr ⟨fun i => by fin_cases i <;> decide, by decide⟩

lemma l1Dist_v00_v10 : l1Dist v00 v10 = 1 := by decide
lemma l1Dist_v10_v11 : l1Dist v10 v11 = 1 := by decide
lemma l1Dist_v00_v01 : l1Dist v00 v01 = 1 := by decide
lemma l1Dist_v01_v11 : l1Dist v01 v11 = 1 := by decide
lemma l1Dist_v00_v11 : l1Dist v00 v11 = 2 := by decide

lemma sgnCube_v00_v10_v11 : sgnCube v00 v10 v11 = 1 := by decide
lemma sgnCube_v00_v01_v11 : sgnCube v00 v01 v11 = -1 := by decide

lemma fin2_lt_cases {ε ε' : Fin 2 → Fin 2} (h : ε < ε') :
    (ε = v00 ∧ ε' = v10) ∨ (ε = v10 ∧ ε' = v11) ∨ (ε = v00 ∧ ε' = v01) ∨
    (ε = v01 ∧ ε' = v11) ∨ (ε = v00 ∧ ε' = v11) := by
  have hle : ε 0 ≤ ε' 0 ∧ ε 1 ≤ ε' 1 := ⟨(le_of_lt h) 0, (le_of_lt h) 1⟩
  have hne : ε ≠ ε' := ne_of_lt h
  rcases fin2_cube_cases ε with rfl | rfl | rfl | rfl <;>
    rcases fin2_cube_cases ε' with rfl | rfl | rfl | rfl <;>
    simp [v00, v10, v01, v11] at hle hne ⊢

lemma Ioo_v00_v11 : Finset.Ioo v00 v11 = {v10, v01} := by
  ext δ; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rcases fin2_cube_cases δ with rfl | rfl | rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h2 (lt_irrefl _)
  · rintro (rfl | rfl)
    · exact ⟨v00_lt_v10, v10_lt_v11⟩
    · exact ⟨v00_lt_v01, v01_lt_v11⟩

lemma Ioo_eq_empty_of_l1Dist_one {n : ℕ} {ε ε' : Fin n → Fin 2} (h1 : l1Dist ε ε' = 1) :
    Finset.Ioo ε ε' = ∅ := by
  ext δ; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]
  intro hεδ hδε'
  have ha := l1Dist_add (le_of_lt hεδ) (le_of_lt hδε')
  have hp1 := l1Dist_pos_of_lt hεδ
  have hp2 := l1Dist_pos_of_lt hδε'
  omega

lemma Ioo_v00_v10 : Finset.Ioo v00 v10 = ∅ := Ioo_eq_empty_of_l1Dist_one l1Dist_v00_v10
lemma Ioo_v10_v11 : Finset.Ioo v10 v11 = ∅ := Ioo_eq_empty_of_l1Dist_one l1Dist_v10_v11
lemma Ioo_v00_v01 : Finset.Ioo v00 v01 = ∅ := Ioo_eq_empty_of_l1Dist_one l1Dist_v00_v01
lemma Ioo_v01_v11 : Finset.Ioo v01 v11 = ∅ := Ioo_eq_empty_of_l1Dist_one l1Dist_v01_v11

lemma sum_attach_empty {α β : Type*} [AddCommMonoid β] {s : Finset α} (hs : s = ∅)
    (f : {x // x ∈ s} → β) : ∑ x ∈ s.attach, f x = 0 := by
  subst hs; simp

def hcToSq (H : Hypercube k 2) : HomotopyCommSquare k where
  C00 := H.vertexComplex v00
  C10 := H.vertexComplex v10
  C01 := H.vertexComplex v01
  C11 := H.vertexComplex v11
  f1 := signedD H v00 v10 (le_of_lt v00_lt_v10)
  g1 := signedD H v10 v11 (le_of_lt v10_lt_v11)
  f2 := signedD H v00 v01 (le_of_lt v00_lt_v01)
  g2 := signedD H v01 v11 (le_of_lt v01_lt_v11)
  H := signedD H v00 v11 (le_of_lt v00_lt_v11)
  f1_shifts := by
    have h := signedD_shifts H (le_of_lt v00_lt_v10); rw [l1Dist_v00_v10] at h; exact h
  g1_shifts := by
    have h := signedD_shifts H (le_of_lt v10_lt_v11); rw [l1Dist_v10_v11] at h; exact h
  f2_shifts := by
    have h := signedD_shifts H (le_of_lt v00_lt_v01); rw [l1Dist_v00_v01] at h; exact h
  g2_shifts := by
    have h := signedD_shifts H (le_of_lt v01_lt_v11); rw [l1Dist_v01_v11] at h; exact h
  H_shifts := by
    have h := signedD_shifts H (le_of_lt v00_lt_v11); rw [l1Dist_v00_v11] at h; exact h
  f1_chain := by
    have h := signedD_dHom_eq H v00_lt_v10
    rw [l1Dist_v00_v10, sum_attach_empty Ioo_v00_v10] at h; exact h
  g1_chain := by
    have h := signedD_dHom_eq H v10_lt_v11
    rw [l1Dist_v10_v11, sum_attach_empty Ioo_v10_v11] at h; exact h
  f2_chain := by
    have h := signedD_dHom_eq H v00_lt_v01
    rw [l1Dist_v00_v01, sum_attach_empty Ioo_v00_v01] at h; exact h
  g2_chain := by
    have h := signedD_dHom_eq H v01_lt_v11
    rw [l1Dist_v01_v11, sum_attach_empty Ioo_v01_v11] at h; exact h
  homotopy_eq := by
    have h := signedD_dHom_eq H v00_lt_v11
    rw [l1Dist_v00_v11] at h
    have hsum :
        (∑ δ ∈ (Finset.Ioo v00 v11).attach,
          sgnCube v00 δ.1 v11 •
            (signedD H δ.1 v11 (le_of_lt (Finset.mem_Ioo.mp δ.2).2)).comp
              (signedD H v00 δ.1 (le_of_lt (Finset.mem_Ioo.mp δ.2).1))) =
        (signedD H v10 v11 (le_of_lt v10_lt_v11)).comp (signedD H v00 v10 (le_of_lt v00_lt_v10)) -
        (signedD H v01 v11 (le_of_lt v01_lt_v11)).comp (signedD H v00 v01
          (le_of_lt v00_lt_v01)) := by
      have hne : (⟨v10, by rw [Ioo_v00_v11]; simp⟩ : {δ // δ ∈ Finset.Ioo v00 v11}) ≠
          ⟨v01, by rw [Ioo_v00_v11]; simp⟩ := by
        intro heq; exact absurd (congrArg Subtype.val heq) (by decide)
      have hatt : (Finset.Ioo v00 v11).attach =
          {⟨v10, by rw [Ioo_v00_v11]; simp⟩, ⟨v01, by rw [Ioo_v00_v11]; simp⟩} := by
        ext ⟨δ, hδ⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff]
        rw [Ioo_v00_v11, Finset.mem_insert, Finset.mem_singleton] at hδ; exact hδ
      rw [hatt, Finset.sum_pair hne, sgnCube_v00_v10_v11, sgnCube_v00_v01_v11]
      simp [sub_eq_add_neg]
    rw [hsum] at h; exact h

abbrev sqVertex (S : HomotopyCommSquare k) (ε : Fin 2 → Fin 2) : ChainComplex k :=
  if ε 0 = 0 then
    if ε 1 = 0 then S.C00 else S.C01
  else
    if ε 1 = 0 then S.C10 else S.C11

lemma sqVertex_v00 (S : HomotopyCommSquare k) : sqVertex S v00 = S.C00 := by simp [sqVertex, v00]
lemma sqVertex_v10 (S : HomotopyCommSquare k) : sqVertex S v10 = S.C10 := by simp [sqVertex, v10]
lemma sqVertex_v01 (S : HomotopyCommSquare k) : sqVertex S v01 = S.C01 := by simp [sqVertex, v01]
lemma sqVertex_v11 (S : HomotopyCommSquare k) : sqVertex S v11 = S.C11 := by simp [sqVertex, v11]

def sqSignedD (S : HomotopyCommSquare k) (ε ε' : Fin 2 → Fin 2) (_h : ε < ε') :
    Total (sqVertex S ε).C →ₗ[k] Total (sqVertex S ε').C :=
  if h1 : ε = v00 ∧ ε' = v10 then
    castHom (by rw [h1.1, sqVertex_v00]) (by rw [h1.2, sqVertex_v10]) S.f1
  else if h2 : ε = v10 ∧ ε' = v11 then
    castHom (by rw [h2.1, sqVertex_v10]) (by rw [h2.2, sqVertex_v11]) S.g1
  else if h3 : ε = v00 ∧ ε' = v01 then
    castHom (by rw [h3.1, sqVertex_v00]) (by rw [h3.2, sqVertex_v01]) S.f2
  else if h4 : ε = v01 ∧ ε' = v11 then
    castHom (by rw [h4.1, sqVertex_v01]) (by rw [h4.2, sqVertex_v11]) S.g2
  else if h5 : ε = v00 ∧ ε' = v11 then
    castHom (by rw [h5.1, sqVertex_v00]) (by rw [h5.2, sqVertex_v11]) S.H
  else 0

lemma castHom_of_heq {A B A' B' : ChainComplex k}
    (hA : A = A') (hB : B = B') (g : Total A.C →ₗ[k] Total B.C)
    (g' : Total A'.C →ₗ[k] Total B'.C) (h : HEq g g') : castHom hA hB g = g' := by
  subst hA; subst hB; exact eq_of_heq h

lemma sqSignedD_v00_v10 (S : HomotopyCommSquare k) (h : v00 < v10) :
    sqSignedD S v00 v10 h = S.f1 := by
  dsimp only [sqSignedD]; rw [dif_pos ⟨rfl, rfl⟩]; exact castHom_of_heq _ _ _ _ HEq.rfl
lemma sqSignedD_v10_v11 (S : HomotopyCommSquare k) (h : v10 < v11) :
    sqSignedD S v10 v11 h = S.g1 := by
  dsimp only [sqSignedD]
  rw [dif_neg (by simp [show v10 ≠ v00 by decide]), dif_pos ⟨rfl, rfl⟩]
  exact castHom_of_heq _ _ _ _ HEq.rfl
lemma sqSignedD_v00_v01 (S : HomotopyCommSquare k) (h : v00 < v01) :
    sqSignedD S v00 v01 h = S.f2 := by
  dsimp only [sqSignedD]
  rw [dif_neg (by simp [show v01 ≠ v10 by decide]), dif_neg (by simp [show v00 ≠ v10 by decide]),
    dif_pos ⟨rfl, rfl⟩]
  exact castHom_of_heq _ _ _ _ HEq.rfl
lemma sqSignedD_v01_v11 (S : HomotopyCommSquare k) (h : v01 < v11) :
    sqSignedD S v01 v11 h = S.g2 := by
  dsimp only [sqSignedD]
  rw [dif_neg (by simp [show v01 ≠ v00 by decide]), dif_neg (by simp [show v01 ≠ v10 by decide]),
    dif_neg (by simp [show v01 ≠ v00 by decide]), dif_pos ⟨rfl, rfl⟩]
  exact castHom_of_heq _ _ _ _ HEq.rfl
lemma sqSignedD_v00_v11 (S : HomotopyCommSquare k) (h : v00 < v11) :
    sqSignedD S v00 v11 h = S.H := by
  dsimp only [sqSignedD]
  rw [dif_neg (by simp [show v11 ≠ v10 by decide]), dif_neg (by simp [show v00 ≠ v10 by decide]),
    dif_neg (by simp [show v11 ≠ v01 by decide]), dif_neg (by simp [show v00 ≠ v01 by decide]),
    dif_pos ⟨rfl, rfl⟩]
  exact castHom_of_heq _ _ _ _ HEq.rfl

noncomputable def sqToHc (S : HomotopyCommSquare k) : Hypercube k 2 :=
  hypercubeOfSigned (sqVertex S) (sqSignedD S)
    (by
      intro ε ε' h
      rcases fin2_lt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sqSignedD_v00_v10, l1Dist_v00_v10]; exact S.f1_shifts
      · rw [sqSignedD_v10_v11, l1Dist_v10_v11]; exact S.g1_shifts
      · rw [sqSignedD_v00_v01, l1Dist_v00_v01]; exact S.f2_shifts
      · rw [sqSignedD_v01_v11, l1Dist_v01_v11]; exact S.g2_shifts
      · rw [sqSignedD_v00_v11, l1Dist_v00_v11]; exact S.H_shifts)
    (by
      intro ε ε' h
      rcases fin2_lt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sqSignedD_v00_v10, l1Dist_v00_v10, sum_attach_empty Ioo_v00_v10]; exact S.f1_chain
      · rw [sqSignedD_v10_v11, l1Dist_v10_v11, sum_attach_empty Ioo_v10_v11]; exact S.g1_chain
      · rw [sqSignedD_v00_v01, l1Dist_v00_v01, sum_attach_empty Ioo_v00_v01]; exact S.f2_chain
      · rw [sqSignedD_v01_v11, l1Dist_v01_v11, sum_attach_empty Ioo_v01_v11]; exact S.g2_chain
      · have hne : (⟨v10, by rw [Ioo_v00_v11]; simp⟩ : {δ // δ ∈ Finset.Ioo v00 v11}) ≠
            ⟨v01, by rw [Ioo_v00_v11]; simp⟩ := by
          intro heq; exact absurd (congrArg Subtype.val heq) (by decide)
        have hatt : (Finset.Ioo v00 v11).attach =
            {⟨v10, by rw [Ioo_v00_v11]; simp⟩, ⟨v01, by rw [Ioo_v00_v11]; simp⟩} := by
          ext ⟨δ, hδ⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
            Subtype.mk.injEq, true_iff]
          rw [Ioo_v00_v11, Finset.mem_insert, Finset.mem_singleton] at hδ; exact hδ
        rw [l1Dist_v00_v11, hatt, Finset.sum_pair hne, sgnCube_v00_v10_v11, sgnCube_v00_v01_v11,
          sqSignedD_v00_v11, sqSignedD_v10_v11, sqSignedD_v00_v10, sqSignedD_v01_v11,
          sqSignedD_v00_v01]
        rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
        exact S.homotopy_eq)

lemma homotopyCommSquare_ext {S₁ S₂ : HomotopyCommSquare k}
    (h00 : S₁.C00 = S₂.C00) (h10 : S₁.C10 = S₂.C10)
    (h01 : S₁.C01 = S₂.C01) (h11 : S₁.C11 = S₂.C11)
    (hf1 : castHom h00 h10 S₁.f1 = S₂.f1) (hg1 : castHom h10 h11 S₁.g1 = S₂.g1)
    (hf2 : castHom h00 h01 S₁.f2 = S₂.f2) (hg2 : castHom h01 h11 S₁.g2 = S₂.g2)
    (hH : castHom h00 h11 S₁.H = S₂.H) : S₁ = S₂ := by
  cases S₁ with | mk C00₁ C10₁ C01₁ C11₁ f1₁ g1₁ f2₁ g2₁ H₁ _ _ _ _ _ _ _ _ _ _ =>
  cases S₂ with | mk C00₂ C10₂ C01₂ C11₂ f1₂ g1₂ f2₂ g2₂ H₂ _ _ _ _ _ _ _ _ _ _ =>
  simp only at h00 h10 h01 h11
  subst h00; subst h10; subst h01; subst h11
  simp only [castHom] at hf1 hg1 hf2 hg2 hH
  simp only [HomotopyCommSquare.mk.injEq, heq_eq_eq, true_and]
  exact ⟨hf1, hg1, hf2, hg2, hH⟩

lemma hcToSq_sqToHc (S : HomotopyCommSquare k) : hcToSq (sqToHc S) = S := by
  have h00 : (hcToSq (sqToHc S)).C00 = S.C00 :=
    (hypercubeOfSigned_vertexComplex _ _ _ _ v00).trans (sqVertex_v00 _)
  have h10 : (hcToSq (sqToHc S)).C10 = S.C10 :=
    (hypercubeOfSigned_vertexComplex _ _ _ _ v10).trans (sqVertex_v10 _)
  have h01 : (hcToSq (sqToHc S)).C01 = S.C01 :=
    (hypercubeOfSigned_vertexComplex _ _ _ _ v01).trans (sqVertex_v01 _)
  have h11 : (hcToSq (sqToHc S)).C11 = S.C11 :=
    (hypercubeOfSigned_vertexComplex _ _ _ _ v11).trans (sqVertex_v11 _)
  refine homotopyCommSquare_ext h00 h10 h01 h11 ?_ ?_ ?_ ?_ ?_
  · dsimp only [hcToSq, sqToHc]
    rw [hypercubeOfSigned_signedD _ _ _ _ v00_lt_v10, sqSignedD_v00_v10]
    exact castHom_of_heq _ _ _ _ HEq.rfl
  · dsimp only [hcToSq, sqToHc]
    rw [hypercubeOfSigned_signedD _ _ _ _ v10_lt_v11, sqSignedD_v10_v11]
    exact castHom_of_heq _ _ _ _ HEq.rfl
  · dsimp only [hcToSq, sqToHc]
    rw [hypercubeOfSigned_signedD _ _ _ _ v00_lt_v01, sqSignedD_v00_v01]
    exact castHom_of_heq _ _ _ _ HEq.rfl
  · dsimp only [hcToSq, sqToHc]
    rw [hypercubeOfSigned_signedD _ _ _ _ v01_lt_v11, sqSignedD_v01_v11]
    exact castHom_of_heq _ _ _ _ HEq.rfl
  · dsimp only [hcToSq, sqToHc]
    rw [hypercubeOfSigned_signedD _ _ _ _ v00_lt_v11, sqSignedD_v00_v11]
    exact castHom_of_heq _ _ _ _ HEq.rfl

lemma sqToHc_hcToSq (H : Hypercube k 2) : sqToHc (hcToSq H) = H := by
  have h1 := hypercubeOfSigned_of_hypercube H
  conv_rhs => rw [← h1]
  have hX : sqVertex (hcToSq H) = H.vertexComplex := by
    funext ε
    rcases fin2_cube_cases ε with rfl | rfl | rfl | rfl <;> simp [sqVertex, hcToSq, v00, v10, v01,
      v11]
  have hD : HEq (sqSignedD (hcToSq H)) (fun ε ε' h => signedD H ε ε' (le_of_lt h)) := by
    refine Function.hfunext rfl fun ε _ hε => ?_; subst hε
    refine Function.hfunext rfl fun ε' _ hε' => ?_; subst hε'
    refine Function.hfunext rfl fun h _ hh => ?_; subst hh
    rcases fin2_lt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [sqSignedD_v00_v10, hcToSq]; rfl
    · simp only [sqSignedD_v10_v11, hcToSq]; rfl
    · simp only [sqSignedD_v00_v01, hcToSq]; rfl
    · simp only [sqSignedD_v01_v11, hcToSq]; rfl
    · simp only [sqSignedD_v00_v11, hcToSq]; rfl
  dsimp only [sqToHc]
  have hcongr : ∀ (X₁ X₂ : (Fin 2 → Fin 2) → ChainComplex k)
      (D₁ : ∀ ε ε', ε < ε' → Total (X₁ ε).C →ₗ[k] Total (X₁ ε').C)
      (D₂ : ∀ ε ε', ε < ε' → Total (X₂ ε).C →ₗ[k] Total (X₂ ε').C)
      (hsh₁ hsh₂ hd₁ hd₂),
      X₁ = X₂ → HEq D₁ D₂ →
      hypercubeOfSigned X₁ D₁ hsh₁ hd₁ = hypercubeOfSigned X₂ D₂ hsh₂ hd₂ := by
    rintro X _ D _ _ _ _ _ rfl hD'; cases hD'; rfl
  exact hcongr _ _ _ _ _ _ _ _ hX hD

end SignAlgebra

section HypercubeFunctors

variable {k : Type u} [CommRing k]

open Classical in
noncomputable def evalSingle {n : ℕ} (H : Hypercube k n) (a b : Fin n → Fin 2) :
    List (Fin n → Fin 2) → (Total (H.vertexComplex a).C →ₗ[k] Total (H.vertexComplex b).C)
  | [] =>
    if h : a ≤ b then
      (signedD H a b h : Total (H.vertexComplex a).C →ₗ[k] Total (H.vertexComplex b).C)
    else 0
  | c :: rest =>
    (evalSingle H c b rest).comp
      (if h : a ≤ c then
        (signedD H a c h : Total (H.vertexComplex a).C →ₗ[k] Total (H.vertexComplex c).C)
      else 0)

lemma evalSingle_nil_of_le {n : ℕ} (H : Hypercube k n) {a b : Fin n → Fin 2} (h : a ≤ b) :
    evalSingle H a b [] = signedD H a b h :=
  dif_pos h

open Classical in
lemma evalSingle_cons_of_le {n : ℕ} (H : Hypercube k n) {a c b : Fin n → Fin 2} (h : a ≤ c)
    (rest : List (Fin n → Fin 2)) :
    evalSingle H a b (c :: rest) = (evalSingle H c b rest).comp (signedD H a c h) :=
  congrArg (LinearMap.comp (evalSingle H c b rest)) (dif_pos h)

noncomputable def evalVec {n : ℕ} (H : Hypercube k n) (a b : Fin n → Fin 2) :
    ChainVec n →ₗ[ℤ] (Total (H.vertexComplex a).C →ₗ[k] Total (H.vertexComplex b).C) :=
  Finsupp.lsum ℤ fun mid => LinearMap.smulRight LinearMap.id (evalSingle H a b mid)

lemma evalVec_single {n : ℕ} (H : Hypercube k n) (a b : Fin n → Fin 2)
    (mid : List (Fin n → Fin 2)) (z : ℤ) :
    evalVec H a b (Finsupp.single mid z) = z • evalSingle H a b mid := by
  simp [evalVec]

lemma evalSingle_append_cons {n : ℕ} (H : Hypercube k n) (a c b : Fin n → Fin 2) :
    ∀ (mid₁ mid₂ : List (Fin n → Fin 2)),
      evalSingle H a b (mid₁ ++ c :: mid₂) =
        (evalSingle H c b mid₂).comp (evalSingle H a c mid₁)
  | [], mid₂ => rfl
  | d :: rest, mid₂ => by
    simp only [List.cons_append, evalSingle]
    rw [evalSingle_append_cons H d c b rest mid₂, LinearMap.comp_assoc]

lemma evalVec_compVec {n : ℕ} (H : Hypercube k n) (a c b : Fin n → Fin 2) (v₂ v₁ : ChainVec n) :
    evalVec H a b (compVec c v₂ v₁) = (evalVec H c b v₂).comp (evalVec H a c v₁) := by
  induction v₂ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, LinearMap.add_comp]
  | single mid₂ z₂ =>
    induction v₁ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, LinearMap.comp_add]
    | single mid₁ z₁ =>
      rw [compVec_single, evalVec_single, evalVec_single, evalVec_single,
        evalSingle_append_cons, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]

lemma evalSingle_shifts {n : ℕ} (H : Hypercube k n) :
    ∀ (mid : List (Fin n → Fin 2)) (a b : Fin n → Fin 2),
      IsStrictChain a b mid →
      ShiftsDegree (evalSingle H a b mid) (((l1Dist a b - 1 - mid.length : ℕ) : ℤ))
  | [], a, b, h => by
    have hab : a < b := isStrictChain_lt_of_nil.mp h
    have hpos : 1 ≤ l1Dist a b := l1Dist_pos_of_lt hab
    rw [evalSingle_nil_of_le H (le_of_lt hab)]
    simp only [List.length_nil, Nat.sub_zero]
    have hsh := signedD_shifts H (le_of_lt hab)
    have hz : ((l1Dist a b - 1 : ℕ) : ℤ) = (l1Dist a b : ℤ) - 1 := by omega
    rw [hz]; exact hsh
  | c :: rest, a, b, h => by
    have hac : a < c := (List.pairwise_cons.mp h).1 c (by simp)
    have hrest : IsStrictChain c b rest := (List.pairwise_cons.mp h).2
    have hcb : c < b := strictChain_lt_endpoints hrest
    have ha_pos : 1 ≤ l1Dist a c := l1Dist_pos_of_lt hac
    have hlen_le : rest.length + 1 ≤ l1Dist c b := strictChain_len_le_l1Dist rest c b hrest
    have hadd : l1Dist a c + l1Dist c b = l1Dist a b := l1Dist_add (le_of_lt hac) (le_of_lt hcb)
    rw [evalSingle_cons_of_le H (le_of_lt hac) rest]
    simp only [List.length_cons]
    have hsh1 : ShiftsDegree (signedD H a c (le_of_lt hac)) ((l1Dist a c : ℤ) - 1) :=
      signedD_shifts H (le_of_lt hac)
    have hsh2 := evalSingle_shifts H rest c b hrest
    have hcomp := shiftsDegree_comp hsh1 hsh2
    have hz : (l1Dist a c : ℤ) - 1 + ((l1Dist c b - 1 - rest.length : ℕ) : ℤ) =
        ((l1Dist a b - 1 - (rest.length + 1) : ℕ) : ℤ) := by omega
    rw [← hz]; exact hcomp

lemma evalVec_shifts {n : ℕ} (H : Hypercube k n) {a b : Fin n → Fin 2} {r : ℕ} {v : ChainVec n}
    (hv : ValidVec a b v) (hh : HomogLen r v) :
    ShiftsDegree (evalVec H a b v) (((l1Dist a b - 1 - r : ℕ) : ℤ)) := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  apply shiftsDegree_sum; intro mid hmid
  rw [evalVec_single]
  apply shiftsDegree_zsmul
  rw [← hh mid hmid]
  exact evalSingle_shifts H mid a b (hv mid hmid)

lemma evalSingle_dSingle_nil {n : ℕ} (H : Hypercube k n) (a b : Fin n → Fin 2)
    (h : IsStrictChain a b []) :
    evalVec H a b (dSingle a b []) =
      dHom (H.vertexComplex a) (H.vertexComplex b) (l1Dist a b - 1)
        (evalSingle H a b []) := by
  have hab : a < b := isStrictChain_lt_of_nil.mp h
  rw [dSingle_nil, map_sum, evalSingle_nil_of_le H (le_of_lt hab),
    signedD_dHom_eq H hab, ← Finset.sum_attach (Finset.Ioo a b)]
  apply Finset.sum_congr rfl; intro δ _
  have hδ := Finset.mem_Ioo.mp δ.2
  rw [evalVec_single, evalSingle_cons_of_le H (le_of_lt hδ.1) [],
    evalSingle_nil_of_le H (le_of_lt hδ.2)]
  rfl

lemma evalSingle_dSingle {n : ℕ} (H : Hypercube k n) :
    ∀ (mid : List (Fin n → Fin 2)) (a b : Fin n → Fin 2),
      IsStrictChain a b mid →
      evalVec H a b (dSingle a b mid) =
        dHom (H.vertexComplex a) (H.vertexComplex b) (l1Dist a b - 1 - mid.length)
          (evalSingle H a b mid)
  | [], a, b, h => by
    simpa only [List.length_nil, Nat.sub_zero] using evalSingle_dSingle_nil H a b h
  | c :: rest, a, b, h => by
    have hac : a < c := (List.pairwise_cons.mp h).1 c (by simp)
    have hrest : IsStrictChain c b rest := (List.pairwise_cons.mp h).2
    have hcb : c < b := strictChain_lt_endpoints hrest
    have ha_pos : 1 ≤ l1Dist a c := l1Dist_pos_of_lt hac
    have hlen_le : rest.length + 1 ≤ l1Dist c b := strictChain_len_le_l1Dist rest c b hrest
    have hadd : l1Dist a c + l1Dist c b = l1Dist a b := l1Dist_add (le_of_lt hac) (le_of_lt hcb)
    have hst_ac : IsStrictChain a c [] := isStrictChain_lt_of_nil.mpr hac
    have hd_app := dSingle_append_cons hst_ac hrest
    rw [List.nil_append] at hd_app
    rw [hd_app, map_add, map_zsmul, evalVec_compVec, evalVec_compVec, evalVec_single,
      evalVec_single, one_smul, one_smul]
    rw [evalSingle_dSingle H rest c b hrest, evalSingle_dSingle_nil H a c hst_ac,
      evalSingle_cons_of_le H (le_of_lt hac) rest, evalSingle_nil_of_le H (le_of_lt hac)]
    simp only [List.length_cons]
    have hdeg_cb : l1Dist c b - (rest.length + 1) = l1Dist c b - 1 - rest.length := by omega
    have hdeg_tot : l1Dist a b - 1 - (rest.length + 1) =
        (l1Dist c b - 1 - rest.length) + (l1Dist a c - 1) := by omega
    rw [hdeg_cb, hdeg_tot]
    exact (dHom_comp (H.vertexComplex a) (H.vertexComplex c) (H.vertexComplex b)
      (l1Dist a c - 1) (l1Dist c b - 1 - rest.length)
      (evalSingle H c b rest) (signedD H a c (le_of_lt hac))).symm

lemma evalVec_dVec {n : ℕ} (H : Hypercube k n) {a b : Fin n → Fin 2} {r : ℕ} {v : ChainVec n}
    (hv : ValidVec a b v) (hh : HomogLen r v) :
    evalVec H a b (dVec a b v) =
      dHom (H.vertexComplex a) (H.vertexComplex b) (l1Dist a b - 1 - r) (evalVec H a b v) := by
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, map_sum, map_sum, dHom_sum]
  apply Finset.sum_congr rfl; intro mid hmid
  rw [dVec_single, map_zsmul, evalVec_single, dHom_zsmul, ← hh mid hmid,
    evalSingle_dSingle H mid a b (hv mid hmid)]

noncomputable def hypercubeDGPoset {n : ℕ} (H : Hypercube k n) : DGPoset k (Fin n → Fin 2) where
  X := H.vertexComplex
  f a b mid := evalVec H a b (Psi a b mid)
  f_shifts a b mid h := by
    obtain ⟨hv, hh, _⟩ := Psi_props mid.length a b mid rfl h
    have hle := strictChain_len_le_l1Dist mid a b h
    have hsh := evalVec_shifts H hv hh
    have hdeg : l1Dist a b - 1 - (l1Dist a b - 1 - mid.length) = mid.length := by omega
    rwa [hdeg] at hsh
  dg_eq a b mid h := by
    obtain ⟨hv, hh, hd⟩ := Psi_props mid.length a b mid rfl h
    have hle := strictChain_len_le_l1Dist mid a b h
    have hdeg : l1Dist a b - 1 - (l1Dist a b - 1 - mid.length) = mid.length := by omega
    conv_lhs => rw [← hdeg, ← evalVec_dVec H hv hh, hd]
    unfold B_Psi
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_zsmul, map_sub, evalVec_compVec]

open CategoryTheory Simplicial Opposite MonoidalCategory

def cubeEval {n r : ℕ} (x : (cubeSSet.{u + 1} n) _⦋r⦌) (t : Fin (r + 1)) : Fin n → Fin 2 :=
  fun i => x i t

def cubeEvalOrderHom {n r : ℕ} (x : (cubeSSet.{u + 1} n) _⦋r⦌) : Fin (r +
  1) →o (Fin n → Fin 2) where
  toFun := cubeEval x
  monotone' _ _ h i := SSet.stdSimplex.monotone_apply (x i) h

lemma cubeEvalOrderHom_map {n r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (x : (cubeSSet.{u + 1} n) _⦋r⦌) :
    cubeEvalOrderHom ((cubeSSet.{u + 1} n).map α.op x) =
      (cubeEvalOrderHom x).comp α.toOrderHom := rfl

def cubeMk {n r : ℕ} (g : Fin (r + 1) →o (Fin n → Fin 2)) : (cubeSSet.{u + 1} n) _⦋r⦌ :=
  fun i => SSet.stdSimplex.objMk ⟨fun t => g t i, fun _ _ h => g.monotone h i⟩

lemma cubeSSet_ext {n r : ℕ} {x y : (cubeSSet.{u + 1} n) _⦋r⦌}
    (h : ∀ t : Fin (r + 1), cubeEval x t = cubeEval y t) : x = y :=
  funext fun i => SSet.stdSimplex.ext _ _ fun t => congrFun (h t) i

lemma cubeEval_cubeVertex (n : ℕ) (ε : Fin n → Fin 2) :
    cubeEval (cubeVertex.{u + 1} n ε) 0 = ε := by
  funext i
  unfold cubeEval cubeVertex
  rcases fin2_eq_zero_or_one (ε i) with h | h <;>
    simp [h, SSet.stdSimplex.objMk₁_apply]

lemma cubeEval_cubeEdge_zero {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε ≤ ε') :
    cubeEval (cubeEdge.{u + 1} n ε ε') 0 = ε := by
  funext i
  unfold cubeEval cubeEdge
  have hi := h i
  rcases fin2_eq_zero_or_one (ε i) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (ε' i) with h1 | h1 <;>
    simp_all [SSet.stdSimplex.objMk₁_apply]

lemma cubeEval_cubeEdge_one {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε ≤ ε') :
    cubeEval (cubeEdge.{u + 1} n ε ε') 1 = ε' := by
  funext i
  unfold cubeEval cubeEdge
  have hi := h i
  rcases fin2_eq_zero_or_one (ε i) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (ε' i) with h1 | h1 <;>
    simp_all [SSet.stdSimplex.objMk₁_apply]

def fullMid (m : ℕ) : List (Fin (m + 1)) :=
  (List.finRange (m - 1)).map fun t => ⟨t.val + 1, by have := t.isLt; omega⟩

lemma fullMid_length (m : ℕ) : (fullMid m).length = m - 1 := by
  simp [fullMid]

lemma fullMid_getElem (m t : ℕ) (ht : t < (fullMid m).length) :
    ((fullMid m)[t]'ht).val = t + 1 := by
  simp [fullMid]

lemma fullMid_strict {m : ℕ} (hm : 1 ≤ m) :
    IsStrictChain (0 : Fin (m + 1)) (Fin.last m) (fullMid m) := by
  rw [IsStrictChain, List.pairwise_iff_getElem]
  have hval : ∀ (t : ℕ) (ht : t < (0 :: (fullMid m ++ [Fin.last m])).length),
      ((0 :: (fullMid m ++ [Fin.last m]))[t]'ht).val = t := by
    intro t ht
    cases t with
    | zero => rfl
    | succ t0 =>
      simp only [List.getElem_cons_succ]
      by_cases ht0 : t0 < (fullMid m).length
      · rw [List.getElem_append_left ht0, fullMid_getElem]
      · have hlen : (fullMid m).length = m - 1 := fullMid_length m
        have hlen_all : (0 :: (fullMid m ++ [Fin.last m])).length = m + 1 := by
          simp [hlen]; omega
        have ht0_eq : t0 = m - 1 := by omega
        rw [List.getElem_append_right (by omega)]
        have h0 : t0 - (fullMid m).length = 0 := by omega
        simp only [h0, List.getElem_singleton, Fin.val_last]; omega
  intro p q hp hq hpq
  change ((0 :: (fullMid m ++ [Fin.last m]))[p]'hp).val <
    ((0 :: (fullMid m ++ [Fin.last m]))[q]'hq).val
  rw [hval p hp, hval q hq]; exact hpq

def permSimplex {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε')
    (π : Equiv.Perm (Fin (l1Dist ε ε'))) : (cubeSSet.{u + 1} n) _⦋l1Dist ε ε'⦌ :=
  let v := ε :: (permChain ε ε' π ++ [ε'])
  have hvlen : v.length = l1Dist ε ε' + 1 := by
    have hp := l1Dist_pos_of_lt h
    simp [v, length_permChain]; omega
  have hpw : v.Pairwise (· < ·) := isStrictChain_permChain h π
  cubeMk
    { toFun := fun t => v[t.val]'(by rw [hvlen]; exact t.isLt)
      monotone' := fun p q hpq => by
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hpw p.val q.val
            (by rw [hvlen]; exact p.isLt) (by rw [hvlen]; exact q.isLt) hlt) }

lemma cubeEval_permSimplex {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε')
    (π : Equiv.Perm (Fin (l1Dist ε ε'))) (t : Fin (l1Dist ε ε' + 1)) :
    cubeEval (permSimplex.{u} h π) t =
      (ε :: (permChain ε ε' π ++ [ε']))[t.val]'(by
        have := l1Dist_pos_of_lt h; simp [length_permChain]; omega) := rfl

lemma cubeEval_permSimplex_zero {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε')
    (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    cubeEval (permSimplex.{u} h π) 0 = ε := rfl

lemma cubeEval_permSimplex_last {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε')
    (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    cubeEval (permSimplex.{u} h π) (Fin.last (l1Dist ε ε')) = ε' := by
  rw [cubeEval_permSimplex]
  have hp := l1Dist_pos_of_lt h
  have hL := length_permChain ε ε' π
  have hidx : (Fin.last (l1Dist ε ε')).val = (l1Dist ε ε' - 1) + 1 := by
    rw [Fin.val_last]; omega
  simp only [hidx, List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have h0 : l1Dist ε ε' - 1 - (permChain ε ε' π).length = 0 := by omega
  simp only [h0, List.getElem_singleton]

lemma fullMid_map_permSimplex {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε')
    (π : Equiv.Perm (Fin (l1Dist ε ε'))) :
    (fullMid (l1Dist ε ε')).map (cubeEval (permSimplex.{u} h π)) = permChain ε ε' π := by
  apply List.ext_getElem
  · rw [List.length_map, fullMid_length, length_permChain]
  · intro t ht1 ht2
    rw [List.getElem_map, cubeEval_permSimplex]
    have ht_lt : t < (fullMid (l1Dist ε ε')).length := by simpa using ht1
    have hval := fullMid_getElem (l1Dist ε ε') t ht_lt
    simp only [hval, List.getElem_cons_succ, List.getElem_append_left ht2]

def eraseHom (m : ℕ) (j : Fin (m - 1)) : ⦋m - 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t =>
        if t.val < j.val + 1 then
          ⟨t.val, by have ht : t.val < m - 1 + 1 := t.isLt; have := j.isLt
                     change t.val < m + 1; omega⟩
        else
          ⟨t.val + 1, by have ht : t.val < m - 1 + 1 := t.isLt; have := j.isLt
                         change t.val + 1 < m + 1; omega⟩
      monotone' := fun p q hpq => by
        have hpq' : p.val ≤ q.val := hpq
        change (if p.val < j.val + 1 then (⟨p.val, _⟩ : Fin (m + 1)) else ⟨p.val + 1, _⟩).val ≤
          (if q.val < j.val + 1 then (⟨q.val, _⟩ : Fin (m + 1)) else ⟨q.val + 1, _⟩).val
        split_ifs <;> dsimp only <;> omega }

lemma eraseHom_val {m : ℕ} (j : Fin (m - 1)) (t : Fin (m - 1 + 1)) :
    ((eraseHom m j).toOrderHom t).val = if t.val < j.val + 1 then t.val else t.val + 1 := by
  change (if t.val < j.val + 1 then (⟨t.val, _⟩ : Fin (m + 1)) else ⟨t.val + 1, _⟩).val = _
  split_ifs <;> rfl

lemma eraseHom_zero {m : ℕ} (j : Fin (m - 1)) :
    (eraseHom m j).toOrderHom 0 = 0 := by
  apply Fin.ext; simp [eraseHom]

lemma eraseHom_last {m : ℕ} (hm : 2 ≤ m) (j : Fin (m - 1)) :
    (eraseHom m j).toOrderHom (Fin.last (m - 1)) = Fin.last m := by
  apply Fin.ext
  have hj := j.isLt
  simp only [eraseHom, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.val_last]
  rw [if_neg (by omega)]; dsimp; omega

lemma fullMid_map_eraseHom {m : ℕ} (_hm : 2 ≤ m) (j : Fin (m - 1)) :
    (fullMid (m - 1)).map (eraseHom m j).toOrderHom = (fullMid m).eraseIdx j.val := by
  apply List.ext_getElem
  · rw [List.length_map, fullMid_length,
      List.length_eraseIdx_of_lt (by rw [fullMid_length]; exact j.isLt),
      fullMid_length]
  · intro t ht1 ht2
    apply Fin.ext
    rw [List.getElem_map]
    have ht_lt : t < (fullMid (m - 1)).length := by simpa using ht1
    have hval := fullMid_getElem (m - 1) t ht_lt
    rw [eraseHom_val, hval]
    by_cases htj : t < j.val
    · rw [if_pos (by omega), List.getElem_eraseIdx_of_lt ht2 htj, fullMid_getElem]
    · rw [if_neg (by omega), List.getElem_eraseIdx_of_ge ht2 (by omega), fullMid_getElem]

lemma map_eraseHom_permSimplex_swap {n : ℕ} {ε ε' : Fin n → Fin 2} (h : ε < ε')
    (hm : 2 ≤ l1Dist ε ε') (π : Equiv.Perm (Fin (l1Dist ε ε'))) (j : Fin (l1Dist ε ε' - 1)) :
    let τ : Equiv.Perm (Fin (l1Dist ε ε')) :=
      Equiv.swap ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩
    (cubeSSet.{u + 1} n).map (eraseHom (l1Dist ε ε') j).op (permSimplex h (π * τ)) =
      (cubeSSet.{u + 1} n).map (eraseHom (l1Dist ε ε') j).op (permSimplex h π) := by
  intro τ
  apply cubeSSet_ext; intro t
  change cubeEval (permSimplex.{u} h (π * τ)) ((eraseHom (l1Dist ε ε') j).toOrderHom t) =
    cubeEval (permSimplex.{u} h π) ((eraseHom (l1Dist ε ε') j).toOrderHom t)
  by_cases ht0 : t = 0
  · subst ht0; rw [eraseHom_zero, cubeEval_permSimplex_zero, cubeEval_permSimplex_zero]
  · by_cases htl : t = Fin.last (l1Dist ε ε' - 1)
    · subst htl; rw [eraseHom_last hm j, cubeEval_permSimplex_last, cubeEval_permSimplex_last]
    · have ht_pos : 1 ≤ t.val := by
        by_contra h0; apply ht0; apply Fin.ext; simp only [Fin.val_zero]; omega
      have ht_lt : t.val < l1Dist ε ε' - 1 := by
        have ht_bnd : t.val < l1Dist ε ε' - 1 + 1 := t.isLt
        by_contra hge; apply htl; apply Fin.ext; simp only [Fin.val_last]; omega
      have hget : ∀ σ : Equiv.Perm (Fin (l1Dist ε ε')),
          cubeEval (permSimplex.{u} h σ) ((eraseHom (l1Dist ε ε') j).toOrderHom t) =
            ((permChain ε ε' σ).eraseIdx j.val)[t.val - 1]'(by
              rw [List.length_eraseIdx_of_lt (by rw [length_permChain]; exact j.isLt),
                length_permChain]; omega) := by
        intro σ
        rw [cubeEval_permSimplex]
        have hlen_pc : (permChain ε ε' σ).length = l1Dist ε ε' - 1 := length_permChain ε ε' σ
        have hlen_er : ((permChain ε ε' σ).eraseIdx j.val).length = l1Dist ε ε' - 2 := by
          rw [List.length_eraseIdx_of_lt (by rw [hlen_pc]; exact j.isLt), hlen_pc]; omega
        by_cases htj : t.val < j.val + 1
        · have heh : ((eraseHom (l1Dist ε ε') j).toOrderHom t).val = (t.val - 1) + 1 := by
            rw [eraseHom_val, if_pos htj]; omega
          rw [List.getElem_eraseIdx_of_lt (by omega) (by omega)]
          simp only [heh, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega : t.val - 1 < (permChain ε ε' σ).length)]
        · have heh : ((eraseHom (l1Dist ε ε') j).toOrderHom t).val = t.val + 1 := by
            rw [eraseHom_val, if_neg htj]
          rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
          have hsub : t.val - 1 + 1 = t.val := by omega
          simp only [heh, List.getElem_cons_succ, hsub]
          rw [List.getElem_append_left (by omega : t.val < (permChain ε ε' σ).length)]
      rw [hget (π * τ), hget π]
      have hsw := permChain_eraseIdx_swap π j
      have hg := congrArg (fun l : List (Fin n → Fin 2) => l.getD (t.val - 1) ε) hsw
      have hL1 : t.val - 1 < ((permChain ε ε' (π * τ)).eraseIdx j.val).length := by
        rw [List.length_eraseIdx_of_lt (by rw [length_permChain]; exact j.isLt), length_permChain]
        omega
      have hL2 : t.val - 1 < ((permChain ε ε' π).eraseIdx j.val).length := by
        rw [List.length_eraseIdx_of_lt (by rw [length_permChain]; exact j.isLt), length_permChain]
        omega
      rwa [List.getD_eq_getElem _ _ hL1, List.getD_eq_getElem _ _ hL2] at hg

def prefixHom {a m : ℕ} (h : a ≤ m) : ⦋a⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t =>
        have ht : t.val < a + 1 := t.isLt
        ⟨t.val, by change t.val < m + 1; omega⟩
      monotone' := fun _ _ hpq => hpq }

def suffixHom {a b m : ℕ} (hab : a + b = m) : ⦋b⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t =>
        have ht : t.val < b + 1 := t.isLt
        ⟨a + t.val, by change a + t.val < m + 1; omega⟩
      monotone' := fun _ _ hpq => by change a + _ ≤ a + _; have : _ ≤ _ := hpq; omega }

lemma fullMid_map_prefixHom {a m : ℕ} (_ha : 1 ≤ a) (h : a ≤ m) :
    (fullMid a).map (prefixHom h).toOrderHom = (fullMid m).take (a - 1) := by
  apply List.ext_getElem
  · rw [List.length_map, fullMid_length, List.length_take_of_le (by rw [fullMid_length]; omega)]
  · intro t ht1 ht2
    apply Fin.ext
    rw [List.getElem_map, List.getElem_take]
    simp only [prefixHom, SimplexCategory.Hom.toOrderHom_mk, fullMid, List.getElem_map,
      List.getElem_finRange]
    rfl

lemma fullMid_map_suffixHom {a b m : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m) :
    (fullMid b).map (suffixHom hab).toOrderHom = (fullMid m).drop a := by
  apply List.ext_getElem
  · rw [List.length_map, fullMid_length, List.length_drop, fullMid_length]; omega
  · intro t ht1 ht2
    apply Fin.ext
    rw [List.getElem_map, List.getElem_drop]
    simp only [suffixHom, SimplexCategory.Hom.toOrderHom_mk, fullMid,
      List.getElem_map, List.getElem_finRange]
    change a + (t + 1) = a + t + 1; omega

lemma map_prefixHom_permSimplex {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε < δ) (h2 : δ < ε')
    (π₁ : Equiv.Perm (Fin (l1Dist ε δ))) (π₂ : Equiv.Perm (Fin (l1Dist δ ε'))) :
    let hab := l1Dist_add (le_of_lt h1) (le_of_lt h2)
    (cubeSSet.{u + 1} n).map (prefixHom (by omega : l1Dist ε δ ≤ l1Dist ε ε')).op
        (permSimplex (lt_trans h1 h2)
          (shufflePerm (le_of_lt h1) (le_of_lt h2) * blockPerm hab π₁ π₂)) =
      permSimplex h1 π₁ := by
  intro hab
  have ha := l1Dist_pos_of_lt h1
  have hle_a : l1Dist ε δ ≤ l1Dist ε ε' := by omega
  have hpc := permChain_shuffle_mul_block h1 h2 π₁ π₂
  apply cubeSSet_ext; intro t
  change cubeEval (permSimplex.{u} (lt_trans h1 h2) _) ((prefixHom hle_a).toOrderHom t) =
    cubeEval (permSimplex.{u} h1 π₁) t
  rw [cubeEval_permSimplex, cubeEval_permSimplex]
  by_cases ht0 : t.val = 0
  · have hpv : ((prefixHom hle_a).toOrderHom t).val = 0 := by change t.val = 0; exact ht0
    simp only [hpv, ht0, List.getElem_cons_zero]
  · obtain ⟨t0, ht⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    have hpv : ((prefixHom hle_a).toOrderHom t).val = t0 + 1 := by
      change t.val = t0 + 1; exact ht
    simp only [hpv, ht, List.getElem_cons_succ]
    have hL1 : (permChain ε δ π₁).length = l1Dist ε δ - 1 := length_permChain ε δ π₁
    by_cases hlt : t0 < l1Dist ε δ - 1
    · rw [List.getElem_append_left (by rw [hpc, List.length_append, hL1]; omega),
        List.getElem_append_left (by omega)]
      simp only [hpc, List.getElem_append_left (by omega : t0 < (permChain ε δ π₁).length)]
    · have ht0_eq : t0 = l1Dist ε δ - 1 := by have := t.isLt; omega
      rw [List.getElem_append_left (by rw [hpc, List.length_append, hL1]; simp; omega),
        List.getElem_append_right (by omega)]
      have h0 : t0 - (permChain ε δ π₁).length = 0 := by omega
      simp only [hpc, List.getElem_append_right (by omega : (permChain ε δ π₁).length ≤ t0),
        h0, List.getElem_cons_zero]

lemma map_suffixHom_permSimplex {n : ℕ} {ε δ ε' : Fin n → Fin 2} (h1 : ε < δ) (h2 : δ < ε')
    (π₁ : Equiv.Perm (Fin (l1Dist ε δ))) (π₂ : Equiv.Perm (Fin (l1Dist δ ε'))) :
    let hab := l1Dist_add (le_of_lt h1) (le_of_lt h2)
    (cubeSSet.{u + 1} n).map (suffixHom hab).op
        (permSimplex (lt_trans h1 h2)
          (shufflePerm (le_of_lt h1) (le_of_lt h2) * blockPerm hab π₁ π₂)) =
      permSimplex h2 π₂ := by
  intro hab
  let π := shufflePerm (le_of_lt h1) (le_of_lt h2) * blockPerm hab π₁ π₂
  have ha := l1Dist_pos_of_lt h1
  have hb := l1Dist_pos_of_lt h2
  have hpc : permChain ε ε' π = permChain ε δ π₁ ++ δ :: permChain δ ε' π₂ :=
    permChain_shuffle_mul_block h1 h2 π₁ π₂
  have hL1 : (permChain ε δ π₁).length = l1Dist ε δ - 1 := length_permChain ε δ π₁
  have hL2 : (permChain δ ε' π₂).length = l1Dist δ ε' - 1 := length_permChain δ ε' π₂
  apply cubeSSet_ext; intro t
  change cubeEval (permSimplex.{u} (lt_trans h1 h2) π) ((suffixHom hab).toOrderHom t) =
    cubeEval (permSimplex.{u} h2 π₂) t
  rw [cubeEval_permSimplex, cubeEval_permSimplex]
  by_cases ht0 : t.val = 0
  · have hsv : ((suffixHom hab).toOrderHom t).val = (l1Dist ε δ - 1) + 1 := by
      change l1Dist ε δ + t.val = (l1Dist ε δ - 1) + 1; omega
    simp only [hsv, ht0, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [List.getElem_append_left (by rw [hpc, List.length_append, hL1]; simp)]
    simp only [hpc, List.getElem_append_right (le_of_eq hL1), hL1, Nat.sub_self,
      List.getElem_cons_zero]
  · obtain ⟨t0, ht⟩ := Nat.exists_eq_succ_of_ne_zero ht0
    have hsv : ((suffixHom hab).toOrderHom t).val = (l1Dist ε δ + t0) + 1 := by
      change l1Dist ε δ + t.val = (l1Dist ε δ + t0) + 1; omega
    simp only [hsv, ht, List.getElem_cons_succ]
    by_cases hlt : t0 < l1Dist δ ε' - 1
    · rw [List.getElem_append_left
          (by rw [hpc, List.length_append, List.length_cons, hL1, hL2]; omega),
        List.getElem_append_left (by omega)]
      simp only [hpc,
        List.getElem_append_right (by omega : (permChain ε δ π₁).length ≤ l1Dist ε δ + t0)]
      have hsub : l1Dist ε δ + t0 - (permChain ε δ π₁).length = t0 + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
    · have ht0_eq : t0 = l1Dist δ ε' - 1 := by have := t.isLt; omega
      have hlen_pc : (permChain ε ε' π).length = l1Dist ε δ + t0 := by
        rw [hpc, List.length_append, List.length_cons, hL1, hL2]; omega
      rw [List.getElem_append_right (le_of_eq hlen_pc), List.getElem_append_right (by omega)]
      have h0a : l1Dist ε δ + t0 - (permChain ε ε' π).length = 0 := by omega
      have h0b : t0 - (permChain δ ε' π₂).length = 0 := by omega
      simp only [h0a, h0b, List.getElem_singleton]

def cube2Iso : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ≅ cubeSSet.{u + 1} 2 where
  hom :=
    { app := fun _ => TypeCat.ofHom fun p => ![p.1, p.2]
      naturality := fun _ _ α => by
        apply ConcreteCategory.ext_apply; intro p; funext i
        fin_cases i <;> rfl }
  inv :=
    { app := fun _ => TypeCat.ofHom fun f => (f 0, f 1)
      naturality := fun _ _ α => by
        apply ConcreteCategory.ext_apply; intro f; rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.ext_apply; intro p; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.ext_apply; intro f
    funext i; fin_cases i <;> rfl

lemma cube2Iso_hom_sqV00 : cube2Iso.{u}.hom.app (op ⦋0⦌) sqV00 = cubeVertex 2 v00 := by
  funext i; fin_cases i <;> rfl
lemma cube2Iso_hom_sqV10 : cube2Iso.{u}.hom.app (op ⦋0⦌) sqV10 = cubeVertex 2 v10 := by
  funext i; fin_cases i <;> rfl
lemma cube2Iso_hom_sqV01 : cube2Iso.{u}.hom.app (op ⦋0⦌) sqV01 = cubeVertex 2 v01 := by
  funext i; fin_cases i <;> rfl
lemma cube2Iso_hom_sqV11 : cube2Iso.{u}.hom.app (op ⦋0⦌) sqV11 = cubeVertex 2 v11 := by
  funext i; fin_cases i <;> rfl

lemma cube2Iso_hom_sqE_f1 : cube2Iso.{u}.hom.app (op ⦋1⦌) sqE_f1 = cubeEdge 2 v00 v10 := by
  funext i; fin_cases i <;> rfl
lemma cube2Iso_hom_sqE_g1 : cube2Iso.{u}.hom.app (op ⦋1⦌) sqE_g1 = cubeEdge 2 v10 v11 := by
  funext i; fin_cases i <;> rfl
lemma cube2Iso_hom_sqE_f2 : cube2Iso.{u}.hom.app (op ⦋1⦌) sqE_f2 = cubeEdge 2 v00 v01 := by
  funext i; fin_cases i <;> rfl
lemma cube2Iso_hom_sqE_g2 : cube2Iso.{u}.hom.app (op ⦋1⦌) sqE_g2 = cubeEdge 2 v01 v11 := by
  funext i; fin_cases i <;> rfl

lemma cube2Iso_sqT1_eval (s : Fin 3) :
    cubeEval (cube2Iso.{u}.hom.app (op ⦋2⦌) sqT1) s =
      (![v00, v10, v11] : Fin 3 → Fin 2 → Fin 2) s := by
  funext i
  fin_cases s <;> fin_cases i
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 0 = 0)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 0 = 0)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 1 = 1)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 1 = 0)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 2 = 1)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 2 = 1)

lemma cube2Iso_sqT2_eval (s : Fin 3) :
    cubeEval (cube2Iso.{u}.hom.app (op ⦋2⦌) sqT2) s =
      (![v00, v01, v11] : Fin 3 → Fin 2 → Fin 2) s := by
  funext i
  fin_cases s <;> fin_cases i
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 0 = 0)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 0 = 0)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 1 = 0)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 1 = 1)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 2 = 1)
  · exact (by simp [SSet.stdSimplex.objMk₁_apply] :
      (SSet.stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u + 1}) _⦋2⦌) 2 = 1)

lemma thetaVec_v00_v11 : Psi v00 v11 [v10] - Psi v00 v11 [v01] = ThetaVec v00 v11 := by
  unfold ThetaVec
  have hl2 := l1Dist_v00_v11
  let τ : Equiv.Perm (Fin (l1Dist v00 v11)) :=
    Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne_01 : (⟨0, by omega⟩ : Fin (l1Dist v00 v11)) ≠ ⟨1, by omega⟩ := by
    intro he; have := congrArg Fin.val he; simp at this
  have hne_1τ : (1 : Equiv.Perm (Fin (l1Dist v00 v11))) ≠ τ := by
    intro heq
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (l1Dist v00 v11)) => σ ⟨0, by omega⟩) heq
    simp [τ] at h0
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (l1Dist v00 v11)))) = {1, τ} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0lt : (σ ⟨0, by omega⟩).val < 2 := by have := (σ ⟨0, by omega⟩).isLt; omega
    have h1lt : (σ ⟨1, by omega⟩).val < 2 := by have := (σ ⟨1, by omega⟩).isLt; omega
    have hσ_ne : (σ ⟨0, by omega⟩).val ≠ (σ ⟨1, by omega⟩).val :=
      fun he => hne_01 (σ.injective (Fin.ext he))
    by_cases h00 : (σ ⟨0, by omega⟩).val = 0
    · left; ext ⟨t, ht⟩
      have ht2 : t < 2 := by omega
      interval_cases t
      · exact h00
      · change (σ ⟨1, _⟩).val = 1; omega
    · right; ext ⟨t, ht⟩
      have ht2 : t < 2 := by omega
      interval_cases t
      · change (σ ⟨0, _⟩).val = (τ ⟨0, _⟩).val; simp [τ]; omega
      · change (σ ⟨1, _⟩).val = (τ ⟨1, _⟩).val; simp [τ]; omega
  have hdl : diffList v00 v11 = [0, 1] := by
    have hlen : (diffList v00 v11).length = 2 := (length_diffList v00 v11).trans l1Dist_v00_v11
    have hst := sorted_diffList v00 v11
    match hd : diffList v00 v11 with
    | [] => simp [hd] at hlen
    | [_] => simp [hd] at hlen
    | [a, b] =>
      rw [hd] at hst
      have hab : a < b := (List.pairwise_cons.mp hst).1 b (by simp)
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · rfl
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    | _ :: _ :: _ :: _ => simp [hd] at hlen
  have hpb1 : permBits v00 v11 1 = [0, 1] := by
    unfold permBits
    apply List.ext_getElem
    · rw [List.length_ofFn, l1Dist_v00_v11]; rfl
    · intro t ht1 ht2
      rw [List.getElem_ofFn]
      have ht : t < 2 := by simpa using ht2
      interval_cases t
      · simp only [Equiv.Perm.one_apply, hdl]; rfl
      · simp only [Equiv.Perm.one_apply, hdl]; rfl
  have hpb2 : permBits v00 v11 τ = [1, 0] := by
    unfold permBits
    apply List.ext_getElem
    · rw [List.length_ofFn, l1Dist_v00_v11]; rfl
    · intro t ht1 ht2
      rw [List.getElem_ofFn]
      have ht : t < 2 := by simpa using ht2
      interval_cases t
      · simp only [τ, Equiv.swap_apply_left, hdl]; rfl
      · simp only [τ, Equiv.swap_apply_right, hdl]; rfl
  have hpc1 : permChain v00 v11 1 = [v10] := by
    rw [permChain, hpb1, chainOfBits, chainOfBits]
    congr 1; funext i; fin_cases i <;> simp [flipBit, v00, v10]
  have hpc2 : permChain v00 v11 τ = [v01] := by
    rw [permChain, hpb2, chainOfBits, chainOfBits]
    congr 1; funext i; fin_cases i <;> simp [flipBit, v00, v01]
  rw [huniv, Finset.sum_pair hne_1τ, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hne_01,
    Units.val_one, Units.val_neg, Units.val_one, one_smul, neg_one_smul, hpc1, hpc2,
    sub_eq_add_neg]

def functorVertex (N : SSet.{u + 1}) (e : ∀ r : ℕ, N _⦋r⦌ ≃ DGNerveSimplex k r)
    {n : ℕ} (F : cubeSSet.{u + 1} n ⟶ N) (ε : Fin n → Fin 2) : ChainComplex k :=
  (e 0 (F.app (op ⦋0⦌) (cubeVertex n ε))).X 0

lemma castHom_f_congr {r : ℕ} (σ : DGNerveSimplex k r)
    {a₁ a₂ b₁ b₂ : Fin (r + 1)} {l₁ l₂ : List (Fin (r + 1))}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hl : l₁ = l₂)
    {A B : ChainComplex k}
    (hA1 : σ.X a₁ = A) (hB1 : σ.X b₁ = B) (hA2 : σ.X a₂ = A) (hB2 : σ.X b₂ = B) :
    castHom hA1 hB1 (σ.f a₁ b₁ l₁) = castHom hA2 hB2 (σ.f a₂ b₂ l₂) := by
  subst ha; subst hb; subst hl; rfl

lemma castHom_simplex_congr (N : SSet.{u + 1}) (e : ∀ r : ℕ, N _⦋r⦌ ≃ DGNerveSimplex k r)
    {n r : ℕ} (F : cubeSSet.{u + 1} n ⟶ N)
    {x₁ x₂ : (cubeSSet.{u + 1} n) _⦋r⦌} (hx : x₁ = x₂)
    (a b : Fin (r + 1)) (l : List (Fin (r + 1))) {A B : ChainComplex k}
    (hA1 : (e r (F.app (op ⦋r⦌) x₁)).X a = A) (hB1 : (e r (F.app (op ⦋r⦌) x₁)).X b = B)
    (hA2 : (e r (F.app (op ⦋r⦌) x₂)).X a = A) (hB2 : (e r (F.app (op ⦋r⦌) x₂)).X b = B) :
    castHom hA1 hB1 ((e r (F.app (op ⦋r⦌) x₁)).f a b l) =
    castHom hA2 hB2 ((e r (F.app (op ⦋r⦌) x₂)).f a b l) := by
  subst hx; rfl

section Realization

variable (N : SSet.{u + 1}) (e : ∀ r : ℕ, N _⦋r⦌ ≃ DGNerveSimplex k r)
  (he : ∀ {r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (σ : N _⦋r⦌),
    (e s (N.map α.op σ)).toDGNerveRaw = dgNervePullbackRaw α (e r σ).toDGNerveRaw)

include he

noncomputable def toFunctor {n : ℕ} (H : Hypercube k n) : cubeSSet.{u + 1} n ⟶ N where
  app m := TypeCat.ofHom fun x =>
    (e m.unop.len).symm (dgPosetPullback (hypercubeDGPoset H) (cubeEvalOrderHom x))
  naturality m₁ m₂ α := by
    apply ConcreteCategory.ext_apply; intro x
    apply (e m₂.unop.len).injective
    apply dgNerveSimplex_ext
    simp only [ConcreteCategory.comp_apply]
    change (e m₂.unop.len ((e m₂.unop.len).symm
        (dgPosetPullback (hypercubeDGPoset H)
          (cubeEvalOrderHom ((cubeSSet.{u + 1} n).map α.unop.op x))))).toDGNerveRaw =
      (e m₂.unop.len (N.map α.unop.op ((e m₁.unop.len).symm
        (dgPosetPullback (hypercubeDGPoset H) (cubeEvalOrderHom x))))).toDGNerveRaw
    rw [he α.unop _, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← dgPosetPullbackRaw_eq_dgNervePullbackRaw, cubeEvalOrderHom_map]
    exact congrArg DGNerveSimplex.toDGNerveRaw
      (dgPosetPullback_comp (hypercubeDGPoset H) α.unop (cubeEvalOrderHom x))

lemma toFunctor_apply_simplex {n r : ℕ} (H : Hypercube k n) (x : (cubeSSet.{u + 1} n) _⦋r⦌) :
    e r ((toFunctor N e he H).app (op ⦋r⦌) x) =
      dgPosetPullback (hypercubeDGPoset H) (cubeEvalOrderHom x) :=
  Equiv.apply_symm_apply (e r) _

lemma toFunctor_vertex {n : ℕ} (H : Hypercube k n) (ε : Fin n → Fin 2) :
    (e 0 ((toFunctor N e he H).app (op ⦋0⦌) (cubeVertex n ε))).X 0 = H.vertexComplex ε := by
  rw [toFunctor_apply_simplex]
  change H.vertexComplex (cubeEval (cubeVertex n ε) 0) = H.vertexComplex ε
  rw [cubeEval_cubeVertex]

lemma toFunctor_unitEdge {n : ℕ} (H : Hypercube k n) (ε ε' : Fin n → Fin 2) (h : ε ≤ ε')
    (hl1 : l1Dist ε ε' = 1) :
    ∃ (h0 : (e 1 ((toFunctor N e he H).app (op ⦋1⦌) (cubeEdge n ε ε'))).X 0 =
        H.vertexComplex ε)
      (h1 : (e 1 ((toFunctor N e he H).app (op ⦋1⦌) (cubeEdge n ε ε'))).X 1 =
        H.vertexComplex ε'),
      (e 1 ((toFunctor N e he H).app (op ⦋1⦌) (cubeEdge n ε ε'))).f 0 1 [] =
        castHom h0.symm h1.symm (signedD H ε ε' h) := by
  have hlt : ε < ε' := lt_of_le_of_ne h (fun heq => by rw [heq, l1Dist_self] at hl1; omega)
  have h0 : (e 1 ((toFunctor N e he H).app (op ⦋1⦌) (cubeEdge n ε ε'))).X 0 =
      H.vertexComplex ε := by
    rw [toFunctor_apply_simplex]
    change H.vertexComplex (cubeEval (cubeEdge n ε ε') 0) = _
    rw [cubeEval_cubeEdge_zero h]
  have h1 : (e 1 ((toFunctor N e he H).app (op ⦋1⦌) (cubeEdge n ε ε'))).X 1 =
      H.vertexComplex ε' := by
    rw [toFunctor_apply_simplex]
    change H.vertexComplex (cubeEval (cubeEdge n ε ε') 1) = _
    rw [cubeEval_cubeEdge_one h]
  refine ⟨h0, h1, ?_⟩
  have hsim := toFunctor_apply_simplex N e he H (cubeEdge n ε ε')
  have hstr01 : IsStrictChain (0 : Fin 2) 1 [] := by simp [IsStrictChain]
  have hstr_c : IsStrictChain (cubeEvalOrderHom (cubeEdge.{u + 1} n ε ε') 0)
      (cubeEvalOrderHom (cubeEdge.{u +
        1} n ε ε') 1) ([].map (cubeEvalOrderHom (cubeEdge n ε ε'))) := by
    change IsStrictChain (cubeEval (cubeEdge n ε ε') 0) (cubeEval (cubeEdge n ε ε') 1) []
    rw [cubeEval_cubeEdge_zero h, cubeEval_cubeEdge_one h]
    exact isStrictChain_lt_of_nil.mpr hlt
  have hf_eq : castHom h0 h1 ((e 1 ((toFunctor N e he H).app (op ⦋1⦌)
    (cubeEdge n ε ε'))).f 0 1 []) =
      signedD H ε ε' h := by
    have hpb : (dgPosetPullback (hypercubeDGPoset H) (cubeEvalOrderHom
      (cubeEdge n ε ε'))).f 0 1 [] =
        (hypercubeDGPoset H).f (cubeEval (cubeEdge n ε ε') 0) (cubeEval (cubeEdge n ε ε') 1) [] :=
      posetPb_f_strict (hypercubeDGPoset H) (cubeEvalOrderHom (cubeEdge n ε ε')) hstr01 hstr_c
    have hlex : lexMid ε ε' = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_lexMid, hl1])
    have hev : (hypercubeDGPoset H).f ε ε' [] = signedD H ε ε' h := by
      change evalVec H ε ε' (Psi ε ε' []) = _
      rw [Psi_nil, hlex, evalVec_single, one_smul]
      exact evalSingle_nil_of_le H h
    have hcast_sim : ∀ (σ : DGNerveSimplex k 1)
        (hs : σ = dgPosetPullback (hypercubeDGPoset H) (cubeEvalOrderHom (cubeEdge n ε ε')))
        (ha : σ.X 0 = H.vertexComplex ε) (hb : σ.X 1 = H.vertexComplex ε'),
        castHom ha hb (σ.f 0 1 []) = signedD H ε ε' h := by
      rintro _ rfl ha hb
      have ha' : (hypercubeDGPoset H).X (cubeEvalOrderHom (cubeEdge.{u + 1} n ε ε') 0) =
          H.vertexComplex ε := ha
      have hb' : (hypercubeDGPoset H).X (cubeEvalOrderHom (cubeEdge.{u + 1} n ε ε') 1) =
          H.vertexComplex ε' := hb
      have hpb' := posetPb_f_strict (hypercubeDGPoset H)
        (cubeEvalOrderHom (cubeEdge.{u + 1} n ε ε')) hstr01 hstr_c
      have hc0 : cubeEvalOrderHom (cubeEdge.{u + 1} n ε ε') 0 = ε := cubeEval_cubeEdge_zero h
      have hc1 : cubeEvalOrderHom (cubeEdge.{u + 1} n ε ε') 1 = ε' := cubeEval_cubeEdge_one h
      have hgen : ∀ (x y : Fin n → Fin 2) (l : List (Fin n → Fin 2)) (hx : x = ε) (hy : y = ε')
          (hl : l = []) (hA : (hypercubeDGPoset H).X x = H.vertexComplex ε)
          (hB : (hypercubeDGPoset H).X y = H.vertexComplex ε'),
          castHom hA hB ((hypercubeDGPoset H).f x y l) = (hypercubeDGPoset H).f ε ε' [] := by
        rintro _ _ _ rfl rfl rfl _ _; rfl
      exact (congrArg (castHom ha' hb') hpb').trans ((hgen _ _ _ hc0 hc1 rfl ha' hb').trans hev)
    exact hcast_sim _ hsim h0 h1
  rw [← hf_eq, castHom_castHom]; rfl

lemma functor_X_eq {n r : ℕ} (F : cubeSSet.{u + 1} n ⟶ N)
    (x : (cubeSSet.{u + 1} n) _⦋r⦌) (t : Fin (r + 1)) :
    (e r (F.app (op ⦋r⦌) x)).X t = functorVertex N e F (cubeEval x t) := by
  let α : ⦋0⦌ ⟶ ⦋r⦌ := SimplexCategory.const ⦋0⦌ ⦋r⦌ t
  have hmap : (cubeSSet.{u + 1} n).map α.op x = cubeVertex n (cubeEval x t) := by
    apply cubeSSet_ext; intro s
    have hs : s = 0 := Fin.eq_zero s
    subst hs
    rw [cubeEval_cubeVertex]
    rfl
  have hnat := ConcreteCategory.congr_hom (F.naturality α.op) x
  have hnat' : F.app (op ⦋0⦌) ((cubeSSet.{u + 1} n).map α.op x) =
      N.map α.op (F.app (op ⦋r⦌) x) :=
    (ConcreteCategory.comp_apply ((cubeSSet.{u + 1} n).map α.op) (F.app (op ⦋0⦌)) x).symm.trans
      (hnat.trans (ConcreteCategory.comp_apply (F.app (op ⦋r⦌)) (N.map α.op) x))
  have hraw := he α (F.app (op ⦋r⦌) x)
  rw [← hnat', hmap] at hraw
  have hX := congrArg (fun r0 : DGNerveRaw k 0 => r0.X 0) hraw
  exact hX.symm

lemma functor_map_f_eq {n r s : ℕ} (F : cubeSSet.{u + 1} n ⟶ N)
    (α : ⦋s⦌ ⟶ ⦋r⦌) (x : (cubeSSet.{u + 1} n) _⦋r⦌)
    (a b : Fin (s + 1)) (mid : List (Fin (s + 1)))
    (h1 : IsStrictChain a b mid)
    (h2 : IsStrictChain (α.toOrderHom a) (α.toOrderHom b) (mid.map α.toOrderHom))
    {A B : ChainComplex k}
    (hA1 : (e s (F.app (op ⦋s⦌) ((cubeSSet.{u + 1} n).map α.op x))).X a = A)
    (hB1 : (e s (F.app (op ⦋s⦌) ((cubeSSet.{u + 1} n).map α.op x))).X b = B)
    (hA2 : (e r (F.app (op ⦋r⦌) x)).X (α.toOrderHom a) = A)
    (hB2 : (e r (F.app (op ⦋r⦌) x)).X (α.toOrderHom b) = B) :
    castHom hA1 hB1 ((e s (F.app (op ⦋s⦌) ((cubeSSet.{u + 1} n).map α.op x))).f a b mid) =
    castHom hA2 hB2
      ((e r (F.app (op ⦋r⦌) x)).f (α.toOrderHom a) (α.toOrderHom b) (mid.map α.toOrderHom)) := by
  have hnat := ConcreteCategory.congr_hom (F.naturality α.op) x
  have hnat' : F.app (op ⦋s⦌) ((cubeSSet.{u + 1} n).map α.op x) =
      N.map α.op (F.app (op ⦋r⦌) x) :=
    (ConcreteCategory.comp_apply ((cubeSSet.{u + 1} n).map α.op) (F.app (op ⦋s⦌)) x).symm.trans
      (hnat.trans (ConcreteCategory.comp_apply (F.app (op ⦋r⦌)) (N.map α.op) x))
  have hraw : (e s (F.app (op ⦋s⦌) ((cubeSSet.{u + 1} n).map α.op x))).toDGNerveRaw =
      dgNervePullbackRaw α (e r (F.app (op ⦋r⦌) x)).toDGNerveRaw := by
    rw [hnat']; exact he α _
  have hgen : ∀ (σ : DGNerveRaw k s)
      (hσ : σ = dgNervePullbackRaw α (e r (F.app (op ⦋r⦌) x)).toDGNerveRaw)
      (ha : σ.X a = A) (hb : σ.X b = B),
      castHom ha hb (σ.f a b mid) =
        castHom hA2 hB2
          ((e r (F.app (op ⦋r⦌) x)).f (α.toOrderHom a) (α.toOrderHom b)
            (mid.map α.toOrderHom)) := by
    rintro _ rfl ha hb
    change castHom ha hb (if IsStrictChain a b mid then
      if IsStrictChain (α.toOrderHom a) (α.toOrderHom b) (mid.map α.toOrderHom) then
        (e r (F.app (op ⦋r⦌) x)).f (α.toOrderHom a) (α.toOrderHom b) (mid.map α.toOrderHom)
      else _ else 0) = _
    rw [if_pos h1, if_pos h2]
  exact hgen _ hraw hA1 hB1

noncomputable def ofFunctorD {n : ℕ} (F : cubeSSet.{u + 1} n ⟶ N)
    (ε ε' : Fin n → Fin 2) (h : ε < ε') :
    Total (functorVertex N e F ε).C →ₗ[k] Total (functorVertex N e F ε').C :=
  ∑ π : Equiv.Perm (Fin (l1Dist ε ε')),
    (Equiv.Perm.sign π : ℤ) •
      castHom
        ((functor_X_eq N e he F (permSimplex h π) 0).trans
          (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h π)))
        ((functor_X_eq N e he F (permSimplex h π) (Fin.last (l1Dist ε ε'))).trans
          (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h π)))
        ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
          0 (Fin.last (l1Dist ε ε')) (fullMid (l1Dist ε ε')))

lemma ofFunctorD_shifts {n : ℕ} (F : cubeSSet.{u + 1} n ⟶ N)
    (ε ε' : Fin n → Fin 2) (h : ε < ε') :
    ShiftsDegree (ofFunctorD N e he F ε ε' h) ((l1Dist ε ε' : ℤ) - 1) := by
  have hm := l1Dist_pos_of_lt h
  unfold ofFunctorD
  apply shiftsDegree_sum; intro π _
  apply shiftsDegree_zsmul
  apply castHom_shifts
  have hsh := (e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f_shifts
    0 (Fin.last (l1Dist ε ε')) (fullMid (l1Dist ε ε')) (fullMid_strict hm)
  rw [fullMid_length] at hsh
  have hz : ((l1Dist ε ε' - 1 : ℕ) : ℤ) = (l1Dist ε ε' : ℤ) - 1 := by omega
  rwa [hz] at hsh

lemma ofFunctorD_dHom {n : ℕ} (F : cubeSSet.{u + 1} n ⟶ N)
    (ε ε' : Fin n → Fin 2) (h : ε < ε') :
    dHom (functorVertex N e F ε) (functorVertex N e F ε') (l1Dist ε ε' - 1)
      (ofFunctorD N e he F ε ε' h) =
    ∑ δ ∈ (Finset.Ioo ε ε').attach,
      sgnCube ε δ.1 ε' •
        (ofFunctorD N e he F δ.1 ε' (Finset.mem_Ioo.mp δ.2).2).comp
          (ofFunctorD N e he F ε δ.1 (Finset.mem_Ioo.mp δ.2).1) := by
  have hm_pos := l1Dist_pos_of_lt h
  unfold ofFunctorD
  rw [dHom_sum]
  have hterm_dg : ∀ π : Equiv.Perm (Fin (l1Dist ε ε')),
      dHom (functorVertex N e F ε) (functorVertex N e F ε') (l1Dist ε ε' - 1)
        ((Equiv.Perm.sign π : ℤ) •
          castHom
            ((functor_X_eq N e he F (permSimplex h π) 0).trans
              (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h π)))
            ((functor_X_eq N e he F (permSimplex h π) (Fin.last (l1Dist ε ε'))).trans
              (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h π)))
            ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
              0 (Fin.last (l1Dist ε ε')) (fullMid (l1Dist ε ε')))) =
      ∑ j : Fin (l1Dist ε ε' - 1),
        (Equiv.Perm.sign π : ℤ) •
          (((-1 : ℤ) ^ (l1Dist ε ε' - 1 - j.val)) •
            castHom
              ((functor_X_eq N e he F (permSimplex h π) 0).trans
                (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h π)))
              ((functor_X_eq N e he F (permSimplex h π) (Fin.last (l1Dist ε ε'))).trans
                (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h π)))
              ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
                0 (Fin.last (l1Dist ε ε')) ((fullMid (l1Dist ε ε')).eraseIdx j.val)) +
          -((-1 : ℤ) ^ (l1Dist ε ε' - 1 - j.val)) •
            castHom
              ((functor_X_eq N e he F (permSimplex h π) 0).trans
                (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h π)))
              ((functor_X_eq N e he F (permSimplex h π) (Fin.last (l1Dist ε ε'))).trans
                (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h π)))
              (((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
                  ⟨j.val + 1, by have := j.isLt; omega⟩ (Fin.last (l1Dist ε ε'))
                  ((fullMid (l1Dist ε ε')).drop (j.val + 1))).comp
                ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
                  0 ⟨j.val + 1, by have := j.isLt; omega⟩
                  ((fullMid (l1Dist ε ε')).take j.val)))) := by
    intro π
    rw [dHom_zsmul, castHom_dHom]
    have hdg := (e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).dg_eq
      0 (Fin.last (l1Dist ε ε')) (fullMid (l1Dist ε ε')) (fullMid_strict hm_pos)
    have hfl : (fullMid (l1Dist ε ε')).length = l1Dist ε ε' - 1 := fullMid_length _
    conv_lhs => rw [← hfl, hdg, castHom_sum, Finset.smul_sum]
    refine Finset.sum_bij
      (fun j _ => ⟨j.val, by have := j.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ heq => Fin.ext (congrArg (Fin.val (n := l1Dist ε ε' - 1)) heq))
      (fun j _ => ⟨⟨j.val, by rw [hfl]; exact j.isLt⟩, Finset.mem_univ _, rfl⟩) ?_
    intro j _
    have hget : (fullMid (l1Dist ε ε')).get j = ⟨j.val + 1, by have := j.isLt; omega⟩ := by
      apply Fin.ext; simp [List.get_eq_getElem, fullMid_getElem]
    have hexp : (fullMid (l1Dist ε ε')).length - j.val = l1Dist ε ε' - 1 - j.val := by omega
    rw [castHom_zsmul, castHom_sub, hexp, smul_sub, sub_eq_add_neg, ← neg_smul]
    congr 2
    have hcongr_get : ∀ (u : Fin (l1Dist ε ε' + 1)) (hu : u = ⟨j.val + 1,
      by have := j.isLt; omega⟩),
        ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f u (Fin.last _)
            ((fullMid (l1Dist ε ε')).drop (j.val + 1))).comp
          ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f 0 u
            ((fullMid (l1Dist ε ε')).take j.val)) =
        ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
            ⟨j.val + 1, by have := j.isLt; omega⟩ (Fin.last _)
            ((fullMid (l1Dist ε ε')).drop (j.val + 1))).comp
          ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f 0
            ⟨j.val + 1, by have := j.isLt; omega⟩
            ((fullMid (l1Dist ε ε')).take j.val)) := by
      rintro _ rfl; rfl
    rw [hcongr_get _ hget]
  rw [Finset.sum_congr rfl fun π _ => hterm_dg π]
  by_cases hm1 : l1Dist ε ε' = 1
  · have hIoo : Finset.Ioo ε ε' = ∅ := Ioo_eq_empty_of_l1Dist_one hm1
    rw [sum_attach_empty hIoo]
    apply Finset.sum_eq_zero; intro π _
    apply Finset.sum_eq_zero; intro j _
    have := j.isLt; omega
  have hm2 : 2 ≤ l1Dist ε ε' := by omega
  let G_er (π : Equiv.Perm (Fin (l1Dist ε ε'))) (j : Fin (l1Dist ε ε' - 1)) :
      Total (functorVertex N e F ε).C →ₗ[k] Total (functorVertex N e F ε').C :=
    ((-1 : ℤ) ^ (l1Dist ε ε' - 1 - j.val)) •
      castHom
        ((functor_X_eq N e he F (permSimplex h π) 0).trans
          (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h π)))
        ((functor_X_eq N e he F (permSimplex h π) (Fin.last (l1Dist ε ε'))).trans
          (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h π)))
        ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
          0 (Fin.last (l1Dist ε ε')) ((fullMid (l1Dist ε ε')).eraseIdx j.val))
  let G_cp (π : Equiv.Perm (Fin (l1Dist ε ε'))) (j : Fin (l1Dist ε ε' - 1)) :
      Total (functorVertex N e F ε).C →ₗ[k] Total (functorVertex N e F ε').C :=
    -((-1 : ℤ) ^ (l1Dist ε ε' - 1 - j.val)) •
      castHom
        ((functor_X_eq N e he F (permSimplex h π) 0).trans
          (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h π)))
        ((functor_X_eq N e he F (permSimplex h π) (Fin.last (l1Dist ε ε'))).trans
          (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h π)))
        (((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
            ⟨j.val + 1, by have := j.isLt; omega⟩ (Fin.last (l1Dist ε ε'))
            ((fullMid (l1Dist ε ε')).drop (j.val + 1))).comp
          ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
            0 ⟨j.val + 1, by have := j.isLt; omega⟩
            ((fullMid (l1Dist ε ε')).take j.val)))
  have hsplit :
      (∑ π : Equiv.Perm (Fin (l1Dist ε ε')), ∑ j : Fin (l1Dist ε ε' - 1),
        (Equiv.Perm.sign π : ℤ) • (G_er π j + G_cp π j)) =
      (∑ j : Fin (l1Dist ε ε' - 1), ∑ π : Equiv.Perm (Fin (l1Dist ε ε')),
        (Equiv.Perm.sign π : ℤ) • G_er π j) +
      (∑ π : Equiv.Perm (Fin (l1Dist ε ε')), ∑ j : Fin (l1Dist ε ε' - 1),
        (Equiv.Perm.sign π : ℤ) • G_cp π j) := by
    simp_rw [smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j π => (Equiv.Perm.sign π : ℤ) • G_er π j)]
  change (∑ π : Equiv.Perm (Fin (l1Dist ε ε')), ∑ j : Fin (l1Dist ε ε' - 1),
    (Equiv.Perm.sign π : ℤ) • (G_er π j + G_cp π j)) = _
  rw [hsplit]
  have hEr0 :
      (∑ j : Fin (l1Dist ε ε' - 1), ∑ π : Equiv.Perm (Fin (l1Dist ε ε')),
        (Equiv.Perm.sign π : ℤ) • G_er π j) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    let τ : Equiv.Perm (Fin (l1Dist ε ε')) :=
      Equiv.swap ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩
    have hτ_ne : (⟨j.val, by have := j.isLt; omega⟩ : Fin (l1Dist ε ε')) ≠
        ⟨j.val + 1, by have := j.isLt; omega⟩ := by
      intro he; have := congrArg Fin.val he; simp at this
    refine sum_perm_sign_eq_zero_of_mul_swap τ (Equiv.Perm.sign_swap hτ_ne) (fun π => G_er π j) ?_
    intro π
    dsimp only [G_er]
    congr 1
    let α := eraseHom (l1Dist ε ε') j
    have h1_str : IsStrictChain (0 : Fin (l1Dist ε ε' - 1 + 1)) (Fin.last (l1Dist ε ε' - 1))
        (fullMid (l1Dist ε ε' - 1)) := fullMid_strict (by omega)
    have h2_str : IsStrictChain (α.toOrderHom 0) (α.toOrderHom (Fin.last (l1Dist ε ε' - 1)))
        ((fullMid (l1Dist ε ε' - 1)).map α.toOrderHom) := by
      rw [eraseHom_zero, eraseHom_last hm2 j, fullMid_map_eraseHom hm2 j]
      exact isStrictChain_eraseIdx (fullMid_strict hm_pos) ⟨j.val,
        by rw [fullMid_length]; exact j.isLt⟩
    have hpull_er : ∀ σ : Equiv.Perm (Fin (l1Dist ε ε')),
        castHom
          ((functor_X_eq N e he F (permSimplex.{u} h σ) 0).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero.{u} h σ)))
          ((functor_X_eq N e he F (permSimplex.{u} h σ) (Fin.last (l1Dist ε ε'))).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_last.{u} h σ)))
          ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex.{u} h σ))).f
            0 (Fin.last (l1Dist ε ε')) ((fullMid (l1Dist ε ε')).eraseIdx j.val)) =
        castHom
          ((functor_X_eq N e he F ((cubeSSet.{u + 1} n).map α.op (permSimplex.{u} h σ)) 0).trans
            (congrArg (functorVertex N e F) (by
              change cubeEval (permSimplex.{u} h σ) (α.toOrderHom 0) = ε
              rw [eraseHom_zero, cubeEval_permSimplex_zero.{u}])))
          ((functor_X_eq N e he F ((cubeSSet.{u + 1} n).map α.op (permSimplex.{u} h σ))
              (Fin.last (l1Dist ε ε' - 1))).trans
            (congrArg (functorVertex N e F) (by
              change cubeEval (permSimplex.{u} h σ) (α.toOrderHom (Fin.last (l1Dist ε ε' - 1))) = ε'
              rw [eraseHom_last hm2 j, cubeEval_permSimplex_last.{u}])))
          ((e (l1Dist ε ε' - 1)
              (F.app (op ⦋l1Dist ε ε' - 1⦌)
                ((cubeSSet.{u + 1} n).map α.op (permSimplex.{u} h σ)))).f
            0 (Fin.last (l1Dist ε ε' - 1)) (fullMid (l1Dist ε ε' - 1))) := by
      intro σ
      have hstep := (functor_map_f_eq N e he F α (permSimplex.{u} h σ) 0
        (Fin.last (l1Dist ε ε' - 1)) (fullMid (l1Dist ε ε' - 1)) h1_str h2_str
        (A := functorVertex N e F ε) (B := functorVertex N e F ε')
        ((functor_X_eq N e he F ((cubeSSet.{u + 1} n).map α.op (permSimplex.{u} h σ)) 0).trans
          (congrArg (functorVertex N e F) (by
            change cubeEval (permSimplex.{u} h σ) (α.toOrderHom 0) = ε
            rw [eraseHom_zero, cubeEval_permSimplex_zero.{u}])))
        ((functor_X_eq N e he F ((cubeSSet.{u + 1} n).map α.op (permSimplex.{u} h σ))
            (Fin.last (l1Dist ε ε' - 1))).trans
          (congrArg (functorVertex N e F) (by
            change cubeEval (permSimplex.{u} h σ) (α.toOrderHom (Fin.last (l1Dist ε ε' - 1))) = ε'
            rw [eraseHom_last hm2 j, cubeEval_permSimplex_last.{u}])))
        ((functor_X_eq N e he F (permSimplex.{u} h σ) (α.toOrderHom 0)).trans
          (congrArg (functorVertex N e F) (by
            rw [eraseHom_zero, cubeEval_permSimplex_zero.{u}])))
        ((functor_X_eq N e he F (permSimplex.{u} h σ)
            (α.toOrderHom (Fin.last (l1Dist ε ε' - 1)))).trans
          (congrArg (functorVertex N e F) (by
            rw [eraseHom_last hm2 j, cubeEval_permSimplex_last.{u}])))).symm
      exact (castHom_f_congr _ (eraseHom_zero j).symm (eraseHom_last hm2 j).symm
        (fullMid_map_eraseHom hm2 j).symm _ _ _ _).trans hstep
    rw [hpull_er (π * τ), hpull_er π]
    exact castHom_simplex_congr N e F (map_eraseHom_permSimplex_swap.{u} h hm2 π j)
      _ _ _ _ _ _ _
  rw [hEr0, zero_add, sum_perm_fin_eq_sum_Ioo h (fun π j => (Equiv.Perm.sign π : ℤ) • G_cp π j)]
  apply Finset.sum_congr rfl; intro δ _
  have h1 := (Finset.mem_Ioo.mp δ.2).1
  have h2 := (Finset.mem_Ioo.mp δ.2).2
  have ha_pos := l1Dist_pos_of_lt h1
  have hb_pos := l1Dist_pos_of_lt h2
  have hab := l1Dist_add (le_of_lt h1) (le_of_lt h2)
  have hterm_cp : ∀ (π₁ : Equiv.Perm (Fin (l1Dist ε δ.1))) (π₂ : Equiv.Perm (Fin (l1Dist δ.1 ε'))),
      let π := shufflePerm (le_of_lt h1) (le_of_lt h2) * blockPerm hab π₁ π₂
      (Equiv.Perm.sign π : ℤ) • G_cp π ⟨l1Dist ε δ.1 - 1, by omega⟩ =
      sgnCube ε δ.1 ε' •
        (((Equiv.Perm.sign π₂ : ℤ) •
          castHom
            ((functor_X_eq N e he F (permSimplex h2 π₂) 0).trans
              (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h2 π₂)))
            ((functor_X_eq N e he F (permSimplex h2 π₂) (Fin.last (l1Dist δ.1 ε'))).trans
              (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h2 π₂)))
            ((e (l1Dist δ.1 ε') (F.app (op ⦋l1Dist δ.1 ε'⦌) (permSimplex h2 π₂))).f
              0 (Fin.last (l1Dist δ.1 ε')) (fullMid (l1Dist δ.1 ε')))).comp
         ((Equiv.Perm.sign π₁ : ℤ) •
          castHom
            ((functor_X_eq N e he F (permSimplex h1 π₁) 0).trans
              (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h1 π₁)))
            ((functor_X_eq N e he F (permSimplex h1 π₁) (Fin.last (l1Dist ε δ.1))).trans
              (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h1 π₁)))
            ((e (l1Dist ε δ.1) (F.app (op ⦋l1Dist ε δ.1⦌) (permSimplex h1 π₁))).f
              0 (Fin.last (l1Dist ε δ.1)) (fullMid (l1Dist ε δ.1))))) := by
    intro π₁ π₂ π
    dsimp only [G_cp]
    let αL := prefixHom (by omega : l1Dist ε δ.1 ≤ l1Dist ε ε')
    let αR := suffixHom hab
    have hmid_eq : (⟨l1Dist ε δ.1 - 1 + 1, by omega⟩ : Fin (l1Dist ε ε' + 1)) =
        ⟨l1Dist ε δ.1, by omega⟩ := Fin.ext (by simp; omega)
    have hαL0 : αL.toOrderHom 0 = 0 := Fin.ext rfl
    have hαLL : αL.toOrderHom (Fin.last (l1Dist ε δ.1)) =
        ⟨l1Dist ε δ.1, by change l1Dist ε δ.1 < l1Dist ε ε' + 1; omega⟩ := Fin.ext rfl
    have hαR0 : αR.toOrderHom 0 =
        ⟨l1Dist ε δ.1, by change l1Dist ε δ.1 < l1Dist ε ε' + 1; omega⟩ :=
      Fin.ext (by change l1Dist ε δ.1 + 0 = l1Dist ε δ.1; omega)
    have hαRL : αR.toOrderHom (Fin.last (l1Dist δ.1 ε')) = Fin.last (l1Dist ε ε') :=
      Fin.ext (by change l1Dist ε δ.1 + l1Dist δ.1 ε' = l1Dist ε ε'; exact hab)
    have hL_map := map_prefixHom_permSimplex.{u} h1 h2 π₁ π₂
    have hR_map := map_suffixHom_permSimplex.{u} h1 h2 π₁ π₂
    have hδ_eval : cubeEval (permSimplex.{u} h π) ⟨l1Dist ε δ.1, by omega⟩ = δ.1 := by
      have h0 : cubeEval (permSimplex.{u} h π) (αR.toOrderHom 0) = δ.1 := by
        change cubeEval ((cubeSSet.{u + 1} n).map αR.op (permSimplex.{u} h π)) 0 = δ.1
        rw [hR_map, cubeEval_permSimplex_zero.{u}]
      rwa [hαR0] at h0
    have hXδ : (e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).X
        ⟨l1Dist ε δ.1, by omega⟩ = functorVertex N e F δ.1 :=
      (functor_X_eq N e he F (permSimplex h π) _).trans (congrArg (functorVertex N e F) hδ_eval)
    have hleft_eq :
        castHom
          ((functor_X_eq N e he F (permSimplex h π) 0).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h π)))
          hXδ
          ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
            0 ⟨l1Dist ε δ.1, by omega⟩ ((fullMid (l1Dist ε ε')).take (l1Dist ε δ.1 - 1))) =
        castHom
          ((functor_X_eq N e he F (permSimplex h1 π₁) 0).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h1 π₁)))
          ((functor_X_eq N e he F (permSimplex h1 π₁) (Fin.last (l1Dist ε δ.1))).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h1 π₁)))
          ((e (l1Dist ε δ.1) (F.app (op ⦋l1Dist ε δ.1⦌) (permSimplex h1 π₁))).f
            0 (Fin.last (l1Dist ε δ.1)) (fullMid (l1Dist ε δ.1))) := by
      have h2s : IsStrictChain (αL.toOrderHom 0) (αL.toOrderHom (Fin.last (l1Dist ε δ.1)))
          ((fullMid (l1Dist ε δ.1)).map αL.toOrderHom) := by
        rw [hαL0, hαLL, fullMid_map_prefixHom ha_pos]
        have htk := isStrictChain_take (fullMid_strict hm_pos)
          ⟨l1Dist ε δ.1 - 1, by rw [fullMid_length]; omega⟩
        have hg : (fullMid (l1Dist ε ε')).get ⟨l1Dist ε δ.1 - 1, by rw [fullMid_length]; omega⟩ =
            ⟨l1Dist ε δ.1, by omega⟩ := by
          apply Fin.ext; simp [List.get_eq_getElem, fullMid_getElem]; omega
        rwa [hg] at htk
      have hstep := (functor_map_f_eq N e he F αL (permSimplex.{u} h π) 0 (Fin.last (l1Dist ε δ.1))
        (fullMid (l1Dist ε δ.1)) (fullMid_strict ha_pos) h2s
        (A := functorVertex N e F ε) (B := functorVertex N e F δ.1)
        ((functor_X_eq N e he F ((cubeSSet.{u + 1} n).map αL.op (permSimplex.{u} h π)) 0).trans
          (congrArg (functorVertex N e F) (by
            change cubeEval (permSimplex.{u} h π) (αL.toOrderHom 0) = ε
            rw [hαL0, cubeEval_permSimplex_zero.{u}])))
        ((functor_X_eq N e he F ((cubeSSet.{u + 1} n).map αL.op (permSimplex.{u} h π))
            (Fin.last (l1Dist ε δ.1))).trans
          (congrArg (functorVertex N e F) (by
            change cubeEval (permSimplex.{u} h π) (αL.toOrderHom (Fin.last (l1Dist ε δ.1))) = δ.1
            rw [hαLL, hδ_eval])))
        ((functor_X_eq N e he F (permSimplex.{u} h π) (αL.toOrderHom 0)).trans
          (congrArg (functorVertex N e F) (by rw [hαL0, cubeEval_permSimplex_zero.{u}])))
        ((functor_X_eq N e he F (permSimplex.{u} h π)
            (αL.toOrderHom (Fin.last (l1Dist ε δ.1)))).trans
          (congrArg (functorVertex N e F) (by rw [hαLL, hδ_eval])))).symm
      exact (castHom_f_congr _ hαL0.symm hαLL.symm (fullMid_map_prefixHom ha_pos _).symm
        _ _ _ _).trans (hstep.trans (castHom_simplex_congr N e F hL_map _ _ _ _ _ _ _))
    have hright_eq :
        castHom hXδ
          ((functor_X_eq N e he F (permSimplex h π) (Fin.last (l1Dist ε ε'))).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h π)))
          ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
            ⟨l1Dist ε δ.1, by omega⟩ (Fin.last (l1Dist ε ε'))
            ((fullMid (l1Dist ε ε')).drop (l1Dist ε δ.1 - 1 + 1))) =
        castHom
          ((functor_X_eq N e he F (permSimplex h2 π₂) 0).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h2 π₂)))
          ((functor_X_eq N e he F (permSimplex h2 π₂) (Fin.last (l1Dist δ.1 ε'))).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h2 π₂)))
          ((e (l1Dist δ.1 ε') (F.app (op ⦋l1Dist δ.1 ε'⦌) (permSimplex h2 π₂))).f
            0 (Fin.last (l1Dist δ.1 ε')) (fullMid (l1Dist δ.1 ε'))) := by
      have h2s : IsStrictChain (αR.toOrderHom 0) (αR.toOrderHom (Fin.last (l1Dist δ.1 ε')))
          ((fullMid (l1Dist δ.1 ε')).map αR.toOrderHom) := by
        rw [hαR0, hαRL, fullMid_map_suffixHom ha_pos hb_pos hab]
        have hdr := isStrictChain_drop (fullMid_strict hm_pos)
          ⟨l1Dist ε δ.1 - 1, by rw [fullMid_length]; omega⟩
        have hg : (fullMid (l1Dist ε ε')).get ⟨l1Dist ε δ.1 - 1, by rw [fullMid_length]; omega⟩ =
            ⟨l1Dist ε δ.1, by omega⟩ := by
          apply Fin.ext; simp [List.get_eq_getElem, fullMid_getElem]; omega
        have hadd1 : l1Dist ε δ.1 - 1 + 1 = l1Dist ε δ.1 := by omega
        rwa [hg, hadd1] at hdr
      have hstep := (functor_map_f_eq N e he F αR (permSimplex.{u} h π) 0 (Fin.last (l1Dist δ.1 ε'))
        (fullMid (l1Dist δ.1 ε')) (fullMid_strict hb_pos) h2s
        (A := functorVertex N e F δ.1) (B := functorVertex N e F ε')
        ((functor_X_eq N e he F ((cubeSSet.{u + 1} n).map αR.op (permSimplex.{u} h π)) 0).trans
          (congrArg (functorVertex N e F) (by
            change cubeEval (permSimplex.{u} h π) (αR.toOrderHom 0) = δ.1
            rw [hαR0, hδ_eval])))
        ((functor_X_eq N e he F ((cubeSSet.{u + 1} n).map αR.op (permSimplex.{u} h π))
            (Fin.last (l1Dist δ.1 ε'))).trans
          (congrArg (functorVertex N e F) (by
            change cubeEval (permSimplex.{u} h π) (αR.toOrderHom (Fin.last (l1Dist δ.1 ε'))) = ε'
            rw [hαRL, cubeEval_permSimplex_last.{u}])))
        ((functor_X_eq N e he F (permSimplex.{u} h π) (αR.toOrderHom 0)).trans
          (congrArg (functorVertex N e F) (by rw [hαR0, hδ_eval])))
        ((functor_X_eq N e he F (permSimplex.{u} h π)
            (αR.toOrderHom (Fin.last (l1Dist δ.1 ε')))).trans
          (congrArg (functorVertex N e F) (by rw [hαRL, cubeEval_permSimplex_last.{u}])))).symm
      have hadd1 : l1Dist ε δ.1 - 1 + 1 = l1Dist ε δ.1 := by omega
      exact (castHom_f_congr _ hαR0.symm hαRL.symm
        ((fullMid_map_suffixHom ha_pos hb_pos hab).trans (by rw [hadd1])).symm
        _ _ _ _).trans (hstep.trans (castHom_simplex_congr N e F hR_map _ _ _ _ _ _ _))
    have hcomp_split :
        castHom
          ((functor_X_eq N e he F (permSimplex h π) 0).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h π)))
          ((functor_X_eq N e he F (permSimplex h π) (Fin.last (l1Dist ε ε'))).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h π)))
          (((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
              ⟨l1Dist ε δ.1 - 1 + 1, by omega⟩ (Fin.last (l1Dist ε ε'))
              ((fullMid (l1Dist ε ε')).drop (l1Dist ε δ.1 - 1 + 1))).comp
            ((e (l1Dist ε ε') (F.app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
              0 ⟨l1Dist ε δ.1 - 1 + 1, by omega⟩
              ((fullMid (l1Dist ε ε')).take (l1Dist ε δ.1 - 1)))) =
        (castHom
          ((functor_X_eq N e he F (permSimplex h2 π₂) 0).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h2 π₂)))
          ((functor_X_eq N e he F (permSimplex h2 π₂) (Fin.last (l1Dist δ.1 ε'))).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h2 π₂)))
          ((e (l1Dist δ.1 ε') (F.app (op ⦋l1Dist δ.1 ε'⦌) (permSimplex h2 π₂))).f
            0 (Fin.last (l1Dist δ.1 ε')) (fullMid (l1Dist δ.1 ε')))).comp
        (castHom
          ((functor_X_eq N e he F (permSimplex h1 π₁) 0).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_zero h1 π₁)))
          ((functor_X_eq N e he F (permSimplex h1 π₁) (Fin.last (l1Dist ε δ.1))).trans
            (congrArg (functorVertex N e F) (cubeEval_permSimplex_last h1 π₁)))
          ((e (l1Dist ε δ.1) (F.app (op ⦋l1Dist ε δ.1⦌) (permSimplex h1 π₁))).f
            0 (Fin.last (l1Dist ε δ.1)) (fullMid (l1Dist ε δ.1)))) := by
      rw [← hleft_eq, ← hright_eq, castHom_comp]
      have hcongr_m : ∀ (u : Fin (l1Dist ε ε' + 1)) (hu : u = ⟨l1Dist ε δ.1, by omega⟩),
          ((e _ (F.app _ (permSimplex h π))).f u (Fin.last _)
              ((fullMid (l1Dist ε ε')).drop (l1Dist ε δ.1 - 1 + 1))).comp
            ((e _ (F.app _ (permSimplex h π))).f 0 u
              ((fullMid (l1Dist ε ε')).take (l1Dist ε δ.1 - 1))) =
          ((e _ (F.app _ (permSimplex h π))).f ⟨l1Dist ε δ.1, by omega⟩ (Fin.last _)
              ((fullMid (l1Dist ε ε')).drop (l1Dist ε δ.1 - 1 + 1))).comp
            ((e _ (F.app _ (permSimplex h π))).f 0 ⟨l1Dist ε δ.1, by omega⟩
              ((fullMid (l1Dist ε ε')).take (l1Dist ε δ.1 - 1))) := by
        rintro _ rfl; rfl
      rw [hcongr_m _ hmid_eq]
    rw [hcomp_split, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    dsimp only [π]
    rw [Equiv.Perm.sign_mul, Units.val_mul, sign_shufflePerm, sign_blockPerm]
    have hexp : l1Dist ε ε' - 1 - (l1Dist ε δ.1 - 1) = l1Dist δ.1 ε' := by omega
    rw [hexp, sgnCube, pow_add]
    ring
  simp_rw [hterm_cp, ← Finset.smul_sum]
  congr 1
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

noncomputable def ofFunctor {n : ℕ} (F : cubeSSet.{u + 1} n ⟶ N) : Hypercube k n :=
  hypercubeOfSigned (functorVertex N e F) (ofFunctorD N e he F)
    (ofFunctorD_shifts N e he F) (ofFunctorD_dHom N e he F)

theorem ofFunctor_toFunctor {n : ℕ} (H : Hypercube k n) :
    ofFunctor N e he (toFunctor N e he H) = H := by
  have h1 := hypercubeOfSigned_of_hypercube H
  conv_rhs => rw [← h1]
  have hX : functorVertex N e (toFunctor N e he H) = H.vertexComplex :=
    funext fun ε => toFunctor_vertex N e he H ε
  have hD : HEq (ofFunctorD N e he (toFunctor N e he H))
      (fun ε ε' (h : ε < ε') => signedD H ε ε' (le_of_lt h)) := by
    refine Function.hfunext rfl fun ε _ hε => ?_; subst hε
    refine Function.hfunext rfl fun ε' _ hε' => ?_; subst hε'
    refine Function.hfunext rfl fun h _ hh => ?_; subst hh
    have hA : functorVertex N e (toFunctor N e he H) ε = H.vertexComplex ε :=
      toFunctor_vertex N e he H ε
    have hB : functorVertex N e (toFunctor N e he H) ε' = H.vertexComplex ε' :=
      toFunctor_vertex N e he H ε'
    have hcast : castHom hA hB (ofFunctorD N e he (toFunctor N e he H) ε ε' h) =
        signedD H ε ε' (le_of_lt h) := by
      unfold ofFunctorD
      rw [castHom_sum]
      have hterm : ∀ π : Equiv.Perm (Fin (l1Dist ε ε')),
          castHom hA hB
            ((Equiv.Perm.sign π : ℤ) •
              castHom
                ((functor_X_eq N e he (toFunctor N e he H) (permSimplex h π) 0).trans
                  (congrArg (functorVertex N e (toFunctor N e he H))
                    (cubeEval_permSimplex_zero h π)))
                ((functor_X_eq N e he (toFunctor N e he H) (permSimplex h π) (Fin.last
                  (l1Dist ε ε'))).trans
                  (congrArg (functorVertex N e (toFunctor N e he H))
                    (cubeEval_permSimplex_last h π)))
                ((e (l1Dist ε ε') ((toFunctor N e he H).app (op ⦋l1Dist ε ε'⦌) (permSimplex h π))).f
                  0 (Fin.last (l1Dist ε ε')) (fullMid (l1Dist ε ε')))) =
          evalVec H ε ε' ((Equiv.Perm.sign π : ℤ) • Psi ε ε' (permChain ε ε' π)) := by
        intro π
        rw [castHom_zsmul, castHom_castHom, map_zsmul]
        congr 1
        have hsim := toFunctor_apply_simplex N e he H (permSimplex h π)
        have hstr := fullMid_strict (l1Dist_pos_of_lt h)
        have hstr_c : IsStrictChain (cubeEvalOrderHom (permSimplex.{u} h π) 0)
            (cubeEvalOrderHom (permSimplex.{u} h π) (Fin.last (l1Dist ε ε')))
            ((fullMid (l1Dist ε ε')).map (cubeEvalOrderHom (permSimplex.{u} h π))) := by
          change IsStrictChain (cubeEval (permSimplex.{u} h π) 0)
            (cubeEval (permSimplex.{u} h π) (Fin.last (l1Dist ε ε')))
            ((fullMid (l1Dist ε ε')).map (cubeEval (permSimplex.{u} h π)))
          rw [cubeEval_permSimplex_zero, cubeEval_permSimplex_last, fullMid_map_permSimplex]
          exact isStrictChain_permChain h π
        have hgen : ∀ (σ : DGNerveSimplex k (l1Dist ε ε'))
            (hσ : σ = dgPosetPullback (hypercubeDGPoset H) (cubeEvalOrderHom (permSimplex.{u} h π)))
            (ha : σ.X 0 = H.vertexComplex ε) (hb : σ.X (Fin.last (l1Dist ε ε')) =
              H.vertexComplex ε'),
            castHom ha hb (σ.f 0 (Fin.last (l1Dist ε ε')) (fullMid (l1Dist ε ε'))) =
              evalVec H ε ε' (Psi ε ε' (permChain ε ε' π)) := by
          rintro _ rfl ha hb
          have ha' : (hypercubeDGPoset H).X (cubeEvalOrderHom (permSimplex.{u} h π) 0) =
              H.vertexComplex ε := ha
          have hb' : (hypercubeDGPoset H).X
              (cubeEvalOrderHom (permSimplex.{u} h π) (Fin.last (l1Dist ε ε'))) =
              H.vertexComplex ε' := hb
          have hpb := posetPb_f_strict (hypercubeDGPoset H)
            (cubeEvalOrderHom (permSimplex.{u} h π)) hstr hstr_c
          have hgen2 : ∀ (x y : Fin n → Fin 2) (l : List (Fin n → Fin 2))
              (hx : x = ε) (hy : y = ε') (hl : l = permChain ε ε' π)
              (hA' : (hypercubeDGPoset H).X x = H.vertexComplex ε)
              (hB' : (hypercubeDGPoset H).X y = H.vertexComplex ε'),
              castHom hA' hB' ((hypercubeDGPoset H).f x y l) =
                (hypercubeDGPoset H).f ε ε' (permChain ε ε' π) := by
            rintro _ _ _ rfl rfl rfl _ _; rfl
          exact (congrArg (castHom ha' hb') hpb).trans
            (hgen2 _ _ _ (cubeEval_permSimplex_zero.{u} h π) (cubeEval_permSimplex_last.{u} h π)
              (fullMid_map_permSimplex.{u} h π) ha' hb')
        exact hgen _ hsim _ _
      rw [Finset.sum_congr rfl fun π _ => hterm π, ← map_sum]
      change evalVec H ε ε' (ThetaVec ε ε') = _
      rw [ThetaVec_eq_single_nil (l1Dist ε ε') ε ε' h rfl, evalVec_single, one_smul]
      exact evalSingle_nil_of_le H (le_of_lt h)
    have hheq : ∀ {A B A' B' : ChainComplex k} (h1' : A = A') (h2' : B = B')
        (f : Total A.C →ₗ[k] Total B.C) (g : Total A'.C →ₗ[k] Total B'.C),
        castHom h1' h2' f = g → HEq f g := by
      rintro _ _ _ _ rfl rfl _ _ rfl; rfl
    exact hheq hA hB _ _ hcast
  dsimp only [ofFunctor]
  have hcongr : ∀ (X₁ X₂ : (Fin n → Fin 2) → ChainComplex k)
      (D₁ : ∀ ε ε', ε < ε' → Total (X₁ ε).C →ₗ[k] Total (X₁ ε').C)
      (D₂ : ∀ ε ε', ε < ε' → Total (X₂ ε).C →ₗ[k] Total (X₂ ε').C)
      (hsh₁ hsh₂ hd₁ hd₂),
      X₁ = X₂ → HEq D₁ D₂ →
      hypercubeOfSigned X₁ D₁ hsh₁ hd₁ = hypercubeOfSigned X₂ D₂ hsh₂ hd₂ := by
    rintro X _ D _ _ _ _ _ rfl hD'; cases hD'; rfl
  exact hcongr _ _ _ _ _ _ _ _ hX hD

noncomputable def sqToFun (S : HomotopyCommSquare k) : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ N :=
  cube2Iso.hom ≫ toFunctor N e he (sqToHc S)

noncomputable def funToSq (F : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ N) : HomotopyCommSquare k :=
  hcToSq (ofFunctor N e he (cube2Iso.inv ≫ F))

lemma funToSq_sqToFun (S : HomotopyCommSquare k) :
    funToSq N e he (sqToFun N e he S) = S := by
  unfold funToSq sqToFun
  rw [← Category.assoc, cube2Iso.inv_hom_id, Category.id_comp, ofFunctor_toFunctor, hcToSq_sqToHc]

lemma sqToFun_props (S : HomotopyCommSquare k) :
    let F := sqToFun N e he S
    (e 0 (F.app (op ⦋0⦌) sqV00)).X 0 = S.C00 ∧
    (e 0 (F.app (op ⦋0⦌) sqV10)).X 0 = S.C10 ∧
    (e 0 (F.app (op ⦋0⦌) sqV01)).X 0 = S.C01 ∧
    (e 0 (F.app (op ⦋0⦌) sqV11)).X 0 = S.C11 ∧
    (∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE_f1)).f 0 1 [] = castHom h0 h1 S.f1) ∧
    (∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE_g1)).f 0 1 [] = castHom h0 h1 S.g1) ∧
    (∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE_f2)).f 0 1 [] = castHom h0 h1 S.f2) ∧
    (∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE_g2)).f 0 1 [] = castHom h0 h1 S.g2) ∧
    (∃ (h10 : S.C00 = (e 2 (F.app (op ⦋2⦌) sqT1)).X 0)
       (h12 : S.C11 = (e 2 (F.app (op ⦋2⦌) sqT1)).X 2)
       (h20 : S.C00 = (e 2 (F.app (op ⦋2⦌) sqT2)).X 0)
       (h22 : S.C11 = (e 2 (F.app (op ⦋2⦌) sqT2)).X 2),
       castHom h10.symm h12.symm ((e 2 (F.app (op ⦋2⦌) sqT1)).f 0 2 [1]) -
       castHom h20.symm h22.symm ((e 2 (F.app (op ⦋2⦌) sqT2)).f 0 2 [1]) = S.H) := by
  intro F
  have hF_app : ∀ {r : ℕ} (x : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋r⦌),
      F.app (op ⦋r⦌) x = (toFunctor N e he (sqToHc S)).app (op ⦋r⦌) (cube2Iso.hom.app (op ⦋r⦌) x) :=
    fun _ => rfl
  have hv00 : (sqToHc S).vertexComplex v00 = S.C00 :=
    (hypercubeOfSigned_vertexComplex _ _ _ _ v00).trans (sqVertex_v00 S)
  have hv10 : (sqToHc S).vertexComplex v10 = S.C10 :=
    (hypercubeOfSigned_vertexComplex _ _ _ _ v10).trans (sqVertex_v10 S)
  have hv01 : (sqToHc S).vertexComplex v01 = S.C01 :=
    (hypercubeOfSigned_vertexComplex _ _ _ _ v01).trans (sqVertex_v01 S)
  have hv11 : (sqToHc S).vertexComplex v11 = S.C11 :=
    (hypercubeOfSigned_vertexComplex _ _ _ _ v11).trans (sqVertex_v11 S)
  have hedge : ∀ (ε ε' : Fin 2 → Fin 2) (h : ε < ε') (hl1 : l1Dist ε ε' = 1)
      (A B : ChainComplex k) (hA : (sqToHc S).vertexComplex ε = A)
      (hB : (sqToHc S).vertexComplex ε' = B) (g : Total A.C →ₗ[k] Total B.C)
      (hg : castHom hA hB (signedD (sqToHc S) ε ε' (le_of_lt h)) = g)
      (sqE : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)
      (hE : cube2Iso.hom.app (op ⦋1⦌) sqE = cubeEdge 2 ε ε'),
      ∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE)).f 0 1 [] = castHom h0 h1 g := by
    intro ε ε' h hl1 A B hA hB g hg sqE hE
    obtain ⟨h0, h1, hf⟩ := toFunctor_unitEdge N e he (sqToHc S) ε ε' (le_of_lt h) hl1
    rw [hF_app, hE]
    refine ⟨hA.symm.trans h0.symm, hB.symm.trans h1.symm, ?_⟩
    let s : Total ((sqToHc S).vertexComplex ε).C →ₗ[k] Total ((sqToHc S).vertexComplex ε').C :=
      signedD (sqToHc S) ε ε' (le_of_lt h)
    have hf' : (e 1 ((toFunctor N e he (sqToHc S)).app (op ⦋1⦌) (cubeEdge 2 ε ε'))).f 0 1 [] =
        castHom h0.symm h1.symm s := hf
    have hg' : castHom hA hB s = g := hg
    rw [hf', ← hg']
    exact (castHom_castHom hA hB (hA.symm.trans h0.symm) (hB.symm.trans h1.symm) s).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF_app, cube2Iso_hom_sqV00, toFunctor_vertex, hv00]
  · rw [hF_app, cube2Iso_hom_sqV10, toFunctor_vertex, hv10]
  · rw [hF_app, cube2Iso_hom_sqV01, toFunctor_vertex, hv01]
  · rw [hF_app, cube2Iso_hom_sqV11, toFunctor_vertex, hv11]
  · refine hedge v00 v10 v00_lt_v10 l1Dist_v00_v10 S.C00 S.C10 hv00 hv10 S.f1 ?_ sqE_f1
      cube2Iso_hom_sqE_f1
    dsimp only [sqToHc]; rw [hypercubeOfSigned_signedD _ _ _ _ v00_lt_v10, sqSignedD_v00_v10]
    exact castHom_of_heq _ _ _ _ HEq.rfl
  · refine hedge v10 v11 v10_lt_v11 l1Dist_v10_v11 S.C10 S.C11 hv10 hv11 S.g1 ?_ sqE_g1
      cube2Iso_hom_sqE_g1
    dsimp only [sqToHc]; rw [hypercubeOfSigned_signedD _ _ _ _ v10_lt_v11, sqSignedD_v10_v11]
    exact castHom_of_heq _ _ _ _ HEq.rfl
  · refine hedge v00 v01 v00_lt_v01 l1Dist_v00_v01 S.C00 S.C01 hv00 hv01 S.f2 ?_ sqE_f2
      cube2Iso_hom_sqE_f2
    dsimp only [sqToHc]; rw [hypercubeOfSigned_signedD _ _ _ _ v00_lt_v01, sqSignedD_v00_v01]
    exact castHom_of_heq _ _ _ _ HEq.rfl
  · refine hedge v01 v11 v01_lt_v11 l1Dist_v01_v11 S.C01 S.C11 hv01 hv11 S.g2 ?_ sqE_g2
      cube2Iso_hom_sqE_g2
    dsimp only [sqToHc]; rw [hypercubeOfSigned_signedD _ _ _ _ v01_lt_v11, sqSignedD_v01_v11]
    exact castHom_of_heq _ _ _ _ HEq.rfl
  · -- The two 2-simplices sqT1 and sqT2 satisfy F(sqT1) - F(sqT2) = S.H!
    have hT1_eval := cube2Iso_sqT1_eval.{u}
    have hT2_eval := cube2Iso_sqT2_eval.{u}
    have h10 : S.C00 = (e 2 (F.app (op ⦋2⦌) sqT1)).X 0 := by
      rw [hF_app, toFunctor_apply_simplex]
      change S.C00 = (sqToHc S).vertexComplex (cubeEval (cube2Iso.hom.app (op ⦋2⦌) sqT1) 0)
      rw [hT1_eval 0]; exact hv00.symm
    have h12 : S.C11 = (e 2 (F.app (op ⦋2⦌) sqT1)).X 2 := by
      rw [hF_app, toFunctor_apply_simplex]
      change S.C11 = (sqToHc S).vertexComplex (cubeEval (cube2Iso.hom.app (op ⦋2⦌) sqT1) 2)
      rw [hT1_eval 2]; exact hv11.symm
    have h20 : S.C00 = (e 2 (F.app (op ⦋2⦌) sqT2)).X 0 := by
      rw [hF_app, toFunctor_apply_simplex]
      change S.C00 = (sqToHc S).vertexComplex (cubeEval (cube2Iso.hom.app (op ⦋2⦌) sqT2) 0)
      rw [hT2_eval 0]; exact hv00.symm
    have h22 : S.C11 = (e 2 (F.app (op ⦋2⦌) sqT2)).X 2 := by
      rw [hF_app, toFunctor_apply_simplex]
      change S.C11 = (sqToHc S).vertexComplex (cubeEval (cube2Iso.hom.app (op ⦋2⦌) sqT2) 2)
      rw [hT2_eval 2]; exact hv11.symm
    refine ⟨h10, h12, h20, h22, ?_⟩
    have hEvalT : ∀ (sqT : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌) (midv : Fin 2 → Fin 2)
        (hEv : ∀ s : Fin 3, cubeEval (cube2Iso.{u}.hom.app (op ⦋2⦌) sqT) s =
          (![v00, midv, v11] : Fin 3 → Fin 2 → Fin 2) s)
        (hstr_m : IsStrictChain v00 v11 [midv])
        (ha : (e 2 (F.app (op ⦋2⦌) sqT)).X 0 = S.C00)
        (hb : (e 2 (F.app (op ⦋2⦌) sqT)).X 2 = S.C11),
        castHom ha hb ((e 2 (F.app (op ⦋2⦌) sqT)).f 0 2 [1]) =
          castHom hv00 hv11 (evalVec (sqToHc S) v00 v11 (Psi v00 v11 [midv])) := by
      intro sqT midv hEv hstr_m ha hb
      have hsim : e 2 (F.app (op ⦋2⦌) sqT) =
          dgPosetPullback (hypercubeDGPoset (sqToHc S))
            (cubeEvalOrderHom (cube2Iso.hom.app (op ⦋2⦌) sqT)) := by
        rw [hF_app, toFunctor_apply_simplex]
      have hstr02 : IsStrictChain (0 : Fin 3) 2 [1] := by simp [IsStrictChain]
      have hstr_c : IsStrictChain (cubeEvalOrderHom (cube2Iso.hom.app (op ⦋2⦌) sqT) 0)
          (cubeEvalOrderHom (cube2Iso.hom.app (op ⦋2⦌) sqT) 2)
          ([1].map (cubeEvalOrderHom (cube2Iso.hom.app (op ⦋2⦌) sqT))) := by
        change IsStrictChain (cubeEval _ 0) (cubeEval _ 2) [cubeEval _ 1]
        rw [hEv 0, hEv 1, hEv 2]; exact hstr_m
      have hgen : ∀ (σ : DGNerveSimplex k 2)
          (hσ : σ = dgPosetPullback (hypercubeDGPoset (sqToHc S))
            (cubeEvalOrderHom (cube2Iso.hom.app (op ⦋2⦌) sqT)))
          (hA' : σ.X 0 = S.C00) (hB' : σ.X 2 = S.C11),
          castHom hA' hB' (σ.f 0 2 [1]) =
            castHom hv00 hv11 (evalVec (sqToHc S) v00 v11 (Psi v00 v11 [midv])) := by
        rintro _ rfl hA' hB'
        have hA1 : (hypercubeDGPoset (sqToHc S)).X
            (cubeEvalOrderHom (cube2Iso.hom.app (op ⦋2⦌) sqT) 0) = S.C00 := hA'
        have hB1 : (hypercubeDGPoset (sqToHc S)).X
            (cubeEvalOrderHom (cube2Iso.hom.app (op ⦋2⦌) sqT) 2) = S.C11 := hB'
        have hpb := posetPb_f_strict (hypercubeDGPoset (sqToHc S))
          (cubeEvalOrderHom (cube2Iso.hom.app (op ⦋2⦌) sqT)) hstr02 hstr_c
        have hgen2 : ∀ (x y : Fin 2 → Fin 2) (l : List (Fin 2 → Fin 2))
            (hx : x = v00) (hy : y = v11) (hl : l = [midv])
            (hA2 : (hypercubeDGPoset (sqToHc S)).X x = S.C00)
            (hB2 : (hypercubeDGPoset (sqToHc S)).X y = S.C11),
            castHom hA2 hB2 ((hypercubeDGPoset (sqToHc S)).f x y l) =
              castHom hv00 hv11 ((hypercubeDGPoset (sqToHc S)).f v00 v11 [midv]) := by
          rintro _ _ _ rfl rfl rfl _ _; rfl
        exact (congrArg (castHom hA1 hB1) hpb).trans
          (hgen2 _ _ _ (hEv 0) (hEv 2) (by change [cubeEval _ 1] = [midv]; rw [hEv 1]; rfl) hA1 hB1)
      exact hgen _ hsim ha hb
    have hst1 : IsStrictChain v00 v11 [v10] := by
      simp [IsStrictChain, v00_lt_v10, v10_lt_v11, v00_lt_v11]
    have hst2 : IsStrictChain v00 v11 [v01] := by
      simp [IsStrictChain, v00_lt_v01, v01_lt_v11, v00_lt_v11]
    rw [hEvalT sqT1 v10 hT1_eval hst1 h10.symm h12.symm,
      hEvalT sqT2 v01 hT2_eval hst2 h20.symm h22.symm, ← castHom_sub, ← map_sub]
    rw [thetaVec_v00_v11, ThetaVec_eq_single_nil (l1Dist v00 v11) v00 v11 v00_lt_v11 rfl,
      evalVec_single, one_smul, evalSingle_nil_of_le (sqToHc S) (le_of_lt v00_lt_v11)]
    dsimp only [sqToHc]
    rw [hypercubeOfSigned_signedD _ _ _ _ v00_lt_v11, sqSignedD_v00_v11]
    exact castHom_of_heq _ _ _ _ HEq.rfl

end Realization

end HypercubeFunctors

end OMA.P_mo_464259

theorem OMA.solution : type_of% @OMA.S_mo_464259.main := by
  intro k _
  refine ⟨OMA.P_mo_464259.exists_isDgNerve k, ?_⟩
  intro N e he
  refine ⟨OMA.P_mo_464259.isQuasicategory_of_isDgNerve N e he, ?_, ?_, ?_⟩
  · intro n
    exact ⟨OMA.P_mo_464259.toFunctor N e he, OMA.P_mo_464259.ofFunctor N e he,
      OMA.P_mo_464259.ofFunctor_toFunctor N e he,
      OMA.P_mo_464259.toFunctor_vertex N e he,
      OMA.P_mo_464259.toFunctor_unitEdge N e he⟩
  · exact ⟨OMA.P_mo_464259.sqToHc, OMA.P_mo_464259.hcToSq,
      OMA.P_mo_464259.hcToSq_sqToHc, OMA.P_mo_464259.sqToHc_hcToSq⟩
  · exact ⟨OMA.P_mo_464259.sqToFun N e he, OMA.P_mo_464259.funToSq N e he,
      OMA.P_mo_464259.funToSq_sqToFun N e he,
      OMA.P_mo_464259.sqToFun_props N e he⟩
