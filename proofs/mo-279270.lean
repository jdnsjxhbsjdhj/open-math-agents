import OMAStatements.S_mo_279270
import Mathlib

namespace OMA_H_S
open OMA.S_mo_279270 Matrix
open scoped TensorProduct

variable {k : Type} [CommRing k] {d m n : ℕ}

lemma comp_inj (s : Equiv.Perm (Fin d)) (u v : Word d n) : u ∘ s = v ∘ s ↔ u = v := by
  constructor
  · intro h
    funext j
    obtain ⟨t,rfl⟩ := s.surjective j
    exact congrFun h t
  · rintro rfl; rfl

lemma push_inv (p : Word d n) : Invariant (push k p) := by
  intro u v s
  simp only [push, of_apply]
  have : p ∘ (v ∘ s) = u ∘ s ↔ p ∘ v = u := comp_inj s (p ∘ v) u
  simp only [this]

lemma weight_inv (t : Word d d) : Invariant (weight k t) := by
  classical
  intro u v s
  unfold weight
  rw [diagonal_apply, diagonal_apply]
  have h : (∃ r : Equiv.Perm (Fin d), t ∘ r = u ∘ s) ↔ (∃ r : Equiv.Perm (Fin d), t ∘ r = u) := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨s.symm.trans r, ?_⟩
      funext i
      have := congrFun hr (s.symm i)
      simpa using this
    · rintro ⟨r, hr⟩
      exact ⟨s.trans r, by rw [← hr]; rfl⟩
  simp only [comp_inj, h]

lemma tr_inv {a : Matrix (Word d n) (Word d m) k} (h : Invariant a) : Invariant aᵀ :=
  fun u v s => h v u s

noncomputable def orb (k : Type) [CommRing k] (p : Word d n) (q : Word d m) :
    Matrix (Word d n) (Word d m) k := by
  classical
  exact Matrix.of fun x z => if ∃ s : Equiv.Perm (Fin d), p ∘ s = x ∧ q ∘ s = z then 1 else 0

lemma orb_factor (p : Word d n) (q : Word d m) :
    ∃ t : Word d d, orb k p q = push k p * weight k t * (push k q)ᵀ := by
  classical
  let g : Fin d → Fin n × Fin m := fun i => (p i, q i)
  have ex : ∀ y, (∃ j, g j = y) → ∃ j, g j = y := fun _ h => h
  let h : Fin n × Fin m → Fin d → Fin d := fun y i =>
    if hy : ∃ j, g j = y then Classical.choose hy else i
  let t : Word d d := fun i => h (g i) i
  have gt : ∀ i, g (t i) = g i := by
    intro i
    have hy : ∃ j, g j = g i := ⟨i, rfl⟩
    have : t i = Classical.choose hy := dif_pos hy
    rw [this]; exact Classical.choose_spec hy
  have tg : ∀ i j, g i = g j → t i = t j := by
    intro i j e
    have hi : ∃ a, g a = g i := ⟨i, rfl⟩
    have hj : ∃ a, g a = g j := ⟨j, rfl⟩
    have e1 : t i = Classical.choose hi := dif_pos hi
    have e2 : t j = Classical.choose hj := dif_pos hj
    rw [e1, e2]
    congr 1
    rw [e]
  have pt : ∀ s : Fin d → Fin d, p ∘ (t ∘ s) = p ∘ s := fun s => by
    funext i; exact congrArg Prod.fst (gt (s i))
  have qt : ∀ s : Fin d → Fin d, q ∘ (t ∘ s) = q ∘ s := fun s => by
    funext i; exact congrArg Prod.snd (gt (s i))
  refine ⟨t, ?_⟩
  ext x z
  have key : ∀ w, (push k p * weight k t) x w * (push k q)ᵀ w z =
      if (∃ s : Equiv.Perm (Fin d), t ∘ s = w) ∧ p ∘ w = x ∧ q ∘ w = z then 1 else 0 := by
    intro w
    unfold weight
    rw [mul_diagonal]
    simp only [push, of_apply, transpose_apply]
    by_cases h1 : p ∘ w = x <;> by_cases h2 : q ∘ w = z <;>
      by_cases h3 : ∃ s : Equiv.Perm (Fin d), t ∘ s = w <;> simp [h1, h2, h3]
  rw [mul_apply]
  simp only [key]
  unfold orb
  simp only [of_apply]
  by_cases H : ∃ s : Equiv.Perm (Fin d), p ∘ s = x ∧ q ∘ s = z
  · rw [if_pos H]
    obtain ⟨s, hx, hz⟩ := H
    rw [Finset.sum_eq_single (t ∘ s)]
    · rw [if_pos]
      exact ⟨⟨s, rfl⟩, (pt s).trans hx, (qt s).trans hz⟩
    · intro w _ hw
      rw [if_neg]
      rintro ⟨⟨r, rfl⟩, h1, h2⟩
      apply hw
      funext i
      apply tg
      have a := congrFun (((pt r).symm.trans h1).trans hx.symm) i
      have b := congrFun (((qt r).symm.trans h2).trans hz.symm) i
      exact Prod.ext a b
    · simp
  · rw [if_neg H]
    symm
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    rintro ⟨⟨r, rfl⟩, h1, h2⟩
    exact H ⟨r, (pt r).symm.trans h1, (qt r).symm.trans h2⟩

lemma orb_expand (a : Matrix (Word d n) (Word d m) k) (ha : Invariant a) :
    ∃ (S : Finset (Matrix (Word d n) (Word d m) k)) (c : Matrix (Word d n) (Word d m) k → k),
      (∀ M ∈ S, ∃ p q, M = orb k p q) ∧ a = ∑ M ∈ S, c M • M := by
  classical
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact ⟨∅, 0, by simp, Subsingleton.elim _ _⟩
  let S := Finset.univ.image (fun pq : Word d n × Word d m => orb k pq.1 pq.2)
  have hS : ∀ M ∈ S, ∃ pq : Word d n × Word d m, M = orb k pq.1 pq.2 := by
    intro M hM
    obtain ⟨pq, _, e⟩ := Finset.mem_image.1 hM
    exact ⟨pq, e.symm⟩
  let c : Matrix (Word d n) (Word d m) k → k := fun M =>
    if h : ∃ pq : Word d n × Word d m, M = orb k pq.1 pq.2 then
      a (Classical.choose h).1 (Classical.choose h).2 else 0
  refine ⟨S, c, fun M hM => let ⟨pq, e⟩ := hS M hM; ⟨pq.1, pq.2, e⟩, ?_⟩
  ext x z
  have val : ∀ (p : Word d n) (q : Word d m), orb k p q x z =
      if ∃ s : Equiv.Perm (Fin d), p ∘ s = x ∧ q ∘ s = z then 1 else 0 := fun p q => rfl
  have self : orb k x z x z = 1 := by
    rw [val, if_pos]
    exact ⟨Equiv.refl _, rfl, rfl⟩
  have mem : orb k x z ∈ S := Finset.mem_image.2 ⟨(x, z), Finset.mem_univ _, rfl⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (orb k x z)]
  · have h : ∃ pq : Word d n × Word d m, orb k x z = orb k pq.1 pq.2 := ⟨(x, z), rfl⟩
    have hc : c (orb k x z) = a (Classical.choose h).1 (Classical.choose h).2 := dif_pos h
    rw [Matrix.smul_apply, self, smul_eq_mul, mul_one, hc]
    have sp := Classical.choose_spec h
    generalize Classical.choose h = pq at sp ⊢
    have e := congrFun (congrFun sp x) z
    rw [self, val] at e
    split_ifs at e with H
    · obtain ⟨s, h1, h2⟩ := H
      rw [← h1, ← h2, ha]
    · exact absurd e one_ne_zero
  · intro M hM hne
    obtain ⟨⟨p, q⟩, rfl⟩ := hS M hM
    rw [Matrix.smul_apply, val, if_neg, smul_zero]
    rintro ⟨s, h1, h2⟩
    apply hne
    ext x' z'
    change (if _ then (1:k) else 0) = (if _ then (1:k) else 0)
    refine if_congr ?_ rfl rfl
    subst h1 h2
    constructor
    · rintro ⟨r, hr1, hr2⟩
      exact ⟨r.trans s.symm, by rw [← hr1]; funext i; simp, by rw [← hr2]; funext i; simp⟩
    · rintro ⟨r, hr1, hr2⟩
      exact ⟨r.trans s, by rw [← hr1]; rfl, by rw [← hr2]; rfl⟩
  · exact fun h => absurd mem h

lemma decomp (U : Obj k d) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → Mor (E k d) U)
    (b : ι → Mor U (E k d)), ∑ i, after (a i) (b i) = ident U := by
  classical
  have one_inv : Invariant (1 : Matrix (Word d U.rank) (Word d U.rank) k) := (free k d U.rank).inv
  obtain ⟨S, c, hS, h1⟩ := orb_expand _ one_inv
  have : ∀ M : S, ∃ (p q : Word d U.rank) (t : Word d d),
      (M : Matrix (Word d U.rank) (Word d U.rank) k) = push k p * weight k t * (push k q)ᵀ := by
    intro M
    obtain ⟨p, q, e⟩ := hS M.1 M.2
    obtain ⟨t, ht⟩ := orb_factor (k := k) p q
    exact ⟨p, q, t, e.trans ht⟩
  choose p q t h using this
  have mm : ∀ (X Y : Obj k d) (M : Matrix (Word d Y.rank) (Word d X.rank) k), Invariant M →
      Y.e * M * X.e ∈ maps X Y := by
    intro X Y M hM
    have inv : ∀ {a b c : ℕ} (A : Matrix (Word d a) (Word d b) k) (B : Matrix (Word d b) (Word d c) k),
        Invariant A → Invariant B → Invariant (A * B) := by
      intro a b c A B hA hB
      exact (after (k := k) (d := d) (U := free k d c) (V := free k d b) (W := free k d a)
        ⟨A, hA, Matrix.one_mul _, Matrix.mul_one _⟩ ⟨B, hB, Matrix.one_mul _, Matrix.mul_one _⟩).2.1
    refine ⟨inv _ _ (inv _ _ Y.inv hM) X.inv, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Y.idem]
    · rw [Matrix.mul_assoc, X.idem]
  have inv : ∀ {a b c : ℕ} (A : Matrix (Word d a) (Word d b) k) (B : Matrix (Word d b) (Word d c) k),
      Invariant A → Invariant B → Invariant (A * B) := by
    intro a b c A B hA hB
    exact (after (k := k) (d := d) (U := free k d c) (V := free k d b) (W := free k d a)
      ⟨A, hA, Matrix.one_mul _, Matrix.mul_one _⟩ ⟨B, hB, Matrix.one_mul _, Matrix.mul_one _⟩).2.1
  refine ⟨S, inferInstance,
    fun M => ⟨U.e * (c M.1 • (push k (p M) * weight k (t M))) * (1 : Matrix (Word d d) (Word d d) k), mm (E k d) U _ ?_⟩,
    fun M => ⟨(1 : Matrix (Word d d) (Word d d) k) * (push k (q M))ᵀ * U.e, mm U (E k d) _ (tr_inv (push_inv _))⟩, ?_⟩
  · intro u v s
    have := inv _ _ (push_inv (k := k) (p M)) (weight_inv (k := k) (t M)) u v s
    exact congrArg (c M.1 • ·) this
  · apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    change ∑ M : S, (U.e * (c M.1 • (push k (p M) * weight k (t M))) * (1 : Matrix (Word d d) (Word d d) k)) *
      ((1 : Matrix (Word d d) (Word d d) k) * (push k (q M))ᵀ * U.e) = U.e
    have step : ∀ M : S, (U.e * (c M.1 • (push k (p M) * weight k (t M))) * (1 : Matrix (Word d d) (Word d d) k)) *
        ((1 : Matrix (Word d d) (Word d d) k) * (push k (q M))ᵀ * U.e) = U.e * (c M.1 • M.1) * U.e := by
      intro M
      rw [Matrix.mul_one, Matrix.one_mul, h M]
      simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
    simp only [step]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_coe_sort S (fun M => c M • M), ← h1,
      Matrix.mul_one, U.idem]

variable (F G : Strict k d) (H : Contra k d)

noncomputable def mk (x : F.val (E k d)) (y : G.val (H.val (E k d))) : Value F G H :=
  (relations F G H).mkQ (x ⊗ₜ[k] y)

lemma rel (a : Mor (E k d) (E k d)) (x : F.val (E k d)) (y : G.val (H.val (E k d))) :
    mk F G H (F.act a x) y = mk F G H x (G.act (H.act a) y) := by
  classical
  let R : Submodule k (Mor (E k d) (E k d)) :=
    { carrier := {a | ∀ x y, mk F G H (F.act a x) y = mk F G H x (G.act (H.act a) y)}
      zero_mem' := by
        intro x y
        simp [mk, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
      add_mem' := by
        intro a b ha hb x y
        have h1 : (relations F G H).mkQ (F.act a x ⊗ₜ[k] y) =
            (relations F G H).mkQ (x ⊗ₜ[k] G.act (H.act a) y) := ha x y
        have h2 : (relations F G H).mkQ (F.act b x ⊗ₜ[k] y) =
            (relations F G H).mkQ (x ⊗ₜ[k] G.act (H.act b) y) := hb x y
        simp only [mk, map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
        rw [h1, h2]
      smul_mem' := by
        intro c a ha x y
        have h1 : (relations F G H).mkQ (F.act a x ⊗ₜ[k] y) =
            (relations F G H).mkQ (x ⊗ₜ[k] G.act (H.act a) y) := ha x y
        simp only [mk, map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
        rw [h1] }
  have gen : ∀ a, Generator a → a ∈ R := by
    intro a ha x y
    apply (Submodule.Quotient.eq _).2
    exact Submodule.subset_span ⟨a, ha, x, y, rfl⟩
  have cl : ∀ a b, a ∈ R → b ∈ R → after a b ∈ R := by
    intro a b ha hb x y
    rw [F.comp, ha, hb, H.comp, G.comp]
  suffices a ∈ R from this x y
  obtain ⟨S, c, hS, h1⟩ := orb_expand a.1 a.2.1
  have : ∀ M : S, ∃ b : Mor (E k d) (E k d), b ∈ R ∧ b.1 = M.1 := by
    intro M
    obtain ⟨p, q, e⟩ := hS M.1 M.2
    obtain ⟨t, ht⟩ := orb_factor (k := k) p q
    let A : Mor (E k d) (E k d) := ⟨push k p, push_inv p, Matrix.one_mul _, Matrix.mul_one _⟩
    let W : Mor (E k d) (E k d) := ⟨weight k t, weight_inv t, Matrix.one_mul _, Matrix.mul_one _⟩
    let B : Mor (E k d) (E k d) := ⟨(push k q)ᵀ, tr_inv (push_inv q), Matrix.one_mul _, Matrix.mul_one _⟩
    refine ⟨after (after A W) B, cl _ _ (cl _ _ (gen _ (Or.inl ⟨p, rfl⟩))
      (gen _ (Or.inr (Or.inr ⟨t, rfl⟩)))) (gen _ (Or.inr (Or.inl ⟨q, rfl⟩))), ?_⟩
    exact (e.trans ht).symm
  choose b hb hv using this
  have : a = ∑ M : S, c M.1 • b M := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    simp only [SetLike.val_smul, hv]
    rw [Finset.sum_coe_sort S (fun M => c M • M)]
    exact h1
  rw [this]
  exact R.sum_mem fun M _ => R.smul_mem _ (hb M)

variable {F G H}

lemma after_sum_left {ι : Type} [Fintype ι] {U V W : Obj k d} (b : ι → Mor V W) (a : Mor U V) :
    after (∑ i, b i) a = ∑ i, after (b i) a := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finset_sum]
  change ((∑ i, b i : Mor V W)).1 * a.1 = ∑ i, (b i).1 * a.1
  rw [AddSubmonoidClass.coe_finset_sum, Matrix.sum_mul]

lemma after_sum_right {ι : Type} [Fintype ι] {U V W : Obj k d} (b : Mor V W) (a : ι → Mor U V) :
    after b (∑ i, a i) = ∑ i, after b (a i) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finset_sum]
  change b.1 * ((∑ i, a i : Mor U V)).1 = ∑ i, b.1 * (a i).1
  rw [AddSubmonoidClass.coe_finset_sum, Matrix.mul_sum]

lemma after_assoc {U V W X : Obj k d} (c : Mor W X) (b : Mor V W) (a : Mor U V) :
    after (after c b) a = after c (after b a) :=
  Subtype.ext (Matrix.mul_assoc _ _ _)

lemma after_id_right {U V : Obj k d} (a : Mor U V) : after a (ident U) = a := Subtype.ext a.2.2.2
lemma after_id_left {U V : Obj k d} (a : Mor U V) : after (ident V) a = a := Subtype.ext a.2.2.1

lemma split (F : Strict k d) {ι : Type} [Fintype ι] {U : Obj k d} (a : ι → Mor (E k d) U)
    (b : ι → Mor U (E k d)) (h : ∑ i, after (a i) (b i) = ident U) (x : F.val U) :
    ∑ i, F.act (a i) (F.act (b i) x) = x := by
  conv_rhs => rw [← F.unit U x, ← h]
  simp only [map_sum, LinearMap.sum_apply, F.comp]

end OMA_H_S

open OMA.S_mo_279270 OMA_H_S
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_279270.main := by
  intro k _ d F G
  classical
  refine ⟨fun H => ?_, ?_⟩
  · choose ι fi a b h using fun U : Obj k d => decomp U
    let B : Mor (E k d) (H.val (E k d)) → F.val (E k d) → G.val (E k d) → Value F G H :=
      fun g x y => mk F G H x (G.act g y)
    have B1 : ∀ g (r : Mor (E k d) (E k d)) x y, B g (F.act r x) y = B (after (H.act r) g) x y := by
      intro g r x y
      simp only [B]
      rw [rel, G.comp]
    have B2 : ∀ g (s : Mor (E k d) (E k d)) x y, B g x (G.act s y) = B (after g s) x y := by
      intro g s x y
      simp only [B]
      rw [G.comp]
    have Bs : ∀ {κ : Type} [Fintype κ] (g : κ → Mor (E k d) (H.val (E k d))) x y,
        B (∑ i, g i) x y = ∑ i, B (g i) x y := by
      intro κ _ g x y
      simp only [B, mk, map_sum, LinearMap.sum_apply, TensorProduct.tmul_sum]
    have Bx : ∀ {κ : Type} [Fintype κ] g (x : κ → F.val (E k d)) y,
        B g (∑ i, x i) y = ∑ i, B g (x i) y := by
      intro κ _ g x y
      simp only [B, mk, map_sum, TensorProduct.sum_tmul]
    have By : ∀ {κ : Type} [Fintype κ] g x (y : κ → G.val (E k d)),
        B g x (∑ i, y i) = ∑ i, B g x (y i) := by
      intro κ _ g x y
      simp only [B, mk, map_sum, TensorProduct.tmul_sum]
    let t : Cone F G H (Value F G H) := fun U V =>
      letI := fi U
      letI := fi V
      ∑ i, ∑ j,
        { toFun := fun f =>
            (((TensorProduct.mk k (F.val (E k d)) (G.val (H.val (E k d)))).compr₂
              (relations F G H).mkQ).compl₁₂ (F.act (b U i))
              ((G.act (after (after (H.act (a U i)) f) (a V j))).comp (G.act (b V j))))
          map_add' := by
            intro f g
            have e : after (after (H.act (a U i)) (f + g)) (a V j) =
                after (after (H.act (a U i)) f) (a V j) + after (after (H.act (a U i)) g) (a V j) := by
              apply Subtype.ext
              change (H.act (a U i)).1 * (f.1 + g.1) * (a V j).1 =
                (H.act (a U i)).1 * f.1 * (a V j).1 + (H.act (a U i)).1 * g.1 * (a V j).1
              rw [Matrix.mul_add, Matrix.add_mul]
            refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
            simp only [e, map_add, LinearMap.add_apply, LinearMap.compl₁₂_apply,
              LinearMap.comp_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
              TensorProduct.tmul_add]
          map_smul' := by
            intro c f
            have e : after (after (H.act (a U i)) (c • f)) (a V j) =
                c • after (after (H.act (a U i)) f) (a V j) := by
              apply Subtype.ext
              change (H.act (a U i)).1 * (c • f.1) * (a V j).1 =
                c • ((H.act (a U i)).1 * f.1 * (a V j).1)
              rw [Matrix.mul_smul, Matrix.smul_mul]
            refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
            simp only [e, map_smul, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
              LinearMap.comp_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
              TensorProduct.tmul_smul, RingHom.id_apply] }
    have tdef : ∀ U V f x y, letI := fi U; letI := fi V
        t U V f x y = ∑ i, ∑ j, B (after (after (H.act (a U i)) f) (a V j))
          (F.act (b U i) x) (G.act (b V j) y) := by
      intro U V f x y
      simp only [t, LinearMap.sum_apply]
      rfl
    have nat : Natural F G H t := by
      constructor
      · intro U U' V r f x y
        letI := fi U
        letI := fi U'
        letI := fi V
        rw [tdef, tdef]
        have e1 : ∀ i', F.act (b U' i') (F.act r x) =
            ∑ i, F.act (after (after (b U' i') r) (a U i)) (F.act (b U i) x) := by
          intro i'
          conv_lhs => rw [← split F (a U) (b U) (h U) x]
          simp only [map_sum, F.comp]
        simp only [e1, Bx, B1]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← Bs]
        congr 1
        have e2 : ∀ i', after (H.act (after (after (b U' i') r) (a U i)))
              (after (after (H.act (a U' i')) f) (a V j)) =
            after (after (H.act (after (a U' i') (after (after (b U' i') r) (a U i)))) f) (a V j) := by
          intro i'
          rw [H.comp (a U' i')]
          simp only [after_assoc]
        have e3 : ∑ i', after (a U' i') (after (after (b U' i') r) (a U i)) = after r (a U i) := by
          have : ∀ i', after (a U' i') (after (after (b U' i') r) (a U i)) =
              after (after (a U' i') (b U' i')) (after r (a U i)) := by
            intro i'; simp only [after_assoc]
          simp only [this]
          rw [← after_sum_left, h U', after_id_left]
        simp only [e2]
        have e4 : ∀ (g : ι U' → Mor (E k d) U'),
            ∑ i', after (after (H.act (g i')) f) (a V j) =
              after (after (H.act (∑ i', g i')) f) (a V j) := by
          intro g
          rw [map_sum, after_sum_left, after_sum_left]
        rw [e4, e3, H.comp]
        simp only [after_assoc]
      · intro U V V' r f x y
        letI := fi U
        letI := fi V
        letI := fi V'
        rw [tdef, tdef]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e1 : ∀ j', G.act (b V' j') (G.act r y) =
            ∑ j, G.act (after (after (b V' j') r) (a V j)) (G.act (b V j) y) := by
          intro j'
          conv_lhs => rw [← split G (a V) (b V) (h V) y]
          simp only [map_sum, G.comp]
        simp only [e1, By, B2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Bs]
        congr 1
        have e2 : ∀ j', after (after (after (H.act (a U i)) f) (a V' j'))
              (after (after (b V' j') r) (a V j)) =
            after (after (H.act (a U i)) f) (after (after (a V' j') (b V' j')) (after r (a V j))) := by
          intro j'; simp only [after_assoc]
        simp only [e2]
        rw [← after_sum_right, ← after_sum_left, h V', after_id_left]
        simp only [after_assoc]
    have norm : ∀ x y, t (E k d) (H.val (E k d)) (ident _) x y =
        (relations F G H).mkQ (x ⊗ₜ[k] y) := by
      intro x y
      letI := fi (E k d)
      letI := fi (H.val (E k d))
      rw [tdef]
      have e1 : ∀ i, ∑ j, B (after (after (H.act (a (E k d) i)) (ident _)) (a (H.val (E k d)) j))
            (F.act (b (E k d) i) x) (G.act (b (H.val (E k d)) j) y) =
          mk F G H (F.act (a (E k d) i) (F.act (b (E k d) i) x)) y := by
        intro i
        rw [rel]
        simp only [B, after_id_right]
        conv_rhs => rw [← split G (a (H.val (E k d))) (b (H.val (E k d))) (h _) y]
        simp only [mk, map_sum, TensorProduct.tmul_sum, G.comp]
      simp only [e1]
      simp only [mk]
      rw [← map_sum, ← TensorProduct.sum_tmul, split F _ _ (h (E k d)) x]
    refine ⟨t, nat, norm, ?_⟩
    intro Y _ _ u hu
    obtain ⟨u1, u2⟩ := hu
    let l0 := TensorProduct.lift (u (E k d) (H.val (E k d)) (ident _))
    have hl : relations F G H ≤ LinearMap.ker l0 := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, _, x, y, rfl⟩
      change l0 _ = 0
      simp only [l0, map_sub, TensorProduct.lift.tmul]
      rw [u1, u2, after_id_right, after_id_left, sub_self]
    let l := (relations F G H).liftQ l0 hl
    have lB : ∀ g x y, l (B g x y) = u (E k d) (E k d) g x y := by
      intro g x y
      change u (E k d) (H.val (E k d)) (ident _) x (G.act g y) = _
      rw [u2, after_id_left]
    have lt : ∀ U V f x y, l (t U V f x y) = u U V f x y := by
      intro U V f x y
      letI := fi U
      letI := fi V
      rw [tdef]
      simp only [map_sum, lB]
      have e1 : ∀ i, ∑ j, u (E k d) (E k d) (after (after (H.act (a U i)) f) (a V j))
            (F.act (b U i) x) (G.act (b V j) y) = u U V f (F.act (a U i) (F.act (b U i) x)) y := by
        intro i
        rw [u1]
        conv_rhs => rw [← split G (a V) (b V) (h V) y]
        simp only [map_sum, u2]
      simp only [e1]
      conv_rhs => rw [← split F (a U) (b U) (h U) x]
      simp only [map_sum, LinearMap.sum_apply]
    refine ⟨l, lt, fun l' hl' => ?_⟩
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro x y
    have e1 := hl' _ _ (ident _) x y
    have e2 := lt _ _ (ident _) x y
    rw [norm] at e1 e2
    exact e1.trans e2.symm
  · have pres : ∀ (H J : Contra k d) (s : changes H J),
        relations F G H ≤ (relations F G J).comap
          (TensorProduct.map LinearMap.id (G.act (s.1 (E k d)))) := by
      intro H J s
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, hr, x, y, rfl⟩
      change TensorProduct.map LinearMap.id (G.act (s.1 (E k d))) _ ∈ relations F G J
      rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.id_apply, ← G.comp, s.2 _ _ r, G.comp]
      exact Submodule.subset_span ⟨r, hr, x, _, rfl⟩
    let T0 : ∀ H J, changes H J → (Value F G H →ₗ[k] Value F G J) := fun H J s =>
      Submodule.mapQ _ _ _ (pres H J s)
    have T0m : ∀ H J s x y, T0 H J s ((relations F G H).mkQ (x ⊗ₜ[k] y)) =
        (relations F G J).mkQ (x ⊗ₜ[k] G.act (s.val (E k d)) y) := fun H J s x y => rfl
    have ext : ∀ (H J : Contra k d) (f g : Value F G H →ₗ[k] Value F G J),
        (∀ x y, f ((relations F G H).mkQ (x ⊗ₜ[k] y)) = g ((relations F G H).mkQ (x ⊗ₜ[k] y))) →
        f = g := by
      intro H J f g h
      apply Submodule.linearMap_qext
      apply TensorProduct.ext'
      exact h
    let T : ∀ H J, changes H J →ₗ[k] (Value F G H →ₗ[k] Value F G J) := fun H J =>
      { toFun := T0 H J
        map_add' := fun s s' => ext _ _ _ _ fun x y => by
          rw [LinearMap.add_apply, T0m, T0m, T0m]
          change (relations F G J).mkQ (x ⊗ₜ[k] G.act (s.val (E k d) + s'.val (E k d)) y) = _
          rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add, map_add]
        map_smul' := fun c s => ext _ _ _ _ fun x y => by
          rw [RingHom.id_apply, LinearMap.smul_apply, T0m, T0m]
          change (relations F G J).mkQ (x ⊗ₜ[k] G.act (c • s.val (E k d)) y) = _
          rw [map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul, map_smul] }
    refine ⟨T, fun H J s x y => rfl, ?_, ?_⟩
    · intro H s hs
      refine ext _ _ _ _ fun x y => ?_
      change T0 H H s _ = _
      rw [T0m, hs, G.unit]
      rfl
    · intro H J K s t u hu
      refine ext _ _ _ _ fun x y => ?_
      rw [LinearMap.comp_apply]
      change T0 H K u ((relations F G H).mkQ (x ⊗ₜ[k] y)) =
        T0 J K t (T0 H J s ((relations F G H).mkQ (x ⊗ₜ[k] y)))
      rw [T0m, T0m, T0m, hu, G.comp]
