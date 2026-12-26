import OMAStatements.S_mo_171819

open CategoryTheory Polynomial OMA.S_mo_171819

namespace P171819

universe w' w v u

section ext
open Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w'} C]

lemma comp_mul (T G : C) (n m : ℕ) (a : Ext T G n) :
    a.comp (Ext.mk₀ (m • 𝟙 G)) (add_zero n) = m • a := by
  let φ : (G ⟶ G) →+ Ext T G n :=
    { toFun := fun f => a.comp (Ext.mk₀ f) (add_zero n)
      map_zero' := by simp
      map_add' := fun f g => by rw [Ext.mk₀_add, Ext.comp_add] }
  have h : φ (m • 𝟙 G) = m • φ (𝟙 G) := map_nsmul φ m _
  have h1 : φ (𝟙 G) = a := Ext.comp_mk₀_id a
  rw [h1] at h
  exact h

lemma kummer (T M G : C) (m : ℕ) (i : M ⟶ G) (h : i ≫ (m • 𝟙 G) = 0)
    (hS : (ShortComplex.mk i (m • 𝟙 G) h).ShortExact) :
    Subsingleton (Ext T M 2) ↔
        (∀ a : Ext T G 1, ∃ b, m • b = a) ∧ ∀ a : Ext T G 2, m • a = 0 → a = 0 := by
  constructor
  · intro hs
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ T hS a (rfl : 1 + 1 = 2)
        (Subsingleton.elim _ _)
      exact ⟨b, (comp_mul T G 1 m b).symm.trans hb⟩
    · obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₂ T hS a ((comp_mul T G 2 m a).trans ha)
      rw [← hb, Subsingleton.elim b 0, Ext.zero_comp]
  · rintro ⟨h1, h2⟩
    refine subsingleton_of_forall_eq 0 fun c => ?_
    have h3 : c.comp (Ext.mk₀ i) (add_zero 2) = 0 := by
      refine h2 _ ?_
      rw [← comp_mul, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h, Ext.mk₀_zero,
        Ext.comp_zero]
    obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ T hS c h3 (rfl : 1 + 1 = 2)
    obtain ⟨b, rfl⟩ := h1 a
    rw [← ha, ← comp_mul]
    exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).trans
      ((congrArg (fun z => b.comp z (rfl : 1 + 1 = 2)) hS.comp_extClass).trans
        (Ext.comp_zero _ _ _ _ _))

lemma tower (T : C) (F : ℕ → C)
    (hF : ∀ n, 1 ≤ n → ∃ (f : F 1 ⟶ F (n + 1)) (g : F (n + 1) ⟶ F n) (h : f ≫ g = 0),
        (ShortComplex.mk f g h).ShortExact)
    (h3 : Subsingleton (Ext T (F 1) 3)) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (Ext T (F n) 2) ↔ Subsingleton (Ext T (F 1) 2) := by
  induction n, hn using Nat.le_induction with
  | base => exact Iff.rfl
  | succ n hn ih =>
    obtain ⟨f, g, h, hS⟩ := hF n hn
    constructor
    · intro hs
      refine ih.1 (subsingleton_of_forall_eq 0 fun c => ?_)
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ T hS c (rfl : 2 + 1 = 3)
        (Subsingleton.elim _ _)
      have hb0 : b = 0 := Subsingleton.elim _ _
      rw [← hb, hb0, Ext.zero_comp]
    · intro hs
      have hs' := ih.2 hs
      refine subsingleton_of_forall_eq 0 fun c => ?_
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₂ T hS c (Subsingleton.elim _ _)
      have hb0 : b = 0 := Subsingleton.elim _ _
      rw [← hb, hb0, Ext.zero_comp]

end ext

section norm

/-- Multiplication by a root of T^l - t on polynomials of degree less than l. -/
def comp {R : Type} [CommRing R] (l : ℕ) (t : R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = l then (if (i : ℕ) = 0 then t else 0)
    else if (i : ℕ) = j + 1 then 1 else 0

/-- The norm of c_0 + c_1 u + ..., where u^l = t. -/
def nf {R : Type} [CommRing R] (l : ℕ) (t : R) (c : Fin l → R) : R :=
  Matrix.det (∑ i, c i • comp l t ^ (i : ℕ))

lemma comp_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (l : ℕ) (t : R) :
    φ.mapMatrix (comp l t) = comp l (φ t) := by
  ext i j
  simp only [comp, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma nf_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (l : ℕ) (t : R)
    (c : Fin l → R) : φ (nf l t c) = nf l (φ t) (fun i => φ (c i)) := by
  rw [nf, RingHom.map_det, map_sum, nf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← comp_map, ← map_pow]
  ext a b
  simp

lemma nf_smul {R : Type} [CommRing R] (l : ℕ) (t : R) (r : R) (c : Fin l → R) :
    nf l t (fun i => r * c i) = r ^ l * nf l t c := by
  have : ∑ i, (r * c i) • comp l t ^ (i : ℕ) = r • ∑ i, c i • comp l t ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  rw [nf, this, Matrix.det_smul, Fintype.card_fin, nf]

variable {E : Type} [Field E]

/-- The basis 1, u, ..., u^(l-1). -/
lemma exists_basis (l : ℕ) (hl : l ≠ 0) (t : E) :
    ∃ b : Module.Basis (Fin l) E (AdjoinRoot (X ^ l - C t)),
      ∀ i, b i = AdjoinRoot.root (X ^ l - C t) ^ (i : ℕ) := by
  have hm : (X ^ l - C t).Monic := monic_X_pow_sub_C t hl
  have hd : (X ^ l - C t).natDegree = l := natDegree_X_pow_sub_C
  refine ⟨(AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

lemma norm_eq (l : ℕ) (hl : l ≠ 0) (t : E) (b : Module.Basis (Fin l) E (AdjoinRoot (X ^ l - C t)))
    (hb : ∀ i, b i = AdjoinRoot.root (X ^ l - C t) ^ (i : ℕ)) (c : Fin l → E) :
    Algebra.norm E (∑ i, c i • b i) = nf l t c := by
  have hroot : AdjoinRoot.root (X ^ l - C t) ^ l = t • 1 := by
    have h := AdjoinRoot.eval₂_root (X ^ l - C t)
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    rw [h, Algebra.smul_def, mul_one]; rfl
  have hc : Algebra.leftMulMatrix b (AdjoinRoot.root (X ^ l - C t)) = comp l t := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j, ← pow_succ', comp, Matrix.of_apply]
    by_cases hj : (j : ℕ) + 1 = l
    · have h0 : b ⟨0, Nat.pos_of_ne_zero hl⟩ = 1 := by rw [hb]; simp
      rw [if_pos hj, hj, hroot, ← h0, map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply]
      by_cases hi : (i : ℕ) = 0
      · rw [if_pos hi, if_pos (Fin.ext hi.symm), smul_eq_mul, mul_one]
      · rw [if_neg hi, if_neg (fun h => hi (congrArg Fin.val h).symm), smul_zero]
    · have h1 : (j : ℕ) + 1 < l := lt_of_le_of_ne j.2 hj
      have h2 : AdjoinRoot.root (X ^ l - C t) ^ ((j : ℕ) + 1) = b ⟨j + 1, h1⟩ := by rw [hb]
      rw [if_neg hj, h2, b.repr_self, Finsupp.single_apply]
      by_cases hi : (i : ℕ) = j + 1
      · rw [if_pos hi, if_pos (Fin.ext hi.symm)]
      · rw [if_neg hi, if_neg (fun h => hi (congrArg Fin.val h).symm)]
  rw [Algebra.norm_eq_matrix_det b, map_sum, nf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hb, map_pow, hc]

lemma nf_ne_zero (l : ℕ) (hl : l ≠ 0) (t : E) (hirr : Irreducible (X ^ l - C t)) (c : Fin l → E)
    (h : nf l t c = 0) : c = 0 := by
  have : Fact (Irreducible (X ^ l - C t)) := ⟨hirr⟩
  obtain ⟨b, hb⟩ := exists_basis l hl t
  have : Module.Finite E (AdjoinRoot (X ^ l - C t)) := Module.Finite.of_basis b
  rw [← norm_eq l hl t b hb, Algebra.norm_eq_zero_iff] at h
  funext i
  exact Fintype.linearIndependent_iff.1 b.linearIndependent c h i

/-- Descent on the power of the variable: the norm is never D^l times the variable. -/
lemma descent (l : ℕ) (hl : 2 ≤ l) (t : E) (hirr : Irreducible (X ^ l - C t)) (n : ℕ) :
    ∀ (D : E[X]) (p : Fin l → E[X]), D ≠ 0 → D.natDegree ≤ n → nf l (C t) p ≠ D ^ l * X := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D p hD hdeg h
    have h0 : nf l t (fun i => (p i).eval 0) = 0 := by
      have := congrArg (evalRingHom (0 : E)) h
      rw [nf_map] at this
      simpa using this
    have h1 := nf_ne_zero l (by omega) t hirr _ h0
    have h2 : ∀ i, ∃ q, p i = X * q := fun i => by
      have : (p i).eval 0 = 0 := congrFun h1 i
      exact X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero])
    choose q hq using h2
    have h3 : X ^ l * nf l (C t) q = D ^ l * X := by
      rw [← nf_smul, ← h]; congr 1; funext i; exact (hq i).symm
    have hX : (X : E[X]) ≠ 0 := X_ne_zero
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
    have h4 : D ^ (l' + 2) = X * (X ^ l' * nf (l' + 2) (C t) q) := by
      apply mul_right_cancel₀ hX
      rw [← h3]; ring
    obtain ⟨D', rfl⟩ : X ∣ D := prime_X.dvd_of_dvd_pow ⟨_, h4⟩
    have hD' : D' ≠ 0 := right_ne_zero_of_mul hD
    have h5 : nf (l' + 2) (C t) q = D' ^ (l' + 2) * X := by
      apply mul_left_cancel₀ (pow_ne_zero (l' + 2) hX)
      rw [h3]; ring
    have h6 : (X * D').natDegree = D'.natDegree + 1 := by
      rw [natDegree_mul hX hD', natDegree_X, add_comm]
    exact ih D'.natDegree (by omega) D' q hD' le_rfl h5

lemma not_norm (l : ℕ) (hl : 2 ≤ l) (t : E) (hirr : Irreducible (X ^ l - C t))
    (a : AdjoinRoot (X ^ l - C (RatFunc.C t))) : Algebra.norm (RatFunc E) a ≠ RatFunc.X := by
  intro h
  obtain ⟨b, hb⟩ := exists_basis l (by omega) (RatFunc.C t)
  rw [← b.sum_repr a, norm_eq l (by omega) _ b hb] at h
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors E[X])
    (fun i => b.repr a i)
  choose p hp using hD
  have hD0 : (D : E[X]) ≠ 0 := nonZeroDivisors.ne_zero D.2
  refine descent l hl t hirr _ D p hD0 le_rfl ?_
  apply IsFractionRing.injective E[X] (RatFunc E)
  rw [nf_map, map_mul, map_pow, RatFunc.algebraMap_X, ← h, ← nf_smul, RatFunc.algebraMap_C]
  congr 1
  funext i
  rw [hp i, Algebra.smul_def]

end norm

lemma irr (k : Type) [Field k] (l : ℕ) (hl : 2 ≤ l) :
    Irreducible (X ^ l - C (RatFunc.X : RatFunc k)) := by
  have hm : (X ^ l - C (X : k[X])).Monic := monic_X_pow_sub_C _ (by omega)
  have h1 : Irreducible (X ^ l - C (X : k[X])) := by
    have hd : (X ^ l - C (X : k[X])).natDegree = l := natDegree_X_pow_sub_C
    have hp : (Ideal.span {(X : k[X])}).IsPrime :=
      (Ideal.span_singleton_prime X_ne_zero).2 prime_X
    refine Polynomial.IsEisensteinAt.irreducible (𝓟 := Ideal.span {(X : k[X])}) ?_ hp
      hm.isPrimitive (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.leadingCoeff]
      exact fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · intro n hn
      rw [hd] at hn
      rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C, zero_sub]
      split_ifs
      · exact neg_mem (Ideal.mem_span_singleton_self _)
      · simp
    · rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C, if_pos rfl, zero_sub,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
      rintro ⟨q, hq⟩
      have := congrArg (fun f => coeff f 1) hq
      rw [pow_two, mul_assoc] at this
      simp [coeff_X_mul, coeff_X] at this
  have h2 := (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 h1
  simpa using h2

end P171819

open P171819 in
theorem OMA.solution : type_of% @OMA.S_mo_171819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ J _ _ M G m i h hS
    refine ⟨kummer _ M G m i h hS, ?_⟩
    intro C' _ J' _ _ G' res hres ⟨a, ha, hma⟩ hs
    refine ha (hres ?_)
    rw [map_zero]
    exact ((kummer _ M G m i h hS).1 hs).2 _ (by rw [← map_nsmul, hma, map_zero])
  · intro C _ J _ _ F hF h3 n hn
    exact tower _ F hF h3 n hn
  · intro k _ l hl
    exact not_norm l hl RatFunc.X (irr k l hl)
