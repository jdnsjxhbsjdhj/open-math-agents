import OMAStatements.S_mo_433064
import Mathlib

namespace OMA_Helpers
open Matrix Module OMA.S_mo_433064

section lin
variable {K : Type} [Field K]

lemma sub_le {E E' : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup E'] [Module K E'] [FiniteDimensional K E']
    (Z B : Submodule K E) (Z' B' : Submodule K E') (hB : B ≤ Z) (hB' : B' ≤ Z')
    (f : E →ₗ[K] E') (h1 : ∀ z ∈ Z, f z ∈ Z') (h2 : ∀ z ∈ B, f z ∈ B')
    (h3 : ∀ z ∈ Z, f z ∈ B' → z ∈ B) :
    finrank K Z + finrank K B' ≤ finrank K Z' + finrank K B := by
  have e1 := Submodule.finrank_quotient_add_finrank (B.submoduleOf Z)
  have e2 := Submodule.finrank_quotient_add_finrank (B'.submoduleOf Z')
  rw [(Submodule.submoduleOfEquivOfLe hB).finrank_eq] at e1
  rw [(Submodule.submoduleOfEquivOfLe hB').finrank_eq] at e2
  have hm : B.submoduleOf Z ≤ (B'.submoduleOf Z').comap (f.restrict h1) := by
    intro z hz
    exact h2 _ hz
  have := LinearMap.finrank_le_finrank_of_injective
    (f := Submodule.mapQ (B.submoduleOf Z) (B'.submoduleOf Z') (f.restrict h1) hm) (by
      rw [injective_iff_map_eq_zero]
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H z =>
        intro hz
        rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
        rw [Submodule.Quotient.mk_eq_zero]
        exact h3 z z.2 hz)
  omega

def V (K : Type) [Field K] {ι : Type} (c : ι → ZMod 2) (s : ZMod 2) : Submodule K (ι → K) where
  carrier := {v | ∀ i, c i ≠ s → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro r a ha i hi
    simp [ha i hi]

lemma finrank_V {ι : Type} [Fintype ι] (c : ι → ZMod 2) (s : ZMod 2) :
    finrank K (V K c s) = Fintype.card {i // c i = s} := by
  classical
  have e : V K c s ≃ₗ[K] ({i // c i = s} → K) :=
    { toFun := fun v i => v.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun i => if h : c i = s then w ⟨i, h⟩ else 0, by
        intro i hi; simp [hi]⟩
      left_inv := by
        intro v
        ext i
        by_cases h : c i = s
        · simp [h]
        · simp [h, v.2 i h]
      right_inv := by
        intro w
        ext i
        simp [i.2] }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card]

lemma rank_V {ι : Type} [Fintype ι] (c : ι → ZMod 2) (D : (ι → K) →ₗ[K] (ι → K)) (s : ZMod 2) :
    finrank K ((V K c s).map D) + finrank K (V K c s ⊓ LinearMap.ker D : Submodule K (ι → K))
      = Fintype.card {i // c i = s} := by
  rw [← finrank_V (K := K), ← LinearMap.finrank_range_add_finrank_ker (D.domRestrict (V K c s)),
    LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype,
    Submodule.finrank_map_subtype_eq]

lemma half {ι ι' : Type} [Fintype ι] [Fintype ι'] (c : ι → ZMod 2) (c' : ι' → ZMod 2)
    (D : (ι → K) →ₗ[K] (ι → K)) (D' : (ι' → K) →ₗ[K] (ι' → K))
    (F : (ι → K) →ₗ[K] (ι' → K)) (G : (ι' → K) →ₗ[K] (ι → K)) (H : (ι → K) →ₗ[K] (ι → K))
    (hD : ∀ s, ∀ v ∈ V K c s, D v ∈ V K c (s + 1))
    (hD' : ∀ s, ∀ v ∈ V K c' s, D' v ∈ V K c' (s + 1))
    (hF : ∀ s, ∀ v ∈ V K c s, F v ∈ V K c' s) (hG : ∀ s, ∀ v ∈ V K c' s, G v ∈ V K c s)
    (hH : ∀ s, ∀ v ∈ V K c s, H v ∈ V K c (s + 1))
    (DD : ∀ v, D (D v) = 0) (DD' : ∀ v, D' (D' v) = 0)
    (FD : ∀ v, F (D v) = D' (F v)) (GD : ∀ v, G (D' v) = D (G v))
    (GF : ∀ v, G (F v) - v = D (H v) + H (D v)) (s : ZMod 2) :
    finrank K (V K c s ⊓ LinearMap.ker D : Submodule K (ι → K)) +
      finrank K ((V K c' (s + 1)).map D') ≤
    finrank K (V K c' s ⊓ LinearMap.ker D' : Submodule K (ι' → K)) +
      finrank K ((V K c (s + 1)).map D) := by
  have ss : s + 1 + 1 = s := by revert s; decide
  apply sub_le _ _ _ _ _ _ F
  · rintro z ⟨h1, h2⟩
    refine ⟨hF _ _ h1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at h2 ⊢
    rw [← FD, h2, map_zero]
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨F v, hF _ _ hv, (FD v).symm⟩
  · rintro z ⟨h1, h2⟩ ⟨w, hw, hw2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at h2
    have := GF z
    rw [← hw2, GD, h2, map_zero, add_zero] at this
    refine ⟨G w - H z, Submodule.sub_mem _ (hG _ _ hw) (hH _ _ h1), ?_⟩
    rw [map_sub, ← this]; abel
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨by have := hD _ _ hv; rwa [ss] at this, DD v⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨by have := hD' _ _ hv; rwa [ss] at this, DD' v⟩

lemma mul_V {ι ι' : Type} [Fintype ι] (c : ι → ZMod 2) (c' : ι' → ZMod 2)
    (X : Matrix ι' ι K) (t : ZMod 2) (hX : ∀ i j, X i j ≠ 0 → c' i = c j + t) (s : ZMod 2) :
    ∀ v ∈ V K c s, X.mulVecLin v ∈ V K c' (s + t) := by
  intro v hv i hi
  rw [Matrix.mulVecLin_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : X i j = 0
  · simp [h]
  · have := hX i j h
    rw [hv j (by rintro rfl; exact hi this), mul_zero]

lemma euler {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (c : ι → ZMod 2) (c' : ι' → ZMod 2)
    (D : Matrix ι ι K) (D' : Matrix ι' ι' K) (F : Matrix ι' ι K) (G : Matrix ι ι' K)
    (H : Matrix ι ι K) (H' : Matrix ι' ι' K)
    (hD : ∀ i j, D i j ≠ 0 → c i = c j + 1) (hD' : ∀ i j, D' i j ≠ 0 → c' i = c' j + 1)
    (hF : ∀ i j, F i j ≠ 0 → c' i = c j + 0) (hG : ∀ i j, G i j ≠ 0 → c i = c' j + 0)
    (hH : ∀ i j, H i j ≠ 0 → c i = c j + 1) (hH' : ∀ i j, H' i j ≠ 0 → c' i = c' j + 1)
    (DD : D * D = 0) (DD' : D' * D' = 0) (FD : F * D = D' * F) (GD : G * D' = D * G)
    (GF : G * F - 1 = D * H + H * D) (FG : F * G - 1 = D' * H' + H' * D') :
    (Fintype.card {i // c i = 0} : ℤ) - Fintype.card {i // c i = 1} =
      Fintype.card {i // c' i = 0} - Fintype.card {i // c' i = 1} := by
  have A1 := half c c' D.mulVecLin D'.mulVecLin F.mulVecLin G.mulVecLin H.mulVecLin
    (mul_V _ _ _ _ hD) (mul_V _ _ _ _ hD')
    (by simpa using mul_V _ _ _ _ hF) (by simpa using mul_V _ _ _ _ hG) (mul_V _ _ _ _ hH)
    (by simp [DD]) (by simp [DD']) (by simp [FD]) (by simp [GD])
    (by intro v; have := congrArg (fun X => X *ᵥ v) GF
        simpa [Matrix.sub_mulVec, Matrix.add_mulVec] using this)
  have A2 := half c' c D'.mulVecLin D.mulVecLin G.mulVecLin F.mulVecLin H'.mulVecLin
    (mul_V _ _ _ _ hD') (mul_V _ _ _ _ hD)
    (by simpa using mul_V _ _ _ _ hG) (by simpa using mul_V _ _ _ _ hF) (mul_V _ _ _ _ hH')
    (by simp [DD']) (by simp [DD]) (by simp [GD]) (by simp [FD])
    (by intro v; have := congrArg (fun X => X *ᵥ v) FG
        simpa [Matrix.sub_mulVec, Matrix.add_mulVec] using this)
  have a0 := A1 0
  have a1 := A1 1
  have b0 := A2 0
  have b1 := A2 1
  rw [show (0 : ZMod 2) + 1 = 1 by decide] at a0 b0
  rw [show (1 : ZMod 2) + 1 = 0 by decide] at a1 b1
  have r0 := rank_V c D.mulVecLin 0
  have r1 := rank_V c D.mulVecLin 1
  have r0' := rank_V c' D'.mulVecLin 0
  have r1' := rank_V c' D'.mulVecLin 1
  omega

end lin

section dg
variable {A : Type} [Ring A]

lemma exists_field [Nontrivial A] (𝒜 : DGA A)
    (hc : ∀ a ∈ 𝒜.gr 0, ∀ b ∈ 𝒜.gr 0, a * b = b * a) :
    ∃ (K : Type) (_ : Field K) (π : A →+* K), ∀ n, n ≠ 0 → ∀ a ∈ 𝒜.gr n, π a = 0 := by
  letI := 𝒜.graded
  letI : CommRing (𝒜.gr 0) :=
    { (inferInstance : Ring (𝒜.gr 0)) with
      mul_comm := fun a b => Subtype.ext (hc a a.2 b b.2) }
  haveI : Nontrivial (𝒜.gr 0) :=
    ⟨0, 1, fun h => zero_ne_one (α := A) (congrArg Subtype.val h)⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝒜.gr 0)
  refine ⟨𝒜.gr 0 ⧸ m, Ideal.Quotient.field m,
    (Ideal.Quotient.mk m).comp (GradedRing.projZeroRingHom' 𝒜.gr), ?_⟩
  intro n hn a ha
  have : GradedRing.projZeroRingHom' 𝒜.gr a = 0 := by
    apply Subtype.ext
    exact DirectSum.decompose_of_mem_ne 𝒜.gr ha hn
  rw [RingHom.comp_apply, this, map_zero]

lemma piece_zero {𝒜 : DGA A} {K : Type} [Field K] {π : A →+* K}
    (hπ : ∀ n, n ≠ 0 → ∀ a ∈ 𝒜.gr n, π a = 0) {n : ℤ} {a : A} (ha : a ∈ 𝒜.piece n)
    (h : π a ≠ 0) : n = 0 := by
  unfold DGA.piece at ha
  split_ifs at ha with h0
  · by_contra hn
    exact h (hπ _ (by omega) a ha)
  · rw [AddSubgroup.mem_bot] at ha
    simp [ha] at h

lemma dm_zero {𝒜 : DGA A} {K : Type} [Field K] {π : A →+* K}
    (hπ : ∀ n, n ≠ 0 → ∀ a ∈ 𝒜.gr n, π a = 0) {I J : Type} (deg : I → ℤ) (X : Matrix I J A)
    (p : I → J → ℤ) (hX : ∀ i j, X i j ∈ 𝒜.piece (p i j)) : (𝒜.dm deg X).map π = 0 := by
  ext i j
  have : π (𝒜.d (X i j)) = 0 := by
    have h := hX i j
    unfold DGA.piece at h
    split_ifs at h with h0
    · exact hπ _ (Nat.succ_ne_zero _) _ (𝒜.d_mem _ _ h)
    · rw [AddSubgroup.mem_bot] at h
      simp [h]
  simp [DGA.dm, this]

def chi {𝒜 : DGA A} (M : SemiFree 𝒜) : ℤ := ∑ i, ((M.deg i).negOnePow : ℤ)

lemma chi_eq {𝒜 : DGA A} (M : SemiFree 𝒜) :
    chi M = (Fintype.card {i // (M.deg i : ZMod 2) = 0} : ℤ)
      - Fintype.card {i // (M.deg i : ZMod 2) = 1} := by
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Int.even_or_odd (M.deg i) with h | h
  · rw [Int.negOnePow_even _ h, (ZMod.intCast_eq_zero_iff_even).2 h]; simp
  · rw [Int.negOnePow_odd _ h, (ZMod.intCast_eq_one_iff_odd).2 h]; simp

lemma chi_he [Nontrivial A] {𝒜 : DGA A}
    (hc : ∀ a ∈ 𝒜.gr 0, ∀ b ∈ 𝒜.gr 0, a * b = b * a) {M N : SemiFree 𝒜}
    (h : HomotopyEquivalent M N) : chi M = chi N := by
  obtain ⟨K, _, π, hπ⟩ := exists_field 𝒜 hc
  obtain ⟨f, g, h, k, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨h1, h2⟩, ⟨k1, k2⟩⟩ := h
  have two : (-1 : ZMod 2) = 1 := by decide
  have key : ∀ {n a b t : ℤ} {x : A}, x ∈ 𝒜.piece n → n = b + t - a → π x ≠ 0 →
      (a : ZMod 2) = b + (t : ZMod 2) := by
    intro n a b t x hx hn h0
    have := piece_zero hπ hx h0
    rw [← Int.cast_add]; congr 1; omega
  rw [chi_eq, chi_eq]
  refine euler (K := K) _ _ (M.δ.map π) (N.δ.map π) (f.map π) (g.map π) (h.map π) (k.map π)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j h0
    simpa using key (t := 1) (M.δ_mem i j) (by ring) h0
  · intro i j h0
    simpa using key (t := 1) (N.δ_mem i j) (by ring) h0
  · intro i j h0
    simpa using key (t := 0) (f1 i j) (by ring) h0
  · intro i j h0
    simpa using key (t := 0) (g1 i j) (by ring) h0
  · intro i j h0
    simpa [two] using key (t := -1) (h1 i j) (by ring) h0
  · intro i j h0
    simpa [two] using key (t := -1) (k1 i j) (by ring) h0
  · have := congrArg (fun X => X.map π) M.mc
    simpa [Matrix.map_add, Matrix.map_mul, dm_zero hπ _ _ _ M.δ_mem] using this
  · have := congrArg (fun X => X.map π) N.mc
    simpa [Matrix.map_add, Matrix.map_mul, dm_zero hπ _ _ _ N.δ_mem] using this
  · have := congrArg (fun X => X.map π) f2
    simpa [Matrix.map_add, Matrix.map_mul, dm_zero hπ _ _ _ f1] using this
  · have := congrArg (fun X => X.map π) g2
    simpa [Matrix.map_add, Matrix.map_mul, dm_zero hπ _ _ _ g1] using this
  · have := congrArg (fun X => X.map π) h2
    simpa [Matrix.map_add, Matrix.map_sub, Matrix.map_mul, dm_zero hπ _ _ _ h1] using this
  · have := congrArg (fun X => X.map π) k2
    simpa [Matrix.map_add, Matrix.map_sub, Matrix.map_mul, dm_zero hπ _ _ _ k1] using this

lemma chi_ext {𝒜 : DGA A} {N M C : SemiFree 𝒜} (h : IsExtension N M C) :
    chi C = chi N + chi M := by
  obtain ⟨e, h1, h2, -⟩ := h
  unfold chi
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp [h1, h2]

lemma cls_he {𝒜 : DGA A} {M N : SemiFree 𝒜} (h : HomotopyEquivalent M N) : cls M = cls N := by
  unfold cls
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl ⟨M, N, h, rfl⟩)

lemma cls_ext {𝒜 : DGA A} {N M C : SemiFree 𝒜} (h : IsExtension N M C) :
    cls C = cls N + cls M := by
  unfold cls
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub,
    QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨N, M, C, h, rfl⟩)

lemma cls_empty {𝒜 : DGA A} (M : SemiFree 𝒜) [IsEmpty M.ι] : cls M = 0 := by
  have : IsExtension M M M := ⟨Equiv.equivOfIsEmpty _ _, fun i => isEmptyElim i,
    fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
    fun i => isEmptyElim i⟩
  simpa using cls_ext this

lemma one_mem (𝒜 : DGA A) : (1 : A) ∈ 𝒜.gr 0 := by
  letI := 𝒜.graded
  exact SetLike.GradedOne.one_mem

lemma d_one (𝒜 : DGA A) : 𝒜.d 1 = 0 := by
  simpa using 𝒜.leibniz 0 1 (one_mem 𝒜) 1

def cell (𝒜 : DGA A) (n : ℤ) : SemiFree 𝒜 where
  ι := Unit
  fin := inferInstance
  dec := inferInstance
  deg _ := n
  δ := 0
  δ_mem _ _ := AddSubgroup.zero_mem _
  tri := ⟨fun _ => 0, fun _ _ h => absurd rfl h⟩
  mc := by ext i j; simp [DGA.dm]

def cone (𝒜 : DGA A) (n : ℤ) : SemiFree 𝒜 where
  ι := Unit ⊕ Unit
  fin := inferInstance
  dec := inferInstance
  deg := Sum.elim (fun _ => n + 1) (fun _ => n)
  δ := Matrix.fromBlocks 0 1 0 0
  δ_mem := by
    rintro (i | i) (j | j)
    · exact AddSubgroup.zero_mem _
    · simpa [DGA.piece] using one_mem 𝒜
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.zero_mem _
  tri := ⟨Sum.elim (fun _ => 0) (fun _ => 1), by rintro (i | i) (j | j) h <;> simp_all⟩
  mc := by
    rw [Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [DGA.dm, d_one]

def emp (𝒜 : DGA A) : SemiFree 𝒜 where
  ι := Empty
  fin := inferInstance
  dec := inferInstance
  deg := Empty.elim
  δ := 0
  δ_mem _ _ := AddSubgroup.zero_mem _
  tri := ⟨fun _ => 0, fun _ _ h => absurd rfl h⟩
  mc := by ext i; exact i.elim

lemma cone_he (𝒜 : DGA A) (n : ℤ) : HomotopyEquivalent (cone 𝒜 n) (emp 𝒜) := by
  have E : (0 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A) - 1 =
      Matrix.fromBlocks 0 1 0 0 * Matrix.fromBlocks 0 0 (-1) 0 +
        Matrix.fromBlocks 0 0 (-1) 0 * Matrix.fromBlocks 0 1 0 0 +
        𝒜.dm (Sum.elim (fun _ => n + 1) (fun _ => n)) (Matrix.fromBlocks 0 0 (-1) 0) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [DGA.dm, d_one, Matrix.one_apply]
  have P : ∀ (g : Matrix (Unit ⊕ Unit) Empty A) (f : Matrix Empty (Unit ⊕ Unit) A),
      g * f = 0 := by
    intro g f
    ext i j
    simp [Matrix.mul_apply]
  refine ⟨fun i _ => i.elim, fun _ i => i.elim, Matrix.fromBlocks 0 0 (-1) 0, 0,
    ⟨fun i => i.elim, by ext i; exact i.elim⟩, ⟨fun _ i => i.elim, by ext _ i; exact i.elim⟩,
    ⟨?_, ?_⟩, ⟨fun i => i.elim, by ext i; exact i.elim⟩⟩
  · rintro (i | i) (j | j)
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.zero_mem _
    · simpa [DGA.piece, cone] using one_mem 𝒜
    · exact AddSubgroup.zero_mem _
  · exact (congrArg (fun X : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) A => X - 1) (P _ _)).trans E

lemma cls_cone (𝒜 : DGA A) (n : ℤ) : cls (cone 𝒜 n) = 0 := by
  rw [cls_he (cone_he 𝒜 n)]
  haveI : IsEmpty (emp 𝒜).ι := inferInstanceAs (IsEmpty Empty)
  exact cls_empty _

lemma cls_cell_succ (𝒜 : DGA A) (n : ℤ) : cls (cell 𝒜 (n + 1)) = - cls (cell 𝒜 n) := by
  have : IsExtension (cell 𝒜 (n + 1)) (cell 𝒜 n) (cone 𝒜 n) :=
    ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := cls_ext this
  rw [cls_cone] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma cls_cell (𝒜 : DGA A) (n : ℤ) :
    cls (cell 𝒜 n) = (n.negOnePow : ℤ) • cls (unitModule 𝒜) := by
  induction n using Int.induction_on with
  | zero => simp; rfl
  | succ i ih => rw [cls_cell_succ, ih, Int.negOnePow_succ]; simp
  | pred i ih =>
    have h := cls_cell_succ 𝒜 (-(i : ℤ) - 1)
    have h' := Int.negOnePow_succ (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h h'
    rw [ih, h'] at h
    simpa using h.symm

def rest {𝒜 : DGA A} (C : SemiFree 𝒜) (p : C.ι) (hp : ∀ j, C.δ p j = 0) : SemiFree 𝒜 where
  ι := {i // i ≠ p}
  fin := inferInstance
  dec := inferInstance
  deg i := C.deg i
  δ i j := C.δ i j
  δ_mem i j := C.δ_mem i j
  tri := by
    obtain ⟨h, hh⟩ := C.tri
    exact ⟨fun i => h i, fun i j => hh i j⟩
  mc := by
    ext i j
    have := congrFun (congrFun C.mc i) j
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ p, hp, mul_zero,
      zero_add] at this
    exact this

lemma cls_eq {𝒜 : DGA A} (n : ℕ) : ∀ (C : SemiFree 𝒜), Fintype.card C.ι = n →
    ∃ m : ℤ, cls C = m • cls (unitModule 𝒜) := by
  induction n with
  | zero =>
    intro C hC
    haveI := Fintype.card_eq_zero_iff.1 hC
    exact ⟨0, by rw [cls_empty, zero_smul]⟩
  | succ n ih =>
    intro C hC
    haveI : Nonempty C.ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨h, hh⟩ := C.tri
    obtain ⟨p, hp⟩ := Finite.exists_max h
    have hp0 : ∀ j, C.δ p j = 0 := by
      intro j
      by_contra h0
      exact absurd (hh _ _ h0) (not_lt.2 (hp j))
    obtain ⟨m, hm⟩ := ih (rest C p hp0) (by
      have : Fintype.card {i // i ≠ p} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      exact this)
    have hb : Function.Bijective
        (Sum.elim (fun i : {i // i ≠ p} => (i : C.ι)) (fun _ : Unit => p)) := by
      constructor
      · rintro (⟨i, hi⟩ | i) (⟨j, hj⟩ | j) hij
        · simpa using hij
        · exact absurd hij hi
        · exact absurd hij.symm hj
        · rfl
      · intro i
        by_cases hi : i = p
        · exact ⟨.inr (), hi.symm⟩
        · exact ⟨.inl ⟨i, hi⟩, rfl⟩
    have : IsExtension (rest C p hp0) (cell 𝒜 (C.deg p)) C :=
      ⟨Equiv.ofBijective _ hb, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
        fun _ _ => hp0 p, fun _ j => hp0 _⟩
    exact ⟨m + ((C.deg p).negOnePow : ℤ), by rw [cls_ext this, hm, cls_cell, add_smul]⟩

lemma gen {𝒜 : DGA A} (x : K0 𝒜) : ∃ m : ℤ, x = m • cls (unitModule 𝒜) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    induction y using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by rw [zero_smul]; rfl⟩
    | of M => exact cls_eq _ M rfl
    | neg M h =>
      obtain ⟨m, hm⟩ := h
      exact ⟨-m, by rw [neg_smul, ← hm]; rfl⟩
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, by rw [add_smul, ← hm, ← hn]; rfl⟩

lemma part1 [Nontrivial A] (𝒜 : DGA A)
    (hc : ∀ a ∈ 𝒜.gr 0, ∀ b ∈ 𝒜.gr 0, a * b = b * a) :
    ∃ φ : K0 𝒜 ≃+ ℤ, φ (cls (unitModule 𝒜)) = 1 := by
  have hle : AddSubgroup.closure (relations 𝒜) ≤ (FreeAbelianGroup.lift (chi (𝒜 := 𝒜))).ker := by
    rw [AddSubgroup.closure_le]
    rintro x (⟨M, N, h, rfl⟩ | ⟨N, M, C, h, rfl⟩)
    · simp [AddMonoidHom.mem_ker, chi_he hc h]
    · simp [AddMonoidHom.mem_ker, chi_ext h]
  let φ : K0 𝒜 →+ ℤ := QuotientAddGroup.lift _ _ hle
  have h1 : φ (cls (unitModule 𝒜)) = 1 := by
    change FreeAbelianGroup.lift (chi (𝒜 := 𝒜)) (FreeAbelianGroup.of _) = 1
    rw [FreeAbelianGroup.lift_apply_of]
    change ∑ i : Unit, _ = _
    simp [unitModule]
  refine ⟨AddEquiv.ofBijective φ ⟨?_, ?_⟩, h1⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨m, rfl⟩ := gen x
    rw [map_zsmul, h1] at hx
    simp at hx
    rw [hx, zero_smul]
  · intro m
    exact ⟨m • cls (unitModule 𝒜), by rw [map_zsmul, h1]; simp⟩

/-- the grading concentrated in degree zero -/
def tgr (A : Type) [Ring A] (n : ℕ) : AddSubgroup A := if n = 0 then ⊤ else ⊥

lemma tgr_ne {n : ℕ} (hn : n ≠ 0) {a : A} (ha : a ∈ tgr A n) : a = 0 := by
  simpa [tgr, hn] using ha

lemma tgr_zero (a : A) : a ∈ tgr A 0 := by simp [tgr]

def tdec (A : Type) [Ring A] : A →+ DirectSum ℕ fun i => tgr A i :=
  (DirectSum.of (fun i => tgr A i) 0).comp
    { toFun := fun a => ⟨a, tgr_zero a⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }

def tgraded (A : Type) [Ring A] : GradedRing (tgr A) where
  one_mem := tgr_zero 1
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; exact tgr_zero _
      · rw [tgr_ne hj hb, mul_zero]; exact AddSubgroup.zero_mem _
    · rw [tgr_ne hi ha, zero_mul]; exact AddSubgroup.zero_mem _
  decompose' := tdec A
  left_inv a := by simp [tdec]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hi : i = 0
      · subst hi; rfl
      · obtain rfl : y = 0 := Subtype.ext (tgr_ne hi y.2)
        rw [map_zero, ZeroMemClass.coe_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

def tdga (A : Type) [Ring A] : DGA A where
  gr := tgr A
  graded := tgraded A
  d := 0
  d_mem _ _ _ := AddSubgroup.zero_mem _
  d_d _ := rfl
  leibniz := by simp

def dbl (A : Type) [Ring A] : SemiFree (tdga A) where
  ι := Unit ⊕ Unit
  fin := inferInstance
  dec := inferInstance
  deg _ := 0
  δ := 0
  δ_mem _ _ := AddSubgroup.zero_mem _
  tri := ⟨fun _ => 0, fun _ _ h => absurd rfl h⟩
  mc := by ext i j; simp [DGA.dm]

lemma dbl_he (x y z w : A) (h1 : x * y + z * w = 1) (h2 : y * x = 1) (h3 : w * z = 1)
    (h4 : y * z = 0) (h5 : w * x = 0) :
    HomotopyEquivalent (unitModule (tdga A)) (dbl A) := by
  have hm : ∀ a : A, a ∈ (tdga A).piece (0 - 0) := fun a => tgr_zero a
  have hd : ∀ {I J : Type} (deg : I → ℤ) (X : Matrix I J A), (tdga A).dm deg X = 0 := by
    intro I J deg X
    ext i j
    simp [DGA.dm, tdga]
  let f : Matrix (Unit ⊕ Unit) Unit A := fun i _ => Sum.elim (fun _ => y) (fun _ => w) i
  let g : Matrix Unit (Unit ⊕ Unit) A := fun _ i => Sum.elim (fun _ => x) (fun _ => z) i
  have gf : g * f = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [f, g, h1]
  have fg : f * g = 1 := by
    ext (i | i) (j | j) <;> rw [Matrix.mul_apply] <;>
      simp [f, g, h2, h3, h4, h5, Matrix.one_apply]
  have z1 : ∀ {I J : Type} [Fintype I] [Fintype J] (deg : I → ℤ) (X : Matrix I J A),
      X * (0 : Matrix J J A) = (0 : Matrix I I A) * X + (tdga A).dm deg X := by
    intro I J _ _ deg X
    rw [hd, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have z2 : ∀ {I : Type} [Fintype I] [DecidableEq I] (deg : I → ℤ) (X : Matrix I I A), X = 1 →
      X - 1 = (0 : Matrix I I A) * 0 + 0 * 0 + (tdga A).dm deg 0 := by
    intro I _ _ deg X hX
    rw [hd, hX]; simp
  exact ⟨f, g, 0, 0, ⟨fun _ _ => hm _, z1 (I := Unit ⊕ Unit) (J := Unit) _ f⟩,
    ⟨fun _ _ => hm _, z1 (I := Unit) (J := Unit ⊕ Unit) _ g⟩,
    ⟨fun _ _ => AddSubgroup.zero_mem _, z2 (I := Unit) _ _ gf⟩,
    ⟨fun _ _ => AddSubgroup.zero_mem _, z2 (I := Unit ⊕ Unit) _ _ fg⟩⟩

lemma part2 (x y z w : A) (h1 : x * y + z * w = 1) (h2 : y * x = 1) (h3 : w * z = 1)
    (h4 : y * z = 0) (h5 : w * x = 0) : Subsingleton (K0 (tdga A)) := by
  have e2 : IsExtension (unitModule (tdga A)) (unitModule (tdga A)) (dbl A) :=
    ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h0 : cls (unitModule (tdga A)) = 0 := by
    have := (cls_he (dbl_he x y z w h1 h2 h3 h4 h5)).trans (cls_ext e2)
    simpa using this
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨m, rfl⟩ := gen x
  rw [h0, smul_zero]

lemma part2' : ∃ (A : Type) (_ : Ring A) (𝒜 : DGA A), Nontrivial A ∧ Subsingleton (K0 𝒜) := by
  let y : Module.End ℤ (ℕ → ℤ) := LinearMap.funLeft ℤ ℤ (fun n => 2 * n)
  let w : Module.End ℤ (ℕ → ℤ) := LinearMap.funLeft ℤ ℤ (fun n => 2 * n + 1)
  let x : Module.End ℤ (ℕ → ℤ) :=
    { toFun := fun v n => if n % 2 = 0 then v (n / 2) else 0
      map_add' := by intro a b; ext n; by_cases h : n % 2 = 0 <;> simp [h]
      map_smul' := by intro a b; ext n; by_cases h : n % 2 = 0 <;> simp [h] }
  let z : Module.End ℤ (ℕ → ℤ) :=
    { toFun := fun v n => if n % 2 = 0 then 0 else v (n / 2)
      map_add' := by intro a b; ext n; by_cases h : n % 2 = 0 <;> simp [h]
      map_smul' := by intro a b; ext n; by_cases h : n % 2 = 0 <;> simp [h] }
  refine ⟨Module.End ℤ (ℕ → ℤ), inferInstance, tdga _, inferInstance, part2 x y z w ?_ ?_ ?_ ?_ ?_⟩
  · refine LinearMap.ext fun v => funext fun n => ?_
    change (if n % 2 = 0 then v (2 * (n / 2)) else 0) +
      (if n % 2 = 0 then 0 else v (2 * (n / 2) + 1)) = v n
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_pos h, add_zero]; congr 1; omega
    · rw [if_neg h, if_neg h, zero_add]; congr 1; omega
  · refine LinearMap.ext fun v => funext fun n => ?_
    change (if (2 * n) % 2 = 0 then v (2 * n / 2) else 0) = v n
    rw [if_pos (by omega)]; congr 1; omega
  · refine LinearMap.ext fun v => funext fun n => ?_
    change (if (2 * n + 1) % 2 = 0 then 0 else v ((2 * n + 1) / 2)) = v n
    rw [if_neg (by omega)]; congr 1; omega
  · refine LinearMap.ext fun v => funext fun n => ?_
    change (if (2 * n) % 2 = 0 then 0 else v (2 * n / 2)) = 0
    rw [if_pos (by omega)]
  · refine LinearMap.ext fun v => funext fun n => ?_
    change (if (2 * n + 1) % 2 = 0 then v ((2 * n + 1) / 2) else 0) = 0
    rw [if_neg (by omega)]

end dg
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_433064.main := by
  exact ⟨fun A _ _ 𝒜 hc => OMA_Helpers.part1 𝒜 hc, OMA_Helpers.part2'⟩
