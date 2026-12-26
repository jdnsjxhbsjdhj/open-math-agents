import OMAStatements.S_mo_468801

open OMA.S_mo_468801

open Matrix

/-- Rank and nullity: the cohomology dimension over a field. -/
theorem cohDim_add (F : Type) [Field F] {n₀ n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₀) F)
    (B : Matrix (Fin n₂) (Fin n₁) F) (hBA : B * A = 0) :
    cohDim F A B + A.rank + B.rank = n₁ := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hBA, Matrix.zero_mulVec]
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype)
  have h2 : Module.finrank F
      ↥((LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype) = A.rank :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h4 : Module.finrank F (Fin n₁ → F) = n₁ := Module.finrank_fin_fun F
  have h5 : Module.finrank F ↥(LinearMap.range B.mulVecLin) = B.rank := rfl
  unfold cohDim
  omega

/-- Columns that are independent modulo the maximal ideal span a direct summand. -/
theorem lift_core (R : Type) [CommRing R] [IsLocalRing R] {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (r : ℕ) (j : Fin r → Fin m)
    (hind : LinearIndependent (IsLocalRing.ResidueField R)
      (fun i => (M.map (IsLocalRing.residue R)).col (j i))) :
    ∃ (C : Matrix (Fin m) (Fin r) R) (L : Matrix (Fin r) (Fin n) R), L * (M * C) = 1 := by
  classical
  obtain ⟨C, hV⟩ : ∃ C : Matrix (Fin m) (Fin r) R, ∀ i2 i, (M * C) i2 i = M i2 (j i) :=
    ⟨Matrix.of fun a i => if a = j i then 1 else 0, by
      intro i2 i
      simp [Matrix.mul_apply]⟩
  have hcol : ((M * C).map (IsLocalRing.residue R)).col =
      fun i => (M.map (IsLocalRing.residue R)).col (j i) := by
    funext i i2
    show ((M * C).map (IsLocalRing.residue R)) i2 i = (M.map (IsLocalRing.residue R)) i2 (j i)
    rw [Matrix.map_apply, Matrix.map_apply, hV]
  have hinj : Function.Injective ((M * C).map (IsLocalRing.residue R)).mulVecLin := by
    rw [Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff, hcol]
    exact hind
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    ((M * C).map (IsLocalRing.residue R)).mulVecLin (LinearMap.ker_eq_bot.2 hinj)
  have hgL : ∀ y, (LinearMap.toMatrix' g) *ᵥ y = g y := by
    intro y
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hLb : LinearMap.toMatrix' g * (M * C).map (IsLocalRing.residue R) = 1 := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, hgL]
    exact LinearMap.congr_fun hg x
  have hsurj : ∀ i a, ∃ l : R, IsLocalRing.residue R l = LinearMap.toMatrix' g i a :=
    fun i a => IsLocalRing.residue_surjective _
  choose l hl using hsurj
  obtain ⟨L0, hL0⟩ : ∃ L0 : Matrix (Fin r) (Fin n) R,
      L0.map (IsLocalRing.residue R) = LinearMap.toMatrix' g :=
    ⟨Matrix.of l, by
      ext i a
      simp [hl]⟩
  have hN : (L0 * (M * C)).map (IsLocalRing.residue R) = 1 := by
    rw [Matrix.map_mul, hL0, hLb]
  have hdet : IsUnit (L0 * (M * C)).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have e : IsLocalRing.residue R (L0 * (M * C)).det =
        ((L0 * (M * C)).map (IsLocalRing.residue R)).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rw [e, hN, Matrix.det_one]
    exact one_ne_zero
  refine ⟨C, (L0 * (M * C))⁻¹ * L0, ?_⟩
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

theorem lift_left_inv (R : Type) [CommRing R] [IsLocalRing R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) :
    ∃ r : ℕ, r = (M.map (IsLocalRing.residue R)).rank ∧
      ∃ (C : Matrix (Fin m) (Fin r) R) (L : Matrix (Fin r) (Fin n) R), L * (M * C) = 1 := by
  obtain ⟨f, hf_mem, -, hf_ind⟩ := Submodule.exists_fun_fin_finrank_span_eq
    (IsLocalRing.ResidueField R) (Set.range (M.map (IsLocalRing.residue R)).col)
  choose j hj using hf_mem
  refine ⟨_, (Matrix.rank_eq_finrank_span_cols _).symm, ?_⟩
  apply lift_core R M _ j
  have e : (fun i => (M.map (IsLocalRing.residue R)).col (j i)) = f := funext hj
  rw [e]
  exact hf_ind

theorem map_left_inv {R K : Type} [CommRing R] [Field K] (f : R →+* K) {n m r : ℕ}
    (M : Matrix (Fin n) (Fin m) R) (C : Matrix (Fin m) (Fin r) R) (L : Matrix (Fin r) (Fin n) R)
    (hLV : L * (M * C) = 1) : L.map f * (M.map f * C.map f) = 1 := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, hLV, Matrix.map_one _ (map_zero f) (map_one f)]

theorem rank_ge_of_left_inv (K : Type) [Field K] {n m r : ℕ} (M : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin r) K) (L : Matrix (Fin r) (Fin n) K) (hLV : L * (M * C) = 1) :
    r ≤ (M * C).rank := by
  calc r = (1 : Matrix (Fin r) (Fin r) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ ≤ (M * C).rank := by
      rw [← hLV]
      exact Matrix.rank_mul_le_right _ _

/-- Semicontinuity of the rank between the closed point and the generic point. -/
theorem rank_semicont (R : Type) [CommRing R] [IsLocalRing R] [IsDomain R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R) :
    (M.map (IsLocalRing.residue R)).rank ≤ (M.map (algebraMap R (FractionRing R))).rank := by
  obtain ⟨r, hr, C, L, hLV⟩ := lift_left_inv R M
  rw [← hr]
  exact (rank_ge_of_left_inv _ _ _ _ (map_left_inv (algebraMap R (FractionRing R)) M C L hLV)).trans
    (Matrix.rank_mul_le_left _ _)

theorem field_regular (K : Type) [Field K] {n m r : ℕ} (M : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin r) K) (L : Matrix (Fin r) (Fin n) K) (hLV : L * (M * C) = 1)
    (hr : M.rank ≤ r) : M * (C * L) * M = M := by
  have hle : LinearMap.range (M * C).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrk : r ≤ (M * C).rank := rank_ge_of_left_inv K M C L hLV
  have heq : LinearMap.range (M * C).mulVecLin = LinearMap.range M.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hle (hr.trans hrk)
  have key : M * (C * L) * (M * C) = M * C := by
    rw [← Matrix.mul_assoc M C L, Matrix.mul_assoc (M * C) L (M * C), hLV, Matrix.mul_one]
  apply Matrix.mulVec_injective
  funext x
  have hx : M *ᵥ x ∈ LinearMap.range (M * C).mulVecLin := by
    rw [heq]
    exact ⟨x, rfl⟩
  obtain ⟨d, hd⟩ := hx
  rw [Matrix.mulVecLin_apply] at hd
  rw [← Matrix.mulVec_mulVec, ← hd, Matrix.mulVec_mulVec, key]

/-- Constant rank gives a generalized inverse over the local domain. -/
theorem regular_of_rank_eq (R : Type) [CommRing R] [IsLocalRing R] [IsDomain R] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) R)
    (h : (M.map (IsLocalRing.residue R)).rank = (M.map (algebraMap R (FractionRing R))).rank) :
    ∃ D : Matrix (Fin m) (Fin n) R, M * D * M = M := by
  obtain ⟨r, hr, C, L, hLV⟩ := lift_left_inv R M
  refine ⟨C * L, ?_⟩
  have h2 := field_regular (FractionRing R) (M.map (algebraMap R (FractionRing R)))
    (C.map (algebraMap R (FractionRing R))) (L.map (algebraMap R (FractionRing R)))
    (map_left_inv (algebraMap R (FractionRing R)) M C L hLV) (le_of_eq (by rw [← h, hr]))
  have h3 : (M * (C * L) * M).map (algebraMap R (FractionRing R)) =
      M.map (algebraMap R (FractionRing R)) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
    exact h2
  exact Matrix.map_injective (IsFractionRing.injective R (FractionRing R)) h3

/-- An idempotent matrix over a local ring splits as a product through a free module. -/
theorem idem_split (R : Type) [CommRing R] [IsLocalRing R] {n : ℕ} (E : Matrix (Fin n) (Fin n) R)
    (hE : E * E = E) :
    ∃ (h : ℕ) (S : Matrix (Fin n) (Fin h) R) (U : Matrix (Fin h) (Fin n) R),
      S * U = E ∧ U * S = 1 := by
  classical
  have hfix : ∀ y : LinearMap.range E.mulVecLin,
      E.mulVecLin.rangeRestrict (y : Fin n → R) = y := by
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    show E *ᵥ (E *ᵥ x) = E *ᵥ x
    rw [Matrix.mulVec_mulVec, hE]
  have hproj : Module.Projective R (LinearMap.range E.mulVecLin) :=
    Module.Projective.of_split (LinearMap.range E.mulVecLin).subtype E.mulVecLin.rangeRestrict
      (LinearMap.ext hfix)
  have hfree : Module.Free R (LinearMap.range E.mulVecLin) := Module.free_of_flat_of_isLocalRing
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank R (LinearMap.range E.mulVecLin))) R
      (LinearMap.range E.mulVecLin)) := ⟨Module.finBasis R (LinearMap.range E.mulVecLin)⟩
  refine ⟨Module.finrank R (LinearMap.range E.mulVecLin),
    LinearMap.toMatrix' ((LinearMap.range E.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap),
    LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ E.mulVecLin.rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have e : ((LinearMap.range E.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap) ∘ₗ
        (b.equivFun.toLinearMap ∘ₗ E.mulVecLin.rangeRestrict) = Matrix.toLin' E := by
      apply LinearMap.ext
      intro x
      show ((b.equivFun.symm (b.equivFun (E.mulVecLin.rangeRestrict x)) :
        LinearMap.range E.mulVecLin) : Fin n → R) = Matrix.toLin' E x
      rw [LinearEquiv.symm_apply_apply, Matrix.toLin'_apply]
      rfl
    rw [e, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp]
    have e : (b.equivFun.toLinearMap ∘ₗ E.mulVecLin.rangeRestrict) ∘ₗ
        ((LinearMap.range E.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap) =
        LinearMap.id := by
      apply LinearMap.ext
      intro z
      show b.equivFun (E.mulVecLin.rangeRestrict
        ((b.equivFun.symm z : LinearMap.range E.mulVecLin) : Fin n → R)) = z
      rw [hfix, LinearEquiv.apply_symm_apply]
    rw [e, LinearMap.toMatrix'_id]

theorem idem_calc {n : ℕ} {T : Type} [CommRing T] (P Q : Matrix (Fin n) (Fin n) T)
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hQP : Q * P = 0) :
    (1 - P) * (1 - Q) * ((1 - P) * (1 - Q)) = (1 - P) * (1 - Q) := by
  have h1 : (1 - Q) * (1 - P) = 1 - P - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQP, sub_zero]
  have e2 : (1 - P) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have e3 : Q * (1 - Q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self]
  have h2 : (1 - P) * (1 - P - Q) = (1 - P) * (1 - Q) := by
    rw [sub_right_comm, Matrix.mul_sub, e2, sub_zero]
  have h3 : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, e3, sub_zero]
  calc (1 - P) * (1 - Q) * ((1 - P) * (1 - Q))
      = (1 - P) * ((1 - Q) * (1 - P)) * (1 - Q) := by simp only [Matrix.mul_assoc]
    _ = (1 - P) * (1 - P - Q) * (1 - Q) := by rw [h1]
    _ = (1 - P) * ((1 - Q) * (1 - Q)) := by rw [h2, Matrix.mul_assoc]
    _ = (1 - P) * (1 - Q) := by rw [h3]

/-- The five identities give a basis of the cohomology over any commutative ring. -/
theorem basis_of_identities (T : Type) [CommRing T] {n₀ n₁ n₂ h : ℕ}
    (A : Matrix (Fin n₁) (Fin n₀) T) (B : Matrix (Fin n₂) (Fin n₁) T)
    (D : Matrix (Fin n₀) (Fin n₁) T) (G : Matrix (Fin n₁) (Fin n₂) T)
    (S : Matrix (Fin n₁) (Fin h) T) (U : Matrix (Fin h) (Fin n₁) T)
    (h1 : B * A = 0) (h2 : A * D * A = A) (h3 : B * G * B = B)
    (h4 : S * U = (1 - A * D) * (1 - G * B)) (h5 : U * S = 1) :
    B * S = 0 ∧ ∀ x : Fin n₁ → T, B *ᵥ x = 0 →
      ∃! z : Fin h → T, ∃ y : Fin n₀ → T, x = A *ᵥ y + S *ᵥ z := by
  have hB1 : B * (1 - A * D) = B := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.zero_mul, sub_zero]
  have hB2 : B * (1 - G * B) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h3, sub_self]
  have hA1 : (1 - G * B) * A = A := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_zero, sub_zero]
  have hA2 : (1 - A * D) * A = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, h2, sub_self]
  have hBS : B * S = 0 := by
    calc B * S = B * (S * (U * S)) := by rw [h5, Matrix.mul_one]
      _ = B * ((1 - A * D) * (1 - G * B) * S) := by rw [← Matrix.mul_assoc S U S, h4]
      _ = B * (1 - A * D) * (1 - G * B) * S := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hB1, hB2, Matrix.zero_mul]
  have hUA : U * A = 0 := by
    calc U * A = U * S * U * A := by rw [h5, Matrix.one_mul]
      _ = U * ((1 - A * D) * (1 - G * B)) * A := by rw [Matrix.mul_assoc U S U, h4]
      _ = U * ((1 - A * D) * ((1 - G * B) * A)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA1, hA2, Matrix.mul_zero]
  refine ⟨hBS, fun x hx => ?_⟩
  have e0 : (1 - G * B) *ᵥ x = x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
      sub_zero]
  have e1 : S *ᵥ (U *ᵥ x) = x - A *ᵥ (D *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, h4, ← Matrix.mulVec_mulVec, e0, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hdec : x = A *ᵥ (D *ᵥ x) + S *ᵥ (U *ᵥ x) := by
    rw [e1]
    abel
  refine ⟨U *ᵥ x, ⟨D *ᵥ x, hdec⟩, ?_⟩
  rintro z ⟨y, hz⟩
  have e2 : U *ᵥ x = U *ᵥ (A *ᵥ y) + U *ᵥ (S *ᵥ z) := by
    rw [← Matrix.mulVec_add, ← hz]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUA, h5, Matrix.zero_mulVec, Matrix.one_mulVec,
    zero_add] at e2
  exact e2.symm

/-- Over a field, a basis of the cohomology has as many elements as its dimension. -/
theorem cohDim_of_basis (F : Type) [Field F] {n₀ n₁ n₂ h : ℕ} (A : Matrix (Fin n₁) (Fin n₀) F)
    (B : Matrix (Fin n₂) (Fin n₁) F) (S : Matrix (Fin n₁) (Fin h) F) (hBS : B * S = 0)
    (hb : ∀ x : Fin n₁ → F, B *ᵥ x = 0 →
      ∃! z : Fin h → F, ∃ y : Fin n₀ → F, x = A *ᵥ y + S *ᵥ z) :
    cohDim F A B = h := by
  have hmem : ∀ z : Fin h → F, S.mulVecLin z ∈ LinearMap.ker B.mulVecLin := by
    intro z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hBS, Matrix.zero_mulVec]
  have hBSz : ∀ z : Fin h → F, B *ᵥ (S *ᵥ z) = 0 := by
    intro z
    rw [Matrix.mulVec_mulVec, hBS, Matrix.zero_mulVec]
  have hinj : Function.Injective
      ((Submodule.mkQ ((LinearMap.range A.mulVecLin).comap
        (LinearMap.ker B.mulVecLin).subtype)) ∘ₗ
        (S.mulVecLin.codRestrict (LinearMap.ker B.mulVecLin) hmem)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz2 : (S.mulVecLin.codRestrict (LinearMap.ker B.mulVecLin) hmem) z ∈
        (LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype :=
      (Submodule.Quotient.mk_eq_zero _).1 hz
    obtain ⟨y, hy⟩ : ∃ y, A.mulVecLin y = S *ᵥ z := hz2
    rw [Matrix.mulVecLin_apply] at hy
    obtain ⟨z0, -, huniq⟩ := hb (S *ᵥ z) (hBSz z)
    have e1 : z = z0 := huniq z ⟨0, by rw [Matrix.mulVec_zero, zero_add]⟩
    have e2 : (0 : Fin h → F) = z0 := huniq 0 ⟨y, by rw [Matrix.mulVec_zero, add_zero, hy]⟩
    rw [e1, ← e2]
  have hsurj : Function.Surjective
      ((Submodule.mkQ ((LinearMap.range A.mulVecLin).comap
        (LinearMap.ker B.mulVecLin).subtype)) ∘ₗ
        (S.mulVecLin.codRestrict (LinearMap.ker B.mulVecLin) hmem)) := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    have hx2 : B *ᵥ x = 0 := hx
    obtain ⟨z, ⟨y, hxyz⟩, -⟩ := hb x hx2
    refine ⟨z, ?_⟩
    show Submodule.Quotient.mk ((S.mulVecLin.codRestrict (LinearMap.ker B.mulVecLin) hmem) z) =
      Submodule.Quotient.mk (⟨x, hx⟩ : LinearMap.ker B.mulVecLin)
    rw [Submodule.Quotient.eq]
    show S *ᵥ z - x ∈ LinearMap.range A.mulVecLin
    refine ⟨-y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, hxyz]
    abel
  have e := (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_fin_fun] at e
  unfold cohDim
  exact e.symm

theorem universal_of_const (R : Type) [CommRing R] [IsLocalRing R] [IsDomain R] (n₀ n₁ n₂ : ℕ)
    (A : Matrix (Fin n₁) (Fin n₀) R) (B : Matrix (Fin n₂) (Fin n₁) R) (hBA : B * A = 0)
    (hcoh : cohDim (IsLocalRing.ResidueField R) (A.map (IsLocalRing.residue R))
          (B.map (IsLocalRing.residue R)) =
        cohDim (FractionRing R) (A.map (algebraMap R (FractionRing R)))
          (B.map (algebraMap R (FractionRing R)))) :
    ∃ (h : ℕ) (S : Matrix (Fin n₁) (Fin h) R), IsUniversalBasis A B S := by
  classical
  have hBAk : B.map (IsLocalRing.residue R) * A.map (IsLocalRing.residue R) = 0 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_zero _ (map_zero _)]
  have hBAK : B.map (algebraMap R (FractionRing R)) * A.map (algebraMap R (FractionRing R)) = 0 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_zero _ (map_zero _)]
  have e1 := cohDim_add _ _ _ hBAk
  have e2 := cohDim_add _ _ _ hBAK
  have s1 := rank_semicont R A
  have s2 := rank_semicont R B
  obtain ⟨D, hD⟩ := regular_of_rank_eq R A (by omega)
  obtain ⟨G, hG⟩ := regular_of_rank_eq R B (by omega)
  have hPP : A * D * (A * D) = A * D := by
    rw [← Matrix.mul_assoc, hD]
  have hQQ : G * B * (G * B) = G * B := by
    rw [Matrix.mul_assoc G B (G * B), ← Matrix.mul_assoc B G B, hG]
  have hQP : G * B * (A * D) = 0 := by
    rw [Matrix.mul_assoc G B (A * D), ← Matrix.mul_assoc B A D, hBA, Matrix.zero_mul,
      Matrix.mul_zero]
  obtain ⟨h, S, U, hSU, hUS⟩ := idem_split R _ (idem_calc (A * D) (G * B) hPP hQQ hQP)
  refine ⟨h, S, fun T _ f => ?_⟩
  apply basis_of_identities T (A.map f) (B.map f) (D.map f) (G.map f) (S.map f) (U.map f)
  · rw [← Matrix.map_mul, hBA, Matrix.map_zero _ (map_zero f)]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hD]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hG]
  · rw [← Matrix.map_mul, hSU, Matrix.map_mul, Matrix.map_sub _ (map_sub f),
      Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_mul,
      Matrix.map_mul]
  · rw [← Matrix.map_mul, hUS, Matrix.map_one _ (map_zero f) (map_one f)]

theorem OMA.solution : type_of% @OMA.S_mo_468801.main := by
  intro R _ _ _ n₀ n₁ n₂ A B hBA
  refine ⟨⟨fun hcoh => universal_of_const R n₀ n₁ n₂ A B hBA hcoh, ?_⟩, ?_⟩
  · rintro ⟨h, S, hU⟩
    have h1 := cohDim_of_basis _ _ _ _ (hU _ (IsLocalRing.residue R)).1
      (hU _ (IsLocalRing.residue R)).2
    have h2 := cohDim_of_basis _ _ _ _ (hU _ (algebraMap R (FractionRing R))).1
      (hU _ (algebraMap R (FractionRing R))).2
    rw [h1, h2]
  · intro h S hU
    exact (cohDim_of_basis _ _ _ _ (hU _ (IsLocalRing.residue R)).1
      (hU _ (IsLocalRing.residue R)).2).symm
