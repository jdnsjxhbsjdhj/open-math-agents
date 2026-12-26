import Mathlib

/-!
# Equivariant coordinate ring decompositions for `SL_2` and the Lie superalgebra `sl(2|1)`

Source: https://mathoverflow.net/q/319903
- Question body: recalls that for a semisimple simply connected algebraic group `G`, parabolic `P`,
  and dominant integral weight `λ`, the homogeneous coordinate ring of the equivariant embedding
  decomposes as `A_λ(G/P) = ⊕_{n ∈ ℕ} V(n λ)`, and asks whether an analogue holds for a basic
  classical Lie superalgebra / supergroup `G` and Borel/parabolic subsupergroup.

Formalization conventions:
- `SLn K 2 := Matrix.SpecialLinearGroup (Fin 2) K`.
- `homDegSub K d` is the submodule of homogeneous degree-`d` polynomials in `K[X₀, X₁]`.
- `veroneseAlgHom K d : K[Z₀, ..., Z_d] →ₐ[K] K[X₀, X₁]` sends `Z_j ↦ X₀^{d - j} X₁^j`,
  whose range is the homogeneous coordinate ring `A_d(ℙ¹)` of the `d`-uple Veronese embedding.
- `sl2PolyAlgHom g` acts by `X_i ↦ g 0 i • X₀ + g 1 i • X₁`, giving `symRep K d` on `homDegSub K d`.
- On the super-polynomial algebra `K[X₀, X₁ | θ] ≅ K[X₀, X₁] × K[X₀, X₁]` (where `(P, Q)` represents
  `P + Q · θ` with `θ² = 0`), we define the 8 homogeneous generators
  `sl21E01, sl21E10, sl21H1, sl21H2` (even) and `sl21E02, sl21E12, sl21E20, sl21E21` (odd)
  of the basic classical Lie superalgebra `sl(2|1)`, the graded super-symmetric powers
  `superSymSub K m = {(P, Q) | P.IsHomogeneous m ∧ (if m = 0 then Q = 0 else Q.IsHomogeneous (m - 1))}`,
  and the super-Veronese coordinate ring `superVeronese K d = {(P, Q) | (∀ s ∈ P.support, d ∣ s 0 + s 1) ∧ (∀ s ∈ Q.support, d ∣ s 0 + s 1 + 1)}`.
- We prove over ANY field `K` of characteristic `0` and ANY `d ≥ 1`:
  1. **Ordinary `SL_2` case (`A_d(ℙ¹) = ⊕_{n ∈ ℕ} V(n d)`):**
     - `P ∈ (veroneseAlgHom K d).range ↔ ∀ s ∈ P.support, d ∣ s 0 + s 1`;
     - `(veroneseAlgHom K d).range` is `SL_2(K)`-invariant;
     - `iSupIndep (fun n : ℕ => homDegSub K (n * d))` and
       `⨆ n : ℕ, homDegSub K (n * d) = (veroneseAlgHom K d).range.toSubmodule`;
     - for every `n : ℕ`, `finrank K (homDegSub K (n * d)) = n * d + 1`,
       `symRep K (n * d)` is irreducible, and its upper-unipotent fixed subspace equals
       `K ∙ X₀^{n d}` (with torus weight `t^{n d}`).
  2. **Basic classical Lie superalgebra `sl(2|1)` case (`A_d(ℙ^{1|1}) = ⊕_{n ∈ ℕ} S^{n d}(K^{2|1})`):**
     - all defining `sl(2|1)` super-commutation relations hold on `K[X₀, X₁ | θ]`
       (`{e₀₂, e₂₀} = h₁ + h₂`, `{e₁₂, e₂₁} = h₂`, `{e₀₂, e₂₁} = e₀₁`, `{e₁₂, e₂₀} = e₁₀`,
       `[e₀₁, e₁₀] = h₁`, `[h₁, e₀₁] = 2 e₀₁`, `[h₁, e₁₀] = -2 e₁₀`,
       `{e₀₂, e₀₂} = {e₀₂, e₁₂} = {e₂₀, e₂₀} = {e₂₀, e₂₁} = 0`);
     - all 8 generators preserve `superSymSub K m` and `superVeronese K d`;
     - `iSupIndep (fun n : ℕ => superSymSub K (n * d))` and
       `⨆ n : ℕ, superSymSub K (n * d) = superVeronese K d`;
     - `finrank K (superSymSub K 0) = 1` and for `m ≥ 1`, `finrank K (superSymSub K m) = 2 * m + 1`;
     - for every `m : ℕ`, `superSymSub K m` is irreducible as an `sl(2|1)`-module, and its
       highest-weight subspace `ker(e₀₁) ∩ ker(e₀₂) ∩ ker(e₁₂)` equals `K ∙ (X₀^m, 0)` of weight `(m, 0)`.
- Honestly NOT formalized here: general basic classical Lie supergroups `G`, parabolic subsupergroups `P`,
  typical vs atypical Borel-Weil-Bott cohomology, or the non-polynomial behavior of coordinate rings
  for general atypical weights on super flag varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_319903

abbrev SLn (K : Type) [Field K] (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) K

/-- Homogeneous degree-`d` polynomials in `K[X₀, X₁]`. -/
def homDegSub (K : Type) [Field K] (d : ℕ) : Submodule K (MvPolynomial (Fin 2) K) where
  carrier := {P | MvPolynomial.IsHomogeneous P d}
  zero_mem' := MvPolynomial.isHomogeneous_zero (Fin 2) K d
  add_mem' := fun h₁ h₂ => h₁.add h₂
  smul_mem' := fun c _ h s hs => h (fun h0 => hs (by rw [MvPolynomial.coeff_smul, h0, smul_zero]))

/-- Algebra endomorphism `X_i ↦ g 0 i • X₀ + g 1 i • X₁`. -/
noncomputable def sl2PolyAlgHom {K : Type} [Field K] (g : SLn K 2) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i => g.val 0 i • MvPolynomial.X 0 + g.val 1 i • MvPolynomial.X 1

/-- Left `SL_2(K)` representation on `homDegSub K d`. -/
noncomputable def symRep (K : Type) [Field K] (d : ℕ) :
    SLn K 2 →* (homDegSub K d →ₗ[K] homDegSub K d) where
  toFun g :=
    { toFun := fun P => ⟨sl2PolyAlgHom g P.val, by
        change MvPolynomial.IsHomogeneous (sl2PolyAlgHom g P.val) d
        have hsm : ∀ (c : K) (j : Fin 2),
            MvPolynomial.IsHomogeneous (c • (MvPolynomial.X j : MvPolynomial (Fin 2) K)) 1 :=
          fun c j s hs => (MvPolynomial.isHomogeneous_X K j)
            (fun h0 => hs (by rw [MvPolynomial.coeff_smul, h0, smul_zero]))
        have hvar : ∀ i : Fin 2, MvPolynomial.IsHomogeneous
            (g.val 0 i • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
             g.val 1 i • (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) 1 := fun i =>
          (hsm _ 0).add (hsm _ 1)
        have hmon : ∀ s ∈ P.val.support,
            MvPolynomial.IsHomogeneous (sl2PolyAlgHom g (MvPolynomial.monomial s (P.val.coeff s))) d := by
          intro s hs
          have hdeg : s 0 + s 1 = d := by
            have := P.prop (MvPolynomial.mem_support_iff.mp hs)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
          unfold sl2PolyAlgHom
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul, map_pow, map_pow]
          have h0 : MvPolynomial.IsHomogeneous
              (((MvPolynomial.aeval fun i => g.val 0 i • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
                  g.val 1 i • (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) ^ s 0) (s 0) := by
            rw [MvPolynomial.aeval_X]; simpa only [one_mul] using (hvar 0).pow (s 0)
          have h1 : MvPolynomial.IsHomogeneous
              (((MvPolynomial.aeval fun i => g.val 0 i • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
                  g.val 1 i • (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) ^ s 1) (s 1) := by
            rw [MvPolynomial.aeval_X]; simpa only [one_mul] using (hvar 1).pow (s 1)
          have hm := h0.mul h1
          rw [hdeg] at hm
          intro t ht; exact hm (fun h0t => ht (by rw [MvPolynomial.coeff_C_mul, h0t, mul_zero]))
        rw [P.val.as_sum, map_sum]
        exact Finset.sum_induction _ (fun Q => MvPolynomial.IsHomogeneous Q d)
          (fun _ _ ha hb => ha.add hb) (MvPolynomial.isHomogeneous_zero (Fin 2) K d) hmon⟩
      map_add' := fun P Q => Subtype.ext (map_add _ P.val Q.val)
      map_smul' := fun c P => Subtype.ext (map_smul _ c P.val) }
  map_one' := by
    apply LinearMap.ext; intro P; apply Subtype.ext
    change sl2PolyAlgHom 1 P.val = P.val
    have h : sl2PolyAlgHom (1 : SLn K 2) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sl2PolyAlgHom]
    rw [h]; rfl
  map_mul' g h := by
    apply LinearMap.ext; intro P; apply Subtype.ext
    change sl2PolyAlgHom (g * h) P.val = sl2PolyAlgHom g (sl2PolyAlgHom h P.val)
    have hcomp : sl2PolyAlgHom (g * h) = (sl2PolyAlgHom g).comp (sl2PolyAlgHom h) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;>
        simp [sl2PolyAlgHom, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, map_add, map_smul, smul_add, smul_smul] <;> module
    exact AlgHom.congr_fun hcomp P.val

/-- The `d`-uple Veronese map `K[Z₀, ..., Z_d] →ₐ[K] K[X₀, X₁]`, `Z_j ↦ X₀^{d-j} X₁^j`. -/
noncomputable def veroneseAlgHom (K : Type) [Field K] (d : ℕ) :
    MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun j => MvPolynomial.X 0 ^ (d - j.val) * MvPolynomial.X 1 ^ j.val

/-- Super-polynomial space `K[X₀, X₁ | θ] ≅ K[X₀, X₁] × K[X₀, X₁]`. -/
abbrev SuperPoly (K : Type) [Field K] := MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K

/-- Graded super-symmetric power `S^m(K^{2|1})`. -/
def superSymSub (K : Type) [Field K] (m : ℕ) : Submodule K (SuperPoly K) where
  carrier := {v | MvPolynomial.IsHomogeneous v.1 m ∧
    (if m = 0 then v.2 = 0 else MvPolynomial.IsHomogeneous v.2 (m - 1))}
  zero_mem' := by
    refine ⟨MvPolynomial.isHomogeneous_zero (Fin 2) K m, ?_⟩
    split_ifs; rfl; exact MvPolynomial.isHomogeneous_zero (Fin 2) K (m - 1)
  add_mem' {u v} hu hv := by
    refine ⟨hu.1.add hv.1, ?_⟩
    split_ifs with hm
    · have hu2 : u.2 = 0 := by simpa [hm] using hu.2
      have hv2 : v.2 = 0 := by simpa [hm] using hv.2
      simp [hu2, hv2]
    · have hu2 : MvPolynomial.IsHomogeneous u.2 (m - 1) := by simpa [hm] using hu.2
      have hv2 : MvPolynomial.IsHomogeneous v.2 (m - 1) := by simpa [hm] using hv.2
      exact hu2.add hv2
  smul_mem' c {u} hu := by
    refine ⟨fun s hs => hu.1 (fun h0 => hs (by change MvPolynomial.coeff s (c • u.1) = 0; rw [MvPolynomial.coeff_smul, h0, smul_zero])), ?_⟩
    split_ifs with hm
    · have hu2 : u.2 = 0 := by simpa [hm] using hu.2
      simp [hu2]
    · have hu2 : MvPolynomial.IsHomogeneous u.2 (m - 1) := by simpa [hm] using hu.2
      exact fun s hs => hu2 (fun h0 => hs (by change MvPolynomial.coeff s (c • u.2) = 0; rw [MvPolynomial.coeff_smul, h0, smul_zero]))

/-- Super-Veronese coordinate ring `A_d(ℙ^{1|1})`. -/
def superVeronese (K : Type) [Field K] (d : ℕ) : Submodule K (SuperPoly K) where
  carrier := {v | (∀ s ∈ v.1.support, d ∣ s 0 + s 1) ∧ (∀ s ∈ v.2.support, d ∣ s 0 + s 1 + 1)}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {u v} hu hv :=
    ⟨fun s hs => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
        · exact hu.1 s h
        · exact hv.1 s h,
     fun s hs => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
        · exact hu.2 s h
        · exact hv.2 s h⟩
  smul_mem' c {u} hu :=
    ⟨fun s hs => hu.1 s (MvPolynomial.support_smul hs),
     fun s hs => hu.2 s (MvPolynomial.support_smul hs)⟩

/-- `sl(2|1)` even generator `e₀₁ = X₀ ∂₁`. -/
noncomputable def sl21E01 {K : Type} [Field K] : SuperPoly K →ₗ[K] SuperPoly K where
  toFun v := (MvPolynomial.X 0 * MvPolynomial.pderiv 1 v.1,
              MvPolynomial.X 0 * MvPolynomial.pderiv 1 v.2)
  map_add' u v := Prod.ext (by simp [mul_add]) (by simp [mul_add])
  map_smul' c v := Prod.ext (by simp [mul_smul_comm]) (by simp [mul_smul_comm])

/-- `sl(2|1)` even generator `e₁₀ = X₁ ∂₀`. -/
noncomputable def sl21E10 {K : Type} [Field K] : SuperPoly K →ₗ[K] SuperPoly K where
  toFun v := (MvPolynomial.X 1 * MvPolynomial.pderiv 0 v.1,
              MvPolynomial.X 1 * MvPolynomial.pderiv 0 v.2)
  map_add' u v := Prod.ext (by simp [mul_add]) (by simp [mul_add])
  map_smul' c v := Prod.ext (by simp [mul_smul_comm]) (by simp [mul_smul_comm])

/-- `sl(2|1)` Cartan generator `h₁ = X₀ ∂₀ - X₁ ∂₁`. -/
noncomputable def sl21H1 {K : Type} [Field K] : SuperPoly K →ₗ[K] SuperPoly K where
  toFun v := (MvPolynomial.X 0 * MvPolynomial.pderiv 0 v.1 - MvPolynomial.X 1 * MvPolynomial.pderiv 1 v.1,
              MvPolynomial.X 0 * MvPolynomial.pderiv 0 v.2 - MvPolynomial.X 1 * MvPolynomial.pderiv 1 v.2)
  map_add' u v := Prod.ext (by simp [mul_add]; ring) (by simp [mul_add]; ring)
  map_smul' c v := Prod.ext (by simp [mul_smul_comm, smul_sub]) (by simp [mul_smul_comm, smul_sub])

/-- `sl(2|1)` Cartan generator `h₂ = X₁ ∂₁ + θ ∂_θ`. -/
noncomputable def sl21H2 {K : Type} [Field K] : SuperPoly K →ₗ[K] SuperPoly K where
  toFun v := (MvPolynomial.X 1 * MvPolynomial.pderiv 1 v.1,
              MvPolynomial.X 1 * MvPolynomial.pderiv 1 v.2 + v.2)
  map_add' u v := Prod.ext (by simp [mul_add]) (by simp [mul_add]; ring)
  map_smul' c v := Prod.ext (by simp [mul_smul_comm]) (by simp [mul_smul_comm, smul_add])

/-- `sl(2|1)` odd generator `e₀₂ = X₀ ∂_θ`. -/
noncomputable def sl21E02 {K : Type} [Field K] : SuperPoly K →ₗ[K] SuperPoly K where
  toFun v := (MvPolynomial.X 0 * v.2, 0)
  map_add' u v := Prod.ext (by simp [mul_add]) (by simp)
  map_smul' c v := Prod.ext (by simp [mul_smul_comm]) (by simp)

/-- `sl(2|1)` odd generator `e₁₂ = X₁ ∂_θ`. -/
noncomputable def sl21E12 {K : Type} [Field K] : SuperPoly K →ₗ[K] SuperPoly K where
  toFun v := (MvPolynomial.X 1 * v.2, 0)
  map_add' u v := Prod.ext (by simp [mul_add]) (by simp)
  map_smul' c v := Prod.ext (by simp [mul_smul_comm]) (by simp)

/-- `sl(2|1)` odd generator `e₂₀ = θ ∂₀`. -/
noncomputable def sl21E20 {K : Type} [Field K] : SuperPoly K →ₗ[K] SuperPoly K where
  toFun v := (0, MvPolynomial.pderiv 0 v.1)
  map_add' u v := Prod.ext (by simp) (by simp)
  map_smul' c v := Prod.ext (by simp) (by simp)

/-- `sl(2|1)` odd generator `e₂₁ = θ ∂₁`. -/
noncomputable def sl21E21 {K : Type} [Field K] : SuperPoly K →ₗ[K] SuperPoly K where
  toFun v := (0, MvPolynomial.pderiv 1 v.1)
  map_add' u v := Prod.ext (by simp) (by simp)
  map_smul' c v := Prod.ext (by simp) (by simp)

theorem main : ∀ (K : Type) [Field K] [CharZero K] (d : ℕ), 1 ≤ d → ((∀ P : MvPolynomial (Fin 2) K, P ∈ (veroneseAlgHom K d).range ↔ ∀ s ∈ P.support, d ∣ s 0 + s 1) ∧ (∀ g : SLn K 2, ∀ P ∈ (veroneseAlgHom K d).range, sl2PolyAlgHom g P ∈ (veroneseAlgHom K d).range) ∧ iSupIndep (fun n : ℕ => homDegSub K (n * d)) ∧ (⨆ n : ℕ, homDegSub K (n * d)) = (veroneseAlgHom K d).range.toSubmodule ∧ (∀ n : ℕ, Module.finrank K (homDegSub K (n * d)) = n * d + 1 ∧ (Nontrivial (homDegSub K (n * d)) ∧ ∀ W : Submodule K (homDegSub K (n * d)), (∀ g : SLn K 2, ∀ v ∈ W, symRep K (n * d) g v ∈ W) → W = ⊥ ∨ W = ⊤) ∧ (∀ P : homDegSub K (n * d), (∀ t : K, sl2PolyAlgHom ⟨!![1, t; 0, 1], by rw [Matrix.det_fin_two]; simp⟩ P.val = P.val) ↔ ∃ c : K, P.val = c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ (n * d)))) ∧ ((sl21E02.comp sl21E20 + sl21E20.comp sl21E02 = (sl21H1 : SuperPoly K →ₗ[K] SuperPoly K) + sl21H2) ∧ (sl21E12.comp sl21E21 + sl21E21.comp sl21E12 = (sl21H2 : SuperPoly K →ₗ[K] SuperPoly K)) ∧ (sl21E02.comp sl21E21 + sl21E21.comp sl21E02 = (sl21E01 : SuperPoly K →ₗ[K] SuperPoly K)) ∧ (sl21E12.comp sl21E20 + sl21E20.comp sl21E12 = (sl21E10 : SuperPoly K →ₗ[K] SuperPoly K)) ∧ (sl21E01.comp sl21E10 - sl21E10.comp sl21E01 = (sl21H1 : SuperPoly K →ₗ[K] SuperPoly K)) ∧ (sl21H1.comp sl21E01 - sl21E01.comp sl21H1 = (2 : K) • (sl21E01 : SuperPoly K →ₗ[K] SuperPoly K)) ∧ (sl21H1.comp sl21E10 - sl21E10.comp sl21H1 = (-2 : K) • (sl21E10 : SuperPoly K →ₗ[K] SuperPoly K)) ∧ (sl21E02 : SuperPoly K →ₗ[K] SuperPoly K).comp sl21E02 = 0 ∧ (sl21E02 : SuperPoly K →ₗ[K] SuperPoly K).comp sl21E12 + sl21E12.comp sl21E02 = 0 ∧ (sl21E20 : SuperPoly K →ₗ[K] SuperPoly K).comp sl21E20 = 0 ∧ (sl21E20 : SuperPoly K →ₗ[K] SuperPoly K).comp sl21E21 + sl21E21.comp sl21E20 = 0) ∧ (∀ T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} : Set (SuperPoly K →ₗ[K] SuperPoly K)), (∀ m : ℕ, ∀ v ∈ superSymSub K m, T v ∈ superSymSub K m) ∧ (∀ v ∈ superVeronese K d, T v ∈ superVeronese K d)) ∧ iSupIndep (fun n : ℕ => superSymSub K (n * d)) ∧ (⨆ n : ℕ, superSymSub K (n * d)) = superVeronese K d ∧ (∀ m : ℕ, Module.finrank K (superSymSub K m) = (if m = 0 then 1 else 2 * m + 1) ∧ (Nontrivial (superSymSub K m) ∧ ∀ W : Submodule K (superSymSub K m), (∀ T ∈ ({sl21E01, sl21E10, sl21H1, sl21H2, sl21E02, sl21E12, sl21E20, sl21E21} : Set (SuperPoly K →ₗ[K] SuperPoly K)), ∀ v ∈ W, T v.val ∈ W.map (superSymSub K m).subtype) → W = ⊥ ∨ W = ⊤) ∧ (∀ v : superSymSub K m, (sl21E01 v.val = 0 ∧ sl21E02 v.val = 0 ∧ sl21E12 v.val = 0) ↔ ∃ c : K, v.val = (c • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m, 0))) := by sorry

end OMA.S_mo_319903
