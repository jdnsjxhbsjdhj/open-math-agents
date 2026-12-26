import OMAStatements.S_tcs500_3709_quantum_query_to_communication_lifting

namespace OMA.S_tcs500_3709_quantum_query_to_communication_lifting

private lemma xorVec_comm {n : ℕ} (x y : Fin n → Bool) : xorVec x y = xorVec y x := by
  funext i
  simp [xorVec, Bool.xor_comm]

private lemma xorVec_invol {n : ℕ} (x y : Fin n → Bool) : xorVec x (xorVec x y) = y := by
  funext i
  simp [xorVec]

private lemma chi_xorVec {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    chi S (xorVec x y) = chi S x * chi S y := by
  unfold chi xorVec
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  cases x i <;> cases y i <;> norm_num

private lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi S x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one ?_
  intro i _
  cases x i <;> norm_num

private lemma card_bool_fun (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

private lemma sum_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, chi_sq, Finset.sum_const, Finset.card_univ, card_bool_fun, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hST, ↓reduceIte]
    have hex : ∃ i₀ : Fin n, (i₀ ∈ S) ≠ (i₀ ∈ T) := by
      by_contra h
      push Not at h
      apply hST
      ext i
      exact eq_iff_iff.mp (h i)
    rcases hex with ⟨i₀, hi₀⟩
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x i₀ !(x i₀)
    have hflip_invol : Function.Involutive flip := by
      intro x
      funext j
      by_cases hj : j = i₀
      · subst hj; simp [flip]
      · simp [flip, hj]
    have hchi_flip : ∀ (U : Finset (Fin n)) (x : Fin n → Bool),
        chi U (flip x) = (if i₀ ∈ U then -1 else 1) * chi U x := by
      intro U x
      by_cases hU : i₀ ∈ U
      · simp only [hU, ↓reduceIte, chi]
        rw [← Finset.mul_prod_erase U _ hU, ← Finset.mul_prod_erase U _ hU]
        have hrest : ∏ i ∈ U.erase i₀, (if flip x i then (-1 : ℝ) else 1) =
            ∏ i ∈ U.erase i₀, (if x i then (-1 : ℝ) else 1) := by
          refine Finset.prod_congr rfl ?_
          intro j hj
          have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          simp [flip, hne]
        rw [hrest]
        simp only [flip, Function.update_self]
        cases x i₀ <;> simp
      · simp only [hU, ↓reduceIte, one_mul, chi]
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hne : j ≠ i₀ := fun h => hU (h ▸ hj)
        simp [flip, hne]
    have hprod_flip : ∀ x : Fin n → Bool, chi S (flip x) * chi T (flip x) = -(chi S x * chi T x) := by
      intro x
      rw [hchi_flip S x, hchi_flip T x]
      by_cases hS : i₀ ∈ S <;> by_cases hT : i₀ ∈ T
      · exact (hi₀ (by simp [hS, hT])).elim
      · simp [hS, hT]
      · simp [hS, hT]
      · exact (hi₀ (by simp [hS, hT])).elim
    have hsum_eq : ∑ x : Fin n → Bool, chi S x * chi T x =
        ∑ x : Fin n → Bool, chi S (flip x) * chi T (flip x) := by
      symm
      exact Fintype.sum_equiv hflip_invol.toPerm _ _ (fun _ => rfl)
    have hsum_neg : ∑ x : Fin n → Bool, chi S (flip x) * chi T (flip x) =
        -(∑ x : Fin n → Bool, chi S x * chi T x) := by
      simp_rw [hprod_flip, Finset.sum_neg_distrib]
    linarith

private lemma chi_eigenvec {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n))
    (y : Fin n → Bool) :
    ∑ x : Fin n → Bool, chi S x * f (xorVec x y) = (2 : ℝ) ^ n * fourierCoeff f S * chi S y := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    (Function.Involutive.toPerm (fun x => xorVec x y) (fun x => by
      funext i; simp [xorVec]))
  have h1 : ∑ x : Fin n → Bool, chi S x * f (xorVec x y) =
      ∑ z : Fin n → Bool, chi S (xorVec z y) * f z := by
    rw [← Fintype.sum_equiv e (fun x => chi S x * f (xorVec x y))
      (fun z => chi S (xorVec z y) * f z)]
    intro x
    change chi S x * f (xorVec x y) = chi S (xorVec (xorVec x y) y) * f (xorVec x y)
    have hxx : xorVec (xorVec x y) y = x := by
      funext i; simp [xorVec]
    rw [hxx]
  rw [h1]
  have h2 : ∑ z : Fin n → Bool, chi S (xorVec z y) * f z =
      (∑ z : Fin n → Bool, f z * chi S z) * chi S y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [chi_xorVec]
    ring
  rw [h2]
  unfold fourierCoeff
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hpow]

private noncomputable def toE {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    EuclideanSpace ℝ (Fin n → Bool) :=
  WithLp.toLp 2 g

private lemma toE_apply {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (toE g).ofLp x = g x := rfl

private lemma inner_toE {n : ℕ} (u v : (Fin n → Bool) → ℝ) :
    @inner ℝ _ _ (toE u) (toE v) = ∑ x : Fin n → Bool, u x * v x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp [toE_apply, mul_comm]

private lemma inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n → Bool)) :
    @inner ℝ _ _ u v = ∑ x : Fin n → Bool, u.ofLp x * v.ofLp x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp [mul_comm]

private lemma bessel_ineq {n t : ℕ} (w : Fin t → EuclideanSpace ℝ (Fin n → Bool))
    (horth : ∀ i j : Fin t, @inner ℝ _ _ (w i) (w j) = if i = j then 1 else 0)
    (z : EuclideanSpace ℝ (Fin n → Bool)) :
    ∑ j : Fin t, (@inner ℝ _ _ (w j) z) ^ 2 ≤ @inner ℝ _ _ z z := by
  let p : EuclideanSpace ℝ (Fin n → Bool) := ∑ j : Fin t, (@inner ℝ _ _ (w j) z) • w j
  have hnn : 0 ≤ @inner ℝ _ _ (z - p) (z - p) := real_inner_self_nonneg
  have hpz : @inner ℝ _ _ p z = ∑ j : Fin t, (@inner ℝ _ _ (w j) z) ^ 2 := by
    simp only [p, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hzp : @inner ℝ _ _ z p = ∑ j : Fin t, (@inner ℝ _ _ (w j) z) ^ 2 := by
    rw [real_inner_comm, hpz]
  have hpp : @inner ℝ _ _ p p = ∑ j : Fin t, (@inner ℝ _ _ (w j) z) ^ 2 := by
    simp only [p, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp_rw [horth]
    simp
    ring
  have hexp : @inner ℝ _ _ (z - p) (z - p) =
      @inner ℝ _ _ z z - @inner ℝ _ _ z p - @inner ℝ _ _ p z + @inner ℝ _ _ p p := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  linarith

private lemma span_chi_expansion {n : ℕ} (𝒮 : Finset (Finset (Fin n)))
    (w : EuclideanSpace ℝ (Fin n → Bool))
    (hw : w ∈ Submodule.span ℝ ((fun S => toE (chi S)) '' (𝒮 : Set (Finset (Fin n))))) :
    ∃ c : Finset (Fin n) → ℝ, w = ∑ S ∈ 𝒮, c S • toE (chi S) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨S₀, hS₀, rfl⟩
    refine ⟨fun S => if S = S₀ then 1 else 0, ?_⟩
    simp [Finset.mem_coe.mp hS₀]
  · refine ⟨fun _ => 0, ?_⟩
    simp
  · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨fun S => cx S + cy S, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [add_smul]
  · rintro r x _ ⟨cx, rfl⟩
    refine ⟨fun S => r * cx S, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [mul_smul]

private lemma linearIndependent_chi {n : ℕ} (𝒮 : Finset (Finset (Fin n))) :
    LinearIndependent ℝ (fun S : 𝒮 => toE (chi S.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S₀
  have hinner : @inner ℝ _ _ (toE (chi S₀.1)) (∑ S : 𝒮, c S • toE (chi S.1)) = 0 := by
    rw [hc, inner_zero_right]
  rw [inner_sum] at hinner
  simp_rw [real_inner_smul_right, inner_toE, sum_chi_mul_chi] at hinner
  have hsingle : ∑ S : 𝒮, c S * (if S₀.1 = S.1 then (2 : ℝ) ^ n else 0) = c S₀ * (2 : ℝ) ^ n := by
    rw [Finset.sum_eq_single S₀]
    · simp
    · intro S _ hne
      have : S₀.1 ≠ S.1 := fun h => hne (Subtype.ext h.symm)
      simp [this]
    · intro h
      exact (h (Finset.mem_univ S₀)).elim
  rw [hsingle] at hinner
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact (mul_eq_zero.mp hinner).resolve_right hpow

end OMA.S_tcs500_3709_quantum_query_to_communication_lifting

open OMA.S_tcs500_3709_quantum_query_to_communication_lifting in
theorem OMA.solution :
    type_of% @OMA.S_tcs500_3709_quantum_query_to_communication_lifting.main := by
  intro n r f 𝒮 δ ε a b hδ hε hspec happrox
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n → Bool)) :=
    Submodule.span ℝ ((fun S => toE (chi S)) '' (𝒮 : Set (Finset (Fin n))))
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n → Bool)) :=
    Submodule.span ℝ (Set.range (fun k : Fin r => toE (a k)))
  have hU_eq : U = Submodule.span ℝ (Set.range (fun S : 𝒮 => toE (chi S.1))) := by
    dsimp only [U]
    congr 1
    ext v
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨S, hS⟩, rfl⟩
    · rintro ⟨⟨S, hS⟩, rfl⟩
      exact ⟨S, hS, rfl⟩
  have hdimU : Module.finrank ℝ U = 𝒮.card := by
    rw [hU_eq, finrank_span_eq_card (linearIndependent_chi 𝒮), Fintype.card_coe]
  have hdimV : Module.finrank ℝ V ≤ r := by
    let L : (Fin r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n → Bool) :=
      { toFun := fun c => ∑ k : Fin r, c k • toE (a k)
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun s c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have hle : V ≤ LinearMap.range L := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨Pi.single k 1, ?_⟩
      simp [L, Pi.single_apply]
    calc
      Module.finrank ℝ V ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle
      _ ≤ Module.finrank ℝ (Fin r → ℝ) := LinearMap.finrank_range_le L
      _ = r := Module.finrank_fin_fun ℝ
  have hdim_orth :
      Module.finrank ℝ V + Module.finrank ℝ V.orthogonal =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n → Bool)) :=
    Submodule.finrank_add_finrank_orthogonal V
  have hdim_sup_inf :
      Module.finrank ℝ (U ⊔ V.orthogonal : Submodule ℝ (EuclideanSpace ℝ (Fin n → Bool))) +
        Module.finrank ℝ (U ⊓ V.orthogonal : Submodule ℝ (EuclideanSpace ℝ (Fin n → Bool))) =
        Module.finrank ℝ U + Module.finrank ℝ V.orthogonal :=
    Submodule.finrank_sup_add_finrank_inf_eq U V.orthogonal
  have hdim_sup_le :
      Module.finrank ℝ (U ⊔ V.orthogonal : Submodule ℝ (EuclideanSpace ℝ (Fin n → Bool))) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n → Bool)) :=
    Submodule.finrank_le (U ⊔ V.orthogonal)
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n → Bool)) := U ⊓ V.orthogonal
  set t : ℕ := Module.finrank ℝ K
  have hcard_le : 𝒮.card ≤ t + r := by omega
  let basis := stdOrthonormalBasis ℝ K
  let w : Fin t → EuclideanSpace ℝ (Fin n → Bool) := fun j => (basis j : EuclideanSpace ℝ (Fin n → Bool))
  have hw_orth : ∀ i j : Fin t, @inner ℝ _ _ (w i) (w j) = if i = j then 1 else 0 := by
    intro i j
    change @inner ℝ _ _ (basis i) (basis j) = if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij
      simp [basis.orthonormal.1 i]
    · simp [hij, basis.orthonormal.2 hij]
  have hw_memU : ∀ j : Fin t, w j ∈ U := fun j => (basis j).2.1
  have hw_memV : ∀ j : Fin t, w j ∈ V.orthogonal := fun j => (basis j).2.2
  have hw_norm1 : ∀ j : Fin t, @inner ℝ _ _ (w j) (w j) = 1 := by
    intro j
    simpa using hw_orth j j
  let z : (Fin n → Bool) → EuclideanSpace ℝ (Fin n → Bool) :=
    fun y => toE (fun x => f (xorVec x y) - ∑ k : Fin r, a k x * b k y)
  -- Upper bound via Bessel's inequality summed over y
  have hupper :
      ∑ j : Fin t, ∑ y : Fin n → Bool, (@inner ℝ _ _ (w j) (z y)) ^ 2 ≤
        ((2 : ℝ) ^ n) ^ 2 * ε ^ 2 := by
    rw [Finset.sum_comm]
    calc
      ∑ y : Fin n → Bool, ∑ j : Fin t, (@inner ℝ _ _ (w j) (z y)) ^ 2
          ≤ ∑ y : Fin n → Bool, @inner ℝ _ _ (z y) (z y) := by
            refine Finset.sum_le_sum fun y _ => bessel_ineq w hw_orth (z y)
      _ = ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
            (f (xorVec x y) - ∑ k : Fin r, a k x * b k y) ^ 2 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [inner_toE]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ y : Fin n → Bool, ∑ x : Fin n → Bool, ε ^ 2 := by
            refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
            have h1 := happrox x y
            have hsq : |f (xorVec x y) - ∑ k : Fin r, a k x * b k y| ^ 2 ≤ ε ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq_abs] using hsq
      _ = ((2 : ℝ) ^ n) ^ 2 * ε ^ 2 := by
            simp
            ring
  -- Lower bound via orthogonality to V and Fourier expansion in U
  have hlower :
      (t : ℝ) * (((2 : ℝ) ^ n) ^ 2 * δ ^ 2) ≤
        ∑ j : Fin t, ∑ y : Fin n → Bool, (@inner ℝ _ _ (w j) (z y)) ^ 2 := by
    have hterm : ∀ j : Fin t,
        ((2 : ℝ) ^ n) ^ 2 * δ ^ 2 ≤ ∑ y : Fin n → Bool, (@inner ℝ _ _ (w j) (z y)) ^ 2 := by
      intro j
      -- First show ⟪w j, z y⟫ = ∑ x, (w j).ofLp x * f (xorVec x y)
      have hG0 : ∀ y : Fin n → Bool,
          @inner ℝ _ _ (w j) (z y) = ∑ x : Fin n → Bool, (w j).ofLp x * f (xorVec x y) := by
        intro y
        have ha0 : ∀ k : Fin r, ∑ x : Fin n → Bool, (w j).ofLp x * a k x = 0 := by
          intro k
          have hmem : toE (a k) ∈ V := Submodule.subset_span ⟨k, rfl⟩
          have horth' := Submodule.inner_right_of_mem_orthogonal hmem (hw_memV j)
          rw [real_inner_comm] at horth'
          simpa [inner_eq_sum, toE_apply] using horth'
        rw [inner_eq_sum]
        calc
          ∑ x : Fin n → Bool, (w j).ofLp x * (z y).ofLp x
              = ∑ x : Fin n → Bool, ((w j).ofLp x * f (xorVec x y) -
                  ∑ k : Fin r, b k y * ((w j).ofLp x * a k x)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [show (z y).ofLp x = f (xorVec x y) - ∑ k : Fin r, a k x * b k y from rfl]
                rw [mul_sub, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ x : Fin n → Bool, (w j).ofLp x * f (xorVec x y)) -
                ∑ x : Fin n → Bool, ∑ k : Fin r, b k y * ((w j).ofLp x * a k x) := by
                rw [Finset.sum_sub_distrib]
          _ = (∑ x : Fin n → Bool, (w j).ofLp x * f (xorVec x y)) -
                ∑ k : Fin r, b k y * (∑ x : Fin n → Bool, (w j).ofLp x * a k x) := by
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
          _ = ∑ x : Fin n → Bool, (w j).ofLp x * f (xorVec x y) := by
                simp [ha0]
      rcases span_chi_expansion 𝒮 (w j) (hw_memU j) with ⟨c, hcw⟩
      -- Norm of w j = 1 gives 2^n * ∑_{S ∈ 𝒮} (c S)^2 = 1
      have hcsq : (2 : ℝ) ^ n * ∑ S ∈ 𝒮, (c S) ^ 2 = 1 := by
        have h1 := hw_norm1 j
        rw [hcw, sum_inner] at h1
        have h2 : ∑ S ∈ 𝒮, @inner ℝ _ _ (c S • toE (chi S)) (∑ T ∈ 𝒮, c T • toE (chi T)) =
            (2 : ℝ) ^ n * ∑ S ∈ 𝒮, (c S) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [inner_sum]
          simp_rw [real_inner_smul_left, real_inner_smul_right, inner_toE, sum_chi_mul_chi]
          rw [Finset.sum_eq_single S]
          · simp; ring
          · intro T _ hne
            simp [Ne.symm hne]
          · intro h
            exact (h hS).elim
        linarith
      -- Express ⟪w j, z y⟫ as ∑_{S ∈ 𝒮} (c S * 2^n * f̂(S)) * chi S y
      have hproj : ∀ y : Fin n → Bool,
          @inner ℝ _ _ (w j) (z y) =
            ∑ S ∈ 𝒮, (c S * ((2 : ℝ) ^ n * fourierCoeff f S)) * chi S y := by
        intro y
        rw [hG0 y]
        have hcoord : ∀ x : Fin n → Bool, (w j).ofLp x = ∑ S ∈ 𝒮, c S * chi S x := by
          intro x
          rw [hcw]
          simp [toE_apply]
        calc
          ∑ x : Fin n → Bool, (w j).ofLp x * f (xorVec x y)
              = ∑ x : Fin n → Bool, (∑ S ∈ 𝒮, c S * chi S x) * f (xorVec x y) := by
                refine Finset.sum_congr rfl fun x _ => by rw [hcoord x]
          _ = ∑ x : Fin n → Bool, ∑ S ∈ 𝒮, c S * (chi S x * f (xorVec x y)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun S _ => by ring
          _ = ∑ S ∈ 𝒮, c S * ∑ x : Fin n → Bool, chi S x * f (xorVec x y) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum]
          _ = ∑ S ∈ 𝒮, (c S * ((2 : ℝ) ^ n * fourierCoeff f S)) * chi S y := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [chi_eigenvec]
                ring
      -- Parseval over y
      have hparseval :
          ∑ y : Fin n → Bool, (@inner ℝ _ _ (w j) (z y)) ^ 2 =
            (2 : ℝ) ^ n * ∑ S ∈ 𝒮, (c S * ((2 : ℝ) ^ n * fourierCoeff f S)) ^ 2 := by
        simp_rw [hproj, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single S]
        · have hpull :
              ∑ y : Fin n → Bool,
                c S * ((2 : ℝ) ^ n * fourierCoeff f S) * chi S y *
                  (c S * ((2 : ℝ) ^ n * fourierCoeff f S) * chi S y) =
                (c S * ((2 : ℝ) ^ n * fourierCoeff f S)) *
                  (c S * ((2 : ℝ) ^ n * fourierCoeff f S)) *
                  ∑ y : Fin n → Bool, chi S y * chi S y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [hpull, sum_chi_mul_chi]
          simp
          ring
        · intro T _ hne
          have hpull :
              ∑ y : Fin n → Bool,
                c S * ((2 : ℝ) ^ n * fourierCoeff f S) * chi S y *
                  (c T * ((2 : ℝ) ^ n * fourierCoeff f T) * chi T y) =
                (c S * ((2 : ℝ) ^ n * fourierCoeff f S)) *
                  (c T * ((2 : ℝ) ^ n * fourierCoeff f T)) *
                  ∑ y : Fin n → Bool, chi S y * chi T y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [hpull, sum_chi_mul_chi]
          simp [Ne.symm hne]
        · intro h
          exact (h hS).elim
      rw [hparseval]
      have hspec_sq : ∀ S ∈ 𝒮, δ ^ 2 ≤ (fourierCoeff f S) ^ 2 := by
        intro S hS
        have h1 := hspec S hS
        have h2 : δ ^ 2 ≤ |fourierCoeff f S| ^ 2 := pow_le_pow_left₀ hδ h1 2
        simpa [sq_abs] using h2
      calc
        ((2 : ℝ) ^ n) ^ 2 * δ ^ 2
            = ((2 : ℝ) ^ n) ^ 2 * δ ^ 2 * ((2 : ℝ) ^ n * ∑ S ∈ 𝒮, (c S) ^ 2) := by
              rw [hcsq, mul_one]
        _ = (2 : ℝ) ^ n * ∑ S ∈ 𝒮, (c S) ^ 2 * ((2 : ℝ) ^ n) ^ 2 * δ ^ 2 := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => by ring
        _ ≤ (2 : ℝ) ^ n * ∑ S ∈ 𝒮, (c S) ^ 2 * ((2 : ℝ) ^ n) ^ 2 * (fourierCoeff f S) ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) n)
              refine Finset.sum_le_sum fun S hS => ?_
              have hnn : 0 ≤ (c S) ^ 2 * ((2 : ℝ) ^ n) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left (hspec_sq S hS) hnn
        _ = (2 : ℝ) ^ n * ∑ S ∈ 𝒮, (c S * ((2 : ℝ) ^ n * fourierCoeff f S)) ^ 2 := by
              congr 1
              refine Finset.sum_congr rfl fun S _ => by ring
    calc
      (t : ℝ) * (((2 : ℝ) ^ n) ^ 2 * δ ^ 2)
          = ∑ _j : Fin t, ((2 : ℝ) ^ n) ^ 2 * δ ^ 2 := by simp
      _ ≤ ∑ j : Fin t, ∑ y : Fin n → Bool, (@inner ℝ _ _ (w j) (z y)) ^ 2 :=
          Finset.sum_le_sum fun j _ => hterm j
  -- Combine lower and upper bounds and cancel (2^n)^2 > 0
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := pow_pos (pow_pos (by norm_num) n) 2
  have ht_bound : (t : ℝ) * δ ^ 2 ≤ ε ^ 2 := by
    have hcomb : (t : ℝ) * (((2 : ℝ) ^ n) ^ 2 * δ ^ 2) ≤ ((2 : ℝ) ^ n) ^ 2 * ε ^ 2 :=
      le_trans hlower hupper
    nlinarith
  have hcard_leR : (𝒮.card : ℝ) ≤ (t : ℝ) + (r : ℝ) := by exact_mod_cast hcard_le
  have hδsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith
