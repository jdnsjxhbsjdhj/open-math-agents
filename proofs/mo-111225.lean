import OMAStatements.S_mo_111225

open OMA.S_mo_111225 TensorProduct

namespace OMA.P111225

universe u v

section Frob

variable {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]

/-- a pair of dual families -/
structure Dual (ε : A →ₗ[K] K) (n : ℕ) (x y : Fin n → A) : Prop where
  h1 : ∀ a, ∑ i, ε (a * x i) • y i = a
  h2 : ∀ a, ∑ i, ε (a * y i) • x i = a

theorem exists_dual [FiniteDimensional K A] (ε : A →ₗ[K] K) (hε : ∀ a, (∀ b, ε (a * b) = 0) → a = 0) :
    ∃ (n : ℕ) (x y : Fin n → A), Dual ε n x y := by
  classical
  let b := Module.finBasis K A
  -- the map a ↦ ε (a · ) is bijective onto the dual
  let T : A →ₗ[K] Module.Dual K A := (LinearMap.mul K A).compr₂ ε
  have hT : ∀ a c, T a c = ε (a * c) := fun _ _ => rfl
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hε a fun c => by rw [← hT, ha]; rfl
  have hdim : Module.finrank K A = Module.finrank K (Module.Dual K A) := (Subspace.dual_finrank_eq).symm
  have hsurj : Function.Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  choose S hS using hsurj
  let x : Fin (Module.finrank K A) → A := fun i => S (b.coord i)
  have hx : ∀ i c, ε (x i * c) = b.repr c i := fun i c => by rw [← hT, hS]; rfl
  have h1 : ∀ a, ∑ i, ε (a * x i) • b i = a := by
    intro a
    conv_rhs => rw [← b.sum_repr a]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, hx]
  refine ⟨_, x, b, h1, fun a => ?_⟩
  apply hinj
  ext c
  rw [hT, hT, Finset.sum_mul, map_sum]
  conv_rhs => rw [← h1 c, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul, mul_comm c, mul_comm]

variable {ε : A →ₗ[K] K} {n : ℕ} {x y : Fin n → A}

/-- the Casimir element -/
def cas (K : Type u) [Field K] {A : Type v} [CommRing A] [Algebra K A] {n : ℕ} (x y : Fin n → A) : A ⊗[K] A :=
  ∑ i, x i ⊗ₜ[K] y i

theorem cas_comm (D : Dual ε n x y) (a : A) : (a ⊗ₜ[K] 1) * cas K x y = (1 ⊗ₜ[K] a) * cas K x y := by
  unfold cas
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have e1 : ∀ i, (a * x i) ⊗ₜ[K] y i = ∑ j, ε (a * x i * y j) • (x j ⊗ₜ[K] y i) := fun i => by
    conv_lhs => rw [← D.h2 (a * x i)]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun j _ => by rw [TensorProduct.smul_tmul']
  have e2 : ∀ j, x j ⊗ₜ[K] (a * y j) = ∑ i, ε (a * x i * y j) • (x j ⊗ₜ[K] y i) := fun j => by
    conv_lhs => rw [← D.h1 (a * y j)]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul]
    congr 2; ring
  simp only [e1, e2]
  exact Finset.sum_comm

theorem cas_swap (D : Dual ε n x y) : TensorProduct.comm K A A (cas K x y) = cas K x y := by
  unfold cas
  rw [map_sum]
  simp only [TensorProduct.comm_tmul]
  have e1 : ∀ i, y i ⊗ₜ[K] x i = ∑ j, ε (y i * y j) • (x j ⊗ₜ[K] x i) := fun i => by
    conv_lhs => rw [← D.h2 (y i)]
    rw [TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun j _ => by rw [TensorProduct.smul_tmul']
  have e2 : ∀ j, x j ⊗ₜ[K] y j = ∑ i, ε (y i * y j) • (x j ⊗ₜ[K] x i) := fun j => by
    conv_lhs => rw [← D.h2 (y j)]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_smul, mul_comm]
  simp only [e1, e2]
  exact Finset.sum_comm

/-- the standard coproduct -/
noncomputable def D0 (K : Type u) [Field K] {A : Type v} [CommRing A] [Algebra K A] {n : ℕ} (x y : Fin n → A) :
    A →ₗ[K] A ⊗[K] A where
  toFun a := (a ⊗ₜ[K] 1) * cas K x y
  map_add' a b := by rw [TensorProduct.add_tmul, add_mul]
  map_smul' r a := by rw [← TensorProduct.smul_tmul', smul_mul_assoc, RingHom.id_apply]

theorem D0_apply (a : A) : D0 K x y a = (a ⊗ₜ[K] 1) * cas K x y := rfl

theorem D0_sum (a : A) : D0 K x y a = ∑ i, (a * x i) ⊗ₜ[K] y i := by
  rw [D0_apply, cas, Finset.mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem D0_right (D : Dual ε n x y) (a : A) : D0 K x y a = (1 ⊗ₜ[K] a) * cas K x y := cas_comm D a

theorem D0_mul (a b : A) : D0 K x y (a * b) = (a ⊗ₜ[K] 1) * D0 K x y b := by
  rw [D0_apply, D0_apply, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem D0_mul' (D : Dual ε n x y) (a b : A) : D0 K x y (a * b) = D0 K x y a * (1 ⊗ₜ[K] b) := by
  rw [mul_comm a b, D0_right D, D0_right D, mul_comm _ (1 ⊗ₜ[K] b), ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- contraction of the second factor -/
noncomputable def P (ε : A →ₗ[K] K) : A ⊗[K] A →ₗ[K] A := (TensorProduct.rid K A).toLinearMap ∘ₗ LinearMap.lTensor A ε

theorem P_tmul (a b : A) : P ε (a ⊗ₜ[K] b) = ε b • a := by simp [P]

theorem P_mul (a : A) (w : A ⊗[K] A) : P ε ((a ⊗ₜ[K] 1) * w) = a * P ε w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv, mul_add]
  | tmul u v => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, P_tmul, P_tmul, mul_smul_comm]

theorem P_cas (D : Dual ε n x y) : P ε (cas K x y) = 1 := by
  rw [cas, map_sum]
  simp only [P_tmul]
  have := D.h2 1
  simpa using this

/-- an element of the tensor square from its contractions -/
theorem rebuild (D : Dual ε n x y) (w : A ⊗[K] A) : ∑ i, P ε ((1 ⊗ₜ[K] x i) * w) ⊗ₜ[K] y i = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    conv_rhs => rw [← hu, ← hv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, map_add, TensorProduct.add_tmul]
  | tmul u v =>
    conv_rhs => rw [← D.h1 v, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, P_tmul, mul_comm (x i), TensorProduct.smul_tmul]

theorem frob_eq (D : Dual ε n x y) {Δ : A →ₗ[K] A ⊗[K] A} (h : FrobRel Δ) (a : A) : Δ a = D0 K x y (P ε (Δ 1) * a) := by
  have hw : ∀ a, (a ⊗ₜ[K] 1) * Δ 1 = (1 ⊗ₜ[K] a) * Δ 1 := fun a => by
    have h1 := (h a 1).1
    have h2 := (h 1 a).2
    rw [mul_one] at h1
    rw [one_mul] at h2
    rw [← h1, h2, mul_comm]
  have h1 : Δ 1 = D0 K x y (P ε (Δ 1)) := by
    conv_lhs => rw [← rebuild D (Δ 1)]
    rw [D0_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw, P_mul, mul_comm]
  have h2 := (h a 1).1
  rw [mul_one] at h2
  rw [h2, mul_comm (P ε (Δ 1)), D0_mul, ← h1]

theorem param_unique (D : Dual ε n x y) {c c' : A} (h : ∀ a, D0 K x y (c * a) = D0 K x y (c' * a)) : c = c' := by
  have := congrArg (P ε) (h 1)
  rwa [mul_one, mul_one, D0_apply, D0_apply, P_mul, P_mul, P_cas D, mul_one, mul_one] at this

theorem pants (D : Dual ε n x y) {Δ : A →ₗ[K] A ⊗[K] A} (c : A) (h : ∀ a, Δ a = D0 K x y (c * a)) : Pants Δ := by
  refine ⟨fun a b => ⟨?_, ?_⟩, fun a => ?_, fun a => ?_⟩
  · rw [h, h, ← D0_mul]; congr 1; ring
  · rw [h, h, ← D0_mul' D]; congr 1; ring
  · have key : ∀ (b : A) (w : A ⊗[K] A), TensorProduct.comm K A A ((b ⊗ₜ[K] 1) * w) = (1 ⊗ₜ[K] b) * TensorProduct.comm K A A w := by
      intro b w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv, mul_add]
      | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [h, D0_apply, key, cas_swap D, cas_comm D]
  · have e1 : LinearMap.rTensor A Δ (Δ a) = ∑ j, D0 K x y (c * (c * a * x j)) ⊗ₜ[K] y j := by
      rw [h a, D0_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.rTensor_tmul, h]
    have e2 : LinearMap.lTensor A Δ (Δ a) = ∑ j, TensorProduct.assoc K A A A (D0 K x y (c * (c * a * x j)) ⊗ₜ[K] y j) := by
      have e3 : ∀ j, D0 K x y (c * (c * a * x j)) = ∑ i, (c * a * x i) ⊗ₜ[K] (y i * (c * x j)) := by
        intro j
        have : c * (c * a * x j) = (c * a) * (c * x j) := by ring
        rw [this, D0_mul' D, D0_sum, Finset.sum_mul]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [h a, D0_sum, map_sum]
      simp only [e3, TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.lTensor_tmul, h, D0_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; ring
    rw [e1, e2, map_sum]

theorem lid_mul (ε' : A →ₗ[K] K) (a : A) (w : A ⊗[K] A) :
    TensorProduct.lid K A (LinearMap.rTensor A ε' ((1 ⊗ₜ[K] a) * w)) = a * TensorProduct.lid K A (LinearMap.rTensor A ε' w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [mul_add, map_add, map_add, map_add, map_add, hu, hv, mul_add]
  | tmul u v =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, mul_smul_comm]

theorem lid_cas (D : Dual ε n x y) (u : A) :
    TensorProduct.lid K A (LinearMap.rTensor A (ε ∘ₗ LinearMap.mulLeft K u) (cas K x y)) = u := by
  rw [cas, map_sum, map_sum]
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact D.h1 u

theorem counit_iff (D : Dual ε n x y) (c : A) :
    (∃ ε' : A →ₗ[K] K, IsCounit ε' (D0 K x y ∘ₗ LinearMap.mulLeft K c)) ↔ IsUnit c := by
  constructor
  · rintro ⟨ε', h⟩
    have h1 := h 1
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, D0_right D, lid_mul] at h1
    exact IsUnit.of_mul_eq_one _ h1
  · intro hc
    obtain ⟨u, hu⟩ := hc.exists_right_inv
    refine ⟨ε ∘ₗ LinearMap.mulLeft K u, fun a => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, D0_right D, lid_mul, lid_cas D]
    calc c * a * u = (c * u) * a := by ring
      _ = a := by rw [hu, one_mul]

theorem handle (c a : A) : LinearMap.mul' K A (D0 K x y (c * a)) = c * (LinearMap.mul' K A (cas K x y)) * a := by
  have key : ∀ (b : A) (w : A ⊗[K] A), LinearMap.mul' K A ((b ⊗ₜ[K] 1) * w) = b * LinearMap.mul' K A w := by
    intro b w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [mul_add, map_add, map_add, hu, hv, mul_add]
    | tmul u v => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_assoc]
  rw [D0_apply, key]; ring

theorem frobenius [FiniteDimensional K A] (ε : A →ₗ[K] K) (hε : ∀ a, (∀ b, ε (a * b) = 0) → a = 0) :
    ∃ (Δ₀ : A →ₗ[K] A ⊗[K] A) (ω : A), IsCounit ε Δ₀ ∧
        (∀ Δ : A →ₗ[K] A ⊗[K] A, Pants Δ ↔ ∃! c : A, ∀ a, Δ a = Δ₀ (c * a)) ∧
        (∀ c : A, (∃ ε' : A →ₗ[K] K, IsCounit ε' (Δ₀ ∘ₗ LinearMap.mulLeft K c)) ↔ IsUnit c) ∧
        (∀ c a : A, LinearMap.mul' K A (Δ₀ (c * a)) = c * ω * a) ∧
        (∀ Δ : A →ₗ[K] A ⊗[K] A, FrobRel Δ → Pants Δ) := by
  obtain ⟨n, x, y, D⟩ := exists_dual ε hε
  refine ⟨D0 K x y, LinearMap.mul' K A (cas K x y), fun a => ?_, fun Δ => ⟨fun h => ?_, ?_⟩, counit_iff D, handle,
    fun Δ h => pants D _ (frob_eq D h)⟩
  · have := lid_cas D 1
    have e : ε ∘ₗ LinearMap.mulLeft K 1 = ε := by ext b; simp
    rw [e] at this
    rw [D0_right D, lid_mul, this, mul_one]
  · refine ⟨P ε (Δ 1), frob_eq D h.1, fun c hc => ?_⟩
    exact param_unique D fun a => by rw [← hc a, ← frob_eq D h.1 a]
  · rintro ⟨c, hc, -⟩
    exact pants D c hc

end Frob

theorem ground (K : Type u) [Field K] : ∃ Δ : K → (K →ₗ[K] K ⊗[K] K), (∀ c a, Δ c a = (c * a) ⊗ₜ[K] 1) ∧ (∀ c, Pants (Δ c)) ∧
      ∀ c c' : K, (∃ g : K ≃ₐ[K] K, ∀ a, TensorProduct.map (g : K →ₗ[K] K) (g : K →ₗ[K] K) (Δ c a) = Δ c' (g a)) ↔ c = c' := by
  have D : Dual (LinearMap.id : K →ₗ[K] K) 1 (fun _ => 1) (fun _ => 1) := ⟨fun a => by simp, fun a => by simp⟩
  let Δ : K → (K →ₗ[K] K ⊗[K] K) := fun c => D0 K (fun _ : Fin 1 => (1 : K)) (fun _ => 1) ∘ₗ LinearMap.mulLeft K c
  have hΔ : ∀ c a, Δ c a = (c * a) ⊗ₜ[K] 1 := fun c a => by
    change D0 K (fun _ : Fin 1 => (1 : K)) (fun _ => 1) (c * a) = _
    rw [D0_sum]; simp
  refine ⟨Δ, hΔ, fun c => pants D c fun a => rfl, fun c c' => ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg⟩
    have h1 := congrArg (LinearMap.mul' K K) (hg 1)
    have hgx : ∀ r : K, g r = r := fun r => g.commutes r
    rw [hΔ, hΔ, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply] at h1
    change g (c * 1) * g 1 = c' * g 1 * 1 at h1
    simpa [hgx] using h1
  · rintro rfl
    refine ⟨AlgEquiv.refl, fun a => ?_⟩
    rw [hΔ, hΔ, TensorProduct.map_tmul]
    rfl

end OMA.P111225

open OMA.P111225 in
theorem OMA.solution : type_of% @OMA.S_mo_111225.main :=
  ⟨fun K _ A _ _ _ ε hε => frobenius ε hε, fun K _ => ground K⟩
