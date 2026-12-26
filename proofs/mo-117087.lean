import OMAStatements.S_mo_117087

open OMA.S_mo_117087
open scoped LinearAlgebra.Projectivization

namespace OMA.P117087

/-! ### Points of finitely generated algebras and quotients by finite groups -/

section quotient

variable {k : Type} [Field k] [IsAlgClosed k]

theorem exists_point {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [hP : P.IsMaximal] :
    ∃ φ : A →ₐ[k] k, ∀ f ∈ P, φ f = 0 := by
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  have : Algebra.FiniteType k (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
  have hf : Module.Finite k (A ⧸ P) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ P)
  have hb : Function.Bijective (Algebra.ofId k (A ⧸ P)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ P)
  refine ⟨((AlgEquiv.ofBijective _ hb).symm : (A ⧸ P) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k P), fun f hf => ?_⟩
  have : Ideal.Quotient.mkₐ k P f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf
  rw [AlgHom.comp_apply, this, map_zero]

theorem isUnit_of_points {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (f : A)
    (h : ∀ φ : A →ₐ[k] k, φ f ≠ 0) : IsUnit f := by
  by_contra hf
  obtain ⟨P, hP, hfP⟩ := exists_max_ideal_of_mem_nonunits hf
  obtain ⟨φ, hφ⟩ := exists_point (k := k) P
  exact h φ (hφ f hfP)

theorem eq_of_points {A : Type} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {f g : A}
    (h : ∀ φ : A →ₐ[k] k, φ f = φ g) : f = g := by
  by_contra hne
  have h0 : f - g ≠ 0 := sub_ne_zero.2 hne
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hj : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out this Ideal.isPrime_bot.isRadical
  have hm : f - g ∈ (⊥ : Ideal A).jacobson := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro P ⟨-, hP⟩
    obtain ⟨φ, hφ⟩ := exists_point (k := k) P
    by_contra hmem
    obtain ⟨u, v, hv, huv⟩ := hP.exists_inv hmem
    have h1 := congrArg φ huv
    rw [map_add, map_mul, map_sub, h φ, sub_self, mul_zero, hφ v hv, add_zero, map_one] at h1
    exact zero_ne_one h1
  rw [hj, Ideal.mem_bot] at hm
  exact h0 hm

theorem quotient_affine {A : Type} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (Γ : Type) [Group Γ]
    [Finite Γ] [MulAction Γ (A →ₐ[k] k)] (h : ∀ γ : Γ, ∃ T : A →ₐ[k] A, ∀ φ : A →ₐ[k] k, φ.comp T = γ • φ) :
    ∃ S : Subalgebra k A, (∀ f, f ∈ S ↔ ∀ (γ : Γ) (φ : A →ₐ[k] k), (γ • φ) f = φ f) ∧ S.FG ∧
      (∀ χ : S →ₐ[k] k, ∃ φ : A →ₐ[k] k, φ.comp S.val = χ) ∧
      ∀ φ ψ : A →ₐ[k] k, φ.comp S.val = ψ.comp S.val ↔ ∃ γ : Γ, γ • φ = ψ := by
  choose T hT using h
  have hT' : ∀ (γ : Γ) (φ : A →ₐ[k] k) (f : A), φ (T γ f) = (γ • φ) f := fun γ φ f => by rw [← hT]; rfl
  let act : MulSemiringAction Γ A :=
    { smul := fun γ f => T γ⁻¹ f
      one_smul := fun f => eq_of_points (k := k) fun φ => by
        change φ (T 1⁻¹ f) = φ f
        rw [hT', inv_one, one_smul]
      mul_smul := fun γ δ f => eq_of_points (k := k) fun φ => by
        change φ (T (γ * δ)⁻¹ f) = φ (T γ⁻¹ (T δ⁻¹ f))
        rw [hT', hT', hT', mul_inv_rev, mul_smul]
      smul_zero := fun γ => map_zero (T γ⁻¹)
      smul_add := fun γ => map_add (T γ⁻¹)
      smul_one := fun γ => map_one (T γ⁻¹)
      smul_mul := fun γ => map_mul (T γ⁻¹) }
  have hs : ∀ (γ : Γ) (φ : A →ₐ[k] k) (f : A), φ (γ • f) = (γ⁻¹ • φ) f := fun γ φ f => hT' γ⁻¹ φ f
  have : SMulCommClass Γ k A := ⟨fun γ c f => map_smul (T γ⁻¹) c f⟩
  let S := FixedPoints.subalgebra k A Γ
  have hS : ∀ f, f ∈ S ↔ ∀ γ : Γ, γ • f = f := fun f => Iff.rfl
  have : Algebra.IsInvariant S A Γ := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hint : Algebra.IsIntegral S A := Algebra.IsInvariant.isIntegral S A Γ
  have : Algebra.FiniteType S A := Algebra.FiniteType.of_restrictScalars_finiteType k S A
  have : Module.Finite S A := Algebra.IsIntegral.finite
  have hval : ∀ (φ : A →ₐ[k] k) (s : S), (φ.comp S.val) s = φ s.1 := fun _ _ => rfl
  refine ⟨S, fun f => ?_, ?_, fun χ => ?_, fun φ ψ => ⟨fun hφψ => ?_, ?_⟩⟩
  · rw [hS]
    constructor
    · intro hf γ φ
      have := hs γ⁻¹ φ f
      rw [hf, inv_inv] at this
      exact this.symm
    · intro hf γ
      exact eq_of_points (k := k) fun φ => by rw [hs, hf]
  · rw [← Subalgebra.fg_top]
    exact fg_of_fg_of_fg k S A Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective
  · have hsurj : Function.Surjective χ := fun c => ⟨algebraMap k S c, χ.commutes c⟩
    have hmax : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective χ hsurj
    obtain ⟨P, hP, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := A) (RingHom.ker χ)
    obtain ⟨φ, hφ⟩ := exists_point (k := k) P
    refine ⟨φ, AlgHom.ext fun s => ?_⟩
    have h1 : s - algebraMap k S (χ s) ∈ RingHom.ker χ := by
      rw [RingHom.mem_ker, map_sub, χ.commutes]; exact sub_self _
    rw [hover.over, Ideal.mem_comap] at h1
    have h2 := hφ _ h1
    rw [map_sub, map_sub, sub_eq_zero] at h2
    rw [hval]
    refine h2.trans ?_
    exact φ.commutes (χ s)
  · have hφp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have hψp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
    have hu : (RingHom.ker φ).under S = (RingHom.ker ψ).under S := by
      ext s
      rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      have := DFunLike.congr_fun hφψ s
      rw [hval, hval] at this
      change φ s.1 = 0 ↔ ψ s.1 = 0
      rw [this]
    obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq S A Γ (RingHom.ker φ) (RingHom.ker ψ) hu
    refine ⟨γ, AlgHom.ext fun f => ?_⟩
    have h1 : f - algebraMap k A (ψ f) ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker, map_sub, ψ.commutes]; exact sub_self _
    rw [hγ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, RingHom.mem_ker, hs, inv_inv, map_sub, sub_eq_zero,
      AlgHom.commutes] at h1
    exact h1
  · rintro ⟨γ, rfl⟩
    refine AlgHom.ext fun s => ?_
    rw [hval, hval]
    have := hs γ⁻¹ φ s.1
    rw [inv_inv, (hS s.1).1 s.2] at this
    exact this

end quotient

/-! ### Determinants -/

section dets

variable {B : Type} [CommRing B]

abbrev br (a b c : Fin 3 → B) : B := Matrix.det (Matrix.of ![a, b, c])

def brx (a b c : Fin 3 → B) : B :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

theorem br_eq (a b c : Fin 3 → B) : br a b c = brx a b c := by
  rw [br, Matrix.det_fin_three, brx]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

abbrev dq (v : Fin 7 → Fin 3 → B) (i : Fin 7) : B := Matrix.det (Matrix.of fun r : Fin 6 => quad (v (i.succAbove r)))

theorem dot3 (c w : Fin 3 → B) : c ⬝ᵥ w = c 0 * w 0 + c 1 * w 1 + c 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem dot6 (c : Fin 6 → B) (w : Fin 3 → B) : c ⬝ᵥ quad w =
    c 0 * w 0 ^ 2 + c 1 * w 1 ^ 2 + c 2 * w 2 ^ 2 + c 3 * (w 1 * w 2) + c 4 * (w 0 * w 2) + c 5 * (w 0 * w 1) := by
  simp only [dotProduct, quad, Fin.sum_univ_six, Matrix.cons_val]

theorem mv3 (G : Matrix (Fin 3) (Fin 3) B) (w : Fin 3 → B) (j : Fin 3) :
    G.mulVec w j = G j 0 * w 0 + G j 1 * w 1 + G j 2 * w 2 := dot3 _ _

theorem ext3 {c d : Fin 3 → B} (h0 : c 0 = d 0) (h1 : c 1 = d 1) (h2 : c 2 = d 2) : c = d := by
  ext m; fin_cases m <;> assumption

theorem ext6 {c : Fin 6 → B} (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 0) (h3 : c 3 = 0) (h4 : c 4 = 0) (h5 : c 5 = 0) :
    c = 0 := by
  ext m; fin_cases m <;> assumption

variable {C : Type} [CommRing C] (f : B →+* C)

theorem frame_map (x : Fin 3 × Fin 2 → B) (i : Fin 7) : f ∘ frame x i = frame (f ∘ x) i := by
  fin_cases i <;> (apply ext3 <;> simp [frame])

theorem br_map (a b c : Fin 3 → B) : f (br a b c) = br (f ∘ a) (f ∘ b) (f ∘ c) := by
  rw [br_eq, br_eq]; simp [brx]

theorem quad_map (w : Fin 3 → B) (m : Fin 6) : f (quad w m) = quad (f ∘ w) m := by
  fin_cases m <;> simp [quad]

theorem dq_map (v : Fin 7 → Fin 3 → B) (i : Fin 7) : f (dq v i) = dq (fun j => f ∘ v j) i := by
  rw [dq, dq, RingHom.map_det]
  congr 1
  ext r c
  exact quad_map f _ _

theorem disc_map (x : Fin 3 × Fin 2 → B) : f (disc x) = disc (f ∘ x) := by
  have h1 : ∀ i j l, f (br (frame x i) (frame x j) (frame x l)) =
      br (frame (f ∘ x) i) (frame (f ∘ x) j) (frame (f ∘ x) l) := fun i j l => by
    rw [br_map, frame_map, frame_map, frame_map]
  have h2 : ∀ i, f (dq (frame x) i) = dq (frame (f ∘ x)) i := fun i => by
    rw [dq_map]; congr 1; funext j; exact frame_map f x j
  rw [disc, disc, map_mul, map_prod, map_prod]
  congr 1
  · exact Finset.prod_congr rfl fun t _ => h1 _ _ _
  · exact Finset.prod_congr rfl fun i _ => h2 i

end dets

section field

variable {k : Type} [Field k]

theorem det_ne_iff {n : ℕ} (M : Fin n → Fin n → k) :
    Matrix.det (Matrix.of M) ≠ 0 ↔ ∀ c : Fin n → k, (∀ r, c ⬝ᵥ M r = 0) → c = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h c hc
    by_contra h0
    refine h ⟨c, h0, funext fun r => ?_⟩
    rw [Matrix.mulVec, dotProduct_comm]; exact hc r
  · rintro h ⟨c, h0, hc⟩
    refine h0 (h c fun r => ?_)
    have := congrFun hc r
    rw [Matrix.mulVec, dotProduct_comm] at this; exact this

theorem br_ne_iff (a b c : Fin 3 → k) :
    br a b c ≠ 0 ↔ ∀ d : Fin 3 → k, d ⬝ᵥ a = 0 → d ⬝ᵥ b = 0 → d ⬝ᵥ c = 0 → d = 0 := by
  rw [br, det_ne_iff]
  constructor
  · intro h d h0 h1 h2
    refine h d fun r => ?_
    fin_cases r <;> assumption
  · intro h d hd
    exact h d (hd 0) (hd 1) (hd 2)

theorem dq_ne_iff (v : Fin 7 → Fin 3 → k) (i : Fin 7) :
    dq v i ≠ 0 ↔ ∀ c : Fin 6 → k, (∀ j, j ≠ i → c ⬝ᵥ quad (v j) = 0) → c = 0 := by
  rw [dq, det_ne_iff]
  constructor
  · intro h c hc
    exact h c fun r => hc _ (Fin.succAbove_ne i r)
  · intro h c hc
    refine h c fun j hj => ?_
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hc r

/-- General position for vectors. -/
structure Gen (v : Fin 7 → Fin 3 → k) : Prop where
  line : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → br (v i) (v j) (v l) ≠ 0
  conic : ∀ i, dq v i ≠ 0

theorem quad_smul (a : k) (w : Fin 3 → k) : quad (a • w) = a ^ 2 • quad w := by
  ext m; fin_cases m <;> simp [quad] <;> ring

theorem gen_iff (p : Fin 7 → ℙ k (Fin 3 → k)) (v : Fin 7 → Fin 3 → k) (hv : ∀ i, v i ≠ 0)
    (hp : ∀ i, p i = Projectivization.mk k (v i) (hv i)) : IsGeneral k p ↔ Gen v := by
  have hr : ∀ i, ∃ a : k, a ≠ 0 ∧ (p i).rep = a • v i := fun i => by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k (v i) (hv i)
    exact ⟨a, a.ne_zero, by rw [hp, ← ha]; rfl⟩
  choose a ha0 ha using hr
  have h3 : ∀ i (c : Fin 3 → k), c ⬝ᵥ (p i).rep = 0 ↔ c ⬝ᵥ v i = 0 := fun i c => by
    rw [ha, dotProduct_smul, smul_eq_zero, or_iff_right (ha0 i)]
  have h6 : ∀ i (c : Fin 6 → k), c ⬝ᵥ quad (p i).rep = 0 ↔ c ⬝ᵥ quad (v i) = 0 := fun i c => by
    rw [ha, quad_smul, dotProduct_smul, smul_eq_zero, or_iff_right (pow_ne_zero 2 (ha0 i))]
  constructor
  · intro h
    refine ⟨fun i j l hij hil hjl => (br_ne_iff _ _ _).2 fun d h1 h2 h4 => ?_, fun i => (dq_ne_iff _ _).2 fun c hc => ?_⟩
    · exact h.line i j l hij hil hjl d ((h3 _ _).2 h1) ((h3 _ _).2 h2) ((h3 _ _).2 h4)
    · exact h.conic i c fun j hj => (h6 _ _).2 (hc j hj)
  · intro h
    refine ⟨fun i j l hij hil hjl d h1 h2 h4 => ?_, fun i c hc => ?_⟩
    · exact (br_ne_iff _ _ _).1 (h.line i j l hij hil hjl) d ((h3 _ _).1 h1) ((h3 _ _).1 h2) ((h3 _ _).1 h4)
    · exact (dq_ne_iff _ _).1 (h.conic i) c fun j hj => (h6 _ _).1 (hc j hj)

theorem disc_ne_iff (x : Fin 3 × Fin 2 → k) : disc x ≠ 0 ↔ Gen (frame x) := by
  rw [disc, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ i j l, i < j → j < l → br (frame x i) (frame x j) (frame x l) ≠ 0 := fun i j l hij hjl =>
      h1 (i, j, l) (by simp [hij, hjl])
    refine ⟨fun i j l hij hil hjl => (br_ne_iff _ _ _).2 fun d e1 e2 e3 => ?_, fun i => h2 i (Finset.mem_univ i)⟩
    have key := fun i j l hij hjl => (br_ne_iff _ _ _).1 (h1' i j l hij hjl) d
    rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hil with b | b <;>
      rcases lt_or_gt_of_ne hjl with c | c
    · exact key i j l a c e1 e2 e3
    · exact key i l j b c e1 e3 e2
    · exact absurd (a.trans c) (not_lt.2 b.le)
    · exact key l i j b a e3 e1 e2
    · exact key j i l a b e2 e1 e3
    · exact absurd (b.trans c) (not_lt.2 a.le)
    · exact key j l i c b e2 e3 e1
    · exact key l j i c a e3 e2 e1
  · intro h
    refine ⟨fun t ht => ?_, fun i _ => h.conic i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact h.line _ _ _ ht.1.ne (ht.1.trans ht.2).ne ht.2.ne

theorem frame_ne_zero (x : Fin 3 × Fin 2 → k) (i : Fin 7) : frame x i ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases i <;> simp [frame] at h0 h1 h2

/-! ### Projective transformations -/

theorem line_smul (G : Matrix (Fin 3) (Fin 3) k) (hG : G.det ≠ 0) (a b c : Fin 3 → k) (h : br a b c ≠ 0) :
    br (G.mulVec a) (G.mulVec b) (G.mulVec c) ≠ 0 := by
  have : br (G.mulVec a) (G.mulVec b) (G.mulVec c) = G.det * br a b c := by
    rw [br_eq, br_eq, Matrix.det_fin_three]
    simp only [brx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [this]; exact mul_ne_zero hG h

theorem gen_smul (G : Matrix (Fin 3) (Fin 3) k) (hG : G.det ≠ 0) (v : Fin 7 → Fin 3 → k) (h : Gen v) :
    Gen fun i => G.mulVec (v i) := by
  refine ⟨fun i j l hij hil hjl => line_smul G hG _ _ _ (h.line i j l hij hil hjl), fun i => ?_⟩
  rw [dq_ne_iff]
  intro c hc
  have hG0 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.2 hG)
  -- the conic composed with the transformation
  let Q : (Fin 3 → k) → k := fun w => c ⬝ᵥ quad w
  let g : Fin 3 → Fin 3 → k := fun j i => G i j
  let c' : Fin 6 → k := ![Q (g 0), Q (g 1), Q (g 2), Q (g 1 + g 2) - Q (g 1) - Q (g 2), Q (g 0 + g 2) - Q (g 0) - Q (g 2),
    Q (g 0 + g 1) - Q (g 0) - Q (g 1)]
  have h1 : ∀ w, c' ⬝ᵥ quad w = c ⬝ᵥ quad (G.mulVec w) := by
    intro w
    rw [dot6, dot6]
    simp only [c', Q, g, dot6, Matrix.cons_val, Pi.add_apply, mv3]
    ring
  have h2 : c' = 0 := (dq_ne_iff _ _).1 (h.conic i) c' fun j hj => by rw [h1]; exact hc j hj
  have h3 : ∀ w, c ⬝ᵥ quad w = 0 := by
    intro w
    have := h1 (G⁻¹.mulVec w)
    rw [h2, zero_dotProduct, Matrix.mulVec_mulVec, hG0, Matrix.one_mulVec] at this
    exact this.symm
  have e0 := h3 ![1, 0, 0]
  have e1 := h3 ![0, 1, 0]
  have e2 := h3 ![0, 0, 1]
  have e3 := h3 ![0, 1, 1]
  have e4 := h3 ![1, 0, 1]
  have e5 := h3 ![1, 1, 0]
  simp only [dot6, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
  refine ext6 ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination e0
  · linear_combination e1
  · linear_combination e2
  · linear_combination e3 - e1 - e2
  · linear_combination e4 - e0 - e2
  · linear_combination e5 - e0 - e1

theorem gen_scale (v w : Fin 7 → Fin 3 → k) (u : Fin 7 → k) (h : ∀ i, v i = u i • w i) (hv : Gen v) :
    Gen w := by
  refine ⟨fun i j l hij hil hjl => (br_ne_iff _ _ _).2 fun d h1 h2 h3 => ?_, fun i => (dq_ne_iff _ _).2 fun c hc => ?_⟩
  · refine (br_ne_iff _ _ _).1 (hv.line i j l hij hil hjl) d ?_ ?_ ?_ <;> rw [h, dotProduct_smul]
    · rw [h1, smul_zero]
    · rw [h2, smul_zero]
    · rw [h3, smul_zero]
  · refine (dq_ne_iff _ _).1 (hv.conic i) c fun j hj => ?_
    rw [h, quad_smul, dotProduct_smul, hc j hj, smul_zero]

end field

/-- Numerators of the normalized coordinates of seven vectors. -/
def numer {B : Type} [CommRing B] (v : Fin 7 → Fin 3 → B) (a : Fin 3 × Fin 2) : B :=
  ![br (v ⟨a.1 + 4, by omega⟩) (v 1) (v 2), br (v 0) (v ⟨a.1 + 4, by omega⟩) (v 2)] a.2 * br (v 0) (v 1) (v 3)

/-- Denominators of the normalized coordinates of seven vectors. -/
def denom {B : Type} [CommRing B] (v : Fin 7 → Fin 3 → B) (a : Fin 3 × Fin 2) : B :=
  ![br (v 3) (v 1) (v 2), br (v 0) (v 3) (v 2)] a.2 * br (v 0) (v 1) (v ⟨a.1 + 4, by omega⟩)

theorem numer_map {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (v : Fin 7 → Fin 3 → B) (a : Fin 3 × Fin 2) :
    f (numer v a) = numer (fun i => f ∘ v i) a := by
  obtain ⟨m, e⟩ := a
  fin_cases e
  · change f (br _ _ _ * br _ _ _) = br _ _ _ * br _ _ _
    rw [map_mul, br_map, br_map]
  · change f (br _ _ _ * br _ _ _) = br _ _ _ * br _ _ _
    rw [map_mul, br_map, br_map]

theorem denom_map {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (v : Fin 7 → Fin 3 → B) (a : Fin 3 × Fin 2) :
    f (denom v a) = denom (fun i => f ∘ v i) a := by
  obtain ⟨m, e⟩ := a
  fin_cases e
  · change f (br _ _ _ * br _ _ _) = br _ _ _ * br _ _ _
    rw [map_mul, br_map, br_map]
  · change f (br _ _ _ * br _ _ _) = br _ _ _ * br _ _ _
    rw [map_mul, br_map, br_map]

section normal

variable {k : Type} [Field k]

/-- The normalized coordinates. -/
def nx (v : Fin 7 → Fin 3 → k) (a : Fin 3 × Fin 2) : k := numer v a / denom v a

theorem denom_ne (v : Fin 7 → Fin 3 → k) (hv : Gen v) (a : Fin 3 × Fin 2) : denom v a ≠ 0 := by
  obtain ⟨m, e⟩ := a
  have hm : ∀ j : Fin 7, j.val < 4 → j ≠ ⟨m.val + 4, by omega⟩ := fun j hj h => by
    have := congrArg Fin.val h
    simp only at this
    omega
  have h1 : br (v 0) (v 1) (v ⟨m.val + 4, by omega⟩) ≠ 0 :=
    hv.line _ _ _ (by decide) (hm 0 (by decide)) (hm 1 (by decide))
  fin_cases e
  · exact mul_ne_zero (hv.line 3 1 2 (by decide) (by decide) (by decide)) h1
  · exact mul_ne_zero (hv.line 0 3 2 (by decide) (by decide) (by decide)) h1

theorem frame_big (x : Fin 3 × Fin 2 → k) (m : Fin 3) :
    frame x ⟨m.val + 4, by omega⟩ = ![x (m, 0), x (m, 1), 1] := by
  fin_cases m <;> rfl

theorem seven_cases {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h : ∀ m : Fin 3, P ⟨m.val + 4, by omega⟩) (i : Fin 7) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h 0
  · exact h 1
  · exact h 2

theorem normalize (v : Fin 7 → Fin 3 → k) (hv : Gen v) : ∃ G : Matrix (Fin 3) (Fin 3) k, G.det ≠ 0 ∧
    ∃ u : Fin 7 → k, (∀ i, u i ≠ 0) ∧ ∀ i, G.mulVec (v i) = u i • frame (nx v) i := by
  have n0 : br (v 3) (v 1) (v 2) ≠ 0 := hv.line 3 1 2 (by decide) (by decide) (by decide)
  have n1 : br (v 0) (v 3) (v 2) ≠ 0 := hv.line 0 3 2 (by decide) (by decide) (by decide)
  have n2 : br (v 0) (v 1) (v 3) ≠ 0 := hv.line 0 1 3 (by decide) (by decide) (by decide)
  have n3 : br (v 0) (v 1) (v 2) ≠ 0 := hv.line 0 1 2 (by decide) (by decide) (by decide)
  have nm : ∀ m : Fin 3, br (v 0) (v 1) (v ⟨m.val + 4, by omega⟩) ≠ 0 := fun m => by
    have hm : ∀ j : Fin 7, j.val < 4 → j ≠ ⟨m.val + 4, by omega⟩ := fun j hj h => by
      have := congrArg Fin.val h
      simp only at this
      omega
    exact hv.line _ _ _ (by decide) (hm 0 (by decide)) (hm 1 (by decide))
  let e : Fin 3 → Fin 3 → k := fun j => Pi.single j 1
  let G : Matrix (Fin 3) (Fin 3) k := Matrix.of
    ![fun j => br (e j) (v 1) (v 2) / br (v 3) (v 1) (v 2), fun j => br (v 0) (e j) (v 2) / br (v 0) (v 3) (v 2),
      fun j => br (v 0) (v 1) (e j) / br (v 0) (v 1) (v 3)]
  have hGw : ∀ w, G.mulVec w = ![br w (v 1) (v 2) / br (v 3) (v 1) (v 2), br (v 0) w (v 2) / br (v 0) (v 3) (v 2),
      br (v 0) (v 1) w / br (v 0) (v 1) (v 3)] := by
    intro w
    apply ext3
    · simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
      generalize br (v 3) (v 1) (v 2) = D
      simp only [br_eq, brx, e, Pi.single_apply]
      simp
      ring
    · simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
      generalize br (v 0) (v 3) (v 2) = D
      simp only [br_eq, brx, e, Pi.single_apply]
      simp
      ring
    · simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
      generalize br (v 0) (v 1) (v 3) = D
      simp only [br_eq, brx, e, Pi.single_apply]
      simp
      ring
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨d, hd0, hd⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [hGw] at hd
    have a0 : br d (v 1) (v 2) = 0 := (div_eq_zero_iff.1 (congrFun hd 0)).resolve_right n0
    have a1 : br (v 0) d (v 2) = 0 := (div_eq_zero_iff.1 (congrFun hd 1)).resolve_right n1
    have a2 : br (v 0) (v 1) d = 0 := (div_eq_zero_iff.1 (congrFun hd 2)).resolve_right n2
    have cr : ∀ j, br (v 0) (v 1) (v 2) * d j =
        br d (v 1) (v 2) * v 0 j + br (v 0) d (v 2) * v 1 j + br (v 0) (v 1) d * v 2 j := by
      intro j
      rw [br_eq, br_eq, br_eq, br_eq]
      fin_cases j <;> simp only [brx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
    refine hd0 (funext fun j => ?_)
    have := cr j
    rw [a0, a1, a2, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left n3
  have rep1 : ∀ a b : Fin 3 → k, br a a b = 0 := fun a b => by rw [br_eq, brx]; ring
  have rep2 : ∀ a b : Fin 3 → k, br a b a = 0 := fun a b => by rw [br_eq, brx]; ring
  have rep3 : ∀ a b : Fin 3 → k, br b a a = 0 := fun a b => by rw [br_eq, brx]; ring
  refine ⟨G, hdet, fun i => if i = 0 then br (v 0) (v 1) (v 2) / br (v 3) (v 1) (v 2) else
    if i = 1 then br (v 0) (v 1) (v 2) / br (v 0) (v 3) (v 2) else
    if i = 2 then br (v 0) (v 1) (v 2) / br (v 0) (v 1) (v 3) else
    if i = 3 then 1 else br (v 0) (v 1) (v i) / br (v 0) (v 1) (v 3), ?_, ?_⟩
  · refine seven_cases ?_ ?_ ?_ ?_ ?_
    · exact div_ne_zero n3 n0
    · exact div_ne_zero n3 n1
    · exact div_ne_zero n3 n2
    · exact one_ne_zero
    · intro m
      have := div_ne_zero (nm m) n2
      fin_cases m <;> exact this
  · refine seven_cases ?_ ?_ ?_ ?_ ?_
    · rw [hGw, rep1, rep2]
      apply ext3 <;> simp [frame]
    · rw [hGw, rep1, rep3]
      apply ext3 <;> simp [frame]
    · rw [hGw, rep2, rep3]
      apply ext3 <;> simp [frame]
    · rw [hGw, div_self n0, div_self n1, div_self n2]
      apply ext3 <;> simp [frame]
    · intro m
      have hu : (if (⟨m.val + 4, by omega⟩ : Fin 7) = 0 then br (v 0) (v 1) (v 2) / br (v 3) (v 1) (v 2) else
          if (⟨m.val + 4, by omega⟩ : Fin 7) = 1 then br (v 0) (v 1) (v 2) / br (v 0) (v 3) (v 2) else
          if (⟨m.val + 4, by omega⟩ : Fin 7) = 2 then br (v 0) (v 1) (v 2) / br (v 0) (v 1) (v 3) else
          if (⟨m.val + 4, by omega⟩ : Fin 7) = 3 then 1 else
            br (v 0) (v 1) (v ⟨m.val + 4, by omega⟩) / br (v 0) (v 1) (v 3)) =
          br (v 0) (v 1) (v ⟨m.val + 4, by omega⟩) / br (v 0) (v 1) (v 3) := by
        fin_cases m <;> rfl
      have hx0 : nx v (m, 0) = br (v ⟨m.val + 4, by omega⟩) (v 1) (v 2) * br (v 0) (v 1) (v 3) /
          (br (v 3) (v 1) (v 2) * br (v 0) (v 1) (v ⟨m.val + 4, by omega⟩)) := rfl
      have hx1 : nx v (m, 1) = br (v 0) (v ⟨m.val + 4, by omega⟩) (v 2) * br (v 0) (v 1) (v 3) /
          (br (v 0) (v 3) (v 2) * br (v 0) (v 1) (v ⟨m.val + 4, by omega⟩)) := rfl
      have h4 := nm m
      rw [hGw]
      beta_reduce
      rw [hu, frame_big, hx0, hx1]
      generalize br (v 0) (v 1) (v ⟨m.val + 4, by omega⟩) = r0 at h4 ⊢
      generalize br (v ⟨m.val + 4, by omega⟩) (v 1) (v 2) = r1
      generalize br (v 0) (v ⟨m.val + 4, by omega⟩) (v 2) = r2
      generalize br (v 3) (v 1) (v 2) = s0 at n0 ⊢
      generalize br (v 0) (v 3) (v 2) = s1 at n1 ⊢
      generalize br (v 0) (v 1) (v 3) = s2 at n2 ⊢
      apply ext3
      · change r1 / s0 = r0 / s2 * (r1 * s2 / (s0 * r0))
        field_simp
      · change r2 / s1 = r0 / s2 * (r2 * s2 / (s1 * r0))
        field_simp
      · change r0 / s2 = r0 / s2 * 1
        rw [mul_one]

theorem frame_unique (x y : Fin 3 × Fin 2 → k) (G : Matrix (Fin 3) (Fin 3) k) (u : Fin 7 → k) (hu : ∀ i, u i ≠ 0)
    (h : ∀ i, G.mulVec (frame x i) = u i • frame y i) : x = y := by
  have e : ∀ i j, G j 0 * frame x i 0 + G j 1 * frame x i 1 + G j 2 * frame x i 2 = u i * frame y i j := by
    intro i j
    have := congrFun (h i) j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have a00 := e 0 0
  have a01 := e 0 1
  have a02 := e 0 2
  have a10 := e 1 0
  have a11 := e 1 1
  have a12 := e 1 2
  have a20 := e 2 0
  have a21 := e 2 1
  have a22 := e 2 2
  have a30 := e 3 0
  have a31 := e 3 1
  have a32 := e 3 2
  simp only [frame, Matrix.cons_val] at a00 a01 a02 a10 a11 a12 a20 a21 a22 a30 a31 a32
  have key : ∀ m : Fin 3, x (m, 0) = y (m, 0) ∧ x (m, 1) = y (m, 1) := by
    intro m
    have b0 := e ⟨m.val + 4, by omega⟩ 0
    have b1 := e ⟨m.val + 4, by omega⟩ 1
    have b2 := e ⟨m.val + 4, by omega⟩ 2
    rw [frame_big, frame_big] at b0 b1 b2
    simp only [Matrix.cons_val] at b0 b1 b2
    generalize u ⟨m.val + 4, by omega⟩ = t at b0 b1 b2
    have h3 := hu 3
    have g01 : G 0 1 = 0 := by linear_combination a10
    have g02 : G 0 2 = 0 := by linear_combination a20
    have g10 : G 1 0 = 0 := by linear_combination a01
    have g12 : G 1 2 = 0 := by linear_combination a21
    have g20 : G 2 0 = 0 := by linear_combination a02
    have g21 : G 2 1 = 0 := by linear_combination a12
    have g00 : G 0 0 = u 3 := by linear_combination a30 - g01 - g02
    have g11 : G 1 1 = u 3 := by linear_combination a31 - g10 - g12
    have g22 : G 2 2 = u 3 := by linear_combination a32 - g20 - g21
    rw [g20, g21, g22] at b2
    have ht : t = u 3 := by linear_combination -b2
    rw [g00, g01, g02, ht] at b0
    rw [g10, g11, g12, ht] at b1
    exact ⟨mul_left_cancel₀ h3 (by linear_combination b0), mul_left_cancel₀ h3 (by linear_combination b1)⟩
  funext ⟨m, j⟩
  fin_cases j
  · exact (key m).1
  · exact (key m).2

/-! ### Configurations and coordinates -/

/-- The configuration with given coordinates. -/
def cfg (x : Fin 3 × Fin 2 → k) (hx : disc x ≠ 0) : Config k :=
  ⟨fun i => Projectivization.mk k (frame x i) (frame_ne_zero x i),
    (gen_iff _ (frame x) (frame_ne_zero x) fun _ => rfl).2 ((disc_ne_iff x).1 hx)⟩

theorem disc_nx (v : Fin 7 → Fin 3 → k) (hv : Gen v) : disc (nx v) ≠ 0 := by
  obtain ⟨G, hG, u, hu, h⟩ := normalize v hv
  exact (disc_ne_iff _).2 (gen_scale _ _ u h (gen_smul G hG v hv))

theorem class_eq (c : Config k) (v : Fin 7 → Fin 3 → k) (hv0 : ∀ i, v i ≠ 0)
    (hc : ∀ i, c.1 i = Projectivization.mk k (v i) (hv0 i)) (hv : Gen v) :
    (Quotient.mk _ c : Moduli k) = Quotient.mk _ (cfg (nx v) (disc_nx v hv)) := by
  obtain ⟨G, hG, u, hu, h⟩ := normalize v hv
  refine Quotient.sound ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero G hG, fun i => ?_⟩
  rw [hc, Projectivization.smul_mk]
  change Projectivization.mk k (frame (nx v) i) _ = _
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(u i)⁻¹, ?_⟩
  change (u i)⁻¹ • G.mulVec (v i) = _
  rw [h, smul_smul, inv_mul_cancel₀ (hu i), one_smul]

theorem cfg_inj (x y : Fin 3 × Fin 2 → k) (hx : disc x ≠ 0) (hy : disc y ≠ 0)
    (h : (Quotient.mk _ (cfg x hx) : Moduli k) = Quotient.mk _ (cfg y hy)) : x = y := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  have h1 : ∀ i, ∃ a : k, a ≠ 0 ∧ (g : Matrix (Fin 3) (Fin 3) k).mulVec (frame x i) = a • frame y i := by
    intro i
    have h2 := hg i
    change Projectivization.mk k (frame y i) _ = g • Projectivization.mk k (frame x i) _ at h2
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at h2
    obtain ⟨a, ha⟩ := h2
    refine ⟨(a : k)⁻¹, inv_ne_zero a.ne_zero, ?_⟩
    rw [← ha]
    change _ = (a : k)⁻¹ • ((a : k) • (g : Matrix (Fin 3) (Fin 3) k).mulVec (frame x i))
    rw [smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul]
  choose u hu h3 using h1
  exact frame_unique x y _ u hu h3

end normal

/-! ### The coordinate ring -/

section ring

variable {k : Type} [Field k]

theorem brZ : ∀ i j l : Fin 7, i < j → j < l → ∃ x : Fin 3 × Fin 2 → Fin 2,
    brx (frame (fun a => ((x a).val : ℤ)) i) (frame (fun a => ((x a).val : ℤ)) j) (frame (fun a => ((x a).val : ℤ)) l) = 1 ∨
    brx (frame (fun a => ((x a).val : ℤ)) i) (frame (fun a => ((x a).val : ℤ)) j) (frame (fun a => ((x a).val : ℤ)) l) =
      -1 := by
  decide +kernel

theorem conic_witness (t : k) (h0 : t ≠ 0) (h1 : t - 1 ≠ 0) (i : Fin 7) : ∃ x : Fin 3 × Fin 2 → k,
    ∀ c : Fin 6 → k, (∀ j, j ≠ i → c ⬝ᵥ quad (frame x j) = 0) → c = 0 := by
  fin_cases i
  · refine ⟨fun a => ![![1, 0], ![t, 0], ![t, 1]] a.1 a.2, fun c h => ?_⟩
    have h1' := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    simp only [dot6, frame, Matrix.cons_val] at h1' h2 h3 h4 h5 h6
    have c1 : c 1 = 0 := by linear_combination h1'
    have c2 : c 2 = 0 := by linear_combination h2
    have c0 : c 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : t * (t - 1) * c 0 = 0)).resolve_left (mul_ne_zero h0 h1)
      linear_combination h5 - t * h4 - (1 - t) * c2
    have c4 : c 4 = 0 := by linear_combination h4 - c0 - c2
    have c5 : c 5 = 0 := by
      refine (mul_eq_zero.1 (?_ : (t - 1) * c 5 = 0)).resolve_left h1
      linear_combination h6 - h3 - (t ^ 2 - 1) * c0 - (t - 1) * c4
    exact ext6 c0 c1 c2 (by linear_combination h3 - c0 - c1 - c2 - c4 - c5) c4 c5
  · refine ⟨fun a => ![![0, 1], ![0, t], ![1, t]] a.1 a.2, fun c h => ?_⟩
    have h1' := h 0 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    simp only [dot6, frame, Matrix.cons_val] at h1' h2 h3 h4 h5 h6
    have c0 : c 0 = 0 := by linear_combination h1'
    have c2 : c 2 = 0 := by linear_combination h2
    have c1 : c 1 = 0 := by
      refine (mul_eq_zero.1 (?_ : t * (t - 1) * c 1 = 0)).resolve_left (mul_ne_zero h0 h1)
      linear_combination h5 - t * h4 - (1 - t) * c2
    have c3 : c 3 = 0 := by linear_combination h4 - c1 - c2
    have c5 : c 5 = 0 := by
      refine (mul_eq_zero.1 (?_ : (t - 1) * c 5 = 0)).resolve_left h1
      linear_combination h6 - h3 - (t ^ 2 - 1) * c1 - (t - 1) * c3
    exact ext6 c0 c1 c2 c3 (by linear_combination h3 - c0 - c1 - c2 - c3 - c5) c5
  · refine ⟨fun a => ![![0, 0], ![0, 1], ![1, 0]] a.1 a.2, fun c h => ?_⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    simp [dot6, frame] at h0 h1 h3 h4 h5 h6
    refine ext6 ?_ ?_ ?_ ?_ ?_ ?_
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h4
    · linear_combination (-1) * h1 + (-1) * h4 + (1) * h5
    · linear_combination (-1) * h0 + (-1) * h4 + (1) * h6
    · linear_combination (1) * h3 + (1) * h4 + (-1) * h5 + (-1) * h6
  · refine ⟨fun a => ![![0, 1], ![1, 0], ![1, 1]] a.1 a.2, fun c h => ?_⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    simp [dot6, frame] at h0 h1 h2 h4 h5 h6
    refine ext6 ?_ ?_ ?_ ?_ ?_ ?_
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h2
    · linear_combination (-1) * h1 + (-1) * h2 + (1) * h4
    · linear_combination (-1) * h0 + (-1) * h2 + (1) * h5
    · linear_combination (1) * h2 + (-1) * h4 + (-1) * h5 + (1) * h6
  · refine ⟨fun a => ![![0, 0], ![0, 1], ![1, 0]] a.1 a.2, fun c h => ?_⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    simp [dot6, frame] at h0 h1 h2 h3 h5 h6
    refine ext6 ?_ ?_ ?_ ?_ ?_ ?_
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h2
    · linear_combination (-1) * h1 + (-1) * h2 + (1) * h5
    · linear_combination (-1) * h0 + (-1) * h2 + (1) * h6
    · linear_combination (1) * h2 + (1) * h3 + (-1) * h5 + (-1) * h6
  · refine ⟨fun a => ![![0, 1], ![0, 0], ![1, 0]] a.1 a.2, fun c h => ?_⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h6 := h 6 (by decide)
    simp [dot6, frame] at h0 h1 h2 h3 h4 h6
    refine ext6 ?_ ?_ ?_ ?_ ?_ ?_
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h2
    · linear_combination (-1) * h1 + (-1) * h2 + (1) * h4
    · linear_combination (-1) * h0 + (-1) * h2 + (1) * h6
    · linear_combination (1) * h2 + (1) * h3 + (-1) * h4 + (-1) * h6
  · refine ⟨fun a => ![![0, 1], ![1, 0], ![0, 0]] a.1 a.2, fun c h => ?_⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    simp [dot6, frame] at h0 h1 h2 h3 h4 h5
    refine ext6 ?_ ?_ ?_ ?_ ?_ ?_
    · linear_combination (1) * h0
    · linear_combination (1) * h1
    · linear_combination (1) * h2
    · linear_combination (-1) * h1 + (-1) * h2 + (1) * h4
    · linear_combination (-1) * h0 + (-1) * h2 + (1) * h5
    · linear_combination (1) * h2 + (1) * h3 + (-1) * h4 + (-1) * h5

variable (k) in
theorem disc_X_ne [Infinite k] : disc (MvPolynomial.X : Fin 3 × Fin 2 → MvPolynomial (Fin 3 × Fin 2) k) ≠ 0 := by
  have hev : ∀ x : Fin 3 × Fin 2 → k, (MvPolynomial.eval x : MvPolynomial (Fin 3 × Fin 2) k →+* k) ∘ MvPolynomial.X = x :=
    fun x => funext fun a => MvPolynomial.eval_X a
  rw [disc, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨i, j, l⟩ ht hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨x, hx⟩ := brZ i j l ht.1 ht.2
    have h1 := congrArg (MvPolynomial.eval fun a => ((x a).val : k)) hz
    change MvPolynomial.eval _ (br _ _ _) = _ at h1
    rw [br_map, frame_map, frame_map, frame_map, hev, map_zero] at h1
    have h2 : (Int.castRingHom k) ∘ (fun a => ((x a).val : ℤ)) = fun a => ((x a).val : k) := by funext a; simp
    rw [← h2, ← frame_map, ← frame_map, ← frame_map, ← br_map, br_eq] at h1
    rcases hx with hx | hx <;> rw [hx] at h1 <;> simp at h1
  · intro i _ hz
    classical
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    obtain ⟨x, hx⟩ := conic_witness t ht.1 (sub_ne_zero.2 ht.2) i
    have h1 := congrArg (MvPolynomial.eval x) hz
    change MvPolynomial.eval _ (dq _ _) = _ at h1
    rw [dq_map, map_zero] at h1
    refine (dq_ne_iff _ i).2 hx (Eq.trans ?_ h1)
    congr 1
    funext j
    rw [frame_map, hev]

theorem comp_X (φ : CoordRing k →ₐ[k] k) : (φ : CoordRing k →+* k) ∘ (fun a => algebraMap (MvPolynomial (Fin 3 × Fin 2) k)
    (CoordRing k) (MvPolynomial.X a)) = coord φ := rfl

theorem disc_coord (φ : CoordRing k →ₐ[k] k) : disc (coord φ) ≠ 0 := by
  have h1 : IsUnit (algebraMap (MvPolynomial (Fin 3 × Fin 2) k) (CoordRing k) (disc MvPolynomial.X)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have h2 := (h1.map (φ : CoordRing k →+* k)).ne_zero
  rw [disc_map, disc_map] at h2
  exact h2

/-- Algebra homomorphisms from the coordinate ring are given by the images of the coordinates. -/
theorem exists_hom {A : Type} [CommRing A] [Algebra k A] (y : Fin 3 × Fin 2 → A) (hy : IsUnit (disc y)) :
    ∃ T : CoordRing k →ₐ[k] A, ∀ a, T (algebraMap (MvPolynomial (Fin 3 × Fin 2) k) (CoordRing k) (MvPolynomial.X a)) = y a := by
  have h1 : IsUnit ((MvPolynomial.aeval y : MvPolynomial (Fin 3 × Fin 2) k →ₐ[k] A) (disc MvPolynomial.X)) := by
    have : (MvPolynomial.aeval y : MvPolynomial (Fin 3 × Fin 2) k →ₐ[k] A) (disc MvPolynomial.X) = disc y := by
      have h2 := disc_map ((MvPolynomial.aeval y : MvPolynomial (Fin 3 × Fin 2) k →ₐ[k] A) :
        MvPolynomial (Fin 3 × Fin 2) k →+* A) MvPolynomial.X
      refine h2.trans (congrArg disc (funext fun a => ?_))
      exact MvPolynomial.aeval_X y a
    rw [this]; exact hy
  refine ⟨IsLocalization.Away.liftAlgHom (disc MvPolynomial.X) h1, fun a => ?_⟩
  rw [IsLocalization.Away.liftAlgHom_apply]
  refine (IsLocalization.Away.lift_eq _ _ _).trans ?_
  exact MvPolynomial.aeval_X y a

theorem coord_inj {φ ψ : CoordRing k →ₐ[k] k} (h : coord φ = coord ψ) : φ = ψ := by
  apply Localization.algHom_ext
  apply MvPolynomial.algHom_ext
  intro a
  exact congrFun h a

noncomputable def ptFun (φ : CoordRing k →ₐ[k] k) : Moduli k := Quotient.mk _ (cfg (coord φ) (disc_coord φ))

theorem ptFun_eq (φ : CoordRing k →ₐ[k] k) (x : Fin 3 × Fin 2 → k) (h : coord φ = x) (hx : disc x ≠ 0) :
    ptFun φ = Quotient.mk _ (cfg x hx) := by
  subst h; rfl

theorem pt_bij : Function.Bijective (ptFun (k := k)) := by
  constructor
  · intro φ ψ h
    exact coord_inj (cfg_inj _ _ _ _ h)
  · rintro ⟨c⟩
    have hv0 : ∀ i, (c.1 i).rep ≠ 0 := fun i => Projectivization.rep_nonzero _
    have hc : ∀ i, c.1 i = Projectivization.mk k (c.1 i).rep (hv0 i) := fun i => (Projectivization.mk_rep _).symm
    have hv := (gen_iff c.1 _ hv0 hc).1 c.2
    obtain ⟨φ, hφ⟩ := exists_hom (k := k) (A := k) (nx fun i => (c.1 i).rep) (isUnit_iff_ne_zero.2 (disc_nx _ hv))
    exact ⟨φ, (ptFun_eq φ _ (funext hφ) (disc_nx _ hv)).trans (class_eq c _ hv0 hc hv).symm⟩

theorem gen_perm (v : Fin 7 → Fin 3 → k) (hv : Gen v) (σ : Equiv.Perm (Fin 7)) : Gen fun i => v (σ i) := by
  refine ⟨fun i j l hij hil hjl => hv.line _ _ _ (σ.injective.ne hij) (σ.injective.ne hil) (σ.injective.ne hjl), fun i => ?_⟩
  rw [dq_ne_iff]
  intro c hc
  refine (dq_ne_iff _ _).1 (hv.conic (σ i)) c fun j hj => ?_
  have := hc (σ.symm j) fun h => hj (by rw [← h, Equiv.apply_symm_apply])
  rwa [Equiv.apply_symm_apply] at this

theorem perm_class (σ : Equiv.Perm (Fin 7)) (x : Fin 3 × Fin 2 → k) (hx : disc x ≠ 0)
    (hg : Gen fun i => frame x (σ⁻¹ i)) :
    σ • (Quotient.mk _ (cfg x hx) : Moduli k) = Quotient.mk _ (cfg (nx fun i => frame x (σ⁻¹ i)) (disc_nx _ hg)) := by
  let c : Config k := ⟨fun i => (cfg x hx).1 (σ⁻¹ i),
    (gen_iff _ (fun i => frame x (σ⁻¹ i)) (fun i => frame_ne_zero _ _) fun _ => rfl).2 hg⟩
  have h1 : σ • (Quotient.mk _ (cfg x hx) : Moduli k) = Quotient.mk _ c := rfl
  rw [h1]
  exact class_eq c (fun i => frame x (σ⁻¹ i)) (fun i => frame_ne_zero _ _) (fun _ => rfl) hg

theorem perm_regular [IsAlgClosed k] [Algebra.FiniteType k (CoordRing k)] (σ : Equiv.Perm (Fin 7)) :
    ∃ T : CoordRing k →ₐ[k] CoordRing k, ∀ φ, ptFun (φ.comp T) = σ • ptFun φ := by
  let X' : Fin 3 × Fin 2 → CoordRing k := fun a => algebraMap (MvPolynomial (Fin 3 × Fin 2) k) (CoordRing k) (MvPolynomial.X a)
  let w : Fin 7 → Fin 3 → CoordRing k := fun i => frame X' (σ⁻¹ i)
  have hw : ∀ φ : CoordRing k →ₐ[k] k, (fun i => (φ : CoordRing k →+* k) ∘ w i) = fun i => frame (coord φ) (σ⁻¹ i) :=
    fun φ => funext fun i => frame_map _ _ _
  have hg : ∀ φ : CoordRing k →ₐ[k] k, Gen fun i => frame (coord φ) (σ⁻¹ i) := fun φ =>
    gen_perm _ ((disc_ne_iff _).1 (disc_coord φ)) σ⁻¹
  have hd : ∀ a, IsUnit (denom w a) := fun a => isUnit_of_points (k := k) _ fun φ => by
    have := denom_map (φ : CoordRing k →+* k) w a
    rw [hw] at this
    intro h
    exact denom_ne _ (hg φ) a (this.symm.trans h)
  let y : Fin 3 × Fin 2 → CoordRing k := fun a => numer w a * Ring.inverse (denom w a)
  have hy : ∀ φ : CoordRing k →ₐ[k] k, (φ : CoordRing k →+* k) ∘ y = nx fun i => frame (coord φ) (σ⁻¹ i) := by
    intro φ
    funext a
    have h1 := denom_map (φ : CoordRing k →+* k) w a
    have h2 := numer_map (φ : CoordRing k →+* k) w a
    rw [hw] at h1 h2
    have h3 : (φ : CoordRing k →+* k) (denom w a) * (φ : CoordRing k →+* k) (Ring.inverse (denom w a)) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ (hd a), map_one]
    change (φ : CoordRing k →+* k) (numer w a * Ring.inverse (denom w a)) = _
    rw [map_mul, h2, nx, div_eq_mul_inv]
    rw [h1] at h3
    rw [eq_inv_of_mul_eq_one_right h3]
  have hu : IsUnit (disc y) := isUnit_of_points (k := k) _ fun φ => by
    have := disc_map (φ : CoordRing k →+* k) y
    rw [hy] at this
    intro h
    exact disc_nx _ (hg φ) (this.symm.trans h)
  obtain ⟨T, hT⟩ := exists_hom (k := k) y hu
  refine ⟨T, fun φ => ?_⟩
  have h1 : coord (φ.comp T) = nx fun i => frame (coord φ) (σ⁻¹ i) := by
    rw [← hy]
    funext a
    exact congrArg φ (hT a)
  exact (ptFun_eq (φ.comp T) _ h1 (disc_nx _ (hg φ))).trans (perm_class σ (coord φ) (disc_coord φ) (hg φ)).symm

end ring

theorem affine_quotient {k : Type} [Field k] [IsAlgClosed k] [IsDomain (CoordRing k)] [Algebra.FiniteType k (CoordRing k)]
    (pt : (CoordRing k →ₐ[k] k) ≃ Moduli k) (Γ : Type) [Group Γ] [Finite Γ] [MulAction Γ (Moduli k)]
    (h : IsRegularAction pt Γ) : HasAffineQuotient pt Γ := by
  let : MulAction Γ (CoordRing k →ₐ[k] k) :=
    { smul := fun γ φ => pt.symm (γ • pt φ)
      one_smul := fun φ => by
        change pt.symm ((1 : Γ) • pt φ) = φ
        rw [one_smul, Equiv.symm_apply_apply]
      mul_smul := fun γ δ φ => by
        change pt.symm ((γ * δ) • pt φ) = pt.symm (γ • pt (pt.symm (δ • pt φ)))
        rw [Equiv.apply_symm_apply, mul_smul] }
  have hs : ∀ (γ : Γ) (φ : CoordRing k →ₐ[k] k), γ • φ = pt.symm (γ • pt φ) := fun _ _ => rfl
  obtain ⟨S, h1, h2, h3, h4⟩ := quotient_affine (k := k) (A := CoordRing k) Γ fun γ => by
    obtain ⟨T, hT⟩ := h γ
    exact ⟨T, fun φ => by rw [hs, ← hT, Equiv.symm_apply_apply]⟩
  refine ⟨S, fun f => (h1 f).trans ⟨fun hf γ φ ψ hψ => ?_, fun hf γ φ => ?_⟩, h2, h3, fun φ ψ => (h4 φ ψ).trans ?_⟩
  · rw [← hf γ φ, hs, ← hψ, Equiv.symm_apply_apply]
  · exact hf γ φ _ (by rw [hs, Equiv.apply_symm_apply])
  · refine exists_congr fun γ => ?_
    rw [hs, Equiv.symm_apply_eq]

end OMA.P117087

open OMA.P117087 in
theorem OMA.solution : type_of% @OMA.S_mo_117087.main := by
  intro k _ _
  have : Infinite k := IsAlgClosed.instInfinite
  have hdom : IsDomain (CoordRing k) := IsLocalization.Away.isDomain (S := CoordRing k) (disc_X_ne k)
  have hft : Algebra.FiniteType k (CoordRing k) :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin 3 × Fin 2) k) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (disc (MvPolynomial.X :
        Fin 3 × Fin 2 → MvPolynomial (Fin 3 × Fin 2) k))) (CoordRing k))
  let pt : (CoordRing k →ₐ[k] k) ≃ Moduli k := Equiv.ofBijective ptFun pt_bij
  have hreg : IsRegularAction pt (Equiv.Perm (Fin 7)) := fun σ => perm_regular σ
  refine ⟨?_, hdom, hft, pt, fun φ => ⟨cfg (coord φ) (disc_coord φ), rfl, fun i => ⟨frame_ne_zero _ i, rfl⟩⟩,
    fun Γ _ _ _ h => affine_quotient pt Γ h, hreg, affine_quotient pt _ hreg⟩
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (CoordRing k)
  obtain ⟨φ, -⟩ := exists_point (k := k) P
  exact ⟨pt φ⟩
