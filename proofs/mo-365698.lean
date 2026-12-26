import OMAStatements.S_mo_365698

open OMA.S_mo_365698 TensorProduct

namespace MaxTensorAux

theorem hom_cont {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 (fun a => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le φ a)

/-! ### Quotients of C*-algebras by closed ideals -/

section Quotient
variable {D : Type} [NonUnitalCStarAlgebra D]

/-- A closed two-sided ideal stable under the involution. -/
structure IsStarIdeal (K : Submodule ℂ D) : Prop where
  closed : IsClosed (K : Set D)
  mul_left : ∀ a x, x ∈ K → a * x ∈ K
  mul_right : ∀ a x, x ∈ K → x * a ∈ K
  star_mem : ∀ x, x ∈ K → star x ∈ K

/-- The ideal as a star subalgebra. -/
def toSub (K : Submodule ℂ D) (hK : IsStarIdeal K) : NonUnitalStarSubalgebra ℂ D where
  carrier := K
  add_mem' := K.add_mem
  zero_mem' := K.zero_mem
  mul_mem' := fun {a b} _ hb => hK.mul_left a b hb
  smul_mem' := fun c _ hx => K.smul_mem c hx
  star_mem' := fun {a} ha => hK.star_mem a ha

theorem norm_one_sub_le (c : D) (h : ‖star c * c‖ ≤ 1) :
    ‖(1 : Unitization ℂ D) - ((star c * c : D) : Unitization ℂ D)‖ ≤ 1 := by
  letI : PartialOrder (Unitization ℂ D) := CStarAlgebra.spectralOrder _
  haveI : StarOrderedRing (Unitization ℂ D) := CStarAlgebra.spectralOrderedRing _
  have h0 : (0 : Unitization ℂ D) ≤ ((star c * c : D) : Unitization ℂ D) := by
    rw [Unitization.inr_mul, Unitization.inr_star]
    exact star_mul_self_nonneg _
  have h1 : ((star c * c : D) : Unitization ℂ D) ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ h0, Unitization.norm_inr]
    exact h
  rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.2 h1)]
  exact sub_le_self _ h0

theorem approx (K : Submodule ℂ D) (hK : IsStarIdeal K) (k : D) (hk : k ∈ K) (ε : ℝ)
    (hε : 0 < ε) : ∃ c ∈ K, ‖star c * c‖ ≤ 1 ∧ ‖k - k * (star c * c)‖ ≤ ε := by
  let S := toSub K hK
  haveI hS : IsClosed (S : Set D) := hK.closed
  letI : NonUnitalCStarAlgebra S := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra S
  letI : PartialOrder S := CStarAlgebra.spectralOrder S
  haveI : StarOrderedRing S := CStarAlgebra.spectralOrderedRing S
  have hu := CStarAlgebra.increasingApproximateUnit S
  haveI := hu.neBot
  have ht := hu.tendsto_mul_left (⟨k, hk⟩ : S)
  have h1 := (Metric.tendsto_nhds.1 ht ε hε).and (hu.eventually_nonneg.and hu.eventually_norm)
  obtain ⟨e, he, he0, he1⟩ := h1.exists
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 he0
  have hce : (e : D) = star (c : D) * (c : D) := congrArg Subtype.val hc
  refine ⟨c, c.2, ?_, ?_⟩
  · rw [← hce]
    exact he1
  · rw [← hce]
    rw [dist_comm, dist_eq_norm] at he
    exact he.le

theorem norm_mk_bound (K : Submodule ℂ D) (hK : IsStarIdeal K) (d y : D)
    (hy : y - star d * d ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ e ∈ K, ‖d - e‖ * ‖d - e‖ ≤ ‖y‖ + ε := by
  obtain ⟨c, hcK, hc1, hck⟩ := approx K hK _ hy ε hε
  refine ⟨d * (star c * c), hK.mul_left _ _ (hK.mul_left _ _ hcK), ?_⟩
  have hu := norm_one_sub_le c hc1
  have hsu : star ((1 : Unitization ℂ D) - ((star c * c : D) : Unitization ℂ D)) =
      1 - ((star c * c : D) : Unitization ℂ D) := by
    rw [star_sub, star_one, ← Unitization.inr_star, star_mul, star_star]
  generalize star c * c = e at hu hsu hck
  have h1 : ((d - d * e : D) : Unitization ℂ D) =
      (d : Unitization ℂ D) * (1 - (e : Unitization ℂ D)) := by
    rw [mul_sub, mul_one, Unitization.inr_sub, Unitization.inr_mul]
  have h2 : (((y - star d * d) - (y - star d * d) * e : D) : Unitization ℂ D) =
      ((y - star d * d : D) : Unitization ℂ D) * (1 - (e : Unitization ℂ D)) := by
    rw [mul_sub, mul_one, Unitization.inr_sub, Unitization.inr_mul]
  rw [← Unitization.norm_inr (𝕜 := ℂ), h2] at hck
  rw [← Unitization.norm_inr (𝕜 := ℂ) (d - d * e), ← CStarRing.norm_star_mul_self, h1, star_mul,
    hsu]
  generalize (1 : Unitization ℂ D) - (e : Unitization ℂ D) = u at hu hck
  have h3 : u * star (d : Unitization ℂ D) * ((d : Unitization ℂ D) * u) =
      u * (y : Unitization ℂ D) * u - u * (((y - star d * d : D) : Unitization ℂ D) * u) := by
    rw [Unitization.inr_sub, Unitization.inr_mul, Unitization.inr_star]
    noncomm_ring
  rw [h3]
  have h4 : ‖u * (y : Unitization ℂ D) * u‖ ≤ ‖y‖ := by
    calc ‖u * (y : Unitization ℂ D) * u‖ ≤ ‖u‖ * ‖(y : Unitization ℂ D)‖ * ‖u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖(y : Unitization ℂ D)‖ * 1 := by gcongr
      _ = ‖y‖ := by rw [one_mul, mul_one, Unitization.norm_inr]
  have h5 : ‖u * (((y - star d * d : D) : Unitization ℂ D) * u)‖ ≤ ε := by
    calc _ ≤ ‖u‖ * ‖((y - star d * d : D) : Unitization ℂ D) * u‖ := norm_mul_le _ _
      _ ≤ 1 * ε := by gcongr
      _ = ε := one_mul ε
  exact (norm_sub_le _ _).trans (add_le_add h4 h5)

theorem le_mul_of_eps {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ε > 0, c ≤ (a + ε) * (b + ε)) : c ≤ a * b := by
  by_contra hc
  push Not at hc
  have hs : 0 < a + b + 2 := by linarith
  have hd : 0 < c - a * b := by linarith
  let ε := min 1 ((c - a * b) / (a + b + 2))
  have he : 0 < ε := lt_min one_pos (div_pos hd hs)
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε * (a + b + 2) ≤ c - a * b := (le_div_iff₀ hs).1 (min_le_right _ _)
  have h3 := h ε he
  nlinarith [mul_le_mul_of_nonneg_left h1 he.le]

theorem exists_quotient (K : Submodule ℂ D) (hK : IsStarIdeal K) :
    ∃ (Q : Type) (_ : NonUnitalCStarAlgebra Q) (q : D →⋆ₙₐ[ℂ] Q),
      Function.Surjective q ∧ ∀ x, q x = 0 ↔ x ∈ K := by
  haveI hcl : IsClosed (K : Set D) := hK.closed
  let Q : Type := D ⧸ K
  let m : D → Q := fun x => Submodule.Quotient.mk x
  have hm : Function.Surjective m := Submodule.Quotient.mk_surjective K
  let s : Q → D := Function.surjInv hm
  have hs : ∀ x, m (s x) = x := Function.surjInv_eq hm
  have heq : ∀ x y, m x = m y ↔ x - y ∈ K := fun x y => Submodule.Quotient.eq K
  letI iM : Mul Q := ⟨fun x y => m (s x * s y)⟩
  letI iS : Star Q := ⟨fun x => m (star (s x))⟩
  have hmul : ∀ a b, m a * m b = m (a * b) := by
    intro a b
    change m (s (m a) * s (m b)) = m (a * b)
    rw [heq]
    have h1 : s (m a) - a ∈ K := (heq _ _).1 (hs (m a))
    have h2 : s (m b) - b ∈ K := (heq _ _).1 (hs (m b))
    have h3 : s (m a) * s (m b) - a * b = (s (m a) - a) * s (m b) + a * (s (m b) - b) := by
      noncomm_ring
    rw [h3]
    exact K.add_mem (hK.mul_right _ _ h1) (hK.mul_left _ _ h2)
  have hstar : ∀ a, star (m a) = m (star a) := by
    intro a
    change m (star (s (m a))) = m (star a)
    rw [heq, ← star_sub]
    exact hK.star_mem _ ((heq _ _).1 (hs (m a)))
  have hadd : ∀ a b, m a + m b = m (a + b) := fun a b => rfl
  have hsmul : ∀ (c : ℂ) a, c • m a = m (c • a) := fun c a => rfl
  have hzero : (0 : Q) = m 0 := rfl
  have hnorm : ∀ a, ‖m a‖ ≤ ‖a‖ := fun a => Submodule.Quotient.norm_mk_le K a
  have hrep : ∀ (x : Q) (ε : ℝ), 0 < ε → ∃ a, m a = x ∧ ‖a‖ < ‖x‖ + ε :=
    fun x ε hε => Submodule.Quotient.norm_mk_lt x hε
  letI iR : NonUnitalNormedRing Q :=
    { (inferInstance : NormedAddCommGroup Q), iM with
      left_distrib := by
        intro x y z
        obtain ⟨a, rfl⟩ := hm x
        obtain ⟨b, rfl⟩ := hm y
        obtain ⟨c, rfl⟩ := hm z
        change m a * (m b + m c) = m a * m b + m a * m c
        rw [hadd, hmul, hmul, hmul, hadd, mul_add]
      right_distrib := by
        intro x y z
        obtain ⟨a, rfl⟩ := hm x
        obtain ⟨b, rfl⟩ := hm y
        obtain ⟨c, rfl⟩ := hm z
        change (m a + m b) * m c = m a * m c + m b * m c
        rw [hadd, hmul, hmul, hmul, hadd, add_mul]
      zero_mul := by
        intro x
        obtain ⟨a, rfl⟩ := hm x
        change m 0 * m a = m 0
        rw [hmul, zero_mul]
      mul_zero := by
        intro x
        obtain ⟨a, rfl⟩ := hm x
        change m a * m 0 = m 0
        rw [hmul, mul_zero]
      mul_assoc := by
        intro x y z
        obtain ⟨a, rfl⟩ := hm x
        obtain ⟨b, rfl⟩ := hm y
        obtain ⟨c, rfl⟩ := hm z
        change m a * m b * m c = m a * (m b * m c)
        rw [hmul, hmul, hmul, hmul, mul_assoc]
      norm_mul_le := by
        intro x y
        refine le_mul_of_eps (norm_nonneg x) (norm_nonneg y) (fun ε hε => ?_)
        obtain ⟨a, ha, ha'⟩ := hrep x ε hε
        obtain ⟨b, hb, hb'⟩ := hrep y ε hε
        have h1 : x * y = m (a * b) := by rw [← hmul, ha, hb]
        have h2 : ‖x * y‖ ≤ ‖a‖ * ‖b‖ := by
          rw [h1]
          exact (hnorm _).trans (norm_mul_le a b)
        exact h2.trans (mul_le_mul ha'.le hb'.le (norm_nonneg _)
          (add_nonneg (norm_nonneg _) hε.le)) }
  letI iSR : StarRing Q :=
    { iS with
      star_involutive := by
        intro x
        obtain ⟨a, rfl⟩ := hm x
        rw [hstar, hstar, star_star]
      star_mul := by
        intro x y
        obtain ⟨a, rfl⟩ := hm x
        obtain ⟨b, rfl⟩ := hm y
        change star (m a * m b) = star (m b) * star (m a)
        rw [hmul, hstar, hstar, hstar, hmul, star_mul]
      star_add := by
        intro x y
        obtain ⟨a, rfl⟩ := hm x
        obtain ⟨b, rfl⟩ := hm y
        change star (m a + m b) = star (m a) + star (m b)
        rw [hadd, hstar, hstar, hstar, hadd, star_add] }
  haveI iC : CompleteSpace Q := Submodule.Quotient.completeSpace K
  haveI iCS : CStarRing Q := ⟨by
    intro x
    obtain ⟨d, rfl⟩ := hm x
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨y, hy, hy'⟩ := hrep (star (m d) * m d) (ε / 2) (half_pos hε)
    have h1 : y - star d * d ∈ K := by
      rw [← heq, hy, hstar, hmul]
    obtain ⟨e, he, hle⟩ := norm_mk_bound K hK d y h1 (ε / 2) (half_pos hε)
    have h2 : m d = m (d - e) := by
      rw [heq, sub_sub_cancel]
      exact he
    have h3 : ‖m d‖ ≤ ‖d - e‖ := by
      rw [h2]
      exact hnorm _
    have h4 : ‖m d‖ * ‖m d‖ ≤ ‖d - e‖ * ‖d - e‖ :=
      mul_le_mul h3 h3 (norm_nonneg _) (norm_nonneg _)
    linarith⟩
  letI iN : NormedSpace ℂ Q := Submodule.Quotient.normedSpace K ℂ
  haveI iT : IsScalarTower ℂ Q Q := ⟨by
    intro c x y
    obtain ⟨a, rfl⟩ := hm x
    obtain ⟨b, rfl⟩ := hm y
    change (c • m a) * m b = c • (m a * m b)
    rw [hsmul, hmul, hmul, hsmul, smul_mul_assoc]⟩
  haveI iSC : SMulCommClass ℂ Q Q := ⟨by
    intro c x y
    obtain ⟨a, rfl⟩ := hm x
    obtain ⟨b, rfl⟩ := hm y
    change c • (m a * m b) = m a * (c • m b)
    rw [hsmul, hmul, hmul, hsmul, mul_smul_comm]⟩
  haveI iSM : StarModule ℂ Q := ⟨by
    intro c x
    obtain ⟨a, rfl⟩ := hm x
    change star (c • m a) = star c • star (m a)
    rw [hsmul, hstar, hstar, hsmul, star_smul]⟩
  letI iF : NonUnitalCStarAlgebra Q := {}
  refine ⟨Q, iF,
    { toFun := m
      map_smul' := fun c x => (hsmul c x).symm
      map_zero' := rfl
      map_add' := fun x y => (hadd x y).symm
      map_mul' := fun x y => (hmul x y).symm
      map_star' := fun x => (hstar x).symm }, hm, fun x => ?_⟩
  change m x = m 0 ↔ x ∈ K
  rw [heq, sub_zero]

end Quotient

/-! ### Homomorphisms out of the algebraic tensor product -/

section Tensor
variable {A B E : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra E]

theorem exists_hom (L : (A ⊗[ℂ] B) →ₗ[ℂ] E)
    (hmul : ∀ a b a' b', L ((a * a') ⊗ₜ[ℂ] (b * b')) = L (a ⊗ₜ[ℂ] b) * L (a' ⊗ₜ[ℂ] b'))
    (hstar : ∀ a b, L (star a ⊗ₜ[ℂ] star b) = star (L (a ⊗ₜ[ℂ] b))) :
    ∃ σ : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] E, ∀ z, σ z = L z := by
  refine ⟨{ toFun := L
            map_smul' := fun c x => map_smul L c x
            map_zero' := map_zero L
            map_add' := map_add L
            map_mul' := ?_
            map_star' := ?_ }, fun z => rfl⟩
  · intro x y
    induction x using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
      | tmul a' b' => rw [Algebra.TensorProduct.tmul_mul_tmul, hmul]
  · intro x
    change L (star x) = star (L x)
    induction x using TensorProduct.induction_on with
    | zero => rw [star_zero, map_zero, star_zero]
    | add x x' hx hx' => rw [star_add, map_add, hx, hx', map_add, star_add]
    | tmul a b => rw [TensorProduct.star_tmul, hstar]

/-- To check a closed additive property on D it is enough to check it on elementary tensors. -/
theorem dense_induction {D : Type} [NonUnitalCStarAlgebra D] {ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D}
    (hι : DenseRange ι) {p : D → Prop} (hc : IsClosed {x | p x}) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (ht : ∀ a b, p (ι (a ⊗ₜ[ℂ] b))) (x : D) : p x := by
  refine hι.induction_on (p := p) x hc (fun z => ?_)
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | add z z' h h' =>
    rw [map_add]
    exact hadd _ _ h h'
  | tmul a b => exact ht a b

end Tensor

section Exact
variable {A B A' B' D D' : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra D]
  [NonUnitalCStarAlgebra D'] {ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D} {ι' : (A' ⊗[ℂ] B') →⋆ₙₐ[ℂ] D'}
  {f : A →⋆ₙₐ[ℂ] A'} {g : B →⋆ₙₐ[ℂ] B'}

theorem mem_prod {a : A} {b : B} (h : f a = 0 ∨ g b = 0) :
    ι (a ⊗ₜ[ℂ] b) ∈ productIdeal ι f g :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, b, h, rfl⟩)

theorem prod_induction {p : D → Prop} (hc : IsClosed {x | p x}) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : ℂ) x, p x → p (c • x))
    (hgen : ∀ a b, (f a = 0 ∨ g b = 0) → p (ι (a ⊗ₜ[ℂ] b)))
    {x : D} (hx : x ∈ productIdeal ι f g) : p x := by
  have h1 : ∀ y ∈ Submodule.span ℂ {x : D | ∃ a b, (f a = 0 ∨ g b = 0) ∧ x = ι (a ⊗ₜ[ℂ] b)},
      p y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, hab, rfl⟩ := hy
      exact hgen a b hab
    | zero => exact h0
    | add y z _ _ h h' => exact hadd _ _ h h'
    | smul c y _ h => exact hsmul c y h
  exact closure_minimal (t := {x | p x}) h1 hc hx

theorem prod_star (hι : DenseRange ι) : IsStarIdeal (productIdeal ι f g) := by
  have hcl : IsClosed ((productIdeal ι f g : Submodule ℂ D) : Set D) :=
    Submodule.isClosed_topologicalClosure _
  refine ⟨hcl, ?_, ?_, ?_⟩
  · intro y x hx
    refine prod_induction (p := fun x => y * x ∈ productIdeal ι f g) ?_ ?_ ?_ ?_ ?_ hx
    · exact hcl.preimage (continuous_const.mul continuous_id)
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro x x' h h'
      rw [mul_add]
      exact Submodule.add_mem _ h h'
    · intro c x h
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c h
    · intro a b hab
      refine dense_induction hι (p := fun y => y * ι (a ⊗ₜ[ℂ] b) ∈ productIdeal ι f g)
        ?_ ?_ ?_ ?_ y
      · exact hcl.preimage (continuous_id.mul continuous_const)
      · rw [zero_mul]
        exact Submodule.zero_mem _
      · intro x x' h h'
        rw [add_mul]
        exact Submodule.add_mem _ h h'
      · intro a' b'
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
        refine mem_prod (hab.imp (fun h => ?_) (fun h => ?_))
        · rw [map_mul, h, mul_zero]
        · rw [map_mul, h, mul_zero]
  · intro y x hx
    refine prod_induction (p := fun x => x * y ∈ productIdeal ι f g) ?_ ?_ ?_ ?_ ?_ hx
    · exact hcl.preimage (continuous_id.mul continuous_const)
    · rw [zero_mul]
      exact Submodule.zero_mem _
    · intro x x' h h'
      rw [add_mul]
      exact Submodule.add_mem _ h h'
    · intro c x h
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c h
    · intro a b hab
      refine dense_induction hι (p := fun y => ι (a ⊗ₜ[ℂ] b) * y ∈ productIdeal ι f g)
        ?_ ?_ ?_ ?_ y
      · exact hcl.preimage (continuous_const.mul continuous_id)
      · rw [mul_zero]
        exact Submodule.zero_mem _
      · intro x x' h h'
        rw [mul_add]
        exact Submodule.add_mem _ h h'
      · intro a' b'
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
        refine mem_prod (hab.imp (fun h => ?_) (fun h => ?_))
        · rw [map_mul, h, zero_mul]
        · rw [map_mul, h, zero_mul]
  · intro x hx
    refine prod_induction (p := fun x => star x ∈ productIdeal ι f g) ?_ ?_ ?_ ?_ ?_ hx
    · exact hcl.preimage continuous_star
    · rw [star_zero]
      exact Submodule.zero_mem _
    · intro x x' h h'
      rw [star_add]
      exact Submodule.add_mem _ h h'
    · intro c x h
      rw [star_smul]
      exact Submodule.smul_mem _ _ h
    · intro a b hab
      rw [← map_star, TensorProduct.star_tmul]
      refine mem_prod (hab.imp (fun h => ?_) (fun h => ?_))
      · rw [map_star, h, star_zero]
      · rw [map_star, h, star_zero]

theorem exists_induced (h : IsMaxTensor ι) :
    ∃ π : D →⋆ₙₐ[ℂ] D', ∀ a b, π (ι (a ⊗ₜ[ℂ] b)) = ι' (f a ⊗ₜ[ℂ] g b) := by
  let L : (A ⊗[ℂ] B) →ₗ[ℂ] D' := TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun a b => ι' (f a ⊗ₜ[ℂ] g b))
      (by intro a a' b; rw [map_add, TensorProduct.add_tmul, map_add])
      (by intro c a b; rw [map_smul, ← TensorProduct.smul_tmul', map_smul])
      (by intro a b b'; rw [map_add, TensorProduct.tmul_add, map_add])
      (by intro c a b; rw [map_smul, TensorProduct.tmul_smul, map_smul]))
  have hL : ∀ a b, L (a ⊗ₜ[ℂ] b) = ι' (f a ⊗ₜ[ℂ] g b) := fun a b => rfl
  obtain ⟨σ, hσ⟩ := exists_hom L
    (by
      intro a b a' b'
      rw [hL, hL, hL, map_mul, map_mul, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul])
    (by
      intro a b
      rw [hL, hL, map_star, map_star, ← TensorProduct.star_tmul, map_star])
  obtain ⟨π, hπ⟩ := h.lift D' σ
  exact ⟨π, fun a b => by rw [hπ, hσ, hL]⟩

theorem exact_main (h : IsMaxTensor ι) (h' : IsMaxTensor ι') (hf : Function.Surjective f)
    (hg : Function.Surjective g) (π : D →⋆ₙₐ[ℂ] D')
    (hπ : ∀ a b, π (ι (a ⊗ₜ[ℂ] b)) = ι' (f a ⊗ₜ[ℂ] g b)) :
    Function.Surjective π ∧ ∀ x, π x = 0 ↔ x ∈ productIdeal ι f g := by
  have hsub : ∀ x ∈ productIdeal ι f g, π x = 0 := by
    intro x hx
    refine prod_induction (p := fun x => π x = 0) ?_ ?_ ?_ ?_ ?_ hx
    · exact isClosed_eq (hom_cont π) continuous_const
    · exact map_zero π
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x hx
      rw [map_smul, hx, smul_zero]
    · intro a b hab
      rw [hπ]
      rcases hab with h0 | h0
      · rw [h0, TensorProduct.zero_tmul, map_zero]
      · rw [h0, TensorProduct.tmul_zero, map_zero]
  obtain ⟨Q, iQ, q, hq, hqK⟩ := exists_quotient (productIdeal ι f g) (prod_star h.dense)
  let s := Function.surjInv hf
  let t := Function.surjInv hg
  have hs : ∀ x, f (s x) = x := Function.surjInv_eq hf
  have ht : ∀ x, g (t x) = x := Function.surjInv_eq hg
  have wd : ∀ a₁ a₂ b₁ b₂, f a₁ = f a₂ → g b₁ = g b₂ →
      q (ι (a₁ ⊗ₜ[ℂ] b₁)) = q (ι (a₂ ⊗ₜ[ℂ] b₂)) := by
    intro a₁ a₂ b₁ b₂ ha hb
    have e : ι (a₁ ⊗ₜ[ℂ] b₁) - ι (a₂ ⊗ₜ[ℂ] b₂) =
        ι ((a₁ - a₂) ⊗ₜ[ℂ] b₁) + ι (a₂ ⊗ₜ[ℂ] (b₁ - b₂)) := by
      rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub, map_sub]
      abel
    rw [← sub_eq_zero, ← map_sub, e, hqK]
    refine Submodule.add_mem _ (mem_prod (Or.inl ?_)) (mem_prod (Or.inr ?_))
    · rw [map_sub, ha, sub_self]
    · rw [map_sub, hb, sub_self]
  let L : (A' ⊗[ℂ] B') →ₗ[ℂ] Q := TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun a b => q (ι (s a ⊗ₜ[ℂ] t b)))
      (by
        intro a a' b
        rw [← map_add, ← map_add, ← TensorProduct.add_tmul]
        exact wd _ _ _ _ (by rw [map_add, hs, hs, hs]) rfl)
      (by
        intro c a b
        rw [← map_smul, ← map_smul, TensorProduct.smul_tmul']
        exact wd _ _ _ _ (by rw [map_smul, hs, hs]) rfl)
      (by
        intro a b b'
        rw [← map_add, ← map_add, ← TensorProduct.tmul_add]
        exact wd _ _ _ _ rfl (by rw [map_add, ht, ht, ht]))
      (by
        intro c a b
        rw [← map_smul, ← map_smul, ← TensorProduct.tmul_smul]
        exact wd _ _ _ _ rfl (by rw [map_smul, ht, ht])))
  have hL : ∀ a b, L (a ⊗ₜ[ℂ] b) = q (ι (s a ⊗ₜ[ℂ] t b)) := fun a b => rfl
  obtain ⟨σ, hσ⟩ := exists_hom L
    (by
      intro a b a' b'
      rw [hL, hL, hL, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
      exact wd _ _ _ _ (by rw [map_mul, hs, hs, hs]) (by rw [map_mul, ht, ht, ht]))
    (by
      intro a b
      rw [hL, hL, ← map_star, ← map_star, TensorProduct.star_tmul]
      exact wd _ _ _ _ (by rw [map_star, hs, hs]) (by rw [map_star, ht, ht]))
  obtain ⟨φ, hφ⟩ := h'.lift Q σ
  have hφ' : ∀ a b, φ (ι' (f a ⊗ₜ[ℂ] g b)) = q (ι (a ⊗ₜ[ℂ] b)) := by
    intro a b
    rw [hφ, hσ, hL]
    exact wd _ _ _ _ (hs _) (ht _)
  have hφπ : ∀ x, φ (π x) = q x := by
    intro x
    refine dense_induction h.dense (p := fun x => φ (π x) = q x) ?_ ?_ ?_ ?_ x
    · exact isClosed_eq ((hom_cont φ).comp (hom_cont π)) (hom_cont q)
    · rw [map_zero, map_zero, map_zero]
    · intro x y hx hy
      rw [map_add, map_add, map_add, hx, hy]
    · intro a b
      rw [hπ, hφ']
  have hker : ∀ x, π x = 0 ↔ x ∈ productIdeal ι f g := by
    intro x
    refine ⟨fun hx => ?_, hsub x⟩
    rw [← hqK, ← hφπ, hx, map_zero]
  refine ⟨?_, hker⟩
  let r := Function.surjInv hq
  have hr : ∀ x, q (r x) = x := Function.surjInv_eq hq
  have wπ : ∀ x y, q x = q y → π x = π y := by
    intro x y hxy
    rw [← sub_eq_zero, ← map_sub]
    apply hsub
    rw [← hqK, map_sub, hxy, sub_self]
  let ψ : Q →⋆ₙₐ[ℂ] D' :=
    { toFun := fun y => π (r y)
      map_smul' := by
        intro c x
        change π (r (c • x)) = c • π (r x)
        rw [← map_smul]
        exact wπ _ _ (by rw [map_smul, hr, hr])
      map_zero' := by
        rw [← map_zero π]
        exact wπ _ _ (by rw [hr, map_zero])
      map_add' := by
        intro x y
        rw [← map_add]
        exact wπ _ _ (by rw [map_add, hr, hr, hr])
      map_mul' := by
        intro x y
        rw [← map_mul]
        exact wπ _ _ (by rw [map_mul, hr, hr, hr])
      map_star' := by
        intro x
        change π (r (star x)) = star (π (r x))
        rw [← map_star]
        exact wπ _ _ (by rw [map_star, hr, hr]) }
  have hψ : ∀ x, ψ (q x) = π x := fun x => wπ _ _ (hr _)
  have hψφ : ∀ y, ψ (φ y) = y := by
    intro y
    refine dense_induction h'.dense (p := fun y => ψ (φ y) = y) ?_ ?_ ?_ ?_ y
    · exact isClosed_eq ((hom_cont ψ).comp (hom_cont φ)) continuous_id
    · rw [map_zero, map_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
    · intro a b
      obtain ⟨a, rfl⟩ := hf a
      obtain ⟨b, rfl⟩ := hg b
      rw [hφ', hψ, hπ]
  intro y
  exact ⟨r (φ y), hψφ y⟩

end Exact

section Prime
variable {A B D : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] {ι : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] D}

theorem top_of_tensors (hι : DenseRange ι) {P : Submodule ℂ D} (hP : IsClosed (P : Set D))
    (h : ∀ a b, ι (a ⊗ₜ[ℂ] b) ∈ P) : P = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact dense_induction hι (p := fun x => x ∈ P) hP P.zero_mem (fun _ _ => P.add_mem) h x

/-- Primality can be tested with elementary tensors in the middle. -/
theorem prime_test (hι : DenseRange ι) {P : Submodule ℂ D} (hP : IsClosed (P : Set D))
    (hp : IsPrimeIdeal P) (x y : D) (h : ∀ a b, x * ι (a ⊗ₜ[ℂ] b) * y ∈ P) : x ∈ P ∨ y ∈ P := by
  refine hp.prime x y (fun d => ?_)
  refine dense_induction hι (p := fun d => x * d * y ∈ P) ?_ ?_ ?_ h d
  · exact hP.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · rw [mul_zero, zero_mul]
    exact P.zero_mem
  · intro d d' h h'
    rw [mul_add, add_mul]
    exact P.add_mem h h'

theorem prime_left (hι : DenseRange ι) {P : Submodule ℂ D} (hP : IsClosed (P : Set D))
    (hp : IsPrimeIdeal P) : IsPrimeIdeal (leftIdeal ι P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a x hx b
    refine (or_self_iff.1 (prime_test hι hP hp _ _ (fun a' b' => ?_)))
    rw [mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc a',
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    exact hp.mul_left _ _ (hp.mul_left _ _ (hx b))
  · intro a x hx b
    refine (or_self_iff.1 (prime_test hι hP hp _ _ (fun a' b' => ?_)))
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc x,
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    exact hp.mul_right _ _ (hp.mul_right _ _ (hx b))
  · intro h
    refine hp.ne_top (top_of_tensors hι hP (fun a b => ?_))
    have ha : a ∈ leftIdeal ι P := by
      rw [h]
      exact Submodule.mem_top
    exact ha b
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : ∃ b, ι (x ⊗ₜ[ℂ] b) ∉ P := by
      by_contra h
      push Not at h
      exact h1 h
    have h2' : ∃ b, ι (y ⊗ₜ[ℂ] b) ∉ P := by
      by_contra h
      push Not at h
      exact h2 h
    obtain ⟨b, hb⟩ := h1'
    obtain ⟨c, hc⟩ := h2'
    rcases prime_test hι hP hp (ι (x ⊗ₜ[ℂ] b)) (ι (y ⊗ₜ[ℂ] c)) (fun a' b' => by
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      exact hxy a' _) with h | h
    · exact hb h
    · exact hc h

theorem prime_right (hι : DenseRange ι) {P : Submodule ℂ D} (hP : IsClosed (P : Set D))
    (hp : IsPrimeIdeal P) : IsPrimeIdeal (rightIdeal ι P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b x hx a
    refine (or_self_iff.1 (prime_test hι hP hp _ _ (fun a' b' => ?_)))
    rw [mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc b',
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    exact hp.mul_left _ _ (hp.mul_left _ _ (hx a))
  · intro b x hx a
    refine (or_self_iff.1 (prime_test hι hP hp _ _ (fun a' b' => ?_)))
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc x,
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    exact hp.mul_right _ _ (hp.mul_right _ _ (hx a))
  · intro h
    refine hp.ne_top (top_of_tensors hι hP (fun a b => ?_))
    have hb : b ∈ rightIdeal ι P := by
      rw [h]
      exact Submodule.mem_top
    exact hb a
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : ∃ a, ι (a ⊗ₜ[ℂ] x) ∉ P := by
      by_contra h
      push Not at h
      exact h1 h
    have h2' : ∃ a, ι (a ⊗ₜ[ℂ] y) ∉ P := by
      by_contra h
      push Not at h
      exact h2 h
    obtain ⟨a, ha⟩ := h1'
    obtain ⟨c, hc⟩ := h2'
    rcases prime_test hι hP hp (ι (a ⊗ₜ[ℂ] x)) (ι (c ⊗ₜ[ℂ] y)) (fun a' b' => by
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      exact hxy b' _) with h | h
    · exact ha h
    · exact hc h

end Prime
end MaxTensorAux

open MaxTensorAux in
theorem OMA.solution : type_of% @OMA.S_mo_365698.main := by
  refine ⟨?_, ?_⟩
  · intro A B A' B' D D' _ _ _ _ _ _ ι ι' f g h h' hf hg
    obtain ⟨π, hπ⟩ := exists_induced (ι' := ι') (f := f) (g := g) h
    refine ⟨π, hπ, fun π' hπ' => ?_, exact_main h h' hf hg π hπ⟩
    refine DFunLike.ext _ _ (fun x => ?_)
    refine dense_induction h.dense (p := fun x => π' x = π x) ?_ ?_ ?_ ?_ x
    · exact isClosed_eq (hom_cont π') (hom_cont π)
    · rw [map_zero, map_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
    · intro a b
      rw [hπ, hπ']
  · intro A B D _ _ _ ι h P hP hp
    exact ⟨prime_left h.dense hP hp, prime_right h.dense hP hp⟩
