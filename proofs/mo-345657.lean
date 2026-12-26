import OMAStatements.S_mo_345657

open OMA.S_mo_345657
open Polynomial

namespace GT

/-! ### Linear algebra -/

section lin
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}

theorem coe_aeval (W : Subrepresentation ρ) (g : G) (p : k[X]) (w : W.toSubmodule) :
    ((aeval (W.toRepresentation g) p w : W.toSubmodule) : V) = aeval (ρ g) p (w : V) := by
  have hpow : ∀ (n : ℕ) (w : W.toSubmodule),
      (((W.toRepresentation g) ^ n) w : V) = ((ρ g) ^ n) (w : V) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, ← hpow]
    rfl

theorem annih {W : Type} [AddCommGroup W] [Module k W] {A : Type} [Field A] [Algebra k A]
    (f : Module.End k W) (p : k[X]) (hp : aeval f p = 0) (α : A) (hα : aeval α (minpoly k f) = 0) :
    aeval α p = 0 := by
  obtain ⟨q, hq⟩ := minpoly.dvd k f hp
  rw [hq, map_mul, hα, zero_mul]

theorem root_sup {A : Type} [Field A] [Algebra k A] (W₁ W₂ : Subrepresentation ρ) (g : G) (α : A)
    (hα : aeval α (minpoly k ((W₁ ⊔ W₂).toRepresentation g)) = 0) :
    aeval α (minpoly k (W₁.toRepresentation g)) = 0 ∨
      aeval α (minpoly k (W₂.toRepresentation g)) = 0 := by
  rw [← mul_eq_zero, ← map_mul]
  refine annih _ _ ?_ α hα
  ext ⟨v, hv⟩
  rw [coe_aeval]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  have h1 : aeval (ρ g) (minpoly k (W₁.toRepresentation g)) a = 0 := by
    rw [← coe_aeval W₁ g _ ⟨a, ha⟩, minpoly.aeval]; rfl
  have h2 : aeval (ρ g) (minpoly k (W₂.toRepresentation g)) b = 0 := by
    rw [← coe_aeval W₂ g _ ⟨b, hb⟩, minpoly.aeval]; rfl
  have e1 : aeval (ρ g) (minpoly k (W₁.toRepresentation g) * minpoly k (W₂.toRepresentation g)) a = 0 := by
    rw [mul_comm, map_mul, Module.End.mul_apply, h1, map_zero]
  have e2 : aeval (ρ g) (minpoly k (W₁.toRepresentation g) * minpoly k (W₂.toRepresentation g)) b = 0 := by
    rw [map_mul, Module.End.mul_apply, h2, map_zero]
  change aeval (ρ g) _ (a + b) = _
  rw [map_add, e1, e2, add_zero]; rfl

end lin

/-! ### Models -/

theorem jac_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    refine le_antisymm (fun n hn => ?_) Ideal.le_jacobson
    by_contra hne
    have hne : n ≠ 0 := hne
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp2
    have hm : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp'.irreducible
    have : n ∈ Ideal.span {(p : ℤ)} := (Ideal.mem_sInf.1 hn) ⟨bot_le, hm⟩
    rw [Ideal.mem_span_singleton] at this
    have := Int.natAbs_dvd_natAbs.2 this
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hne) this
    simp at this
    omega
  · have := hP.isMaximal h0
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem subring_field {F : Type} [Field F] (hF : Module.Finite ℤ F) (D : Subring F) : IsField D := by
  have hint : Algebra.IsIntegral D F :=
    ⟨fun x => ((Algebra.IsIntegral.of_finite ℤ F).isIntegral x).tower_top⟩
  exact isField_of_isIntegral_of_isField (S := F) Subtype.val_injective (Field.toIsField _)

variable {K : Type} [Field K]

theorem residue (R U : Subring K) (hRU : R ≤ U) (s : Finset K) (hs : Subring.closure (s : Set K) = U)
    (hT : ∀ x ∈ U, ∃ c ∈ R, c ≠ 0 ∧ c⁻¹ ∈ U ∧ x * c ∈ R) (m : Ideal U) (hm : m.IsMaximal) :
    Function.Surjective ((Ideal.Quotient.mk m).comp (Subring.inclusion hRU)) := by
  let _ : Field (U ⧸ m) := Ideal.Quotient.field m
  let φ := (Ideal.Quotient.mk m).comp (Subring.inclusion hRU)
  have hft : Algebra.FiniteType ℤ U := by
    subst hs
    have h1 : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (s : Set K)) :=
      (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset s)
    rw [Algebra.adjoin_int] at h1
    exact h1
  have := jac_int
  have : Algebra.FiniteType ℤ (U ⧸ m) :=
    Algebra.FiniteType.of_surjective ((Ideal.Quotient.mk m).toIntAlgHom) Ideal.Quotient.mk_surjective
  have hfin : Module.Finite ℤ (U ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℤ (U ⧸ m)
  have hfield : IsField φ.range := subring_field hfin _
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc, hc0, hci, hxc⟩ := hT x x.2
  let c' : U := ⟨c, hRU hc⟩
  let d' : U := ⟨c⁻¹, hci⟩
  have hcd : c' * d' = 1 := Subtype.ext (mul_inv_cancel₀ hc0)
  have hne : (⟨φ ⟨c, hc⟩, ⟨_, rfl⟩⟩ : φ.range) ≠ 0 := by
    intro h
    have h1 : Ideal.Quotient.mk m c' = 0 := congrArg Subtype.val h
    have h2 : Ideal.Quotient.mk m (c' * d') = 0 := by rw [map_mul, h1, zero_mul]
    rw [hcd, map_one] at h2
    exact one_ne_zero h2
  obtain ⟨⟨_, e, rfl⟩, he⟩ := hfield.mul_inv_cancel hne
  have he' : Ideal.Quotient.mk m c' * φ e = 1 := congrArg Subtype.val he
  refine ⟨⟨_, hxc⟩ * e, ?_⟩
  have : φ ⟨(x : K) * c, hxc⟩ = Ideal.Quotient.mk m x * Ideal.Quotient.mk m c' := by
    rw [← map_mul]; rfl
  change φ _ = _
  rw [map_mul, this, mul_assoc, he', mul_one]

theorem fractions (R U : Subring K) (s : Set K) (hs : Subring.closure s = U)
    (h : ∀ x ∈ s, ∃ c ∈ R, c ≠ 0 ∧ c⁻¹ ∈ U ∧ x * c ∈ R) :
    ∀ x ∈ U, ∃ c ∈ R, c ≠ 0 ∧ c⁻¹ ∈ U ∧ x * c ∈ R := by
  intro x hx
  rw [← hs] at hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨1, R.one_mem, one_ne_zero, by simp [U.one_mem], by simp [R.zero_mem]⟩
  | one => exact ⟨1, R.one_mem, one_ne_zero, by simp [U.one_mem], by simp [R.one_mem]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, h1, h2, h3, h4⟩ := hx
    obtain ⟨d, h1', h2', h3', h4'⟩ := hy
    refine ⟨c * d, R.mul_mem h1 h1', mul_ne_zero h2 h2', by rw [mul_inv]; exact U.mul_mem h3 h3', ?_⟩
    have : (x + y) * (c * d) = (x * c) * d + (y * d) * c := by ring
    rw [this]
    exact R.add_mem (R.mul_mem h4 h1') (R.mul_mem h4' h1)
  | neg x _ hx =>
    obtain ⟨c, h1, h2, h3, h4⟩ := hx
    exact ⟨c, h1, h2, h3, by rw [neg_mul]; exact R.neg_mem h4⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, h1, h2, h3, h4⟩ := hx
    obtain ⟨d, h1', h2', h3', h4'⟩ := hy
    refine ⟨c * d, R.mul_mem h1 h1', mul_ne_zero h2 h2', by rw [mul_inv]; exact U.mul_mem h3 h3', ?_⟩
    have : (x * y) * (c * d) = (x * c) * (y * d) := by ring
    rw [this]
    exact R.mul_mem h4 h4'

/-- `U` refines the model `R`: closed points of `U` are closed points of `R` with the same residue field. -/
def Refines (R U : Subring K) : Prop :=
  R ≤ U ∧ ∀ x ∈ U, ∃ c ∈ R, c ≠ 0 ∧ c⁻¹ ∈ U ∧ x * c ∈ R

theorem common (R₁ R₂ : Subring K) (h₁ : IsModel R₁) (h₂ : IsModel R₂) :
    ∃ U : Subring K, IsModel U ∧ Refines R₁ U ∧ Refines R₂ U := by
  classical
  obtain ⟨⟨s, hs⟩, f₁⟩ := h₁
  obtain ⟨⟨t, ht⟩, f₂⟩ := h₂
  choose a ha b hb hb0 hab using f₁
  choose a' ha' d hd hd0 had using f₂
  let w : Finset K := s ∪ t ∪ t.image (fun x => (b x)⁻¹) ∪ s.image (fun x => (d x)⁻¹)
  let U := Subring.closure (w : Set K)
  have hsub : ∀ x ∈ w, x ∈ U := fun x hx => Subring.subset_closure hx
  have ms : ∀ x ∈ s, x ∈ U := fun x hx => hsub x (by simp [w, hx])
  have mt : ∀ x ∈ t, x ∈ U := fun x hx => hsub x (by simp [w, hx])
  have mb : ∀ x ∈ t, (b x)⁻¹ ∈ U := fun x hx => hsub _ (by
    simp only [w, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨x, hx, rfl⟩))
  have md : ∀ x ∈ s, (d x)⁻¹ ∈ U := fun x hx => hsub _ (by
    simp only [w, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨x, hx, rfl⟩)
  have l1 : R₁ ≤ U := by rw [← hs, Subring.closure_le]; exact ms
  have l2 : R₂ ≤ U := by rw [← ht, Subring.closure_le]; exact mt
  have key : ∀ (R R' : Subring K) (s t : Finset K) (b a d : K → K), Subring.closure (s : Set K) = R →
      Subring.closure (t : Set K) = R' → (∀ x, a x ∈ R) → (∀ x, b x ∈ R) → (∀ x, b x ≠ 0) →
      (∀ x, x = a x / b x) → (∀ x, d x ∈ R') → (∀ x, d x ≠ 0) → (∀ x ∈ t, (b x)⁻¹ ∈ U) →
      (∀ x ∈ s, (d x)⁻¹ ∈ U) →
      (∀ x ∈ w, x ∈ s ∨ x ∈ t ∨ (∃ y ∈ t, x = (b y)⁻¹) ∨ ∃ y ∈ s, x = (d y)⁻¹) →
      ∀ x ∈ U, ∃ c ∈ R, c ≠ 0 ∧ c⁻¹ ∈ U ∧ x * c ∈ R := by
    intro R R' s t b a d hs ht ha hb hb0 hab hd hd0 mb md hw
    have ht' : ∀ x ∈ t, ∃ c ∈ R, c ≠ 0 ∧ c⁻¹ ∈ U ∧ x * c ∈ R := fun x hx =>
      ⟨b x, hb x, hb0 x, mb x hx, by
        have : x * b x = a x := (eq_div_iff (hb0 x)).1 (hab x)
        rw [this]; exact ha x⟩
    have hR' : ∀ x ∈ R', ∃ c ∈ R, c ≠ 0 ∧ c⁻¹ ∈ U ∧ x * c ∈ R := by
      intro x hx
      rw [← ht] at hx
      induction hx using Subring.closure_induction with
      | mem x hx => exact ht' x hx
      | zero => exact ⟨1, R.one_mem, one_ne_zero, by simp [U.one_mem], by simp [R.zero_mem]⟩
      | one => exact ⟨1, R.one_mem, one_ne_zero, by simp [U.one_mem], by simp [R.one_mem]⟩
      | add x y _ _ hx hy =>
        obtain ⟨c, h1, h2, h3, h4⟩ := hx
        obtain ⟨d, h1', h2', h3', h4'⟩ := hy
        refine ⟨c * d, R.mul_mem h1 h1', mul_ne_zero h2 h2', by rw [mul_inv]; exact U.mul_mem h3 h3', ?_⟩
        have : (x + y) * (c * d) = (x * c) * d + (y * d) * c := by ring
        rw [this]
        exact R.add_mem (R.mul_mem h4 h1') (R.mul_mem h4' h1)
      | neg x _ hx =>
        obtain ⟨c, h1, h2, h3, h4⟩ := hx
        exact ⟨c, h1, h2, h3, by rw [neg_mul]; exact R.neg_mem h4⟩
      | mul x y _ _ hx hy =>
        obtain ⟨c, h1, h2, h3, h4⟩ := hx
        obtain ⟨d, h1', h2', h3', h4'⟩ := hy
        refine ⟨c * d, R.mul_mem h1 h1', mul_ne_zero h2 h2', by rw [mul_inv]; exact U.mul_mem h3 h3', ?_⟩
        have : (x * y) * (c * d) = (x * c) * (y * d) := by ring
        rw [this]
        exact R.mul_mem h4 h4'
    refine fractions R U _ rfl fun x hx => ?_
    rcases hw x hx with h | h | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨1, R.one_mem, one_ne_zero, by simp [U.one_mem], by
        rw [mul_one, ← hs]; exact Subring.subset_closure h⟩
    · exact ht' x h
    · exact ⟨b y, hb y, hb0 y, mb y hy, by rw [inv_mul_cancel₀ (hb0 y)]; exact R.one_mem⟩
    · obtain ⟨c, h1, h2, h3, h4⟩ := hR' _ (hd y)
      refine ⟨d y * c, h4, mul_ne_zero (hd0 y) h2, by rw [mul_inv]; exact U.mul_mem (md y hy) h3, ?_⟩
      rw [← mul_assoc, inv_mul_cancel₀ (hd0 y), one_mul]; exact h1
  refine ⟨U, ⟨⟨w, rfl⟩, fun x => ⟨a x, l1 (ha x), b x, l1 (hb x), hb0 x, hab x⟩⟩, ⟨l1, ?_⟩, ⟨l2, ?_⟩⟩
  · refine key R₁ R₂ s t b a d hs ht ha hb hb0 hab hd hd0 mb md fun x hx => ?_
    simp only [w, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ((h | h) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))
  · refine key R₂ R₁ t s d a' b ht hs ha' hd hd0 had hb hb0 md mb fun x hx => ?_
    simp only [w, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ((h | h) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))

/-- The inclusion of integral closures. -/
def icMap (R U : Subring K) (h : R ≤ U) : IntCl R →+* IntCl U where
  toFun x := ⟨x.1, by
    obtain ⟨p, hp, hpx⟩ := x.2
    refine ⟨p.map (Subring.inclusion h), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem transfer (R U : Subring K) (hU : IsModel U) (h : Refines R U) (Q : Ideal (IntCl U))
    (hQ : Q.IsMaximal) :
    (Q.comap (icMap R U h.1)).IsMaximal ∧ resCard R (Q.comap (icMap R U h.1)) = resCard U Q ∧
      ∀ g, IsGeomFrob U Q g → IsGeomFrob R (Q.comap (icMap R U h.1)) g := by
  obtain ⟨⟨s, hs⟩, -⟩ := hU
  let m : Ideal U := Q.comap (algebraMap U (IntCl U))
  have hm : m.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
  have hsurj := residue R U h.1 s hs h.2 m hm
  let φ := (Ideal.Quotient.mk m).comp (Subring.inclusion h.1)
  have hker : RingHom.ker φ = (Q.comap (icMap R U h.1)).comap (algebraMap R (IntCl R)) := by
    ext x
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk m _ = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Iff.rfl
  have hcard : resCard R (Q.comap (icMap R U h.1)) = resCard U Q := by
    unfold resCard
    rw [← hker]
    exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv
  refine ⟨?_, hcard, ?_⟩
  · let _ : Field (U ⧸ m) := Ideal.Quotient.field m
    have hk : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
    rw [hker] at hk
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hk
  · intro g hg x
    obtain ⟨y, hy, hyx⟩ := hg (icMap R U h.1 x)
    have hint : (g⁻¹ (x : SeparableClosure K) - (x : SeparableClosure K) ^ resCard U Q) ∈ IntCl R := by
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.pow_mem _ x.2 _)
      exact IsIntegral.map ((g⁻¹ : GalK K).toAlgHom.restrictScalars R) x.2
    refine ⟨⟨_, hint⟩, ?_, by rw [hcard]⟩
    have : icMap R U h.1 ⟨_, hint⟩ = y := Subtype.ext hyx.symm
    rw [Ideal.mem_comap, this]
    exact hy

theorem exists_model (hK : IsFinitelyGeneratedField K) (z : K) : ∃ R : Subring K, IsModel R ∧ z ∈ R := by
  classical
  obtain ⟨s, hs⟩ := hK
  refine ⟨Subring.closure ((insert z s : Finset K) : Set K), ⟨⟨_, rfl⟩, fun x => ?_⟩,
    Subring.subset_closure (by simp)⟩
  have hx : x ∈ Subfield.closure (s : Set K) := hs ▸ Subfield.mem_top x
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hle : Subring.closure (s : Set K) ≤ Subring.closure ((insert z s : Finset K) : Set K) :=
    Subring.closure_mono (by simp)
  by_cases hw0 : w = 0
  · exact ⟨0, Subring.zero_mem _, 1, Subring.one_mem _, one_ne_zero, by simp [hw0]⟩
  · exact ⟨y, hle hy, w, hle hw, hw0, rfl⟩

/-! ### Cyclotomic character of Frobenius -/

theorem frob_root (R : Subring K) (Q : Ideal (IntCl R)) (hQ : Q.IsMaximal) (g : GalK K)
    (hg : IsGeomFrob R Q g) (m : ℕ) (hm : ((m : K)⁻¹) ∈ R) (hm0 : (m : K) ≠ 0) (ζ : SeparableClosure K)
    (hζ : ζ ^ m = 1) : g⁻¹ ζ = ζ ^ resCard R Q := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
  have hint : IsIntegral R ζ := IsIntegral.of_pow hmpos (by rw [hζ]; exact isIntegral_one)
  let φ : IntCl R →ₐ[R] IntCl R := ((g⁻¹ : GalK K).toAlgHom.restrictScalars R).mapIntegralClosure
  have hφ : φ.IsArithFrobAt Q := by
    intro x
    obtain ⟨y, hy, hyx⟩ := hg x
    have : φ x - x ^ Nat.card (R ⧸ Q.under R) = y := Subtype.ext hyx.symm
    rw [this]; exact hy
  have hnot : ((m : ℕ) : IntCl R) ∉ Q := by
    intro h
    have h1 := Q.mul_mem_left (algebraMap R (IntCl R) ⟨_, hm⟩) h
    have h2 : algebraMap R (IntCl R) ⟨_, hm⟩ * ((m : ℕ) : IntCl R) = 1 := by
      have : (⟨_, hm⟩ : R) * ((m : ℕ) : R) = 1 := Subtype.ext (by
        change (m : K)⁻¹ * ((m : ℕ) : K) = 1
        exact inv_mul_cancel₀ hm0)
      rw [← map_natCast (algebraMap R (IntCl R)), ← map_mul, this, map_one]
    rw [h2] at h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have := hφ.apply_of_pow_eq_one (ζ := (⟨ζ, hint⟩ : IntCl R)) (m := m) (Subtype.ext hζ) hnot
  exact congrArg Subtype.val this

theorem cyc_frob (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (R : Subring K) (hR : (ℓ : K)⁻¹ ∈ R)
    (Q : Ideal (IntCl R)) (hQ : Q.IsMaximal) (g : GalK K) (hg : IsGeomFrob R Q g) :
    ((cyclotomicCharacter (SeparableClosure K) ℓ (g⁻¹ : GalK K).toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
      (resCard R Q : ℤ_[ℓ]) := by
  have : NeZero (ℓ : K) := ⟨hℓ⟩
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure K) (ℓ ^ n)
  have h1 := cyclotomicCharacter.spec ℓ (n := n) (g⁻¹ : GalK K).toRingEquiv ζ hζ.pow_eq_one
  have h2 := frob_root R Q hQ g hg (ℓ ^ n) (by push_cast; rw [← inv_pow]; exact R.pow_mem hR n)
    (by push_cast; exact pow_ne_zero _ hℓ) ζ hζ.pow_eq_one
  have h3 : ζ ^ _ = ζ ^ resCard R Q := h1.symm.trans h2
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have h4 : ζ ^ resCard R Q = ζ ^ (resCard R Q % ℓ ^ n) := by
    conv_rhs => rw [hζ.eq_orderOf]
    exact (pow_mod_orderOf ζ _).symm
  have h5 := hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ (NeZero.pos _)) (h3.trans h4)
  rw [map_natCast, ← ZMod.natCast_zmod_val ((PadicInt.toZModPow n) _), h5, ZMod.natCast_mod]

variable {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  (ρ : Representation ℚ_[ℓ] (GalK K) V)

/-- The cyclotomic character with values in `ℚ_ℓ`. -/
noncomputable def chi (K : Type) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] : GalK K →* ℚ_[ℓ] where
  toFun g := (((cyclotomicCharacter (SeparableClosure K) ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ])
  map_one' := by
    have : (1 : GalK K).toRingEquiv = 1 := rfl
    rw [this, map_one]; simp
  map_mul' g h := by
    have : (g * h : GalK K).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
    rw [this, map_mul]; simp

theorem chi_conj (g h : GalK K) : chi K ℓ (h * g * h⁻¹) = chi K ℓ g := by
  rw [map_mul, map_mul, mul_comm (chi K ℓ h), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem tate_iff (r : ℕ) (v : V) : IsTateClass ρ r v ↔ ∃ U : Subgroup (GalK K),
    IsOpen (U : Set (GalK K)) ∧ ∀ g ∈ U, (chi K ℓ g) ^ r • ρ g v = v := Iff.rfl

/-- Tate classes form a subrepresentation. -/
def tate (r : ℕ) : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v | IsTateClass ρ r v}
      zero_mem' := ⟨⊤, by simp, fun g _ => by simp⟩
      add_mem' := by
        rintro a b ⟨U, hU, h⟩ ⟨U', hU', h'⟩
        refine ⟨U ⊓ U', hU.inter hU', fun g hg => ?_⟩
        rw [map_add, smul_add, h g hg.1, h' g hg.2]
      smul_mem' := by
        rintro c a ⟨U, hU, h⟩
        refine ⟨U, hU, fun g hg => ?_⟩
        rw [map_smul, smul_comm, h g hg] }
  apply_mem_toSubmodule := by
    rintro k v ⟨U, hU, h⟩
    refine ⟨U.comap (MulAut.conj k⁻¹).toMonoidHom, ?_, fun g hg => ?_⟩
    · refine hU.preimage (f := fun x : GalK K => k⁻¹ * x * k⁻¹⁻¹) ?_
      fun_prop
    · have hg' : k⁻¹ * g * k⁻¹⁻¹ ∈ U := hg
      have h1 := h _ hg'
      have h2 : ρ g (ρ k v) = ρ k (ρ (k⁻¹ * g * k⁻¹⁻¹) v) := by
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
        congr 2
        group
      have h3 : chi K ℓ (k⁻¹ * g * k⁻¹⁻¹) = chi K ℓ g := chi_conj _ _
      change (chi K ℓ g) ^ r • ρ g (ρ k v) = ρ k v
      rw [h2, ← map_smul]
      congr 1
      rw [← h3]
      exact h1

theorem tate_effective [FiniteDimensional ℚ_[ℓ] V] (hK : IsFinitelyGeneratedField K)
    (hℓ : (ℓ : K) ≠ 0) (r : ℕ) : IsEffective ρ r (tate ρ r) := by
  obtain ⟨R, hR, hRℓ⟩ := exists_model hK (ℓ : K)⁻¹
  refine ⟨R, hR, fun Q hQ g hg α hα => ?_⟩
  -- a uniform power of `g` acts on all Tate classes by the character
  have hpow : ∀ v ∈ (tate ρ r).toSubmodule, ∃ n : ℕ, 0 < n ∧
      ∀ j, (chi K ℓ (g ^ (n * j))) ^ r • ρ (g ^ (n * j)) v = v := by
    rintro v ⟨U, hU, h⟩
    have : Finite (GalK K ⧸ U) := U.quotient_finite_of_isOpen hU
    have hi : U.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    obtain ⟨n, hn, -, hgn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi g
    exact ⟨n, hn, fun j => h _ (by rw [pow_mul]; exact U.pow_mem hgn j)⟩
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian (tate ρ r).toSubmodule : _)
  have hmem : ∀ v ∈ t, v ∈ (tate ρ r).toSubmodule := fun v hv => ht ▸ Submodule.subset_span hv
  choose! n hn hnj using hpow
  let M := ∏ v ∈ t, n v
  have hM : 0 < M := Finset.prod_pos fun v hv => hn v (hmem v hv)
  have hall : ∀ v ∈ (tate ρ r).toSubmodule, (chi K ℓ (g ^ M)) ^ r • ρ (g ^ M) v = v := by
    intro v hv
    rw [← ht] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem n hv
      have := hnj v (hmem v hv) j
      rw [← hj] at this
      exact this
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, smul_add, ha, hb]
    | smul c a _ ha => rw [map_smul, smul_comm, ha]
  set q := resCard R Q with hq
  have hchi : chi K ℓ g * (q : ℚ_[ℓ]) = 1 := by
    have h1 := cyc_frob ℓ hℓ R hRℓ Q hQ g hg
    have h2 : chi K ℓ g⁻¹ = (q : ℚ_[ℓ]) := by
      change (((cyclotomicCharacter (SeparableClosure K) ℓ (g⁻¹ : GalK K).toRingEquiv : ℤ_[ℓ]ˣ) :
        ℤ_[ℓ]) : ℚ_[ℓ]) = _
      rw [h1]; simp [hq]
    rw [← h2, ← map_mul, mul_inv_cancel, map_one]
  have hann : aeval ((tate ρ r).toRepresentation g) (X ^ M - C ((q : ℚ_[ℓ]) ^ (r * M))) = 0 := by
    ext ⟨v, hv⟩
    rw [coe_aeval]
    have h1 := hall v hv
    have h2 : ρ (g ^ M) v = ((q : ℚ_[ℓ]) ^ (r * M)) • v := by
      conv_rhs => rw [← h1]
      rw [smul_smul, map_pow (chi K ℓ), ← pow_mul, mul_comm M r, ← mul_pow, mul_comm (q : ℚ_[ℓ]), hchi, one_pow,
        one_smul]
    rw [map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply, ← map_pow, Module.algebraMap_end_apply]
    change ρ (g ^ M) v - _ = 0
    rw [h2, sub_self]
  have h1 := annih _ _ hann α hα
  rw [map_sub, map_pow, aeval_X, aeval_C, map_pow, map_natCast, sub_eq_zero] at h1
  have hq0 : (q : AlgebraicClosure ℚ_[ℓ]) ≠ 0 := by
    intro h0
    have : (q : ℚ_[ℓ]) = 0 := by
      have h0' : ((q : ℕ) : AlgebraicClosure ℚ_[ℓ]) = ((0 : ℕ) : AlgebraicClosure ℚ_[ℓ]) := by simpa using h0
      have := Nat.cast_injective h0'
      simp [this]
    rw [this, mul_zero] at hchi
    exact zero_ne_one hchi
  refine IsIntegral.of_pow hM ?_
  rw [div_pow, h1]
  push_cast
  rw [← pow_mul, div_self (pow_ne_zero _ hq0)]
  exact isIntegral_one

theorem sup_effective {r : ℕ} {W₁ W₂ : Subrepresentation ρ} (h₁ : IsEffective ρ r W₁)
    (h₂ : IsEffective ρ r W₂) : IsEffective ρ r (W₁ ⊔ W₂) := by
  obtain ⟨R₁, m₁, h₁⟩ := h₁
  obtain ⟨R₂, m₂, h₂⟩ := h₂
  obtain ⟨U, hU, r₁, r₂⟩ := common R₁ R₂ m₁ m₂
  refine ⟨U, hU, fun Q hQ g hg α hα => ?_⟩
  obtain ⟨a1, a2, a3⟩ := transfer R₁ U hU r₁ Q hQ
  obtain ⟨b1, b2, b3⟩ := transfer R₂ U hU r₂ Q hQ
  rcases root_sup W₁ W₂ g α hα with h | h
  · have := h₁ _ a1 g (a3 g hg) α h
    rwa [a2] at this
  · have := h₂ _ b1 g (b3 g hg) α h
    rwa [b2] at this

theorem bot_effective (hK : IsFinitelyGeneratedField K) (r : ℕ) :
    IsEffective ρ r (⊥ : Subrepresentation ρ) := by
  obtain ⟨R, hR, -⟩ := exists_model hK 0
  refine ⟨R, hR, fun Q _ g _ α hα => ?_⟩
  exfalso
  have h : aeval ((⊥ : Subrepresentation ρ).toRepresentation g) (1 : ℚ_[ℓ][X]) = 0 := by
    ext ⟨v, hv⟩
    have hv : v = 0 := hv
    subst hv
    rw [coe_aeval]; simp
  have := annih _ _ h α hα
  simp at this

theorem mono_effective {r r' : ℕ} (h : r ≤ r') {W : Subrepresentation ρ} (hW : IsEffective ρ r' W) :
    IsEffective ρ r W := by
  obtain ⟨R, hR, hW⟩ := hW
  refine ⟨R, hR, fun Q hQ g hg α hα => ?_⟩
  have h1 := hW Q hQ g hg α hα
  by_cases h0 : (resCard R Q : AlgebraicClosure ℚ_[ℓ]) = 0
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rcases Nat.eq_zero_or_pos r' with rfl | hr'
      · exact h1
      · exfalso
        have hfin : resCard R Q ≠ 0 := by
          intro hz
          obtain ⟨y, hy, hyx⟩ := hg 0
          rw [hz, pow_zero] at hyx
          have h2 : y = -1 := Subtype.ext (by rw [hyx]; simp)
          rw [h2] at hy
          exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using Q.neg_mem hy))
        exact hfin (by exact_mod_cast h0)
    · push_cast
      rw [h0, zero_pow hr.ne', div_zero]; exact isIntegral_zero
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : α / ((resCard R Q ^ r : ℕ) : AlgebraicClosure ℚ_[ℓ]) =
        α / ((resCard R Q ^ (r + k) : ℕ) : AlgebraicClosure ℚ_[ℓ]) * ((resCard R Q ^ k : ℕ) : AlgebraicClosure ℚ_[ℓ]) := by
      push_cast
      rw [pow_add]
      field_simp
    rw [this]
    refine h1.mul ?_
    rw [← map_natCast (algebraMap ℤ (AlgebraicClosure ℚ_[ℓ]))]
    exact isIntegral_algebraMap

theorem exists_greatest [FiniteDimensional ℚ_[ℓ] V] (hK : IsFinitelyGeneratedField K) (r : ℕ) :
    ∃ N : Subrepresentation ρ, IsGreatest {W | IsEffective ρ r W} N := by
  let S : Set (Submodule ℚ_[ℓ] V) := {p | ∃ W : Subrepresentation ρ, IsEffective ρ r W ∧ W.toSubmodule = p}
  obtain ⟨p, ⟨N, hN, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
    (inferInstance : IsNoetherian ℚ_[ℓ] V) S ⟨_, ⊥, bot_effective ρ hK r, rfl⟩
  refine ⟨N, hN, fun W hW => ?_⟩
  have h1 := hmax _ ⟨N ⊔ W, sup_effective ρ hN hW, rfl⟩
  have h2 : N.toSubmodule ≤ (N ⊔ W).toSubmodule := le_sup_left (α := Submodule ℚ_[ℓ] V)
  have h3 : N.toSubmodule = (N ⊔ W).toSubmodule := by
    by_contra hne
    exact h1 (lt_of_le_of_ne h2 hne)
  intro v hv
  change v ∈ N.toSubmodule
  rw [h3]
  exact (le_sup_right : W.toSubmodule ≤ N.toSubmodule ⊔ W.toSubmodule) hv

/-! ### Finite base fields -/

theorem model_top [Finite K] (R : Subring K) (hR : IsModel R) : R = ⊤ := by
  have := Fintype.ofFinite K
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hR.2 x
  have h1 : b ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one b hb0
  have h2 : 1 < Fintype.card K := Fintype.one_lt_card
  have h3 : b⁻¹ = b ^ (Fintype.card K - 1 - 1) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega), h1]
  rw [div_eq_mul_inv, h3]
  exact R.mul_mem ha (R.pow_mem hb _)

theorem finite_frob [Finite K] (Q : Ideal (IntCl (⊤ : Subring K))) (hQ : Q.IsMaximal) :
    resCard ⊤ Q = Nat.card K ∧ ∀ g : GalK K, IsGeomFrob ⊤ Q g ↔
      ∀ x : SeparableClosure K, g⁻¹ x = x ^ Nat.card K := by
  have hint : ∀ x : SeparableClosure K, x ∈ IntCl (⊤ : Subring K) := by
    intro x
    obtain ⟨p, hp, hpx⟩ := (Algebra.IsIntegral.isIntegral (R := K) x)
    refine ⟨p.map (Subring.topEquiv.symm : K ≃+* (⊤ : Subring K)).toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  have hbot : ∀ y ∈ Q, y = 0 := by
    intro y hy
    by_contra h0
    have h0' : (y : SeparableClosure K) ≠ 0 := fun h => h0 (Subtype.ext h)
    refine hQ.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have : (⟨(y : SeparableClosure K)⁻¹, hint _⟩ : IntCl (⊤ : Subring K)) * y = 1 :=
      Subtype.ext (inv_mul_cancel₀ h0')
    rw [← this]
    exact Q.mul_mem_left _ hy
  have hcard : resCard ⊤ Q = Nat.card K := by
    unfold resCard
    have : Q.comap (algebraMap (⊤ : Subring K) (IntCl (⊤ : Subring K))) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have h1 := hbot _ hx
      have h2 : algebraMap K (SeparableClosure K) (x : K) = 0 := congrArg Subtype.val h1
      have h3 : (x : K) = 0 := by simpa using h2
      exact Subtype.ext h3
    rw [this]
    exact Nat.card_congr ((RingEquiv.quotientBot _).toEquiv.trans Subring.topEquiv.toEquiv)
  refine ⟨hcard, fun g => ⟨fun h x => ?_, fun h x => ⟨0, Q.zero_mem, ?_⟩⟩⟩
  · obtain ⟨y, hy, hyx⟩ := h ⟨x, hint x⟩
    rw [hbot y hy, hcard] at hyx
    exact (sub_eq_zero.1 hyx.symm)
  · rw [hcard, h, sub_self]; rfl

theorem finite_clause (hK : IsFinitelyGeneratedField K) [Finite K] (F : GalK K)
    (hF : ∀ x : SeparableClosure K, F⁻¹ x = x ^ Nat.card K) (r : ℕ) (W : Subrepresentation ρ) :
    IsEffective ρ r W ↔ EigenvaluesDivisible (W.toRepresentation F) (Nat.card K ^ r) := by
  constructor
  · rintro ⟨R, hR, h⟩
    obtain rfl := model_top R hR
    obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (IntCl (⊤ : Subring K))
    obtain ⟨h1, h2⟩ := finite_frob Q hQ
    have := h Q hQ F ((h2 F).2 hF)
    rwa [h1] at this
  · intro h
    obtain ⟨R, hR, -⟩ := exists_model hK 0
    refine ⟨R, hR, ?_⟩
    obtain rfl := model_top R hR
    intro Q hQ g hg
    obtain ⟨h1, h2⟩ := finite_frob Q hQ
    have hgF : g = F := by
      apply inv_injective
      ext x
      rw [(h2 g).1 hg, hF]
    rw [h1, hgF]
    exact h

end GT

theorem OMA.solution : type_of% @OMA.S_mo_345657.main := by
  intro K _ hK ℓ _ hℓ V _ _ _ ρ
  refine ⟨?_, fun hfin F hF r W => GT.finite_clause ρ hK F hF r W⟩
  choose N hN using GT.exists_greatest ρ hK
  refine ⟨N, hN, fun r r' h => (hN r).2 (GT.mono_effective ρ h (hN r').1), fun r v hv => ?_⟩
  exact (hN r).2 (GT.tate_effective ρ hK hℓ r) hv
