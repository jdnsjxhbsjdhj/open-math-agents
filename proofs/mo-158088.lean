import OMAStatements.S_mo_158088
import Mathlib

open MvPolynomial OMA.S_mo_158088

namespace Aux158088

variable {k : Type} [Field k] {n : ℕ}

theorem smul_mk (K : Ideal (MvPolynomial (Fin (n + 1)) k)) (c b : MvPolynomial (Fin (n + 1)) k) :
    c • Ideal.Quotient.mk K b = Ideal.Quotient.mk K (c * b) := rfl


/-- components of a multiple of a homogeneous element -/
theorem comp_mul (a u : MvPolynomial (Fin (n + 1)) k) {e : ℕ} (hu : u.IsHomogeneous e) (d : ℕ) :
    ∃ r : MvPolynomial (Fin (n + 1)) k, homogeneousComponent d (a * u) = r * u ∧
      ∀ b : MvPolynomial (Fin (n + 1)) k, b.IsHomogeneous e → (r * b).IsHomogeneous d := by
  letI : GradedAlgebra (homogeneousSubmodule (Fin (n + 1)) k) := MvPolynomial.gradedAlgebra
  have hkey : homogeneousComponent d (a * u) =
      (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) k) (a * u) d : MvPolynomial (Fin (n + 1)) k) :=
    (decomposition.decompose'_apply (a * u) d).symm
  by_cases hed : e ≤ d
  · refine ⟨homogeneousComponent (d - e) a, ?_, ?_⟩
    · rw [hkey, DirectSum.coe_decompose_mul_of_right_mem_of_le (homogeneousSubmodule (Fin (n + 1)) k) hu hed]
      congr 1
      exact decomposition.decompose'_apply a (d - e)
    · intro b hb
      have := (homogeneousComponent_isHomogeneous (d - e) a).mul hb
      rwa [Nat.sub_add_cancel hed] at this
  · refine ⟨0, ?_, ?_⟩
    · rw [hkey, DirectSum.coe_decompose_mul_of_right_mem_of_not_le (homogeneousSubmodule (Fin (n + 1)) k) hu hed,
        zero_mul]
    · intro b _
      rw [zero_mul]
      exact isHomogeneous_zero _ _ _

theorem comp_self {a : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (ha : a.IsHomogeneous d) :
    homogeneousComponent d a = a := by
  rw [homogeneousComponent_of_mem ha, if_pos rfl]

/-- extension of a map on I to I + (u), with value zero on u -/
theorem extend {I K : Ideal (MvPolynomial (Fin (n + 1)) k)} (hI : Homog I) {u : MvPolynomial (Fin (n + 1)) k} {e : ℕ}
    (hu : u.IsHomogeneous e) (hreg : ∀ a, a * u ∈ I → a ∈ I) (huK : u ∈ K) (g : NormalSection I K) :
    ∃ ψ : NormalSection (I ⊔ Ideal.span {u}) K,
      ∀ (a r : MvPolynomial (Fin (n + 1)) k) (ha : a ∈ I) (hz : a + r * u ∈ I ⊔ Ideal.span {u}),
        ψ.1 ⟨a + r * u, hz⟩ = g.1 ⟨a, ha⟩ := by
  classical
  let J := I ⊔ Ideal.span {u}
  have hmem : ∀ q : I × MvPolynomial (Fin (n + 1)) k, (q.1 : MvPolynomial (Fin (n + 1)) k) + q.2 * u ∈ J := fun q =>
    Submodule.add_mem_sup q.1.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self u))
  let π : (I × MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k] J :=
    { toFun := fun q => ⟨q.1 + q.2 * u, hmem q⟩
      map_add' := fun p q => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        ring
      map_smul' := fun c q => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  have hπ : Function.Surjective π := by
    rintro ⟨z, hz⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hz
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    exact ⟨(⟨a, ha⟩, r), Subtype.ext hab⟩
  let Γ : (I × MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k] (MvPolynomial (Fin (n + 1)) k ⧸ K) :=
    g.1.comp (LinearMap.fst _ _ _)
  have hker : LinearMap.ker π ≤ LinearMap.ker Γ := by
    rintro ⟨⟨a, ha⟩, r⟩ hq
    have h0 : a + r * u = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hq)
    have h1 : a = -(r * u) := eq_neg_of_add_eq_zero_left h0
    have hr : r ∈ I := by
      apply hreg
      have : r * u = -a := by rw [h1, neg_neg]
      rw [this]
      exact I.neg_mem ha
    rw [LinearMap.mem_ker]
    change g.1 ⟨a, ha⟩ = 0
    have h2 : (⟨a, ha⟩ : I) = (-u) • ⟨r, hr⟩ := by
      apply Subtype.ext
      change a = (-u) * r
      rw [h1]; ring
    rw [h2, map_smul]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g.1 ⟨r, hr⟩)
    rw [← hb, smul_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact K.mul_mem_right _ (K.neg_mem huK)
  let ψ : J →ₗ[MvPolynomial (Fin (n + 1)) k] (MvPolynomial (Fin (n + 1)) k ⧸ K) :=
    ((LinearMap.ker π).liftQ Γ hker).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hψ : ∀ q, ψ (π q) = Γ q := by
    intro q
    have h3 : (π.quotKerEquivOfSurjective hπ).symm (π q) = (LinearMap.ker π).mkQ q := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (LinearMap.ker π).liftQ Γ hker ((π.quotKerEquivOfSurjective hπ).symm (π q)) = _
    rw [h3]
    simp
  have hψ2 : ∀ (a r : MvPolynomial (Fin (n + 1)) k) (ha : a ∈ I) (hz : a + r * u ∈ J),
      ψ ⟨a + r * u, hz⟩ = g.1 ⟨a, ha⟩ := fun a r ha hz => hψ (⟨a, ha⟩, r)
  refine ⟨⟨ψ, ?_⟩, hψ2⟩
  rintro d ⟨z, hz⟩ hd
  obtain ⟨⟨⟨a, ha⟩, r⟩, hq⟩ := hπ ⟨z, hz⟩
  have hz1 : a + r * u = z := congrArg Subtype.val hq
  obtain ⟨r', hr', -⟩ := comp_mul r u hu d
  have hz2 : homogeneousComponent d a + r' * u = z := by
    rw [← hr', ← map_add, hz1]
    exact comp_self hd
  obtain ⟨b, hb, hgb⟩ := g.2 d ⟨_, hI a ha d⟩ (homogeneousComponent_isHomogeneous d a)
  refine ⟨b, hb, ?_⟩
  subst hz2
  rw [hψ2 _ _ (hI a ha d) hz, hgb]

theorem mk_rep {K : Ideal (MvPolynomial (Fin (n + 1)) k)} (x : MvPolynomial (Fin (n + 1)) k ⧸ K) :
    ∃ b, x = Ideal.Quotient.mk K b := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨b, hb.symm⟩

theorem mk_le {K K' : Ideal (MvPolynomial (Fin (n + 1)) k)} (h : K ≤ K') {b b' : MvPolynomial (Fin (n + 1)) k}
    (hb : Ideal.Quotient.mk K b = Ideal.Quotient.mk K b') : Ideal.Quotient.mk K' b = Ideal.Quotient.mk K' b' :=
  Ideal.Quotient.eq.2 (h (Ideal.Quotient.eq.1 hb))

/-- restriction of a normal section to a smaller subscheme -/
theorem push {I K K' : Ideal (MvPolynomial (Fin (n + 1)) k)} (h : K ≤ K') (g : NormalSection I K) :
    ∃ g' : NormalSection I K', RestrictsTo g g' := by
  have h1 : ∀ (a : I) b, g.1 a = Ideal.Quotient.mk K b →
      (Submodule.factor h).comp g.1 a = Ideal.Quotient.mk K' b := by
    intro a b hb
    rw [LinearMap.comp_apply, hb]
    rfl
  refine ⟨⟨(Submodule.factor h).comp g.1, ?_⟩, h1⟩
  intro d a ha
  obtain ⟨b, hb, hgb⟩ := g.2 d a ha
  exact ⟨b, hb, h1 a b hgb⟩

/-- restriction of a map from a larger ideal -/
noncomputable def res {I J K : Ideal (MvPolynomial (Fin (n + 1)) k)} (h : I ≤ J) (φ : NormalSection J K) : NormalSection I K :=
  ⟨φ.1.comp (Submodule.inclusion h), fun d a ha => φ.2 d ⟨a.1, h a.2⟩ ha⟩

theorem thick_le (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (h : MvPolynomial (Fin (n + 1)) k) {m : ℕ} (hm : 1 ≤ m) :
    thick I h m ≤ thick I h 1 := by
  apply sup_le_sup_left
  rw [Ideal.span_le, Set.singleton_subset_iff, pow_one]
  exact Ideal.mem_span_singleton.2 (dvd_pow_self h (by omega))

theorem reg_pow {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {h : MvPolynomial (Fin (n + 1)) k}
    (hreg : ∀ a, a * h ∈ I → a ∈ I) (m : ℕ) : ∀ a, a * h ^ m ∈ I → a ∈ I := by
  induction m with
  | zero => intro a ha; simpa using ha
  | succ m ih =>
    intro a ha
    apply ih
    apply hreg
    rwa [mul_assoc, ← pow_succ]

theorem pow_mem_thick (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (h : MvPolynomial (Fin (n + 1)) k) (m : ℕ) :
    h ^ m ∈ thick I h m := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem h_mem_thick (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (h : MvPolynomial (Fin (n + 1)) k) :
    h ∈ thick I h 1 := by simpa using pow_mem_thick I h 1

/-- a deformation of Z kills multiples of h^m, m at least 2 -/
theorem kill {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {h : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hm : 2 ≤ m)
    (φ : Deformation (thick I h 1)) (r : MvPolynomial (Fin (n + 1)) k) (hr : r * h ^ m ∈ thick I h 1) :
    φ.1 ⟨r * h ^ m, hr⟩ = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
  have h1 : (⟨r * h ^ (l + 2), hr⟩ : thick I h 1) = (r * h ^ (l + 1)) • ⟨h, h_mem_thick I h⟩ := by
    apply Subtype.ext
    change r * h ^ (l + 2) = r * h ^ (l + 1) * h
    ring
  rw [h1, map_smul]
  obtain ⟨b, hb⟩ := mk_rep (φ.1 ⟨h, h_mem_thick I h⟩)
  rw [hb, smul_mk, Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_left
  rw [pow_succ]
  exact Ideal.mul_mem_left _ _ (h_mem_thick I h)

section

variable {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {h : MvPolynomial (Fin (n + 1)) k}

theorem lift_of (hI : Homog I) (hh : h.IsHomogeneous 1) (hreg : ∀ a, a * h ∈ I → a ∈ I) {m : ℕ} (hm : 2 ≤ m)
    (φ : Deformation (thick I h 1)) (g₀ : NormalSection I (thick I h 1)) (hg₀ : IsRestrictionToX φ g₀)
    (g : NormalSection I (thick I h m)) (hg : RestrictsTo g g₀) : ∃ ψ : Deformation (thick I h m), LiftsTo φ ψ := by
  obtain ⟨ψ, hψ⟩ := extend hI (hh.pow m) (reg_pow hreg m) (pow_mem_thick I h m) g
  refine ⟨ψ, ?_⟩
  intro a ha ha' b hb
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 ha'
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  subst hxy
  have h1 := hψ x r hx ha'
  have h2 : g.1 ⟨x, hx⟩ = Ideal.Quotient.mk _ b := h1.symm.trans hb
  have h3 := hg _ _ h2
  have hx1 : x ∈ thick I h 1 := Ideal.mem_sup_left hx
  have hr1 : r * h ^ m ∈ thick I h 1 := thick_le I h (by omega) (Ideal.mul_mem_left _ _ (pow_mem_thick I h m))
  have h4 : (⟨x + r * h ^ m, ha⟩ : thick I h 1) = ⟨x, hx1⟩ + ⟨r * h ^ m, hr1⟩ := rfl
  rw [h4, map_add, kill hm φ r hr1, add_zero, ← hg₀ x hx hx1, h3]

theorem of_lift {m : ℕ} (hm : 2 ≤ m) (φ : Deformation (thick I h 1)) (g₀ : NormalSection I (thick I h 1))
    (hg₀ : IsRestrictionToX φ g₀) (ψ : Deformation (thick I h m)) (hψ : LiftsTo φ ψ) :
    ∃ g : NormalSection I (thick I h m), RestrictsTo g g₀ := by
  refine ⟨res le_sup_left ψ, ?_⟩
  rintro ⟨a, ha⟩ b hb
  rw [hg₀ a ha (Ideal.mem_sup_left ha)]
  exact hψ a _ (Ideal.mem_sup_left ha) b hb

theorem extend_one (hI : Homog I) (hh : h.IsHomogeneous 1) (hreg : ∀ a, a * h ∈ I → a ∈ I)
    (g₀ : NormalSection I (thick I h 1)) : ∃ φ : Deformation (thick I h 1), IsRestrictionToX φ g₀ := by
  obtain ⟨φ, hφ⟩ := extend hI (hh.pow 1) (reg_pow hreg 1) (pow_mem_thick I h 1) g₀
  refine ⟨φ, ?_⟩
  intro a ha ha'
  have h0 : a = a + 0 * h ^ 1 := by rw [zero_mul, add_zero]
  have ha2 : a + 0 * h ^ 1 ∈ I ⊔ Ideal.span {h ^ 1} := h0 ▸ ha'
  have h2 : (⟨a, ha'⟩ : thick I h 1) = ⟨a + 0 * h ^ 1, ha2⟩ := Subtype.ext h0
  rw [h2]
  exact (hφ a 0 ha ha2).symm

theorem all_lift (hI : Homog I) (hh : h.IsHomogeneous 1) (hreg : ∀ a, a * h ∈ I → a ∈ I)
    (hs : ∀ g₀ : NormalSection I (thick I h 1), ∃ g : NormalSection I I, RestrictsTo g g₀) {m : ℕ} (hm : 2 ≤ m)
    (φ : Deformation (thick I h 1)) : ∃ ψ : Deformation (thick I h m), LiftsTo φ ψ := by
  obtain ⟨g, hg⟩ := hs (res le_sup_left φ)
  obtain ⟨g', hg'⟩ := push (le_sup_left : I ≤ thick I h m) g
  refine lift_of hI hh hreg hm φ (res le_sup_left φ) (fun a ha ha' => rfl) g' ?_
  intro a b hb
  obtain ⟨b', hb'⟩ := mk_rep (g.1 a)
  rw [hg a b' hb']
  exact mk_le (thick_le I h (by omega)) ((hg' a b' hb').symm.trans hb)

end

/-- the coefficients of a relation between the members of a regular sequence lie in the ideal -/
theorem syz (R : Type) [CommRing R] (c : ℕ) : ∀ (f : Fin c → R),
    (∀ (i : Fin c) (a : R), a * f i ∈ Ideal.span (f '' {j | j < i}) → a ∈ Ideal.span (f '' {j | j < i})) →
    ∀ a : Fin c → R, ∑ i, a i * f i = 0 → ∀ i, a i ∈ Ideal.span (Set.range f) := by
  induction c with
  | zero => intro f _ a _ i; exact i.elim0
  | succ c ih =>
    intro f hf a ha
    let f' : Fin c → R := fun i => f i.castSucc
    have himg : ∀ i : Fin c, f '' {j | j < i.castSucc} = f' '' {j | j < i} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' : j.val < i.val := hj
        exact ⟨⟨j.val, by omega⟩, hj', rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.castSucc, hj, rfl⟩
    have hlast : f '' {j | j < Fin.last c} = Set.range f' := by
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' : j.val < c := hj
        exact ⟨⟨j.val, hj'⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩
    have hf' : ∀ (i : Fin c) (a : R), a * f' i ∈ Ideal.span (f' '' {j | j < i}) →
        a ∈ Ideal.span (f' '' {j | j < i}) := by
      intro i a h
      rw [← himg] at h ⊢
      exact hf i.castSucc a h
    have hsub : Ideal.span (Set.range f') ≤ Ideal.span (Set.range f) := by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    rw [Fin.sum_univ_castSucc] at ha
    have h1 : a (Fin.last c) ∈ Ideal.span (Set.range f') := by
      rw [← hlast]
      apply hf
      rw [hlast]
      have h2 : a (Fin.last c) * f (Fin.last c) = -∑ i : Fin c, a i.castSucc * f' i :=
        eq_neg_of_add_eq_zero_right ha
      rw [h2]
      apply Ideal.neg_mem_iff _ |>.2
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨b, hb⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
    have h3 : ∑ i : Fin c, (a i.castSucc + b i * f (Fin.last c)) * f' i = 0 := by
      have : ∑ i : Fin c, (a i.castSucc + b i * f (Fin.last c)) * f' i =
          ∑ i : Fin c, a i.castSucc * f' i + (∑ i, b i * f' i) * f (Fin.last c) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hb]
      exact ha
    have h4 := ih f' hf' _ h3
    intro i
    refine Fin.lastCases (hsub h1) (fun i => ?_) i
    have h5 := hsub (h4 i)
    have h6 : b i * f (Fin.last c) ∈ Ideal.span (Set.range f) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    exact (Ideal.add_mem_iff_left _ h6).1 h5

theorem ci {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {K : Ideal (MvPolynomial (Fin (n + 1)) k)} (hIK : I ≤ K) (c : ℕ)
    (f : Fin c → MvPolynomial (Fin (n + 1)) k) (e : Fin c → ℕ) (hIf : I = Ideal.span (Set.range f))
    (hf : ∀ i, (f i).IsHomogeneous (e i))
    (hreg : ∀ (i : Fin c) (a : MvPolynomial (Fin (n + 1)) k),
      a * f i ∈ Ideal.span (f '' {j | j < i}) → a ∈ Ideal.span (f '' {j | j < i}))
    (g₀ : NormalSection I K) : ∃ g : NormalSection I I, RestrictsTo g g₀ := by
  classical
  have hfI : ∀ i, f i ∈ I := fun i => hIf ▸ Ideal.subset_span ⟨i, rfl⟩
  choose b hb hgb using fun i => g₀.2 (e i) ⟨f i, hfI i⟩ (hf i)
  let π : (Fin c → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k] I :=
    { toFun := fun a => ⟨∑ i, a i * f i, Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hfI i)⟩
      map_add' := fun p q => by
        apply Subtype.ext
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        apply Subtype.ext
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hπ : Function.Surjective π := by
    rintro ⟨z, hz⟩
    have hz' := hz
    rw [hIf] at hz'
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hz'
    exact ⟨a, Subtype.ext ha⟩
  let Γ : (Fin c → MvPolynomial (Fin (n + 1)) k) →ₗ[MvPolynomial (Fin (n + 1)) k] (MvPolynomial (Fin (n + 1)) k ⧸ I) :=
    { toFun := fun a => Ideal.Quotient.mk I (∑ i, a i * b i)
      map_add' := fun p q => by
        rw [← map_add]
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        rw [RingHom.id_apply, smul_mk]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker π ≤ LinearMap.ker Γ := by
    intro a ha
    have h0 : ∑ i, a i * f i = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 ha)
    have h1 := syz _ c f hreg a h0
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk I (∑ i, a i * b i) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hIf ▸ h1 i)
  let ψ : I →ₗ[MvPolynomial (Fin (n + 1)) k] (MvPolynomial (Fin (n + 1)) k ⧸ I) :=
    ((LinearMap.ker π).liftQ Γ hker).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  have hψ : ∀ q, ψ (π q) = Γ q := by
    intro q
    have h3 : (π.quotKerEquivOfSurjective hπ).symm (π q) = (LinearMap.ker π).mkQ q := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (LinearMap.ker π).liftQ Γ hker ((π.quotKerEquivOfSurjective hπ).symm (π q)) = _
    rw [h3]
    simp
  have hg₀ : ∀ q, g₀.1 (π q) = Ideal.Quotient.mk K (∑ i, q i * b i) := by
    intro q
    have h1 : π q = ∑ i, q i • (⟨f i, hfI i⟩ : I) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      rfl
    rw [h1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hgb, smul_mk]
  refine ⟨⟨ψ, ?_⟩, ?_⟩
  · rintro d ⟨z, hz⟩ hd
    obtain ⟨a, ha⟩ := hπ ⟨z, hz⟩
    have hz1 : ∑ i, a i * f i = z := congrArg Subtype.val ha
    choose r hr1 hr2 using fun i => comp_mul (a i) (f i) (hf i) d
    have hz2 : π r = ⟨z, hz⟩ := by
      apply Subtype.ext
      change ∑ i, r i * f i = z
      calc _ = ∑ i, homogeneousComponent d (a i * f i) := Finset.sum_congr rfl fun i _ => (hr1 i).symm
        _ = homogeneousComponent d z := by rw [← map_sum, hz1]
        _ = z := comp_self hd
    refine ⟨∑ i, r i * b i, ?_, ?_⟩
    · exact IsHomogeneous.sum _ _ _ fun i _ => hr2 i _ (hb i)
    · change ψ ⟨z, hz⟩ = _
      rw [← hz2, hψ]
      rfl
  · intro a x hx
    obtain ⟨q, rfl⟩ := hπ a
    rw [hg₀]
    exact mk_le hIK ((hψ q).symm.trans hx)

end Aux158088

open Aux158088 in
theorem OMA.solution : type_of% @OMA.S_mo_158088.main := by
  intro k _ n I h hI hh hreg
  refine ⟨fun m hm => ⟨?_, ?_⟩, fun hs m hm φ => all_lift hI hh hreg hs hm φ, ?_⟩
  · intro φ
    refine ⟨res le_sup_left φ, fun a ha ha' => rfl, ?_, ?_⟩
    · rintro ⟨ψ, hψ⟩
      exact of_lift hm φ _ (fun a ha ha' => rfl) ψ hψ
    · rintro ⟨g, hg⟩
      exact lift_of hI hh hreg hm φ _ (fun a ha ha' => rfl) g hg
  · constructor
    · intro H g₀
      obtain ⟨φ, hφ⟩ := extend_one hI hh hreg g₀
      obtain ⟨ψ, hψ⟩ := H φ
      exact of_lift hm φ g₀ hφ ψ hψ
    · intro H φ
      obtain ⟨g, hg⟩ := H (res le_sup_left φ)
      exact lift_of hI hh hreg hm φ _ (fun a ha ha' => rfl) g hg
  · intro c f e hIf hf hr
    have hs : ∀ g₀ : NormalSection I (thick I h 1), ∃ g : NormalSection I I, RestrictsTo g g₀ :=
      fun g₀ => ci le_sup_left c f e hIf hf hr g₀
    exact ⟨hs, fun m hm φ => all_lift hI hh hreg hs hm φ⟩
