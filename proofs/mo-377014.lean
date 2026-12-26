import OMAStatements.S_mo_377014
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_377014
universe u
variable {k : Type u} [Field k]

noncomputable abbrev q (k : Type u) [Field k] (p : MvPolynomial (Fin 3) k) : JouanolouRing k :=
  Ideal.Quotient.mk _ p

lemma rel : q k (X 0) * (1 - q k (X 0)) = q k (X 1) * q k (X 2) := by
  have h : q k (X 0 * (1 - X 0) - X 1 * X 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  simp only [q, map_sub, map_mul, map_one] at h ⊢
  exact sub_eq_zero.1 h

lemma phi0_x : jouanolouPhi0 k (q k (X 0)) = 1 - X 0 * X 1 :=
  MvPolynomial.aeval_X _ _
lemma phi0_y : jouanolouPhi0 k (q k (X 1)) = X 0 * (1 - X 0 * X 1) :=
  MvPolynomial.aeval_X _ _
lemma phi0_z : jouanolouPhi0 k (q k (X 2)) = X 1 :=
  MvPolynomial.aeval_X _ _
lemma phi1_x : jouanolouPhi1 k (q k (X 0)) = X 0 * X 1 :=
  MvPolynomial.aeval_X _ _
lemma phi1_y : jouanolouPhi1 k (q k (X 1)) = X 1 :=
  MvPolynomial.aeval_X _ _
lemma phi1_z : jouanolouPhi1 k (q k (X 2)) = X 0 * (1 - X 0 * X 1) :=
  MvPolynomial.aeval_X _ _

lemma hom_ext {B : Type u} [CommRing B] [Algebra k B] (f g : JouanolouRing k →ₐ[k] B)
    (h0 : f (q k (X 0)) = g (q k (X 0))) (h1 : f (q k (X 1)) = g (q k (X 1)))
    (h2 : f (q k (X 2)) = g (q k (X 2))) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma dom : IsDomain (JouanolouRing k) := by
  have hp : Prime (X 0 * (1 - X 0) - X 1 * X 2 : MvPolynomial (Fin 3) k) := by
    have h2 : Prime (X 2 : MvPolynomial (Fin 3) k) := MvPolynomial.X_prime
    have e : (X 0 * (1 - X 0) - X 1 * X 2 : MvPolynomial (Fin 3) k)
      = (-X 2) * X 1 + X 0 * (1 - X 0) := by ring
    rw [e]
    apply Irreducible.prime
    apply MvPolynomial.irreducible_mul_X_add
    · exact neg_ne_zero.2 h2.ne_zero
    · rw [MvPolynomial.vars_neg, MvPolynomial.vars_X]; decide
    · intro h
      have h3 := MvPolynomial.vars_mul _ _ h
      have h4 : (1 - X 0 : MvPolynomial (Fin 3) k).vars ⊆ {0} := by
        refine (MvPolynomial.vars_sub_subset _).trans ?_
        simp [MvPolynomial.vars_X]
      rw [MvPolynomial.vars_X, Finset.mem_union] at h3
      rcases h3 with h3 | h3
      · revert h3; decide
      · have := h4 h3
        revert this; decide
    · rw [IsRelPrime.neg_left_iff, h2.irreducible.isRelPrime_iff_not_dvd]
      intro h
      rcases h2.dvd_or_dvd h with ⟨c, h⟩ | ⟨c, h⟩
      · have := congrArg (MvPolynomial.eval ![(1 : k), 0, 0]) h
        simp at this
      · have := congrArg (MvPolynomial.eval ![(0 : k), 0, 0]) h
        simp at this
  have : (Ideal.span ({X 0 * (1 - X 0) - X 1 * X 2} : Set (MvPolynomial (Fin 3) k))).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).2 hp
  exact Ideal.Quotient.isDomain _

section gen
variable {A : Type u} [CommRing A] [Algebra k A] (φ : A →ₐ[k] MvPolynomial (Fin 2) k)

lemma denom (a c d : A) (h0 : φ a * X 0 = φ c) (h1 : X 1 = φ d) (b : MvPolynomial (Fin 2) k) :
    ∃ (n : ℕ) (r : A), φ a ^ n * b = φ r := by
  induction b using MvPolynomial.induction_on with
  | C r => exact ⟨0, algebraMap k A r, by simp [MvPolynomial.algebraMap_eq]⟩
  | add p r hp hr =>
    obtain ⟨n, s, hs⟩ := hp
    obtain ⟨m, t, ht⟩ := hr
    refine ⟨n + m, a ^ m * s + a ^ n * t, ?_⟩
    simp only [map_add, map_mul, map_pow, ← hs, ← ht]
    ring
  | mul_X p i hp =>
    obtain ⟨n, s, hs⟩ := hp
    fin_cases i
    · refine ⟨n + 1, s * c, ?_⟩
      simp only [map_mul, ← hs, ← h0, Fin.zero_eta]
      ring
    · refine ⟨n, s * d, ?_⟩
      simp only [map_mul, ← hs, ← h1, Fin.mk_one]
      ring

lemma le_of (a c d : A) (h0 : φ a * X 0 = φ c) (h1 : X 1 = φ d)
    (P Q : PrimeSpectrum (MvPolynomial (Fin 2) k))
    (h : PrimeSpectrum.comap φ.toRingHom P = PrimeSpectrum.comap φ.toRingHom Q)
    (ha : φ a ∉ Q.asIdeal) : P.asIdeal ≤ Q.asIdeal := by
  intro b hb
  obtain ⟨n, r, hr⟩ := denom φ a c d h0 h1 b
  have h2 : r ∈ (PrimeSpectrum.comap φ.toRingHom P).asIdeal := by
    change φ r ∈ P.asIdeal
    rw [← hr]
    exact Ideal.mul_mem_left _ _ hb
  rw [h] at h2
  change φ r ∈ Q.asIdeal at h2
  rw [← hr] at h2
  exact (Q.isPrime.mem_or_mem h2).resolve_left fun h => ha (Q.isPrime.mem_of_pow_mem _ h)

lemma eq_of (a c d : A) (h0 : φ a * X 0 = φ c) (h1 : X 1 = φ d)
    (P Q : PrimeSpectrum (MvPolynomial (Fin 2) k))
    (h : PrimeSpectrum.comap φ.toRingHom P = PrimeSpectrum.comap φ.toRingHom Q)
    (ha : φ a ∉ Q.asIdeal) : P = Q := by
  have ha' : φ a ∉ P.asIdeal := by
    intro h3
    have : a ∈ (PrimeSpectrum.comap φ.toRingHom P).asIdeal := h3
    rw [h] at this
    exact ha this
  exact PrimeSpectrum.ext (le_antisymm (le_of φ a c d h0 h1 P Q h ha)
    (le_of φ a c d h0 h1 Q P h.symm ha'))

lemma mem_range (a : A) (ψ : MvPolynomial (Fin 2) k →ₐ[k] Localization.Away a)
    (h : ψ.comp φ = IsScalarTower.toAlgHom k A (Localization.Away a))
    (P : PrimeSpectrum A) (hP : a ∉ P.asIdeal) :
    P ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) := by
  have h1 : P ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
    exact hP
  obtain ⟨R, rfl⟩ := h1
  refine ⟨PrimeSpectrum.comap ψ.toRingHom R, ?_⟩
  apply PrimeSpectrum.ext
  ext b
  have := DFunLike.congr_fun h b
  change ψ (φ b) ∈ R.asIdeal ↔ algebraMap A _ b ∈ R.asIdeal
  rw [show ψ (φ b) = algebraMap A _ b from this]
end gen

lemma one_not {R : Type u} [CommRing R] (P : PrimeSpectrum R) : (1 : R) ∉ P.asIdeal :=
  fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

lemma q1 : q k (1 - X 0) = 1 - q k (X 0) := by simp only [q, map_sub, map_one]

lemma cov0 (P : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    jouanolouPhi0 k (q k (X 0)) ∉ P.asIdeal ∨ jouanolouPhi0 k (q k (X 2)) ∉ P.asIdeal := by
  by_contra! h
  rw [phi0_x, phi0_z] at h
  apply one_not P
  have := P.asIdeal.add_mem h.1 (P.asIdeal.mul_mem_left (X 0) h.2)
  simpa using this

lemma cov1 (P : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    jouanolouPhi1 k (q k (X 1)) ∉ P.asIdeal ∨ jouanolouPhi1 k (q k (1 - X 0)) ∉ P.asIdeal := by
  by_contra! h
  rw [q1, map_sub, map_one, phi1_x, phi1_y] at h
  apply one_not P
  have := P.asIdeal.add_mem h.2 (P.asIdeal.mul_mem_left (X 0) h.1)
  simpa using this

lemma inj0 : Function.Injective (PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom) := by
  intro P Q h
  rcases cov0 Q with hQ | hQ
  · exact eq_of _ _ (q k (X 1)) (q k (X 2)) (by rw [phi0_x, phi0_y]; ring) phi0_z.symm P Q h hQ
  · exact eq_of _ _ (1 - q k (X 0)) (q k (X 2))
      (by rw [map_sub, map_one, phi0_x, phi0_z]; ring) phi0_z.symm P Q h hQ

lemma inj1 : Function.Injective (PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom) := by
  intro P Q h
  rcases cov1 Q with hQ | hQ
  · exact eq_of _ _ (q k (X 0)) (q k (X 1)) (by rw [phi1_x, phi1_y]; ring) phi1_y.symm P Q h hQ
  · exact eq_of _ _ (q k (X 2)) (q k (X 1))
      (by rw [q1, map_sub, map_one, phi1_x, phi1_z]; ring) phi1_y.symm P Q h hQ

/-- a map out of the chart into a localization -/
lemma lift_range (φ : JouanolouRing k →ₐ[k] MvPolynomial (Fin 2) k) (a c d : JouanolouRing k)
    (H : ∀ (L : Type u) [CommRing L] [Algebra k L] (g : JouanolouRing k →ₐ[k] L) (v : L),
      g a * v = 1 → ∀ ψ : MvPolynomial (Fin 2) k →ₐ[k] L, ψ (X 0) = g c * v → ψ (X 1) = g d →
      ψ.comp φ = g)
    (P : PrimeSpectrum (JouanolouRing k)) (hP : a ∉ P.asIdeal) :
    P ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) := by
  let g := IsScalarTower.toAlgHom k (JouanolouRing k) (Localization.Away a)
  refine mem_range φ a (aeval ![g c * IsLocalization.Away.invSelf a, g d]) ?_ P hP
  exact H _ g (IsLocalization.Away.invSelf a) (IsLocalization.Away.mul_invSelf a) _
    (MvPolynomial.aeval_X _ _) (MvPolynomial.aeval_X _ _)

lemma grel {L : Type u} [CommRing L] [Algebra k L] (g : JouanolouRing k →ₐ[k] L) :
    g (q k (X 0)) * (1 - g (q k (X 0))) = g (q k (X 1)) * g (q k (X 2)) := by
  simpa only [map_mul, map_sub, map_one] using congrArg g (rel (k := k))

lemma range0 (P : PrimeSpectrum (JouanolouRing k))
    (h : q k (X 0) ∉ P.asIdeal ∨ q k (X 2) ∉ P.asIdeal) :
    P ∈ Set.range (PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom) := by
  rcases h with h | h
  · refine lift_range _ _ (q k (X 1)) (q k (X 2)) ?_ P h
    intro L _ _ g v hv ψ h0 h1
    have r := grel g
    apply hom_ext <;> simp only [AlgHom.comp_apply, phi0_x, phi0_y, phi0_z, map_mul, map_sub,
      map_one, h0, h1]
    · linear_combination v * r - (1 - g (q k (X 0))) * hv
    · linear_combination g (q k (X 1)) * v * (v * r - (1 - g (q k (X 0))) * hv)
        + g (q k (X 1)) * hv
  · refine lift_range _ _ (1 - q k (X 0)) (q k (X 2)) ?_ P h
    intro L _ _ g v hv ψ h0 h1
    have r := grel g
    apply hom_ext <;> simp only [AlgHom.comp_apply, phi0_x, phi0_y, phi0_z, map_mul, map_sub,
      map_one, h0, h1]
    · linear_combination -(1 - g (q k (X 0))) * hv
    · linear_combination (1 - g (q k (X 0))) * v * (-(1 - g (q k (X 0))) * hv)
        + v * r + g (q k (X 1)) * hv

lemma range1 (P : PrimeSpectrum (JouanolouRing k))
    (h : q k (X 1) ∉ P.asIdeal ∨ q k (1 - X 0) ∉ P.asIdeal) :
    P ∈ Set.range (PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom) := by
  rcases h with h | h
  · refine lift_range _ _ (q k (X 0)) (q k (X 1)) ?_ P h
    intro L _ _ g v hv ψ h0 h1
    have r := grel g
    apply hom_ext <;> simp only [AlgHom.comp_apply, phi1_x, phi1_y, phi1_z, map_mul, map_sub,
      map_one, h0, h1]
    · linear_combination g (q k (X 0)) * hv
    · linear_combination -g (q k (X 0)) * v * (g (q k (X 0)) * hv)
        + v * r + g (q k (X 2)) * hv
  · rw [q1] at h
    refine lift_range _ _ (q k (X 2)) (q k (X 1)) ?_ P h
    intro L _ _ g v hv ψ h0 h1
    have r := grel g
    rw [map_sub, map_one] at hv
    apply hom_ext <;> simp only [AlgHom.comp_apply, phi1_x, phi1_y, phi1_z, map_mul, map_sub,
      map_one, h0, h1]
    · linear_combination -v * r + g (q k (X 0)) * hv
    · linear_combination -g (q k (X 2)) * v * (-v * r + g (q k (X 0)) * hv)
        + g (q k (X 2)) * hv

abbrev Lo (k : Type u) [Field k] := Localization.Away (X 0 : MvPolynomial (Fin 2) k)
noncomputable abbrev io : MvPolynomial (Fin 2) k →ₐ[k] Lo k := IsScalarTower.toAlgHom k _ _
noncomputable abbrev iv : Lo k := IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 2) k)
lemma hiv : io (X 0) * iv = (1 : Lo k) := IsLocalization.Away.mul_invSelf _

noncomputable def E0 : MvPolynomial (Fin 2) k →ₐ[k] Lo k :=
  aeval ![iv, io (X 0 * (1 - X 0 * X 1))]
lemma E0_0 : E0 (X 0) = (iv : Lo k) := MvPolynomial.aeval_X _ _
lemma E0_1 : E0 (X 1) = (io (X 0 * (1 - X 0 * X 1)) : Lo k) := MvPolynomial.aeval_X _ _

noncomputable def E : Lo k →ₐ[k] Lo k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X 0 : MvPolynomial (Fin 2) k)) (f := E0) (by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow, E0_0]
    exact (IsUnit.of_mul_eq_one (io (X 0)) (by rw [mul_comm]; exact hiv)).pow n)
lemma E_io (b : MvPolynomial (Fin 2) k) : E (io b) = (E0 b : Lo k) := by
  simp [E, io]

lemma E_iv : E (iv : Lo k) = io (X 0) := by
  have h := congrArg E (hiv (k := k))
  rw [map_mul, E_io, E0_0, map_one] at h
  have h2 := hiv (k := k)
  linear_combination io (X 0) * h - E iv * h2

lemma E_E : (E (k := k)).comp E = AlgHom.id k _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (X 0 : MvPolynomial (Fin 2) k))
  apply MvPolynomial.algHom_ext
  intro i
  have h2 := hiv (k := k)
  fin_cases i
  · change E (E (io (X 0))) = io (X 0)
    rw [E_io, E0_0, E_iv]
  · change E (E (io (X 1))) = io (X 1)
    rw [E_io, E0_1, E_io]
    simp only [map_mul, map_sub, map_one, E0_0, E0_1]
    linear_combination (-1 + io (X 0) * io (X 1)) * iv * h2 + io (X 1) * h2

lemma E_phi (x : JouanolouRing k) : E (io (jouanolouPhi0 k x)) = (io (jouanolouPhi1 k x) : Lo k) := by
  have h2 := hiv (k := k)
  have : (E.comp io).comp (jouanolouPhi0 k) = (io (k := k)).comp (jouanolouPhi1 k) := by
    apply hom_ext <;> simp only [AlgHom.comp_apply, phi0_x, phi0_y, phi0_z, phi1_x, phi1_y, phi1_z,
      E_io, map_mul, map_sub, map_one, E0_0, E0_1]
    · linear_combination (-1 + io (X 0) * io (X 1)) * h2
    · linear_combination iv * (-1 + io (X 0) * io (X 1)) * h2 + io (X 1) * h2
  exact DFunLike.congr_fun this x

noncomputable def fw : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  aeval ![Polynomial.C Polynomial.X, Polynomial.X]

lemma free [Algebra (Polynomial k) (MvPolynomial (Fin 2) k)]
    (h : algebraMap (Polynomial k) (MvPolynomial (Fin 2) k) =
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).toRingHom) :
    Module.Free (Polynomial k) (MvPolynomial (Fin 2) k) := by
  have ha (p : Polynomial k) : algebraMap (Polynomial k) (MvPolynomial (Fin 2) k) p =
    Polynomial.aeval (X 0) p := by rw [h]; rfl
  have fC (p : Polynomial k) : fw (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p)
      = Polynomial.C p := by
    have : (fw (k := k)).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)) =
      (Polynomial.CAlgHom (R := k) (A := Polynomial k)) := by
      apply Polynomial.algHom_ext
      simp [fw]
    exact DFunLike.congr_fun this p
  let g : Polynomial (Polynomial k) →ₐ[Polynomial k] MvPolynomial (Fin 2) k :=
    Polynomial.aeval (X 1)
  have fg (p) : fw (g p) = p := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial n a =>
      simp only [g, Polynomial.aeval_monomial, map_mul, ha, fC, map_pow]
      simp [fw, Polynomial.C_mul_X_pow_eq_monomial]
  have gf (p) : g (fw p) = p := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have h1 : fw (C r : MvPolynomial (Fin 2) k) = Polynomial.C (Polynomial.C r) := by
        rw [fw, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
      rw [h1]
      simp [g, ha, MvPolynomial.algebraMap_eq]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      congr 1
      fin_cases i <;> simp [g, fw, ha]
  exact Module.Free.of_equiv
    (LinearEquiv.ofBijective g.toLinearMap ⟨Function.LeftInverse.injective fg,
      Function.RightInverse.surjective gf⟩)

lemma surj [Algebra (Polynomial k) (MvPolynomial (Fin 2) k)]
    (h : algebraMap (Polynomial k) (MvPolynomial (Fin 2) k) =
      (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).toRingHom) :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap (Polynomial k) (MvPolynomial (Fin 2) k))) := by
  intro P
  let r : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0]
  have hr : r.comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)) = AlgHom.id k _ := by
    apply Polynomial.algHom_ext
    simp [r]
  refine ⟨PrimeSpectrum.comap r.toRingHom P, ?_⟩
  apply PrimeSpectrum.ext
  ext b
  rw [h]
  change r (Polynomial.aeval (X 0) b) ∈ P.asIdeal ↔ _
  rw [show r (Polynomial.aeval (X 0) b) = b from DFunLike.congr_fun hr b]

end OMA_Helpers

open OMA_Helpers MvPolynomial OMA.S_mo_377014 in
theorem OMA.solution : type_of% @OMA.S_mo_377014.main := by
  intro k _
  have hd : IsDomain (JouanolouRing k) := dom
  refine ⟨hd, inferInstance, ?_, ⟨inj0, inj1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p
    change (q k (X 0) ∉ p.asIdeal ∨ q k (X 2) ∉ p.asIdeal) ∨
      (q k (X 1) ∉ p.asIdeal ∨ q k (1 - X 0) ∉ p.asIdeal)
    by_contra! h
    apply one_not p
    have := p.asIdeal.add_mem h.1.1 h.2.2
    rw [q1] at this
    simpa using this
  · ext P
    change _ ↔ (q k (X 0) ∉ P.asIdeal ∨ q k (X 2) ∉ P.asIdeal)
    refine ⟨?_, range0 P⟩
    rintro ⟨Q, rfl⟩
    exact cov0 Q
  · ext P
    change _ ↔ (q k (X 1) ∉ P.asIdeal ∨ q k (1 - X 0) ∉ P.asIdeal)
    refine ⟨?_, range1 P⟩
    rintro ⟨Q, rfl⟩
    exact cov1 Q
  · ext P
    change (jouanolouPhi0 k (q k (X 1)) ∉ P.asIdeal ∨ jouanolouPhi0 k (q k (1 - X 0)) ∉ P.asIdeal)
      ↔ X 0 ∉ P.asIdeal
    have h1 := cov0 P
    rw [phi0_x, phi0_z] at h1
    rw [q1, map_sub, map_one, phi0_x, phi0_y, sub_sub_cancel]
    have := P.isPrime
    simp only [this.mul_mem_iff_mem_or_mem]
    tauto
  · ext P
    change (jouanolouPhi1 k (q k (X 0)) ∉ P.asIdeal ∨ jouanolouPhi1 k (q k (X 2)) ∉ P.asIdeal)
      ↔ X 0 ∉ P.asIdeal
    have h1 := cov1 P
    rw [q1, map_sub, map_one, phi1_x, phi1_y] at h1
    rw [phi1_x, phi1_z]
    have := P.isPrime
    simp only [this.mul_mem_iff_mem_or_mem]
    tauto
  · refine ⟨AlgEquiv.ofAlgHom E E E_E E_E, ?_, ?_, ?_⟩
    · exact (E_io (X 0)).trans E0_0
    · exact (E_io (X 1)).trans E0_1
    · exact E_phi
  · intro _ h
    have := free h
    exact ⟨this, inferInstance, surj h⟩
