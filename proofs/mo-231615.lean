import OMAStatements.S_mo_231615

open OMA.S_mo_231615

namespace OMA.S_mo_231615

private lemma kaehler_span_of_surj {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (n : ℕ) (π : MvPolynomial (Fin n) k →ₐ[k] R) (hsurj : Function.Surjective π) :
    Submodule.span R (Set.range fun i : Fin n => KaehlerDifferential.D k R (π (MvPolynomial.X i))) = ⊤ := by
  let S : Submodule R Ω[R⁄k] :=
    Submodule.span R (Set.range fun i : Fin n => KaehlerDifferential.D k R (π (MvPolynomial.X i)))
  have hmem_poly : ∀ p : MvPolynomial (Fin n) k, KaehlerDifferential.D k R (π p) ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : π (MvPolynomial.C c) = algebraMap k R c := by simp
      rw [this, Derivation.map_algebraMap]
      exact S.zero_mem
    | add p q hp hq =>
      rw [map_add, map_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz]
      refine S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ hp)
      exact Submodule.subset_span ⟨i, rfl⟩
  rw [eq_top_iff]
  intro ω _
  have hspan_all : Submodule.span R (Set.range (KaehlerDifferential.D k R)) = ⊤ :=
    KaehlerDifferential.span_range_derivation k R
  have hω : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
    rw [hspan_all]; trivial
  refine Submodule.span_induction (p := fun x _ => x ∈ S)
    (fun x hx => by
      rcases hx with ⟨r, rfl⟩
      rcases hsurj r with ⟨p, rfl⟩
      exact hmem_poly p)
    S.zero_mem
    (fun _ _ _ _ hx hy => S.add_mem hx hy)
    (fun r _ _ hx => S.smul_mem r hx) hω

private lemma span_range_exists {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (v : Fin n → M) (x : M) (hx : x ∈ Submodule.span R (Set.range v)) :
    ∃ c : Fin n → R, x = ∑ j : Fin n, c j • v j := by
  refine Submodule.span_induction (p := fun y _ => ∃ c : Fin n → R, y = ∑ j : Fin n, c j • v j)
    (fun y hy => by
      rcases hy with ⟨j, rfl⟩
      refine ⟨fun k => if k = j then 1 else 0, ?_⟩
      simp)
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
      ⟨c₁ + c₂, by simp [h₁, h₂, add_smul, Finset.sum_add_distrib]⟩)
    (fun r _ _ ⟨c, h⟩ =>
      ⟨fun j => r * c j, by simp [h, Finset.smul_sum, smul_smul]⟩) hx

private lemma alt_zero_of_span {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n i : ℕ} (hni : n < i)
    (v : Fin n → M) (hspan : Submodule.span R (Set.range v) = ⊤)
    (ω : M [⋀^Fin i]→ₗ[R] N) : ω = 0 := by
  ext f
  change ω f = 0
  have hcoeff : ∀ a : Fin i, ∃ c : Fin n → R, f a = ∑ j : Fin n, c j • v j := fun a =>
    span_range_exists v (f a) (by rw [hspan]; trivial)
  choose c hc using hcoeff
  have hf : f = fun a => ∑ j : Fin n, c a j • v j := funext hc
  rw [hf]
  change ω.toMultilinearMap (fun a => ∑ j : Fin n, c a j • v j) = 0
  rw [ω.toMultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [ω.toMultilinearMap.map_smul_univ]
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have hcard := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin] at hcard
    omega
  have ⟨a, b, hab, hne⟩ : ∃ a b : Fin i, g a = g b ∧ a ≠ b := by
    by_contra h
    push Not at h
    exact hnotinj fun a b hab => h a b hab
  change (∏ i, c i (g i)) • ω (fun a => v (g a)) = 0
  rw [ω.map_eq_zero_of_eq (fun a => v (g a)) (by simp [hab]) hne, smul_zero]

private lemma kaehler_chain_rule {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (n : ℕ) (π : MvPolynomial (Fin n) k →ₐ[k] R) (p : MvPolynomial (Fin n) k) :
    KaehlerDifferential.D k R (π p) =
    ∑ i : Fin n, π (MvPolynomial.pderiv i p) • KaehlerDifferential.D k R (π (MvPolynomial.X i)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add π]
    exact (add_smul (π (MvPolynomial.pderiv i p)) (π (MvPolynomial.pderiv i q))
      (KaehlerDifferential.D k R (π (MvPolynomial.X i)))).symm
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    have hterm : ∀ j : Fin n,
        MvPolynomial.pderiv j (p * MvPolynomial.X i) =
        MvPolynomial.pderiv j p * MvPolynomial.X i + p * (if j = i then 1 else 0) := by
      intro j
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hji : j = i <;> simp [hji, Ne.symm, mul_comm, add_comm]
    have hsum_eq :
        ∑ j : Fin n, π (MvPolynomial.pderiv j (p * MvPolynomial.X i)) • KaehlerDifferential.D k R (π (MvPolynomial.X j)) =
        ∑ j : Fin n, (π (MvPolynomial.pderiv j p) * π (MvPolynomial.X i)) • KaehlerDifferential.D k R (π (MvPolynomial.X j)) +
        ∑ j : Fin n, (π p * π (if j = i then 1 else 0)) • KaehlerDifferential.D k R (π (MvPolynomial.X j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm j, map_add, map_mul, map_mul, add_smul]
    rw [hsum_eq, Finset.smul_sum]
    have hsum1 :
        ∑ j : Fin n, π (MvPolynomial.X i) • (π (MvPolynomial.pderiv j p) • KaehlerDifferential.D k R (π (MvPolynomial.X j))) =
        ∑ j : Fin n, (π (MvPolynomial.pderiv j p) * π (MvPolynomial.X i)) • KaehlerDifferential.D k R (π (MvPolynomial.X j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm]
    have hsum2 :
        ∑ j : Fin n, (π p * π (if j = i then 1 else 0)) • KaehlerDifferential.D k R (π (MvPolynomial.X j)) =
        π p • KaehlerDifferential.D k R (π (MvPolynomial.X i)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum1, hsum2, add_comm]

private lemma pderiv_relation {k : Type*} [CommRing k] (n : ℕ) (f : MvPolynomial (Fin n) k) :
    let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {f}
    let R := MvPolynomial (Fin n) k ⧸ I
    let π : MvPolynomial (Fin n) k →ₐ[k] R := Ideal.Quotient.mkₐ k I
    ∑ i : Fin n, π (MvPolynomial.pderiv i f) • KaehlerDifferential.D k R (π (MvPolynomial.X i)) = 0 := by
  intro I R π
  have hf0 : π f = 0 := by
    change Ideal.Quotient.mk I f = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton f)
  rw [← kaehler_chain_rule n π f, hf0, map_zero]

private lemma hypersurface_jacobian_ann_one {k : Type*} [CommRing k] (n : ℕ) (f : MvPolynomial (Fin n) k)
    (N : Type*) [AddCommGroup N]
    [Module (MvPolynomial (Fin n) k ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin n) k))) N]
    (j : Fin n)
    (ω : Ω[(MvPolynomial (Fin n) k ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin n) k)))⁄k] [⋀^Fin n]→ₗ[MvPolynomial (Fin n) k ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin n) k))] N) :
    (Ideal.Quotient.mkₐ k (Ideal.span ({f} : Set (MvPolynomial (Fin n) k)))) (MvPolynomial.pderiv j f) • ω = 0 := by
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {f}
  let R := MvPolynomial (Fin n) k ⧸ I
  let π : MvPolynomial (Fin n) k →ₐ[k] R := Ideal.Quotient.mkₐ k I
  have hspan : Submodule.span R (Set.range fun i : Fin n => KaehlerDifferential.D k R (π (MvPolynomial.X i))) = ⊤ :=
    kaehler_span_of_surj n π Ideal.Quotient.mk_surjective
  let e : Fin n → Ω[R⁄k] := fun i => KaehlerDifferential.D k R (π (MvPolynomial.X i))
  have hrel : ∑ i : Fin n, π (MvPolynomial.pderiv i f) • e i = 0 := pderiv_relation n f
  have hgen_ann : π (MvPolynomial.pderiv j f) • ω e = 0 := by
    have hrep : π (MvPolynomial.pderiv j f) • e j =
        - ∑ i ∈ Finset.univ.erase j, π (MvPolynomial.pderiv i f) • e i := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => π (MvPolynomial.pderiv i f) • e i) (Finset.mem_univ j)
      rw [hrel] at hsplit
      exact eq_neg_of_add_eq_zero_left hsplit
    have hupdate : π (MvPolynomial.pderiv j f) • ω e =
        ω (Function.update e j (π (MvPolynomial.pderiv j f) • e j)) := by
      simpa [Function.update_eq_self] using
        (ω.map_update_smul e j (π (MvPolynomial.pderiv j f)) (e j)).symm
    rw [hupdate, hrep, ω.map_update_neg, ω.map_update_sum]
    have hsum0 : ∑ i ∈ Finset.univ.erase j,
        ω (Function.update e j (π (MvPolynomial.pderiv i f) • e i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [ω.map_update_smul]
      have heq : Function.update e j (e i) j = Function.update e j (e i) i := by
        simp [hij]
      rw [ω.map_eq_zero_of_eq _ heq hij.symm, smul_zero]
    rw [hsum0, neg_zero]
  ext g
  change π (MvPolynomial.pderiv j f) • ω g = 0
  have hcoeff : ∀ a : Fin n, ∃ c : Fin n → R, g a = ∑ i : Fin n, c i • e i := fun a =>
    span_range_exists e (g a) (by rw [hspan]; trivial)
  choose c hc using hcoeff
  have hg : g = fun a => ∑ i : Fin n, c a i • e i := funext hc
  rw [hg]
  change π (MvPolynomial.pderiv j f) • ω.toMultilinearMap (fun a => ∑ i : Fin n, c a i • e i) = 0
  rw [ω.toMultilinearMap.map_sum_finset, Finset.smul_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [ω.toMultilinearMap.map_smul_univ, smul_comm]
  change (∏ i : Fin n, c i (σ i)) • (π (MvPolynomial.pderiv j f) • ω (fun a => e (σ a))) = 0
  by_cases hinj : Function.Injective σ
  · have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hinj
    have heq_ext : ω (fun a => e (σ a)) =
        Equiv.Perm.sign (Equiv.ofBijective σ hbij) • ω e :=
      ω.map_perm e (Equiv.ofBijective σ hbij)
    rw [heq_ext, smul_comm (π (MvPolynomial.pderiv j f)) _ _, hgen_ann, smul_zero, smul_zero]
  · have ⟨a, b, hab, hne⟩ : ∃ a b : Fin n, σ a = σ b ∧ a ≠ b := by
      by_contra h; push Not at h
      exact hinj fun a b hab => h a b hab
    rw [ω.map_eq_zero_of_eq (fun a => e (σ a)) (by simp [hab]) hne, smul_zero, smul_zero]

end OMA.S_mo_231615

theorem OMA.solution : type_of% @OMA.S_mo_231615.main := by
  refine ⟨?_, ?_⟩
  · intro k R _ _ _ n π hsurj
    have hspan := OMA.S_mo_231615.kaehler_span_of_surj n π hsurj
    exact ⟨hspan, fun i hi N _ _ ω => OMA.S_mo_231615.alt_zero_of_span hi _ hspan ω⟩
  · intro k _ n f
    refine ⟨fun N _ _ j ω => OMA.S_mo_231615.hypersurface_jacobian_ann_one n f N j ω,
      fun h1 N _ _ ω => ?_⟩
    have hmem : ∀ r ∈ Ideal.span (Set.range fun j : Fin n =>
        (Ideal.Quotient.mkₐ k (Ideal.span ({f} : Set (MvPolynomial (Fin n) k)))) (MvPolynomial.pderiv j f)),
        r • ω = 0 := by
      intro r hr
      refine Submodule.span_induction (p := fun x _ => x • ω = 0)
        (fun x hx => by
          rcases hx with ⟨j, rfl⟩
          exact OMA.S_mo_231615.hypersurface_jacobian_ann_one n f N j ω)
        (zero_smul _ _)
        (fun _ _ _ _ ha hb => by rw [add_smul, ha, hb, add_zero])
        (fun a _ _ ha => by rw [smul_eq_mul, mul_smul, ha, smul_zero]) hr
    simpa [one_smul] using hmem 1 h1
