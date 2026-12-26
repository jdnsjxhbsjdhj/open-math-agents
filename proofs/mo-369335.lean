import OMAStatements.S_mo_369335
import Mathlib

namespace OMA_Helpers

open MvPolynomial OMA.S_mo_369335

lemma taylor {d : ℕ} {k : Type} [Field k] (a : Fin d → k) (f : MvPolynomial (Fin d) k) :
    ∃ g : Fin d → MvPolynomial (Fin d) k,
      f = C (eval a f) + ∑ j, g j * (X j - C (a j)) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨h, hh⟩ := hq
    refine ⟨g + h, ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
    linear_combination hg + hh
  | mul_X p l hp =>
    obtain ⟨g, hg⟩ := hp
    refine ⟨fun j => g j * X l + if j = l then C (eval a p) else 0, ?_⟩
    have h1 : ∑ j, g j * X l * (X j - C (a j)) = (∑ j, g j * (X j - C (a j))) * X l := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [add_mul, Finset.sum_add_distrib, h1, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, map_mul, eval_X]
    linear_combination X l * hg

lemma bump {n d : ℕ} {k : Type} [Field k] (a : Fin n → Fin d → k) (ha : Function.Injective a) :
    ∃ e : Fin n → MvPolynomial (Fin d) k, ∀ i j, eval (a j) (e i) = if i = j then 1 else 0 := by
  have h : ∀ i j, ∃ p : MvPolynomial (Fin d) k,
      eval (a i) p = 1 ∧ (i ≠ j → eval (a j) p = 0) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, by simp, fun h => absurd hij h⟩
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp (ha.ne hij)
      refine ⟨C (a i l - a j l)⁻¹ * (X l - C (a j l)), ?_, fun _ => by simp⟩
      simp [inv_mul_cancel₀ (sub_ne_zero.mpr hl)]
  choose p hp hq using h
  refine ⟨fun i => ∏ j, p i j, fun i j => ?_⟩
  rw [map_prod]
  split_ifs with hij
  · subst hij
    exact Finset.prod_eq_one fun j _ => hp i j
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (hq i j hij)

lemma mem_pts {n d : ℕ} {k : Type} [Field k] (a : Fin n → Fin d → k)
    (f : MvPolynomial (Fin d) k) : f ∈ pointsIdeal a ↔ ∀ i, eval (a i) f = 0 := by
  simp [pointsIdeal, Ideal.mem_iInf, RingHom.mem_ker]

noncomputable def ev {n d : ℕ} {k : Type} [Field k] (a : Fin n → Fin d → k) (i : Fin n) :
    (MvPolynomial (Fin d) k ⧸ pointsIdeal a) →+* k :=
  Ideal.Quotient.lift _ (eval (a i)) fun f hf => (mem_pts a f).1 hf i

lemma ev_mk {n d : ℕ} {k : Type} [Field k] (a : Fin n → Fin d → k) (i : Fin n)
    (f : MvPolynomial (Fin d) k) : ev a i (Ideal.Quotient.mk _ f) = eval (a i) f := rfl

lemma ev_smul {n d : ℕ} {k : Type} [Field k] (a : Fin n → Fin d → k) (i : Fin n)
    (f : MvPolynomial (Fin d) k) (q : MvPolynomial (Fin d) k ⧸ pointsIdeal a) :
    ev a i (f • q) = eval (a i) f * ev a i q := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  change ev a i (Ideal.Quotient.mk _ (f * q)) = _
  simp [ev_mk]

lemma ev_ksmul {n d : ℕ} {k : Type} [Field k] (a : Fin n → Fin d → k) (i : Fin n)
    (c : k) (q : MvPolynomial (Fin d) k ⧸ pointsIdeal a) :
    ev a i (c • q) = c * ev a i q := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  change ev a i (Ideal.Quotient.mk _ (c • q)) = _
  simp [ev_mk]

lemma ev_ext {n d : ℕ} {k : Type} [Field k] (a : Fin n → Fin d → k)
    (q r : MvPolynomial (Fin d) k ⧸ pointsIdeal a) (h : ∀ i, ev a i q = ev a i r) : q = r := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [Ideal.Quotient.eq, mem_pts]
  intro i
  have := h i
  rw [ev_mk, ev_mk] at this
  simp [this]

theorem finrank_tangent (k : Type) [Field k] (n d : ℕ) (a : Fin n → Fin d → k)
    (ha : Function.Injective a) :
    Module.finrank k (Tangent (pointsIdeal a)) = n * d := by
  obtain ⟨e, he⟩ := bump a ha
  have hm : ∀ i j, (X j - C (a i j)) * e i ∈ pointsIdeal a := by
    intro i j
    rw [mem_pts]
    intro l
    by_cases h : i = l
    · subst h; simp
    · simp [he, h]
  let Ψ : Tangent (pointsIdeal a) →ₗ[k] (Fin n → Fin d → k) :=
    { toFun := fun φ i j => ev a i (φ ⟨_, hm i j⟩)
      map_add' := fun φ ψ => by
        funext i j
        simp only [LinearMap.add_apply, map_add, Pi.add_apply]
      map_smul' := fun c φ => by
        funext i j
        simp only [LinearMap.smul_apply, ev_ksmul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] }
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    have h0 : ∀ i j, ev a i (φ ⟨_, hm i j⟩) = 0 := fun i j => congrFun (congrFun hφ i) j
    refine LinearMap.ext fun f => ev_ext a _ _ fun i => ?_
    obtain ⟨g, hg⟩ := taylor (a i) f.1
    rw [(mem_pts a f.1).1 f.2 i, map_zero, zero_add] at hg
    have h1 : e i • f = ∑ j, g j • (⟨_, hm i j⟩ : pointsIdeal a) := by
      apply Subtype.ext
      simp only [Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul]
      conv_lhs => rw [hg]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 := congrArg (fun x => ev a i (φ x)) h1
    simp only [map_smul, map_sum, ev_smul, h0, he, if_true, one_mul, mul_zero,
      Finset.sum_const_zero] at h2
    simpa using h2
  have hsurj : Function.Surjective Ψ := by
    intro v
    let φ : Tangent (pointsIdeal a) :=
      { toFun := fun f => Ideal.Quotient.mk _
          (∑ i, C (∑ j, v i j * eval (a i) (pderiv j f.1)) * e i)
        map_add' := fun f g => by
          rw [← map_add]
          congr 1
          simp only [Submodule.coe_add, map_add, mul_add, Finset.sum_add_distrib, add_mul]
        map_smul' := fun s f => by
          apply ev_ext a
          intro l
          have hf := (mem_pts a f.1).1 f.2
          rw [RingHom.id_apply, ev_smul, ev_mk, ev_mk]
          simp [he, hf, Derivation.leibniz, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨φ, ?_⟩
    funext i j
    change ev a i (Ideal.Quotient.mk _ _) = _
    rw [ev_mk]
    simp [he, Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite (eval (a i))]
  rw [(LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_369335.main := by
  refine ⟨?_, ?_, ?_, OMA_Helpers.finrank_tangent, fun k _ a ha =>
    OMA_Helpers.finrank_tangent k 8 4 a ha⟩
  · intro P H _ _ _ f hf ho
    have hirr : IsIrreducible (Set.range f) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ P).image f hf.continuousOn
    have key : ∀ Z : Set H, IsIrreducible Z → (Z ∩ Set.range f).Nonempty →
        Z ⊆ closure (Set.range f) := fun Z hZ hne =>
      (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.2 ho hne).trans
        (closure_mono Set.inter_subset_right)
    refine ⟨⟨hirr.closure, fun Z hZ hle => key Z hZ ?_⟩, fun Z hZ hne => ?_⟩
    · obtain ⟨x, hx⟩ := hirr.1
      exact ⟨x, hle (subset_closure hx), hx⟩
    · exact (key Z hZ.1 hne).antisymm (hZ.2 hirr.closure (key Z hZ.1 hne))
  · intro E B _ _ _ p ho hs hfib
    have h := (IrreducibleSpace.isIrreducible_univ B).2.preimage_of_isPreirreducible_fiber p ho
      fun b => (hfib b).2
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    obtain ⟨x, -⟩ := hs b
    exact { isPreirreducible_univ := by simpa using h, toNonempty := ⟨x⟩ }
  · intro A R _ _ _ _ _
    have hc := PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap A R)
      (algebraMap_isIntegral_iff.mpr inferInstance) _
      (Algebra.isOpen_etaleLocus (R := A) (A := R)).isClosed_compl
    rw [← isOpen_compl_iff] at hc
    convert hc using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    exact ⟨fun h y hy hx => hy (h y hx), fun h y hx => by_contra fun hy => h y hy hx⟩
