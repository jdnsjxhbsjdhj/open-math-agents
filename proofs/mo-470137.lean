import OMAStatements.S_mo_470137
import Mathlib

namespace OMA_Helpers

theorem key (l : ℕ) : ∀ n (u v : Fin n → ℕ), (∀ i, u i < l) → (∀ i, v i < l) →
    ∑ i, u i * l ^ (i : ℕ) = ∑ i, v i * l ^ (i : ℕ) → u = v := by
  intro n
  induction n with
  | zero => intro u v _ _ _; funext i; exact i.elim0
  | succ n ih =>
    intro u v hu hv h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have e : ∀ x : Fin (n+1) → ℕ, ∑ i : Fin n, x i.succ * l ^ ((i.succ : Fin (n+1)) : ℕ)
        = l * ∑ i : Fin n, x i.succ * l ^ (i : ℕ) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.val_succ, pow_succ]
      ring
    rw [e, e] at h
    simp only [Fin.val_zero, pow_zero, mul_one] at h
    have h0 : u 0 = v 0 := by
      have := congrArg (· % l) h
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at this
    have hl : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    have h1 := congrArg (· / l) h
    simp only [Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt (hu 0), Nat.div_eq_of_lt (hv 0),
      zero_add] at h1
    have := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => hu _) (fun i => hv _) h1
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun this j

theorem part1 (K : Type) [Field K] (n : ℕ) (F : Finset (MvPolynomial (Fin n) K)) :
    ∃ l : ℕ, ∀ f ∈ F,
      Set.InjOn (fun u : Fin n →₀ ℕ => ∑ i, u i * l ^ (i : ℕ)) f.support := by
  refine ⟨(F.sup fun f => f.support.sup fun u => Finset.univ.sup fun i => u i) + 1, ?_⟩
  intro f hf u hu v hv huv
  have hb : ∀ x ∈ f.support, ∀ i, x i <
      (F.sup fun f => f.support.sup fun u => Finset.univ.sup fun i => u i) + 1 := by
    intro x hx i
    have h1 : x i ≤ Finset.univ.sup fun i => x i :=
      Finset.le_sup (f := fun i => x i) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun u : Fin n →₀ ℕ => Finset.univ.sup fun i => u i) hx
    have h3 := Finset.le_sup
      (f := fun f : MvPolynomial (Fin n) K => f.support.sup fun u => Finset.univ.sup fun i => u i) hf
    omega
  exact DFunLike.coe_injective (key _ n u v (hb u hu) (hb v hv) huv)

open MvPolynomial in
theorem part2 (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (w : Fin n → ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊥) :
    ∃ f ∈ I, ¬ Set.InjOn (fun u : Fin n →₀ ℕ => ∑ i, u i * w i) f.support := by
  obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  set W := fun u : Fin n →₀ ℕ => ∑ i, u i * w i with hW
  have Wadd : ∀ x y, W (x + y) = W x + W y := by
    intro x y; simp [hW, add_mul, Finset.sum_add_distrib]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨A, B, hAB, hw⟩ : ∃ A B : Fin n →₀ ℕ, A ≠ B ∧ W A = W B := by
    by_cases h : w i0 = 0
    · refine ⟨Finsupp.single i0 1, 0, ?_, ?_⟩
      · simp
      · simp [hW, h, Finsupp.single_apply]
    · refine ⟨Finsupp.single i1 (w i0), Finsupp.single i0 (w i1), ?_, ?_⟩
      · intro heq
        have := congrArg (fun F => F i1) heq
        simp [Finsupp.single_apply, h01] at this
        exact h this
      · simp [hW, Finsupp.single_apply, ite_mul]
        ring
  by_cases hinj : Set.InjOn W g.support
  · refine ⟨g * (monomial A 1 - monomial B 1), I.mul_mem_right _ hgI, ?_⟩
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 hg0
    have hu' : u ∈ g.support := mem_support_iff.2 hu
    have ky : ∀ C D, W C = W D → C ≠ D →
        coeff (u + C) (g * (monomial C 1 - monomial D 1)) = coeff u g := by
      intro C D hCD hne
      rw [mul_sub, coeff_sub, coeff_mul_monomial, coeff_mul_monomial']
      split_ifs with hle
      · have hv : coeff (u + C - D) g = 0 := by
          by_contra hne'
          have := hinj (mem_support_iff.2 hne') hu' (by
            have e : u + C - D + D = u + C := tsub_add_cancel_of_le hle
            have := congrArg W e
            rw [Wadd, Wadd, hCD] at this
            show W (u + C - D) = W u
            omega)
          apply hne
          have e : u + C - D + D = u + C := tsub_add_cancel_of_le hle
          rw [this] at e
          exact (add_left_cancel e).symm
        simp [hv]
      · simp
    have hA := ky A B hw hAB
    have hB := ky B A hw.symm hAB.symm
    have hneg : g * (monomial A 1 - monomial B 1) = -(g * (monomial B 1 - monomial A 1)) := by ring
    intro hinj2
    have := hinj2 (x₁ := u + A) (x₂ := u + B) (mem_support_iff.2 (by rw [hA]; exact hu))
      (mem_support_iff.2 (by rw [hneg, coeff_neg, hB]; exact neg_ne_zero.2 hu))
      (by show W (u + A) = W (u + B); rw [Wadd, Wadd, hw])
    exact hAB (add_left_cancel this)
  · exact ⟨g, hgI, hinj⟩

theorem part3 (K : Type) [Field K] (n : ℕ)
    (I : Ideal (Polynomial (MvPolynomial (Fin n) K))) (y : Fin n → K) :
      ∃ f ∈ I,
        I.map (Polynomial.mapRingHom (MvPolynomial.eval y)) =
          Ideal.span {f.map (MvPolynomial.eval y)} ∧
        ∀ (L : Type) [Field L] [Algebra K L] (z : L),
          Polynomial.aeval z (f.map (MvPolynomial.eval y)) = 0 ↔
            ∀ h ∈ I, Polynomial.aeval z (h.map (MvPolynomial.eval y)) = 0 := by
  have hs : Function.Surjective (MvPolynomial.eval (R := K) y) :=
    fun k => ⟨MvPolynomial.C k, MvPolynomial.eval_C _⟩
  have hsurj : Function.Surjective (Polynomial.mapRingHom (MvPolynomial.eval y)) :=
    Polynomial.map_surjective _ hs
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal
    (I.map (Polynomial.mapRingHom (MvPolynomial.eval y)))).principal
  have hpm : p ∈ I.map (Polynomial.mapRingHom (MvPolynomial.eval y)) := by
    rw [hp]; exact Submodule.mem_span_singleton_self p
  obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hpm
  refine ⟨f, hf, hp, ?_⟩
  intro L _ _ z
  constructor
  · intro h0 h hh
    have hm : Polynomial.mapRingHom (MvPolynomial.eval y) h ∈
        Ideal.span {Polynomial.mapRingHom (MvPolynomial.eval y) f} := by
      rw [← Ideal.submodule_span_eq, ← hp]; exact Ideal.mem_map_of_mem _ hh
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hm
    have : h.map (MvPolynomial.eval y) = q * f.map (MvPolynomial.eval y) := hq.symm
    rw [this, map_mul]
    have h0' : Polynomial.aeval z (f.map (MvPolynomial.eval y)) = 0 := h0
    rw [h0', mul_zero]
  · intro H; exact H f hf

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_470137.main := by
  intro K _ n
  exact ⟨OMA_Helpers.part1 K n, fun hn w I hI => OMA_Helpers.part2 K n hn w I hI,
    OMA_Helpers.part3 K n⟩
