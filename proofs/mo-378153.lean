import OMAStatements.S_mo_378153
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_378153

lemma pow_iff {K : Type} [Field K] {z : K} {n : ℕ} (h : IsPrimitiveRoot z n) (hn : 0 < n)
    (a b : ℕ) : z ^ a = z ^ b ↔ a ≡ b [MOD n] := by
  have hu : IsUnit z := h.isUnit hn.ne'
  obtain ⟨w, rfl⟩ := hu
  have hw : IsPrimitiveRoot w n := IsPrimitiveRoot.coe_units_iff.mp h
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq, ← hw.eq_orderOf]

lemma act_mem {K : Type} [Field K] {u : ℕ+ → ℕ} (hu : u ∈ ProfUnit) {ζ : ℕ+ → K}
    (hz : ζ ∈ RootSystem K) : act u ζ ∈ RootSystem K := by
  refine ⟨fun n => (hz.1 n).pow_of_coprime _ (hu.1 n), fun m n => ?_⟩
  change (ζ (m * n) ^ u (m * n)) ^ (m : ℕ) = ζ n ^ u n
  rw [pow_right_comm, hz.2 m n]
  exact (pow_iff (hz.1 n) n.pos _ _).2 (hu.2 m n)

lemma trans {K : Type} [Field K] {ζ ξ : ℕ+ → K} (hz : ζ ∈ RootSystem K)
    (hx : ξ ∈ RootSystem K) : ∃ u ∈ ProfUnit, ξ = act u ζ := by
  have h : ∀ n : ℕ+, ∃ i : ℕ, i < (n : ℕ) ∧ i.Coprime n ∧ ζ n ^ i = ξ n := fun n =>
    (hz.1 n).isPrimitiveRoot_iff.1 (hx.1 n)
  choose u h1 h2 h3 using h
  refine ⟨u, ⟨h2, fun m n => ?_⟩, funext fun n => (h3 n).symm⟩
  rw [← pow_iff (hz.1 n) n.pos, h3 n, ← hx.2 m n, ← h3 (m * n), pow_right_comm, hz.2 m n]

lemma isAlg : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  convert AlgebraicClosure.isAlgebraic ℚ
  · rfl
  · exact Subsingleton.elim _ _

lemma nonempty : (RootSystem (AlgebraicClosure ℚ)).Nonempty := by
  haveI := isAlg
  let φ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hφ : Function.Injective φ := φ.toRingHom.injective
  have h : ∀ n : ℕ+, ∃ z : AlgebraicClosure ℚ,
      φ z = Complex.exp (2 * Real.pi * Complex.I / ((n : ℕ) : ℂ)) := by
    intro n
    haveI : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (n : ℕ)
    obtain ⟨i, -, hi⟩ := (hη.map_of_injective hφ).eq_pow_of_pow_eq_one
      (Complex.isPrimitiveRoot_exp n n.pos.ne').pow_eq_one
    exact ⟨η ^ i, by rw [map_pow, hi]⟩
  choose ζ hζ using h
  refine ⟨ζ, fun n => ?_, fun m n => hφ ?_⟩
  · apply IsPrimitiveRoot.of_map_of_injective (f := φ) _ hφ
    rw [hζ]
    exact Complex.isPrimitiveRoot_exp n n.pos.ne'
  · rw [map_pow, hζ, hζ, ← Complex.exp_nat_mul]
    congr 1
    have hm : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.pos.ne'
    have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.pos.ne'
    rw [PNat.mul_coe, Nat.cast_mul]
    field_simp

end OMA_Helpers

open OMA.S_mo_378153 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_378153.main := by
  refine ⟨fun K _ u hu ζ hz => act_mem hu hz, fun K _ ζ hz ξ hx => trans hz hx, ?_, ?_,
    nonempty, ?_⟩
  · intro K _ ζ hz u _ v _
    rw [funext_iff]
    exact forall_congr' fun n => pow_iff (hz.1 n) n.pos _ _
  · intro K _ σ
    by_cases hne : (RootSystem K).Nonempty
    · obtain ⟨ζ, hz⟩ := hne
      have hs : (fun n => σ (ζ n)) ∈ RootSystem K :=
        ⟨fun n => (hz.1 n).map_of_injective σ.injective,
          fun m n => by simp only [← map_pow, hz.2 m n]⟩
      obtain ⟨u, hu, h⟩ := trans hz hs
      refine ⟨u, hu, fun ξ hx => ?_⟩
      obtain ⟨v, _, rfl⟩ := trans hz hx
      funext n
      have h' : σ (ζ n) = ζ n ^ u n := congrFun h n
      change σ (ζ n ^ v n) = (ζ n ^ v n) ^ u n
      rw [map_pow, h', pow_right_comm]
    · exact ⟨fun _ => 1, ⟨fun n => Nat.coprime_one_left _, fun _ _ => rfl⟩,
        fun ζ hz => (hne ⟨ζ, hz⟩).elim⟩
  · intro ζ hz u hu N
    have h1 := hz.1 N
    have h2 := h1.pow_of_coprime _ (hu.1 N)
    have hc : IsConjRoot ℚ (ζ N ^ u N) (ζ N) := by
      rw [IsConjRoot, ← Polynomial.cyclotomic_eq_minpoly_rat h1 N.pos,
        ← Polynomial.cyclotomic_eq_minpoly_rat h2 N.pos]
    haveI := isAlg
    haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩
    haveI : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ _
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 hc
    refine ⟨σ.toRingEquiv, ?_⟩
    rintro m n rfl
    change σ (ζ n) = _
    have hσ' : σ (ζ (m * n)) = ζ (m * n) ^ u (m * n) := hσ
    rw [← (pow_iff (hz.1 n) n.pos _ _).2 (hu.2 m n), ← hz.2 m n, map_pow, hσ', pow_right_comm]
