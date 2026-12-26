import OMAStatements.S_mo_353925

namespace OMA.S_mo_353925
open MvPolynomial

private lemma selectTests {V I : Type} [AddCommGroup V] [Module ℂ V]
    (K : I → Submodule ℂ V) (W : Submodule ℂ V) [Module.Finite ℂ W] :
    ∃ s : Finset I, s.card ≤ Module.finrank ℂ W ∧
      ∀ p ∈ W, (∀ i ∈ s, p ∈ K i) → ∀ i, p ∈ K i := by
  classical
  suffices ∀ m : ℕ, ∀ A : Submodule ℂ V, A ≤ W → Module.finrank ℂ A ≤ m →
      ∃ s : Finset I, s.card ≤ m ∧ ∀ p ∈ A, (∀ i ∈ s, p ∈ K i) → ∀ i, p ∈ K i from
    this _ W le_rfl le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A hA hm
    have : Module.Finite ℂ A := Module.Finite.of_injective
      (Submodule.inclusion hA) (Submodule.inclusion_injective hA)
    by_cases h : ∀ p ∈ A, ∀ i, p ∈ K i
    · exact ⟨∅, by simp, fun p hp _ => h p hp⟩
    push Not at h
    obtain ⟨p, hp, i, hi⟩ := h
    have lt : A ⊓ K i < A := lt_of_le_not_ge inf_le_left
      (fun hle => hi ((show p ∈ A ⊓ K i from hle hp).2))
    have dim := (Submodule.finrank_lt_finrank_of_lt lt).trans_le hm
    obtain ⟨s, hs, key⟩ := ih _ dim (A ⊓ K i) (inf_le_left.trans hA) le_rfl
    refine ⟨insert i s, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    intro v hv hv'
    exact key v ⟨hv, hv' i (Finset.mem_insert_self _ _)⟩
      (fun j hj => hv' j (Finset.mem_insert_of_mem hj))

private lemma shell {n : ℕ} {U : Type} (Y : U → Mat n) :
    zeroLocus ℂ (J Y) = conormal Y := by
  ext z
  rw [J, zeroLocus_span]
  simp [conormal, moment, map_sum]

end OMA.S_mo_353925

open OMA.S_mo_353925 MvPolynomial

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_353925.main := by
  classical
  intro n G U _ R Y
  have projZero (p : P n) : proj Y p = 0 ↔ p ∈ J Y := Ideal.Quotient.eq_zero_iff_mem
  have radical (p : P n) :
      (∀ z : ↥(conormal Y), aeval z.val p = 0) ↔ IsNilpotent (proj Y p) := by
    rw [SetCoe.forall]
    change p ∈ vanishingIdeal ℂ (conormal Y) ↔ _
    rw [← shell,
      vanishingIdeal_zeroLocus_eq_radical, Ideal.mem_radical_iff]
    simp only [IsNilpotent, ← map_pow, projZero]
  constructor
  · intro red d
    obtain ⟨s, hs, key⟩ := selectTests (test R Y) (restrictTotalDegree (Coord n) ℂ d)
    refine ⟨s, hs, fun p hp h => ?_⟩
    have all := key p ((mem_restrictTotalDegree _ _ _).mpr hp) h
    have inv : proj Y p ∈ reduction R Y :=
      Subalgebra.mem_map.mpr ⟨p, Algebra.mem_iInf.mpr fun g => all (.inl g), rfl⟩
    obtain ⟨k, hk⟩ := (radical p).mp fun z => all (.inr z)
    let x : reduction R Y := ⟨proj Y p, inv⟩
    have nil : IsNilpotent x := ⟨k, Subtype.ext hk⟩
    exact (projZero p).mp (congrArg Subtype.val (red.eq_zero x nil))
  · intro crit
    refine ⟨fun x hx => ?_⟩
    obtain ⟨p, hp, he⟩ := Subalgebra.mem_map.mp x.property
    have nil : IsNilpotent (proj Y p) := by
      rw [he]
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, congrArg Subtype.val hk⟩
    obtain ⟨s, _, h⟩ := crit p.totalDegree
    apply Subtype.ext
    change x.val = 0
    rw [← he, projZero]
    apply h p le_rfl
    rintro (g|z) _
    · exact Algebra.mem_iInf.mp hp g
    · exact (radical p).mpr nil z
