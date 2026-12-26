import OMAStatements.S_mo_218848

open OMA.S_mo_218848

namespace OMA.P218848

open Polynomial

theorem der (p : ℕ) (k : Type) [Field k] [CharP k p] (s : k) :
    derivative (X ^ p + C s * X : k[X]) = C s := by
  rw [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, mul_one,
    CharP.cast_eq_zero k p, C_0, zero_mul, zero_add]

theorem frob_bij (p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (hp : p.Prime) :
    Function.Bijective fun t : k => t ^ p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar k p := ExpChar.prime hp
  constructor
  · intro a b h
    exact frobenius_inj k p h
  · intro c
    exact IsAlgClosed.exists_pow_nat_eq c hp.pos

theorem fib_eq (p : ℕ) (k : Type) [Field k] (s c : k) :
    {x : k × k | f k p x = (s, c)} = (fun t : k => (s, t)) '' {t : k | t ^ p + s * t = c} := by
  ext ⟨a, b⟩
  constructor
  · intro h
    have h' : (a, b ^ p + a * b) = (s, c) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    subst h1
    exact ⟨b, h2, rfl⟩
  · rintro ⟨t, h, ht⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj ht
    subst h1
    subst h2
    show (s, t ^ p + s * t) = (s, c)
    rw [show t ^ p + s * t = c from h]

theorem ncard_fib (p : ℕ) (k : Type) [Field k] (s c : k) :
    {x : k × k | f k p x = (s, c)}.ncard = {t : k | t ^ p + s * t = c}.ncard := by
  rw [fib_eq]
  exact Set.ncard_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)

theorem count_ne (p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (s c : k) (hs : s ≠ 0) : {t : k | t ^ p + s * t = c}.ncard = p := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : k[X], P = X ^ p + (C s * X - C c) := ⟨_, rfl⟩
  have hlin : (C s * X - C c : k[X]).natDegree ≤ 1 := by compute_degree
  have h1 : (C s * X - C c : k[X]).natDegree < (X ^ p : k[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt hlin hp.one_lt
  have hdeg : P.natDegree = p := by
    rw [hP, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact hp.ne_zero hdeg.symm
  have hder : derivative P = C s := by
    have h2 : P = (X ^ p + C s * X) - C c := by rw [hP]; ring
    rw [h2, derivative_sub, derivative_C, sub_zero, der p k s]
  have hsep : P.Separable := by
    unfold Polynomial.Separable
    exact ⟨0, C s⁻¹, by rw [hder, zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hs, C_1]⟩
  have hnod : P.roots.Nodup := nodup_roots hsep
  have hcard : Multiset.card P.roots = P.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits P)
  have hset : {t : k | t ^ p + s * t = c} = ↑P.roots.toFinset := by
    ext t
    rw [Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP]
    simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
    constructor
    · intro h
      rw [← h]
      ring
    · intro h
      linear_combination h
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hnod, hcard, hdeg]

theorem count_zero (p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (c : k) : {t : k | t ^ p + 0 * t = c}.ncard = 1 := by
  obtain ⟨t0, ht0⟩ := (frob_bij p k hp).2 c
  rw [Set.ncard_eq_one]
  refine ⟨t0, ?_⟩
  ext t
  rw [Set.mem_setOf_eq, Set.mem_singleton_iff, zero_mul, add_zero]
  constructor
  · intro h
    exact (frob_bij p k hp).1 (h.trans ht0.symm)
  · intro h
    rw [h]
    exact ht0

end OMA.P218848

theorem OMA.solution : type_of% @OMA.S_mo_218848.main := by
  intro p k _ _ _ hp
  refine ⟨fun s => OMA.P218848.der p k s, ?_, ?_, ?_, ?_⟩
  · have h : (fun t : k => (f k p (0, t)).2) = fun t : k => t ^ p := by
      funext t
      show t ^ p + 0 * t = t ^ p
      rw [zero_mul, add_zero]
    rw [h]
    exact OMA.P218848.frob_bij p k hp
  · intro s c hs
    rw [OMA.P218848.ncard_fib]
    exact OMA.P218848.count_ne p k hp s c hs
  · intro c
    rw [OMA.P218848.ncard_fib]
    exact OMA.P218848.count_zero p k hp c
  · ext ⟨a, b⟩
    constructor
    · intro h
      have h' : (a, b ^ p + a * b) = (0, 0) := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      subst h1
      rw [zero_mul, add_zero] at h2
      have hb : b = 0 := (pow_eq_zero_iff hp.ne_zero).mp h2
      subst hb
      exact Set.mem_singleton _
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h]
      show ((0 : k), (0 : k) ^ p + 0 * 0) = (0, 0)
      rw [zero_pow hp.ne_zero, zero_mul, add_zero]
