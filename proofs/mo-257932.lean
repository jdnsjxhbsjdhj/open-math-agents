import OMAStatements.S_mo_257932
import Mathlib

open OMA.S_mo_257932

theorem OMA.solution : type_of% @OMA.S_mo_257932.main := by
  intro N p hN
  haveI : NeZero N := ⟨hN.ne'⟩
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hB : Nat.card (allowedB N p) = Nat.gcd N p := by
    have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod N) p
    rw [Nat.card_zmod] at h
    rw [← h]
    refine Nat.card_congr (Equiv.setCongr ?_)
    ext x
    simp [allowedB, AddMonoidHom.mem_ker]
  have hT' : transparent N p = allowedB N p := by
    ext a
    constructor
    · intro h
      have h1 := h 1
      rwa [mul_one] at h1
    · intro h b
      have h1 : (p : ZMod N) * a = 0 := h
      rw [h1, zero_mul]
  have hT : Nat.card (transparent N p) = Nat.gcd N p := by rw [hT', hB]
  have hker : Nat.card (AddMonoidHom.mulLeft (p : ZMod N)).ker = Nat.gcd N p := hB
  have hg : 0 < Nat.gcd N p := Nat.gcd_pos_of_pos_left _ hN
  have hQ : Nat.card (ZMod N ⧸ gaugeShift N p) = Nat.gcd N p := by
    have h1 := AddSubgroup.card_mul_index (AddMonoidHom.mulLeft (p : ZMod N)).ker
    rw [AddSubgroup.index_ker, hker] at h1
    have h2 := AddSubgroup.card_mul_index (gaugeShift N p)
    have h3 : 0 < Nat.card (gaugeShift N p) := Nat.card_pos
    change Nat.gcd N p * Nat.card (gaugeShift N p) = _ at h1
    rw [← h1, mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_right h3 h2
  refine ⟨?_, ?_, ?_, hT, hQ, hB, ?_, ?_, ?_⟩
  · intro he a a' h
    obtain ⟨m, hm⟩ := he
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a' a N).1 h.symm
    have ha : a = a' + N * k := by linarith
    have hm' : (N : ℂ) * p = m + m := by exact_mod_cast hm
    unfold theta
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨p * a' * k + m * k ^ 2, ?_⟩
    subst ha
    push_cast
    field_simp
    linear_combination (N : ℂ) * k ^ 2 * hm'
  · intro a b
    unfold theta monodromy
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · intro a b
    unfold monodromy
    rw [Complex.exp_eq_one_iff]
    have hpi := Complex.two_pi_I_ne_zero
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [mul_comm (n : ℂ)] at hn
      have h2 := mul_left_cancel₀ hpi hn
      rw [div_eq_iff hNc] at h2
      have : ((p * a * b : ℤ) : ℂ) = ((N * n : ℤ) : ℂ) := by push_cast; rw [h2]; ring
      exact_mod_cast this
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have : (p : ℂ) * a * b = N * n := by exact_mod_cast hn
      rw [this]
      field_simp
  · rw [Nat.card_fun, Nat.card_fun, hT, hQ]
  · rw [Nat.card_fun, hT]; simp
  · rw [← hT]
    constructor
    · intro h
      rw [h]; simp
    · intro h
      rw [Nat.card_eq_one_iff_unique] at h
      obtain ⟨hs, -⟩ := h
      have h0 : (0 : ZMod N) ∈ transparent N p := fun b => by simp
      ext x
      constructor
      · intro hx
        exact congrArg Subtype.val (hs.elim ⟨x, hx⟩ ⟨0, h0⟩)
      · intro hx
        rw [Set.mem_singleton_iff.1 hx]
        exact h0
