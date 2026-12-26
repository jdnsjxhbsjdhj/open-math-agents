import OMAStatements.S_mo_68143
import Mathlib

namespace OMA_Helpers
open Polynomial

lemma key {K : Type} [Field K] (p : ℕ) (I J : Module.End K (Fin 2 → K)) (hI : I * I = -1)
    (hJ : J * J = ((-(p:ℤ) : ℤ) : Module.End K (Fin 2 → K))) (hIJ : J * I = -(I * J)) :
    (∃ c : K, 1 + c ^ 2 = 0) ∨ ∃ x y : K, x ^ 2 + y ^ 2 = -(p : K) := by
  set v : Fin 2 → K := Pi.single 0 1 with hv
  have v0 : v 0 = 1 := by simp [hv]
  have v1 : v 1 = 0 := by simp [hv]
  have h1 : I (I v) = -v := by
    have := congrArg (fun f => f v) hI
    simpa using this
  have h2 : J (J v) = (-(p:K)) • v := by
    have := congrArg (fun f => f v) hJ
    simp only [Module.End.mul_apply] at this
    rw [this]
    ext t
    simp
  have h3 : J (I v) = -(I (J v)) := by
    have := congrArg (fun f => f v) hIJ
    simpa using this
  by_cases hb : (I v) 1 = 0
  · left
    refine ⟨(I v) 0, ?_⟩
    have e : I v = ((I v) 0) • v := by
      ext t
      fin_cases t
      · simp [v0]
      · simp [v1, hb]
    have h4 : I (I v) = ((I v) 0) • ((I v) 0) • v := by
      conv_lhs => rw [e, map_smul, e]
      simp [v0]
    rw [h1] at h4
    have := congrFun h4 0
    simp [v0] at this
    linear_combination -this
  · right
    obtain ⟨x, y, e⟩ : ∃ x y : K, J v = x • v + y • I v := by
      refine ⟨(J v) 0 - (J v) 1 / (I v) 1 * (I v) 0, (J v) 1 / (I v) 1, ?_⟩
      ext t
      fin_cases t
      · simp [v0]
      · simp [v1, hb]
    refine ⟨x, y, ?_⟩
    have h4 : J (J v) = (x ^ 2 + y ^ 2) • v := by
      rw [e, map_add, map_smul, map_smul, h3, e, map_add, map_smul, map_smul, h1]
      module
    rw [h2] at h4
    have := congrFun h4 0
    simp [v0] at this
    exact this.symm

lemma key2 {K : Type} [Field K] (p : ℕ) (h : OMA.S_mo_68143.ActsOnPlane p K) :
    (∃ c : K, 1 + c ^ 2 = 0) ∨ ∃ x y : K, x ^ 2 + y ^ 2 = -(p : K) := by
  obtain ⟨f⟩ := h
  refine key p (f ⟨0,1,0,0⟩) (f ⟨0,0,1,0⟩) ?_ ?_ ?_
  · rw [← map_mul, ← map_one f, ← map_neg]
    congr 1
    ext <;> simp
  · rw [← map_mul, ← map_intCast f]
    congr 1
    ext <;> simp
  · rw [← map_mul, ← map_mul, ← map_neg]
    congr 1
    ext <;> simp

lemma mk {K : Type} [Field K] (p : ℕ) (x y : K) (h : x ^ 2 + y ^ 2 = -(p : K)) :
    OMA.S_mo_68143.ActsOnPlane p K := by
  let B : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) (-1 : ℤ) 0 (-(p:ℤ)) :=
    { i := !![0, -1; 1, 0]
      j := !![x, y; y, -x]
      k := !![-y, x; x, y]
      i_mul_i := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      j_mul_j := by
        ext a b; fin_cases a <;> fin_cases b <;> simp <;>
          first | ring1 | linear_combination h
      i_mul_j := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      j_mul_i := by
        ext a b; fin_cases a <;> fin_cases b <;> simp }
  exact ⟨(Matrix.toLinAlgEquiv' (R := K) (n := Fin 2)).toRingEquiv.toRingHom.comp
    (QuaternionAlgebra.lift B).toRingHom⟩

lemma unit_sq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (t : ℤ_[p]) : ‖1 + t ^ 2‖ = 1 := by
  by_contra h
  have h1 : ‖1 + t ^ 2‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) h
  have h2 : (1 + t ^ 2) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact h1
  rw [RingHom.mem_ker, map_add, map_one, map_pow] at h2
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := p) (y := PadicInt.toZMod t)
    (by linear_combination h2) hp

lemma noP (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (x y : ℚ_[p]) (hxy : ‖y‖ ≤ ‖x‖) (hx : x ≠ 0) :
    ‖x ^ 2 + y ^ 2‖ = ‖x‖ ^ 2 := by
  have ht : ‖y / x‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ hxy (norm_nonneg _)
  obtain ⟨t, ht'⟩ : ∃ t : ℤ_[p], (t : ℚ_[p]) = y / x := ⟨⟨_, ht⟩, rfl⟩
  have h := unit_sq p hp t
  rw [PadicInt.norm_def, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, ht'] at h
  have e : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by field_simp
  rw [e, norm_mul, h, norm_pow, mul_one]

lemma noP2 (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (x y : ℚ_[p]) (hxy : ‖y‖ ≤ ‖x‖)
    (h : x ^ 2 + y ^ 2 = -(p : ℚ_[p])) : False := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hx : x ≠ 0 := by
    rintro rfl
    have : y = 0 := by simpa using hxy
    subst this
    have : (p : ℚ_[p]) = 0 := by simpa using h.symm
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)
  have h1 := noP p hp x y hxy hx
  rw [h, norm_neg, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, ← zpow_natCast,
    ← zpow_mul, ← zpow_neg_one] at h1
  have := zpow_right_injective₀ (by linarith) hp1.ne' h1
  push_cast at this
  omega

lemma hens (l : ℕ) [Fact l.Prime] (u a : ℤ)
    (h : ‖((a ^ 2 - u : ℤ) : ℤ_[l])‖ < ‖((2 * a : ℤ) : ℤ_[l])‖ ^ 2) :
    ∃ z : ℚ_[l], z ^ 2 = u := by
  have e1 : aeval (a : ℤ_[l]) (X * X - C u : ℤ[X]) = ((a ^ 2 - u : ℤ) : ℤ_[l]) := by
    simp [pow_two]
  have e2 : aeval (a : ℤ_[l]) (derivative (X * X - C u : ℤ[X])) = ((2 * a : ℤ) : ℤ_[l]) := by
    simp [two_mul]
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := l) (F := (X * X - C u : ℤ[X])) (a := (a : ℤ_[l]))
    (by rw [e1, e2]; exact h)
  refine ⟨z, ?_⟩
  have : z ^ 2 = (u : ℤ_[l]) := by simpa [sub_eq_zero, pow_two] using hz
  exact_mod_cast congrArg (fun w : ℤ_[l] => (w : ℚ_[l])) this

lemma two_case (u : ℤ) (h : (8:ℤ) ∣ 1 - u) : ∃ z : ℚ_[2], z ^ 2 = u := by
  apply hens 2 u 1
  have h1 : ‖((1 ^ 2 - u : ℤ) : ℤ_[2])‖ ≤ ((2:ℕ) : ℝ) ^ (-((3:ℕ) : ℤ)) :=
    PadicInt.norm_int_le_pow_iff_dvd.2 (by simpa using h)
  have h2 : ‖((2 * 1 : ℤ) : ℤ_[2])‖ = 2⁻¹ := by
    have := PadicInt.norm_p (p := 2)
    simpa using this
  rw [h2]
  refine lt_of_le_of_lt h1 ?_
  norm_num

lemma odd_case (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) (p : ℕ) (a b : ZMod l) (ha : a ≠ 0)
    (h : a ^ 2 + b ^ 2 = -(p : ZMod l)) : ∃ x y : ℚ_[l], x ^ 2 + y ^ 2 = -(p : ℚ_[l]) := by
  obtain ⟨A, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨B, rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨z, hz⟩ := hens l (-p - B ^ 2) A (by
    have h1 : ‖((A ^ 2 - (-p - B ^ 2) : ℤ) : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination h
    have h2 : ‖((2 * A : ℤ) : ℤ_[l])‖ = 1 := by
      by_contra hc
      have h3 := lt_of_le_of_ne (PadicInt.norm_le_one _) hc
      rw [PadicInt.norm_int_lt_one_iff_dvd] at h3
      rcases (Nat.prime_iff_prime_int.1 (Fact.out : l.Prime)).dvd_or_dvd h3 with h4 | h4
      · have : l ∣ 2 := by exact_mod_cast h4
        exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
      · exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h4)
    rw [h2]; simpa using h1)
  refine ⟨z, B, ?_⟩
  rw [hz]; push_cast; ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_68143.main := by
  intro p _ hp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun l _ hl => ?_⟩
  · have : (0:ℚ) < p := by exact_mod_cast hp0
    rcases key2 p h with ⟨c, hc⟩ | ⟨x, y, hc⟩
    · nlinarith [sq_nonneg c]
    · nlinarith [sq_nonneg x, sq_nonneg y]
  · have : (0:ℝ) < p := by exact_mod_cast hp0
    rcases key2 p h with ⟨c, hc⟩ | ⟨x, y, hc⟩
    · nlinarith [sq_nonneg c]
    · nlinarith [sq_nonneg x, sq_nonneg y]
  · rcases key2 p h with ⟨c, hc⟩ | ⟨x, y, hc⟩
    · rcases le_total ‖c‖ ‖(1:ℚ_[p])‖ with h1 | h1
      · have := noP p hp 1 c h1 one_ne_zero
        rw [one_pow, hc] at this
        simp at this
      · have h0 : c ≠ 0 := by rintro rfl; simp at hc
        have := noP p hp c 1 h1 h0
        rw [one_pow, add_comm, hc, norm_zero] at this
        exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this.symm))
    · rcases le_total ‖y‖ ‖x‖ with h1 | h1
      · exact noP2 p hp x y h1 hc
      · exact noP2 p hp y x h1 (by rw [add_comm]; exact hc)
  · suffices h : ∃ x y : ℚ_[l], x ^ 2 + y ^ 2 = -(p : ℚ_[l]) by
      obtain ⟨x, y, h⟩ := h
      exact mk p x y h
    by_cases h2 : l = 2
    · subst h2
      by_cases h8 : p % 8 = 7
      · obtain ⟨z, hz⟩ := two_case (-p) (by omega)
        exact ⟨z, 0, by rw [hz]; push_cast; ring⟩
      · obtain ⟨z, hz⟩ := two_case (-p - 4) (by omega)
        exact ⟨z, 2, by rw [hz]; push_cast; ring⟩
    · obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq l (-(p : ZMod l))
      by_cases ha : a = 0
      · refine odd_case l h2 p b a ?_ (by rw [add_comm]; exact hab)
        rintro rfl
        subst ha
        have h0 : (p : ZMod l) = 0 := by simpa using hab.symm
        rw [ZMod.natCast_eq_zero_iff] at h0
        exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h0)
      · exact odd_case l h2 p a b ha hab
