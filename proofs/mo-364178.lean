import OMAStatements.S_mo_364178
import Mathlib

open OMA.S_mo_364178

theorem OMA.solution : type_of% @OMA.S_mo_364178.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H K _ _ _ ρ ι ⟨g, hg⟩ ⟨φ, hφ⟩
    exact hg ⟨φ g, by rw [← hφ]; rfl⟩
  · intro n hn p hp hgt ⟨φ, hφ⟩
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hcyc : IsCyclic (ZMod p)ˣ := inferInstance
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hne1 : g ^ (2 * n) ≠ 1 := by
      intro h1
      have hdvd : p - 1 ∣ 2 * n := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
      have hle : p - 1 ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
      omega
    have hval : (cycloPow p n) g = signToZMod p (φ g) := by
      rw [← hφ]; rfl
    have hsq : ((signToZMod p (φ g)) : (ZMod p)ˣ) ^ 2 = 1 := by
      rw [← map_pow]
      have hz : (φ g) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (φ g) with h | h <;> simp [h]
      rw [hz, map_one]
    rw [← hval] at hsq
    change (g ^ n) ^ 2 = 1 at hsq
    rw [← pow_mul, mul_comm n 2] at hsq
    exact hne1 hsq
  · intro p hp h5
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hzcard : Nat.card ℤˣ = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    have hpcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units]
    have hlt : Nat.card ℤˣ < Nat.card (ZMod p)ˣ := by omega
    refine ⟨hlt, fun hsurj => ?_⟩
    have hle : Nat.card (ZMod p)ˣ ≤ Nat.card ℤˣ := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective _ hsurj
    omega
  · intro m k hm hdvd hk
    obtain ⟨q, hq⟩ := hdvd
    have : NeZero m := ⟨by omega⟩
    have : NeZero k := ⟨by omega⟩
    have hq_pos : 1 ≤ q := by
      by_contra h
      push Not at h
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    let f : ZMod m → ZMod k := fun y => ((q * y.val : ℕ) : ZMod k)
    have hf_tors : ∀ y : ZMod m, m • f y = 0 := by
      intro y
      dsimp only [f]
      rw [nsmul_eq_mul, show (m : ZMod k) * ((q * y.val : ℕ) : ZMod k) =
        ((m * q * y.val : ℕ) : ZMod k) by push_cast; ring, ← hq]
      rw [Nat.cast_mul, CharP.cast_eq_zero (ZMod k) k, zero_mul]
    have hfinj : Function.Injective (fun y => (⟨f y, hf_tors y⟩ : {x : ZMod k // m • x = 0})) := by
      intro y1 y2 heq
      have hval : ((q * y1.val : ℕ) : ZMod k) = ((q * y2.val : ℕ) : ZMod k) :=
        congrArg Subtype.val heq
      have hmod : q * y1.val ≡ q * y2.val [MOD k] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
      rw [hq] at hmod
      have hmod_m : y1.val ≡ y2.val [MOD m] := by
        rw [Nat.ModEq] at hmod ⊢
        rw [mul_comm m q] at hmod
        have h1 : q * y1.val % (q * m) = q * (y1.val % m) :=
          Nat.mul_mod_mul_left q y1.val m
        have h2 : q * y2.val % (q * m) = q * (y2.val % m) :=
          Nat.mul_mod_mul_left q y2.val m
        rw [h1, h2] at hmod
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmod
      have hcast : ((y1.val : ℕ) : ZMod m) = ((y2.val : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_m
      simpa [ZMod.natCast_zmod_val] using hcast
    have hfsurj : Function.Surjective (fun y => (⟨f y, hf_tors y⟩ : {x : ZMod k // m • x = 0})) := by
      rintro ⟨x, hx⟩
      have hmul : m * x.val ≡ 0 [MOD k] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        simpa [nsmul_eq_mul] using hx
      have hdvd_x : k ∣ m * x.val := Nat.dvd_of_mod_eq_zero hmul
      have hdvd_mq : m * q ∣ m * x.val := by
        calc m * q = k := hq.symm
          _ ∣ m * x.val := hdvd_x
      have hq_dvd : q ∣ x.val := (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd_mq
      obtain ⟨r, hr⟩ := hq_dvd
      have hrm : r < m := by
        have hxlt : x.val < k := ZMod.val_lt x
        nlinarith [hxlt, hq, hr]
      refine ⟨(r : ZMod m), Subtype.ext ?_⟩
      dsimp only [f]
      rw [ZMod.val_natCast_of_lt hrm, ← hr, ZMod.natCast_zmod_val]
    exact ⟨(Equiv.ofBijective _ ⟨hfinj, hfsurj⟩).symm⟩
