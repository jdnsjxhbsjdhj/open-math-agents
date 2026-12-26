import OMAReductions.R_mo_239499_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R1_H2_R2_H3

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_zmod (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    ((powModFuel fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp [ZMod.natCast_mod]
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih' := ih (e / 2) hlt
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih']
        rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih']
        rw [← pow_add, show e / 2 + e / 2 = e by omega]

private def checkK (k : ℕ) : Bool :=
  k == 0 || k == 273 || powModFuel 14 2 (4 * k) ((4 * k + 1) ^ 2) % ((4 * k + 1) ^ 2) != 1

private def checkChunk (lo count : ℕ) : Bool :=
  (List.range count).all (fun i => checkK (lo + i))

private theorem chunk_0 : checkChunk 0 250 = true := by decide +kernel
private theorem chunk_1 : checkChunk 250 250 = true := by decide +kernel
private theorem chunk_2 : checkChunk 500 250 = true := by decide +kernel
private theorem chunk_3 : checkChunk 750 250 = true := by decide +kernel
private theorem chunk_4 : checkChunk 1000 250 = true := by decide +kernel
private theorem chunk_5 : checkChunk 1250 250 = true := by decide +kernel
private theorem chunk_6 : checkChunk 1500 250 = true := by decide +kernel
private theorem chunk_7 : checkChunk 1750 250 = true := by decide +kernel
private theorem chunk_8 : checkChunk 2000 250 = true := by decide +kernel
private theorem chunk_9 : checkChunk 2250 250 = true := by decide +kernel

private theorem checkK_of_chunk {lo count k : ℕ} (hc : checkChunk lo count = true)
    (hlo : lo ≤ k) (hhi : k < lo + count) : checkK k = true := by
  unfold checkChunk at hc
  rw [List.all_eq_true] at hc
  have hmem : k - lo ∈ List.range count := List.mem_range.mpr (by omega)
  have h := hc (k - lo) hmem
  rwa [show lo + (k - lo) = k by omega] at h

private theorem checkK_lt_2500 {k : ℕ} (hk : k < 2500) : checkK k = true := by
  by_cases h1 : k < 250
  · exact checkK_of_chunk chunk_0 (by omega) (by omega)
  · by_cases h2 : k < 500
    · exact checkK_of_chunk chunk_1 (by omega) (by omega)
    · by_cases h3 : k < 750
      · exact checkK_of_chunk chunk_2 (by omega) (by omega)
      · by_cases h4 : k < 1000
        · exact checkK_of_chunk chunk_3 (by omega) (by omega)
        · by_cases h5 : k < 1250
          · exact checkK_of_chunk chunk_4 (by omega) (by omega)
          · by_cases h6 : k < 1500
            · exact checkK_of_chunk chunk_5 (by omega) (by omega)
            · by_cases h7 : k < 1750
              · exact checkK_of_chunk chunk_6 (by omega) (by omega)
              · by_cases h8 : k < 2000
                · exact checkK_of_chunk chunk_7 (by omega) (by omega)
                · by_cases h9 : k < 2250
                  · exact checkK_of_chunk chunk_8 (by omega) (by omega)
                  · exact checkK_of_chunk chunk_9 (by omega) (by omega)

end OMA.P_mo_239499_R1_H2_R2_H3

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2.H3 := by
  intro p hp hle hmod hne heq
  set k := p / 4
  have hp_eq : p = 4 * k + 1 := by omega
  have hk_ne0 : k ≠ 0 := by
    have := hp.two_le
    omega
  have hk_ne273 : k ≠ 273 := by omega
  have hk_lt : k < 2500 := by omega
  have hchk := OMA.P_mo_239499_R1_H2_R2_H3.checkK_lt_2500 hk_lt
  unfold OMA.P_mo_239499_R1_H2_R2_H3.checkK at hchk
  have h0f : (k == 0) = false := beq_false_of_ne hk_ne0
  have h273f : (k == 273) = false := beq_false_of_ne hk_ne273
  simp only [h0f, h273f, Bool.false_or, bne_iff_ne, ne_eq] at hchk
  have hz := OMA.P_mo_239499_R1_H2_R2_H3.powModFuel_zmod 14 2 (4 * k) ((4 * k + 1) ^ 2) (by omega)
  have hpow : (2 : ZMod ((4 * k + 1) ^ 2)) ^ (4 * k) = 1 := by
    rw [← hp_eq, show 4 * k = p - 1 by omega]
    exact heq
  have hz1 : ((OMA.P_mo_239499_R1_H2_R2_H3.powModFuel 14 2 (4 * k) ((4 * k + 1) ^ 2) : ℕ) :
      ZMod ((4 * k + 1) ^ 2)) = (1 : ZMod ((4 * k + 1) ^ 2)) := by
    simpa using hz.trans (by simpa using hpow)
  have hmodEq : OMA.P_mo_239499_R1_H2_R2_H3.powModFuel 14 2 (4 * k) ((4 * k + 1) ^ 2) ≡
      1 [MOD (4 * k + 1) ^ 2] :=
    (ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using hz1)
  have h1lt : 1 < (4 * k + 1) ^ 2 := by
    have : 5 ≤ 4 * k + 1 := by omega
    nlinarith
  have hmod1 : 1 % (4 * k + 1) ^ 2 = 1 := Nat.mod_eq_of_lt h1lt
  rw [Nat.ModEq, hmod1] at hmodEq
  exact hchk hmodEq
