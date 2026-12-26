import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1_H2_R1

/-- Finite certificate for the six masks and the inverse of a prime square modulo 18. -/
def H1 : Prop :=
  let shifts : ℕ → List ℕ := fun b =>
    match b with
    | 1 => [1,2,3,4,5,7,8,9,10,11,13]
    | 5 => [1,2,3,4,6,7,8,9,10,12,13]
    | 7 => [1,2,3,5,6,7,8,9,11,12,13]
    | 11 => [2,3,4,5,6,8,9,10,11,12]
    | 13 => [1,3,4,5,6,7,9,10,11,12,13]
    | _ => [1,2,4,5,6,7,8,10,11,12,13]
  (∀ b : Fin 18, b.val % 2 = 1 → b.val % 3 ≠ 0 →
    b.val = 11 ∨ b.val ∈ [1,5,7,13,17]) ∧
  (∀ b : Fin 18, b.val % 2 = 1 → b.val % 3 ≠ 0 →
    (shifts b.val).all (fun e => decide (1 ≤ e ∧ e ≤ 13 ∧ b.val % 9 ≠ 2^e % 9)) = true) ∧
  (∀ a : Fin 18, a.val % 2 ≠ 0 → a.val % 3 ≠ 0 → a.val ^ 6 % 18 = 1)

/-- The ten families of progressions for residue 11 have no common index in range. -/
def H2 : Prop :=
  let shifts : ℕ → List ℕ := fun b =>
    match b with
    | 1 => [1,2,3,4,5,7,8,9,10,11,13]
    | 5 => [1,2,3,4,6,7,8,9,10,12,13]
    | 7 => [1,2,3,5,6,7,8,9,11,12,13]
    | 11 => [2,3,4,5,6,8,9,10,11,12]
    | 13 => [1,3,4,5,6,7,9,10,11,12,13]
    | _ => [1,2,4,5,6,7,8,10,11,12,13]
  let marks : ℕ → ℕ → Set ℕ := fun b e =>
    {m | ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p < 2^25 ∧
      ∃ k : ℕ, m = p^2 * k + (p^2 * ((p^4 * (b + 18 - 2^e % 18)) % 18) + 2^e) / 18}
  (Set.Icc ((2^24 : ℕ) / 18) ((2^50 : ℕ) / 18) ∩
    ⋂ e ∈ shifts 11, marks 11 e) = ∅

/-- The five sieves with eleven active exponents. -/
def H3 : Prop :=
  let shifts : ℕ → List ℕ := fun b =>
    match b with
    | 1 => [1,2,3,4,5,7,8,9,10,11,13]
    | 5 => [1,2,3,4,6,7,8,9,10,12,13]
    | 7 => [1,2,3,5,6,7,8,9,11,12,13]
    | 11 => [2,3,4,5,6,8,9,10,11,12]
    | 13 => [1,3,4,5,6,7,9,10,11,12,13]
    | _ => [1,2,4,5,6,7,8,10,11,12,13]
  let marks : ℕ → ℕ → Set ℕ := fun b e =>
    {m | ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p < 2^25 ∧
      ∃ k : ℕ, m = p^2 * k + (p^2 * ((p^4 * (b + 18 - 2^e % 18)) % 18) + 2^e) / 18}
  ∀ b : ℕ, b ∈ [1,5,7,13,17] →
    (Set.Icc ((2^24 : ℕ) / 18) ((2^50 : ℕ) / 18) ∩
      ⋂ e ∈ shifts b, marks b e) = ∅

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1.H2 := by
  let shifts : ℕ → List ℕ := fun b =>
    match b with
    | 1 => [1,2,3,4,5,7,8,9,10,11,13]
    | 5 => [1,2,3,4,6,7,8,9,10,12,13]
    | 7 => [1,2,3,5,6,7,8,9,11,12,13]
    | 11 => [2,3,4,5,6,8,9,10,11,12]
    | 13 => [1,3,4,5,6,7,9,10,11,12,13]
    | _ => [1,2,4,5,6,7,8,10,11,12,13]
  let marks : ℕ → ℕ → Set ℕ := fun b e =>
    {m | ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p < 2^25 ∧
      ∃ k : ℕ, m = p^2 * k + (p^2 * ((p^4 * (b + 18 - 2^e % 18)) % 18) + 2^e) / 18}
  rintro ⟨classes, masks, inv⟩ h2 h3 n hn hlo hhi hthree p _ hp
  let b : Fin 18 := ⟨n % 18, Nat.mod_lt _ (by decide)⟩
  have hb : b.val = n % 18 := rfl
  have ho : b.val % 2 = 1 := by obtain ⟨t, ht⟩ := hn; omega
  have ht : b.val % 3 ≠ 0 := by omega
  change (Set.Icc ((2^24 : ℕ) / 18) ((2^50 : ℕ) / 18) ∩ ⋂ e ∈ shifts 11, marks 11 e) = ∅ at h2
  have empty : (Set.Icc ((2^24 : ℕ) / 18) ((2^50 : ℕ) / 18) ∩
      ⋂ e ∈ shifts b.val, marks b.val e) = ∅ := by
    rcases classes b ho ht with he | he
    · rw [he]; exact h2
    · exact h3 _ he
  apply Set.notMem_empty (n / 18)
  rw [← empty]
  refine ⟨⟨Nat.div_le_div_right hlo, Nat.div_le_div_right hhi.le⟩, ?_⟩
  refine Set.mem_iInter.mpr fun e => Set.mem_iInter.mpr fun he => ?_
  obtain ⟨he1, he2, hne⟩ := of_decide_eq_true (List.all_eq_true.mp (masks b ho ht) e he)
  let i : Fin 13 := ⟨e - 1, by omega⟩
  have hi : i.val + 1 = e := Nat.sub_add_cancel he1
  have hle : 2^e ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (show e ≤ 24 by omega)) hlo
  specialize hp i
  rw [hi] at hp
  obtain ⟨hprime, hgt, hlt, q, hq⟩ := hp (by change ¬ 9 ∣ n - 2^e; omega)
  let r := p i
  have hr2 : ¬ 2 ∣ r := fun h => by
    have := (hprime.dvd_iff_eq (by decide : 2 ≠ 1)).mp h
    omega
  have hr3 : ¬ 3 ∣ r := fun h => by
    have := (hprime.dvd_iff_eq (by decide : 3 ≠ 1)).mp h
    omega
  have hr : r^6 % 18 = 1 := by
    rw [Nat.pow_mod]
    exact inv ⟨r % 18, Nat.mod_lt _ (by decide)⟩ (by change r % 18 % 2 ≠ 0; omega)
      (by change r % 18 % 3 ≠ 0; omega)
  change n - 2^e = r^2 * q at hq
  have hc : (r^4 * (b.val + 18 - 2^e % 18)) % 18 = q % 18 := by
    calc
      _ = (r^4 * (r^2 * q)) % 18 := by
        rw [Nat.mul_mod, Nat.mul_mod (r^4) (r^2 * q)]
        rw [show (b.val + 18 - 2^e % 18) % 18 = (r^2 * q) % 18 by omega]
      _ = q % 18 := by
        rw [← mul_assoc, ← pow_add, Nat.mul_mod, hr, one_mul, Nat.mod_mod]
  refine ⟨r, hprime, hgt, hlt, q / 18, ?_⟩
  rw [hc]
  have hnq : n = 18 * (r^2 * (q / 18)) + (r^2 * (q % 18) + 2^e) := by
    calc
      n = r^2 * q + 2^e := by omega
      _ = _ := by
        conv => lhs; arg 1; arg 2; rw [← Nat.mod_add_div q 18]
        ring
  rw [hnq, Nat.mul_add_div (by decide : 0 < 18)]

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1_H2_R1
