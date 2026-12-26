import OMAReductions.R_oeis_a075791_R1_H2_R1
import Mathlib

private lemma eq_zero_of_sq_eq_ten_mul_sq (a b : ℤ) (h : a ^ 2 = 10 * b ^ 2) :
    a = 0 ∧ b = 0 := by
  suffices hb : ∀ n : ℕ, ∀ a b : ℤ, b.natAbs = n → a ^ 2 = 10 * b ^ 2 → a = 0 ∧ b = 0 from
    hb b.natAbs a b rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn hab
    by_cases hbz : b = 0
    · refine ⟨?_, hbz⟩
      subst hbz
      nlinarith
    · have h5a2 : (5 : ℤ) ∣ a ^ 2 := ⟨2 * b ^ 2, by linarith⟩
      have hp5 : Prime (5 : ℤ) := by norm_num
      have h5a : (5 : ℤ) ∣ a := hp5.dvd_of_dvd_pow h5a2
      obtain ⟨a', rfl⟩ := h5a
      have h5b2 : (5 : ℤ) ∣ 2 * b ^ 2 := ⟨a' ^ 2, by linarith⟩
      have h5b : (5 : ℤ) ∣ b := by
        rcases hp5.dvd_or_dvd h5b2 with h2 | hb2
        · norm_num at h2
        · exact hp5.dvd_of_dvd_pow hb2
      obtain ⟨b', rfl⟩ := h5b
      have hlt : b'.natAbs < n := by
        rw [← hn]
        simp only [Int.natAbs_mul, show (5 : ℤ).natAbs = 5 by rfl]
        have : 0 < b'.natAbs := Int.natAbs_pos.mpr (by intro hb0; apply hbz; simp [hb0])
        omega
      have ⟨ha', hb'⟩ := ih b'.natAbs hlt a' b' rfl (by linarith)
      simp [ha', hb']

theorem OMA.solution : OMA.R_oeis_a075791_R1_H2_R1.H1 := by
  intro d hd h5 c hc
  have hdpos : 0 < d := by omega
  let dn : ℕ := d.toNat
  have hdn : (dn : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hdn4 : 4 ≤ dn := by omega
  let M : ℕ := Nat.sqrt (4 * dn - 1) + 1
  let N : ℕ := Nat.sqrt ((4 * dn - 1) / 10) + 1
  have hMlt : 4 * dn - 1 < M * M := Nat.lt_succ_sqrt (4 * dn - 1)
  have hNlt : 4 * dn - 1 < 10 * (N * N) := by
    have h1 : (4 * dn - 1) / 10 < N * N := Nat.lt_succ_sqrt ((4 * dn - 1) / 10)
    omega
  have hMN : dn < M * N := by
    have hsq1 : (4 * dn - 1) * (4 * dn - 1) < (M * M) * (10 * (N * N)) :=
      Nat.mul_lt_mul'' hMlt hNlt
    have hsq2 : 10 * (dn * dn) ≤ (4 * dn - 1) * (4 * dn - 1) := by
      zify [show 1 ≤ 4 * dn by omega]
      nlinarith
    have hsq : dn * dn < (M * N) * (M * N) := by nlinarith
    by_contra h
    push Not at h
    exact absurd hsq (not_lt.mpr (Nat.mul_le_mul h h))
  have hMbound : (((M - 1 : ℕ) : ℤ)) ^ 2 < 4 * d := by
    have h1 : (M - 1) * (M - 1) ≤ 4 * dn - 1 := Nat.sqrt_le (4 * dn - 1)
    have h2 : (M - 1) * (M - 1) < 4 * dn := by omega
    zify at h2
    rw [hdn] at h2
    linarith
  have hNbound : 10 * (((N - 1 : ℕ) : ℤ)) ^ 2 < 4 * d := by
    have h1 : (N - 1) * (N - 1) ≤ (4 * dn - 1) / 10 := Nat.sqrt_le ((4 * dn - 1) / 10)
    have h2 : 10 * ((N - 1) * (N - 1)) < 4 * dn := by omega
    zify at h2
    rw [hdn] at h2
    linarith
  let f : Fin M × Fin N → Fin dn := fun p =>
    ⟨((((p.1 : ℕ) : ℤ) - c * ((p.2 : ℕ) : ℤ)) % d).toNat, by
      have hnonneg : 0 ≤ (((p.1 : ℕ) : ℤ) - c * ((p.2 : ℕ) : ℤ)) % d :=
        Int.emod_nonneg _ hdpos.ne'
      have hlt : (((p.1 : ℕ) : ℤ) - c * ((p.2 : ℕ) : ℤ)) % d < d :=
        Int.emod_lt_of_pos _ hdpos
      omega⟩
  have hcard : (Finset.univ : Finset (Fin dn)).card <
      (Finset.univ : Finset (Fin M × Fin N)).card := by
    simp [Fintype.card_prod]
    exact hMN
  obtain ⟨p1, -, p2, -, hne, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ => Finset.mem_univ _)
  let a : ℤ := (p1.1 : ℕ) - (p2.1 : ℕ)
  let b : ℤ := (p1.2 : ℕ) - (p2.2 : ℕ)
  have hnz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have ha0 : p1.1 = p2.1 := Fin.ext (by omega)
    have hb0 : p1.2 = p2.2 := Fin.ext (by omega)
    exact hne (Prod.ext ha0 hb0)
  have had : d ∣ a - c * b := by
    have hval := congrArg Fin.val hf
    dsimp [f] at hval
    have heq : (((p1.1 : ℕ) : ℤ) - c * ((p1.2 : ℕ) : ℤ)) % d =
        (((p2.1 : ℕ) : ℤ) - c * ((p2.2 : ℕ) : ℤ)) % d := by
      have hn1 : 0 ≤ (((p1.1 : ℕ) : ℤ) - c * ((p1.2 : ℕ) : ℤ)) % d :=
        Int.emod_nonneg _ hdpos.ne'
      have hn2 : 0 ≤ (((p2.1 : ℕ) : ℤ) - c * ((p2.2 : ℕ) : ℤ)) % d :=
        Int.emod_nonneg _ hdpos.ne'
      omega
    have hdvd : d ∣ (((p1.1 : ℕ) : ℤ) - c * ((p1.2 : ℕ) : ℤ)) -
        (((p2.1 : ℕ) : ℤ) - c * ((p2.2 : ℕ) : ℤ)) :=
      Int.modEq_iff_dvd.mp heq.symm
    have hring : (((p1.1 : ℕ) : ℤ) - c * ((p1.2 : ℕ) : ℤ)) -
        (((p2.1 : ℕ) : ℤ) - c * ((p2.2 : ℕ) : ℤ)) = a - c * b := by
      dsimp [a, b]; ring
    rwa [hring] at hdvd
  have ha_sq : a ^ 2 < 4 * d := by
    have h1 : -(((M - 1 : ℕ) : ℤ)) ≤ a := by dsimp [a]; omega
    have h2 : a ≤ ((M - 1 : ℕ) : ℤ) := by dsimp [a]; omega
    nlinarith
  have hb_sq : 10 * b ^ 2 < 4 * d := by
    have h1 : -(((N - 1 : ℕ) : ℤ)) ≤ b := by dsimp [b]; omega
    have h2 : b ≤ ((N - 1 : ℕ) : ℤ) := by dsimp [b]; omega
    nlinarith
  have hnorm_nz : a ^ 2 - 10 * b ^ 2 ≠ 0 := by
    intro hz
    have ⟨ha0, hb0⟩ := eq_zero_of_sq_eq_ten_mul_sq a b (by linarith)
    rcases hnz with h | h <;> exact h (by assumption)
  obtain ⟨k, hk⟩ := had
  obtain ⟨r, hr⟩ := hc
  let m : ℤ := r * b ^ 2 + 2 * c * b * k + d * k ^ 2
  have hm : a ^ 2 - 10 * b ^ 2 = d * m := by
    dsimp [m]
    linear_combination (a + c * b + d * k) * hk + b ^ 2 * hr
  have hm_bounds : -3 ≤ m ∧ m ≤ 3 := by
    have hlow : -4 * d < d * m := by nlinarith
    have hhigh : d * m < 4 * d := by nlinarith
    constructor <;> nlinarith
  have hm_nz : m ≠ 0 := by
    intro hz
    apply hnorm_nz
    rw [hm, hz, mul_zero]
  have ha5 : (a ^ 2) % 5 = 0 ∨ (a ^ 2) % 5 = 1 ∨ (a ^ 2) % 5 = 4 := by
    have : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [sq, Int.mul_emod, h]
  have hm_mod5 : (d * m) % 5 = (a ^ 2) % 5 := by
    rw [← hm]
    omega
  have hcheck : ∀ d5 m5 a5 : ℤ, (d5 = 1 ∨ d5 = 4) → (m5 = -3 ∨ m5 = -2 ∨ m5 = 2 ∨ m5 = 3) →
      (a5 = 0 ∨ a5 = 1 ∨ a5 = 4) → (d5 * m5) % 5 ≠ a5 := by
    intro d5 m5 a5 h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      rcases h3 with rfl | rfl | rfl <;> norm_num
  have hm_cases : m = -1 ∨ m = 1 := by
    by_contra h
    have hm_bad : m = -3 ∨ m = -2 ∨ m = 2 ∨ m = 3 := by omega
    have hmul : (d * m) % 5 = ((d % 5) * m) % 5 := by
      rw [Int.mul_emod, Int.mul_emod (d % 5) m 5, Int.emod_emod]
    rw [hmul] at hm_mod5
    exact hcheck (d % 5) m (a ^ 2 % 5) h5 hm_bad ha5 hm_mod5
  rcases hm_cases with h | h
  · exact ⟨a, b, by rw [hm, h]; ring, ⟨k, hk⟩⟩
  · refine ⟨3 * a + 10 * b, a + 3 * b, ?_, ?_⟩
    · have : a ^ 2 - 10 * b ^ 2 = d := by rw [hm, h]; ring
      linear_combination -this
    · exact ⟨(3 - c) * k - r * b, by linear_combination (3 - c) * hk - b * hr⟩
