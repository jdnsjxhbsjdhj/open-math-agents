import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1

-- Credit: @mjkang-estrella
-- Erdős 677, https://www.erdosproblems.com/677, formalized by the
-- Formal Conjectures authors. Reductions by @sntntHb, @tshephard-ca
-- (citing @MacChan1203 and Danesh–Bianchetti), and @Ethan-prog-netizen.
-- Related common-divisor observations in the root notes of @Ethant35 and
-- @vincentmstark-spec. This proof uses the fourth finite difference of
-- reciprocals to force a large prime power in just the first five entries.

namespace FiveConsecutive

-- If five consecutive integers divide L, their product divides 4! L.
private lemma five {n L : ℕ} (h₁ : n+1 ∣ L) (h₂ : n+2 ∣ L)
    (h₃ : n+3 ∣ L) (h₄ : n+4 ∣ L) (h₅ : n+5 ∣ L) :
    (n+1)*(n+2)*(n+3)*(n+4)*(n+5) ∣ 24 * L := by
  rw [← Int.natCast_dvd_natCast] at *
  push_cast at *
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  obtain ⟨d, hd⟩ := h₄
  obtain ⟨e, he⟩ := h₅
  refine ⟨a - 4*b + 6*c - 4*d + e, ?_⟩
  linear_combination
    ((n:ℤ)+2)*(n+3)*(n+4)*(n+5)*ha -
    4*((n:ℤ)+1)*(n+3)*(n+4)*(n+5)*hb +
    6*((n:ℤ)+1)*(n+2)*(n+4)*(n+5)*hc -
    4*((n:ℤ)+1)*(n+2)*(n+3)*(n+5)*hd +
    ((n:ℤ)+1)*(n+2)*(n+3)*(n+4)*he

private lemma large {n : ℕ} (hn : 1024 ≤ n) :
    ∃ x p a : ℕ, n < x ∧ x ≤ n+5 ∧ p.Prime ∧ p^a ∣ x ∧ 31 ≤ p^a := by
  by_contra! bad
  have h (x : ℕ) (lo : n < x) (hi : x ≤ n+5) : x ∣ 2329089562800 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpx
    have h0 : 0 < p^a := pow_pos hp.pos _
    have hall : ∀ t : ℕ, t < 31 → 0 < t → t ∣ 2329089562800 := by decide
    exact hall _ (bad x p a lo hi hp hpx) h0
  have d := five (h (n+1) (by omega) (by omega)) (h (n+2) (by omega) (by omega))
    (h (n+3) (by omega) (by omega)) (h (n+4) (by omega) (by omega))
    (h (n+5) (by omega) (by omega))
  have hle := Nat.le_of_dvd (by norm_num : 0 < 24 * 2329089562800) d
  have lb : 1024 * 1024 * 1024 * 1024 * 1024 ≤ (n+1)*(n+2)*(n+3)*(n+4)*(n+5) := by
    have h1 : 1024 ≤ n+1 := by omega
    have h2 : 1024 ≤ n+2 := by omega
    have h3 : 1024 ≤ n+3 := by omega
    have h4 : 1024 ≤ n+4 := by omega
    have h5 : 1024 ≤ n+5 := by omega
    gcongr
  omega

private lemma separate {n m k : ℕ} (hn : 1024 ≤ n) (hk : 5 ≤ k) (hm : n+k ≤ m)
    (hgap : m+k ≤ n+31) (h16 : n / 16 = (n+k) / 16) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  obtain ⟨x,p,a,hx,hx',hp,hd,hl⟩ := large hn
  have cross (q : ℕ) (dq : q ∣ x) : n / q < (n+k) / q :=
    lt_of_lt_of_le (Nat.div_lt_div_of_lt_of_dvd dq hx) (Nat.div_le_div_right (by omega))
  have hodd : p ≠ 2 := by
    rintro rfl
    have ha : 4 ≤ a := by
      by_contra! he
      interval_cases a <;> norm_num at hl
    exact (cross 16 (dvd_trans (Nat.pow_dvd_pow 2 ha) hd)).ne h16
  refine ⟨p,a,hp,hodd,iff_of_true (cross _ hd) ?_⟩
  obtain ⟨u, hu⟩ := hd
  rw [mul_comm] at hu
  have below : u ≤ m / p^a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have above : (m+k) / p^a < u+1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.add_mul, one_mul]
    omega
  omega

end FiveConsecutive

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1.H2 := by
  intro n m k hk _ hn hm _ _ hnn _ hmk
  exact FiveConsecutive.separate (by omega) hk (by omega) (by omega) (by omega)
