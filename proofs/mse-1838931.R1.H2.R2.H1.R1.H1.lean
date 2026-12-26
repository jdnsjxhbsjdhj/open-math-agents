import OMAReductions.R_mse_1838931_R1_H2_R2_H1_R1
import Mathlib

/-! Factorial-residue certificates for `mse-1838931.R1.H2.R2.H1.R1.H1`.

The conclusion holds for every prime `p ≡ 1 (mod 4)` with `256 < p < 100000`, without the
extra hypotheses. A kernel-evaluated checker walks `p = 257 + 4 * i` (24,936 values in 12 shards).
For each `p` it either finds a trial divisor `d` with `d * d ≤ p` (so `p` is not prime), or
it searches `j = 17, 18, ...` with the running residue `j! % p` until `j + 18 ≤ p` and the
residue passes trial division (so it is prime). An offline run shows that every such prime
needs at most 91 search steps; the checker allows 100. -/

namespace OMA.P_mse_1838931_R1_H2_R2_H1_R1_H1

/-- `true` only if trial division from `d` reaches `r < d * d` with no divisor found. -/
def noDiv (r : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => if r < d * d then true else (r % d != 0) && noDiv r (d + 1) f

theorem noDiv_spec (r : ℕ) : ∀ f d, noDiv r d f = true →
    ∀ e, d ≤ e → e * e ≤ r → ¬ e ∣ r := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h e hde he hdiv
    simp only [noDiv] at h
    split_ifs at h with hlt
    · have := Nat.mul_le_mul hde hde
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt2
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 e hlt2 he hdiv

/-- Trial-division primality test, valid below `400 ^ 2`. -/
def isPr (r : ℕ) : Bool := decide (2 ≤ r) && noDiv r 2 400

theorem isPr_spec {r : ℕ} (h : isPr r = true) : r.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hp
  have h1 : r ≠ 1 := by omega
  have hmp := Nat.minFac_prime h1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact noDiv_spec r 400 2 h.2 r.minFac hmp.two_le (by rw [← pow_two]; exact hsq)
    (Nat.minFac_dvd r)

/-- `true` only if some `d ≥ 2` with `d * d ≤ p` divides `p`. -/
def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => if p < d * d then false else (p % d == 0) || hasDiv p (d + 1) f

theorem hasDiv_spec (p : ℕ) : ∀ f d, 2 ≤ d → hasDiv p d f = true → ¬ p.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; simp [hasDiv] at h
  | succ f ih =>
    intro d hd h hp
    simp only [hasDiv] at h
    by_cases hlt : p < d * d
    · rw [if_pos hlt] at h
      exact absurd h (by decide)
    · rw [if_neg hlt] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · exact ih (d + 1) (by omega) h hp

/-- Search `j, j + 1, ...` with `acc = j! % p`. -/
def srch (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => false
  | j, acc, f + 1 => (decide (j + 18 ≤ p) && isPr acc) || srch p (j + 1) (acc * (j + 1) % p) f

theorem srch_spec (p : ℕ) : ∀ f j acc, acc = j.factorial % p → srch p j acc f = true →
    ∃ k, j ≤ k ∧ k + 18 ≤ p ∧ (k.factorial % p).Prime := by
  intro f
  induction f with
  | zero => intro j acc _ h; simp [srch] at h
  | succ f ih =>
    intro j acc hacc h
    simp only [srch, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · refine ⟨j, le_rfl, h1, ?_⟩
      rw [← hacc]
      exact isPr_spec h2
    · have hn : acc * (j + 1) % p = (j + 1).factorial % p := by
        rw [Nat.factorial_succ, hacc, Nat.mul_comm (j + 1)]
        exact (Nat.mod_modEq _ _).mul_right _
      obtain ⟨k, hk, hk2, hk3⟩ := ih (j + 1) _ hn h
      exact ⟨k, by omega, hk2, hk3⟩

def okp (p : ℕ) : Bool := hasDiv p 2 400 || srch p 17 (Nat.factorial 17 % p) 100

def chkFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | i, c + 1 => okp (257 + 4 * i) && chkFrom (i + 1) c

theorem chkFrom_spec : ∀ c i, chkFrom i c = true → ∀ t < c, okp (257 + 4 * (i + t)) = true := by
  intro c
  induction c with
  | zero => intro i _ t ht; omega
  | succ c ih =>
    intro i h t ht
    simp only [chkFrom, Bool.and_eq_true] at h
    rcases t with _ | t
    · simpa using h.1
    · have := ih (i + 1) h.2 t (by omega)
      rw [show i + (t + 1) = i + 1 + t by omega]
      exact this

theorem s0 : chkFrom (2078 * 0) 2078 = true := by decide +kernel

theorem s1 : chkFrom (2078 * 1) 2078 = true := by decide +kernel

theorem s2 : chkFrom (2078 * 2) 2078 = true := by decide +kernel

theorem s3 : chkFrom (2078 * 3) 2078 = true := by decide +kernel

theorem s4 : chkFrom (2078 * 4) 2078 = true := by decide +kernel

theorem s5 : chkFrom (2078 * 5) 2078 = true := by decide +kernel

theorem s6 : chkFrom (2078 * 6) 2078 = true := by decide +kernel

theorem s7 : chkFrom (2078 * 7) 2078 = true := by decide +kernel

theorem s8 : chkFrom (2078 * 8) 2078 = true := by decide +kernel

theorem s9 : chkFrom (2078 * 9) 2078 = true := by decide +kernel

theorem s10 : chkFrom (2078 * 10) 2078 = true := by decide +kernel

theorem s11 : chkFrom (2078 * 11) 2078 = true := by decide +kernel

theorem all_ok (i : ℕ) (hi : i < 24936) : okp (257 + 4 * i) = true := by
  have key : ∀ s < 12, chkFrom (2078 * s) 2078 = true := by
    intro s hs
    interval_cases s
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
    · exact s6
    · exact s7
    · exact s8
    · exact s9
    · exact s10
    · exact s11
  have hs := key (i / 2078) (by omega)
  have := chkFrom_spec 2078 _ hs (i % 2078) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

end OMA.P_mse_1838931_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_mse_1838931_R1_H2_R2_H1_R1.H1 := by
  intro p hp h256 hlt h4 _hres
  intros
  obtain ⟨i, rfl⟩ : ∃ i, p = 257 + 4 * i := ⟨(p - 257) / 4, by omega⟩
  have hok := OMA.P_mse_1838931_R1_H2_R2_H1_R1_H1.all_ok i (by omega)
  simp only [OMA.P_mse_1838931_R1_H2_R2_H1_R1_H1.okp, Bool.or_eq_true] at hok
  rcases hok with h | h
  · exact absurd hp (OMA.P_mse_1838931_R1_H2_R2_H1_R1_H1.hasDiv_spec _ 400 2 le_rfl h)
  · exact OMA.P_mse_1838931_R1_H2_R2_H1_R1_H1.srch_spec _ 100 17 _ rfl h
