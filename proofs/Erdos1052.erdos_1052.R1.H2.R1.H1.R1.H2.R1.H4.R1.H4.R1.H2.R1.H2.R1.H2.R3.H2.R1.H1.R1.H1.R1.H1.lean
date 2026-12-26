import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1

/-!
Both witnesses are verified by radix-16 modular exponentiation. The generic
modular computation lemmas are adapted from Repeated53Levels. The final step
uses the canonical product-balance obstruction of upstream PR #171403.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1 (excludes_divisor)

private theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem dvd_pow_add_one_of_powMod (b e q f : ℕ) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases eq_or_lt_of_le hq with rfl | hgt
  · simp
  · rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]

private theorem exclude_by_modular_witness {m e z : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hz : z.Prime)
    (hzs : z ∈ ({23, 41, 53, 97} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * z ^ e * ∏ q ∈ P, q)
    (hm : m % 4 = 2) (d F : ℕ) (he : d < 16 ^ 6) (hF : 1 ≤ F)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % F)
      (fun _ ih n => (ih (n / 16)) ^ 16 * 4 ^ (n % 16) % F) 6 d = F - 1)
    (h3 : F % 3 = 2) (hc : Nat.Coprime F (2 * 5 * 23 * 41 * 53 * 97)) :
    ¬ d ∣ m / 2 := by
  exact excludes_divisor hP hz hzs E hm
    (dvd_pow_add_one_of_powMod 4 d F 6 he hF hmod) h3 hc

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hn z hz hzs hS hm
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  constructor
  · exact exclude_by_modular_witness hP hz hzs E hm (2657 ^ 2) 28238597
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  · exact exclude_by_modular_witness hP hz hzs E hm (2657 * 3761) 365782930109
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
