import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 677, https://www.erdosproblems.com/677, Formal Conjectures authors.
-- Reduction chain by @phase-shift-lab, @Valentinhse, @T-Julsgaard and
-- @Ethan-prog-netizen, whose prime_pow_dvd_lcmInterval_iff is used below.
-- Related work on bounded shifts in sibling steps by @chaselario and
-- @jmillertasirio, and on common divisors by @Ethant35 and @vincentmstark-spec.
-- An elementary factorial bound suffices for this shift, without prime estimates.

-- Subtract the two length-j windows. The products times their
-- respective missing endpoints are the same length-(j+1) product.
private lemma consecutive {L : ℕ} (j x : ℕ)
    (h : ∀ y : ℕ, x ≤ y → y ≤ x+j → y ∣ L) :
    x.ascFactorial (j+1) ∣ j.factorial * L := by
  induction j generalizing x with
  | zero => simpa [Nat.ascFactorial] using h x le_rfl (by omega)
  | succ j ih =>
    have left := ih x (fun y hy hz => h y hy (by omega))
    have right := ih (x+1) (fun y hy hz => h y (by omega) (by omega))
    have h₁ : x.ascFactorial (j+1+1) ∣ (x+(j+1)) * (j.factorial * L) := by
      rw [Nat.ascFactorial_succ]
      exact Nat.mul_dvd_mul_left _ left
    have h₂ : x.ascFactorial (j+1+1) ∣ x * (j.factorial * L) := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      exact Nat.mul_dvd_mul_left _ right
    rw [Nat.factorial_succ, Nat.mul_assoc]
    rw [Nat.add_mul] at h₁
    exact (Nat.dvd_add_right h₂).mp h₁

open Finset OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1

-- A common prime power divides a positive difference of size ≤ 3k.
-- Thus every entry divides (3k)!, whereas the whole product is too large.
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro m n k hk _ hmn _ hgap hlarge heq
  have hall (x : ℕ) (lo : m+1 ≤ x) (hi : x ≤ m+1+(k-1)) : x ∣ (3*k).factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p s hp hpx
    have hit : p^s ∣ lcmInterval m k := (prime_pow_dvd_lcmInterval_iff hp).mpr <|
      Or.inr ⟨x-m, mem_Ioc.mpr ⟨by omega, by omega⟩, by rwa [show m+(x-m) = x by omega]⟩
    rw [heq] at hit
    rcases (prime_pow_dvd_lcmInterval_iff hp).mp hit with rfl | ⟨i,hi',hpi⟩
    · simp
    · simp only [mem_Ioc] at hi'
      exact (Nat.dvd_sub hpx hpi).trans (Nat.dvd_factorial (by omega) (by omega))
  have hd := consecutive (k-1) (m+1) hall
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hd
  have hprod := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hd
  have hbase : k^7 < m+1 := by
    have hk7 : k ≤ k^7 := Nat.le_self_pow (by decide) k
    have : 2*k^7 ≤ k^8 := by rw [pow_succ]; nlinarith
    omega
  have lower := Nat.pow_lt_pow_left hbase (by omega : k ≠ 0)
  have upper : (k-1).factorial * (3*k).factorial ≤ (k^7)^k := by
    calc
      _ ≤ k^k * (k^2)^(3*k) := by
        exact Nat.mul_le_mul
          ((Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow _))
          ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by nlinarith) _))
      _ = (k^7)^k := by rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
  exact lower.not_ge (((Nat.pow_succ_le_ascFactorial _ _).trans hprod).trans upper)
