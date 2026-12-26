import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1

/-!
Use the interval ending at a prime square. For square offsets we can enforce
smoothness by putting p in the class 1 modulo (k+1)!, since i+1 then
divides p+i. Only the nonsquare shifts require simultaneous smoothness.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R3

def H1 : Prop :=
  ∀ k p i : ℕ, k + 1 < p → (k + 1).factorial ∣ p - 1 →
    1 ≤ i → i ≤ k → ∀ q : ℕ, q.Prime → q ∣ p ^ 2 - i ^ 2 → q ≤ p

def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k → ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ (k + 1).factorial ∣ p - 1 ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ k → (∀ i : ℕ, d ≠ i ^ 2) →
      ∀ q : ℕ, q.Prime → q ∣ p ^ 2 - d → q ≤ p

theorem square_offsets : H1 := by
  intro k p i hpk hfac hi hik q hq hd
  rw [Nat.sq_sub_sq] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · have ha : i + 1 ∣ p - 1 :=
      dvd_trans (Nat.dvd_factorial (by omega) (by omega : i + 1 ≤ k + 1)) hfac
    have hb : i + 1 ∣ p + i := by
      rw [show p + i = (p - 1) + (i + 1) by omega]
      exact dvd_add ha (dvd_refl _)
    obtain ⟨r, hr⟩ := hb
    rw [hr] at h
    rcases hq.dvd_mul.mp h with hq' | hq'
    · exact (Nat.le_of_dvd (by omega) hq').trans (by omega)
    · have hrpos : 0 < r := by
        by_contra! hz
        simp [show r = 0 by omega] at hr
        omega
      have := Nat.mul_le_mul_right r (show 2 ≤ i + 1 by omega)
      exact (Nat.le_of_dvd hrpos hq').trans (by omega)
  · exact (Nat.le_of_dvd (by omega) h).trans (by omega)

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1.H2 := by
  intro hs hn k hk
  obtain ⟨p, hp, hpk, hf, hn'⟩ := hn k hk
  have hp2 : p ≤ p ^ 2 := by nlinarith
  let S := Finset.Icc (p ^ 2 - k) (p ^ 2)
  let P := ∏ m ∈ S, m
  have hmem : p ^ 2 ∈ S := Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩
  have hd : p ^ 2 ∣ P := Finset.dvd_prod_of_mem _ hmem
  have h0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
  let q := P.maxPrimeFac
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt P (by omega)
  have hl : p ≤ q := Nat.le_maxPrimeFac h0 hp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd)
  have hu : q ≤ p := by
    obtain ⟨m, hm, hqm⟩ := (Prime.dvd_finsetProd_iff hq.prime (fun m : ℕ ↦ m)).mp
      (Nat.maxPrimeFac_dvd (n := ∏ m ∈ S, m))
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hm
    by_cases he : m = p ^ 2
    · rw [he] at hqm
      exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hqm)
    let d := p ^ 2 - m
    have hd1 : 1 ≤ d := by unfold d; omega
    have hdk : d ≤ k := by unfold d; omega
    have hdiv : q ∣ p ^ 2 - d := by rwa [show p ^ 2 - d = m by unfold d; omega]
    by_cases ht : ∃ i : ℕ, d = i ^ 2
    · obtain ⟨i, hi⟩ := ht
      rw [hi] at hdiv
      exact hs k p i hpk hf (by nlinarith) (by nlinarith) q hq hdiv
    · exact hn' d hd1 hdk (fun i hi ↦ ht ⟨i, hi⟩) q hq hdiv
  refine ⟨p ^ 2 - k, p ^ 2, ⟨by omega, by omega, by omega, ?_⟩, by omega⟩
  change q ^ 2 ∣ P
  rwa [le_antisymm hu hl]

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R3
