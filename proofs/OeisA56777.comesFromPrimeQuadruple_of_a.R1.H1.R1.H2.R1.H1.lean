import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H2_R1

-- Credit: @TurtlesMaster1

namespace OMA.Sol_OeisA56777_R1_H2_H1

private def sumDiv (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumDiv n k + if n % (k + 1) = 0 then k + 1 else 0

private lemma sumDiv_eq (n : ℕ) : ∀ k, sumDiv n k = ∑ d ∈ (Finset.Icc 1 k).filter (fun d => d ∣ n), d
  | 0 => by simp [sumDiv]
  | k + 1 => by
    rw [sumDiv, sumDiv_eq n k]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert]
    by_cases hd : k + 1 ∣ n
    · have hmod : n % (k + 1) = 0 := Nat.mod_eq_zero_of_dvd hd
      rw [if_pos hmod, if_pos hd, Finset.sum_insert (by simp [hnot]), Nat.add_comm]
    · have hmod : n % (k + 1) ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [if_neg hmod, if_neg hd, Nat.add_zero]

private lemma sumDiv_eq_sigma {n : ℕ} (hn : 0 < n) :
    sumDiv n n = ArithmeticFunction.sigma 1 n := by
  have hset : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd⟩
  rw [sumDiv_eq, ArithmeticFunction.sigma_one_apply, hset]

private abbrev CheckK (k : ℕ) : Prop :=
  let u := 2 * k + 3
  u = 85 ∨ sumDiv (u + 6) (u + 6) ≠ sumDiv u u + 4

set_option maxRecDepth 4000 in
private lemma check_all : ∀ k < 149, CheckK k := by decide

private lemma tot85 : Nat.totient 85 = 64 := by decide
private lemma tot91 : Nat.totient 91 = 72 := by decide

end OMA.Sol_OeisA56777_R1_H2_H1

open OMA.Sol_OeisA56777_R1_H2_H1 in
theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H2_R1.H1 := by
  intro u hle hodd h1 hphi hsig
  intros
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have hu : u = 2 * (k - 1) + 3 := by omega
  have hchk := check_all (k - 1) (by omega)
  unfold CheckK at hchk
  rw [← hu] at hchk
  rcases hchk with rfl | hne
  · rw [show 85 + 6 = 91 by rfl, tot91, tot85] at hphi
    omega
  · rw [sumDiv_eq_sigma (by omega), sumDiv_eq_sigma (by omega)] at hne
    exact hne hsig
