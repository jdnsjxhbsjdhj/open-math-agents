import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2

/-! Count the powers excluded by each of 9, 25 and 49 separately. For odd n,
all remaining obstructions at positive exponents come from primes at least 11. -/
namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R2

open scoped Classical

/-- Small square sieve budgets for the two lengths. -/
def H1 : Prop :=
  (∀ r : Fin 9, (List.range 16).countP (fun i => decide (2 ^ (i+1) % 9 = r.val)) ≤ 3 ∧ (List.range 24).countP (fun i => decide (2 ^ (i+1) % 9 = r.val)) ≤ 4) ∧
  (∀ r : Fin 25, (List.range 16).countP (fun i => decide (2 ^ (i+1) % 25 = r.val)) ≤ 1 ∧ (List.range 24).countP (fun i => decide (2 ^ (i+1) % 25 = r.val)) ≤ 2) ∧
  (∀ r : Fin 49, (List.range 16).countP (fun i => decide (2 ^ (i+1) % 49 = r.val)) ≤ 1 ∧ (List.range 24).countP (fun i => decide (2 ^ (i+1) % 49 = r.val)) ≤ 2)

theorem small_sieve : H1 := by
  unfold H1
  decide +kernel

/-- Bound simultaneous large square divisors independently of the small sieve. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ¬ 3 ∣ n → 2 ^ 16 < n → n < 2 ^ 32 → (List.range 16).countP (fun i => decide (∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p * p ∣ n - 2 ^ (i+1))) ≤ 10

def H3 : Prop :=
  ∀ n : ℕ, Odd n → ¬ 3 ∣ n → 2 ^ 32 ≤ n → n < 2 ^ 50 → (List.range 24).countP (fun i => decide (∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p * p ∣ n - 2 ^ (i+1))) ≤ 15

theorem cover (n m : ℕ) (ho : Odd n) (hm : 2 ^ m ≤ n)
    (bad : ∀ l : ℕ, 1 ≤ l → l ≤ m → ¬ Squarefree (n - 2 ^ l)) :
    m ≤ (List.range m).countP (fun i => decide (2 ^ (i+1) % 9 = (n % 9))) + (List.range m).countP (fun i => decide (2 ^ (i+1) % 25 = (n % 25))) +
      (List.range m).countP (fun i => decide (2 ^ (i+1) % 49 = (n % 49))) + (List.range m).countP (fun i => decide (∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p * p ∣ n - 2 ^ (i+1))) := by
  classical
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have prev := ih (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)) hm)
      (fun l hl hu => bad l hl (by omega))
    have h := bad (m+1) (by omega) le_rfl
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p, hp, hd⟩ := h
    have casesP : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ 11 ≤ p := by
      by_cases hh : 11 ≤ p
      · exact Or.inr (Or.inr (Or.inr (Or.inr hh)))
      interval_cases p <;> first | decide | exact absurd hp (by decide)
    simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, decide_eq_true_eq, zero_add]
    rcases casesP with rfl | rfl | rfl | rfl | hbig
    · obtain ⟨t, ht⟩ := ho
      rw [pow_succ] at hd hm
      omega
    · have e : 2 ^ (m+1) % 9 = n % 9 := (Nat.modEq_iff_dvd' hm).mpr hd
      rw [if_pos e]
      omega
    · have e : 2 ^ (m+1) % 25 = n % 25 := (Nat.modEq_iff_dvd' hm).mpr hd
      rw [if_pos e]
      omega
    · have e : 2 ^ (m+1) % 49 = n % 49 := (Nat.modEq_iff_dvd' hm).mpr hd
      rw [if_pos e]
      omega
    · have e : ∃ q : ℕ, q.Prime ∧ 11 ≤ q ∧ q * q ∣ n - 2 ^ (m+1) := ⟨p,hp,hbig,hd⟩
      rw [if_pos e]
      omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2.H2 := by
  intro h1 h2 h3 n ho hn hu ht
  by_contra h
  have bad (m : ℕ) (hm : 2 ^ m ≤ n) := cover n m ho hm (by
    intro l _ hl hs
    exact h ⟨n - 2 ^ l, l, hs, (Nat.sub_add_cancel
      (le_trans (Nat.pow_le_pow_right (by decide) hl) hm)).symm⟩)
  obtain ⟨a,b,c⟩ := h1
  specialize a ⟨n % 9, by omega⟩
  specialize b ⟨n % 25, by omega⟩
  specialize c ⟨n % 49, by omega⟩
  simp only at a b c
  by_cases hs : n < 2 ^ 32
  · specialize h2 n ho ht hn hs
    specialize bad 16 hn.le
    omega
  · specialize h3 n ho ht (by omega) hu
    specialize bad 24 (by omega)
    omega

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R2
