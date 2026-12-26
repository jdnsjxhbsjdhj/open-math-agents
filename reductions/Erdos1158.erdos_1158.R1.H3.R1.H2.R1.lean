import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1

namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1

/-- Delete one transversal per labelled copy and pad with isolated vertices. -/
def H1 : Prop :=
  ∀ v n t r : ℕ, v ≤ n → 0 < t → 0 < r →
    ∀ E : Finset (Finset (Fin v)), (∀ e ∈ E, e.card = t) →
    ∀ C : Finset (Fin t × Fin r ↪ Fin v),
    (∀ f : Fin t × Fin r ↪ Fin v,
      (∀ a : Fin t → Fin r, (Finset.univ.image fun i => f (i, a i)) ∈ E) → f ∈ C) →
    E.card - C.card ≤ Hypergraph.partiteExtremalNumber n t r

/-- At geometric sizes it suffices to have a surplus of edges over labelled copies.
The parameter s allows arbitrarily small losses in the exponent. -/
def H2 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →
    ∀ s : ℕ, 1 ≤ s → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
    let d := r ^ (t - 1)
    let v := 2 ^ (q * (s * d))
    ∃ E : Finset (Finset (Fin v)), (∀ e ∈ E, e.card = t) ∧
    ∃ C : Finset (Fin t × Fin r ↪ Fin v),
      (∀ f : Fin t × Fin r ↪ Fin v,
        (∀ a : Fin t → Fin r, (Finset.univ.image fun i => f (i, a i)) ∈ E) → f ∈ C) ∧
      2 ^ (q * (t * s * d - s - d)) + C.card ≤ E.card

theorem main : H1 → H2 → OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H2 := by
  intro del build t r ht hr h m hm
  obtain ⟨Q, hQ⟩ := build t r ht hr h (2*m) (by omega)
  let d := r ^ (t - 1)
  let A := t * m * d - m - d
  let B := t * (2*m) * d - 2*m - d
  let b := 2 ^ (2*m*d)
  have hd : 0 < d := by unfold d; positivity
  have hb : 1 < b := one_lt_pow₀ (by decide) (by positivity)
  refine ⟨b ^ (Q + 2*A), ?_⟩
  intro n hn
  let q := Nat.log b n
  have hq : Q + 2*A ≤ q := Nat.le_log_of_pow_le hb hn
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
  have hv : 2 ^ (q * (2*m*d)) ≤ n := by
    rw [mul_comm q, pow_mul]
    exact Nat.pow_log_le_self b hn0
  obtain ⟨E, hu, C, hc, he⟩ := hQ q (by omega)
  have hl : 2 ^ (q * B) ≤ Hypergraph.partiteExtremalNumber n t r :=
    le_trans (Nat.le_sub_of_add_le he) (del _ n t r hv (by omega) (by omega) E hu C hc)
  have hmd : m + d ≤ t * m * d := by
    have h₁ := Nat.mul_le_mul_right (m*d) ht
    have h₂ := Nat.mul_le_mul_left m hd
    have h₃ := Nat.mul_le_mul_right d hm
    rw [mul_assoc]
    omega
  have hB : B = 2*A + d := by
    unfold A B
    rw [show t * (2*m) * d = 2 * (t*m*d) by ring]
    omega
  have hex : (q+1) * (2*A) ≤ q * B := by
    rw [hB, Nat.mul_add q, Nat.add_mul, one_mul]
    have := Nat.mul_le_mul_left q hd
    omega
  calc
    n ^ A ≤ (b ^ (q+1)) ^ A :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self hb n).le _
    _ = 2 ^ (((q+1)*(2*A)) * (m*d)) := by
      unfold b
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ 2 ^ ((q*B)*(m*d)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hex)
    _ = (2 ^ (q*B)) ^ (m*d) := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hl _

end OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1
