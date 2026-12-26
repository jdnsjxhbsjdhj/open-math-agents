import OMAReductions.R_Erdos1158_erdos_1158_R2

/-!
Restrict construction to q^(jR) vertices, R = r^(t-1). The requested
edge count loses one power of q beyond the critical exponent, leaving
R-1 powers to absorb rounding to the preceding scale.
-/

namespace OMA.R_Erdos1158_erdos_1158_R2_H2_R1

open Filter

/-- Pad a forbidden-copy-free family with isolated vertices. -/
def H1 : Prop :=
  ∀ t r m n : ℕ, 2 ≤ t → 2 ≤ r → m ≤ n →
    ∀ E : Finset (Finset (Fin m)), E.IsUniform t →
      ¬ E.ContainsCompletePartiteHypergraph t r →
      E.card ≤ Hypergraph.partiteExtremalNumber n t r

/-- Construct families at perfect powers with a single monomial edge budget. -/
def H2 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 2 ≤ r → ∀ j : ℕ, 0 < j →
    let d := j * r ^ (t - 1)
    ∀ᶠ q : ℕ in atTop, ∃ E : Finset (Finset (Fin (q ^ d))),
      E.IsUniform t ∧ ¬ E.ContainsCompletePartiteHypergraph t r ∧
      q ^ (t * d - (j + 1)) ≤ E.card

theorem main : H1 → H2 → OMA.R_Erdos1158_erdos_1158_R2.H2 := by
  intro pad build t r ht hr j hj
  let R := r ^ (t - 1)
  let d := j * R
  let a := t * d
  have hR : 2 ≤ R := hr.trans (Nat.le_self_pow (by omega) r)
  have hd : 0 < d := Nat.mul_pos hj (by omega)
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (build t r ht hr j hj)
  filter_upwards [eventually_ge_atTop ((max Q (2 ^ a)) ^ d)] with n hn
  have hex : ∃ k : ℕ, n < (k + 1) ^ d :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow hd.ne' _)⟩
  let q := Nat.find hex
  have hu : n < (q + 1) ^ d := Nat.find_spec hex
  have hl : q ^ d ≤ n := by
    cases h : q with
    | zero => simp [zero_pow hd.ne']
    | succ k =>
      exact le_of_not_gt (Nat.find_min hex (show k < q by omega))
  have hq : max Q (2 ^ a) ≤ q := by
    by_contra! h
    exact (not_lt_of_ge hn) (hu.trans_le (Nat.pow_le_pow_left h d))
  obtain ⟨E, he, hf, hc⟩ := hQ q (le_trans (le_max_left _ _) hq)
  have hb : 2 ^ a ≤ q := (le_max_right _ _).trans hq
  have hp : 0 < q := lt_of_lt_of_le (by positivity) hb
  have he' : q ^ (a - (j + 1)) ≤ Hypergraph.partiteExtremalNumber n t r :=
    hc.trans (pad t r _ n ht hr hl E he hf)
  rw [Nat.mul_assoc t j]
  change n ^ a ≤ Hypergraph.partiteExtremalNumber n t r ^ d * n ^ (j + R)
  calc
    n ^ a ≤ ((2 * q) ^ d) ^ a :=
      Nat.pow_le_pow_left (hu.le.trans (Nat.pow_le_pow_left (by omega) d)) _
    _ = (2 ^ a * q ^ a) ^ d := by rw [← pow_mul, Nat.mul_comm d a, pow_mul, mul_pow]
    _ ≤ (q * q ^ a) ^ d := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hb) _
    _ ≤ (q ^ (a - (j + 1)) * q ^ (j + R)) ^ d := by
      apply Nat.pow_le_pow_left
      rw [← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right hp (by omega)
    _ = (q ^ (a - (j + 1))) ^ d * (q ^ d) ^ (j + R) := by
      rw [mul_pow, ← pow_mul q (j + R), Nat.mul_comm (j + R), pow_mul q d]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left he' _) (Nat.pow_le_pow_left hl _)

end OMA.R_Erdos1158_erdos_1158_R2_H2_R1
