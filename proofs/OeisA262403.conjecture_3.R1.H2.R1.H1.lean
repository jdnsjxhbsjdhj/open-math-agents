import OMAReductions.R_OeisA262403_conjecture_3_R1_H2_R1

-- Credit: @ordinarybob

/-!
# Proof of OeisA262403.conjecture_3.R1.H2.R1.H1

For `m ≤ 300` and `10000 < m ∨ 10000 < n`, we must have `10000 < n`, hence
`Nat.triangular m ≤ Nat.triangular 300 = 45150 < 65537 ≤ Nat.triangular 10001 ≤ Nat.triangular n`.
Because `65537` is prime and `Nat.primeCounting` is monotone,
`Nat.primeCounting (Nat.triangular m) ≤ Nat.primeCounting 65536 < Nat.primeCounting 65537 ≤ Nat.primeCounting (Nat.triangular n)`,
contradicting equality.
-/

private lemma triangular_mono {a b : ℕ} (h : a ≤ b) : Nat.triangular a ≤ Nat.triangular b := by
  unfold Nat.triangular
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private lemma prime_65537 : Nat.Prime 65537 := by
  norm_num

theorem OMA.solution : OMA.R_OeisA262403_conjecture_3_R1_H2_R1.H1 := by
  intro m n hm300 _ _ hgt heq
  have hn : 10001 ≤ n := by omega
  have htm : Nat.triangular m ≤ 65536 := by
    have h1 : Nat.triangular m ≤ Nat.triangular 300 := triangular_mono hm300
    have h2 : Nat.triangular 300 = 45150 := by decide
    omega
  have htn : 65537 ≤ Nat.triangular n := by
    have h1 : Nat.triangular 10001 ≤ Nat.triangular n := triangular_mono hn
    have h2 : Nat.triangular 10001 = 50015001 := by decide
    omega
  have hle1 : Nat.primeCounting (Nat.triangular m) ≤ Nat.primeCounting 65536 :=
    Nat.monotone_primeCounting htm
  have hle2 : Nat.primeCounting 65537 ≤ Nat.primeCounting (Nat.triangular n) :=
    Nat.monotone_primeCounting htn
  have hlt : Nat.primeCounting 65536 < Nat.primeCounting 65537 := by
    change Nat.count Nat.Prime 65537 < Nat.count Nat.Prime (65537 + 1)
    conv_rhs => rw [Nat.count_succ, if_pos prime_65537]
    omega
  have hneq : OeisA262403.primeCountTriangular m ≠ OeisA262403.primeCountTriangular n := by
    unfold OeisA262403.primeCountTriangular
    omega
  exact absurd heq hneq
