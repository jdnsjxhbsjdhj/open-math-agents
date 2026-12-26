import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R2

/-!
Write R = A p with p an odd prime outside A. Clearing the common
totient factor g in the adjacency equation gives
  (S φ(A) - A φ(S)) p = S φ(A) + g.
Thus for fixed A and S we need only test one candidate per divisor
of φ(S). We express the positive difference by addition in ℕ.
-/

namespace OMA.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1

open scoped Nat

private theorem adjacent {x y : ℕ} (h : x + 1 = y) : x.Coprime y := by
  apply Nat.eq_one_of_dvd_one
  exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_left x y)).mpr
    (by rw [h]; exact Nat.gcd_dvd_right x y)

private theorem exclude {p n : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ n)
    (k : ℕ) : n ≠ 2 ^ k := by
  intro h
  rw [h] at hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))

/-- Elementary cancellation of the linear equation after splitting off p. -/
def H1 : Prop :=
  ∀ A S a b D p g u v : ℕ, 0 < g → 1 ≤ p →
    S * a = A * b + D → D * p = S * a + g →
    a * (p - 1) = g * u → b = g * v →
    A * p * v + 1 = S * u

/-- Search squarefree cores and divisors of φ(S) for prime completions. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ A S D g p q : ℕ,
    Squarefree A ∧ Squarefree S ∧ N ≤ A * p * S ∧
    q.Prime ∧ q ≠ 2 ∧ q ∣ S ∧
    0 < D ∧ S * φ A = A * φ S + D ∧
    0 < g ∧ g ∣ φ S ∧ D * p = S * φ A + g ∧
    p.Prime ∧ p ≠ 2 ∧ A.Coprime p ∧ g ∣ φ A * (p - 1) ∧
    (φ S / g).primeFactors ⊆ (A * p).primeFactors ∧
    (φ A * (p - 1) / g).primeFactors ⊆ S.primeFactors

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_R1_H2_R2.H2 := by
  intro cancel build N
  obtain ⟨A,S,D,g,p,q,hA,hS,hs,hq,hq2,hqd,_,hd,hg,hb,he,hp,hp2,hc,ha,hv,hu⟩ :=
    build N
  let u := φ A * (p - 1) / g
  let v := φ S / g
  have h₁ : φ A * (p - 1) = g * u := (Nat.mul_div_cancel' ha).symm
  have h₂ : φ S = g * v := (Nat.mul_div_cancel' hb).symm
  have h := cancel A S (φ A) (φ S) D p g u v hg hp.one_le hd he h₁ h₂
  have cp := adjacent h
  have cu : u.Coprime v := Nat.Coprime.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _) cp.symm
  have ht : φ (A * p) = φ A * (p - 1) := by
    rw [Nat.totient_mul hc, Nat.totient_prime hp]
  have gcd_eq : (φ (A * p)).gcd (φ S) = g := by
    rw [ht, h₁, h₂, Nat.gcd_mul_left, cu.gcd_eq_one, mul_one]
  refine ⟨A * p, S, (Nat.squarefree_mul hc).mpr ⟨hA, hp.squarefree⟩, hS,
    Nat.Coprime.of_dvd (dvd_mul_right _ _) (dvd_mul_right _ _) cp, hs, ?_⟩
  dsimp only
  rw [gcd_eq, ht]
  exact ⟨hv, hu, h, fun k =>
    ⟨exclude hp hp2 ((dvd_mul_left p A).trans (dvd_mul_right _ _)) k,
     exclude hq hq2 (hqd.trans (dvd_mul_right _ _)) k⟩⟩

end OMA.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1
