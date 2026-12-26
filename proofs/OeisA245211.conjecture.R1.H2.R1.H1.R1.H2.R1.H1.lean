import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Step OeisA245211.conjecture.R1.H2.R1.H1.R1.H2.R1.H1: squarefree `m` with `ω(m) ≥ 3` (here `ω(m) < 63`), every
prime of `m`, `p` and `q` above `2·2^ω`, `gcd(m, ∏ (2r+1)) = 1`: the equation
`∏ (2r+1) · (2p+1)(2q+1) = K m p q` (`K = 4·2^ω + 1`) has no solution.

Proof. `P = ∏ (2r+1)` is coprime to `m`, so `P ∣ K p q`. Each factor `2r+1` exceeds `K` (as `r > 2·2^ω`), so it is
not a divisor of `K` and must be divisible by `p` or `q`. Of three factors, two are divisible by the same prime
`ℓ ∈ {p, q}`; with `o` the other one, `ℓ² ∣ K ℓ o` gives `ℓ ∣ K`, and `K < 2ℓ`, `K` odd force `K = ℓ`. Then the two
factors are `ℓ x`, `ℓ y` with `x, y ≥ 2` and `x y ∣ o`, which is impossible for the prime `o`. None of the size
or residue hypotheses beyond these is needed.
-/

namespace A245211CoprimeThree

/-- Two numbers above `K`, both divisible by `ℓ`, whose product divides `K ℓ o`. -/
theorem two_same (K l o X Y : ℕ) (hl : l.Prime) (ho : o.Prime) (hlo : l ≠ o) (hK : Odd K)
    (hKl : K < 2 * l) (hX : K < X) (hY : K < Y) (hlX : l ∣ X) (hlY : l ∣ Y)
    (hdvd : X * Y ∣ K * (l * o)) : False := by
  obtain ⟨x, rfl⟩ := hlX
  obtain ⟨y, rfl⟩ := hlY
  have h1 : l * (x * y) ∣ K * o := by
    have e1 : l * x * (l * y) = l * (l * (x * y)) := by ring
    have e2 : K * (l * o) = l * (K * o) := by ring
    rw [e1, e2] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hl.pos hdvd
  have hlK : l ∣ K := by
    have : l ∣ K * o := (Dvd.intro _ rfl).trans h1
    rcases (Nat.Prime.dvd_mul hl).mp this with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl ho).mp h) hlo
  obtain ⟨c, hc⟩ := hlK
  have hl2 := hl.two_le
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · subst hc; rw [mul_zero] at hK; exact absurd hK (by decide)
    · rfl
    · exfalso; rw [hc] at hKl; nlinarith
  subst hc1
  rw [mul_one] at hc
  subst hc
  have h2 : x * y ∣ o := Nat.dvd_of_mul_dvd_mul_left hl.pos h1
  have hx : 1 < x := by
    by_contra h; push_neg at h; interval_cases x <;> omega
  have hy : 1 < y := by
    by_contra h; push_neg at h; interval_cases y <;> omega
  rcases (Nat.dvd_prime ho).mp h2 with h | h
  · have : 1 < x * y := Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl hx⟩
    omega
  · exact Nat.not_prime_mul (by omega) (by omega) (h ▸ ho)

/-- No three numbers above `K` have a product dividing `K p q`, for distinct primes `p, q > K/2` and `K` odd. -/
theorem three_impossible (K p q A₁ A₂ A₃ : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hK : Odd K)
    (hKp : K < 2 * p) (hKq : K < 2 * q) (h₁ : K < A₁) (h₂ : K < A₂) (h₃ : K < A₃)
    (hdvd : A₁ * A₂ * A₃ ∣ K * (p * q)) : False := by
  have hK0 : 0 < K := hK.pos
  have lab : ∀ A : ℕ, K < A → A ∣ K * (p * q) → p ∣ A ∨ q ∣ A := by
    intro A hA hAd
    by_contra hcon
    push_neg at hcon
    have hcp : A.Coprime p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcon.1))
    have hcq : A.Coprime q := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hcon.2))
    have hAK : A ∣ K := (Nat.Coprime.mul_right hcp hcq).dvd_of_dvd_mul_right hAd
    exact absurd (Nat.le_of_dvd hK0 hAK) (by omega)
  have d12 : A₁ * A₂ ∣ K * (p * q) := (Dvd.intro A₃ rfl).trans hdvd
  have d13 : A₁ * A₃ ∣ K * (p * q) := (Dvd.intro A₂ (by ring)).trans hdvd
  have d23 : A₂ * A₃ ∣ K * (p * q) := (Dvd.intro A₁ (by ring)).trans hdvd
  have d1 : A₁ ∣ K * (p * q) := (Dvd.intro A₂ rfl).trans d12
  have d2 : A₂ ∣ K * (p * q) := (Dvd.intro_left A₁ rfl).trans d12
  have d3 : A₃ ∣ K * (p * q) := (Dvd.intro_left A₁ rfl).trans d13
  have swap : ∀ X Y : ℕ, X * Y ∣ K * (p * q) → X * Y ∣ K * (q * p) := by
    intro X Y h; rwa [mul_comm q p]
  rcases lab A₁ h₁ d1 with a | a <;> rcases lab A₂ h₂ d2 with b | b
  · exact two_same K p q A₁ A₂ hp hq hpq hK hKp h₁ h₂ a b d12
  · rcases lab A₃ h₃ d3 with c | c
    · exact two_same K p q A₁ A₃ hp hq hpq hK hKp h₁ h₃ a c d13
    · exact two_same K q p A₂ A₃ hq hp hpq.symm hK hKq h₂ h₃ b c (swap _ _ d23)
  · rcases lab A₃ h₃ d3 with c | c
    · exact two_same K p q A₂ A₃ hp hq hpq hK hKp h₂ h₃ b c d23
    · exact two_same K q p A₁ A₃ hq hp hpq.symm hK hKq h₁ h₃ a c (swap _ _ d13)
  · exact two_same K q p A₁ A₂ hq hp hpq.symm hK hKq h₁ h₂ a b (swap _ _ d12)

/-- The core of both leaves of the reduction R1.H2.R1.H1.R1.H2.R1. -/
theorem no_solution (m p q : ℕ) (h3 : 3 ≤ m.primeFactors.card)
    (hrm : ∀ r ∈ m.primeFactors, 2 * 2 ^ m.primeFactors.card < r)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpgt : 2 * 2 ^ m.primeFactors.card < p) (hqgt : 2 * 2 ^ m.primeFactors.card < q)
    (hcop : m.Coprime (∏ r ∈ m.primeFactors, (2 * r + 1))) :
    (∏ r ∈ m.primeFactors, (2 * r + 1)) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * 2 ^ m.primeFactors.card + 1) * m * p * q := by
  intro heq
  set c := m.primeFactors.card with hcdef
  set K := 4 * 2 ^ c + 1 with hKdef
  set P := ∏ r ∈ m.primeFactors, (2 * r + 1) with hPdef
  have hPd : P ∣ m * (K * (p * q)) := by
    have : P ∣ P * (2 * p + 1) * (2 * q + 1) := ⟨(2 * p + 1) * (2 * q + 1), by ring⟩
    rw [heq] at this
    have e : K * m * p * q = m * (K * (p * q)) := by ring
    rwa [e] at this
  have hPK : P ∣ K * (p * q) := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hPd
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp (show 2 < c by omega)
  have hsub : ({r₁, r₂, r₃} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hprod : (∏ r ∈ ({r₁, r₂, r₃} : Finset ℕ), (2 * r + 1)) = (2 * r₁ + 1) * (2 * r₂ + 1) * (2 * r₃ + 1) := by
    rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]), Finset.prod_singleton]
    ring
  have h3d : (2 * r₁ + 1) * (2 * r₂ + 1) * (2 * r₃ + 1) ∣ K * (p * q) := by
    rw [← hprod]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans hPK
  have hKo : Odd K := ⟨2 * 2 ^ c, by rw [hKdef]; ring⟩
  have b₁ := hrm r₁ hr₁
  have b₂ := hrm r₂ hr₂
  have b₃ := hrm r₃ hr₃
  exact three_impossible K p q _ _ _ hp hq hpq hKo (by omega) (by omega) (by omega) (by omega) (by omega) h3d

end A245211CoprimeThree

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m p q _ h3 hrm hp hq _ _ hpq hpgt hqgt _ hcop _ _ _ _
  exact A245211CoprimeThree.no_solution m p q h3 hrm hp hq hpq hpgt hqgt hcop
