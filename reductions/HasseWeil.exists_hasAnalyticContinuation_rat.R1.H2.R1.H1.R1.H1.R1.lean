import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduces semistable modularity over `ℚ` (Wiles and Taylor-Wiles) to four independent components:
1. `H1`: Existence of a globally minimal semistable integral model `W : WeierstrassCurve ℤ`
   with `W.Δ ≠ 0`, `IsCoprime W.c₄ W.Δ`, and `(W.baseChange ℚ).LFunction = E.LFunction`.
2. `H2`: Multiplicativity and prime-power Euler-factor recurrences of `(W.baseChange ℚ).LFunction`
   at good primes (`¬ (p ∣ W.Δ)`) and multiplicative primes (`p ∣ W.Δ`).
3. `H3`: Wiles modularity in the irreducible mod-3 case (`Ψ₃` has no rational root), producing a
   normalized Hecke-multiplicative weight-2 cusp form on `Γ₀(N)` (`N = ∏_{p | Δ} p`) matching
   `LFunction` at all primes.
4. `H4`: Wiles modularity in the reducible mod-3 case (`Ψ₃` has a rational root, handled via the
   3-5 switch), producing the corresponding weight-2 cusp form on `Γ₀(N)`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1

open IsDedekindDomain NumberField WeierstrassCurve

private lemma prime_dvd_rad_iff {Δ : ℤ} (hΔ : Δ ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ Δ.natAbs.primeFactors, q) ↔ (p : ℤ) ∣ Δ := by
  have hne : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [Int.natCast_dvd]
  constructor
  · intro h
    rw [hp.prime.dvd_finset_prod_iff] at h
    obtain ⟨q, hq, hpq⟩ := h
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp hpq
    subst heq
    exact Nat.dvd_of_mem_primeFactors hq
  · intro h
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hne⟩)

private lemma eq_all_of_prime_and_recurrences {c : ℕ → ℂ} {g : ArithmeticFunction ℤ} {N : ℕ}
    (hc1 : c 1 = 1)
    (hcmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hgmult : g.IsMultiplicative)
    (hcgood : ∀ p : ℕ, p.Prime → ¬ (p ∣ N) →
      ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k))
    (hcbad : ∀ p : ℕ, p.Prime → p ∣ N →
      ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k))
    (hggood : ∀ p : ℕ, p.Prime → ¬ (p ∣ N) →
      ∀ k : ℕ, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - (p : ℤ) * g (p ^ k))
    (hgbad : ∀ p : ℕ, p.Prime → p ∣ N →
      ∀ k : ℕ, g (p ^ (k + 1)) = g p * g (p ^ k))
    (hprime : ∀ p : ℕ, p.Prime → c p = (g p : ℂ)) :
    ∀ n : ℕ, 1 ≤ n → c n = (g n : ℂ) := by
  have hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, c (p ^ k) = (g (p ^ k) : ℂ) := by
    intro p hp k
    induction k using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [hc1, hgmult.1]
      | 1 => simpa using hprime p hp
      | m + 2 =>
        have ih1 := ih (m + 1) (by omega)
        have ih0 := ih m (by omega)
        by_cases hdiv : p ∣ N
        · rw [hcbad p hp hdiv (m + 1), hgbad p hp hdiv (m + 1), Int.cast_mul, hprime p hp, ih1]
        · rw [hcgood p hp hdiv m, hggood p hp hdiv m]
          push_cast
          rw [hprime p hp, ih1, ih0]
  intro n hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp => exact hpow p hp k
  | coprime a b ha hb hcop iha ihb =>
    rw [hcmul a b hcop, hgmult.2 hcop, Int.cast_mul, iha (by omega), ihb (by omega)]

/-- Every locally semistable elliptic curve over `ℚ` admits a globally minimal semistable
integral model `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0`, `IsCoprime W.c₄ W.Δ`, and the same
L-function. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    (∀ (p : HeightOneSpectrum (RingOfIntegers ℚ)) (W : WeierstrassCurve (p.adicCompletion ℚ)),
      (∃ C : VariableChange (p.adicCompletion ℚ), C • E.baseChange (p.adicCompletion ℚ) = W) →
      W.IsMinimal (p.adicCompletionIntegers ℚ) → ¬ W.HasAdditiveReduction (p.adicCompletionIntegers ℚ)) →
    ∃ W : WeierstrassCurve ℤ,
      W.Δ ≠ 0 ∧ IsCoprime W.c₄ W.Δ ∧ (W.baseChange ℚ).LFunction = E.LFunction

/-- For a globally minimal semistable integral model `W : WeierstrassCurve ℤ`, its L-function is
multiplicative and satisfies the good-prime quadratic recurrence away from `W.Δ` and the
multiplicative-reduction geometric recurrence at primes dividing `W.Δ`. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    let g := (W.baseChange ℚ).LFunction
    g.IsMultiplicative ∧
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
      ∀ k : ℕ, g (p ^ (k + 2)) = g p * g (p ^ (k + 1)) - (p : ℤ) * g (p ^ k)) ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ →
      ∀ k : ℕ, g (p ^ (k + 1)) = g p * g (p ^ k))

/-- Wiles modularity (irreducible mod-3 case): every semistable integral model whose 3-division
polynomial `Ψ₃` has no rational root matches at all primes a normalized Hecke-multiplicative
weight-2 cusp form of squarefree level `N = ∏_{p | Δ} p`. -/
def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n
      c 1 = 1 ∧
      (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ N) → ∀ k : ℕ,
        c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
      (∀ p : ℕ, p.Prime → p ∣ N → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k)) ∧
      (∀ p : ℕ, p.Prime → c p = ((W.baseChange ℚ).LFunction p : ℂ))

/-- Wiles modularity (reducible mod-3 / 3-5 switch case): every semistable integral model whose
3-division polynomial `Ψ₃` has a rational root matches at all primes a normalized
Hecke-multiplicative weight-2 cusp form of squarefree level `N = ∏_{p | Δ} p`. -/
def H4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n
      c 1 = 1 ∧
      (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ N) → ∀ k : ℕ,
        c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
      (∀ p : ℕ, p.Prime → p ∣ N → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k)) ∧
      (∀ p : ℕ, p.Prime → c p = ((W.baseChange ℚ).LFunction p : ℂ))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 E hE hsemi
  obtain ⟨W, hΔ, hcop, hL⟩ := h1 E hsemi
  obtain ⟨hmult, hgood, hbad⟩ := h2 W hΔ hcop
  let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  have hN_pos : 0 < N := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hrad : ∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ W.Δ) := fun p hp => prime_dvd_rad_iff hΔ hp
  have hf_ex :
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        let c : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n
        c 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ N) → ∀ k : ℕ,
          c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
        (∀ p : ℕ, p.Prime → p ∣ N → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k)) ∧
        (∀ p : ℕ, p.Prime → c p = ((W.baseChange ℚ).LFunction p : ℂ)) := by
    by_cases hpsi : ∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0
    · exact h4 W hΔ hcop hpsi
    · push_neg at hpsi
      exact h3 W hΔ hcop hpsi
  obtain ⟨f, hf1, hfmul, hfgood, hfbad, hfprime⟩ := hf_ex
  refine ⟨N, hN_pos, f, fun n hn => ?_⟩
  rw [← hL]
  exact eq_all_of_prime_and_recurrences hf1 hfmul hmult hfgood hfbad
    (fun p hp hpN => hgood p hp (mt (hrad p hp).mpr hpN))
    (fun p hp hpN => hbad p hp ((hrad p hp).mp hpN))
    hfprime n hn

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1
