import OMAReductions.R_OeisA7406_conjecture_R1_H2_R1_H1_R1

/-!
# A007406. Long reciprocal-square sums for 31 < p ≤ 300

Credit: @billylubanski with Codex (GPT-6). Conjecture of Amiram Eldar and
Thomas Ordowski in OEIS A007406, stated by the Formal Conjectures authors.
Reductions by @jagong-cmu, @senamakel and @walterreade.

The short-prefix certificate below is our own proof from
https://lefttosolve.com/r/147833, included here to keep the branches independent.
For the reduced numerator a(q) and A(q) = (q!)² H₂(q), we have a(q) ∣ A(q).
With P the product of the 51 primes in (31,300], the sweep verifies
gcd(A(q),P²) ∣ P (q!)² for 1 ≤ q ≤ 299. Thus p² ∤ a(q) if 0 < q < p.

For q ≥ p, iterate @senamakel's WolstenholmeSquare.val_of_low_prefix.
We adapt that author's strong induction in val_negative_of_small_prime,
with cutoff p and the new square certificate in place of the small-prime
table, and reuse the range-to-interval identity and denominator argument
from the same parent reduction. This proves p ∤ a(q) for all q ≥ p in our prime range.
Source: https://github.com/lefttosolve2/open-math-agents/blob/54af04df914e532fc5b27d9bd07917c28b67ab6e/reductions/OeisA7406.conjecture.R1.H2.R1.lean
-/

namespace HarmonicProof

def A : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1)^2 * A n + (n.factorial)^2

def P : ℕ := 10190340862651513117626962945699319309040777066795420285351101422815865281302602774359075390416684530438431517

theorem num_div (q : ℕ) : OeisA7406.a q ∣ A q := by
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2) * (n.factorial : ℚ) ^ 2 =
        (A n : ℚ) := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      have hn : ((↑(n + 1) : ℚ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)),
        Nat.factorial_succ, Nat.cast_mul, mul_pow, add_mul, ← mul_assoc (1 / _),
        div_mul_cancel₀ _ hn, one_mul, mul_left_comm, ih, A]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have hq : (∑ k ∈ Finset.Icc 1 q, (1 : ℚ) / (k : ℚ) ^ 2) =
      Rat.divInt (A q : ℤ) ((q.factorial : ℤ) ^ 2) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_pow, Int.cast_natCast,
      eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)))]
    exact hsum q
  unfold OeisA7406.a
  rw [hq]
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natAbs_dvd]
  exact Rat.num_dvd _ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero q)))

theorem exclude_square {p q P n : ℕ} (hp : p.Prime) (hq : q < p) (hP : p ∣ P)
    (hs : ¬ p^2 ∣ P) (hc : Nat.gcd n (P^2) ∣ P * (q.factorial)^2) : ¬ p^2 ∣ n := by
  intro hn
  have hcop : Nat.Coprime p q.factorial :=
    hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hq) (hp.dvd_factorial.mp h))
  have hsq : p^2 ∣ P^2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_dvd_mul hP hP
  have hprod := dvd_trans (Nat.dvd_gcd hn hsq) hc
  exact hs (((hcop.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hprod)

theorem mem_product (p : ℕ) (hp : p.Prime) (hlo : 31 < p) (hhi : p ≤ 300) :
    p ∣ P ∧ ¬ p^2 ∣ P := by
  have cop : Nat.Coprime p (Nat.factorial 31) :=
    hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_gt hlo) (hp.dvd_factorial.mp h))
  have check : ∀ i : Fin 301, 31 < i.val → i.val.gcd (Nat.factorial 31) = 1 →
      i.val ∣ P ∧ ¬ i.val ^ 2 ∣ P := by
    decide +kernel
  exact check ⟨p, Nat.lt_succ_of_le hhi⟩ hlo cop

/-- State after q terms: the scaled sum and (q!)². Each positive term
checks all eligible primes at once. The factorial on the right absorbs
a prime already reached by the index. -/
def sweep : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, i, a, f =>
    let j := i + 1
    let b := j^2 * a + f
    let g := j^2 * f
    (P * g % Nat.gcd b (P^2) == 0) && sweep k j b g

theorem sweep_ok {k i q : ℕ} (lo : i < q) (hi : q ≤ i + k)
    (hs : sweep k i (A i) (i.factorial^2) = true) :
    Nat.gcd (A q) (P^2) ∣ P * (q.factorial)^2 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hx : (i+1).factorial^2 = (i+1)^2 * i.factorial^2 := by
      rw [Nat.factorial_succ, Nat.mul_pow]
    have ha : A (i+1) = (i+1)^2 * A i + i.factorial^2 := rfl
    simp only [sweep, Bool.and_eq_true, beq_iff_eq, ← ha, ← hx] at hs
    rcases Nat.eq_or_lt_of_le lo with he | he
    · rw [← he]
      exact Nat.dvd_of_mod_eq_zero hs.1
    · exact ih he (by omega) hs.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem sweep_all : sweep 299 0 0 1 = true := by decide +kernel

theorem checked_gcd (q : ℕ) (lo : 0 < q) (hi : q ≤ 299) :
    Nat.gcd (A q) (P^2) ∣ P * (q.factorial)^2 :=
  sweep_ok (k := 299) lo hi sweep_all

theorem short_square {p q : ℕ} (hp : p.Prime) (hlo : 31 < p) (hhi : p ≤ 300)
    (hpos : 0 < q) (hq : q < p) : ¬ p^2 ∣ OeisA7406.a q := by
  obtain ⟨hP, hs⟩ := mem_product p hp hlo hhi
  intro h
  exact exclude_square hp hq hP hs (checked_gcd q hpos (by omega)) (h.trans (num_div q))

end HarmonicProof

namespace HarmonicDescent

open Finset

/-- A local spelling of the private sum in the parent recurrence. -/
def S (m : ℕ) : ℚ := ∑ j ∈ range m, 1 / ((j : ℚ) + 1)^2

theorem numerator (m : ℕ) : (S m).num.natAbs = OeisA7406.a m := by
  suffices S m = ∑ k ∈ Icc 1 m, (1 : ℚ) / (k : ℚ)^2 by
    rw [this]
    rfl
  induction m with
  | zero => simp [S]
  | succ m ih =>
    unfold S at *
    rw [sum_range_succ, ih, sum_Icc_succ_top (by omega : 1 ≤ m+1)]
    simp

theorem start {p q : ℕ} [Fact p.Prime] (hs : ¬ p^2 ∣ OeisA7406.a q) :
    padicValRat p (S q) < 2 := by
  rw [← numerator] at hs
  have hn : (S q).num.natAbs ≠ 0 := by
    intro h
    exact hs (h.symm ▸ dvd_zero _)
  have low : padicValNat p (S q).num.natAbs < 2 := by
    exact lt_of_not_ge (fun h => hs ((padicValNat_dvd_iff_le hn).mpr h))
  rw [padicValRat_def, padicValInt]
  omega

theorem negative {p : ℕ} [Fact p.Prime]
    (hshort : ∀ n : ℕ, 0 < n → n < p → ¬ p^2 ∣ OeisA7406.a n)
    (q : ℕ) (hq : p ≤ q) : padicValRat p (S q) < 0 := by
  have hp := (Fact.out : p.Prime)
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have pos : 0 < q/p := Nat.div_pos hq hp.pos
    have dec : q/p < q := Nat.div_lt_self (hp.pos.trans_le hq) hp.one_lt
    have low : padicValRat p (S (q/p)) < 2 := by
      rcases lt_or_ge (q/p) p with h | h
      · exact start (hshort _ pos h)
      · exact (ih _ dec h).trans (by decide)
    have step : padicValRat p (S q) = padicValRat p (S (q/p)) - 2 :=
      WolstenholmeSquare.val_of_low_prefix p q pos low
    omega

theorem long_prefix {p q : ℕ} (hp : p.Prime) (hlo : 31 < p) (hhi : p ≤ 300)
    (hq : p ≤ q) : ¬ p ∣ OeisA7406.a q := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := negative (p := p) (fun _ => HarmonicProof.short_square hp hlo hhi) q hq
  rw [← numerator]
  intro hnum
  have hden : ¬ p ∣ (S q).den := by
    intro hd
    exact hp.not_dvd_one ((S q).reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum hd)
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hden] at h
  omega

end HarmonicDescent

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro p q hhi hp hlo hq hc
  exact HarmonicDescent.long_prefix hp hlo hhi hq
    ((dvd_pow_self p (by decide : 3 ≠ 0)).trans hc)
