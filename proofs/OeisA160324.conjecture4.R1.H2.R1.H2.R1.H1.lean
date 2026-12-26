import OMAReductions.R_OeisA160324_conjecture4_R1_H2_R1_H2_R1

-- Step OeisA160324.conjecture4.R1.H2.R1.H2.R1.H1:
-- Gauss's theorem that every natural number is a sum of three triangular numbers.

/-!
`8 * n + 3` is a sum of three squares (Legendre's three-square theorem, in the one residue class
needed here). A sum of three squares that is `3` modulo `4` has all three squares odd, and an odd
square `(2 * k + 1) ^ 2` is `8 * (k + 1).choose 2 + 1`. Cancelling gives `n` as a sum of three
numbers `a.choose 2`, which are then listed in increasing order.

The three-square part follows a merged file (Dirichlet's proof, through ternary forms of
determinant one), with its credit lines kept below. Only the class `8 * n + 3` is needed, so the
even class, the descent through powers of `4` and the second odd class are left out, and the odd
case is written directly for `m = 8 * n + 3`, `δ = 8 * j + 1`, `p = 4 * m * j + 4 * n + 1`.
-/

namespace Eureka

-- The declarations from `round_ex` to `caseO` are reused from these files (condensed): `round_ex`,
-- `red` and `of_sqrt` as they are, `sqrt_of_jac` (with the symbol of `jacO`) and `caseO` for the
-- odd case, specialized to `m = 8 * n + 3`.
-- Credit: @northwind-forge (three-square theorem, pull request 210530, oeis-a275678.R2.H1), @kumagi.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a989f96ed78d24f973dcd37547281606b58af29b/reductions/oeis-a273432.R1.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c1dbdf48f30caecdfce78a6b0d78b623c659d192/proofs/oeis-a273432.R1.H1.lean (via LTS Wiki).

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith [Int.ediv_mul_le (2 * f + a) (by omega : 2 * a ≠ 0),
    Int.lt_ediv_add_one_mul_self (2 * f + a) (by omega : 0 < 2 * a)]

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
    ∀ x y z : ℤ, ∃ u v w : ℤ, u^2 + v^2 + w^2 =
      a*x^2 + b*y^2 + c*z^2 + 2*d*y*z + 2*e*x*z + 2*f*x*y := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a :=
        (mul_pos_iff_of_pos_left ha).mp (by nlinarith [sq_nonneg (f + k * a)])
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      intro x y z
      obtain ⟨u, v, w, h⟩ := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          rw [show (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 by ring]; omega)
        y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 :=
          (mul_pos_iff_of_pos_left hA).mp (by nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))])
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        intro x y z
        obtain ⟨u, v, w, h⟩ := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega) x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; ring⟩
      · obtain rfl : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        obtain rfl : b = 1 + f ^ 2 := by nlinarith
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : ∃ t s, t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℕ, (u ^ 2 + v ^ 2 + w ^ 2 : ℤ) = m := by
  obtain ⟨t, s, h⟩ := h
  obtain ⟨u, v, w, h⟩ := red _ s (δ * m - 1) m 0 1 t (by nlinarith [sq_nonneg t]) (by linarith)
    (by linear_combination -m * h) le_rfl 0 0 1
  exact ⟨u.natAbs, v.natAbs, w.natAbs, by simp only [Int.natAbs_sq]; linear_combination h⟩

/-- The symbol `J(-δ | p)` is one for `δ = 1 mod 8`, `p = 1 mod 4` and `δ ∣ 2 p + 1`; at a prime
`p` this gives a square root of `-δ` modulo `p`. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (hδ : δ % 8 = 1) (hd : (δ : ℤ) ∣ 1 - -2 * p)
    (h4 : p % 4 = 1) : ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have hpo : Odd p := Nat.odd_iff.2 (by omega)
  have e1 := jacobiSym.mod_left' (Int.modEq_iff_dvd.2 hd).eq
  rw [jacobiSym.mul_left, jacobiSym.at_neg_two (Nat.odd_iff.2 (by omega)), jacobiSym.one_left,
    χ₈'_nat_eq_if_mod_eight] at e1
  have h : J(-(δ : ℤ) | p) = 1 := by
    rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four h4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four (by omega : δ % 4 = 1) hpo]
    simpa [hδ, show δ % 2 ≠ 0 by omega] using e1
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  exact ⟨t, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this⟩

/-- The odd case for `m = 8 * n + 3`: a prime `p = 4 * m * j + 4 * n + 1` and `δ = 8 * j + 1`,
so that `δ * m = 2 * p + 1`. -/
theorem caseO (n : ℕ) : ∃ u v w : ℕ, (u ^ 2 + v ^ 2 + w ^ 2 : ℤ) = 8 * n + 3 := by
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * (8 * n + 3))
    (a := 4 * n + 1) (by omega) (Nat.isCoprime_iff_coprime.1 ⟨8 * n + 1, -n, by push_cast; ring⟩)
  have h := Nat.div_add_mod p (4 * (8 * n + 3))
  rw [hmod, Nat.mod_eq_of_lt (by omega)] at h
  generalize p / (4 * (8 * n + 3)) = j at h
  subst h
  obtain ⟨t, s, h⟩ := sqrt_of_jac (8 * j + 1) _ hp (by omega) ⟨8 * n + 3, by push_cast; ring⟩
    (by ring_nf; omega)
  push_cast at h
  refine of_sqrt _ (8 * j + 1) (by positivity) (by ring_nf; positivity) ?_
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  exacts [⟨t, k, by linear_combination h⟩, ⟨t + 4 * (8 * n + 3) * j + 4 * n + 1,
    k + t + 2 * (8 * n + 3) * j + 2 * n + 1, by linear_combination h⟩]

/-- An odd square is `8` times a triangular number, plus one. -/
theorem odd_sq (k : ℕ) : (2 * k + 1) ^ 2 = 8 * (k + 1).choose 2 + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right]; linarith

/-- Gauss: every natural number is a sum of three triangular numbers. The squares of the three
square representation of `8 * n + 3` are all odd, since an even square is `0` modulo `4`; the
three indices are then listed in increasing order. -/
theorem gauss (n : ℕ) : ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧
    n = a.choose 2 + b.choose 2 + c.choose 2 := by
  obtain ⟨u, v, w, h⟩ := caseO n
  norm_cast at h
  rcases Nat.even_or_odd' u with ⟨i, rfl | rfl⟩ <;> rcases Nat.even_or_odd' v with ⟨j, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩ <;> simp only [odd_sq, mul_pow] at h <;> try omega
  rcases le_total i j with _ | _ <;> rcases le_total j k with _ | _ <;>
    rcases le_total i k with _ | _ <;>
    first
    | exact ⟨i + 1, j + 1, k + 1, by omega⟩
    | exact ⟨i + 1, k + 1, j + 1, by omega⟩
    | exact ⟨j + 1, i + 1, k + 1, by omega⟩
    | exact ⟨j + 1, k + 1, i + 1, by omega⟩
    | exact ⟨k + 1, i + 1, j + 1, by omega⟩
    | exact ⟨k + 1, j + 1, i + 1, by omega⟩

end Eureka

theorem OMA.solution : OMA.R_OeisA160324_conjecture4_R1_H2_R1_H2_R1.H1 := fun n _ => Eureka.gauss n
