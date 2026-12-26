import OMAReductions.R_oeis_a306250_R1_H2_R1
import Mathlib

-- Step oeis-a306250.R1.H2.R1.H1: oriented representations 49(12m+9) = (6u+1)^2+(6z+2)^2+(6w-2)^2.
-- Uses Legendre's three-square theorem, only for n = 1 mod 4 (Dirichlet's method, after
-- proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean on main): a prime p = 6k+1 mod 4(4k+1),
-- delta = 8j+3 with delta (4k+1) = 2p+1 and J(-delta | p) = 1.
-- Proof: 12m+9 = x^2+y^2+z^2 with x, y, z not all divisible by 3 (the 9-rotation
-- [[1,2,2],[2,1,-2],[2,-2,1]] removes common factors 3), so all are prime to 3 and exactly one is
-- odd; then 7v or the norm-49 rotation [[3,-2,6],[6,3,-2],[-2,6,3]] (quaternion 2+i+j+k) with
-- suitable signs gives the residues mod 6.

namespace A306250

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ n t s : ℤ) (hδ : 0 < δ) (hn : 0 < n) (hm : δ * m = n + 1)
    (h : t ^ 2 + δ = n * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨u, v, w, h⟩ := red _ s n m 0 1 t (by nlinarith [sq_nonneg t]) (by linarith)
    (by linear_combination hm - m * h) le_rfl 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- A square root of `-δ` modulo the prime `p`, for `δ = 3 mod 8` dividing `2p+1`. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (hδ : δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (hp2 : p % 2 = 1) : ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := jacobiSym.mod_left'
    (Int.ModEq.eq (Int.modEq_iff_dvd.2 (by rw [neg_mul, sub_neg_eq_add, add_comm]; exact_mod_cast hd)))
  rw [jacobiSym.mul_left, jacobiSym.at_neg_two (Nat.odd_iff.2 (by omega)), jacobiSym.one_left,
    ZMod.χ₈'_nat_eq_if_mod_eight] at e1
  have h : J(-(δ : ℤ) | p) = 1 := by
    rw [jacobiSym.neg _ (Nat.odd_iff.2 hp2),
      ← jacobiSym.quadratic_reciprocity_if (a := δ) (by omega) hp2,
      (by simpa [hδ, show δ % 2 ≠ 0 by omega] using e1 : J((p : ℤ) | δ) = 1)]
    rcases Nat.odd_mod_four_iff.1 hp2 with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h]; simp [h]
    · rw [ZMod.χ₄_nat_three_mod_four h]; simp [h, show δ % 4 = 3 by omega]
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- Legendre's theorem for `m = 1 mod 4`. -/
theorem caseO (m : ℕ) (hm : m % 4 = 1) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * (4 * k + 1)) (by omega)
    (Nat.isCoprime_iff_coprime.1 ⟨-8 * k ^ 2 - 6 * k - 3, 3 * k ^ 2 + 2 * k + 1, by push_cast; ring⟩ :
      Nat.Coprime (6 * k + 1) _)
  have h2 := Nat.div_add_mod p (4 * (4 * k + 1))
  rw [hmod, Nat.mod_eq_of_lt (by omega), mul_assoc] at h2
  generalize p / (4 * (4 * k + 1)) = j at h2
  have hδ : (8 * j + 3) * (4 * k + 1) = 2 * p + 1 := by rw [← h2]; ring
  obtain ⟨t, s, hts⟩ := sqrt_of_jac (8 * j + 3) p hp (by omega) ⟨_, hδ.symm⟩ (by omega)
  have hl : (p : ℤ) = 2 * (p / 2) + 1 := by omega
  rcases Int.even_or_odd' s with ⟨s, rfl | rfl⟩
  · exact of_sqrt _ (8 * j + 3 : ℕ) (2 * p) t s (by positivity) (by omega) (by exact_mod_cast hδ)
      (by linear_combination hts)
  · exact of_sqrt _ (8 * j + 3 : ℕ) (2 * p) (t + p) (s + t + p / 2 + 1) (by positivity) (by omega)
      (by exact_mod_cast hδ) (by linear_combination hts + (p : ℤ) * hl)

/-- A representation of `N = 1 mod 4` by three squares not all divisible by 3. -/
theorem prim : ∀ N : ℕ, N % 4 = 1 →
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = N ∧ ¬(3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro h4
  obtain ⟨a, b, c, e⟩ := caseO N h4
  by_cases h : 3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := h
    ring_nf at e
    have hN : (N : ℤ) = 9 * (N / 9 : ℕ) := by omega
    obtain ⟨a, b, c, e, h⟩ := ih (N / 9) (by omega) (by omega)
    rcases (by omega : ¬3 ∣ a - b - c ∨ ¬3 ∣ a + b + c ∨ ¬3 ∣ a + b - c) with k | k | k
    · exact ⟨a + 2 * b + 2 * c, 2 * a + b - 2 * c, 2 * a - 2 * b + c, by rw [hN, ← e]; ring, by omega⟩
    · exact ⟨-a + 2 * b + 2 * c, -2 * a + b - 2 * c, -2 * a - 2 * b + c, by rw [hN, ← e]; ring,
        by omega⟩
    · exact ⟨a - 2 * b + 2 * c, 2 * a - b - 2 * c, 2 * a + 2 * b + c, by rw [hN, ← e]; ring, by omega⟩
  · exact ⟨a, b, c, e, h⟩

/-- Squares modulo 12. -/
theorem sq6 (x : ℤ) : x % 6 = 0 ∧ x ^ 2 % 12 = 0 ∨ x % 6 = 3 ∧ x ^ 2 % 12 = 9 ∨
    (x % 6 = 1 ∨ x % 6 = 5) ∧ x ^ 2 % 12 = 1 ∨ (x % 6 = 2 ∨ x % 6 = 4) ∧ x ^ 2 % 12 = 4 := by
  obtain ⟨q, rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ q, x = 6 * q ∨ x = 6 * q + 1 ∨ x = 6 * q + 2 ∨
    x = 6 * q + 3 ∨ x = 6 * q + 4 ∨ x = 6 * q + 5 := ⟨x / 6, by omega⟩ <;> ring_nf <;> omega

/-- The target shape `(6u+1)^2+(6z+2)^2+(6w-2)^2 = n` with `z w` natural. -/
abbrev Rep (n : ℤ) : Prop :=
  ∃ (u : ℤ) (z w : ℕ), (6 * u + 1) ^ 2 + (6 * (z : ℤ) + 2) ^ 2 + (6 * (w : ℤ) - 2) ^ 2 = n

/-- `X = ±1 mod 6`, and `|Y|, |Z|` are even, one `2 mod 6` and one `4 mod 6`. -/
abbrev G (X Y Z : ℤ) : Prop :=
  X % 6 % 4 = 1 ∧ Y % 2 = 0 ∧ Y.natAbs % 6 + Z.natAbs % 6 = 6

theorem fin (X Y Z n : ℤ) (g : G X Y Z) (h : X ^ 2 + Y ^ 2 + Z ^ 2 = n) : Rep n := by
  wlog hY : Y.natAbs % 6 = 2 generalizing Y Z
  · exact this Z Y (by omega) (by omega) (by omega)
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (6 * u + 1).natAbs = X.natAbs :=
    if h : X % 6 = 1 then ⟨X / 6, by omega⟩ else ⟨-(X / 6) - 1, by omega⟩
  exact ⟨u, Y.natAbs / 6, Z.natAbs / 6 + 1, by
    rw [← h]; congr 1; congr 1; all_goals exact Int.natAbs_eq_iff_sq_eq.1 (by omega)⟩

/-- Orientation: `7v`, or a norm-49 rotation of `v`, has the residues of the target shape. -/
theorem orient (A B C : ℕ) (n : ℤ) (h : (A : ℤ) ^ 2 + B ^ 2 + C ^ 2 = n ∧ (A % 6 = 1 ∨ A % 6 = 5) ∧
    (B % 6 = 2 ∨ B % 6 = 4) ∧ (C % 6 = 2 ∨ C % 6 = 4)) : Rep (49 * n) := by
  obtain ⟨h, a | a, b | b, c | c⟩ := h <;>
  first
  | exact fin (7*A) (7*B) (7*C) _ (by omega) (by rw [← h]; ring)
  | (by_cases s : 3 * B < 6 * A + 2 * C
     exacts [fin (3*A+2*B-6*C) (-2*A-6*B-3*C) (6*A-3*B+2*C) _ (by omega) (by rw [← h]; ring),
       fin (3*A-2*B+6*C) (6*A+3*B-2*C) (-2*A+6*B+3*C) _ (by omega) (by rw [← h]; ring)])
  | (by_cases s : 2 * A + 3 * C < 6 * B
     exact fin (3*A-2*B-6*C) (6*A+3*B+2*C) (-2*A+6*B-3*C) _ (by omega) (by rw [← h]; ring)
     by_cases t : 2 * A + 3 * B < 6 * C
     exacts [fin (3*A-6*B-2*C) (6*A+2*B+3*C) (-2*A-3*B+6*C) _ (by omega) (by rw [← h]; ring),
       fin (3*A+2*B+6*C) (-2*A-6*B+3*C) (6*A-3*B-2*C) _ (by omega) (by rw [← h]; ring)])

end A306250

theorem OMA.solution : OMA.R_oeis_a306250_R1_H2_R1.H1 := by
  intro m
  obtain ⟨x, y, z, e, h⟩ := A306250.prim (12 * m + 9) (by omega)
  have := A306250.sq6 x
  have := A306250.sq6 y
  have := A306250.sq6 z
  push_cast at e
  rcases (by omega : x % 2 = 1 ∨ y % 2 = 1 ∨ z % 2 = 1) with k | k | k
  · exact A306250.orient x.natAbs y.natAbs z.natAbs _
      ⟨by simp only [Int.natAbs_sq]; linear_combination e, by omega⟩
  · exact A306250.orient y.natAbs x.natAbs z.natAbs _
      ⟨by simp only [Int.natAbs_sq]; linear_combination e, by omega⟩
  · exact A306250.orient z.natAbs x.natAbs y.natAbs _
      ⟨by simp only [Int.natAbs_sq]; linear_combination e, by omega⟩
