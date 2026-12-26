import OMAStatements.S_oeis_a000952
import Mathlib

-- Reduction oeis-a000952.R2
-- Credit: @Ethant35

/-!
Multiplying coprime conference weights using half-size blocks

Call k−1 the weight. We prove the cases of weight one and prime powers,
and use two recursive constructions before splitting into coprime factors.
The first handles square weights from smaller seeds. The second handles
q²(q+2) whenever q is a prime power congruent to three modulo four.
We prove the Mathon construction for any symmetric seed of weight q+2.
The second weight need not be a prime power. We use the induction
hypothesis to supply that seed.

A weight that is the square of another admissible weight is obtained
directly from its square root by the Goethals–Seidel construction.
A skew conference matrix at the smaller order also suffices.
For the remaining weights, remove an entire prime-power factor, preferring
an odd exponent. Both factors are smaller admissible weights. In the
all-even case we can select a factor with prime congruent to three and
exponent congruent to two modulo four.

The two constructions below can use conference matrices for both factors.
They ask only for two integer blocks A, B at half the new order. The top
Gram equation and either a divisibility test or one scalar lower bound
suffice. The proof constructs the missing block, deduces symmetry and
the second Gram equation, and forces all entry sizes from the row norms.

H1 allows a binary rank test. When Bx has every entry congruent to a
common even residue modulo four, require x to be even. For sign matrices
this tests the binary rank of an all-ones row together with the differences
from the first row divided by two. If this test passes, it suffices that
the denominator of the conjugate be a power of two. We prove that the
denominator then cancels and that every required sign is present.
Alternatively the direct divisibility and support test suffices.

For example, the two arithmetic cases include 65 = 5 · 13 in H1 and
1089 = 9 · 121 in H2. Neither construction prescribes circulant blocks or
an automorphism group.

In H2 the sum of the absolute values off the diagonal of adj(B)AB must
reach a lower bound. The top Gram equation gives the matching upper
bound. Equality forces divisibility and the missing signs by a sum of
squares argument. Thus either form of the certificate is usable.
-/

namespace OMA.R_oeis_a000952_R2

open Matrix OMA.S_oeis_a000952

/-- Adjoin a prime power of odd exponent to a coprime admissible weight. -/
def H1 : Prop :=
  ∀ p e r m : ℕ, p.Prime → p % 4 = 1 → Odd e →
    1 < r → r % 4 = 1 → (∃ a b : ℕ, r = a^2 + b^2) →
    p.Coprime r → m + m = p^e*r + 1 →
    (∀ q : ℕ, IsPrimePow q → q%4=3 → p^e*r ≠ q^2*(q+2)) →
    (∃ C : Matrix (Fin (p^e+1)) (Fin (p^e+1)) ℤ, Cᵀ = C ∧ IsConferenceMatrix (p^e+1) C) →
    (∃ E : Matrix (Fin (r+1)) (Fin (r+1)) ℤ, Eᵀ = E ∧ IsConferenceMatrix (r+1) E) →
    ∃ A B : Matrix (Fin m) (Fin m) ℤ,
      Aᵀ = A ∧ (∀ i j, i ≠ j → A i j ≠ 0) ∧ (∀ i j, B i j ≠ 0) ∧
      A*A + B*Bᵀ = ((p^e*r : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) ∧
      B.det ≠ 0 ∧
      (((∀ i j, Odd ((A+1) i j)) ∧ (∀ i j, Odd (B i j)) ∧
        (∀ x : Fin m → ℤ, ∀ c : ℤ,
          (∀ i, 4 ∣ (∑ t, B i t * x t) - 2*c) → ∀ t, Even (x t)) ∧
        (∃ s : ℕ, ∀ i j, B.det ∣ (2:ℤ)^s * (B.adjugate*A*B) i j)) ∨
       ((∀ i j, B.det ∣ (B.adjugate*A*B) i j) ∧
        ∀ i j, i ≠ j → (B.adjugate*A*B) i j ≠ 0))

/-- Combine two coprime square weights when the first is a power of
a prime congruent to three modulo four with exponent two modulo four.
A smaller skew conference matrix already handles the excluded roots.
The final inequality only asks about a sum, with no individual entries
of the missing block prescribed. -/
def H2 : Prop :=
  ∀ p e r m : ℕ, p.Prime → p % 4 = 3 → e % 4 = 2 →
    1 < r → r % 4 = 1 → IsSquare r →
    p.Coprime r → m + m = p^e*r + 1 →
    (∀ q : ℕ, IsPrimePow q → q%4=3 → p^e*r ≠ q^2*(q+2)) →
    (¬ ∃ t : ℕ, p^e*r = t^2 ∧ ∃ K : Matrix (Fin (t+1)) (Fin (t+1)) ℤ,
      Kᵀ = -K ∧ IsConferenceMatrix (t+1) K) →
    (∃ C : Matrix (Fin (p^e+1)) (Fin (p^e+1)) ℤ, Cᵀ = C ∧ IsConferenceMatrix (p^e+1) C) →
    (∃ E : Matrix (Fin (r+1)) (Fin (r+1)) ℤ, Eᵀ = E ∧ IsConferenceMatrix (r+1) E) →
    ∃ A B : Matrix (Fin m) (Fin m) ℤ,
      Aᵀ = A ∧ (∀ i j, i ≠ j → A i j ≠ 0) ∧ (∀ i j, B i j ≠ 0) ∧
      A*A + B*Bᵀ = ((p^e*r : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) ∧
      B.det ≠ 0 ∧
      (m:ℤ) * ((m:ℤ)-1) * |B.det| ≤
        ∑ i, ∑ j, if i=j then 0 else |(B.adjugate * A * B) i j|

/-- A nonzero integer contributes at least one to the squared row norm. -/
lemma int_sq_bound (x : ℤ) (hx : x ≠ 0) : 1 ≤ x*x := by
  rcases lt_or_gt_of_ne hx with h|h
  · have : x ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ x := by omega
    nlinarith

/-- With all off-diagonal positions occupied, the Gram identity leaves no slack. -/
lemma entries_squared {k : ℕ} (C : Matrix (Fin k) (Fin k) ℤ)
    (hs : ∀ i j, i ≠ j → C i j ≠ 0)
    (hg : C * Cᵀ = ((k : ℤ)-1) • 1) : ∀ i j, C i j * C i j = if i=j then 0 else 1 := by
  intro i j
  let f := fun t : Fin k => (1:ℤ) - if t = i then 1 else 0
  have hl : ∀ t ∈ Finset.univ, f t ≤ C i t * C i t := by
    intro t _
    by_cases h : t = i
    · simp [f,h,mul_self_nonneg]
    · simpa [f,h] using int_sq_bound _ (hs i t (Ne.symm h))
  have hv : (∑ t, C i t * C i t) = (k:ℤ) - 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M => M i i) hg
  have he : (∑ t, f t) = ∑ t, C i t * C i t := by
    rw [hv]
    simp [f, Finset.sum_sub_distrib]
  have hx := (Finset.sum_eq_sum_iff_of_le hl).mp he j (Finset.mem_univ j)
  rw [← hx]
  by_cases h : i = j <;> simp [f,h,Ne.symm]

lemma entries_forced {k : ℕ} (C : Matrix (Fin k) (Fin k) ℤ)
    (hs : ∀ i j, i ≠ j → C i j ≠ 0)
    (hg : C * Cᵀ = ((k : ℤ)-1) • 1) : IsConferenceMatrix k C := by
  refine ⟨?_, hg⟩
  intro i j
  have h₁ : C i j * C i j ≤ 1 := by
    rw [entries_squared C hs hg i j]
    split <;> norm_num
  have h₂ : -1 ≤ C i j := by
    by_contra! h
    have : C i j ≤ -2 := by omega
    nlinarith only [this,h₁]
  have h₃ : C i j ≤ 1 := by
    by_contra! h
    have : 2 ≤ C i j := by omega
    nlinarith only [this,h₁]
  omega

lemma cancel_scalar {m : ℕ} {d : ℤ} (hd : d ≠ 0)
    {X Y : Matrix (Fin m) (Fin m) ℤ} (h : d • X = d • Y) : X = Y := by
  ext i j
  apply mul_left_cancel₀ hd
  exact congrArg (fun Z => Z i j) h

lemma cancel_block {m : ℕ} {B X Y : Matrix (Fin m) (Fin m) ℤ}
    (hB : B.det ≠ 0) (h : B * X = B * Y) : X = Y := by
  apply cancel_scalar hB
  have h' := congrArg (fun M => B.adjugate * M) h
  simpa only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] using h'

lemma gram_commute {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) (q : ℤ)
    (h : A*A + B*Bᵀ = q • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    A*(B*Bᵀ) = B*Bᵀ*A := by
  have h' : B*Bᵀ = q • (1 : Matrix (Fin m) (Fin m) ℤ) - A*A := eq_sub_of_add_eq' h
  rw [h']
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]

/-- Compare pairs of columns. The parity detector forces each row of
D+I to have constant parity. Its product with a sign column is odd. -/
lemma parity_pair {m : ℕ} (hm : m%2=1)
    (A B D : Matrix (Fin m) (Fin m) ℤ)
    (ha : ∀ i j, Odd ((A+1) i j)) (hb : ∀ i j, Odd (B i j))
    (hb₂ : ∀ x : Fin m → ℤ, ∀ c : ℤ,
      (∀ i, 4 ∣ (∑ t, B i t * x t) - 2*c) → ∀ t, Even (x t))
    (hAB : A*B=B*D) (hDB : D*Bᵀ=Bᵀ*A) :
    ∀ i j, Odd ((D+1) i j) := by
  have hAB' : B*(D+1)=(A+1)*B := by rw [mul_add,add_mul,Matrix.one_mul,Matrix.mul_one,hAB]
  have hDB' : (D+1)*Bᵀ=Bᵀ*(A+1) := by rw [add_mul,mul_add,Matrix.one_mul,Matrix.mul_one,hDB]
  have pair (j k i : Fin m) : Even ((D+1) i j - (D+1) i k) := by
    choose y hy using fun t => (hb t j).sub_odd (hb t k)
    apply hb₂ (fun t => (D+1) t j - (D+1) t k) (∑ t, y t) _ i
    intro r
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, hAB', Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro t _
    obtain ⟨z,hz⟩ := ha r t
    rw [← mul_sub,hy,hz]
    exact ⟨z*y t,by ring⟩
  intro i j
  by_contra h
  have he (k) : Even ((D+1) i k) := by
    have h₁ := pair j k i
    rw [Int.not_odd_iff] at h
    rw [Int.even_iff] at h₁ ⊢
    omega
  have hL : Even (((D+1)*Bᵀ) i i) := by
    rw [Matrix.mul_apply]
    exact Finset.even_sum _ fun k _ => (he k).mul_right _
  rw [hDB', Matrix.mul_apply] at hL
  have hR : Even ((∑ k, Bᵀ i k * (A+1) k i) - (m:ℤ)) := by
    have hconst : (∑ _ : Fin m, (1:ℤ)) = (m:ℤ) := by simp
    rw [← hconst, ← Finset.sum_sub_distrib]
    apply Finset.even_sum
    intro k _
    exact ((hb k i).mul (ha k i)).sub_odd (by decide)
  rw [Int.even_iff] at hL hR
  omega

/-- If B detects parity from a common even residue modulo four,
a solution of the conjugation equation over the dyadic rationals
already gives an integral solution. -/
lemma lift_dyadic {m : ℕ} (hm : m%2=1)
    (A B : Matrix (Fin m) (Fin m) ℤ)
    (ha : ∀ i j, Odd ((A+1) i j)) (hb : ∀ i j, Odd (B i j))
    (hb₂ : ∀ x : Fin m → ℤ, ∀ c : ℤ,
      (∀ i, 4 ∣ (∑ t, B i t * x t) - 2*c) → ∀ t, Even (x t))
    (s : ℕ) (Y : Matrix (Fin m) (Fin m) ℤ)
    (hy : B*Y = (2:ℤ)^s • (A*B)) :
    ∃ D : Matrix (Fin m) (Fin m) ℤ, A*B = B*D := by
  have he (i j) : Even ((A*B) i j) := by
    have hr : Even (((A+1)*B) i j - (m:ℤ)) := by
      have hconst : (∑ _ : Fin m, (1:ℤ)) = (m:ℤ) := by simp
      rw [Matrix.mul_apply, ← hconst, ← Finset.sum_sub_distrib]
      apply Finset.even_sum
      intro t _
      exact ((ha i t).mul (hb t j)).sub_odd (by decide)
    have h₁ := hb i j
    rw [add_mul,Matrix.one_mul,Matrix.add_apply,Int.even_iff] at hr
    rw [Int.odd_iff] at h₁
    rw [Int.even_iff]
    omega
  induction s generalizing Y with
  | zero => exact ⟨Y,by simpa using hy.symm⟩
  | succ s ih =>
    have hall (i j) : Even (Y i j) := by
      apply hb₂ (fun t => Y t j) 0 _ i
      intro k
      rw [← Matrix.mul_apply,hy,Matrix.smul_apply,smul_eq_mul,mul_zero,sub_zero,pow_succ]
      obtain ⟨z,hz⟩ := he k j
      rw [hz]
      exact ⟨2^s*z,by ring⟩
    choose z hz using hall
    let Z : Matrix (Fin m) (Fin m) ℤ := Matrix.of z
    have hY : Y = (2:ℤ) • Z := by
      ext i j
      change Y i j = 2*z i j
      rw [two_mul]
      exact hz i j
    rw [hY,Matrix.mul_smul,pow_succ',mul_smul] at hy
    exact ih Z (cancel_scalar (by decide : (2:ℤ)≠0) hy)

/-- A parity test on B replaces the support test on the conjugate. -/
lemma dyadic_certificate {m : ℕ} (hm : m%2=1)
    (A B : Matrix (Fin m) (Fin m) ℤ) (q : ℤ)
    (hg : A*A+B*Bᵀ = q • (1 : Matrix (Fin m) (Fin m) ℤ)) (hB : B.det ≠ 0)
    (ha : ∀ i j, Odd ((A+1) i j)) (hb : ∀ i j, Odd (B i j))
    (hb₂ : ∀ x : Fin m → ℤ, ∀ c : ℤ,
      (∀ i, 4 ∣ (∑ t, B i t * x t) - 2*c) → ∀ t, Even (x t))
    (s : ℕ) (hd : ∀ i j, B.det ∣ (2:ℤ)^s * (B.adjugate*A*B) i j) :
    (∀ i j, B.det ∣ (B.adjugate*A*B) i j) ∧
    ∀ i j, i ≠ j → (B.adjugate*A*B) i j ≠ 0 := by
  choose y hy using hd
  let Y : Matrix (Fin m) (Fin m) ℤ := Matrix.of y
  have hY : (2:ℤ)^s • (B.adjugate*A*B) = B.det • Y := by
    ext i j
    exact hy i j
  have he : B*Y = (2:ℤ)^s • (A*B) := by
    apply cancel_scalar hB
    rw [← Matrix.mul_smul,← hY,Matrix.mul_smul,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
      Matrix.smul_mul,smul_comm]
  obtain ⟨D,hAB⟩ := lift_dyadic hm A B ha hb hb₂ s Y he
  have hDB : D*Bᵀ = Bᵀ*A := by
    apply cancel_block hB
    rw [← Matrix.mul_assoc, ← hAB, Matrix.mul_assoc, gram_commute A B _ hg, Matrix.mul_assoc]
  have hpar := parity_pair hm A B D ha hb hb₂ hAB hDB
  have hD : B.adjugate*A*B = B.det • D := by
    rw [Matrix.mul_assoc,hAB,← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [hD]
  refine ⟨fun i j => ⟨D i j,rfl⟩,?_⟩
  intro i j hij
  have hp := hpar i j
  rw [Matrix.add_apply,Matrix.one_apply,if_neg hij,add_zero,Int.odd_iff] at hp
  exact mul_ne_zero hB (show D i j ≠ 0 by omega)

/-- The adjugate numerator satisfies a scaled Gram identity, even before
division by the determinant is justified. -/
lemma scaled_gram {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) (q : ℤ)
    (hA : Aᵀ = A) (hg : A*A+B*Bᵀ = q • (1 : Matrix (Fin m) (Fin m) ℤ)) :
    (B.adjugate*A*B)*(B.adjugate*A*B)ᵀ =
       B.det • (B.det • (q • (1 : Matrix (Fin m) (Fin m) ℤ) - Bᵀ*B)) := by
  have h₁ : Bᵀ * (B.adjugate)ᵀ = B.det • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    rw [← Matrix.transpose_mul,Matrix.adjugate_mul,Matrix.transpose_smul,Matrix.transpose_one]
  have ha : A*A = q • (1 : Matrix (Fin m) (Fin m) ℤ) - B*Bᵀ := eq_sub_of_add_eq hg
  calc
    _ = B.adjugate * (A*(B*Bᵀ)*A) * (B.adjugate)ᵀ := by
      simp only [Matrix.transpose_mul,hA,Matrix.mul_assoc]
    _ = (B.adjugate*B) * (Bᵀ*(A*A)*(B.adjugate)ᵀ) := by
      rw [gram_commute A B q hg]
      simp only [Matrix.mul_assoc]
    _ = B.det • ((q • (1 : Matrix (Fin m) (Fin m) ℤ) - Bᵀ*B) * (Bᵀ*(B.adjugate)ᵀ)) := by
      rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, ha]
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [h₁, Matrix.mul_smul, Matrix.mul_one]

lemma scaled_row {m q : ℕ} (hm : m+m=q+1) (A B : Matrix (Fin m) (Fin m) ℤ)
    (hA : Aᵀ=A) (hb : ∀ i j, B i j ≠ 0)
    (hg : A*A+B*Bᵀ = (q:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) (i : Fin m) :
    (∑ j, (B.adjugate*A*B) i j ^ 2) ≤ ((m:ℤ)-1) * (B.det)^2 := by
  have hcol : (m:ℤ) ≤ ∑ j, B j i * B j i := by
    have h : (∑ _j : Fin m, (1:ℤ)) ≤ ∑ j, B j i * B j i :=
      Finset.sum_le_sum fun j _ => int_sq_bound _ (hb j i)
    simpa using h
  have hr : (∑ j, (B.adjugate*A*B) i j ^ 2) =
      B.det * (B.det * ((q:ℤ) - ∑ j, B j i * B j i)) := by
    have h := congrArg (fun M => M i i) (scaled_gram A B _ hA hg)
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply_eq, mul_one,sq] using h
  rw [hr]
  have hdiff : (q:ℤ) - ∑ j, B j i * B j i ≤ (m:ℤ)-1 := by omega
  linarith only [mul_le_mul_of_nonneg_right hdiff (sq_nonneg B.det)]

/-- At the extremal absolute sum every off-diagonal magnitude is forced.
Sum the squares of their deviations, including the diagonal error. -/
lemma tight_rows {m : ℕ} (X : Matrix (Fin m) (Fin m) ℤ) (d : ℤ)
    (hrow : ∀ i, (∑ j, X i j ^ 2) ≤ ((m:ℤ)-1)*d^2)
    (ht : (m:ℤ)*((m:ℤ)-1)*|d| ≤ ∑ i, ∑ j, if i=j then 0 else |X i j|) :
    ∀ i j, |X i j| = if i=j then 0 else |d| := by
  let f := fun i j : Fin m => if i=j then 0 else |X i j|
  let e := fun i j : Fin m =>
    X i j ^ 2 - 2*|d| * f i j + (d^2 - if i=j then d^2 else 0)
  have he (i j : Fin m) : e i j = (|X i j| - if i=j then 0 else |d|)^2 := by
    by_cases h : i=j
    · simp [e,f,h]
    · simp only [e,f,if_neg h,sub_zero]
      nlinarith only [sq_abs (X i j),sq_abs d]
  have he₀ (i j : Fin m) : 0 ≤ e i j := (he i j).symm ▸ sq_nonneg _
  have hsum (i : Fin m) : (∑ j, e i j) ≤ 2*((m:ℤ)-1)*d^2 - 2*|d| * (∑ j, f i j) := by
    unfold e
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    linarith only [hrow i]
  have htotal : (∑ i, ∑ j, e i j) ≤ 0 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsum i)).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2*|d|)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (m:ℤ)*((m:ℤ)-1)*|d| ≤ ∑ i, ∑ j, f i j at ht
    have ht' := mul_le_mul_of_nonneg_left ht (abs_nonneg d)
    conv_lhs at ht' => rw [mul_left_comm, ← sq, sq_abs]
    linarith only [ht']
  have hrows (i : Fin m) : 0 ≤ ∑ j, e i j :=
    Finset.sum_nonneg fun j _ => he₀ i j
  have hzero := le_antisymm htotal (Finset.sum_nonneg fun i _ => hrows i)
  intro i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hrows i)).mp hzero i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => he₀ i j)).mp hi j (Finset.mem_univ j)
  rw [he] at hj
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)

lemma lattice_of_norm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℤ) {d : ℤ} (hd : d ≠ 0)
    (hrow : ∀ i, (∑ j, X i j ^ 2) ≤ ((m:ℤ)-1)*d^2)
    (ht : (m:ℤ)*((m:ℤ)-1)*|d| ≤ ∑ i, ∑ j, if i=j then 0 else |X i j|) :
    (∀ i j, d ∣ X i j) ∧ ∀ i j, i ≠ j → X i j ≠ 0 := by
  have h := tight_rows X d hrow ht
  constructor
  · intro i j
    by_cases h' : i=j
    · have hz : X i j = 0 := abs_eq_zero.mp ((h i j).trans (if_pos h'))
      rw [hz]
      exact dvd_zero _
    · rcases abs_eq_abs.mp ((h i j).trans (if_neg h')) with he|he <;> simp [he]
  · intro i j hij he
    have ha := (h i j).trans (if_neg hij)
    rw [he,abs_zero] at ha
    exact hd (abs_eq_zero.mp ha.symm)

lemma missing_block {m : ℕ} (A B D : Matrix (Fin m) (Fin m) ℤ) (q : ℤ)
    (h : A*A+B*Bᵀ = q • (1 : Matrix (Fin m) (Fin m) ℤ))
    (hB : B.det ≠ 0) (hd : A*B=B*D) : D*D+Bᵀ*B=q • (1 : Matrix (Fin m) (Fin m) ℤ) := by
  apply cancel_block hB
  calc
    B*(D*D+Bᵀ*B) = (B*D)*D + (B*Bᵀ)*B := by rw [mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = (A*A+B*Bᵀ)*B := by
      rw [add_mul, ← hd, Matrix.mul_assoc A B D, ← hd, Matrix.mul_assoc A A B]
    _ = B*(q • (1 : Matrix (Fin m) (Fin m) ℤ)) := by
      rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- Clear the determinant in the conjugation equation using the adjugate. -/
lemma integral_conjugate {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ}
    (hB : B.det ≠ 0) (hd : ∀ i j, B.det ∣ (B.adjugate * A * B) i j)
    (hs : ∀ i j, i ≠ j → (B.adjugate * A * B) i j ≠ 0) :
    ∃ D : Matrix (Fin m) (Fin m) ℤ, A*B = B*D ∧ ∀ i j, i ≠ j → D i j ≠ 0 := by
  choose d hd' using hd
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.of d
  have he : B.adjugate * A * B = B.det • D := by
    ext i j
    exact hd' i j
  refine ⟨D, ?_, ?_⟩
  · apply cancel_scalar hB
    calc
      B.det • (A*B) = (B * B.adjugate) * (A*B) := by
        rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
      _ = B * (B.adjugate*A*B) := by rw [Matrix.mul_assoc, Matrix.mul_assoc B.adjugate]
      _ = B.det • (B*D) := by rw [he, Matrix.mul_smul]
  · intro i j hij hz
    apply hs i j hij
    simp only [he, Matrix.smul_apply, hz, smul_zero]

/-- Assemble the symmetric matrix with block rows (A,B) and (Bᵀ,−D). -/
lemma complete {m q : ℕ} (hsize : m + m = q + 1)
    (A B : Matrix (Fin m) (Fin m) ℤ)
    (hsym : Aᵀ = A) (ha : ∀ i j, i ≠ j → A i j ≠ 0) (hb : ∀ i j, B i j ≠ 0)
    (hg : A*A+B*Bᵀ = (q:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (hB : B.det ≠ 0) (hd : ∀ i j, B.det ∣ (B.adjugate * A * B) i j)
    (hs : ∀ i j, i ≠ j → (B.adjugate * A * B) i j ≠ 0) :
    ∃ C : Matrix (Fin (q+1)) (Fin (q+1)) ℤ, Cᵀ=C ∧ (∀ i j, i ≠ j → C i j ≠ 0) ∧ IsConferenceMatrix (q+1) C := by
  obtain ⟨D,hAB,hD⟩ := integral_conjugate hB hd hs
  have hDB : D*Bᵀ = Bᵀ*A := by
    apply cancel_block hB
    rw [← Matrix.mul_assoc, ← hAB, Matrix.mul_assoc, gram_commute A B _ hg, Matrix.mul_assoc]
  have hDs : Dᵀ = D := by
    apply cancel_block hB
    rw [← hAB]
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hsym] using
      congrArg Matrix.transpose hDB
  have hbottom := missing_block A B D _ hg hB hAB
  let M := Matrix.fromBlocks A B Bᵀ (-D)
  have hMs : Mᵀ = M := by
    simp only [M, Matrix.fromBlocks_transpose, Matrix.transpose_transpose, Matrix.transpose_neg,
      hsym, hDs]
  have hMg : M*M = (q:ℤ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) := by
    have h₁ : Bᵀ*B + D*D = (q:ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) :=
      (add_comm _ _).trans hbottom
    unfold M
    rw [Matrix.fromBlocks_multiply, hg, neg_mul_neg, h₁, mul_neg, neg_mul, hAB, hDB,
      add_neg_cancel, add_neg_cancel]
    simpa only [Matrix.fromBlocks_one, smul_zero] using
      (Matrix.fromBlocks_smul (q:ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) 0 0
        (1 : Matrix (Fin m) (Fin m) ℤ)).symm
  have hM : ∀ i j, i ≠ j → M i j ≠ 0 := by
    rintro (i|i) (j|j) hij
    · exact ha i j (fun h => hij (congrArg Sum.inl h))
    · exact hb i j
    · exact hb j i
    · exact neg_ne_zero.mpr (hD i j (fun h => hij (congrArg Sum.inr h)))
  let e : Fin (q+1) ≃ (Fin m ⊕ Fin m) := Fintype.equivOfCardEq (by simp [hsize])
  have hCs : (M.submatrix e e)ᵀ = M.submatrix e e := by rw [Matrix.transpose_submatrix,hMs]
  have hnz : ∀ i j, i ≠ j → M.submatrix e e i j ≠ 0 :=
    fun i j h => hM _ _ (e.injective.ne h)
  refine ⟨M.submatrix e e,hCs,hnz,entries_forced _ hnz ?_⟩
  rw [hCs, Matrix.submatrix_mul_equiv M M e e e, hMg]
  have hsm : ((q:ℤ) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ)).submatrix e e =
      (q:ℤ) • (1 : Matrix (Fin (q+1)) (Fin (q+1)) ℤ) := by
    change (q:ℤ) • ((1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ).submatrix e e) = _
    rw [Matrix.submatrix_one_equiv]
  simpa using hsm

/- The Goethals–Seidel square construction. If P is the normalized core,
the new core is P ⊗ P + I ⊗ J − J ⊗ I, where every entry of J is one.
The proof below works directly with the row sums and inner products. -/

lemma split_pairs {r : ℕ} (f g : Fin r → ℤ) :
    (∑ z : Fin r × Fin r, f z.1 * g z.2) = (∑ i, f i) * ∑ j, g j := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma square_core {r : ℕ} (P : Fin r → Fin r → ℤ)
    (hs : ∀ i j k l, P k i * P l j = P i k * P j l)
    (hd : ∀ i, P i i = 0)
    (hn : ∀ i j, i ≠ j → P i j ≠ 0)
    (hz : ∀ i, ∑ j, P i j = 0)
    (hg : ∀ i j, ∑ t, P i t * P j t = (r:ℤ) * (if i=j then 1 else 0) - 1) :
    ∃ S : Fin r × Fin r → Fin r × Fin r → ℤ,
      (∀ i j, S j i = S i j) ∧ (∀ i, S i i = 0) ∧
      (∀ i j, i ≠ j → S i j ≠ 0) ∧ (∀ i, ∑ j, S i j = 0) ∧
      ∀ i j, ∑ t, S i t * S j t = (r:ℤ)^2 * (if i=j then 1 else 0) - 1 := by
  let d := fun i j : Fin r => if i=j then (1:ℤ) else 0
  let S := fun x y : Fin r × Fin r =>
    P x.1 y.1 * P x.2 y.2 + d x.1 y.1 - d x.2 y.2
  have hds (i : Fin r) : (∑ x, d i x) = 1 := by simp [d]
  have hdd (i k : Fin r) : (∑ x, d i x * d k x) = d i k := by
    simp [d]
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩
    change P k i * P l j + d k i - d l j = P i k * P j l + d i k - d j l
    rw [hs i j k l]
    simp [d, eq_comm]
  · rintro ⟨i,j⟩
    simp [S, d, hd]
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    by_cases hik : i = k
    · subst k
      have hjl : j ≠ l := by intro hh; apply h; rw [hh]
      simp [S, d, hd, hjl]
    by_cases hjl : j = l
    · subst l; simp [S, d, hd, hik]
    simpa only [S, d, if_neg hik, if_neg hjl, add_zero, sub_zero] using
      mul_ne_zero (hn i k hik) (hn j l hjl)
  · rintro ⟨i,j⟩
    change (∑ t : Fin r × Fin r, (P i t.1 * P j t.2 + d i t.1 - d j t.2)) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,split_pairs (P i) (P j),hz,hz]
    have hl := split_pairs (d i) (fun _ => 1)
    have hr := split_pairs (fun _ => 1) (d j)
    simp only [mul_one,one_mul,hds] at hl hr
    rw [hl,hr]
    ring
  · rintro ⟨i,j⟩ ⟨k,l⟩
    have H (f g u v : Fin r → ℤ) :
        (∑ t : Fin r × Fin r, (f t.1*g t.2)*(u t.1*v t.2)) =
          (∑ x, f x*u x)*(∑ y, g y*v y) := by
      rw [← split_pairs (fun x => f x*u x) (fun x => g x*v x)]
      exact Finset.sum_congr rfl fun t _ => by ring
    let o := fun _ : Fin r => (1:ℤ)
    have hform (a b : Fin r) (t : Fin r × Fin r) :
        S (a,b) t = P a t.1 * P b t.2 + d a t.1*o t.2 - o t.1*d b t.2 := by
      simp [S,o]
    simp only [hform, sub_mul, add_mul, mul_sub, mul_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    rw [H (P i) (P j) (P k) (P l), H (P i) (P j) (d k) o,
      H (P i) (P j) o (d l), H (d i) o (P k) (P l), H (d i) o (d k) o,
      H (d i) o o (d l), H o (d j) (P k) (P l), H o (d j) (d k) o,
      H o (d j) o (d l)]
    simp only [o, one_mul, mul_one, hg, hz, hdd, hds, zero_mul, mul_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hik : i=k <;> by_cases hjl : j=l <;> simp [d,hik,hjl]
    ring

lemma normalize_core {r : ℕ} (C : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
    (hs : Cᵀ = C ∨ Cᵀ = -C) (hn : ∀ i j, i ≠ j → C i j ≠ 0) (hc : IsConferenceMatrix (r+1) C) :
    ∃ P : Fin r → Fin r → ℤ,
      (∀ i j k l, P k i * P l j = P i k * P j l) ∧ (∀ i, P i i = 0) ∧
      (∀ i j, i ≠ j → P i j ≠ 0) ∧ (∀ i, ∑ j, P i j = 0) ∧
      (∀ i j, ∑ t, P i t * P j t = (r:ℤ) * (if i=j then 1 else 0) - 1) ∧
      (∀ i j, P i j * P i j = if i=j then 0 else 1) ∧
      (Cᵀ = C → ∀ i j, P j i = P i j) := by
  let v := fun i : Fin r => C i.succ 0
  let P := fun i j : Fin r => v i * (C i.succ j.succ * v j)
  have hsigned : ∃ ε : ℤ, ε*ε=1 ∧ ∀ i j, C j i = ε*C i j := by
    rcases hs with h|h
    · refine ⟨1,by decide,fun i j => ?_⟩
      rw [one_mul]
      exact congrArg (fun M => M i j) h
    · refine ⟨-1,by decide,fun i j => ?_⟩
      rw [neg_one_mul]
      exact congrArg (fun M => M i j) h
  obtain ⟨ε,hε,hsym⟩ := hsigned
  have hv (i : Fin r) : v i * v i = 1 := by
    exact (entries_squared _ hn hc.2 i.succ 0).trans (if_neg (Fin.succ_ne_zero i))
  have hd (i : Fin (r+1)) : C i i = 0 := by
    have h := entries_squared _ hn hc.2 i i
    simpa using h
  have hrow (i j : Fin (r+1)) :
      C i 0*C j 0 + (∑ t : Fin r, C i t.succ * C j t.succ) =
        (r:ℤ) * (if i=j then 1 else 0) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using
      congrArg (fun M => M i j) hc.2
  refine ⟨P,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k l
    unfold P
    rw [hsym i.succ k.succ, hsym j.succ l.succ]
    calc
      _ = (ε*ε) * ((v i * (C i.succ k.succ * v k)) *
        (v j * (C j.succ l.succ * v l))) := by ring
      _ = _ := by rw [hε,one_mul]
  · intro i
    simp [P,hd]
  · intro i j hij
    exact mul_ne_zero (hn _ _ (Fin.succ_ne_zero _)) (mul_ne_zero
      (hn _ _ (fun h => hij (Fin.succ_injective _ h))) (hn _ _ (Fin.succ_ne_zero _)))
  · intro i
    have h := hrow i.succ 0
    rw [hd 0, mul_zero, zero_add, if_neg (Fin.succ_ne_zero i), mul_zero] at h
    unfold P
    rw [← Finset.mul_sum]
    have hc₀ (t : Fin r) : C i.succ t.succ * v t =
        ε * (C i.succ t.succ * C 0 t.succ) := by
      rw [show v t = ε * C 0 t.succ from hsym 0 t.succ]
      ring
    simp_rw [hc₀]
    rw [← Finset.mul_sum,h,mul_zero,mul_zero]
  · intro i j
    have h := hrow i.succ j.succ
    change v i * v j + _ = _ at h
    have he (t : Fin r) : P i t * P j t =
        v i * v j * (C i.succ t.succ * C j.succ t.succ) := by
      unfold P
      calc
        _ = v i * v j * (C i.succ t.succ * C j.succ t.succ) * (v t * v t) := by ring
        _ = _ := by rw [hv,mul_one]
    simp_rw [he]
    rw [← Finset.mul_sum, eq_sub_of_add_eq' h]
    by_cases h' : i=j
    · subst j
      simp [hv]
    · have hne : i.succ ≠ j.succ := fun h => h' (Fin.succ_injective _ h)
      rw [if_neg hne,if_neg h',mul_zero]
      calc
        _ = -(v i*v i)*(v j*v j) := by ring
        _ = _ := by simp [hv]

  · intro i j
    unfold P
    rw [mul_mul_mul_comm, hv, one_mul, mul_mul_mul_comm, hv, mul_one,
      entries_squared C hn hc.2]
    simp
  · intro h i j
    have he : C j.succ i.succ = C i.succ j.succ := congrArg (fun M => M i.succ j.succ) h
    unfold P
    rw [he]
    ring

lemma border_core {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (P : ι → ι → ℤ)
    (hs : ∀ i j, P j i = P i j)
    (hn : ∀ i j, i ≠ j → P i j ≠ 0)
    (hz : ∀ i, ∑ j, P i j = 0)
    (hg : ∀ i j, ∑ t, P i t * P j t = (n:ℤ) * (if i=j then 1 else 0) - 1) :
    ∃ C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      Cᵀ = C ∧ (∀ i j, i ≠ j → C i j ≠ 0) ∧ IsConferenceMatrix (n+1) C := by
  let M : Matrix (Option ι) (Option ι) ℤ :=
    fun i j => match i,j with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some x, some y => P x y
  have hM : Mᵀ = M := by
    ext i j
    rw [Matrix.transpose_apply]
    rcases i with _|i <;> rcases j with _|j
    · rfl
    · rfl
    · rfl
    · exact hs i j
  have h₀ : ∀ i j, i ≠ j → M i j ≠ 0 := by
    rintro (_|i) (_|j) hij
    · exact False.elim (hij rfl)
    · exact one_ne_zero
    · exact one_ne_zero
    · exact hn i j (fun he => hij (congrArg some he))
  have hgram : M * Mᵀ = (n:ℤ) • 1 := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_option]
    simp only [Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    rcases i with _|x <;> rcases j with _|y
    · simp [M,hcard]
    · simp [M,hz]
    · simp [M,hz]
    · change 1 * 1 + (∑ z, P x z*P y z) = _
      rw [hg]
      simp
  let e : Fin (n+1) ≃ Option ι := Fintype.equivOfCardEq (by simp [hcard])
  have hnz : ∀ i j, i ≠ j → (M.submatrix e e) i j ≠ 0 :=
    fun i j hij => h₀ _ _ (e.injective.ne hij)
  refine ⟨M.submatrix e e,by rw [Matrix.transpose_submatrix,hM],hnz,entries_forced _ hnz ?_⟩
  rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,hgram]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    e.apply_eq_iff_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

lemma weight_square {r : ℕ} (C : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
    (hs : Cᵀ = C ∨ Cᵀ = -C) (hn : ∀ i j, i ≠ j → C i j ≠ 0) (hc : IsConferenceMatrix (r+1) C) :
    ∃ E : Matrix (Fin (r^2+1)) (Fin (r^2+1)) ℤ,
      Eᵀ = E ∧ (∀ i j, i ≠ j → E i j ≠ 0) ∧ IsConferenceMatrix (r^2+1) E := by
  obtain ⟨P,h₁,h₂,h₃,h₄,h₅,_,_⟩ := normalize_core C hs hn hc
  obtain ⟨S,h₁,_,h₃,h₄,h₅⟩ := square_core P h₁ h₂ h₃ h₄ h₅
  exact border_core (n:=r^2) (by simp [sq]) S h₁ h₃ h₄ (by simpa using h₅)

/-- The skew equation supplies the zero diagonal. Every other position is occupied. -/
lemma skew_support {k : ℕ} (C : Matrix (Fin k) (Fin k) ℤ)
    (hs : Cᵀ = -C) (hc : IsConferenceMatrix k C) : ∀ i j, i ≠ j → C i j ≠ 0 := by
  intro i j hij
  have hdiag : C i i = 0 := by
    have h : C i i = -C i i := congrArg (fun M => M i i) hs
    omega
  let f := fun t : Fin k => (1:ℤ) - if t=i then 1 else 0
  have hl : ∀ t ∈ Finset.univ, C i t * C i t ≤ f t := by
    intro t _
    by_cases h : t = i
    · simp [f,h,hdiag]
    · rcases hc.1 i t with hv|hv|hv <;> simp [f,h,hv]
  have hv : (∑ t, C i t * C i t) = (k:ℤ) - 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M => M i i) hc.2
  have he : (∑ t, C i t * C i t) = ∑ t, f t := by
    rw [hv]
    simp [f, Finset.sum_sub_distrib]
  have hx := (Finset.sum_eq_sum_iff_of_le hl).mp he j (Finset.mem_univ j)
  intro hz
  simp [f,hz,Ne.symm hij] at hx

/- Prime-power seeds. The character sum is from the merged H1 proof. -/
-- Credit: @Greenwoodyy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/oeis-a000952.R1.H2.R1.H1.lean#L7-L37 (via LTS Wiki)
open Finset in
theorem OMA_a000952_key_sum (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (d : F) (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + d) = -1 := by
  classical
  have hpt : ∀ x : F, quadraticChar F x * quadraticChar F (x + d)
      = quadraticChar F (1 + d * x⁻¹) - (if x = 0 then 1 else 0) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · rw [if_neg hx, sub_zero, ← map_mul]
      have : x * (x + d) = x ^ 2 * (1 + d * x⁻¹) := by
        field_simp
      rw [this, map_mul, quadraticChar_sq_one' hx, one_mul]
  let e : F ≃ F :=
    { toFun := fun x => 1 + d * x⁻¹
      invFun := fun y => (d⁻¹ * (y - 1))⁻¹
      left_inv := fun x => by
        simp only
        rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, inv_inv]
      right_inv := fun y => by
        simp only
        rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel] }
  have hsum : ∑ x : F, quadraticChar F (1 + d * x⁻¹) = 0 := by
    have := Equiv.sum_comp e (fun y => quadraticChar F y)
    rw [show (∑ x : F, quadraticChar F (1 + d * x⁻¹)) = ∑ x : F, quadraticChar F (e x) from rfl,
      this]
    exact quadraticChar_sum_zero hF
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, hsum,
    Finset.sum_ite_eq' Finset.univ (0 : F) (fun _ => (1 : ℤ))]
  simp

-- Paley over an odd finite field, with a symmetry proof added.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/oeis-a000952.R1.H2.R1.lean#L54-L138 (via LTS Wiki)
theorem paley_conference (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (k : ℕ) (hk : k = Fintype.card F + 1) (h4 : k % 4 = 2) :
    ∃ A : Matrix (Fin k) (Fin k) ℤ, A.transpose = A ∧ (∀ i j, i ≠ j → A i j ≠ 0) ∧ IsConferenceMatrix k A := by
  classical
  have hsum0 : ∑ x : F, quadraticChar F x = 0 := quadraticChar_sum_zero hF
  have hsq : ∀ x : F, x ≠ 0 → quadraticChar F x * quadraticChar F x = 1 := fun x hx => by
    rw [← sq]; exact quadraticChar_sq_one hx
  have hval : ∀ x : F,
      quadraticChar F x = -1 ∨ quadraticChar F x = 0 ∨ quadraticChar F x = 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; right; left; exact quadraticChar_zero
    · rcases quadraticChar_dichotomy hx with h | h
      · right; right; exact h
      · left; exact h
  let M : Matrix (Option F) (Option F) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => quadraticChar F (x - y)
  let e : Fin k ≃ Option F :=
    (finCongr hk).trans ((finSuccEquiv (Fintype.card F)).trans
      (Equiv.optionCongr (Fintype.equivFin F).symm))
  have hrow : ∀ y : F, ∑ x : F, quadraticChar F (y - x) = 0 := by
    intro y
    rw [← hsum0]
    exact Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun _ => rfl)
  have hMM : M * M.transpose =
      (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rcases i with _ | x <;> rcases j with _ | y
    · show (0 : ℤ) * 0 + ∑ x : F, (1 : ℤ) * 1 = _
      simp
    · show (0 : ℤ) * 1 + ∑ x : F, (1 : ℤ) * quadraticChar F (y - x) = _
      rw [Matrix.one_apply_ne (by simp), mul_zero, zero_mul, zero_add]
      simp only [one_mul]
      exact hrow y
    · show (1 : ℤ) * 0 + ∑ z : F, quadraticChar F (x - z) * 1 = _
      rw [Matrix.one_apply_ne (by simp), mul_zero, mul_zero, zero_add]
      simp only [mul_one]
      exact hrow x
    · show (1 : ℤ) * 1 + ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) = _
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.one_apply_eq, mul_one]
        have hshift : ∑ z : F, quadraticChar F (x - z) * quadraticChar F (x - z) =
            ∑ u : F, quadraticChar F u * quadraticChar F u :=
          Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
        rw [hshift, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
        have hones : ∑ u ∈ (Finset.univ : Finset F).erase 0,
            quadraticChar F u * quadraticChar F u =
              (((Finset.univ : Finset F).erase 0).card : ℤ) := by
          rw [Finset.sum_congr rfl fun u hu => hsq u (Finset.mem_erase.mp hu).1]
          simp
        rw [hones, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          quadraticChar_zero, zero_mul, zero_add]
        have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
        push_cast [hpos]
        ring
      · rw [Matrix.one_apply_ne (by simpa using hxy), mul_zero]
        have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        have hshift : ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) =
            ∑ u : F, quadraticChar F u * quadraticChar F (u + (y - x)) := by
          refine Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun z => ?_)
          simp only [Equiv.subLeft_apply]
          congr 2
          ring
        rw [hshift, OMA_a000952_key_sum F hF (y - x) hd]
        ring
  have hneg : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_mod_four,
      show Fintype.card F % 4 = 1 by omega]
    decide
  refine ⟨M.submatrix e e, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    rcases e i with _ | x <;> rcases e j with _ | y
    · rfl
    · rfl
    · rfl
    · change quadraticChar F (y - x) = quadraticChar F (x - y)
      rw [show y - x = (-1 : F) * (x - y) by ring, map_mul, hneg, one_mul]
  · intro i j hij
    have hne := e.injective.ne hij
    change M (e i) (e j) ≠ 0
    generalize e i = u at hne ⊢
    generalize e j = v at hne ⊢
    rcases u with _|x <;> rcases v with _|y
    · exact False.elim (hne rfl)
    · exact one_ne_zero
    · exact one_ne_zero
    · have hxy : x ≠ y := fun h => hne (congrArg some h)
      change quadraticChar F (x-y) ≠ 0
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hxy) with h|h <;> rw [h] <;> decide
  · intro i j
    simp only [Matrix.submatrix_apply]
    rcases e i with _ | x <;> rcases e j with _ | y
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · exact hval (x - y)
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hMM]
    have hk1 : ((k : ℤ) - 1) = (Fintype.card F : ℤ) := by subst hk; push_cast; ring
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.apply_eq_iff_eq,
      smul_eq_mul, hk1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/oeis-a000952.R1.H2.R1.lean#L141-L147 (via LTS Wiki)
theorem conference_two : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.transpose = A ∧ (∀ i j, i ≠ j → A i j ≠ 0) ∧ IsConferenceMatrix 2 A := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/reductions/oeis-a000952.R1.H2.R1.lean#L150-L166 (via LTS Wiki)
theorem conference_prime_pow (k p e : ℕ) (hk : k % 4 = 2) (hp : p.Prime)
    (he : 0 < e) (hpe : k - 1 = p ^ e) :
    ∃ A : Matrix (Fin k) (Fin k) ℤ, A.transpose = A ∧ (∀ i j, i ≠ j → A i j ≠ 0) ∧ IsConferenceMatrix k A := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ k - 1 := by
      rw [hpe]
      exact dvd_pow_self 2 (by omega)
    omega
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p e (by omega)
  have hchar : ringChar (GaloisField p e) = p := ringChar.eq (GaloisField p e) p
  exact paley_conference (GaloisField p e) (by rw [hchar]; exact hp2) k (by omega) hk

lemma alternating_sum (n : ℕ) (h : Even n) : (∑ i : Fin n, (-1:ℤ) ^ i.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1:ℤ)^i)]
  have h₀ := geom_sum_mul (-1:ℤ) n
  rw [h.neg_one_pow] at h₀
  omega

/-- At each vertex label all other vertices by the directions of the plane.
Alternating the signs in the ordered list of neighbors reverses the sign
across each edge. No field on the set of vertices is needed. -/
lemma route_directions {q : ℕ} (hq : q%4=3) (F : Type) [Fintype F] (hF : Fintype.card F=q) :
    ∃ (L : Fin (q+2) → Fin (q+2) → Option F) (s : Fin (q+2) → Option F → ℤ),
      (∀ i j k, i ≠ j → i ≠ k → L i j = L i k → j = k) ∧
      (∀ i (f : Option F → ℤ), (∑ j, if i=j then 0 else f (L i j)) = ∑ d, f d) ∧
      (∀ i d, s i d = 1 ∨ s i d = -1) ∧ (∀ i, ∑ d, s i d = 0) ∧
      ∀ i j, i ≠ j → s i (L i j) = -s j (L j i) := by
  classical
  let E : Fin (q+1) ≃ Option F := Fintype.equivOfCardEq (by simp [hF])
  let L := fun i j : Fin (q+2) =>
    if h : j ≠ i then E (Classical.choose (Fin.exists_succAbove_eq h)) else none
  let s := fun (i : Fin (q+2)) (d : Option F) => (-1:ℤ)^(i.val+(E.symm d).val)
  have lab (i : Fin (q+2)) (x : Fin (q+1)) : L i (i.succAbove x) = E x := by
    dsimp only [L]
    rw [dif_pos (Fin.succAbove_ne i x)]
    exact congrArg E (Fin.succAbove_right_injective
      (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i x))))
  refine ⟨L,s,?_,?_,?_,?_,?_⟩
  · intro i j k hij hik he
    obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
    rw [lab,lab] at he
    exact congrArg i.succAbove (E.injective he)
  · intro i f
    rw [Fin.sum_univ_succAbove _ i]
    simp only [ite_true,zero_add,lab]
    exact Fintype.sum_equiv E _ _ (fun x => if_neg (Ne.symm (Fin.succAbove_ne i x)))
  · intro i d
    unfold s
    rcases Nat.even_or_odd (i.val+(E.symm d).val) with h|h
    · exact .inl h.neg_one_pow
    · exact .inr h.neg_one_pow
  · intro i
    rw [← Equiv.sum_comp E (s i)]
    simp only [s,E.symm_apply_apply,pow_add,← Finset.mul_sum]
    rw [alternating_sum (q+1) (Nat.even_iff.mpr (by omega)), mul_zero]
  · intro i j hij
    obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq hij
    have he₁ : L i j = E x := by rw [← hx,lab]
    have he₂ : L j i = E y := by rw [← hy,lab]
    have hd : i.val+x.val+1=j.val+y.val ∨ j.val+y.val+1=i.val+x.val := by
      have cx : x.castSucc.val = x.val := rfl
      have cy : y.castSucc.val = y.val := rfl
      have sx : x.succ.val = x.val+1 := rfl
      have sy : y.succ.val = y.val+1 := rfl
      rcases lt_or_ge x.castSucc i with h|h
      · rw [Fin.succAbove_of_castSucc_lt i x h] at hx
        rcases lt_or_ge y.castSucc j with h'|h'
        · rw [Fin.succAbove_of_castSucc_lt j y h'] at hy
          have hvx := Fin.ext_iff.mp hx
          have hvy := Fin.ext_iff.mp hy
          omega
        · rw [Fin.succAbove_of_le_castSucc j y h'] at hy
          have hvx := Fin.ext_iff.mp hx
          have hvy := Fin.ext_iff.mp hy
          omega
      · rw [Fin.succAbove_of_le_castSucc i x h] at hx
        rcases lt_or_ge y.castSucc j with h'|h'
        · rw [Fin.succAbove_of_castSucc_lt j y h'] at hy
          have hvx := Fin.ext_iff.mp hx
          have hvy := Fin.ext_iff.mp hy
          omega
        · rw [Fin.succAbove_of_le_castSucc j y h'] at hy
          have hvx := Fin.ext_iff.mp hx
          have hvy := Fin.ext_iff.mp hy
          omega
    simp only [s,he₁,he₂,E.symm_apply_apply]
    rcases hd with h|h
    · rw [← h,pow_succ]; ring
    · rw [← h,pow_succ]; ring

-- Credit: @zepedroc
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/oeis-a000952.R1.H2.R1.H3.lean#L93-L165 (via LTS Wiki)
lemma word_data (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hc : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) :
    ∃ w : F → ℤ, (∀ a, w a = 1 ∨ w a = -1) ∧ (∀ a, ∑ x, w (a+x) = 1) ∧
      ∀ a b, (∑ x, w (a+x)*w (b+x)) =
        ((Fintype.card F : ℤ)+1)*(if a=b then 1 else 0) - 1 := by
  let w := fun a : F => quadraticChar F a + if a=0 then 1 else 0
  refine ⟨w,?_,?_,?_⟩
  · intro a
    by_cases h : a = 0
    · simp [w,h]
    · simpa [w,h] using quadraticChar_dichotomy h
  · intro a
    rw [show (∑ x, w (a+x)) = ∑ x, w x from
      Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)]
    simp only [w, Finset.sum_add_distrib,quadraticChar_sum_zero hc]
    simp
  intro a b
  have hsum : (∑ x, quadraticChar F (a+x)*quadraticChar F (b+x)) =
      (Fintype.card F:ℤ)*(if a=b then 1 else 0)-1 := by
    by_cases he : a=b
    · subst b
      have hsq (x : F) : quadraticChar F x * quadraticChar F x =
          1 - (if x=0 then 1 else 0) := by
        by_cases hx : x=0
        · simp [hx]
        · rw [← sq,quadraticChar_sq_one hx,if_neg hx,sub_zero]
      rw [show (∑ x, quadraticChar F (a+x)*quadraticChar F (a+x)) =
          ∑ x, quadraticChar F x * quadraticChar F x from
            Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)]
      simp only [hsq, Finset.sum_sub_distrib]
      simp
    · rw [if_neg he,mul_zero,zero_sub,← OMA_a000952_key_sum F hc (b-a)
        (sub_ne_zero.mpr (Ne.symm he))]
      refine Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun x => ?_)
      change quadraticChar F (a+x)*quadraticChar F (b+x) =
        quadraticChar F (a+x)*quadraticChar F (a+x+(b-a))
      rw [show a+x+(b-a) = b+x by ring]
  have hdelta (a x : F) : (if a+x=0 then (1:ℤ) else 0) =
      (if x= -a then 1 else 0) := by
    rw [add_comm]
    simp only [add_eq_zero_iff_eq_neg]
  have hcross : quadraticChar F (a + -b) = -quadraticChar F (b + -a) := by
    rw [show a + -b = (-1:F)*(b + -a) by ring, map_mul, hneg, neg_one_mul]
  simp only [w, hdelta,add_mul,mul_add, Finset.sum_add_distrib, hsum]
  simp only [ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true, neg_inj, hcross]
  by_cases he : a=b <;> simp [he,Ne.symm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/oeis-a000952.R1.H2.R1.H3.lean#L174-L242 (via LTS Wiki)
lemma plane_forms (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ L : Option F → F × F → F,
      (∀ d e, d ≠ e → ∀ f g : F → ℤ,
        (∑ z, f (L d z) * g (L e z)) = (∑ a, f a) * ∑ b, g b) ∧
      (∀ d (f : F → ℤ), (∑ z, f (L d z)) = (Fintype.card F:ℤ) * ∑ a, f a) ∧
      (∀ u v, u ≠ v → ∃ d, ∀ e, L e u = L e v ↔ e = d) ∧
      ∀ u v, (∑ d, if L d u = L d v then (1:ℤ) else 0) =
        1 + (Fintype.card F:ℤ)*(if u=v then 1 else 0) := by
  classical
  have sum_mul_separate (f g : F → ℤ) : (∑ z : F × F, f z.1 * g z.2) =
      (∑ i, f i) * ∑ j, g j := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  let form : Option F → F × F → F
    | none, u => u.1
    | some t, u => u.2 + t * u.1

  have sum_form_pair (d e : Option F) (hne : d ≠ e) (f g : F → ℤ) :
      ∑ z, f (form d z) * g (form e z) = (∑ a, f a) * ∑ b, g b := by
    let pair : F × F → F × F := fun z => (form d z, form e z)
    have hinj : Function.Injective pair := by
      intro u v h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change form d u = form d v at h₁
      change form e u = form e v at h₂
      apply Prod.ext
      · rcases d with _ | d <;> rcases e with _ | e
        · exact (hne rfl).elim
        · exact h₁
        · exact h₂
        · have ht : d - e ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg some h))
          have hprod : (d - e) * (u.1 - v.1) = 0 := by
            simp only [form] at h₁ h₂
            linear_combination h₁ - h₂
          exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ht)
      · rcases d with _ | d <;> rcases e with _ | e
        · exact (hne rfl).elim
        · change u.1 = v.1 at h₁
          simpa [form, h₁] using h₂
        · change u.1 = v.1 at h₂
          simpa [form, h₂] using h₁
        · have ht : d - e ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg some h))
          have hprod : (d - e) * (u.2 - v.2) = 0 := by
            simp only [form] at h₁ h₂
            linear_combination -e * h₁ + d * h₂
          exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left ht)
    rw [← sum_mul_separate]
    exact Fintype.sum_bijective pair ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩ _ _ (fun _ => rfl)

  have sum_form (d : Option F) (f : F → ℤ) :
      ∑ z, f (form d z) = (Fintype.card F : ℤ) * ∑ a, f a := by
    let e : Option F := if d = none then some 0 else none
    have h : d ≠ e := by rcases d with _ | d <;> simp [e]
    have hs := sum_form_pair d e h f (fun _ => 1)
    simpa [mul_comm] using hs

  have unique_direction {u v : F × F} (h : u ≠ v) :
      ∃ d : Option F, ∀ e, form e u = form e v ↔ e = d := by
    by_cases hx : u.1 = v.1
    · have hy : u.2 ≠ v.2 := fun hy => h (Prod.ext hx hy)
      refine ⟨none, ?_⟩
      rintro (_ | e) <;> simp [form, hx, hy]
    · let t := (v.2 - u.2) / (u.1 - v.1)
      refine ⟨some t, ?_⟩
      rintro (_ | e)
      · simp [form, hx]
      · simp only [form, Option.some.injEq, t, eq_div_iff (sub_ne_zero.mpr hx)]
        constructor <;> intro he <;> linear_combination he

  refine ⟨form,sum_form_pair,sum_form,fun u v h => unique_direction h,?_⟩
  intro u v
  by_cases h : u=v
  · subst v; simp [add_comm]
  obtain ⟨d,hd⟩ := unique_direction h
  simp [hd,h]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/oeis-a000952.R1.H2.R1.H3.lean#L283-L360 (via LTS Wiki)
lemma affine_diagonal (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (form : Option F → F × F → F)
    (sum_form_pair : ∀ d e, d ≠ e → ∀ f g : F → ℤ,
      (∑ z, f (form d z) * g (form e z)) = (∑ a, f a) * ∑ b, g b)
    (sum_form : ∀ d (f : F → ℤ), (∑ z, f (form d z)) = (Fintype.card F:ℤ) * ∑ a, f a)
    (unique_direction : ∀ u v, u ≠ v → ∃ d, ∀ e, form e u = form e v ↔ e = d)
    (sum_direction : ∀ u v, (∑ d, if form d u = form d v then (1:ℤ) else 0) =
      1 + (Fintype.card F:ℤ)*(if u=v then 1 else 0))
    (dirSign : Option F → ℤ)
    (dirSign_val : ∀ d, dirSign d = 1 ∨ dirSign d = -1)
    (dirSign_sum : ∑ d, dirSign d = 0) :
    ∃ D : F × F → F × F → ℤ,
      (∀ u v, D v u = D u v) ∧ (∀ u v, u ≠ v → D u v ≠ 0) ∧
      (∀ u, ∑ z, D u z = 0) ∧
      (∀ u v, (∑ z, D u z * D v z) =
        (Fintype.card F:ℤ)^2 * (if u=v then 1 else 0) - 1) ∧
      ∀ u e (f : F → ℤ), (∑ z, D u z * f (form e z)) =
        dirSign e * ((Fintype.card F:ℤ) * f (form e u) - ∑ a, f a) := by
  classical
  let delta {α : Type} [DecidableEq α] (a b : α) : ℤ := if a=b then 1 else 0
  have delta_ne {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) : delta a b = 0 :=
    if_neg h
  have delta_comm {α : Type} [DecidableEq α] (a b : α) : delta a b = delta b a := by
    simp [delta,eq_comm]
  have sum_delta_mul {α : Type} [DecidableEq α] [Fintype α] (a : α) (f : α → ℤ) :
      ∑ b, delta a b * f b = f a := by
    simp [delta]
  let diagBlock (u v : F × F) : ℤ :=
    ∑ d : Option F, dirSign d * delta (form d u) (form d v)
  have diagBlock_form
      (u : F × F) (e : Option F) (f : F → ℤ) :
      ∑ z, diagBlock u z * f (form e z) =
        dirSign e * ((Fintype.card F : ℤ) * f (form e u) - ∑ a, f a) := by
    classical
    let c := (Fintype.card F : ℤ) * f (form e u) - ∑ a, f a
    have hterm (d : Option F) : ∑ z, delta (form d u) (form d z) * f (form e z) =
        delta e d * c + ∑ a, f a := by
      by_cases h : d = e
      · subst d
        rw [sum_form e (fun x => delta (form e u) x * f x), sum_delta_mul]
        simp [c,delta]
      · rw [sum_form_pair d e h, delta_ne (Ne.symm h), zero_mul, zero_add]
        have hsum : ∑ a, delta (form d u) a = 1 := by
          simpa using sum_delta_mul (form d u) (fun _ => 1)
        rw [hsum, one_mul]
    calc
      ∑ z, diagBlock u z * f (form e z) =
          ∑ d, dirSign d * ∑ z, delta (form d u) (form d z) * f (form e z) := by
        simp only [diagBlock, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ d, delta e d * (dirSign d * c) + ∑ d : Option F, dirSign d * (∑ a, f a) := by
        simp only [hterm, mul_add, Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ = _ := by rw [sum_delta_mul, ← Finset.sum_mul, dirSign_sum, zero_mul, add_zero]

  have diagBlock_sum (u : F × F) :
      ∑ z, diagBlock u z = 0 := by
    simpa using diagBlock_form u none (fun _ => 1)

  have diagBlock_corr (u v : F × F) :
      ∑ z, diagBlock u z * diagBlock v z = (Fintype.card F : ℤ)^2 * delta u v - 1 := by
    classical
    have hexpand (z : F × F) : diagBlock u z * diagBlock v z =
        ∑ d : Option F, dirSign d * (diagBlock u z * delta (form d v) (form d z)) := by
      rw [show diagBlock v z = ∑ d : Option F, dirSign d * delta (form d v) (form d z) from rfl,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    calc
      ∑ z, diagBlock u z * diagBlock v z =
          ∑ d, dirSign d * ∑ z, diagBlock u z * delta (form d v) (form d z) := by
        simp only [hexpand, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ d : Option F, ((Fintype.card F : ℤ) * delta (form d v) (form d u) - 1) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [diagBlock_form u d (delta (form d v))]
        have hs : ∑ a, delta (form d v) a = 1 := by
          simpa using sum_delta_mul (form d v) (fun _ => 1)
        rw [hs]
        rcases dirSign_val d with h | h <;> rw [h] <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show (∑ d, delta (form d v) (form d u)) = 1 + (Fintype.card F:ℤ)*delta v u from sum_direction v u]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Nat.cast_add,
          Nat.cast_one, nsmul_eq_mul, mul_one, delta_comm v u]
        ring

  refine ⟨diagBlock,?_,?_,diagBlock_sum,diagBlock_corr,diagBlock_form⟩
  · intro u v
    unfold diagBlock
    exact Finset.sum_congr rfl fun d _ => by rw [delta_comm (form d v) (form d u)]
  · intro u v huv
    obtain ⟨d,h⟩ := unique_direction u v huv
    have he : diagBlock u v = dirSign d := by
      simp only [diagBlock,delta,h,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [he]
    rcases dirSign_val d with hx|hx <;> rw [hx] <;> decide


set_option maxHeartbeats 1200000 in
/-- Inflate a conference core of size q+2 by a plane of order q. In
particular the outer core need not have a field labelling. Each vertex
chooses its own bijection of the other vertices with plane directions.
The signs at the two ends of an edge are opposite. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/oeis-a000952.R1.H2.R1.H3.lean#L362-L389 (via LTS Wiki)
lemma inflate {q : ℕ} (hq : q % 4 = 3)
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = q) (hc : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (P : Fin (q+2) → Fin (q+2) → ℤ)
    (ps : ∀ i j, P j i = P i j) (pd : ∀ i, P i i = 0)
    (pn : ∀ i j, i ≠ j → P i j ≠ 0)
    (pz : ∀ i, ∑ k, P i k = 0)
    (pg : ∀ i j, (∑ k, P i k * P j k) = ((q+2 : ℕ):ℤ) * (if i=j then 1 else 0) - 1)
    (pe : ∀ i j, P i j * P i j = if i=j then 0 else 1) :
    ∃ R : Fin (q+2) × (F × F) → Fin (q+2) × (F × F) → ℤ,
      (∀ i j, R j i = R i j) ∧ (∀ i j, i ≠ j → R i j ≠ 0) ∧
      (∀ i, ∑ k, R i k = 0) ∧
      ∀ i j, (∑ k, R i k * R j k) =
        ((q^2*(q+2):ℕ):ℤ) * (if i=j then 1 else 0) - 1 := by
  obtain ⟨L,s,linj,lsum,spm,sz,sop⟩ := route_directions hq F hF
  obtain ⟨form,hpair,hform,huniq,hsum⟩ := plane_forms F
  obtain ⟨w,wpm,wz,wg⟩ := word_data F hc hneg
  choose D ds dn dz dg dproj using fun i =>
    affine_diagonal F form hpair hform huniq hsum (s i) (spm i) (sz i)
  let O := fun (d e : Option F) (u v : F × F) => w (form d u + form e v)
  have os (d e : Option F) (u v : F × F) : O e d v u = O d e u v := by
    unfold O
    rw [add_comm]
  have oz (d e : Option F) (u : F × F) : (∑ z, O d e u z) = (q:ℤ) := by
    unfold O
    rw [hform e (fun x => w (form d u + x)),wz,mul_one,hF]
  have od (i : Fin (q+2)) (d e : Option F) (u v : F × F) :
      (∑ z, D i u z * O d e v z) = s i e * ((q:ℤ) * O d e v u - 1) := by
    unfold O
    rw [dproj i u e (fun x => w (form d v + x)),wz,hF]
  have og (d e d' e' : Option F) (hne : e ≠ e') (u v : F × F) :
      (∑ z, O d e u z * O d' e' v z) = 1 := by
    unfold O
    rw [hpair e e' hne (fun x => w (form d u + x))
      (fun x => w (form d' v + x)),wz,wz,one_mul]
  have oe (d e : Option F) (u v : F × F) :
      (∑ z, O d e u z * O d e v z) =
        (q:ℤ)*(((q:ℤ)+1)*(if form d u=form d v then 1 else 0)-1) := by
    unfold O
    rw [hform e (fun x => w (form d u + x)*w (form d v + x)),wg,hF]
  let b := fun (i j : Fin (q+2)) (u v : F × F) =>
    if i=j then D i u v else P i j * O (L i j) (L j i) u v
  let R := fun (i j : Fin (q+2) × (F × F)) => b i.1 j.1 i.2 j.2
  refine ⟨R,?_,?_,?_,?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩
    change b j i v u = b i j u v
    by_cases h : i=j
    · subst j; simp only [b,ite_true,ds i u v]
    simp only [b,if_neg h,if_neg (Ne.symm h),ps i j,os (L i j) (L j i) u v]
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    change b i j u v ≠ 0
    by_cases he : i=j
    · subst j
      simp only [b,ite_true]
      exact dn i u v (fun e => h (congrArg (Prod.mk i) e))
    dsimp only [b,O]
    rw [if_neg he]
    apply mul_ne_zero (pn i j he)
    rcases wpm (form (L i j) u + form (L j i) v) with hv|hv <;> rw [hv] <;> decide
  · rintro ⟨i,u⟩
    rw [Fintype.sum_prod_type]
    change (∑ k, ∑ z, b i k u z) = 0
    have h (k) : (∑ z, b i k u z) = P i k * (q:ℤ) := by
      by_cases he : i=k
      · subst k; simp only [b,ite_true,dz,pd,zero_mul]
      simp only [b,if_neg he,← Finset.mul_sum,oz]
    simp only [h,← Finset.sum_mul,pz,zero_mul]
  rintro ⟨i,u⟩ ⟨j,v⟩
  rw [Fintype.sum_prod_type]
  change (∑ k, ∑ z, b i k u z * b j k v z) = _
  by_cases hij : i=j
  · subst j
    let f := fun d => (q:ℤ)*(((q:ℤ)+1)*(if form d u=form d v then 1 else 0)-1)
    have h (k) : (∑ z, b i k u z * b i k v z) =
        (if i=k then (q:ℤ)^2*(if u=v then 1 else 0)-1 else 0) +
        (if i=k then 0 else f (L i k)) := by
      by_cases he : i=k
      · subst k; simp only [b,ite_true,dg,hF,add_zero]
      simp only [b,if_neg he,zero_add]
      simp_rw [mul_mul_mul_comm (P i k) _ (P i k),pe,if_neg he,one_mul]
      exact oe _ _ _ _
    simp_rw [h]
    rw [Finset.sum_add_distrib,lsum i f]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, f, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, hF, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one, Prod.mk.injEq,true_and]
    ring
  let c := P i j * s i (L i j) * ((q:ℤ)*O (L i j) (L j i) u v - 1)
  have h (k) : (∑ z, b i k u z * b j k v z) =
      P i k * P j k + (if i=k then c else 0) - (if j=k then c else 0) := by
    by_cases hik : i=k
    · subst k
      simp only [b,ite_true,if_neg (Ne.symm hij),pd,zero_mul,zero_add,sub_zero]
      simp_rw [mul_left_comm (D i u _) (P j i)]
      rw [← Finset.mul_sum,od,os (L i j) (L j i) u v,ps i j]
      unfold c
      ring
    by_cases hjk : j=k
    · subst k
      simp only [b,ite_true,if_neg hij,pd,mul_zero,add_zero]
      simp_rw [mul_comm _ (D j v _),mul_left_comm (D j v _) (P i j)]
      rw [← Finset.mul_sum,od,← neg_eq_iff_eq_neg.mpr (sop i j hij)]
      unfold c
      ring
    have hne : L k i ≠ L k j := fun he => hij (linj k i j (Ne.symm hik) (Ne.symm hjk) he)
    simp only [b,if_neg hik,if_neg hjk,add_zero,sub_zero]
    simp_rw [mul_mul_mul_comm (P i k) _ (P j k)]
    rw [← Finset.mul_sum,og _ _ _ _ hne,mul_one]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,pg]
  simp [hij]



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/oeis-a000952.R1.H2.R1.H3.lean#L676-L709 (via LTS Wiki)
/-- Mathon inflation, using any symmetric conference matrix at order q+3.
We only use a finite field at the order q of the affine plane. -/
lemma mathon_core {q : ℕ} (hq : IsPrimePow q) (hq4 : q%4=3)
    (C : Matrix (Fin (q+2+1)) (Fin (q+2+1)) ℤ)
    (hs : Cᵀ = C) (hn : ∀ i j, i ≠ j → C i j ≠ 0) (hc : IsConferenceMatrix (q+2+1) C) :
    ∃ E : Matrix (Fin (q^2*(q+2)+1)) (Fin (q^2*(q+2)+1)) ℤ,
      Eᵀ = E ∧ (∀ i j, i ≠ j → E i j ≠ 0) ∧ IsConferenceMatrix (q^2*(q+2)+1) E := by
  classical
  obtain ⟨P,_,pd,pn,pz,pg,pe,ps⟩ := normalize_core C (.inl hs) hn hc
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p m (Nat.ne_of_gt hm)).trans hpm
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    rintro rfl
    have h : 2 ∣ q := hpm ▸ dvd_pow_self 2 (Nat.ne_of_gt hm)
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_mod_four, hFcard, hq4]
    decide
  obtain ⟨R,rs,rn,rz,rg⟩ := inflate hq4 F hFcard hF hneg P (ps hs) pd pn pz pg pe
  exact border_core (n:=q^2*(q+2)) (by simp [hFcard,sq,mul_comm]) R rs rn rz rg

lemma cancel_square {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hs : ∃ a b : ℕ, q^2*r = a^2 + b^2) : ∃ a b : ℕ, r = a^2 + b^2 := by
  rw [Nat.eq_sq_add_sq_iff] at hs ⊢
  intro p hp hp3
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hf := hs p (Nat.primeFactors_mono (dvd_mul_left r (q^2)) (by positivity) hp) hp3
  rw [← Nat.factorization_def _ hprime, Nat.factorization_mul (by positivity) hr.ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.even_iff] at hf
  rw [← Nat.factorization_def _ hprime,Nat.even_iff]
  omega

/- Arithmetic descent. -/

lemma even_exponents_square {n : ℕ} (hn : n ≠ 0)
    (he : ∀ p ∈ n.primeFactors, Even (n.factorization p)) : IsSquare n := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← sq, ← Finset.prod_pow]
  have hprod := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod,Nat.support_factorization] at hprod
  refine hprod.symm.trans (Finset.prod_congr rfl ?_)
  intro p hp
  rw [← pow_mul]
  have hh := (Nat.even_iff.mp (he p hp))
  congr 1
  omega

lemma removed_sum {n p : ℕ} (hn : n ≠ 0)
    (hs : ∃ a b : ℕ, n = a^2+b^2) :
    ∃ a b : ℕ, n / p ^ n.factorization p = a^2+b^2 := by
  rw [Nat.eq_sq_add_sq_iff] at hs ⊢
  intro r hr hr4
  have hprime := Nat.prime_of_mem_primeFactors hr
  rw [← Nat.factorization_def _ hprime, Nat.factorization_ordCompl]
  by_cases h : r = p
  · subst r; simp
  rw [Finsupp.erase_ne h, Nat.factorization_def _ hprime]
  exact hs r (Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn hr) hr4

lemma prime_power_mod {n p : ℕ} (hn : n % 4 = 1)
    (hs : ∃ a b : ℕ, n = a^2+b^2) (hp : p ∈ n.primeFactors) :
    p ^ n.factorization p % 4 = 1 ∧ (Odd (n.factorization p) → p % 4 = 1) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ 2 := by
    intro he
    have h := Nat.dvd_of_mem_primeFactors hp
    rw [he] at h
    omega
  have hp2 := hprime.eq_two_or_odd.resolve_left hne
  rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with h|h
  · exact ⟨by rw [Nat.pow_mod,h,one_pow]; decide, fun _ => h⟩
  have he := Nat.eq_sq_add_sq_iff.mp hs p hp h
  rw [← Nat.factorization_def n hprime] at he
  refine ⟨?_, fun ho => ?_⟩
  · obtain ⟨t,ht⟩ := he
    rw [ht, ← two_mul, pow_mul, Nat.pow_mod (p^2) t 4,
      show p^2 % 4 = 1 by rw [Nat.pow_mod,h], one_pow]
    decide
  · rw [Nat.even_iff] at he
    rw [Nat.odd_iff] at ho
    omega

lemma odd_sum_mod {r : ℕ} (h : r^2%4=1) (hs : ∃ a b : ℕ, r = a^2+b^2) :
    r%4=1 := by
  have sqmod (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (show 0 < 4 by decide)
    interval_cases x%4 <;> decide
  obtain ⟨a,b,hab⟩ := hs
  have h₀ : r%4 ≠ 3 := by
    have he := congrArg (fun t : ℕ => t%4) hab
    change r%4 = (a^2+b^2)%4 at he
    rw [Nat.add_mod] at he
    have := sqmod a
    have := sqmod b
    omega
  rw [Nat.pow_mod] at h
  have := Nat.mod_lt r (show 0 < 4 by decide)
  interval_cases r%4 <;> norm_num at *

lemma choose_factor {n : ℕ} (hn : n % 4 = 1)
    (hroot : ¬ ∃ t : ℕ, n = t^2 ∧ t%4=1 ∧ (∃ a b : ℕ, t = a^2+b^2)) :
    ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∨
      (p%4=3 ∧ n.factorization p%4=2 ∧ IsSquare (n / p ^ n.factorization p)) := by
  have h0 : n ≠ 0 := by omega
  by_cases h : ∃ p ∈ n.primeFactors, Odd (n.factorization p)
  · obtain ⟨p,hp,ho⟩ := h
    exact ⟨p,hp,.inl ho⟩
  have he : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
    intro p hp
    exact (Nat.even_or_odd _).resolve_right (fun ho => h ⟨p,hp,ho⟩)
  obtain ⟨t,ht⟩ := even_exponents_square h0 he
  rw [← sq] at ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; contradiction
  have hnb : ¬ ∃ a b : ℕ, t = a^2+b^2 :=
    fun hs => hroot ⟨t,ht,odd_sum_mod (ht ▸ hn) hs,hs⟩
  rw [Nat.eq_sq_add_sq_iff] at hnb
  push Not at hnb
  obtain ⟨p,hp,hp4,hodd⟩ := hnb
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∈ n.primeFactors :=
    Nat.primeFactors_mono (show t ∣ n by rw [ht]; exact dvd_pow_self t (by decide)) h0 hp
  have he2 : n.factorization p%4=2 := by
    rw [ht, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_def t hprime]
    rw [Nat.even_iff] at hodd
    omega
  refine ⟨p,hpn,.inr ⟨hp4,he2,even_exponents_square (Nat.ordCompl_pos p h0).ne' ?_⟩⟩
  intro r hr
  rw [Nat.factorization_ordCompl]
  by_cases heq : r = p
  · subst r; simp
  rw [Finsupp.erase_ne heq]
  exact he r (Nat.primeFactors_mono (Nat.ordCompl_dvd n p) h0 hr)

lemma decompose {n : ℕ} (hn : n % 4 = 1) (hroot : ¬ ∃ t : ℕ, n = t^2 ∧ t%4=1 ∧ (∃ a b : ℕ, t = a^2+b^2))
    (hs : ∃ a b : ℕ, n = a^2+b^2) :
    ∃ p e r : ℕ, p.Prime ∧ p%2=1 ∧ 0 < e ∧ p^e%4=1 ∧ p.Coprime r ∧
      r%4=1 ∧ r<n ∧ (∃ a b : ℕ, r=a^2+b^2) ∧ p^e*r=n ∧
      ((p%4=1 ∧ Odd e) ∨ (p%4=3 ∧ e%4=2 ∧ IsSquare r)) := by
  have h0 : n ≠ 0 := by omega
  obtain ⟨p,hpm,hcase⟩ := choose_factor hn hroot
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hpd := Nat.dvd_of_mem_primeFactors hpm
  have hodd : p%2=1 := hp.eq_two_or_odd.resolve_left (by intro h; subst p; omega)
  let e := n.factorization p
  let r := n / p^e
  have he : 0 < e := hp.factorization_pos_of_dvd h0 hpd
  have hr : 0 < r := Nat.ordCompl_pos p h0
  obtain ⟨hu,hpo⟩ := prime_power_mod hn hs hpm
  have hprod : p^e*r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have h4 : r%4=1 := by
    have h := congrArg (fun a : ℕ => a%4) hprod
    change p^e*r%4 = n%4 at h
    rw [Nat.mul_mod,show p^e%4=1 from hu, one_mul,Nat.mod_mod,hn] at h
    exact h
  have hlt : r < n := by
    have h := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow he.ne' hp.one_lt) hr
    simpa only [one_mul, hprod] using h
  refine ⟨p,e,r,hp,hodd,he,hu,Nat.coprime_ordCompl hp h0,h4,hlt,
    removed_sum (p:=p) h0 hs,hprod,?_⟩
  exact hcase.imp (fun h => ⟨hpo h,h⟩) id

lemma build (h1 : H1) (h2 : H2) (n : ℕ) (hn : n % 4 = 1)
    (hs : ∃ a b : ℕ, n = a^2+b^2) :
    ∃ C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, Cᵀ = C ∧ (∀ i j, i ≠ j → C i j ≠ 0) ∧ IsConferenceMatrix (n+1) C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 1
    · subst n
      exact conference_two
    by_cases hroot : ∃ t : ℕ, n = t^2 ∧ t%4=1 ∧ (∃ a b : ℕ, t = a^2+b^2)
    · obtain ⟨t,ht,ht4,hts⟩ := hroot
      have ht1 : 1 < t := by
        by_contra! h
        interval_cases t <;> simp_all
      have hlt : t < n := by nlinarith
      obtain ⟨C,h₁,h₂,h₃⟩ := ih t hlt ht4 hts
      rw [ht]
      exact weight_square C (.inl h₁) h₂ h₃
    by_cases hsk : ∃ t : ℕ, n = t^2 ∧ ∃ K : Matrix (Fin (t+1)) (Fin (t+1)) ℤ,
        Kᵀ = -K ∧ IsConferenceMatrix (t+1) K
    · obtain ⟨t,ht,K,hK,hc⟩ := hsk
      rw [ht]
      exact weight_square K (.inr hK) (skew_support K hK hc) hc
    by_cases hmath : ∃ q : ℕ, IsPrimePow q ∧ q%4=3 ∧ n=q^2*(q+2)
    · obtain ⟨q,hq,hq4,rfl⟩ := hmath
      have hlt : q+2 < q^2*(q+2) := by
        have hq3 : 3 ≤ q := by omega
        have hsquare : 1 < q^2 := by nlinarith
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hsquare (show 0<q+2 by omega)
      obtain ⟨C,h₁,h₂,h₃⟩ := ih (q+2) hlt (by omega) (cancel_square (by omega) (by omega) hs)
      exact mathon_core hq hq4 C h₁ h₂ h₃
    obtain ⟨p,e,r,hp,_,he,hw,hcop,hr4,hlt,hrs,hprod,hcase⟩ := decompose hn hroot hs
    have hpSeed := conference_prime_pow (p^e+1) p e (by omega) hp he (by omega)
    by_cases hsmall : r = 1
    · have hpow : n = p^e := by simpa [hsmall] using hprod.symm
      rw [hpow]
      exact hpSeed
    have hr : 1 < r := by omega
    have hrSeed := ih r hlt hr4 hrs
    obtain ⟨Cp,hCp,_,hcP⟩ := hpSeed
    obtain ⟨Cr,hCr,_,hcR⟩ := hrSeed
    let m := (n+1)/2
    have hm : m+m = n+1 := by unfold m; omega
    have hm' : m+m = p^e*r+1 := by rw [hprod, hm]
    have hskip : ∀ q : ℕ, IsPrimePow q → q%4=3 → p^e*r ≠ q^2*(q+2) := by
      rw [hprod]
      exact fun q h h' heq => hmath ⟨q,h,h',heq⟩
    rcases hcase with ⟨hp4,hoe⟩ | ⟨hp3,he2,hsq⟩
    · obtain ⟨A,B,hsym,ha,hb,hg,hdet,ht⟩ :=
        h1 p e r m hp hp4 hoe hr hr4 hrs hcop hm' hskip ⟨Cp,hCp,hcP⟩ ⟨Cr,hCr,hcR⟩
      rw [hprod] at hg
      have hcert := ht.elim (fun ⟨ha',hb',hb₂,s,hd⟩ =>
        dyadic_certificate (by omega) A B _ hg hdet ha' hb' hb₂ s hd) id
      exact complete hm A B hsym ha hb hg hdet hcert.1 hcert.2
    · obtain ⟨A,B,hsym,ha,hb,hg,hdet,ht⟩ :=
        h2 p e r m hp hp3 he2 hr hr4 hsq hcop hm' hskip (by rw [hprod]; exact hsk)
          ⟨Cp,hCp,hcP⟩ ⟨Cr,hCr,hcR⟩
      rw [hprod] at hg
      obtain ⟨hd,hsupp⟩ := lattice_of_norm _ hdet (scaled_row hm A B hsym hb hg) ht
      exact complete hm A B hsym ha hb hg hdet hd hsupp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000952.main := by
  intro h1 h2 k hk hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨C,_,_,hc⟩ := build h1 h2 n (by omega) (by simpa using hs)
  exact ⟨C,hc⟩

end OMA.R_oeis_a000952_R2
