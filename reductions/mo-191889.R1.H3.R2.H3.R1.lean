import OMAReductions.R_mo_191889_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Split of the small-cofactor census by the cofactor k

Parent leaf: x^4 + y^4 = b^3 * k^2 below 3088257489493360278725196965477359217 with
17 <= k <= 313 and every prime factor of k congruent to 1 modulo 8.

A kernel table shows k is one of 17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257,
281, 289, 313. We split these 14 values into four groups and give each group the
sharp bound on b from b^3 * k^2 < N. Each leaf also receives the Gaussian
factorization x^2 + i*y^2 = B^3 * W^2 with norm B = b and norm W = k
(parent theorem powerful_descent), so for a fixed k only finitely many W occur
up to units, and B = s + t*i ranges over s^2 + t^2 = b.
-/

namespace OMA.R_mo_191889_R1_H3_R2_H3_R1

/-- Cofactor k = 17 (b <= 220261480241). -/
def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 220261480241 → b.primeFactors.card ≤ 5 →
    k = 17 →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * (b : ℚ)) →
    (∃ B W : GaussianInt, (⟨(x : ℤ)^2, (y : ℤ)^2⟩ : GaussianInt) = B^3 * W^2 ∧
      B.norm = b ∧ W.norm = k) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3 * k^2 → b^3 * k^2 < 3088257489493360278725196965477359217 → False

/-- Cofactor k in {41, 73} (b <= 122475323887). -/
def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 122475323887 → b.primeFactors.card ≤ 5 →
    (k = 41 ∨ k = 73) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * (b : ℚ)) →
    (∃ B W : GaussianInt, (⟨(x : ℤ)^2, (y : ℤ)^2⟩ : GaussianInt) = B^3 * W^2 ∧
      B.norm = b ∧ W.norm = k) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3 * k^2 → b^3 * k^2 < 3088257489493360278725196965477359217 → False

/-- Cofactor k in {89, 97, 113, 137} (b <= 73054083499). -/
def H3 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 73054083499 → b.primeFactors.card ≤ 5 →
    (k = 89 ∨ k = 97 ∨ k = 113 ∨ k = 137) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * (b : ℚ)) →
    (∃ B W : GaussianInt, (⟨(x : ℤ)^2, (y : ℤ)^2⟩ : GaussianInt) = B^3 * W^2 ∧
      B.norm = b ∧ W.norm = k) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3 * k^2 → b^3 * k^2 < 3088257489493360278725196965477359217 → False

/-- Cofactor k in {193, 233, 241, 257, 281, 289, 313} (b <= 43604665749). -/
def H4 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 43604665749 → b.primeFactors.card ≤ 5 →
    (k = 193 ∨ k = 233 ∨ k = 241 ∨ k = 257 ∨ k = 281 ∨ k = 289 ∨ k = 313) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b % 16 = 1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2 + d^2 = c^2 ∧ a * d = 4 * (b : ℚ)) →
    (∃ B W : GaussianInt, (⟨(x : ℤ)^2, (y : ℤ)^2⟩ : GaussianInt) = B^3 * W^2 ∧
      B.norm = b ∧ W.norm = k) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3 * k^2 → b^3 * k^2 < 3088257489493360278725196965477359217 → False

private theorem kvals (k : ℕ) (h1 : 17 ≤ k) (h2 : k ≤ 313) (h : ∀ p ∈ k.primeFactors, p % 8 = 1) :
    k = 17 ∨ k = 41 ∨ k = 73 ∨ k = 89 ∨ k = 97 ∨ k = 113 ∨ k = 137 ∨ k = 193 ∨ k = 233 ∨
      k = 241 ∨ k = 257 ∨ k = 281 ∨ k = 289 ∨ k = 313 := by
  have tab : ∀ i : Fin 314, 17 ≤ i.val → (∀ p ∈ i.val.primeFactors, p % 8 = 1) →
      (i.val = 17 ∨ i.val = 41 ∨ i.val = 73 ∨ i.val = 89 ∨ i.val = 97 ∨ i.val = 113 ∨
        i.val = 137 ∨ i.val = 193 ∨ i.val = 233 ∨ i.val = 241 ∨ i.val = 257 ∨ i.val = 281 ∨
        i.val = 289 ∨ i.val = 313) := by
    decide +kernel
  exact tab ⟨k, by omega⟩ h1 h

private theorem bbound {b k K B : ℕ} (hK : K ≤ k)
    (hcut : 3088257489493360278725196965477359217 ≤ (B + 1)^3 * K^2)
    (hlt : b^3 * k^2 < 3088257489493360278725196965477359217) : b ≤ B := by
  by_contra! hgt
  have hlow := Nat.mul_le_mul (Nat.pow_le_pow_left (show B + 1 ≤ b by omega) 3)
    (Nat.pow_le_pow_left hK 2)
  exact absurd (hcut.trans hlow) (not_le.mpr hlt)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4 b k x y blo bhi hcard hsq hres hk17 hk313 kres hfilt htri hx hxy hy hcop heq hlt
  have hodd : Odd b := Nat.odd_iff.mpr (by have := hfilt.1; omega)
  have hgauss := OMA.R_mo_191889_R1_H3_R2.powerful_descent hodd (by omega) hcop heq
  rcases kvals k hk17 hk313 kres with
    hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  · exact h1 b k x y blo bhi hcard hk hsq hres kres hfilt htri hgauss hx hxy hy hcop heq hlt
  all_goals first
    | have hb : b ≤ 122475323887 :=
        bbound (K := 41) (by omega) (by norm_num) hlt
      exact h2 b k x y blo hb hcard (by omega) hsq hres kres hfilt htri hgauss hx hxy hy hcop heq hlt
    | have hb : b ≤ 73054083499 :=
        bbound (K := 89) (by omega) (by norm_num) hlt
      exact h3 b k x y blo hb hcard (by omega) hsq hres kres hfilt htri hgauss hx hxy hy hcop heq hlt
    | have hb : b ≤ 43604665749 :=
        bbound (K := 193) (by omega) (by norm_num) hlt
      exact h4 b k x y blo hb hcard (by omega) hsq hres kres hfilt htri hgauss hx hxy hy hcop heq hlt

end OMA.R_mo_191889_R1_H3_R2_H3_R1
