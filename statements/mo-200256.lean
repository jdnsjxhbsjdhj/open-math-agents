import Mathlib

/-!
# Degeneration of Klein four local monodromy in characteristic 2

Source: https://mathoverflow.net/questions/200256

An Artin-Schreier character of k((x)) is given by a principal part f = sum of f_m x^(-m), modulo
g^2 - g. Over a perfect ring A the coefficients of the reduced representative are the finite sums
red f m below, and the Swan conductor is the largest odd m with red f m nonzero. A Klein four cover
of R((x)) is a pair f1, f2, with characters f1, f2, f1 + f2. A specialisation is a ring map
phi : A to B. The statement shows that in this case the special invariants lie in the rectangle
c <= a, d <= b, and that every odd point of the rectangle occurs.
-/

namespace OMA.S_mo_200256

section
variable {A : Type} [CommRing A] [CharP A 2] [ExpChar A 2] [PerfectRing A 2]

/-- Coefficient of x^(-m), m odd, in the reduced Artin-Schreier representative of f. -/
noncomputable def red (f : ℕ →₀ A) (m : ℕ) : A :=
  ∑ k ∈ Finset.range (f.support.sup id + 1), (frobeniusEquiv A 2).symm^[k] (f (m * 2 ^ k))

/-- Swan conductor of the Artin-Schreier character of the principal part f. -/
noncomputable def swan (f : ℕ →₀ A) : ℕ := by
  classical
  exact ((Finset.range (f.support.sup id + 1)).filter (fun m => Odd m ∧ red f m ≠ 0)).sup id

/-- The Artin-Schreier operator g to g^2 - g on principal parts. -/
noncomputable def wp (g : ℕ →₀ A) : ℕ →₀ A :=
  Finsupp.mapDomain (fun m => 2 * m) (Finsupp.mapRange (fun a => a ^ 2) (by simp) g) - g
end

theorem main :
    (∀ (A : Type) [CommRing A] [CharP A 2] [ExpChar A 2] [PerfectRing A 2] [IsReduced A],
      (∀ f : ℕ →₀ A, f 0 = 0 → ∃ g r : ℕ →₀ A, g 0 = 0 ∧ f = r + wp g ∧
        (∀ m, Odd m → r m = red f m) ∧ (∀ m, Even m → r m = 0)) ∧
      (∀ r g : ℕ →₀ A, (∀ m, Even m → r m = 0) → g 0 = 0 → r = wp g → r = 0)) ∧
    (∀ (A B : Type) [CommRing A] [CharP A 2] [ExpChar A 2] [PerfectRing A 2]
        [CommRing B] [CharP B 2] [ExpChar B 2] [PerfectRing B 2] (φ : A →+* B)
        (f1 f2 : ℕ →₀ A),
      let s1 := swan f1
      let s2 := swan f2
      let s3 := swan (f1 + f2)
      let t1 := swan (Finsupp.mapRange φ (map_zero φ) f1)
      let t2 := swan (Finsupp.mapRange φ (map_zero φ) f2)
      let t3 := swan (Finsupp.mapRange φ (map_zero φ) f1 + Finsupp.mapRange φ (map_zero φ) f2)
      min t1 (min t2 t3) ≤ min s1 (min s2 s3) ∧ max t1 (max t2 t3) ≤ max s1 (max s2 s3)) ∧
    (∀ (k : Type) [Field k] [CharP k 2] [ExpChar k 2] [PerfectRing k 2] (ω : k), ω ≠ 0 → ω ≠ 1 →
      ∃ φ : PerfectClosure (Polynomial k) 2 →+* k,
        (∀ p, φ (PerfectClosure.of (Polynomial k) 2 p) = p.eval 0) ∧
        ∀ a b c d : ℕ, Odd a → Odd b → Odd c → Odd d → a ≤ b → c ≤ d → c ≤ a → d ≤ b →
          ∃ f1 f2 : ℕ →₀ PerfectClosure (Polynomial k) 2,
            swan f1 = a ∧ swan f2 = b ∧ swan (f1 + f2) = b ∧
            swan (Finsupp.mapRange φ (map_zero φ) f1) = c ∧
            swan (Finsupp.mapRange φ (map_zero φ) f2) = d ∧
            swan (Finsupp.mapRange φ (map_zero φ) f1 +
              Finsupp.mapRange φ (map_zero φ) f2) = d) := by
  sorry

end OMA.S_mo_200256
