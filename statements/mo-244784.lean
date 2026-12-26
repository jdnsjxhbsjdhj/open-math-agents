import Mathlib

/-!
Source: https://mathoverflow.net/questions/244784
Credit: @Student, @Kay0k1

RO(C_2) and RO(C_2 x C_2) virtual representation rings, the diagonal
restriction homomorphism, and the loop-twist action recovering Sigma^{-1, 1}.

1. ROC2 = Z[sigma] / (sigma^2 - 1) carries a CommRing structure with sign
   generator sigma satisfying sigma^2 = 1.
2. ROC2x2 = Z[sigma_1, sigma_2] / (sigma_1^2 - 1, sigma_2^2 - 1) carries a
   CommRing structure with commuting sign generators.
3. The diagonal restriction diagRes : ROC2x2 ->+* ROC2 sending sigma_1 and
   sigma_2 to sigma is a ring homomorphism preserving virtual dimension.
4. Subtracting the trivial loop suspension 1 from diagRes(sigma_2) produces
   the equivariant twist (-1, 1), i.e., Sigma^{-1, 1}.
5. Iterating the loop twist gives a Z-action on ROC2 preserving underlying
   virtual dimension while shifting fixed-point dimension by -n.
6. Twisting a G-action on an abelian group by a sign character chi : G ->* Z^*
   yields a genuine MulAction of the character group on G-actions.

Scope caveat: Formalizes the exact algebraic RO(G)-grading, diagonal
restriction, and character-twist mechanism producing Sigma^{-1, 1} A. Does not
formalize genuine orthogonal G-spectra or equivariant stable homotopy groups.
-/

namespace OMA.S_mo_244784

/-- Elements a + b * sigma of the real representation ring RO(C_2). -/
structure ROC2 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

/-- Elements a + b * sigma_1 + c * sigma_2 + d * sigma_1 * sigma_2 of RO(C_2 x C_2). -/
structure ROC2x2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def roc2Add (x y : ROC2) : ROC2 := ⟨x.a + y.a, x.b + y.b⟩
def roc2Zero : ROC2 := ⟨0, 0⟩
def roc2Neg (x : ROC2) : ROC2 := ⟨-x.a, -x.b⟩
def roc2Mul (x y : ROC2) : ROC2 := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a⟩
def roc2One : ROC2 := ⟨1, 0⟩

def roc2x2Add (x y : ROC2x2) : ROC2x2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def roc2x2Zero : ROC2x2 := ⟨0, 0, 0, 0⟩
def roc2x2Neg (x : ROC2x2) : ROC2x2 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def roc2x2One : ROC2x2 := ⟨1, 0, 0, 0⟩
def roc2x2Mul (x y : ROC2x2) : ROC2x2 :=
  ⟨x.a * y.a + x.b * y.b + x.c * y.c + x.d * y.d,
   x.a * y.b + x.b * y.a + x.c * y.d + x.d * y.c,
   x.a * y.c + x.b * y.d + x.c * y.a + x.d * y.b,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩

/-- Diagonal restriction map RO(C_2 x C_2) -> RO(C_2). -/
def diagRes (x : ROC2x2) : ROC2 := ⟨x.a + x.d, x.b + x.c⟩

/-- Underlying virtual dimension of an element of RO(C_2). -/
def dimC2 (x : ROC2) : ℤ := x.a + x.b

/-- Fixed-point virtual dimension of an element of RO(C_2). -/
def fixDimC2 (x : ROC2) : ℤ := x.a

/-- Underlying virtual dimension of an element of RO(C_2 x C_2). -/
def dimC2x2 (x : ROC2x2) : ℤ := x.a + x.b + x.c + x.d

/-- The sign generator sigma in RO(C_2). -/
def sigma : ROC2 := ⟨0, 1⟩

/-- The first sign generator sigma_1 in RO(C_2 x C_2). -/
def sigma1 : ROC2x2 := ⟨0, 1, 0, 0⟩

/-- The second (antipodal loop) sign generator sigma_2 in RO(C_2 x C_2). -/
def sigma2 : ROC2x2 := ⟨0, 0, 1, 0⟩

/-- The loop-twist shift (-1, 1) = sigma - 1 in RO(C_2). -/
def loopShift : ROC2 := ⟨-1, 1⟩

/-- Apply the n-fold loop twist to a virtual representation in RO(C_2). -/
def loopTwistPow (n : ℤ) (x : ROC2) : ROC2 := ⟨x.a - n, x.b + n⟩

/-- Twist a G-action on an abelian group M by a sign character chi : G ->* Z^*. -/
def twistAction {G M : Type*} [Group G] [AddCommGroup M]
    (χ : G →* ℤˣ) (ρ : G → M →+ M) (g : G) (m : M) : M :=
  (χ g : ℤ) • ρ g m

theorem main :
    (roc2Mul sigma sigma = roc2One) ∧
    (roc2x2Mul sigma1 sigma1 = roc2x2One ∧ roc2x2Mul sigma2 sigma2 = roc2x2One ∧
      roc2x2Mul sigma1 sigma2 = roc2x2Mul sigma2 sigma1) ∧
    (diagRes roc2x2One = roc2One ∧
      (∀ x y : ROC2x2, diagRes (roc2x2Add x y) = roc2Add (diagRes x) (diagRes y)) ∧
      (∀ x y : ROC2x2, diagRes (roc2x2Mul x y) = roc2Mul (diagRes x) (diagRes y)) ∧
      (∀ x : ROC2x2, dimC2 (diagRes x) = dimC2x2 x)) ∧
    (roc2Add (diagRes sigma2) (roc2Neg roc2One) = loopShift ∧
      ∀ (n : ℤ) (x : ROC2),
        dimC2 (loopTwistPow n x) = dimC2 x ∧
        fixDimC2 (loopTwistPow n x) = fixDimC2 x - n ∧
        loopTwistPow 0 x = x ∧
        ∀ m : ℤ, loopTwistPow (m + n) x = loopTwistPow m (loopTwistPow n x)) ∧
    (∀ (G M : Type*) [Group G] [AddCommGroup M] (χ : G →* ℤˣ) (ρ : G → M →+ M),
      (∀ m : M, ρ 1 m = m) →
      (∀ g h : G, ∀ m : M, ρ (g * h) m = ρ g (ρ h m)) →
      (∀ m : M, twistAction χ ρ 1 m = m) ∧
      (∀ g h : G, ∀ m : M, twistAction χ ρ (g * h) m = twistAction χ ρ g (twistAction χ ρ h m)) ∧
      (∀ χ₁ χ₂ : G →* ℤˣ, ∀ g : G, ∀ m : M,
        twistAction (χ₁ * χ₂) ρ g m =
          (χ₁ g : ℤ) • (χ₂ g : ℤ) • ρ g m)) := by
  sorry

end OMA.S_mo_244784
