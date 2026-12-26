import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H3.R1.H1`.

For any `d : ℕ` (in particular `d = 2 * n + 1`), over `K = FractionRing (MvPolynomial (Fin d) ℚ)`
the generic diagonal quadratic form `a j = X j` has a Clifford algebra with no zero divisors
(hence its even subalgebra also has no zero divisors):
1. Embed `MvPolynomial (Fin d) ℚ` injectively into `HahnSeries (Lex (Fin d → ℤ)) ℚ` sending
   `X j ↦ single (e_j) 1`, and lift to `toH : K →+* HahnSeries (Lex (Fin d → ℤ)) ℚ`.
2. Build the explicit `2^d`-dimensional twisted Clifford algebra `TwistedCl d` over `K` on
   `Mask d = Fin d → Bool` and prove it has no zero divisors via the doubled valuation
   `2 • ordK (x.coeff s) + maskVec s`.
3. Lift `CliffordAlgebra (weightedSumSquares K a)` to `TwistedCl d` via `CliffordAlgebra.lift`
   and construct a `K`-linear left inverse `psi` on the ordered-product basis, proving injectivity
   of the lift and hence `NoZeroDivisors` on both the full and even Clifford algebras.
-/

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H1

open scoped BigOperators

section GenericClifford

variable {d : ℕ}

private abbrev Γ (d : ℕ) := Lex (Fin d → ℤ)
private abbrev H (d : ℕ) := HahnSeries (Γ d) ℚ
private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ
private abbrev Frac (d : ℕ) := FractionRing (Poly d)

private def basisVec (i : Fin d) : Γ d := toLex (Pi.single i (1 : ℤ))

private noncomputable def genT (i : Fin d) : H d :=
  HahnSeries.single (basisVec i) (1 : ℚ)

private noncomputable def evalH : Poly d →+* H d :=
  MvPolynomial.eval₂Hom HahnSeries.C genT

private def monVec (m : Fin d →₀ ℕ) : Γ d :=
  toLex (fun i : Fin d => (m i : ℤ))

private lemma monVec_inj : Function.Injective (monVec (d := d)) := by
  intro m₁ m₂ h
  have h1 := congrArg ofLex h
  ext i
  exact Nat.cast_injective (congrFun h1 i)

private lemma hahn_single_pow (g : Γ d) (r : ℚ) (k : ℕ) :
    (HahnSeries.single g r) ^ k = HahnSeries.single (k • g) (r ^ k) := by
  induction k with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, pow_succ, succ_nsmul]

private lemma evalH_monomial (m : Fin d →₀ ℕ) (c : ℚ) :
    evalH (MvPolynomial.monomial m c) = HahnSeries.single (monVec m) c := by
  rw [evalH, MvPolynomial.eval₂Hom_monomial]
  have hprod : m.prod (fun i k => genT i ^ k) = HahnSeries.single (monVec m) (1 : ℚ) := by
    rw [Finsupp.prod]
    have hfin : ∀ S : Finset (Fin d),
        (∏ i ∈ S, genT i ^ m i) =
          HahnSeries.single (toLex (fun j : Fin d => if j ∈ S then (m j : ℤ) else 0)) (1 : ℚ) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp
        rfl
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, genT, hahn_single_pow, one_pow,
          HahnSeries.single_mul_single, one_mul]
        refine congrArg (fun g => HahnSeries.single g (1 : ℚ)) ?_
        apply ofLex.injective
        funext j
        change (m a : ℤ) * (Pi.single (M := fun _ : Fin d => ℤ) a (1 : ℤ) j) +
            (if j ∈ s then (m j : ℤ) else 0) =
          if j ∈ insert a s then (m j : ℤ) else 0
        by_cases hj : j = a
        · subst hj
          simp [ha]
        · simp [hj]
    rw [hfin m.support]
    refine congrArg (fun g => HahnSeries.single g (1 : ℚ)) ?_
    apply ofLex.injective
    funext j
    change (if j ∈ m.support then (m j : ℤ) else 0) = (m j : ℤ)
    by_cases h : m j = 0
    · simp [Finsupp.mem_support_iff, h]
    · simp [Finsupp.mem_support_iff, h]
  rw [hprod, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

private lemma hahn_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → H d) (g : Γ d) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private lemma evalH_coeff (p : Poly d) (m : Fin d →₀ ℕ) :
    (evalH p).coeff (monVec m) = p.coeff m := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, hahn_coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · rw [evalH_monomial, HahnSeries.coeff_single_same]
    · intro b _ hbm
      rw [evalH_monomial, HahnSeries.coeff_single_of_ne (fun h => hbm (monVec_inj h).symm)]
    · intro h; exact absurd hm h
  · have h0 : p.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    rw [h0]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≠ m := fun h => hm (h ▸ hb)
    rw [evalH_monomial, HahnSeries.coeff_single_of_ne (fun h => hbm (monVec_inj h).symm)]

private lemma evalH_injective : Function.Injective (evalH (d := d)) := by
  intro p q h
  ext m
  rw [← evalH_coeff p m, ← evalH_coeff q m, h]

private noncomputable def toH : Frac d →+* H d :=
  IsFractionRing.lift (evalH_injective (d := d))

private lemma toH_ne_zero {x : Frac d} (hx : x ≠ 0) : toH x ≠ 0 :=
  (map_ne_zero_iff toH toH.injective).mpr hx

private noncomputable def aGen (i : Fin d) : Frac d :=
  algebraMap (Poly d) (Frac d) (MvPolynomial.X i)

private lemma aGen_ne_zero (i : Fin d) : aGen i ≠ 0 := by
  intro h
  exact MvPolynomial.X_ne_zero i (IsFractionRing.injective (Poly d) (Frac d) (h.trans (map_zero _).symm))

private lemma toH_aGen (i : Fin d) : toH (aGen i) = genT i := by
  dsimp [toH, aGen]
  rw [IsFractionRing.lift_algebraMap, evalH, MvPolynomial.eval₂Hom_X']

private noncomputable def ordK (x : Frac d) : Γ d := (toH x).order

private lemma ordK_mul {x y : Frac d} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordK (x * y) = ordK x + ordK y := by
  dsimp [ordK]
  rw [map_mul, HahnSeries.order_mul (toH_ne_zero hx) (toH_ne_zero hy)]

private lemma ordK_one : ordK (1 : Frac d) = 0 := by
  dsimp [ordK]; rw [map_one, HahnSeries.order_one]

private lemma ordK_neg_one : ordK (-1 : Frac d) = 0 := by
  dsimp [ordK]; rw [map_neg, map_one, HahnSeries.order_neg, HahnSeries.order_one]

private lemma ordK_aGen (i : Fin d) : ordK (aGen i) = basisVec i := by
  dsimp [ordK]
  rw [toH_aGen, genT, HahnSeries.order_single one_ne_zero]

private lemma ordK_prod {ι : Type*} (s : Finset ι) (f : ι → Frac d)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ordK (∏ i ∈ s, f i) = ∑ i ∈ s, ordK (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordK_one]
  | insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ordK_mul ha_ne hprod_ne, ih hs_ne]

private def par (g : Γ d) : Fin d → ZMod 2 := fun i => (ofLex g i : ZMod 2)

private lemma par_add (g₁ g₂ : Γ d) : par (g₁ + g₂) = par g₁ + par g₂ := by
  funext i
  change ((ofLex g₁ i + ofLex g₂ i : ℤ) : ZMod 2) = (ofLex g₁ i : ZMod 2) + (ofLex g₂ i : ZMod 2)
  push_cast
  rfl

private lemma par_two_smul (g : Γ d) : par (2 • g) = 0 := by
  ext i
  change ((2 * ofLex g i : ℤ) : ZMod 2) = 0
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma ofLex_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Γ d) :
    ofLex (∑ i ∈ s, f i) = ∑ i ∈ s, ofLex (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/- --- Explicit Twisted Clifford Algebra --- -/

private abbrev Mask (d : ℕ) := Fin d → Bool

private def maskZero : Mask d := fun _ => false
private def maskSingle (i : Fin d) : Mask d := fun j => decide (j = i)
private def maskXor (s t : Mask d) : Mask d := fun i => xor (s i) (t i)

private lemma maskXor_comm (s t : Mask d) : maskXor s t = maskXor t s := by
  funext i; simp [maskXor, Bool.xor_comm]

private lemma maskXor_assoc (s t u : Mask d) :
    maskXor (maskXor s t) u = maskXor s (maskXor t u) := by
  funext i; simp [maskXor]

private lemma maskXor_self (s : Mask d) : maskXor s s = maskZero := by
  funext i; simp [maskXor, maskZero]

private lemma maskXor_zero_left (s : Mask d) : maskXor maskZero s = s := by
  funext i; simp [maskXor, maskZero]

private lemma maskXor_zero_right (s : Mask d) : maskXor s maskZero = s := by
  funext i; simp [maskXor, maskZero]

private noncomputable def signFactor (s t : Mask d) : Frac d :=
  ∏ p : Fin d × Fin d, if p.2 < p.1 ∧ s p.1 = true ∧ t p.2 = true then (-1 : Frac d) else 1

private noncomputable def diagFactor (s t : Mask d) : Frac d :=
  ∏ i : Fin d, if s i = true ∧ t i = true then aGen i else 1

private noncomputable def twCoeff (s t : Mask d) : Frac d :=
  signFactor s t * diagFactor s t

private lemma signFactor_ne_zero (s t : Mask d) : signFactor s t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => by
    split_ifs
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero

private lemma diagFactor_ne_zero (s t : Mask d) : diagFactor s t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => by
    split_ifs
    · exact aGen_ne_zero i
    · exact one_ne_zero

private lemma twCoeff_ne_zero (s t : Mask d) : twCoeff s t ≠ 0 :=
  mul_ne_zero (signFactor_ne_zero s t) (diagFactor_ne_zero s t)

private lemma twCoeff_zero_left (t : Mask d) : twCoeff maskZero t = 1 := by
  simp [twCoeff, signFactor, diagFactor, maskZero]

private lemma twCoeff_zero_right (s : Mask d) : twCoeff s maskZero = 1 := by
  simp [twCoeff, signFactor, diagFactor, maskZero]

private lemma sign_bool_cocycle (b₁ b₂ b₃ b₄ : Bool) :
    (if b₁ = true ∧ b₃ = true then (-1 : Frac d) else 1) *
      (if (xor b₁ b₂) = true ∧ b₄ = true then (-1 : Frac d) else 1) =
    (if b₁ = true ∧ (xor b₃ b₄) = true then (-1 : Frac d) else 1) *
      (if b₂ = true ∧ b₄ = true then (-1 : Frac d) else 1) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp

private lemma diag_bool_cocycle (c : Frac d) (b₁ b₂ b₃ : Bool) :
    (if b₁ = true ∧ b₂ = true then c else 1) *
      (if (xor b₁ b₂) = true ∧ b₃ = true then c else 1) =
    (if b₁ = true ∧ (xor b₂ b₃) = true then c else 1) *
      (if b₂ = true ∧ b₃ = true then c else 1) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp

private lemma signFactor_cocycle (s t u : Mask d) :
    signFactor s t * signFactor (maskXor s t) u = signFactor s (maskXor t u) * signFactor t u := by
  simp only [signFactor, ← Finset.prod_mul_distrib, maskXor]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hlt : p.2 < p.1
  · simp only [hlt, true_and]
    exact sign_bool_cocycle (s p.1) (t p.1) (t p.2) (u p.2)
  · simp [hlt]

private lemma diagFactor_cocycle (s t u : Mask d) :
    diagFactor s t * diagFactor (maskXor s t) u = diagFactor s (maskXor t u) * diagFactor t u := by
  simp only [diagFactor, ← Finset.prod_mul_distrib, maskXor]
  refine Finset.prod_congr rfl fun i _ => diag_bool_cocycle (aGen i) (s i) (t i) (u i)

private lemma twCoeff_cocycle (s t u : Mask d) :
    twCoeff s t * twCoeff (maskXor s t) u = twCoeff s (maskXor t u) * twCoeff t u := by
  simp only [twCoeff]
  calc signFactor s t * diagFactor s t * (signFactor (maskXor s t) u * diagFactor (maskXor s t) u)
      = (signFactor s t * signFactor (maskXor s t) u) * (diagFactor s t * diagFactor (maskXor s t) u) := by ring
    _ = (signFactor s (maskXor t u) * signFactor t u) * (diagFactor s (maskXor t u) * diagFactor t u) := by
        rw [signFactor_cocycle, diagFactor_cocycle]
    _ = signFactor s (maskXor t u) * diagFactor s (maskXor t u) * (signFactor t u * diagFactor t u) := by ring

private structure TwistedCl (d : ℕ) where
  coeff : Mask d → Frac d

private lemma TwistedCl.ext {x y : TwistedCl d} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable def twZero : TwistedCl d := ⟨fun _ => 0⟩
private noncomputable def twOne : TwistedCl d := ⟨fun s => if s = maskZero then 1 else 0⟩
private noncomputable def twAdd (x y : TwistedCl d) : TwistedCl d := ⟨fun s => x.coeff s + y.coeff s⟩
private noncomputable def twNeg (x : TwistedCl d) : TwistedCl d := ⟨fun s => -x.coeff s⟩
private noncomputable def twSmul (c : Frac d) (x : TwistedCl d) : TwistedCl d := ⟨fun s => c * x.coeff s⟩
private noncomputable def twMul (x y : TwistedCl d) : TwistedCl d :=
  ⟨fun r => ∑ s : Mask d, twCoeff s (maskXor s r) * x.coeff s * y.coeff (maskXor s r)⟩

private lemma twMul_assoc (x y z : TwistedCl d) : twMul (twMul x y) z = twMul x (twMul y z) := by
  apply TwistedCl.ext; funext r
  simp only [twMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_bij (fun p _ => maskXor s p) (fun _ _ => Finset.mem_univ _)
    (fun p₁ _ p₂ _ h => by
      have := congrArg (maskXor s) h
      simpa [← maskXor_assoc, maskXor_self, maskXor_zero_left] using this)
    (fun t _ => ⟨maskXor s t, Finset.mem_univ _, by
      rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]⟩)
    (fun p _ => ?_)
  have h1 : maskXor (maskXor s p) (maskXor s r) = maskXor p r := by
    rw [maskXor_assoc, ← maskXor_assoc p s r, maskXor_comm p s, maskXor_assoc s p r,
      ← maskXor_assoc s s, maskXor_self, maskXor_zero_left]
  rw [h1]
  have h2 : maskXor s (maskXor s p) = p := by
    rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
  have hcoc := twCoeff_cocycle s (maskXor s p) (maskXor p r)
  rw [h2] at hcoc
  have h3 : maskXor (maskXor s p) (maskXor p r) = maskXor s r := by
    rw [maskXor_assoc, ← maskXor_assoc p p r, maskXor_self, maskXor_zero_left]
  rw [h3] at hcoc
  calc twCoeff p (maskXor p r) * (twCoeff s (maskXor s p) * x.coeff s * y.coeff (maskXor s p)) *
          z.coeff (maskXor p r)
      = (twCoeff s (maskXor s p) * twCoeff p (maskXor p r)) *
          (x.coeff s * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by ring
    _ = (twCoeff s (maskXor s r) * twCoeff (maskXor s p) (maskXor p r)) *
          (x.coeff s * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by rw [hcoc]
    _ = twCoeff s (maskXor s r) * x.coeff s *
          (twCoeff (maskXor s p) (maskXor p r) * y.coeff (maskXor s p) * z.coeff (maskXor p r)) := by ring

private lemma twMul_coeff_def (x y : TwistedCl d) (r : Mask d) :
    (twMul x y).coeff r = ∑ s : Mask d, twCoeff s (maskXor s r) * x.coeff s * y.coeff (maskXor s r) :=
  rfl

private noncomputable instance : Ring (TwistedCl d) where
  add := twAdd
  add_assoc x y z := TwistedCl.ext (funext fun s => add_assoc _ _ _)
  zero := twZero
  zero_add x := TwistedCl.ext (funext fun s => zero_add _)
  add_zero x := TwistedCl.ext (funext fun s => add_zero _)
  nsmul n x := ⟨fun s => (n : Frac d) * x.coeff s⟩
  nsmul_zero x := TwistedCl.ext (funext fun s => by
    show ((0 : ℕ) : Frac d) * x.coeff s = (twZero (d := d)).coeff s
    simp [twZero])
  nsmul_succ n x := TwistedCl.ext (funext fun s => by
    show ((n + 1 : ℕ) : Frac d) * x.coeff s = (n : Frac d) * x.coeff s + x.coeff s
    push_cast; ring)
  neg := twNeg
  sub x y := ⟨fun s => x.coeff s - y.coeff s⟩
  sub_eq_add_neg x y := TwistedCl.ext (funext fun s => sub_eq_add_neg _ _)
  zsmul n x := ⟨fun s => (n : Frac d) * x.coeff s⟩
  zsmul_zero' x := TwistedCl.ext (funext fun s => by
    show ((0 : ℤ) : Frac d) * x.coeff s = (twZero (d := d)).coeff s
    simp [twZero])
  zsmul_succ' n x := TwistedCl.ext (funext fun s => by
    show (((n + 1 : ℕ) : ℤ) : Frac d) * x.coeff s = ((n : ℤ) : Frac d) * x.coeff s + x.coeff s
    push_cast; ring)
  zsmul_neg' n x := TwistedCl.ext (funext fun s => by
    show (Int.negSucc n : Frac d) * x.coeff s = -((((n + 1 : ℕ) : ℤ) : Frac d) * x.coeff s)
    push_cast; ring)
  neg_add_cancel x := TwistedCl.ext (funext fun s => neg_add_cancel _)
  add_comm x y := TwistedCl.ext (funext fun s => add_comm _ _)
  mul := twMul
  mul_assoc := twMul_assoc
  one := twOne
  one_mul x := TwistedCl.ext (funext fun r => by
    show (twMul twOne x).coeff r = x.coeff r
    rw [twMul_coeff_def, Finset.sum_eq_single maskZero]
    · simp [twOne, twCoeff_zero_left, maskXor_zero_left]
    · intro s _ hs; simp [twOne, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)
  mul_one x := TwistedCl.ext (funext fun r => by
    show (twMul x twOne).coeff r = x.coeff r
    rw [twMul_coeff_def, Finset.sum_eq_single r]
    · simp [twOne, maskXor_self, twCoeff_zero_right]
    · intro s _ hsr
      have hne : maskXor s r ≠ maskZero := by
        intro h
        apply hsr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left, maskXor_zero_right] at this
        exact this.symm
      simp [twOne, hne]
    · intro h; exact absurd (Finset.mem_univ _) h)
  left_distrib x y z := TwistedCl.ext (funext fun r => by
    show (twMul x (twAdd y z)).coeff r = (twAdd (twMul x y) (twMul x z)).coeff r
    simp only [twMul_coeff_def, twAdd, mul_add, Finset.sum_add_distrib])
  right_distrib x y z := TwistedCl.ext (funext fun r => by
    show (twMul (twAdd x y) z).coeff r = (twAdd (twMul x z) (twMul y z)).coeff r
    simp only [twMul_coeff_def, twAdd, mul_add, add_mul, Finset.sum_add_distrib])
  zero_mul x := TwistedCl.ext (funext fun r => by
    show (twMul twZero x).coeff r = (twZero (d := d)).coeff r
    simp only [twMul_coeff_def, twZero, mul_zero, zero_mul, Finset.sum_const_zero])
  mul_zero x := TwistedCl.ext (funext fun r => by
    show (twMul x twZero).coeff r = (twZero (d := d)).coeff r
    simp only [twMul_coeff_def, twZero, mul_zero, Finset.sum_const_zero])

private lemma tw_zero_coeff (s : Mask d) : (0 : TwistedCl d).coeff s = 0 := rfl
private lemma tw_one_coeff (s : Mask d) : (1 : TwistedCl d).coeff s = if s = maskZero then 1 else 0 := rfl
private lemma tw_add_coeff (x y : TwistedCl d) (s : Mask d) : (x + y).coeff s = x.coeff s + y.coeff s := rfl
private lemma tw_mul_coeff (x y : TwistedCl d) (r : Mask d) :
    (x * y).coeff r = ∑ s : Mask d, twCoeff s (maskXor s r) * x.coeff s * y.coeff (maskXor s r) :=
  twMul_coeff_def x y r

private noncomputable instance : Algebra (Frac d) (TwistedCl d) where
  algebraMap :=
    { toFun := fun c => twSmul c (1 : TwistedCl d)
      map_one' := TwistedCl.ext (funext fun s => by simp [twSmul, tw_one_coeff])
      map_mul' := fun c₁ c₂ => TwistedCl.ext (funext fun r => by
        rw [tw_mul_coeff, Finset.sum_eq_single maskZero]
        · simp [twSmul, tw_one_coeff, twCoeff_zero_left, maskXor_zero_left]
        · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
        · intro h; exact absurd (Finset.mem_univ _) h)
      map_zero' := TwistedCl.ext (funext fun s => by simp [twSmul, tw_zero_coeff])
      map_add' := fun c₁ c₂ => TwistedCl.ext (funext fun s => by
        simp only [twSmul, tw_add_coeff, tw_one_coeff]; split_ifs <;> ring) }
  smul := twSmul
  commutes' := fun c x => TwistedCl.ext (funext fun r => by
    simp only [tw_mul_coeff]
    rw [Finset.sum_eq_single maskZero, Finset.sum_eq_single r]
    · simp [twSmul, tw_one_coeff, twCoeff_zero_left, twCoeff_zero_right,
        maskXor_zero_left, maskXor_self, mul_comm]
    · intro s _ hsr
      have hne : maskXor s r ≠ maskZero := by
        intro h; apply hsr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left, maskXor_zero_right] at this
        exact this.symm
      simp [twSmul, tw_one_coeff, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)
  smul_def' := fun c x => TwistedCl.ext (funext fun r => by
    change c * x.coeff r = (twSmul c (1 : TwistedCl d) * x).coeff r
    rw [tw_mul_coeff, Finset.sum_eq_single maskZero]
    · simp [twSmul, tw_one_coeff, twCoeff_zero_left, maskXor_zero_left]
    · intro s _ hs; simp [twSmul, tw_one_coeff, hs]
    · intro h; exact absurd (Finset.mem_univ _) h)

private lemma tw_smul_coeff (c : Frac d) (x : TwistedCl d) (s : Mask d) :
    (c • x).coeff s = c * x.coeff s := rfl

private noncomputable def twBasis (s : Mask d) : TwistedCl d :=
  ⟨fun r => if r = s then 1 else 0⟩

private lemma twBasis_mul (s t : Mask d) :
    twBasis s * twBasis t = twCoeff s t • twBasis (maskXor s t) := by
  apply TwistedCl.ext; funext r
  rw [tw_mul_coeff, Finset.sum_eq_single s]
  · by_cases hr : r = maskXor s t
    · subst hr
      have h1 : maskXor s (maskXor s t) = t := by
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
      simp [twBasis, tw_smul_coeff, h1]
    · have hne : maskXor s r ≠ t := by
        intro h; apply hr
        have := congrArg (maskXor s) h
        rw [← maskXor_assoc, maskXor_self, maskXor_zero_left] at this
        exact this
      simp [twBasis, tw_smul_coeff, hr, hne]
  · intro u _ hus; simp [twBasis, hus]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma twBasis_zero : twBasis (maskZero (d := d)) = 1 := rfl

private lemma twCoeff_single_self (i : Fin d) :
    twCoeff (maskSingle i) (maskSingle i) = aGen i := by
  have hs : signFactor (maskSingle i) (maskSingle i) = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; obtain ⟨hlt, h1, h2⟩ := h; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    · rfl
  have hd : diagFactor (maskSingle i) (maskSingle i) = aGen i := by
    rw [diagFactor, Finset.prod_eq_single i]
    · simp [maskSingle]
    · intro j _ hji; simp [maskSingle, hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [twCoeff, hs, hd, one_mul]

private lemma twCoeff_single_lt {i j : Fin d} (hij : i < j) :
    twCoeff (maskSingle i) (maskSingle j) = 1 := by
  have hs : signFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun p _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; obtain ⟨hlt, h1, h2⟩ := h; rw [h1, h2] at hlt; exact lt_asymm hij hlt
    · rfl
  have hd : diagFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun m _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; exact hij.ne (h.1.symm.trans h.2)
    · rfl
  rw [twCoeff, hs, hd, one_mul]

private lemma twCoeff_single_gt {i j : Fin d} (hji : j < i) :
    twCoeff (maskSingle i) (maskSingle j) = -1 := by
  have hs : signFactor (maskSingle i) (maskSingle j) = -1 := by
    rw [signFactor, Finset.prod_eq_single (i, j)]
    · simp [maskSingle, hji]
    · intro p _ hp
      simp only [maskSingle, decide_eq_true_eq]
      split_ifs with h
      · exfalso; exact hp (Prod.ext h.2.1 h.2.2)
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd : diagFactor (maskSingle i) (maskSingle j) = 1 := by
    refine Finset.prod_eq_one fun m _ => ?_
    simp only [maskSingle, decide_eq_true_eq]
    split_ifs with h
    · exfalso; exact hji.ne' (h.1.symm.trans h.2)
    · rfl
  rw [twCoeff, hs, hd, mul_one]

/- --- NoZeroDivisors on TwistedCl via Doubled Valuation --- -/

private def maskVec (s : Mask d) : Γ d := toLex (fun i : Fin d => if s i then (1 : ℤ) else 0)

private lemma ordK_twCoeff (s t : Mask d) :
    ordK (twCoeff s t) = toLex (fun i : Fin d => if s i = true ∧ t i = true then (1 : ℤ) else 0) := by
  rw [twCoeff, ordK_mul (signFactor_ne_zero s t) (diagFactor_ne_zero s t)]
  have hs_ord : ordK (signFactor s t) = 0 := by
    rw [signFactor, ordK_prod Finset.univ _ (fun _ _ => by
      split_ifs; exacts [neg_ne_zero.mpr one_ne_zero, one_ne_zero])]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs
    · exact ordK_neg_one
    · exact ordK_one
  rw [hs_ord, zero_add, diagFactor, ordK_prod Finset.univ _ (fun i _ => by
    split_ifs; exacts [aGen_ne_zero i, one_ne_zero])]
  apply ofLex.injective
  ext j
  rw [ofLex_finset_sum, Finset.sum_apply, ofLex_toLex]
  rw [Finset.sum_eq_single j]
  · split_ifs with h
    · rw [ordK_aGen]; simp [basisVec]
    · rw [ordK_one]; rfl
  · intro i _ hij
    split_ifs with h
    · rw [ordK_aGen]; simp [basisVec, hij.symm]
    · rw [ordK_one]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma doubled_valuation_add (s t : Mask d) :
    2 • ordK (twCoeff s t) + maskVec (maskXor s t) = maskVec s + maskVec t := by
  apply ofLex.injective
  ext i
  rw [ordK_twCoeff]
  change 2 * (if s i = true ∧ t i = true then (1 : ℤ) else 0) +
      (if xor (s i) (t i) = true then (1 : ℤ) else 0) =
    (if s i = true then (1 : ℤ) else 0) + (if t i = true then (1 : ℤ) else 0)
  cases s i <;> cases t i <;> norm_num

private noncomputable def dblVal (x : TwistedCl d) (s : Mask d) : Γ d :=
  2 • ordK (x.coeff s) + maskVec s

private lemma par_dblVal (x : TwistedCl d) (s : Mask d) :
    par (dblVal x s) = fun i => if s i then (1 : ZMod 2) else 0 := by
  rw [dblVal, par_add, par_two_smul, zero_add]
  ext i
  simp only [par, maskVec, ofLex_toLex]
  cases s i <;> simp

private lemma dblVal_inj (x : TwistedCl d) {s₁ s₂ : Mask d} (h : dblVal x s₁ = dblVal x s₂) :
    s₁ = s₂ := by
  have hp := congrArg par h
  rw [par_dblVal, par_dblVal] at hp
  funext i
  have hi := congrFun hp i
  cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp [h1, h2] at hi ⊢

private lemma twistedCl_mul_ne_zero {x y : TwistedCl d} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 := by
  classical
  let sx := Finset.univ.filter (fun s : Mask d => x.coeff s ≠ 0)
  let sy := Finset.univ.filter (fun t : Mask d => y.coeff t ≠ 0)
  have hsx : sx.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx; apply TwistedCl.ext; funext s
    by_contra hc
    have : s ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    rw [h] at this; exact Finset.notMem_empty s this
  have hsy : sy.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hy; apply TwistedCl.ext; funext t
    by_contra hc
    have : t ∈ sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    rw [h] at this; exact Finset.notMem_empty t this
  obtain ⟨s₀, hs₀, hminx⟩ := Finset.exists_min_image sx (dblVal x) hsx
  obtain ⟨t₀, ht₀, hminy⟩ := Finset.exists_min_image sy (dblVal y) hsy
  have hxs₀ : x.coeff s₀ ≠ 0 := (Finset.mem_filter.mp hs₀).2
  have hyt₀ : y.coeff t₀ ≠ 0 := (Finset.mem_filter.mp ht₀).2
  let r₀ : Mask d := maskXor s₀ t₀
  have hterm_val : ∀ s : Mask d,
      x.coeff s ≠ 0 → y.coeff (maskXor s r₀) ≠ 0 →
      2 • ordK (twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) + maskVec r₀ =
        dblVal x s + dblVal y (maskXor s r₀) := by
    intro s hxs hys
    have hmul_ne : twCoeff s (maskXor s r₀) * x.coeff s ≠ 0 :=
      mul_ne_zero (twCoeff_ne_zero _ _) hxs
    rw [ordK_mul hmul_ne hys, ordK_mul (twCoeff_ne_zero _ _) hxs]
    have hxor_eq : maskXor s (maskXor s r₀) = r₀ := by
      rw [← maskXor_assoc, maskXor_self, maskXor_zero_left]
    calc 2 • (ordK (twCoeff s (maskXor s r₀)) + ordK (x.coeff s) + ordK (y.coeff (maskXor s r₀))) +
            maskVec r₀
        = (2 • ordK (twCoeff s (maskXor s r₀)) + maskVec (maskXor s (maskXor s r₀))) +
            2 • ordK (x.coeff s) + 2 • ordK (y.coeff (maskXor s r₀)) := by
          rw [hxor_eq, nsmul_add, nsmul_add]; abel
      _ = (maskVec s + maskVec (maskXor s r₀)) +
            2 • ordK (x.coeff s) + 2 • ordK (y.coeff (maskXor s r₀)) := by
          rw [doubled_valuation_add]
      _ = dblVal x s + dblVal y (maskXor s r₀) := by
          simp only [dblVal]; abel
  have hr₀_s₀ : maskXor s₀ r₀ = t₀ := by
    simp only [r₀, ← maskXor_assoc, maskXor_self, maskXor_zero_left]
  have hterm_s₀_ne : twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (twCoeff_ne_zero _ _) hxs₀) (by rw [hr₀_s₀]; exact hyt₀)
  have hstrict : ∀ s : Mask d, s ≠ s₀ →
      let term := twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)
      term ≠ 0 →
      ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) < ordK term := by
    intro s hne term hterm
    have hxs : x.coeff s ≠ 0 := fun h0 => hterm (by simp [term, h0])
    have hys : y.coeff (maskXor s r₀) ≠ 0 := fun h0 => hterm (by simp [term, h0])
    have hs_mem : s ∈ sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs⟩
    have ht_mem : maskXor s r₀ ∈ sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hys⟩
    have hlt_x : dblVal x s₀ < dblVal x s :=
      lt_of_le_of_ne (hminx s hs_mem) (fun h => hne (dblVal_inj x h).symm)
    have hle_y : dblVal y (maskXor s₀ r₀) ≤ dblVal y (maskXor s r₀) := by
      rw [hr₀_s₀]; exact hminy _ ht_mem
    have hlt_sum : dblVal x s₀ + dblVal y (maskXor s₀ r₀) < dblVal x s + dblVal y (maskXor s r₀) :=
      add_lt_add_of_lt_of_le hlt_x hle_y
    rw [← hterm_val s₀ hxs₀ (by rw [hr₀_s₀]; exact hyt₀), ← hterm_val s hxs hys] at hlt_sum
    have h2lt : 2 • ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) <
        2 • ordK term := lt_of_add_lt_add_right hlt_sum
    by_contra hnot
    have hge : ordK term ≤ ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) :=
      le_of_not_gt hnot
    have h2ge : 2 • ordK term ≤ 2 • ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀)) :=
      nsmul_le_nsmul_right hge 2
    exact not_lt_of_ge h2ge h2lt
  intro hxy0
  have hcoeff0 : (toH ((x * y).coeff r₀)).coeff
      (ordK (twCoeff s₀ (maskXor s₀ r₀) * x.coeff s₀ * y.coeff (maskXor s₀ r₀))) = 0 := by
    rw [hxy0, tw_zero_coeff, map_zero]; simp
  rw [tw_mul_coeff] at hcoeff0
  have hsum_coe : toH (∑ s : Mask d, twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) =
      ∑ s : Mask d, toH (twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀)) :=
    map_sum toH _ _
  rw [hsum_coe, hahn_coeff_sum, Finset.sum_eq_single s₀] at hcoeff0
  · dsimp only [ordK] at hcoeff0
    rw [← HahnSeries.leadingCoeff_eq] at hcoeff0
    exact (HahnSeries.leadingCoeff_ne_zero.mpr (toH_ne_zero hterm_s₀_ne)) hcoeff0
  · intro s _ hne
    by_cases hterm : twCoeff s (maskXor s r₀) * x.coeff s * y.coeff (maskXor s r₀) = 0
    · simp [hterm]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (hstrict s hne hterm)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma twistedCl_noZeroDivisors : NoZeroDivisors (TwistedCl d) :=
  ⟨fun {x y} hxy => by
    by_contra h
    push Not at h
    exact twistedCl_mul_ne_zero h.1 h.2 hxy⟩

/- --- Lift of CliffordAlgebra to TwistedCl and Left Inverse --- -/

private noncomputable def twIota : (Fin d → Frac d) →ₗ[Frac d] TwistedCl d where
  toFun v := ∑ i : Fin d, v i • twBasis (maskSingle i)
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma twIota_mul_self (v : Fin d → Frac d) :
    twIota v * twIota v =
      algebraMap (Frac d) (TwistedCl d) (QuadraticMap.weightedSumSquares (Frac d) aGen v) := by
  have hQ : QuadraticMap.weightedSumSquares (Frac d) aGen v = ∑ i : Fin d, aGen i * v i ^ 2 := by
    simp [QuadraticMap.weightedSumSquares_apply, sq, mul_comm]
  rw [hQ]
  simp only [twIota, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let F : Fin d → Fin d → TwistedCl d := fun i j =>
    (v i * v j * twCoeff (maskSingle i) (maskSingle j)) •
      twBasis (maskXor (maskSingle i) (maskSingle j))
  have hterm : ∀ i j : Fin d,
      (v i • twBasis (maskSingle i)) * (v j • twBasis (maskSingle j)) = F i j := by
    intro i j
    simp only [F]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, twBasis_mul, smul_smul, smul_smul, mul_assoc]
  simp_rw [hterm]
  have h2ne : (2 : Frac d) ≠ 0 := by norm_num
  let S : TwistedCl d := ∑ i : Fin d, ∑ j : Fin d, F i j
  let R : TwistedCl d := algebraMap (Frac d) (TwistedCl d) (∑ i : Fin d, aGen i * v i ^ 2)
  change S = R
  have h2S : (2 : Frac d) • S = (2 : Frac d) • R := by
    have hadd : (2 : Frac d) • S = S + S := by rw [two_smul]
    rw [hadd]
    have hswap : S = ∑ i : Fin d, ∑ j : Fin d, F j i := Finset.sum_comm
    calc S + S
        = (∑ i : Fin d, ∑ j : Fin d, F i j) + (∑ i : Fin d, ∑ j : Fin d, F j i) := by
          conv_rhs => rw [← hswap]
      _ = ∑ i : Fin d, ∑ j : Fin d, (F i j + F j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin d, (2 : Frac d) • ((aGen i * v i ^ 2) • (1 : TwistedCl d)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [F, twCoeff_single_self, maskXor_self, twBasis_zero, ← add_smul, smul_smul]
            congr 1; ring
          · intro j _ hji
            simp only [F]
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · rw [twCoeff_single_gt hlt, twCoeff_single_lt hlt,
                maskXor_comm (maskSingle j) (maskSingle i), ← add_smul]
              have h0 : v i * v j * -1 + v j * v i * 1 = 0 := by ring
              rw [h0, zero_smul]
            · rw [twCoeff_single_lt hgt, twCoeff_single_gt hgt,
                maskXor_comm (maskSingle j) (maskSingle i), ← add_smul]
              have h0 : v i * v j * 1 + v j * v i * -1 = 0 := by ring
              rw [h0, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (2 : Frac d) • R := by
          rw [← Finset.smul_sum]
          congr 1
          simp only [R, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.algebraMap_eq_smul_one]
  calc S = (2 : Frac d)⁻¹ • ((2 : Frac d) • S) := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    _ = (2 : Frac d)⁻¹ • ((2 : Frac d) • R) := by rw [h2S]
    _ = R := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]

private noncomputable abbrev QGen (d : ℕ) : QuadraticForm (Frac d) (Fin d → Frac d) :=
  QuadraticMap.weightedSumSquares (Frac d) (aGen (d := d))

private noncomputable def phiCl :
    CliffordAlgebra (QGen d) →ₐ[Frac d] TwistedCl d :=
  CliffordAlgebra.lift (QGen d) ⟨twIota, twIota_mul_self⟩

private noncomputable def clGen (i : Fin d) :
    CliffordAlgebra (QGen d) :=
  CliffordAlgebra.ι (QGen d) (Pi.single i 1)

private lemma clGen_mul_self (i : Fin d) :
    clGen i * clGen i = algebraMap (Frac d) _ (aGen i) := by
  dsimp [clGen]
  rw [CliffordAlgebra.ι_sq_scalar]
  congr 1
  rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma clGen_anticomm {i j : Fin d} (hij : i ≠ j) :
    clGen i * clGen j = - (clGen j * clGen i) := by
  dsimp [clGen]
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := QGen d)
    (Pi.single i 1) (Pi.single j 1)
  have hpol : QuadraticMap.polar (QGen d)
      (Pi.single i 1) (Pi.single j 1) = 0 := by
    simp only [QuadraticMap.polar, QGen, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [hpol, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private noncomputable def clListProd (L : List (Fin d)) :
    CliffordAlgebra (QGen d) :=
  L.foldr (fun i acc => clGen i * acc) 1

private def maskOfList (L : List (Fin d)) : Mask d :=
  fun i => decide (i ∈ L)

private lemma eq_of_pairwise_lt_mem {α : Type*} [LinearOrder α] :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: t₂, _, _, hmem => by
    have := (hmem b).mpr List.mem_cons_self
    simp at this
  | a :: t₁, [], _, _, hmem => by
    have := (hmem a).mp List.mem_cons_self
    simp at this
  | a :: t₁, b :: t₂, h₁, h₂, hmem => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha₂
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (h₂.1 a ha₂)
      · rfl
      · exfalso
        rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb₁
        · exact lt_irrefl _ hgt
        · exact lt_asymm hgt (h₁.1 b hb₁)
    subst hab
    congr 1
    refine eq_of_pairwise_lt_mem h₁.2 h₂.2 (fun x => ?_)
    constructor
    · intro hx
      have hxa : x ≠ a := ne_of_gt (h₁.1 x hx)
      exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hxa
    · intro hx
      have hxa : x ≠ a := ne_of_gt (h₂.1 x hx)
      exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hxa

private lemma filter_finRange_eq {L : List (Fin d)} (hL : L.Pairwise (· < ·)) :
    (List.finRange d).filter (fun i => maskOfList L i) = L := by
  exact eq_of_pairwise_lt_mem ((List.pairwise_lt_finRange d).filter _) hL (fun x => by
    simp [maskOfList])

private lemma maskOfList_filter (s : Mask d) :
    maskOfList ((List.finRange d).filter (fun i => s i)) = s := by
  funext i
  simp [maskOfList]

private noncomputable def clBasis (s : Mask d) :
    CliffordAlgebra (QGen d) :=
  clListProd ((List.finRange d).filter (fun i => s i))

private lemma twCoeff_single_mask (i : Fin d) (s : Mask d) :
    twCoeff (maskSingle i) s =
      (∏ j : Fin d, if j < i ∧ s j = true then (-1 : Frac d) else 1) *
        (if s i = true then aGen i else 1) := by
  rw [twCoeff]
  congr 1
  · rw [signFactor]
    rw [Fintype.prod_prod_type, Finset.prod_eq_single i]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [maskSingle]
    · intro k _ hki
      refine Finset.prod_eq_one fun j _ => ?_
      simp [maskSingle, hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [diagFactor, Finset.prod_eq_single i]
    · simp [maskSingle]
    · intro k _ hki; simp [maskSingle, hki]
    · intro h; exact absurd (Finset.mem_univ i) h

private lemma clGen_mul_clListProd (i : Fin d) :
    ∀ (L : List (Fin d)), L.Pairwise (· < ·) →
      clGen i * clListProd L =
        twCoeff (maskSingle i) (maskOfList L) • clBasis (maskXor (maskSingle i) (maskOfList L)) := by
  intro L
  induction L with
  | nil =>
    intro _
    have hmask : maskOfList ([] : List (Fin d)) = maskZero := by funext j; simp [maskOfList, maskZero]
    rw [hmask, twCoeff_zero_right, one_smul, maskXor_zero_right]
    have hfilt : (List.finRange d).filter (fun j => maskSingle i j) = [i] := by
      have := filter_finRange_eq (L := [i]) (List.pairwise_singleton _ _)
      simpa [maskOfList, maskSingle] using this
    simp [clListProd, clBasis, hfilt]
  | cons a t ih =>
    intro hpair
    rw [List.pairwise_cons] at hpair
    obtain ⟨hat, ht⟩ := hpair
    have hcl_cons : clListProd (a :: t) = clGen a * clListProd t := rfl
    rw [hcl_cons]
    have hcoeff_split : ∀ (u : Mask d), u a = false →
        twCoeff (maskSingle i) (fun j => decide (j = a) || u j) =
          (if a < i then (-1 : Frac d) else 1) * (if i = a then aGen i else 1) *
            twCoeff (maskSingle i) u := by
      intro u hua
      rw [twCoeff_single_mask, twCoeff_single_mask]
      have hprod_split :
          (∏ j : Fin d, if j < i ∧ (decide (j = a) || u j) = true then (-1 : Frac d) else 1) =
            (if a < i then (-1 : Frac d) else 1) *
              (∏ j : Fin d, if j < i ∧ u j = true then (-1 : Frac d) else 1) := by
        rw [← Finset.mul_prod_erase (s := Finset.univ)
          (f := fun j => if j < i ∧ (decide (j = a) || u j) = true then (-1 : Frac d) else 1) (Finset.mem_univ a)]
        rw [← Finset.mul_prod_erase (s := Finset.univ)
          (f := fun j => if j < i ∧ u j = true then (-1 : Frac d) else 1) (Finset.mem_univ a)]
        simp only [hua, Bool.or_false, decide_true, and_true, Bool.false_eq_true, and_false,
          ↓reduceIte, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hja : j ≠ a := (Finset.mem_erase.mp hj).1
        simp [hja]
      have hdiag_split :
          (if (decide (i = a) || u i) = true then aGen i else 1) =
            (if i = a then aGen i else 1) * (if u i = true then aGen i else 1) := by
        by_cases hia : i = a
        · subst hia; simp [hua]
        · simp [hia]
      rw [hprod_split, hdiag_split]
      ring
    have ha_not_in : maskOfList t a = false := by
      simp only [maskOfList, decide_eq_false_iff_not]
      intro hmem
      exact lt_irrefl a (hat a hmem)
    have hmask_cons : maskOfList (a :: t) = fun j => decide (j = a) || maskOfList t j := by
      funext j
      simp [maskOfList]
    rw [hmask_cons, hcoeff_split (maskOfList t) ha_not_in]
    rcases lt_trichotomy i a with hlt | rfl | hgt
    · have hia : i ≠ a := ne_of_lt hlt
      have hnotgt : ¬ (a < i) := not_lt.mpr (le_of_lt hlt)
      have hnot_mem : ∀ j ∈ a :: t, i < j := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hjt
        · exact hlt
        · exact lt_trans hlt (hat j hjt)
      have hpair_it : (i :: a :: t).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨hnot_mem, List.pairwise_cons.mpr ⟨hat, ht⟩⟩
      have hcoeff_t : twCoeff (maskSingle i) (maskOfList t) = 1 := by
        rw [twCoeff_single_mask]
        have h1 : (∏ j : Fin d, if j < i ∧ maskOfList t j = true then (-1 : Frac d) else 1) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          split_ifs with h
          · exfalso
            have hj : j ∈ t := by simpa [maskOfList] using h.2
            exact lt_asymm h.1 (lt_trans hlt (hat j hj))
          · rfl
        have h2 : maskOfList t i = false := by
          simp only [maskOfList, decide_eq_false_iff_not]
          intro hmem; exact lt_asymm hlt (hat i hmem)
        simp [h1, h2]
      have hxor_eq : maskXor (maskSingle i) (fun j => decide (j = a) || maskOfList t j) =
          maskOfList (i :: a :: t) := by
        funext j
        by_cases hji : j = i
        · subst hji
          have hnt : j ∉ t := fun hm => lt_asymm hlt (hat j hm)
          simp [maskXor, maskSingle, hia, maskOfList, hnt]
        · simp [maskXor, maskSingle, hji, maskOfList]
      rw [if_neg hnotgt, if_neg hia, hcoeff_t, one_mul, one_mul, one_smul, hxor_eq,
        clBasis, filter_finRange_eq hpair_it]
      rfl
    · have hnotlt : ¬ (i < i) := lt_irrefl i
      have hcoeff_t : twCoeff (maskSingle i) (maskOfList t) = 1 := by
        rw [twCoeff_single_mask]
        have h1 : (∏ j : Fin d, if j < i ∧ maskOfList t j = true then (-1 : Frac d) else 1) = 1 := by
          refine Finset.prod_eq_one fun j _ => ?_
          split_ifs with h
          · exfalso
            have hj : j ∈ t := by simpa [maskOfList] using h.2
            exact lt_asymm h.1 (hat j hj)
          · rfl
        simp [h1, ha_not_in]
      have hxor_eq : maskXor (maskSingle i) (fun j => decide (j = i) || maskOfList t j) =
          maskOfList t := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [maskXor, maskSingle, ha_not_in]
        · simp [maskXor, maskSingle, hji]
      rw [if_neg hnotlt, if_pos rfl, hcoeff_t, one_mul, mul_one, hxor_eq,
        clBasis, filter_finRange_eq ht, ← mul_assoc, clGen_mul_self, Algebra.smul_def]
    · have hia : i ≠ a := ne_of_gt hgt
      rw [if_pos hgt, if_neg hia, mul_one, ← mul_assoc, clGen_anticomm hia, neg_mul,
        mul_assoc, ih ht, mul_smul_comm, ← neg_smul, neg_one_mul]
      congr 1
      have hfilt_t : ∃ L', L' = (List.finRange d).filter (fun j => maskXor (maskSingle i) (maskOfList t) j) ∧
          L'.Pairwise (· < ·) ∧ ∀ j ∈ L', a < j := by
        refine ⟨_, rfl, (List.pairwise_lt_finRange d).filter _, fun j hj => ?_⟩
        have hj' : maskXor (maskSingle i) (maskOfList t) j = true := (List.mem_filter.mp hj).2
        by_cases hji : j = i
        · subst hji; exact hgt
        · simp only [maskXor, maskSingle, decide_eq_false hji, Bool.false_xor,
            maskOfList, decide_eq_true_eq] at hj'
          exact hat j hj'
      obtain ⟨L', hL'_eq, hL'_pair, hL'_gt⟩ := hfilt_t
      have haL'_pair : (a :: L').Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hL'_gt, hL'_pair⟩
      have hmask_aL' : maskOfList (a :: L') =
          maskXor (maskSingle i) (fun j => decide (j = a) || maskOfList t j) := by
        funext j
        by_cases hja : j = a
        · subst hja
          have hna : j ∉ L' := fun h => lt_irrefl j (hL'_gt j h)
          simp [maskOfList, maskXor, maskSingle, hia.symm, hna]
        · have hjL' : decide (j ∈ L') = maskXor (maskSingle i) (maskOfList t) j := by
            rw [hL'_eq]; simp
          simp [maskOfList, hja, hjL', maskXor, maskSingle]
      rw [← hmask_aL', clBasis, clBasis, filter_finRange_eq haL'_pair, ← hL'_eq]
      rfl

private lemma clGen_mul_clBasis (i : Fin d) (s : Mask d) :
    clGen i * clBasis s =
      twCoeff (maskSingle i) s • clBasis (maskXor (maskSingle i) s) := by
  have h := clGen_mul_clListProd i ((List.finRange d).filter (fun j => s j))
    ((List.pairwise_lt_finRange d).filter _)
  simpa only [clBasis, maskOfList_filter] using h

private noncomputable def psiCl :
    TwistedCl d →ₗ[Frac d] CliffordAlgebra (QGen d) where
  toFun x := ∑ s : Mask d, x.coeff s • clBasis s
  map_add' x y := by simp only [tw_add_coeff, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [tw_smul_coeff, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma psiCl_twBasis (s : Mask d) : psiCl (twBasis s) = clBasis s := by
  dsimp [psiCl]
  rw [Finset.sum_eq_single s]
  · simp [twBasis]
  · intro t _ hts; simp [twBasis, hts]
  · intro h; exact absurd (Finset.mem_univ s) h

private lemma psiCl_one : psiCl (1 : TwistedCl d) = 1 := by
  rw [← twBasis_zero, psiCl_twBasis]
  have hfilt : (List.finRange d).filter (fun j => maskZero (d := d) j) = [] := by
    simp [maskZero]
  simp [clBasis, hfilt, clListProd]

private lemma tw_eq_sum_basis (x : TwistedCl d) :
    x = ∑ s : Mask d, x.coeff s • twBasis s := by
  apply TwistedCl.ext; funext r
  have hsum : ∀ (S : Finset (Mask d)) (f : Mask d → TwistedCl d),
      (∑ s ∈ S, f s).coeff r = ∑ s ∈ S, (f s).coeff r := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tw_add_coeff, ih]
  rw [hsum, Finset.sum_eq_single r]
  · simp [tw_smul_coeff, twBasis]
  · intro s _ hsr; simp [tw_smul_coeff, twBasis, hsr.symm]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma iota_mul_psiCl (v : Fin d → Frac d) (y : TwistedCl d) :
    CliffordAlgebra.ι (QGen d) v * psiCl y = psiCl (twIota v * y) := by
  have hv : v = ∑ i : Fin d, v i • (Pi.single i (1 : Frac d)) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hy : y = ∑ s : Mask d, y.coeff s • twBasis s := tw_eq_sum_basis y
  calc CliffordAlgebra.ι (QGen d) v * psiCl y
      = CliffordAlgebra.ι (QGen d) (∑ i : Fin d, v i • Pi.single i (1 : Frac d)) *
          psiCl (∑ s : Mask d, y.coeff s • twBasis s) := by rw [← hv, ← hy]
    _ = ∑ i : Fin d, ∑ s : Mask d, v i • y.coeff s • (clGen i * clBasis s) := by
          rw [map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_smul, Algebra.mul_smul_comm, psiCl_twBasis]
          rfl
    _ = ∑ i : Fin d, ∑ s : Mask d,
          psiCl ((v i • twBasis (maskSingle i)) * (y.coeff s • twBasis s)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
          rw [clGen_mul_clBasis, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, twBasis_mul,
            map_smul, map_smul, map_smul, psiCl_twBasis]
    _ = psiCl (twIota v * y) := by
          conv_rhs => rw [hy]
          simp only [twIota, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum, map_sum]
          exact Finset.sum_comm

private lemma mul_psiCl_eq (z : CliffordAlgebra (QGen d)) :
    ∀ y : TwistedCl d, z * psiCl y = psiCl (phiCl z * y) := by
  induction z using CliffordAlgebra.induction with
  | algebraMap r =>
    intro y
    rw [AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | ι v =>
    intro y
    have hphi : phiCl (CliffordAlgebra.ι (QGen d) v) = twIota v := CliffordAlgebra.lift_ι_apply _ _ v
    rw [hphi]
    exact iota_mul_psiCl v y
  | add x₁ x₂ ih₁ ih₂ =>
    intro y
    rw [add_mul, map_add, add_mul, map_add, ih₁ y, ih₂ y]
  | mul x₁ x₂ ih₁ ih₂ =>
    intro y
    rw [mul_assoc, ih₂ y, ih₁ (phiCl x₂ * y), map_mul phiCl, mul_assoc]

private lemma phiCl_injective : Function.Injective (phiCl (d := d)) := by
  intro x y h
  have hx := mul_psiCl_eq x 1
  have hy := mul_psiCl_eq y 1
  rw [psiCl_one, mul_one, mul_one] at hx hy
  rw [hx, hy, h]

private lemma clifford_noZeroDivisors :
    NoZeroDivisors (CliffordAlgebra (QGen d)) :=
  haveI := twistedCl_noZeroDivisors (d := d)
  Function.Injective.noZeroDivisors phiCl phiCl_injective (map_zero _) (map_mul _)

private lemma cliffordEven_noZeroDivisors :
    NoZeroDivisors (CliffordAlgebra.even (QGen d)) :=
  haveI := clifford_noZeroDivisors (d := d)
  Function.Injective.noZeroDivisors (Subalgebra.val _) Subtype.val_injective (map_zero _) (map_mul _)

end GenericClifford

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H1

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1.H1 := by
  intro n _
  exact OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H1.cliffordEven_noZeroDivisors (d := 2 * n + 1)
