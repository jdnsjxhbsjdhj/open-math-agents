import OMAStatements.S_mo_294772
import Mathlib.Init

/-!
# First-Principles Proof for mo-294772:
# Skyscraper sheaf on a stack associated to a singular surface

Zero-`Classical.choice` proof of `OMA.S_mo_294772.main`.
-/

open OMA.S_mo_294772

namespace OMA.P_mo_294772

/-! ## Section 1: Field & Polynomial Algebra Helpers -/

private theorem k_add_zero (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem k_neg_add (K : FieldData) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem k_neg_zero (K : FieldData) : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero
  rw [K.zero_add] at h
  exact h

private theorem k_neg_neg (K : FieldData) (a : K.Carrier) : K.neg (K.neg a) = a := by
  have h2 := congrArg (fun t => K.add (K.neg (K.neg a)) t) (k_neg_add K a)
  rw [← K.add_assoc, k_neg_add, K.zero_add, k_add_zero] at h2
  exact h2.symm

private theorem k_mul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun t => K.add t (K.neg (K.mul a K.zero))) h1
  rw [K.add_assoc, K.add_neg, k_add_zero] at h2
  exact h2

private theorem k_zero_mul (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private theorem k_mul_neg (K : FieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul a (K.neg b)) = K.zero := by
    rw [← K.left_distrib, K.add_neg, k_mul_zero]
  have h2 := congrArg (fun t => K.add (K.neg (K.mul a b)) t) h
  rw [← K.add_assoc, k_neg_add, K.zero_add, k_add_zero] at h2
  exact h2

private theorem k_neg_mul (K : FieldData) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

private theorem k_neg_add_distrib (K : FieldData) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
    rw [K.add_assoc a b, ← K.add_assoc b (K.neg a), K.add_comm b (K.neg a),
        K.add_assoc (K.neg a) b, K.add_neg, k_add_zero, K.add_neg]
  have h2 := congrArg (fun t => K.add (K.neg (K.add a b)) t) h
  rw [← K.add_assoc, k_neg_add, K.zero_add, k_add_zero] at h2
  exact h2.symm

private theorem k_eq_of_add_neg_zero (K : FieldData) {a b : K.Carrier}
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h2 := congrArg (fun t => K.add t b) h
  rw [K.add_assoc, k_neg_add, k_add_zero, K.zero_add] at h2
  exact h2

private theorem k_neg_eq_of_add_zero (K : FieldData) {a b : K.Carrier}
    (h : K.add a b = K.zero) : K.neg a = b := by
  have h2 := congrArg (fun t => K.add (K.neg a) t) h
  rw [← K.add_assoc, k_neg_add, K.zero_add, k_add_zero] at h2
  exact h2.symm

private theorem finSum_zero (K : FieldData) (n : Nat) (f : Nat → K.Carrier)
    (hf : ∀ k, k < n → f k = K.zero) : finSum K n f = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add (finSum K n f) (f n) = K.zero
    rw [ih (fun k hk => hf k (by omega)), hf n (by omega), K.zero_add]

private theorem finSum_single (K : FieldData) (n k0 : Nat) (hk0 : k0 < n) (f : Nat → K.Carrier)
    (hf : ∀ k, k < n → k ≠ k0 → f k = K.zero) : finSum K n f = f k0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change K.add (finSum K n f) (f n) = f k0
    by_cases h : k0 = n
    · subst h
      rw [finSum_zero K k0 f (fun k hk => hf k (by omega) (by omega)), K.zero_add]
    · rw [ih (by omega) (fun k hk hne => hf k (by omega) hne),
          hf n (by omega) (by omega), k_add_zero]

private theorem poly2_ext {K : FieldData} {f g : Poly2 K}
    (h : ∀ i j, f.coeff i j = g.coeff i j) : f = g := by
  cases f; cases g
  simp only [Poly2.mk.injEq]
  funext i j
  exact h i j

private theorem evenPoly_ext {K : FieldData} {f g : EvenPoly K}
    (h : ∀ i j, f.1.coeff i j = g.1.coeff i j) : f = g :=
  Subtype.ext (poly2_ext h)

private theorem oddPoly_ext {K : FieldData} {f g : OddPoly K}
    (h : ∀ i j, f.1.coeff i j = g.1.coeff i j) : f = g :=
  Subtype.ext (poly2_ext h)

private def poly2Monomial (K : FieldData) (a b : Nat) (c : K.Carrier) : Poly2 K where
  coeff i j := if i = a ∧ j = b then c else K.zero
  supp := ⟨a + b, fun i j hij => by
    have h : ¬ (i = a ∧ j = b) := by omega
    simp [h]⟩

private theorem poly2Mul_monomial (K : FieldData) (a b : Nat) (c : K.Carrier) (f : Poly2 K)
    (i j : Nat) :
    (poly2Mul K (poly2Monomial K a b c) f).coeff i j =
      if a ≤ i ∧ b ≤ j then K.mul c (f.coeff (i - a) (j - b)) else K.zero := by
  change finSum K (i + 1) (fun p =>
    finSum K (j + 1) (fun q =>
      K.mul (if p = a ∧ q = b then c else K.zero) (f.coeff (i - p) (j - q)))) = _
  by_cases h : a ≤ i ∧ b ≤ j
  · simp only [h]
    rw [finSum_single K (i + 1) a (by omega)]
    · rw [finSum_single K (j + 1) b (by omega)]
      · simp
      · intro q hq hne
        simp [hne, k_zero_mul]
    · intro p hp hne
      apply finSum_zero
      intro q _
      have : ¬ (p = a ∧ q = b) := fun h' => hne h'.1
      simp [this, k_zero_mul]
  · simp only [h, ↓reduceIte]
    apply finSum_zero
    intro p hp
    apply finSum_zero
    intro q hq
    have hne : ¬ (p = a ∧ q = b) := by omega
    simp [hne, k_zero_mul]

/-! ## Section 2: 1-Periodic Resolution of `M = K[x, y]_{odd}` & Ungraded Obstruction (Part 1) -/

private def mulXEven (K : FieldData) (f : EvenPoly K) : OddPoly K :=
  ⟨poly2MulX K f.1, fun i j hij => by
    cases i with
    | zero => rfl
    | succ i' => exact f.2 i' j (by omega)⟩

private def mulYEven (K : FieldData) (f : EvenPoly K) : OddPoly K :=
  ⟨poly2MulY K f.1, fun i j hij => by
    cases j with
    | zero => rfl
    | succ j' => exact f.2 i j' (by omega)⟩

private def mulXOdd (K : FieldData) (f : OddPoly K) : EvenPoly K :=
  ⟨poly2MulX K f.1, fun i j hij => by
    cases i with
    | zero => rfl
    | succ i' => exact f.2 i' j (by omega)⟩

private def mulYOdd (K : FieldData) (f : OddPoly K) : EvenPoly K :=
  ⟨poly2MulY K f.1, fun i j hij => by
    cases j with
    | zero => rfl
    | succ j' => exact f.2 i j' (by omega)⟩

private def evenNeg (K : FieldData) (f : EvenPoly K) : EvenPoly K :=
  ⟨poly2Neg K f.1, fun i j hij => by
    change K.neg (f.1.coeff i j) = K.zero
    rw [f.2 i j hij, k_neg_zero]⟩

private def oddAdd (K : FieldData) (f g : OddPoly K) : OddPoly K :=
  ⟨poly2Add K f.1 g.1, fun i j hij => by
    change K.add (f.1.coeff i j) (g.1.coeff i j) = K.zero
    rw [f.2 i j hij, g.2 i j hij, K.zero_add]⟩

private def oddIota (K : FieldData) (c : OddPoly K) : EvenPoly K × EvenPoly K :=
  (mulYOdd K c, evenNeg K (mulXOdd K c))

private def oddPi (K : FieldData) (p : EvenPoly K × EvenPoly K) : OddPoly K :=
  oddAdd K (mulXEven K p.1) (mulYEven K p.2)

private def oddDivY (K : FieldData) (a : EvenPoly K) : OddPoly K :=
  ⟨{ coeff := fun i j => a.1.coeff i (j + 1)
     supp := by
       rcases a.1.supp with ⟨d, hd⟩
       exact ⟨d, fun i j hij => hd i (j + 1) (by omega)⟩ },
   fun i j hij => a.2 i (j + 1) (by omega)⟩

private def oddSplit (K : FieldData) (c : OddPoly K) : EvenPoly K × EvenPoly K :=
  (⟨{ coeff := fun i j => c.1.coeff (i + 1) j
      supp := by
        rcases c.1.supp with ⟨d, hd⟩
        exact ⟨d, fun i j hij => hd (i + 1) j (by omega)⟩ },
    fun i j hij => c.2 (i + 1) j (by omega)⟩,
   ⟨{ coeff := fun i j => match i with | 0 => c.1.coeff 0 (j + 1) | _ + 1 => K.zero
      supp := by
        rcases c.1.supp with ⟨d, hd⟩
        refine ⟨d, fun i j hij => ?_⟩
        cases i with
        | zero => exact hd 0 (j + 1) (by omega)
        | succ _ => rfl },
    fun i j hij => by
      cases i with
      | zero => exact c.2 0 (j + 1) (by omega)
      | succ _ => rfl⟩)

private theorem oddPi_oddSplit (K : FieldData) (c : OddPoly K) :
    oddPi K (oddSplit K c) = c := by
  apply oddPoly_ext
  intro i j
  cases i with
  | zero =>
    cases j with
    | zero =>
      change K.add K.zero K.zero = c.1.coeff 0 0
      rw [K.zero_add, c.2 0 0 (by decide)]
    | succ j' =>
      change K.add K.zero (c.1.coeff 0 (j' + 1)) = c.1.coeff 0 (j' + 1)
      rw [K.zero_add]
  | succ i' =>
    cases j with
    | zero =>
      change K.add (c.1.coeff (i' + 1) 0) K.zero = c.1.coeff (i' + 1) 0
      rw [k_add_zero]
    | succ j' =>
      change K.add (c.1.coeff (i' + 1) (j' + 1)) K.zero = c.1.coeff (i' + 1) (j' + 1)
      rw [k_add_zero]

private theorem oddIota_inj (K : FieldData) (c1 c2 : OddPoly K)
    (h : oddIota K c1 = oddIota K c2) : c1 = c2 := by
  have h1 : (oddIota K c1).1 = (oddIota K c2).1 := congrArg Prod.fst h
  apply oddPoly_ext
  intro i j
  have h2 := congrArg (fun f : EvenPoly K => f.1.coeff i (j + 1)) h1
  exact h2

private theorem oddPi_oddIota (K : FieldData) (c : OddPoly K) :
    oddPi K (oddIota K c) = ⟨poly2Zero K, fun _ _ _ => rfl⟩ := by
  apply oddPoly_ext
  intro i j
  cases i with
  | zero =>
    cases j with
    | zero => exact K.zero_add K.zero
    | succ j' =>
      change K.add K.zero (K.neg K.zero) = K.zero
      rw [k_neg_zero, K.zero_add]
  | succ i' =>
    cases j with
    | zero =>
      change K.add K.zero K.zero = K.zero
      exact K.zero_add K.zero
    | succ j' =>
      change K.add (c.1.coeff i' j') (K.neg (c.1.coeff i' j')) = K.zero
      exact K.add_neg _

private theorem oddIota_oddDivY (K : FieldData) (p : EvenPoly K × EvenPoly K)
    (hp : oddPi K p = ⟨poly2Zero K, fun _ _ _ => rfl⟩) :
    oddIota K (oddDivY K p.1) = p := by
  have hcoeff : ∀ i j, (oddPi K p).1.coeff i j = K.zero := fun i j =>
    congrArg (fun f : OddPoly K => f.1.coeff i j) hp
  apply Prod.ext
  · apply evenPoly_ext
    intro i j
    cases j with
    | zero =>
      have h0 := hcoeff (i + 1) 0
      change K.add (p.1.1.coeff i 0) K.zero = K.zero at h0
      rw [k_add_zero] at h0
      exact h0.symm
    | succ j' => rfl
  · apply evenPoly_ext
    intro i j
    cases i with
    | zero =>
      have h0 := hcoeff 0 (j + 1)
      change K.add K.zero (p.2.1.coeff 0 j) = K.zero at h0
      rw [K.zero_add] at h0
      change K.neg K.zero = p.2.1.coeff 0 j
      rw [k_neg_zero, h0]
    | succ i' =>
      have h0 := hcoeff (i' + 1) (j + 1)
      change K.add (p.1.1.coeff i' (j + 1)) (p.2.1.coeff (i' + 1) j) = K.zero at h0
      exact k_neg_eq_of_add_zero K h0

private theorem part_one_periodic (K : FieldData) :
    ∃ (ι : OddPoly K → EvenPoly K × EvenPoly K) (π : EvenPoly K × EvenPoly K → OddPoly K),
      (∀ c1 c2, ι c1 = ι c2 → c1 = c2) ∧
      (∀ c, ∃ p, π p = c) ∧
      (∀ p, π p = ⟨poly2Zero K, fun _ _ _ => rfl⟩ ↔ ∃ c, ι c = p) ∧
      (∀ c, evenEval0 K (ι c).1 = K.zero ∧ evenEval0 K (ι c).2 = K.zero) := by
  refine ⟨oddIota K, oddPi K, oddIota_inj K,
    fun c => ⟨oddSplit K c, oddPi_oddSplit K c⟩, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      exact ⟨oddDivY K p.1, oddIota_oddDivY K p hp⟩
    · rintro ⟨c, rfl⟩
      exact oddPi_oddIota K c
  · intro c
    exact ⟨rfl, k_neg_zero K⟩

/-! ### Double-Complex Diagram Chase for `FiniteFreeResS K m → False` -/

private def sXY (K : FieldData) : EvenPoly K :=
  ⟨poly2Monomial K 1 1 K.one, fun i j hij => by
    change (if i = 1 ∧ j = 1 then K.one else K.zero) = K.zero
    have h : ¬ (i = 1 ∧ j = 1) := by omega
    simp [h]⟩

private def sY2 (K : FieldData) : EvenPoly K :=
  ⟨poly2Monomial K 0 2 K.one, fun i j hij => by
    change (if i = 0 ∧ j = 2 then K.one else K.zero) = K.zero
    have h : ¬ (i = 0 ∧ j = 2) := by omega
    simp [h]⟩

private def sNegX2 (K : FieldData) : EvenPoly K :=
  ⟨poly2Monomial K 2 0 (K.neg K.one), fun i j hij => by
    change (if i = 2 ∧ j = 0 then K.neg K.one else K.zero) = K.zero
    have h : ¬ (i = 2 ∧ j = 0) := by omega
    simp [h]⟩

private def sNegXY (K : FieldData) : EvenPoly K :=
  ⟨poly2Monomial K 1 1 (K.neg K.one), fun i j hij => by
    change (if i = 1 ∧ j = 1 then K.neg K.one else K.zero) = K.zero
    have h : ¬ (i = 1 ∧ j = 1) := by omega
    simp [h]⟩

private def dMat (K : FieldData) (p : EvenPoly K × EvenPoly K) : EvenPoly K × EvenPoly K :=
  (evenAdd K (evenMul K (sXY K) p.1) (evenMul K (sY2 K) p.2),
   evenAdd K (evenMul K (sNegX2 K) p.1) (evenMul K (sNegXY K) p.2))

private theorem dMat_eq_iota_pi (K : FieldData) (p : EvenPoly K × EvenPoly K) :
    dMat K p = oddIota K (oddPi K p) := by
  apply Prod.ext
  · apply evenPoly_ext
    intro i j
    change K.add ((poly2Mul K (poly2Monomial K 1 1 K.one) p.1.1).coeff i j)
        ((poly2Mul K (poly2Monomial K 0 2 K.one) p.2.1).coeff i j) = _
    rw [poly2Mul_monomial, poly2Mul_monomial]
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp [k_add_zero]
        rfl
      | succ j' =>
        cases j' with
        | zero =>
          simp [k_add_zero]
          exact (K.zero_add K.zero).symm
        | succ j'' =>
          have h1 : ¬ (1 ≤ 0 ∧ 1 ≤ j'' + 2) := by omega
          have h2 : 0 ≤ 0 ∧ 2 ≤ j'' + 2 := by omega
          simp only [h1, h2, ↓reduceIte, K.zero_add, K.one_mul]
          change p.2.1.coeff 0 j'' = K.add K.zero (p.2.1.coeff 0 j'')
          rw [K.zero_add]
    | succ i' =>
      cases j with
      | zero =>
        simp [k_add_zero]
        rfl
      | succ j' =>
        cases j' with
        | zero =>
          have h1 : 1 ≤ i' + 1 ∧ 1 ≤ 1 := by omega
          have h2 : ¬ (0 ≤ i' + 1 ∧ 2 ≤ 1) := by omega
          simp only [h1, h2, ↓reduceIte, k_add_zero, K.one_mul]
          change p.1.1.coeff i' 0 = K.add (p.1.1.coeff i' 0) K.zero
          rw [k_add_zero]
        | succ j'' =>
          have h1 : 1 ≤ i' + 1 ∧ 1 ≤ j'' + 2 := by omega
          have h2 : 0 ≤ i' + 1 ∧ 2 ≤ j'' + 2 := by omega
          simp only [h1, h2, K.one_mul]
          rfl
  · apply evenPoly_ext
    intro i j
    change K.add ((poly2Mul K (poly2Monomial K 2 0 (K.neg K.one)) p.1.1).coeff i j)
        ((poly2Mul K (poly2Monomial K 1 1 (K.neg K.one)) p.2.1).coeff i j) = _
    rw [poly2Mul_monomial, poly2Mul_monomial]
    cases i with
    | zero =>
      have h1 : ¬ (2 ≤ 0 ∧ 0 ≤ j) := by omega
      have h2 : ¬ (1 ≤ 0 ∧ 1 ≤ j) := by omega
      simp only [h1, h2, ↓reduceIte, K.zero_add]
      exact (k_neg_zero K).symm
    | succ i' =>
      cases i' with
      | zero =>
        cases j with
        | zero =>
          have h1 : ¬ (2 ≤ 1 ∧ 0 ≤ 0) := by omega
          have h2 : ¬ (1 ≤ 1 ∧ 1 ≤ 0) := by omega
          simp only [h1, h2, ↓reduceIte, K.zero_add]
          change K.zero = K.neg (K.add K.zero K.zero)
          rw [K.zero_add, k_neg_zero]
        | succ j' =>
          have h1 : ¬ (2 ≤ 1 ∧ 0 ≤ j' + 1) := by omega
          have h2 : 1 ≤ 1 ∧ 1 ≤ j' + 1 := by omega
          simp only [h1, h2, ↓reduceIte, K.zero_add, k_neg_mul, K.one_mul]
          change K.neg (p.2.1.coeff 0 j') = K.neg (K.add K.zero (p.2.1.coeff 0 j'))
          rw [K.zero_add]
      | succ i'' =>
        cases j with
        | zero =>
          have h1 : 2 ≤ i'' + 2 ∧ 0 ≤ 0 := by omega
          have h2 : ¬ (1 ≤ i'' + 2 ∧ 1 ≤ 0) := by omega
          simp only [h1, h2, ↓reduceIte, k_add_zero, k_neg_mul, K.one_mul]
          change K.neg (p.1.1.coeff i'' 0) = K.neg (K.add (p.1.1.coeff i'' 0) K.zero)
          rw [k_add_zero]
        | succ j' =>
          have h1 : 2 ≤ i'' + 2 ∧ 0 ≤ j' + 1 := by omega
          have h2 : 1 ≤ i'' + 2 ∧ 1 ≤ j' + 1 := by omega
          simp only [h1, h2, k_neg_mul, K.one_mul]
          exact (k_neg_add_distrib K _ _).symm

private def dPre (K : FieldData) (p : EvenPoly K × EvenPoly K) : EvenPoly K × EvenPoly K :=
  oddSplit K (oddDivY K p.1)

private theorem dMat_dPre (K : FieldData) (p : EvenPoly K × EvenPoly K)
    (hp : dMat K p = (evenZero K, evenZero K)) :
    dMat K (dPre K p) = p := by
  rw [dMat_eq_iota_pi] at hp ⊢
  have hpi : oddPi K p = ⟨poly2Zero K, fun _ _ _ => rfl⟩ :=
    oddIota_inj K _ _ (hp.trans (by
      apply Prod.ext
      · apply evenPoly_ext; intro _ j; cases j <;> rfl
      · apply evenPoly_ext; intro i _; cases i <;> exact (k_neg_zero K).symm))
  change oddIota K (oddPi K (oddSplit K (oddDivY K p.1))) = p
  rw [oddPi_oddSplit]
  exact oddIota_oddDivY K p hpi

private theorem dMat_sq (K : FieldData) (p : EvenPoly K × EvenPoly K) :
    dMat K (dMat K p) = (evenZero K, evenZero K) := by
  rw [dMat_eq_iota_pi, dMat_eq_iota_pi, oddPi_oddIota]
  apply Prod.ext
  · apply evenPoly_ext; intro _ j; cases j <;> rfl
  · apply evenPoly_ext; intro i _; cases i <;> exact k_neg_zero K

private def PairVec (K : FieldData) (a : Nat) : Type :=
  (Fin a → EvenPoly K) × (Fin a → EvenPoly K)

private def zeroPair (K : FieldData) (a : Nat) : PairVec K a :=
  (fun _ => evenZero K, fun _ => evenZero K)

private def addPair (K : FieldData) {a : Nat} (p q : PairVec K a) : PairVec K a :=
  (fun i => evenAdd K (p.1 i) (q.1 i), fun i => evenAdd K (p.2 i) (q.2 i))

private def subPair (K : FieldData) {a : Nat} (p q : PairVec K a) : PairVec K a :=
  (fun i => evenAdd K (p.1 i) (evenNeg K (q.1 i)),
   fun i => evenAdd K (p.2 i) (evenNeg K (q.2 i)))

private def dPair (K : FieldData) {a : Nat} (p : PairVec K a) : PairVec K a :=
  (fun i => (dMat K (p.1 i, p.2 i)).1, fun i => (dMat K (p.1 i, p.2 i)).2)

private def dPairPre (K : FieldData) {a : Nat} (p : PairVec K a) : PairVec K a :=
  (fun i => (dPre K (p.1 i, p.2 i)).1, fun i => (dPre K (p.1 i, p.2 i)).2)

private def mapPair {K : FieldData} {a b : Nat} (A : SLinearMap K a b) (p : PairVec K a) :
    PairVec K b :=
  (A.toFun p.1, A.toFun p.2)

private theorem dPair_mapPair {K : FieldData} {a b : Nat} (A : SLinearMap K a b)
    (p : PairVec K a) :
    mapPair A (dPair K p) = dPair K (mapPair A p) := by
  apply Prod.ext
  · funext j
    change A.toFun (fun i => evenAdd K (evenMul K (sXY K) (p.1 i)) (evenMul K (sY2 K) (p.2 i))) j = _
    rw [A.map_add, A.map_smul, A.map_smul]
    rfl
  · funext j
    change A.toFun (fun i => evenAdd K (evenMul K (sNegX2 K) (p.1 i)) (evenMul K (sNegXY K) (p.2 i))) j = _
    rw [A.map_add, A.map_smul, A.map_smul]
    rfl

private theorem dPair_sq (K : FieldData) {a : Nat} (p : PairVec K a) :
    dPair K (dPair K p) = zeroPair K a := by
  apply Prod.ext <;> funext i
  · exact congrArg Prod.fst (dMat_sq K (p.1 i, p.2 i))
  · exact congrArg Prod.snd (dMat_sq K (p.1 i, p.2 i))

private theorem dPair_dPairPre (K : FieldData) {a : Nat} (p : PairVec K a)
    (hp : dPair K p = zeroPair K a) :
    dPair K (dPairPre K p) = p := by
  have hi : ∀ i, dMat K (p.1 i, p.2 i) = (evenZero K, evenZero K) := fun i =>
    Prod.ext (congrArg (fun q : PairVec K a => q.1 i) hp)
             (congrArg (fun q : PairVec K a => q.2 i) hp)
  apply Prod.ext <;> funext i
  · exact congrArg Prod.fst (dMat_dPre K (p.1 i, p.2 i) (hi i))
  · exact congrArg Prod.snd (dMat_dPre K (p.1 i, p.2 i) (hi i))

private theorem dPair_sub_zero (K : FieldData) {a : Nat} (p q : PairVec K a)
    (h : dPair K p = dPair K q) :
    dPair K (subPair K p q) = zeroPair K a := by
  have h1 : ∀ i, (dPair K p).1 i = (dPair K q).1 i := fun i => congrArg (fun z => z.1 i) h
  have h2 : ∀ i, (dPair K p).2 i = (dPair K q).2 i := fun i => congrArg (fun z => z.2 i) h
  have hmul_add : ∀ (s u v : EvenPoly K),
      evenMul K s (evenAdd K u v) = evenAdd K (evenMul K s u) (evenMul K s v) := by
    intro s u v
    apply evenPoly_ext
    intro i j
    change finSum K (i + 1) (fun a => finSum K (j + 1) (fun b =>
      K.mul (s.1.coeff a b) (K.add (u.1.coeff (i - a) (j - b)) (v.1.coeff (i - a) (j - b))))) = _
    have hsum_add : ∀ (n : Nat) (f g : Nat → K.Carrier),
        finSum K n (fun k => K.add (f k) (g k)) = K.add (finSum K n f) (finSum K n g) := by
      intro n
      induction n with
      | zero => intro _ _; exact (K.zero_add K.zero).symm
      | succ n ih =>
        intro f g
        change K.add (finSum K n (fun k => K.add (f k) (g k))) (K.add (f n) (g n)) =
          K.add (K.add (finSum K n f) (f n)) (K.add (finSum K n g) (g n))
        rw [ih f g, K.add_assoc (finSum K n f), ← K.add_assoc (finSum K n g) (f n),
            K.add_comm (finSum K n g) (f n), K.add_assoc (f n), ← K.add_assoc (finSum K n f)]
    have hinner : ∀ a, finSum K (j + 1) (fun b =>
        K.mul (s.1.coeff a b) (K.add (u.1.coeff (i - a) (j - b)) (v.1.coeff (i - a) (j - b)))) =
        K.add (finSum K (j + 1) (fun b => K.mul (s.1.coeff a b) (u.1.coeff (i - a) (j - b))))
              (finSum K (j + 1) (fun b => K.mul (s.1.coeff a b) (v.1.coeff (i - a) (j - b)))) := by
      intro a
      rw [← hsum_add]
      congr 1; funext b; exact K.left_distrib _ _ _
    rw [show (fun a => finSum K (j + 1) (fun b =>
        K.mul (s.1.coeff a b) (K.add (u.1.coeff (i - a) (j - b)) (v.1.coeff (i - a) (j - b))))) =
        (fun a => K.add (finSum K (j + 1) (fun b => K.mul (s.1.coeff a b) (u.1.coeff (i - a) (j - b))))
                        (finSum K (j + 1) (fun b => K.mul (s.1.coeff a b) (v.1.coeff (i - a) (j - b)))))
        from funext hinner]
    exact hsum_add _ _ _
  have hmul_neg : ∀ (s u : EvenPoly K),
      evenMul K s (evenNeg K u) = evenNeg K (evenMul K s u) := by
    intro s u
    apply evenPoly_ext
    intro i j
    have hsum_neg : ∀ (n : Nat) (f : Nat → K.Carrier),
        finSum K n (fun k => K.neg (f k)) = K.neg (finSum K n f) := by
      intro n
      induction n with
      | zero => intro _; exact (k_neg_zero K).symm
      | succ n ih =>
        intro f
        change K.add (finSum K n (fun k => K.neg (f k))) (K.neg (f n)) =
          K.neg (K.add (finSum K n f) (f n))
        rw [ih, k_neg_add_distrib]
    change finSum K (i + 1) (fun a => finSum K (j + 1) (fun b =>
      K.mul (s.1.coeff a b) (K.neg (u.1.coeff (i - a) (j - b))))) = _
    have hinner : ∀ a, finSum K (j + 1) (fun b =>
        K.mul (s.1.coeff a b) (K.neg (u.1.coeff (i - a) (j - b)))) =
        K.neg (finSum K (j + 1) (fun b => K.mul (s.1.coeff a b) (u.1.coeff (i - a) (j - b)))) := by
      intro a
      rw [← hsum_neg]
      congr 1; funext b; exact k_mul_neg K _ _
    rw [show (fun a => finSum K (j + 1) (fun b =>
        K.mul (s.1.coeff a b) (K.neg (u.1.coeff (i - a) (j - b))))) =
        (fun a => K.neg (finSum K (j + 1) (fun b =>
          K.mul (s.1.coeff a b) (u.1.coeff (i - a) (j - b))))) from funext hinner]
    exact hsum_neg _ _
  have hsub_eq : ∀ (x y : EvenPoly K), x = y → evenAdd K x (evenNeg K y) = evenZero K := by
    intro x y hxy; subst hxy
    apply evenPoly_ext; intro i j; exact K.add_neg _
  have h4 : ∀ (a1 a2 b1 b2 : EvenPoly K),
      evenAdd K (evenAdd K a1 (evenNeg K b1)) (evenAdd K a2 (evenNeg K b2)) =
      evenAdd K (evenAdd K a1 a2) (evenNeg K (evenAdd K b1 b2)) := by
    intro a1 a2 b1 b2
    apply evenPoly_ext; intro i j
    change K.add (K.add (a1.1.coeff i j) (K.neg (b1.1.coeff i j)))
                 (K.add (a2.1.coeff i j) (K.neg (b2.1.coeff i j))) =
           K.add (K.add (a1.1.coeff i j) (a2.1.coeff i j))
                 (K.neg (K.add (b1.1.coeff i j) (b2.1.coeff i j)))
    rw [k_neg_add_distrib, K.add_assoc (a1.1.coeff i j), ← K.add_assoc (K.neg (b1.1.coeff i j)),
        K.add_comm (K.neg (b1.1.coeff i j)) (a2.1.coeff i j),
        K.add_assoc (a2.1.coeff i j), ← K.add_assoc (a1.1.coeff i j)]
  apply Prod.ext <;> funext i
  · change evenAdd K (evenMul K (sXY K) (evenAdd K (p.1 i) (evenNeg K (q.1 i))))
                     (evenMul K (sY2 K) (evenAdd K (p.2 i) (evenNeg K (q.2 i)))) = evenZero K
    rw [hmul_add, hmul_add, hmul_neg, hmul_neg, h4]
    exact hsub_eq _ _ (h1 i)
  · change evenAdd K (evenMul K (sNegX2 K) (evenAdd K (p.1 i) (evenNeg K (q.1 i))))
                     (evenMul K (sNegXY K) (evenAdd K (p.2 i) (evenNeg K (q.2 i)))) = evenZero K
    rw [hmul_add, hmul_add, hmul_neg, hmul_neg, h4]
    exact hsub_eq _ _ (h2 i)

private theorem addPair_subPair (K : FieldData) {a : Nat} (p q : PairVec K a) :
    addPair K (subPair K p q) q = p := by
  apply Prod.ext <;> funext i <;> apply evenPoly_ext <;> intro r s
  · change K.add (K.add (p.1 i |>.1.coeff r s) (K.neg (q.1 i |>.1.coeff r s))) (q.1 i |>.1.coeff r s) = _
    rw [K.add_assoc, k_neg_add, k_add_zero]
  · change K.add (K.add (p.2 i |>.1.coeff r s) (K.neg (q.2 i |>.1.coeff r s))) (q.2 i |>.1.coeff r s) = _
    rw [K.add_assoc, k_neg_add, k_add_zero]

private theorem aug_dPair_zero {K : FieldData} {b : Nat} (ε : SEvalMap K b) (p : PairVec K b) :
    ε.toFun (dPair K p).1 = K.zero ∧ ε.toFun (dPair K p).2 = K.zero := by
  constructor
  · change ε.toFun (fun i => evenAdd K (evenMul K (sXY K) (p.1 i)) (evenMul K (sY2 K) (p.2 i))) = K.zero
    rw [ε.map_add, ε.map_smul, ε.map_smul]
    change K.add (K.mul K.zero _) (K.mul K.zero _) = K.zero
    rw [k_zero_mul, k_zero_mul, K.zero_add]
  · change ε.toFun (fun i => evenAdd K (evenMul K (sNegX2 K) (p.1 i)) (evenMul K (sNegXY K) (p.2 i))) = K.zero
    rw [ε.map_add, ε.map_smul, ε.map_smul]
    change K.add (K.mul K.zero _) (K.mul K.zero _) = K.zero
    rw [k_zero_mul, k_zero_mul, K.zero_add]

private theorem part_no_finite_free_res_S (K : FieldData) (m : Nat)
    (R : FiniteFreeResS K m) : False := by
  by_cases hm : m = 0
  · subst hm
    rcases R.aug_surj K.one with ⟨v0, hv0⟩
    let w : Fin (R.rank ⟨0, by omega⟩) → EvenPoly K := fun i => evenMul K (sXY K) (v0 i)
    have hw0 : R.aug.toFun w = K.zero := by
      rw [R.aug.map_smul]
      change K.mul K.zero (R.aug.toFun v0) = K.zero
      exact k_zero_mul K _
    rcases R.exact_zero w hw0 with ⟨h0, _⟩ | ⟨_, hweq⟩
    · omega
    · have hv0z : v0 = fun _ => evenZero K := by
        funext i
        apply evenPoly_ext
        intro a b
        have h1 := congrArg (fun f : Fin (R.rank ⟨0, by omega⟩) → EvenPoly K =>
          (f i).1.coeff (a + 1) (b + 1)) hweq
        change (poly2Mul K (poly2Monomial K 1 1 K.one) (v0 i).1).coeff (a + 1) (b + 1) = K.zero at h1
        rw [poly2Mul_monomial] at h1
        have hle : 1 ≤ a + 1 ∧ 1 ≤ b + 1 := by omega
        simp only [hle, K.one_mul] at h1
        exact h1
      rw [hv0z, R.aug.map_zero] at hv0
      exact K.one_ne_zero hv0.symm
  · have hmpos : 0 < m := by omega
    let IsBdry (q : Nat) (hq : q ≤ m) (p : PairVec K (R.rank ⟨q, by omega⟩)) : Prop :=
      if h : q < m then
        ∃ (y : PairVec K (R.rank ⟨q, by omega⟩))
          (z : PairVec K (R.rank ⟨q + 1, by omega⟩)),
          p = addPair K (dPair K y) (mapPair (R.diff ⟨q, h⟩) z)
      else
        ∃ y : PairVec K (R.rank ⟨q, by omega⟩), p = dPair K y
    let IsCyc : (q : Nat) → (hq : q ≤ m) → PairVec K (R.rank ⟨q, by omega⟩) → Prop
      | 0, _, p => R.aug.toFun (dPair K p).1 = K.zero ∧ R.aug.toFun (dPair K p).2 = K.zero
      | q' + 1, hq, p => mapPair (R.diff ⟨q', by omega⟩) (dPair K p) = zeroPair K (R.rank ⟨q', by omega⟩)
    have hchase : ∀ (r : Nat) (q : Nat) (hq : q + r = m)
        (p : PairVec K (R.rank ⟨q, by omega⟩)),
        IsCyc q (by omega) p → IsBdry q (by omega) p := by
      intro r
      induction r with
      | zero =>
        intro q hq p hp
        have hqm : q = m := by omega
        subst hqm
        have hnot : ¬ (q < q) := by omega
        change if h : q < q then _ else _
        simp only [hnot, ↓reduceDIte]
        cases q with
        | zero => omega
        | succ m' =>
          have h1 : (R.diff ⟨m', by omega⟩).toFun (dPair K p).1 = fun _ => evenZero K :=
            congrArg Prod.fst hp
          have h2 : (R.diff ⟨m', by omega⟩).toFun (dPair K p).2 = fun _ => evenZero K :=
            congrArg Prod.snd hp
          have hd0 : dPair K p = zeroPair K (R.rank ⟨m' + 1, by omega⟩) :=
            Prod.ext (R.injective_top hmpos _ h1) (R.injective_top hmpos _ h2)
          exact ⟨dPairPre K p, (dPair_dPairPre K p hd0).symm⟩
      | succ r ih =>
        intro q hq p hp
        have hqlt : q < m := by omega
        change if h : q < m then _ else _
        simp only [hqlt, ↓reduceDIte]
        have hlift : ∃ p' : PairVec K (R.rank ⟨q + 1, by omega⟩),
            mapPair (R.diff ⟨q, hqlt⟩) p' = dPair K p := by
          cases q with
          | zero =>
            rcases R.exact_zero (dPair K p).1 hp.1 with ⟨_, w1, hw1⟩ | ⟨h0, _⟩
            · rcases R.exact_zero (dPair K p).2 hp.2 with ⟨_, w2, hw2⟩ | ⟨h0, _⟩
              · exact ⟨(w1, w2), Prod.ext hw1 hw2⟩
              · omega
            · omega
          | succ q' =>
            have h1 : (R.diff ⟨q', by omega⟩).toFun (dPair K p).1 = fun _ => evenZero K :=
              congrArg Prod.fst hp
            have h2 : (R.diff ⟨q', by omega⟩).toFun (dPair K p).2 = fun _ => evenZero K :=
              congrArg Prod.snd hp
            rcases R.exact_mid ⟨q', by omega⟩ hqlt _ h1 with ⟨w1, hw1⟩
            rcases R.exact_mid ⟨q', by omega⟩ hqlt _ h2 with ⟨w2, hw2⟩
            exact ⟨(w1, w2), Prod.ext hw1 hw2⟩
        rcases hlift with ⟨p', hp'⟩
        have hcyc' : IsCyc (q + 1) (by omega) p' := by
          change mapPair (R.diff ⟨q, hqlt⟩) (dPair K p') = zeroPair K (R.rank ⟨q, by omega⟩)
          rw [dPair_mapPair, hp', dPair_sq]
        have hbdry' := ih (q + 1) (by omega) p' hcyc'
        have hy' : ∃ y' : PairVec K (R.rank ⟨q + 1, by omega⟩),
            dPair K p = dPair K (mapPair (R.diff ⟨q, hqlt⟩) y') := by
          by_cases hq1 : q + 1 < m
          · change (if h : q + 1 < m then _ else _) at hbdry'
            simp only [hq1, ↓reduceDIte] at hbdry'
            rcases hbdry' with ⟨y', z', hz'⟩
            refine ⟨y', ?_⟩
            rw [← hp', hz', ← dPair_mapPair]
            apply Prod.ext <;> funext j
            · change (R.diff ⟨q, hqlt⟩).toFun
                (fun i => evenAdd K ((dPair K y').1 i) ((R.diff ⟨q + 1, hq1⟩).toFun z'.1 i)) j = _
              rw [(R.diff ⟨q, hqlt⟩).map_add,
                  congrFun (R.diff_sq ⟨q, hqlt⟩ hq1 z'.1) j]
              apply evenPoly_ext; intro a b; exact k_add_zero K _
            · change (R.diff ⟨q, hqlt⟩).toFun
                (fun i => evenAdd K ((dPair K y').2 i) ((R.diff ⟨q + 1, hq1⟩).toFun z'.2 i)) j = _
              rw [(R.diff ⟨q, hqlt⟩).map_add,
                  congrFun (R.diff_sq ⟨q, hqlt⟩ hq1 z'.2) j]
              apply evenPoly_ext; intro a b; exact k_add_zero K _
          · change (if h : q + 1 < m then _ else _) at hbdry'
            simp only [hq1, ↓reduceDIte] at hbdry'
            rcases hbdry' with ⟨y', hy'eq⟩
            exact ⟨y', by rw [← hp', hy'eq, dPair_mapPair]⟩
        rcases hy' with ⟨y', hy'eq⟩
        let diffP := subPair K p (mapPair (R.diff ⟨q, hqlt⟩) y')
        have hsub0 : dPair K diffP = zeroPair K (R.rank ⟨q, by omega⟩) :=
          dPair_sub_zero K p (mapPair (R.diff ⟨q, hqlt⟩) y') hy'eq
        refine ⟨dPairPre K diffP, y', ?_⟩
        rw [dPair_dPairPre K diffP hsub0, addPair_subPair]
    rcases R.aug_surj K.one with ⟨v0, hv0⟩
    let p0 : PairVec K (R.rank ⟨0, by omega⟩) := (v0, fun _ => evenZero K)
    have hbdry0 := hchase m 0 (by omega) p0 (aug_dPair_zero R.aug p0)
    change (if h : 0 < m then _ else _) at hbdry0
    simp only [hmpos, ↓reduceDIte] at hbdry0
    rcases hbdry0 with ⟨y, z, hyz⟩
    have h1 : p0.1 = (addPair K (dPair K y) (mapPair (R.diff ⟨0, hmpos⟩) z)).1 :=
      congrArg Prod.fst hyz
    have haug := congrArg R.aug.toFun h1
    change R.aug.toFun v0 =
      R.aug.toFun (fun i => evenAdd K ((dPair K y).1 i) ((R.diff ⟨0, hmpos⟩).toFun z.1 i)) at haug
    rw [hv0, R.aug.map_add, (aug_dPair_zero R.aug y).1, R.diff_aug hmpos z.1, K.zero_add] at haug
    exact K.one_ne_zero haug

/-! ## Section 3: Equivariant Koszul Resolution on `X_n = [A^2 / mu_n]` (Part 2a) -/

private theorem part_equiv_koszul (K : FieldData) (n : Nat) (hn : 2 ≤ n) (χ : Fin n) :
    (∀ w f, IsEquivHomog K n χ w f →
      IsEquivHomog K n (shiftPlus n hn χ) w (koszulAlpha K f).1 ∧
      IsEquivHomog K n (shiftMinus n hn χ) w (koszulAlpha K f).2) ∧
    (∀ w g h, IsEquivHomog K n (shiftPlus n hn χ) w g →
      IsEquivHomog K n (shiftMinus n hn χ) w h →
      IsEquivHomog K n χ w (koszulBeta K (g, h))) ∧
    (∀ f1 f2, koszulAlpha K f1 = koszulAlpha K f2 → f1 = f2) ∧
    (∀ p, koszulBeta K p = poly2Zero K ↔ ∃ f, koszulAlpha K f = p) ∧
    (∀ f, koszulEps K f = K.zero ↔ ∃ p, koszulBeta K p = f) ∧
    (∀ c, ∃ f, IsEquivHomog K n χ χ f ∧ koszulEps K f = c) := by
  have hmodPlus : ∀ i j : Nat,
      (i + (n - 1) * (j + 1) + (χ.1 + 1) % n) % n = (i + (n - 1) * j + χ.1) % n := by
    intro i j
    have h1 : (i + (n - 1) * (j + 1) + (χ.1 + 1) % n) % n =
        (i + (n - 1) * (j + 1) + (χ.1 + 1)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i + (n - 1) * (j + 1) + (χ.1 + 1) = (i + (n - 1) * j + χ.1) + n := by
      have : (n - 1) * (j + 1) = (n - 1) * j + (n - 1) := Nat.mul_succ (n - 1) j
      omega
    rw [h2, Nat.add_mod_right]
  have hmodMinus : ∀ i j : Nat,
      ((i + 1) + (n - 1) * j + (χ.1 + (n - 1)) % n) % n = (i + (n - 1) * j + χ.1) % n := by
    intro i j
    have h1 : ((i + 1) + (n - 1) * j + (χ.1 + (n - 1)) % n) % n =
        ((i + 1) + (n - 1) * j + (χ.1 + (n - 1))) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : (i + 1) + (n - 1) * j + (χ.1 + (n - 1)) = (i + (n - 1) * j + χ.1) + n := by omega
    rw [h2, Nat.add_mod_right]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w f hf
    constructor
    · intro i j hij
      cases j with
      | zero => exact k_neg_zero K
      | succ j' =>
        change K.neg (f.coeff i j') = K.zero
        rw [hf i j' (by rw [← hmodPlus i j']; exact hij), k_neg_zero]
    · intro i j hij
      cases i with
      | zero => rfl
      | succ i' =>
        exact hf i' j (by rw [← hmodMinus i' j]; exact hij)
  · intro w g h hg hh i j hij
    change K.add ((poly2MulX K g).coeff i j) ((poly2MulY K h).coeff i j) = K.zero
    have h1 : (poly2MulX K g).coeff i j = K.zero := by
      cases i with
      | zero => rfl
      | succ i' =>
        apply hg i' j
        intro heq
        apply hij
        have hstep : (i' + (n - 1) * j + (χ.1 + 1) % n) % n = (i' + 1 + (n - 1) * j + χ.1) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [← hstep]; exact heq
    have h2 : (poly2MulY K h).coeff i j = K.zero := by
      cases j with
      | zero => rfl
      | succ j' =>
        apply hh i j'
        intro heq
        apply hij
        have hstep : (i + (n - 1) * j' + (χ.1 + (n - 1)) % n) % n =
            (i + (n - 1) * (j' + 1) + χ.1) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          have : (n - 1) * (j' + 1) = (n - 1) * j' + (n - 1) := Nat.mul_succ (n - 1) j'
          omega
        rw [← hstep]; exact heq
    rw [h1, h2, K.zero_add]
  · intro f1 f2 h
    have h2 : poly2MulX K f1 = poly2MulX K f2 := congrArg Prod.snd h
    apply poly2_ext
    intro i j
    exact congrArg (fun g : Poly2 K => g.coeff (i + 1) j) h2
  · intro p
    constructor
    · intro hp
      have hcoeff : ∀ i j, (koszulBeta K p).coeff i j = K.zero := fun i j =>
        congrArg (fun g : Poly2 K => g.coeff i j) hp
      let f : Poly2 K := {
        coeff := fun i j => p.2.coeff (i + 1) j
        supp := by
          rcases p.2.supp with ⟨d, hd⟩
          exact ⟨d, fun i j hij => hd (i + 1) j (by omega)⟩
      }
      refine ⟨f, Prod.ext ?_ ?_⟩
      · apply poly2_ext
        intro i j
        cases j with
        | zero =>
          have h0 := hcoeff (i + 1) 0
          change K.add (p.1.coeff i 0) K.zero = K.zero at h0
          rw [k_add_zero] at h0
          change K.neg K.zero = p.1.coeff i 0
          rw [k_neg_zero, h0]
        | succ j' =>
          have h0 := hcoeff (i + 1) (j' + 1)
          change K.add (p.1.coeff i (j' + 1)) (p.2.coeff (i + 1) j') = K.zero at h0
          change K.neg (p.2.coeff (i + 1) j') = p.1.coeff i (j' + 1)
          rw [K.add_comm] at h0
          exact k_neg_eq_of_add_zero K h0
      · apply poly2_ext
        intro i j
        cases i with
        | zero =>
          have h0 := hcoeff 0 (j + 1)
          change K.add K.zero (p.2.coeff 0 j) = K.zero at h0
          rw [K.zero_add] at h0
          exact h0.symm
        | succ i' => rfl
    · rintro ⟨f, rfl⟩
      apply poly2_ext
      intro i j
      cases i with
      | zero =>
        cases j with
        | zero => exact K.zero_add K.zero
        | succ j' => exact K.zero_add K.zero
      | succ i' =>
        cases j with
        | zero =>
          change K.add (K.neg K.zero) K.zero = K.zero
          rw [k_neg_zero, K.zero_add]
        | succ j' =>
          change K.add (K.neg (f.coeff i' j')) (f.coeff i' j') = K.zero
          exact k_neg_add K _
  · intro f
    constructor
    · intro hf0
      let g : Poly2 K := {
        coeff := fun i j => f.coeff (i + 1) j
        supp := by
          rcases f.supp with ⟨d, hd⟩
          exact ⟨d, fun i j hij => hd (i + 1) j (by omega)⟩
      }
      let h : Poly2 K := {
        coeff := fun i j => match i with | 0 => f.coeff 0 (j + 1) | _ + 1 => K.zero
        supp := by
          rcases f.supp with ⟨d, hd⟩
          refine ⟨d, fun i j hij => ?_⟩
          cases i with
          | zero => exact hd 0 (j + 1) (by omega)
          | succ _ => rfl
      }
      refine ⟨(g, h), ?_⟩
      apply poly2_ext
      intro i j
      cases i with
      | zero =>
        cases j with
        | zero =>
          change K.add K.zero K.zero = f.coeff 0 0
          rw [K.zero_add]
          exact hf0.symm
        | succ j' =>
          change K.add K.zero (f.coeff 0 (j' + 1)) = f.coeff 0 (j' + 1)
          rw [K.zero_add]
      | succ i' =>
        cases j with
        | zero =>
          change K.add (f.coeff (i' + 1) 0) K.zero = f.coeff (i' + 1) 0
          rw [k_add_zero]
        | succ j' =>
          change K.add (f.coeff (i' + 1) (j' + 1)) K.zero = f.coeff (i' + 1) (j' + 1)
          rw [k_add_zero]
    · rintro ⟨p, rfl⟩
      exact K.zero_add K.zero
  · intro c
    refine ⟨poly2Monomial K 0 0 c, ?_, by simp [koszulEps, poly2Monomial]⟩
    intro i j hij
    change (if i = 0 ∧ j = 0 then c else K.zero) = K.zero
    by_cases h0 : i = 0 ∧ j = 0
    · exfalso
      apply hij
      rw [h0.1, h0.2]
      simp only [Nat.mul_zero, Nat.zero_add]
      exact Nat.mod_eq_of_lt χ.2
    · simp [h0]

/-! ## Section 4: No Finite Free `O_{X_2}`-Resolution of `k(0)_triv` (Part 2b) -/

private def evenPartPoly (K : FieldData) (f : Poly2 K) : EvenPoly K :=
  ⟨{ coeff := fun i j => if (i + j) % 2 = 0 then f.coeff i j else K.zero
     supp := by
       rcases f.supp with ⟨d, hd⟩
       refine ⟨d, fun i j hij => ?_⟩
       split
       · exact hd i j hij
       · rfl },
   fun i j hij => by simp [hij]⟩

private def oddPartPoly (K : FieldData) (f : Poly2 K) : OddPoly K :=
  ⟨{ coeff := fun i j => if (i + j) % 2 = 1 then f.coeff i j else K.zero
     supp := by
       rcases f.supp with ⟨d, hd⟩
       refine ⟨d, fun i j hij => ?_⟩
       split
       · exact hd i j hij
       · rfl },
   fun i j hij => by simp [hij]⟩

private theorem poly2_eq_even_add_odd (K : FieldData) (f : Poly2 K) :
    f = poly2Add K (evenPartPoly K f).1 (oddPartPoly K f).1 := by
  apply poly2_ext
  intro i j
  change f.coeff i j = K.add (if (i + j) % 2 = 0 then f.coeff i j else K.zero)
                              (if (i + j) % 2 = 1 then f.coeff i j else K.zero)
  have hmod : (i + j) % 2 = 0 ∨ (i + j) % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, k_add_zero]
  · simp [h1, K.zero_add]

private theorem stackFreeMap_preserves_odd {K : FieldData} {a b : Nat}
    (A : StackFreeMap K a b) (v : Fin a → Poly2 K) (hv : ∀ i, IsOddPoly K (v i)) :
    ∀ j, IsOddPoly K (A.toFun v j) := by
  let xPoly : Poly2 K := poly2Monomial K 1 0 K.one
  have hxeven : ∀ i, IsEvenPoly K (poly2Mul K xPoly (v i)) := by
    intro i r s hrs
    rw [poly2Mul_monomial]
    by_cases h : 1 ≤ r ∧ 0 ≤ s
    · simp only [h, K.one_mul]
      exact hv i (r - 1) s (by omega)
    · have hr0 : ¬ (1 ≤ r) := by omega
      simp [hr0]
  have hAx := A.preserves_even (fun i => poly2Mul K xPoly (v i)) hxeven
  intro j r s hrs
  have h1 := hAx j (r + 1) s (by omega)
  rw [A.map_smul xPoly v j, poly2Mul_monomial] at h1
  have hle : 1 ≤ r + 1 ∧ 0 ≤ s := by omega
  simp only [hle, K.one_mul] at h1
  exact h1

private theorem part_no_finite_free_stack_res (K : FieldData) (m : Nat)
    (R : FiniteFreeStackRes K m) : False := by
  let restMap (q : Fin m) :
      SLinearMap K (R.rank ⟨q.1 + 1, by omega⟩) (R.rank ⟨q.1, by omega⟩) := {
    toFun := fun v j =>
      ⟨(R.diff q).toFun (fun i => (v i).1) j,
       (R.diff q).preserves_even (fun i => (v i).1) (fun i => (v i).2) j⟩
    map_zero := fun j => Subtype.ext ((R.diff q).map_zero j)
    map_add := fun v w j => Subtype.ext ((R.diff q).map_add (fun i => (v i).1) (fun i => (w i).1) j)
    map_smul := fun s v j => Subtype.ext ((R.diff q).map_smul s.1 (fun i => (v i).1) j)
  }
  let restAug : SEvalMap K (R.rank ⟨0, by omega⟩) := {
    toFun := fun v => R.aug.toFun (fun i => (v i).1)
    map_zero := R.aug.map_zero
    map_add := fun v w => R.aug.map_add (fun i => (v i).1) (fun i => (w i).1)
    map_smul := fun s v => R.aug.map_smul s.1 (fun i => (v i).1)
  }
  have heven_proj : ∀ {a b : Nat} (A : StackFreeMap K a b) (w : Fin a → Poly2 K)
      (v : Fin b → EvenPoly K),
      A.toFun w = (fun j => (v j).1) →
      A.toFun (fun i => (evenPartPoly K (w i)).1) = (fun j => (v j).1) := by
    intro a b A w v hw
    have hsplit : w = fun i => poly2Add K (evenPartPoly K (w i)).1 (oddPartPoly K (w i)).1 :=
      funext (fun i => poly2_eq_even_add_odd K (w i))
    have hodd := stackFreeMap_preserves_odd A (fun i => (oddPartPoly K (w i)).1)
      (fun i => (oddPartPoly K (w i)).2)
    have hev := A.preserves_even (fun i => (evenPartPoly K (w i)).1)
      (fun i => (evenPartPoly K (w i)).2)
    funext j
    apply poly2_ext
    intro r s
    have hj := congrArg (fun f : Fin b → Poly2 K => (f j).coeff r s) hw
    rw [hsplit, A.map_add] at hj
    change K.add ((A.toFun (fun i => (evenPartPoly K (w i)).1) j).coeff r s)
                 ((A.toFun (fun i => (oddPartPoly K (w i)).1) j).coeff r s) =
      (v j).1.coeff r s at hj
    by_cases hp : (r + s) % 2 = 0
    · rw [hodd j r s hp, k_add_zero] at hj
      exact hj
    · have hp1 : (r + s) % 2 = 1 := by omega
      rw [hev j r s hp1, (v j).2 r s hp1]
  let resS : FiniteFreeResS K m := {
    rank := R.rank
    diff := restMap
    aug := restAug
    aug_surj := fun c => by
      rcases R.aug_surj c with ⟨w, hw⟩
      refine ⟨fun i => evenPartPoly K (w i), ?_⟩
      have hsplit : w = fun i => poly2Add K (evenPartPoly K (w i)).1 (oddPartPoly K (w i)).1 :=
        funext (fun i => poly2_eq_even_add_odd K (w i))
      rw [hsplit, R.aug.map_add,
          R.aug.vanishes_odd (fun i => (oddPartPoly K (w i)).1) (fun i => (oddPartPoly K (w i)).2),
          k_add_zero] at hw
      exact hw
    exact_zero := fun v hv => by
      rcases R.exact_zero (fun i => (v i).1) hv with ⟨h0, w, hw⟩ | ⟨hm0, hv0⟩
      · left
        refine ⟨h0, fun i => evenPartPoly K (w i), ?_⟩
        funext j
        exact Subtype.ext (congrFun (heven_proj (R.diff ⟨0, h0⟩) w v hw) j)
      · right
        refine ⟨hm0, funext (fun i => Subtype.ext (congrFun hv0 i))⟩
    diff_aug := fun h0 w => R.diff_aug h0 (fun i => (w i).1)
    diff_sq := fun q hq w =>
      funext (fun j => Subtype.ext (congrFun (R.diff_sq q hq (fun i => (w i).1)) j))
    exact_mid := fun q hq v hv => by
      have hv' : (R.diff q).toFun (fun i => (v i).1) = fun _ => poly2Zero K :=
        funext (fun j => congrArg Subtype.val (congrFun hv j))
      rcases R.exact_mid q hq (fun i => (v i).1) hv' with ⟨w, hw⟩
      refine ⟨fun i => evenPartPoly K (w i), ?_⟩
      funext j
      exact Subtype.ext (congrFun (heven_proj (R.diff ⟨q.1 + 1, hq⟩) w v hw) j)
    injective_top := fun h0 v hv => by
      have hv' : (R.diff ⟨m - 1, by omega⟩).toFun (fun i => (v i).1) = fun _ => poly2Zero K :=
        funext (fun j => congrArg Subtype.val (congrFun hv j))
      have h0' := R.injective_top h0 (fun i => (v i).1) hv'
      exact funext (fun i => Subtype.ext (congrFun h0' i))
  }
  exact part_no_finite_free_res_S K m resS

/-! ## Section 5: Affine `tilde{A}_{n-1}` McKay-Cartan Euler Pairing (Part 3) -/

private theorem intFinSum_sub (n : Nat) (f g : Fin n → Int) :
    intFinSum n (fun i => f i - g i) = intFinSum n f - intFinSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change intFinSum n (fun i => f ⟨i.1, by omega⟩ - g ⟨i.1, by omega⟩) +
        (f ⟨n, by omega⟩ - g ⟨n, by omega⟩) =
      (intFinSum n (fun i => f ⟨i.1, by omega⟩) + f ⟨n, by omega⟩) -
      (intFinSum n (fun i => g ⟨i.1, by omega⟩) + g ⟨n, by omega⟩)
    rw [ih]
    omega

private theorem intFinSum_delta (n : Nat) (a : Fin n) (c : Int) :
    intFinSum n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    change intFinSum n (fun i => if (⟨i.1, by omega⟩ : Fin (n + 1)) = a then c else 0) +
      (if (⟨n, by omega⟩ : Fin (n + 1)) = a then c else 0) = c
    by_cases h : a.1 = n
    · have ha : (⟨n, by omega⟩ : Fin (n + 1)) = a := Fin.ext h.symm
      have h0 : intFinSum n (fun i => if (⟨i.1, by omega⟩ : Fin (n + 1)) = a then c else 0) = 0 := by
        have hzero : ∀ (k : Nat) (f : Fin k → Int), (∀ i, f i = 0) → intFinSum k f = 0 := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
            intro f hf
            change intFinSum k (fun i => f ⟨i.1, by omega⟩) + f ⟨k, by omega⟩ = 0
            rw [ihk _ (fun i => hf _), hf]
            omega
        apply hzero
        intro i
        have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ a := fun heq => by
          have hv : i.1 = a.1 := congrArg Fin.val heq
          have hi := i.2
          omega
        simp [hne]
      rw [h0, if_pos ha]
      omega
    · have hne : (⟨n, by omega⟩ : Fin (n + 1)) ≠ a := fun heq => h (congrArg Fin.val heq).symm
      rw [if_neg hne]
      have hsub : (fun i : Fin n => if (⟨i.1, by omega⟩ : Fin (n + 1)) = a then c else 0) =
          (fun i : Fin n => if i = ⟨a.1, by omega⟩ then c else 0) := by
        funext i
        by_cases hi : i.1 = a.1
        · have h1 : (⟨i.1, by omega⟩ : Fin (n + 1)) = a := Fin.ext hi
          have h2 : i = ⟨a.1, by omega⟩ := Fin.ext hi
          rw [if_pos h1, if_pos h2]
        · have h1 : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ a := fun heq => hi (congrArg Fin.val heq)
          have h2 : i ≠ ⟨a.1, by omega⟩ := fun heq => hi (congrArg Fin.val heq)
          rw [if_neg h1, if_neg h2]
      rw [hsub, ih ⟨a.1, by omega⟩]
      omega

private theorem part_mckay_cartan (n : Nat) (hn : 2 ≤ n) (ψ : Fin n) :
    (∀ χ : Fin n,
      (koszulExtDim n hn χ ψ 0 : Int) - (koszulExtDim n hn χ ψ 1 : Int) +
        (koszulExtDim n hn χ ψ 2 : Int) = affineCartanA n hn χ ψ) ∧
    intFinSum n (fun χ => affineCartanA n hn χ ψ) = 0 := by
  constructor
  · intro χ
    change ((if χ = ψ then 1 else 0 : Nat) : Int) -
      (((if shiftPlus n hn χ = ψ then 1 else 0) + (if shiftMinus n hn χ = ψ then 1 else 0) : Nat) : Int) +
      ((if χ = ψ then 1 else 0 : Nat) : Int) = affineCartanA n hn χ ψ
    dsimp only [affineCartanA]
    by_cases h2 : shiftPlus n hn χ = ψ <;>
    by_cases h3 : shiftMinus n hn χ = ψ <;>
    by_cases h1 : χ = ψ <;>
    simp only [h2, h3, ↓reduceIte] <;>
    simp only [h1, ↓reduceIte] <;>
    rfl
  · have hplus_eq : ∀ χ : Fin n, (shiftPlus n hn χ = ψ) ↔ (χ = shiftMinus n hn ψ) := by
      intro χ
      constructor
      · intro h
        have hv : (χ.1 + 1) % n = ψ.1 := congrArg Fin.val h
        apply Fin.ext
        change χ.1 = (ψ.1 + (n - 1)) % n
        rw [← hv]
        have h1 : ((χ.1 + 1) % n + (n - 1)) % n = (χ.1 + 1 + (n - 1)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show χ.1 + 1 + (n - 1) = χ.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt χ.2]
      · intro h
        have hv : χ.1 = (ψ.1 + (n - 1)) % n := congrArg Fin.val h
        apply Fin.ext
        change (χ.1 + 1) % n = ψ.1
        rw [hv]
        have h1 : ((ψ.1 + (n - 1)) % n + 1) % n = (ψ.1 + (n - 1) + 1) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show ψ.1 + (n - 1) + 1 = ψ.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt ψ.2]
    have hminus_eq : ∀ χ : Fin n, (shiftMinus n hn χ = ψ) ↔ (χ = shiftPlus n hn ψ) := by
      intro χ
      constructor
      · intro h
        have hv : (χ.1 + (n - 1)) % n = ψ.1 := congrArg Fin.val h
        apply Fin.ext
        change χ.1 = (ψ.1 + 1) % n
        rw [← hv]
        have h1 : ((χ.1 + (n - 1)) % n + 1) % n = (χ.1 + (n - 1) + 1) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show χ.1 + (n - 1) + 1 = χ.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt χ.2]
      · intro h
        have hv : χ.1 = (ψ.1 + 1) % n := congrArg Fin.val h
        apply Fin.ext
        change (χ.1 + (n - 1)) % n = ψ.1
        rw [hv]
        have h1 : ((ψ.1 + 1) % n + (n - 1)) % n = (ψ.1 + 1 + (n - 1)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show ψ.1 + 1 + (n - 1) = ψ.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt ψ.2]
    have heq_fn : (fun χ : Fin n => affineCartanA n hn χ ψ) =
        (fun χ : Fin n =>
          ((if χ = ψ then (2 : Int) else 0) -
           (if χ = shiftMinus n hn ψ then (1 : Int) else 0)) -
          (if χ = shiftPlus n hn ψ then (1 : Int) else 0)) := by
      funext χ
      dsimp only [affineCartanA]
      congr 1
      · congr 1
        by_cases h : shiftPlus n hn χ = ψ
        · rw [if_pos h, if_pos ((hplus_eq χ).mp h)]
        · rw [if_neg h, if_neg (fun h' => h ((hplus_eq χ).mpr h'))]
      · by_cases h : shiftMinus n hn χ = ψ
        · rw [if_pos h, if_pos ((hminus_eq χ).mp h)]
        · rw [if_neg h, if_neg (fun h' => h ((hminus_eq χ).mpr h'))]
    rw [heq_fn, intFinSum_sub, intFinSum_sub,
        intFinSum_delta n ψ 2,
        intFinSum_delta n (shiftMinus n hn ψ) 1,
        intFinSum_delta n (shiftPlus n hn ψ) 1]
    omega

/-! ## Section 6: Crepant Resolution `Y = Tot(O_{P^1}(-2))` & Cech Cohomology (Part 4) -/

private theorem part_crepant_gluing (K : FieldData) (s t0 : K.Carrier) (hs : s ≠ K.zero) :
    let s2 := K.mul s s
    let t1 := K.mul s2 t0
    let u := t0
    let v := K.mul s t0
    let w := K.mul s2 t0
    K.mul u w = K.mul v v ∧
    K.mul (K.mul (K.inv s) (K.inv s)) t1 = u ∧
    K.mul (K.inv s) t1 = v := by
  have hinvL : K.mul (K.inv s) s = K.one := by rw [K.mul_comm, K.mul_inv s hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [← K.mul_assoc t0 (K.mul s s) t0, K.mul_comm t0 (K.mul s s),
        K.mul_assoc s s t0, K.mul_assoc s (K.mul s t0) t0,
        K.mul_comm (K.mul s t0) t0, ← K.mul_assoc s t0 (K.mul s t0)]
  · rw [← K.mul_assoc (K.mul (K.inv s) (K.inv s)) (K.mul s s) t0,
        K.mul_assoc (K.inv s) (K.inv s) (K.mul s s),
        ← K.mul_assoc (K.inv s) s s, hinvL, K.one_mul, hinvL, K.one_mul]
  · rw [← K.mul_assoc (K.inv s) (K.mul s s) t0, ← K.mul_assoc (K.inv s) s s, hinvL, K.one_mul]

private theorem laurent_ext {K : FieldData} {f g : Laurent K}
    (h : ∀ k : Int, f.coeff k = g.coeff k) : f = g := by
  cases f; cases g
  simp only [Laurent.mk.injEq]
  funext k
  exact h k

private def constU0 (K : FieldData) (c : K.Carrier) : U0Poly K :=
  ⟨{ coeff := fun k => if k = 0 then c else K.zero
     supp := ⟨0, fun k hk => by
       have hne : k ≠ 0 := by omega
       simp [hne]⟩ },
   fun k hk => by
     have hne : k ≠ 0 := by omega
     simp [hne]⟩

private def constU1 (K : FieldData) (c : K.Carrier) : U1Poly K :=
  ⟨{ coeff := fun k => if k = 0 then c else K.zero
     supp := ⟨0, fun k hk => by
       have hne : k ≠ 0 := by omega
       simp [hne]⟩ },
   fun k hk => by
     have hne : k ≠ 0 := by omega
     simp [hne]⟩

private theorem part_cech_cohomology (K : FieldData) :
    ((∃ sec0 : K.Carrier → U0Poly K × U1Poly K,
        (∀ c, cechDiff K 0 (sec0 c).1 (sec0 c).2 = ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩) ∧
        (∀ c1 c2, sec0 c1 = sec0 c2 → c1 = c2) ∧
        (∀ f g, cechDiff K 0 f g = ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩ →
          ∃ c, sec0 c = (f, g))) ∧
      (∀ h : Laurent K, ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K 0 f g = h)) ∧
    ((∀ f1 g1 f2 g2, cechDiff K (-1) f1 g1 = cechDiff K (-1) f2 g2 → f1 = f2 ∧ g1 = g2) ∧
      (∀ h : Laurent K, ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K (-1) f g = h)) ∧
    ((∀ f1 g1 f2 g2, cechDiff K (-2) f1 g1 = cechDiff K (-2) f2 g2 → f1 = f2 ∧ g1 = g2) ∧
      (∀ h : Laurent K, h.coeff (-1) = K.zero ↔
        ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K (-2) f g = h) ∧
      (∀ c : K.Carrier, ∃ h : Laurent K, h.coeff (-1) = c)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- H^0(O_C) ~= K
    refine ⟨fun c => (constU0 K c, constU1 K c), ?_, ?_, ?_⟩
    · intro c
      apply laurent_ext
      intro k
      change K.add (if k = 0 then c else K.zero) (K.neg (if k - 0 = 0 then c else K.zero)) = K.zero
      rw [Int.sub_zero]
      exact K.add_neg _
    · intro c1 c2 h
      have h1 := congrArg (fun p : U0Poly K × U1Poly K => p.1.1.coeff 0) h
      simpa [constU0] using h1
    · intro f g hfg
      have hc : ∀ k : Int, f.1.coeff k = g.1.coeff k := by
        intro k
        have hk := congrArg (fun l : Laurent K => l.coeff k) hfg
        change K.add (f.1.coeff k) (K.neg (g.1.coeff (k - 0))) = K.zero at hk
        rw [Int.sub_zero] at hk
        exact k_eq_of_add_neg_zero K hk
      refine ⟨f.1.coeff 0, Prod.ext (Subtype.ext (laurent_ext ?_)) (Subtype.ext (laurent_ext ?_))⟩
      · intro k
        change (if k = 0 then f.1.coeff 0 else K.zero) = f.1.coeff k
        by_cases hk : k = 0
        · subst hk; rfl
        · simp only [hk, ↓reduceIte]
          by_cases hlt : k < 0
          · exact (f.2 k hlt).symm
          · rw [hc k]
            exact (g.2 k (by omega)).symm
      · intro k
        change (if k = 0 then f.1.coeff 0 else K.zero) = g.1.coeff k
        by_cases hk : k = 0
        · subst hk; simp [hc 0]
        · simp only [hk, ↓reduceIte]
          by_cases hgt : 0 < k
          · exact (g.2 k hgt).symm
          · rw [← hc k]
            exact (f.2 k (by omega)).symm
  · -- H^1(O_C) = 0 (delta_0 surjective)
    intro h
    let f : U0Poly K := ⟨{
      coeff := fun k => if 0 ≤ k then h.coeff k else K.zero
      supp := by
        rcases h.supp with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        split
        · exact hN k hk
        · rfl
    }, fun k hk => by
      have hnot : ¬ (0 ≤ k) := by omega
      simp [hnot]⟩
    let g : U1Poly K := ⟨{
      coeff := fun k => if k < 0 then K.neg (h.coeff k) else K.zero
      supp := by
        rcases h.supp with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        split
        · rw [hN k hk, k_neg_zero]
        · rfl
    }, fun k hk => by
      have hnot : ¬ (k < 0) := by omega
      simp [hnot]⟩
    refine ⟨f, g, laurent_ext (fun k => ?_)⟩
    change K.add (if 0 ≤ k then h.coeff k else K.zero)
                 (K.neg (if k - 0 < 0 then K.neg (h.coeff (k - 0)) else K.zero)) = h.coeff k
    rw [Int.sub_zero]
    by_cases hk : 0 ≤ k
    · have hnot : ¬ (k < 0) := by omega
      simp [hk, hnot, k_neg_zero, k_add_zero]
    · have hlt : k < 0 := by omega
      simp [hk, hlt, K.zero_add, k_neg_neg]
  · -- H^0(O_C(-1)) = 0 (delta_{-1} injective)
    intro f1 g1 f2 g2 heq
    have hc : ∀ k : Int,
        K.add (f1.1.coeff k) (K.neg (g1.1.coeff (k - (-1)))) =
        K.add (f2.1.coeff k) (K.neg (g2.1.coeff (k - (-1)))) := fun k =>
      congrArg (fun l : Laurent K => l.coeff k) heq
    constructor
    · apply Subtype.ext; apply laurent_ext; intro k
      by_cases hk : k < 0
      · rw [f1.2 k hk, f2.2 k hk]
      · have hpos : 0 < k - (-1) := by omega
        have h := hc k
        rw [g1.2 _ hpos, g2.2 _ hpos, k_neg_zero, k_add_zero, k_add_zero] at h
        exact h
    · apply Subtype.ext; apply laurent_ext; intro m
      by_cases hm : 0 < m
      · rw [g1.2 m hm, g2.2 m hm]
      · have hlt : m - 1 < 0 := by omega
        have h := hc (m - 1)
        have hidx : (m - 1) - (-1) = m := by omega
        rw [hidx, f1.2 _ hlt, f2.2 _ hlt, K.zero_add, K.zero_add] at h
        have h2 := congrArg K.neg h
        rw [k_neg_neg, k_neg_neg] at h2
        exact h2
  · -- H^1(O_C(-1)) = 0 (delta_{-1} surjective)
    intro h
    let f : U0Poly K := ⟨{
      coeff := fun k => if 0 ≤ k then h.coeff k else K.zero
      supp := by
        rcases h.supp with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        split
        · exact hN k hk
        · rfl
    }, fun k hk => by
      have hnot : ¬ (0 ≤ k) := by omega
      simp [hnot]⟩
    let g : U1Poly K := ⟨{
      coeff := fun m => if m ≤ 0 then K.neg (h.coeff (m - 1)) else K.zero
      supp := by
        rcases h.supp with ⟨N, hN⟩
        refine ⟨N + 1, fun m hm => ?_⟩
        split
        · rw [hN (m - 1) (by omega), k_neg_zero]
        · rfl
    }, fun m hm => by
      have hnot : ¬ (m ≤ 0) := by omega
      simp [hnot]⟩
    refine ⟨f, g, laurent_ext (fun k => ?_)⟩
    change K.add (if 0 ≤ k then h.coeff k else K.zero)
                 (K.neg (if k - (-1) ≤ 0 then K.neg (h.coeff ((k - (-1)) - 1)) else K.zero)) =
      h.coeff k
    by_cases hk : 0 ≤ k
    · have hnot : ¬ (k - (-1) ≤ 0) := by omega
      simp only [hk, hnot, ↓reduceIte, k_neg_zero, k_add_zero]
    · have hle : k - (-1) ≤ 0 := by omega
      have hidx : (k - (-1)) - 1 = k := by omega
      simp only [hk, hle, hidx, ↓reduceIte, K.zero_add, k_neg_neg]
  · -- H^0(O_C(-2)) = 0 (delta_{-2} injective)
    intro f1 g1 f2 g2 heq
    have hc : ∀ k : Int,
        K.add (f1.1.coeff k) (K.neg (g1.1.coeff (k - (-2)))) =
        K.add (f2.1.coeff k) (K.neg (g2.1.coeff (k - (-2)))) := fun k =>
      congrArg (fun l : Laurent K => l.coeff k) heq
    constructor
    · apply Subtype.ext; apply laurent_ext; intro k
      by_cases hk : k < 0
      · rw [f1.2 k hk, f2.2 k hk]
      · have hpos : 0 < k - (-2) := by omega
        have h := hc k
        rw [g1.2 _ hpos, g2.2 _ hpos, k_neg_zero, k_add_zero, k_add_zero] at h
        exact h
    · apply Subtype.ext; apply laurent_ext; intro m
      by_cases hm : 0 < m
      · rw [g1.2 m hm, g2.2 m hm]
      · have hlt : m - 2 < 0 := by omega
        have h := hc (m - 2)
        have hidx : (m - 2) - (-2) = m := by omega
        rw [hidx, f1.2 _ hlt, f2.2 _ hlt, K.zero_add, K.zero_add] at h
        have h2 := congrArg K.neg h
        rw [k_neg_neg, k_neg_neg] at h2
        exact h2
  · -- im(delta_{-2}) = ker(coeff_{-1})
    intro h
    constructor
    · intro hneg1
      let f : U0Poly K := ⟨{
        coeff := fun k => if 0 ≤ k then h.coeff k else K.zero
        supp := by
          rcases h.supp with ⟨N, hN⟩
          refine ⟨N, fun k hk => ?_⟩
          split
          · exact hN k hk
          · rfl
      }, fun k hk => by
        have hnot : ¬ (0 ≤ k) := by omega
        simp [hnot]⟩
      let g : U1Poly K := ⟨{
        coeff := fun m => if m ≤ 0 then K.neg (h.coeff (m - 2)) else K.zero
        supp := by
          rcases h.supp with ⟨N, hN⟩
          refine ⟨N + 2, fun m hm => ?_⟩
          split
          · rw [hN (m - 2) (by omega), k_neg_zero]
          · rfl
      }, fun m hm => by
        have hnot : ¬ (m ≤ 0) := by omega
        simp [hnot]⟩
      refine ⟨f, g, laurent_ext (fun k => ?_)⟩
      change K.add (if 0 ≤ k then h.coeff k else K.zero)
                   (K.neg (if k - (-2) ≤ 0 then K.neg (h.coeff ((k - (-2)) - 2)) else K.zero)) =
        h.coeff k
      by_cases hk : 0 ≤ k
      · have hnot : ¬ (k - (-2) ≤ 0) := by omega
        simp only [hk, hnot, ↓reduceIte, k_neg_zero, k_add_zero]
      · by_cases hk1 : k = -1
        · subst hk1
          have hnot : ¬ ((-1 : Int) - (-2) ≤ 0) := by omega
          simp only [hk, hnot, ↓reduceIte, k_neg_zero, K.zero_add, hneg1]
        · have hle : k - (-2) ≤ 0 := by omega
          have hidx : (k - (-2)) - 2 = k := by omega
          simp only [hk, hle, hidx, ↓reduceIte, K.zero_add, k_neg_neg]
    · rintro ⟨f, g, rfl⟩
      change K.add (f.1.coeff (-1)) (K.neg (g.1.coeff ((-1) - (-2)))) = K.zero
      rw [f.2 (-1) (by omega), g.2 ((-1) - (-2)) (by omega), k_neg_zero, K.zero_add]
  · -- coeff_{-1} surjective onto K (H^1(O_C(-2)) ~= K)
    intro c
    refine ⟨{
      coeff := fun k => if k = -1 then c else K.zero
      supp := ⟨1, fun k hk => by
        have hne : k ≠ -1 := by omega
        simp [hne]⟩
    }, by simp⟩

end OMA.P_mo_294772

theorem OMA.solution : type_of% @OMA.S_mo_294772.main :=
  ⟨fun K => ⟨OMA.P_mo_294772.part_one_periodic K, OMA.P_mo_294772.part_no_finite_free_res_S K⟩,
   OMA.P_mo_294772.part_equiv_koszul,
   OMA.P_mo_294772.part_no_finite_free_stack_res,
   OMA.P_mo_294772.part_mckay_cartan,
   OMA.P_mo_294772.part_crepant_gluing,
   OMA.P_mo_294772.part_cech_cohomology,
   fieldF2.one_ne_zero⟩
