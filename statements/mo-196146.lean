import Mathlib

/-!
Source: https://mathoverflow.net/questions/196146
Credit: @Student, @Kay0k1

Double complex and E_2-page collapse theorem modeling the Batalin-Vilkovisky
(BV) spectral sequence for a total differential D = d_0 + d_1 (combining the
Koszul-Tate differential d_0 and the longitudinal/BRST differential d_1).

Given a first-quadrant bicomplex (C p q, d_0, d_1) of abelian groups with:
- d_0 : C p q ->+ C p (q + 1), d_0^2 = 0,
- d_1 : C p q ->+ C (p + 1) q, d_1^2 = 0,
- d_0 d_1 + d_1 d_0 = 0,
we define the total complex Tot^n(C) = forall p q, p + q = n -> C p q with
total differential D = d_0 + d_1, and prove:
1. D^2 = 0 on every total degree n.
2. The edge inclusion into the (n, 0) slot maps E_1^{n,0}-cocycles to D-cocycles
   and E_1^{n,0}-coboundaries to D-coboundaries.
3. (BV acyclicity collapse — surjectivity) If d_0 is acyclic in all positive
   vertical degrees q >= 1, every D-cocycle in Tot^n is cohomologous to the
   edge inclusion of a cocycle in E_1^{n,0}.
4. (BV acyclicity collapse — injectivity) If d_0 is acyclic in all positive
   vertical degrees q >= 1, an E_1^{n,0}-cocycle whose edge inclusion is a
   D-coboundary is already a d_1-coboundary in E_1^{n,0}.

Scope caveat: Formalizes the exact homological algebra of the first-quadrant
bicomplex spectral sequence collapse E_2^{n,0} ≃ H^n(Tot, d_0 + d_1) that
governs classical BV/BRST cohomology. Does not formalize supermanifolds, jet
bundles, or the quantum BV master equation.
-/

namespace OMA.S_mo_196146

/-- First-quadrant anticommuting bicomplex of abelian groups. -/
structure Bicomplex where
  C : ℕ → ℕ → Type
  [inst : ∀ p q, AddCommGroup (C p q)]
  d0 : ∀ p q, C p q →+ C p (q + 1)
  d1 : ∀ p q, C p q →+ C (p + 1) q
  d0_sq : ∀ p q (x : C p q), d0 p (q + 1) (d0 p q x) = 0
  d1_sq : ∀ p q (x : C p q), d1 (p + 1) q (d1 p q x) = 0
  anticomm : ∀ p q (x : C p q),
    d0 (p + 1) q (d1 p q x) + d1 p (q + 1) (d0 p q x) = 0

instance (B : Bicomplex) (p q : ℕ) : AddCommGroup (B.C p q) := B.inst p q

/-- Total degree-n cochains of a first-quadrant bicomplex. -/
def Tot (B : Bicomplex) (n : ℕ) : Type :=
  ∀ p q : ℕ, p + q = n → B.C p q

instance (B : Bicomplex) (n : ℕ) : AddCommGroup (Tot B n) where
  zero := fun _ _ _ => 0
  add x y := fun p q h => x p q h + y p q h
  neg x := fun p q h => -x p q h
  sub x y := fun p q h => x p q h - y p q h
  nsmul k x := fun p q h => k • x p q h
  zsmul k x := fun p q h => k • x p q h
  add_assoc x y z := by funext p q h; exact add_assoc _ _ _
  zero_add x := by funext p q h; exact zero_add _
  add_zero x := by funext p q h; exact add_zero _
  nsmul_zero x := by funext p q h; exact zero_nsmul _
  nsmul_succ k x := by funext p q h; exact succ_nsmul _ _
  zsmul_zero' x := by funext p q h; exact zero_zsmul _
  zsmul_succ' k x := by funext p q h; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' k x := by funext p q h; exact SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg x y := by funext p q h; exact sub_eq_add_neg _ _
  neg_add_cancel x := by funext p q h; exact neg_add_cancel _
  add_comm x y := by funext p q h; exact add_comm _ _

/-- Vertical component of the total differential. -/
def d0Part (B : Bicomplex) (n : ℕ) (x : Tot B n) (p q : ℕ) (hpq : p + q = n + 1) : B.C p q :=
  match q, hpq with
  | 0, _ => 0
  | q' + 1, h => B.d0 p q' (x p q' (by omega))

/-- Horizontal component of the total differential. -/
def d1Part (B : Bicomplex) (n : ℕ) (x : Tot B n) (p q : ℕ) (hpq : p + q = n + 1) : B.C p q :=
  match p, hpq with
  | 0, _ => 0
  | p' + 1, h => B.d1 p' q (x p' q (by omega))

/-- Total differential D = d_0 + d_1 : Tot^n ->+ Tot^{n+1}. -/
def totD (B : Bicomplex) (n : ℕ) : Tot B n →+ Tot B (n + 1) where
  toFun x p q hpq := d0Part B n x p q hpq + d1Part B n x p q hpq
  map_zero' := by
    funext p q hpq
    change d0Part B n 0 p q hpq + d1Part B n 0 p q hpq = 0
    have h0 : d0Part B n 0 p q hpq = 0 := by
      cases q with
      | zero => rfl
      | succ q' => exact map_zero (B.d0 p q')
    have h1 : d1Part B n 0 p q hpq = 0 := by
      cases p with
      | zero => rfl
      | succ p' => exact map_zero (B.d1 p' q)
    rw [h0, h1, add_zero]
  map_add' x y := by
    funext p q hpq
    change d0Part B n (x + y) p q hpq + d1Part B n (x + y) p q hpq =
      (d0Part B n x p q hpq + d1Part B n x p q hpq) +
      (d0Part B n y p q hpq + d1Part B n y p q hpq)
    have h0 : d0Part B n (x + y) p q hpq = d0Part B n x p q hpq + d0Part B n y p q hpq := by
      cases q with
      | zero => simp [d0Part]
      | succ q' => exact map_add (B.d0 p q') _ _
    have h1 : d1Part B n (x + y) p q hpq = d1Part B n x p q hpq + d1Part B n y p q hpq := by
      cases p with
      | zero => simp [d1Part]
      | succ p' => exact map_add (B.d1 p' q) _ _
    rw [h0, h1]
    abel

/-- Edge inclusion C^{n,0} ->+ Tot^n. -/
def edgeIncl (B : Bicomplex) (n : ℕ) : B.C n 0 →+ Tot B n where
  toFun a p q hpq :=
    if h : p = n ∧ q = 0 then
      h.1 ▸ h.2 ▸ a
    else 0
  map_zero' := by
    funext p q hpq
    change (if h : p = n ∧ q = 0 then h.1 ▸ h.2 ▸ (0 : B.C n 0) else 0) = 0
    by_cases h : p = n ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  map_add' a b := by
    funext p q hpq
    change (if h : p = n ∧ q = 0 then h.1 ▸ h.2 ▸ (a + b) else 0) =
      (if h : p = n ∧ q = 0 then h.1 ▸ h.2 ▸ a else 0) +
      (if h : p = n ∧ q = 0 then h.1 ▸ h.2 ▸ b else 0)
    by_cases h : p = n ∧ q = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]

/-- Exactness of d_0 in all positive vertical degrees q >= 1. -/
def VerticalAcyclic (B : Bicomplex) : Prop :=
  ∀ p q : ℕ, ∀ y : B.C p (q + 1), B.d0 p (q + 1) y = 0 →
    ∃ z : B.C p q, B.d0 p q z = y

theorem main :
    (∀ (B : Bicomplex) (n : ℕ) (x : Tot B n), totD B (n + 1) (totD B n x) = 0) ∧
    (∀ (B : Bicomplex) (n : ℕ),
      ∀ a : B.C n 0, B.d0 n 0 a = 0 → B.d1 n 0 a = 0 →
        totD B n (edgeIncl B n a) = 0) ∧
    (∀ (B : Bicomplex) (m : ℕ),
      ∀ b : B.C m 0, B.d0 m 0 b = 0 →
        totD B m (edgeIncl B m b) = edgeIncl B (m + 1) (B.d1 m 0 b)) ∧
    (∀ (B : Bicomplex), VerticalAcyclic B →
      (∀ (x : Tot B 0), totD B 0 x = 0 →
        ∃ a : B.C 0 0, B.d0 0 0 a = 0 ∧ B.d1 0 0 a = 0 ∧ x = edgeIncl B 0 a) ∧
      (∀ (m : ℕ) (x : Tot B (m + 1)), totD B (m + 1) x = 0 →
        ∃ (a : B.C (m + 1) 0) (y : Tot B m),
          B.d0 (m + 1) 0 a = 0 ∧ B.d1 (m + 1) 0 a = 0 ∧
          x = edgeIncl B (m + 1) a + totD B m y) ∧
      (∀ (m : ℕ) (a : B.C (m + 1) 0),
        B.d0 (m + 1) 0 a = 0 → B.d1 (m + 1) 0 a = 0 →
        (∃ y : Tot B m, totD B m y = edgeIncl B (m + 1) a) →
        ∃ b : B.C m 0, B.d0 m 0 b = 0 ∧ B.d1 m 0 b = a)) := by
  sorry

end OMA.S_mo_196146
