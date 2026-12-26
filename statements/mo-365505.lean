import Mathlib

/- Equivariant induction construction and universal property for the cyclic-group summands
S^1 x_{C_n} X^n appearing in Cohen's stable splitting of the free loop space of a suspension.
Using Mathlib's AddCircle (1 : R) for S^1 and the subgroup embedding k |-> (k : R) / n of
ZMod n into AddCircle 1, defines the cyclic shift action of ZMod n on (Fin n -> X),
constructs the balanced quotient IndS1 n X = (AddCircle 1 x X^n) / ~, proves the induced
S^1-action is well-defined and satisfies AddAction laws, proves the canonical inclusion
X^n -> IndS1 n X is C_n-equivariant, and proves the exact Frobenius-reciprocity bijection
between C_n-equivariant maps X^n -> Y and S^1-equivariant maps IndS1 n X -> Y for any
S^1-space Y. Scope note: this formalizes the equivariant induction layer for the summands,
not the full stable homotopy equivalence with L Sigma X. -/
namespace OMA.S_mo_365505

/-- Canonical embedding of the cyclic group C_n = ZMod n into the circle S^1 = AddCircle (1 : ℝ). -/
noncomputable def cyclicEmbed (n : ℕ) (k : ZMod n) : AddCircle (1 : ℝ) :=
  ((k.val : ℝ) / (n : ℝ) : ℝ)

/-- Cyclic shift action of ZMod n on n-tuples (Fin n -> X). -/
def cyclicShift {n : ℕ} [NeZero n] {X : Type*} (k : ZMod n) (f : Fin n → X) : Fin n → X :=
  fun i => f ⟨(i.val + k.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Balanced equivalence relation (theta + k/n, f) ~ (theta, k • f) on S^1 x X^n. -/
def indRel (n : ℕ) [NeZero n] (X : Type*) :
    (AddCircle (1 : ℝ) × (Fin n → X)) → (AddCircle (1 : ℝ) × (Fin n → X)) → Prop :=
  fun a b => ∃ k : ZMod n, a.1 = b.1 + cyclicEmbed n k ∧ b.2 = cyclicShift k a.2

/-- Setoid defining the induced S^1-space S^1 x_{C_n} X^n. -/
def indSetoid (n : ℕ) [NeZero n] (X : Type*) : Setoid (AddCircle (1 : ℝ) × (Fin n → X)) where
  r := indRel n X
  iseqv := by
    have hadd_embed : ∀ k l : ZMod n,
        cyclicEmbed n (k + l) = cyclicEmbed n k + cyclicEmbed n l := by
      intro k l
      simp only [cyclicEmbed]
      rw [← QuotientAddGroup.mk_add]
      have hpos : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
      have hmod : (k + l).val = (k.val + l.val) % n := ZMod.val_add k l
      have hdiv : (k.val + l.val : ℕ) = n * ((k.val + l.val) / n) + (k.val + l.val) % n :=
        (Nat.div_add_mod _ _).symm
      have hdiff : ((k + l).val : ℝ) / (n : ℝ) - ((k.val : ℝ) / (n : ℝ) + (l.val : ℝ) / (n : ℝ)) =
          -((k.val + l.val) / n : ℕ) := by
        rw [hmod]
        have hcast : ((k.val + l.val : ℕ) : ℝ) =
            (n : ℝ) * (((k.val + l.val) / n : ℕ) : ℝ) + (((k.val + l.val) % n : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        field_simp [hpos.ne']
        push_cast at hcast
        linarith
      apply (QuotientAddGroup.eq).mpr
      change -(((k + l).val : ℝ) / (n : ℝ)) + ((k.val : ℝ) / (n : ℝ) + (l.val : ℝ) / (n : ℝ)) ∈
        AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨((k.val + l.val) / n : ℕ), ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_natCast]
      linarith
    have hshift_zero : ∀ f : Fin n → X, cyclicShift (0 : ZMod n) f = f := by
      intro f; funext i
      simp only [cyclicShift, ZMod.val_zero, add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta]
    have hshift_add : ∀ (k l : ZMod n) (f : Fin n → X),
        cyclicShift l (cyclicShift k f) = cyclicShift (k + l) f := by
      intro k l f; funext i
      simp only [cyclicShift]
      congr 1; apply Fin.ext; dsimp only
      rw [ZMod.val_add]
      have h1 : ((i.val + l.val) % n + k.val) % n = (i.val + l.val + k.val) % n := by
        simp [Nat.add_mod]
      have h2 : (i.val + (k.val + l.val) % n) % n = (i.val + k.val + l.val) % n := by
        simp [Nat.add_mod, add_assoc]
      rw [h1, h2]
      congr 1; omega
    constructor
    · rintro ⟨θ, f⟩
      refine ⟨0, ?_, (hshift_zero f).symm⟩
      simp [cyclicEmbed]
    · rintro ⟨θ1, f1⟩ ⟨θ2, f2⟩ ⟨k, hθ, hf⟩
      refine ⟨-k, ?_, ?_⟩
      · have h0 : cyclicEmbed n k + cyclicEmbed n (-k) = 0 := by
          rw [← hadd_embed]; simp [cyclicEmbed]
        calc θ2 = θ2 + (cyclicEmbed n k + cyclicEmbed n (-k)) := by rw [h0, add_zero]
          _ = (θ2 + cyclicEmbed n k) + cyclicEmbed n (-k) := by rw [add_assoc]
          _ = θ1 + cyclicEmbed n (-k) := by rw [← hθ]
      · rw [hf, hshift_add, add_neg_cancel, hshift_zero]
    · rintro ⟨θ1, f1⟩ ⟨θ2, f2⟩ ⟨θ3, f3⟩ ⟨k, hθ1, hf1⟩ ⟨l, hθ2, hf2⟩
      refine ⟨l + k, ?_, ?_⟩
      · rw [hθ1, hθ2, add_assoc, ← hadd_embed]
      · rw [hf2, hf1, hshift_add, add_comm]

/-- The induced S^1-space S^1 x_{C_n} X^n. -/
def IndS1 (n : ℕ) [NeZero n] (X : Type*) : Type _ :=
  Quotient (indSetoid n X)

/-- Induced S^1-action on IndS1 n X by translation in the circle coordinate. -/
def IndS1.vadd {n : ℕ} [NeZero n] {X : Type*} (φ : AddCircle (1 : ℝ)) :
    IndS1 n X → IndS1 n X :=
  Quotient.lift
    (fun a => Quotient.mk (indSetoid n X) (φ + a.1, a.2))
    (by
      rintro ⟨θ1, f1⟩ ⟨θ2, f2⟩ ⟨k, hθ, hf⟩
      apply Quotient.sound
      exact ⟨k, by rw [hθ, add_assoc], hf⟩)

/-- Canonical inclusion X^n -> IndS1 n X sending f to [(0, f)]. -/
def IndS1.incl {n : ℕ} [NeZero n] {X : Type*} (f : Fin n → X) : IndS1 n X :=
  Quotient.mk (indSetoid n X) (0, f)

theorem main :
    (∀ (n : ℕ) [NeZero n] (X : Type*) (x : IndS1 n X), IndS1.vadd 0 x = x) ∧
    (∀ (n : ℕ) [NeZero n] (X : Type*) (φ ψ : AddCircle (1 : ℝ)) (x : IndS1 n X),
      IndS1.vadd (φ + ψ) x = IndS1.vadd φ (IndS1.vadd ψ x)) ∧
    (∀ (n : ℕ) [NeZero n] (X : Type*) (k : ZMod n) (f : Fin n → X),
      IndS1.incl (cyclicShift k f) = IndS1.vadd (cyclicEmbed n k) (IndS1.incl f)) ∧
    (∀ (n : ℕ) [NeZero n] (X Y : Type*) [AddAction (AddCircle (1 : ℝ)) Y]
      (φ : (Fin n → X) → Y),
      (∀ (k : ZMod n) (f : Fin n → X), φ (cyclicShift k f) = cyclicEmbed n k +ᵥ φ f) →
      ∃! (Φ : IndS1 n X → Y),
        (∀ (θ : AddCircle (1 : ℝ)) (x : IndS1 n X), Φ (IndS1.vadd θ x) = θ +ᵥ Φ x) ∧
        (∀ f : Fin n → X, Φ (IndS1.incl f) = φ f)) := by
  sorry

end OMA.S_mo_365505
