import Mathlib

/-!
# Crystalline H^1 of the multiplicative group is not the Dieudonne module

Source: https://mathoverflow.net/questions/219015

The question compares the Dieudonne module of the p-divisible group of a formal completion of G with the first crystalline
cohomology of G over W(k), and says that they agree for the multiplicative group.

The crystalline cohomology of the multiplicative group over k is the cohomology of the p-adically completed de Rham complex of its lift,
that is, of convergent Laurent series over W(k) with the differential t d/dt. The theorem computes that its H^1 contains infinitely
many classes that are linearly independent over W(k), so it is not the Dieudonne module of the p-divisible group of roots of
unity, which is W(k) with Frobenius p σ, and the two differ even after inverting p.

The comparison is repaired by overconvergence. For overconvergent Laurent series (Monsky and Washnitzer, that is, rigid
cohomology) the residue is a Frobenius equivariant surjection to W(k) with Frobenius p σ whose kernel is torsion.
-/

namespace OMA.S_mo_219015

open WittVector

variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p]

/-- Laurent series in t that converge p-adically: for every N almost all coefficients are divisible by p ^ N.
They form the p-adic completion of W(k)[t, t⁻¹]. -/
def Conv : Submodule (WittVector p k) (ℤ → WittVector p k) where
  carrier := {c | ∀ N : ℕ, {n : ℤ | ¬ (p : WittVector p k) ^ N ∣ c n}.Finite}
  zero_mem' := fun N => by simp
  add_mem' := fun {a b} ha hb N => ((ha N).union (hb N)).subset fun n hn => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hn (dvd_add h.1 h.2)
  smul_mem' := fun r a ha N => (ha N).subset fun n hn h => hn (Dvd.dvd.mul_left h r)

/-- Overconvergent Laurent series: the divisibility of the coefficients by p grows at least linearly
in the absolute value of the exponent. They form the weak completion of Monsky and Washnitzer. -/
def Over : Submodule (WittVector p k) (ℤ → WittVector p k) where
  carrier := {c | ∃ A C : ℕ, ∀ (N : ℕ) (n : ℤ), A * N + C ≤ n.natAbs → (p : WittVector p k) ^ N ∣ c n}
  zero_mem' := ⟨0, 0, fun N n _ => by simp⟩
  add_mem' := by
    rintro a b ⟨A, C, ha⟩ ⟨B, D, hb⟩
    refine ⟨A + B, C + D, fun N n h => dvd_add (ha N n ?_) (hb N n ?_)⟩ <;> nlinarith
  smul_mem' := by
    rintro r a ⟨A, C, ha⟩
    exact ⟨A, C, fun N n h => Dvd.dvd.mul_left (ha N n h) r⟩

/-- The differential t d/dt: the coefficient of t ^ n is multiplied by n. -/
noncomputable def theta : (ℤ → WittVector p k) →ₗ[WittVector p k] (ℤ → WittVector p k) where
  toFun c n := (n : WittVector p k) * c n
  map_add' a b := by funext n; simp [mul_add]
  map_smul' r a := by funext n; simp [mul_left_comm]

/-- H^1 of the de Rham complex S → S dt/t of the multiplicative group, for a module S of Laurent series.
A series c stands for the form c dt/t. -/
abbrev H1 (S : Submodule (WittVector p k) (ℤ → WittVector p k)) : Type :=
  S ⧸ (S.map (theta p k)).comap S.subtype

/-- The Frobenius on forms induced by the lift t ↦ t ^ p: the form t ^ n dt/t goes to p t ^ (p n) dt/t, and the
Witt vector Frobenius acts on the coefficients. -/
noncomputable def Frob : (ℤ → WittVector p k) →ₛₗ[(frobenius : WittVector p k →+* WittVector p k)] (ℤ → WittVector p k) where
  toFun c n := if (p : ℤ) ∣ n then (p : WittVector p k) * frobenius (c (n / p)) else 0
  map_add' a b := by funext n; by_cases h : (p : ℤ) ∣ n <;> simp [h, mul_add]
  map_smul' r a := by funext n; by_cases h : (p : ℤ) ∣ n <;> simp [h, mul_left_comm]

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
    -- crystalline cohomology of the multiplicative group has infinite rank, already modulo torsion
    (∃ f : ℕ → H1 p k (Conv p k), LinearIndependent (WittVector p k) f) ∧
    -- in both versions the residue is a map to the Dieudonne module W(k), with Frobenius p σ
    (∀ S : Submodule (WittVector p k) (ℤ → WittVector p k), S = Conv p k ∨ S = Over p k →
      ∃ (res : H1 p k S →ₗ[WittVector p k] WittVector p k)
        (Φ : H1 p k S →ₛₗ[(frobenius : WittVector p k →+* WittVector p k)] H1 p k S),
        (∀ c : S, res (Submodule.Quotient.mk c) = c.1 0) ∧
        (∀ c c' : S, c'.1 = Frob p k c.1 → Φ (Submodule.Quotient.mk c) = Submodule.Quotient.mk c') ∧
        (∀ x, res (Φ x) = p * frobenius (res x)) ∧ Function.Surjective res ∧
        -- for overconvergent forms its kernel is torsion, so it is an isomorphism after inverting p
        (S = Over p k → ∀ x, res x = 0 → ∃ m : ℕ, (p : WittVector p k) ^ m • x = 0)) := by
  sorry

end OMA.S_mo_219015
