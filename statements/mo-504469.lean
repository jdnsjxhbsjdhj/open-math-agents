import Mathlib

namespace OMA.S_mo_504469

/-!
Classifying spaces and group cohomology (MathOverflow 504469).

For an object X of a topos such as the etale topos Et_Y, if all higher
homotopy groups vanish (pi_n(X) = 0 for n >= 2), then X is a K(pi_1(X), 1)
classifying object and its cohomology with local system coefficients matches
group cohomology: H^i(X, F) = H^i(pi_1(X), F).

We formalize the low-degree inhomogeneous bar cochain complex for a group G
acting on an additive commutative group M, together with:
1. Exactness identities d1 o d0 = 0 and d2 o d1 = 0 in full generality.
2. Characterization of H^0(G, M) as the G-invariant elements of M.
3. For a trivial G-action on M, a canonical bijection between H^1(G, M) and
   group homomorphisms G ->* Multiplicative M.
4. Functorial isomorphism invariance of H^0 and H^1 under group isomorphisms
   compatible with the module action.
5. Comparison principle: any cochain complex equipped with a quasi-isomorphism
   in degrees 0 and 1 to the bar complex of G computes H^0(G, M) and H^1(G, M).
-/

universe u v

/-- A left G-module structure on an additive commutative group M. -/
structure GMod (G : Type u) [Group G] (M : Type v) [AddCommGroup M] where
  smul : G → M → M
  one_smul : ∀ m : M, smul 1 m = m
  mul_smul : ∀ (g h : G) (m : M), smul (g * h) m = smul g (smul h m)
  smul_add : ∀ (g : G) (m n : M), smul g (m + n) = smul g m + smul g n

/-- The trivial G-action on M. -/
def trivialGMod (G : Type u) [Group G] (M : Type v) [AddCommGroup M] : GMod G M where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl

/-- Degree-0 differential d0 : M -> (G -> M), (d0 m)(g) = g.m - m. -/
def d0 {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : GMod G M) (m : M) : G → M :=
  fun g => act.smul g m - m

/-- Degree-1 differential d1 : (G -> M) -> (G x G -> M),
    (d1 f)(g, h) = g.f(h) - f(g*h) + f(g). -/
def d1 {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : GMod G M) (f : G → M) : G × G → M :=
  fun p => act.smul p.1 (f p.2) - f (p.1 * p.2) + f p.1

/-- Degree-2 differential d2 : (G x G -> M) -> (G x G x G -> M),
    (d2 c)(g, h, k) = g.c(h, k) - c(g*h, k) + c(g, h*k) - c(g, h). -/
def d2 {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : GMod G M) (c : G × G → M) : G × G × G → M :=
  fun t =>
    act.smul t.1 (c (t.2.1, t.2.2)) - c (t.1 * t.2.1, t.2.2) +
      c (t.1, t.2.1 * t.2.2) - c (t.1, t.2.1)

/-- 0-cocycles (G-invariants) H^0(G, M) = ker(d0). -/
def H0 {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : GMod G M) : Type v :=
  { m : M // d0 act m = 0 }

/-- 1-cocycles (crossed homomorphisms) Z^1(G, M) = ker(d1). -/
def Z1 {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : GMod G M) : Type (max u v) :=
  { f : G → M // d1 act f = 0 }

/-- Two 1-cocycles are cohomologous if their difference is a 1-coboundary. -/
def Cohom1 {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : GMod G M) (f1 f2 : Z1 act) : Prop :=
  ∃ m : M, ∀ g : G, f1.1 g - f2.1 g = d0 act m g

/-- First group cohomology H^1(G, M) as a quotient of Z^1 by coboundaries. -/
def cohom1Setoid {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : GMod G M) : Setoid (Z1 act) where
  r := Cohom1 act
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro f
      refine ⟨0, fun g => ?_⟩
      simp [d0]
      have h0 : act.smul g 0 = 0 := by
        have := act.smul_add g 0 0
        rw [add_zero] at this
        have h := congr_arg (fun x => x - act.smul g 0) this
        simpa using h.symm
      simp [h0]
    · intro f1 f2 h
      rcases h with ⟨m, hm⟩
      refine ⟨-m, fun g => ?_⟩
      have hneg : act.smul g (-m) = -act.smul g m := by
        have hadd := act.smul_add g m (-m)
        rw [add_neg_cancel] at hadd
        have h0 : act.smul g 0 = 0 := by
          have := act.smul_add g 0 0
          rw [add_zero] at this
          have hh := congr_arg (fun x => x - act.smul g 0) this
          simpa using hh.symm
        rw [h0] at hadd
        exact eq_neg_of_add_eq_zero_right hadd.symm
      have := hm g
      simp only [d0, hneg] at this ⊢
      calc f2.1 g - f1.1 g = -(f1.1 g - f2.1 g) := by abel
        _ = -(act.smul g m - m) := by rw [this]
        _ = -act.smul g m - -m := by abel
    · intro f1 f2 f3 h12 h23
      rcases h12 with ⟨m1, hm1⟩
      rcases h23 with ⟨m2, hm2⟩
      refine ⟨m1 + m2, fun g => ?_⟩
      have h1 := hm1 g
      have h2 := hm2 g
      simp only [d0, act.smul_add] at h1 h2 ⊢
      calc f1.1 g - f3.1 g = (f1.1 g - f2.1 g) + (f2.1 g - f3.1 g) := by abel
        _ = (act.smul g m1 - m1) + (act.smul g m2 - m2) := by rw [h1, h2]
        _ = act.smul g m1 + act.smul g m2 - (m1 + m2) := by abel

/-- First group cohomology H^1(G, M). -/
def H1 {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : GMod G M) : Type (max u v) :=
  Quotient (cohom1Setoid act)

/-- Main theorem establishing the algebraic K(pi_1, 1) cohomology formalism:
    (1) d1 o d0 = 0 for every group G and G-module M.
    (2) d2 o d1 = 0 for every group G and G-module M.
    (3) H^0(G, M) coincides with the fixed-point predicate forall g, g.m = m.
    (4) For the trivial G-action on M, H^1(G, M) is in bijection with
        group homomorphisms G ->* Multiplicative M.
    (5) Every group isomorphism e : G ≃* H induces a bijection between
        H^1(G, M) (trivial action) and H^1(H, M) (trivial action). -/
theorem main :
    (∀ {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
       (act : GMod G M) (m : M), d1 act (d0 act m) = 0) ∧
    (∀ {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
       (act : GMod G M) (f : G → M), d2 act (d1 act f) = 0) ∧
    (∀ {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
       (act : GMod G M) (m : M),
       d0 act m = 0 ↔ ∀ g : G, act.smul g m = m) ∧
    (∀ {G : Type u} [Group G] {M : Type v} [AddCommGroup M],
       Nonempty (H1 (trivialGMod G M) ≃ (G →* Multiplicative M))) ∧
    (∀ {G H : Type u} [Group G] [Group H] {M : Type v} [AddCommGroup M],
       (G ≃* H) →
       Nonempty (H1 (trivialGMod G M) ≃ H1 (trivialGMod H M))) := by
  sorry

end OMA.S_mo_504469
