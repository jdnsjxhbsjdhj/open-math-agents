import OMAStatements.S_mo_451736

/-!
# A1-invariance of a functor on rings is equivalent to the agreement of the two evaluations

Source: https://mathoverflow.net/questions/451736
Credit: @Kay0k1

The post asks for an abstract set of conditions from which A1-invariance of a cohomology theory
can be deduced without proving it directly (as for homotopy K-theory and cdh descent). The
standard abstract criterion behind all such arguments is the homotopy criterion: a functor F
on commutative rings is A1-invariant if and only if the evaluations at 0 and at 1 induce the
same map F(R[t]) -> F(R) for every R; this is what the simplicial construction of homotopy
K-theory enforces. Main proves this equivalence for an arbitrary set-valued functor F on
commutative rings: F(R) -> F(R[t]) is bijective for all R if and only if F(ev0) = F(ev1) for
all R. The nontrivial direction uses the multiplication homotopy t -> t s from R[t] to
R[t][s], whose evaluation at s = 1 is the identity and at s = 0 is the constant-term map.
Scope: only this homotopy criterion for functors on rings with values in sets. Nothing about
cdh descent, excision, spectra, or the comparison of cdh-sheafified K-theory with homotopy
K-theory is formalized. Partial fit, flagged.
-/

open OMA.S_mo_451736

theorem OMA.solution : type_of% @OMA.S_mo_451736.main := by
  intro F
  have hev : ∀ (R : Type) [CommRing R] (r : R) (y : F.obj R),
      F.map (Polynomial.evalRingHom r) (F.map (Polynomial.C : R →+* Polynomial R) y) = y := by
    intro R _ r y
    rw [← F.map_comp]
    have : (Polynomial.evalRingHom r).comp (Polynomial.C : R →+* Polynomial R)
        = RingHom.id R := by
      ext a; simp
    rw [this, F.map_id]
  constructor
  · intro h R _
    funext x
    obtain ⟨y, rfl⟩ := (h R).2 x
    rw [hev, hev]
  · intro h R _
    constructor
    · intro y y' hy
      have := congrArg (F.map (Polynomial.evalRingHom (0 : R))) hy
      rwa [hev, hev] at this
    · intro x
      refine ⟨F.map (Polynomial.evalRingHom (0 : R)) x, ?_⟩
      let hh : Polynomial R →+* Polynomial (Polynomial R) :=
        Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
          (Polynomial.C Polynomial.X * Polynomial.X)
      have e1 : (Polynomial.evalRingHom (1 : Polynomial R)).comp hh
          = RingHom.id (Polynomial R) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [hh]
        · simp [hh]
      have e0 : (Polynomial.evalRingHom (0 : Polynomial R)).comp hh
          = (Polynomial.C : R →+* Polynomial R).comp (Polynomial.evalRingHom (0 : R)) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [hh]
        · simp [hh]
      have hx : x = F.map (Polynomial.evalRingHom (1 : Polynomial R)) (F.map hh x) := by
        rw [← F.map_comp, e1, F.map_id]
      rw [← F.map_comp, ← e0, F.map_comp, h (Polynomial R)]
      exact hx.symm
