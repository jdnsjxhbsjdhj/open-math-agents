import OMAStatements.S_mo_115220

open OMA.S_mo_115220

private theorem substPoly {X : Type} {A B : Chart X} {u : Equiv.Perm X}
    (h : ∀ i, Poly A (B.coord i ∘ u)) {f} (hf : Poly B f) : Poly A (f ∘ u) := by
  induction hf with
  | const c => exact Poly.const c
  | var i => exact h i
  | add _ _ a b => exact Poly.add a b
  | mul _ _ a b => exact Poly.mul a b

theorem OMA.solution : type_of% @OMA.S_mo_115220.main := by
  intro X
  have test (A B : Chart X) (u : Equiv.Perm X) :
      PolynomialIso A B u ↔ ∀ f, Poly B f ↔ Poly A (f ∘ u) := by
    constructor
    · rintro ⟨h,k⟩ f
      refine ⟨substPoly h, fun hf => ?_⟩
      simpa [Function.comp_def] using substPoly k hf
    · intro h
      refine ⟨fun i => (h _).mp (Poly.var i), fun j => (h _).mpr ?_⟩
      simpa [Function.comp_def] using Poly.var (A := A) j
  refine ⟨test, ?_⟩
  intro H one inv comp
  have incl (A B : Chart X) (u : Equiv.Perm X) (hu : u ∈ H)
      (h : PolynomialIso A B u) : orbit H B ⊆ orbit H A := by
    rintro S ⟨v,hv,rfl⟩
    refine ⟨u.trans v, comp u hu v hv, ?_⟩
    exact Set.ext fun f => test A B u |>.mp h (f ∘ v)
  have cls (A B : Chart X) :
      (∃ u ∈ H, PolynomialIso A B u) ↔ orbit H A = orbit H B := by
    constructor
    · rintro ⟨u,hu,h⟩
      exact Set.Subset.antisymm (incl B A u.symm (inv u hu) ⟨h.2,h.1⟩) (incl A B u hu h)
    · intro e
      have mem : {f | Poly B f} ∈ orbit H A := by
        rw [e]
        exact ⟨_, one, rfl⟩
      obtain ⟨u,hu,eq⟩ := mem
      exact ⟨u,hu,(test A B u).mpr fun f => Set.ext_iff.mp eq f⟩
  refine ⟨cls, ?_⟩
  intro C A ha
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨B,hb,rfl⟩
      exact (cls B A).mp (h B hb A ha)
    · rintro _ rfl
      exact ⟨A,ha,rfl⟩
  · intro e B hb D hd
    have eq (Y : Chart X) (hy : Y ∈ C) : orbit H Y = orbit H A := by
      have m : orbit H Y ∈ orbit H '' C := ⟨Y,hy,rfl⟩
      rw [e] at m
      exact m
    exact (cls B D).mpr ((eq B hb).trans (eq D hd).symm)
