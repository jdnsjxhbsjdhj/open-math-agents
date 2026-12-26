import OMAStatements.S_mo_295340

open OMA.S_mo_295340

variable {V W : Type*} {G : Digraph V} {H : Digraph W}

def liftIso (e : G.Adj ≃r H.Adj) : (subdivide G).Adj ≃r (subdivide H).Adj :=
  ⟨e.toEquiv.sumCongr ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun _ => e.map_rel_iff.symm),
    by rintro (_ | _) (_ | _) <;> first | rfl | exact e.toEquiv.apply_eq_iff_eq⟩

def sourceVertex : V ⊕ Arc G → V := Sum.elim id (·.1.1)

def targetVertex : V ⊕ Arc G → V := Sum.elim id (·.1.2)

-- Either projection sends a two-step directed walk to an arc of the original graph.
theorem contractTwoSteps {x y z : V ⊕ Arc G}
    (hxy : (subdivide G).Adj x y) (hyz : (subdivide G).Adj y z) :
    G.Adj (sourceVertex x) (sourceVertex z) ∧ G.Adj (targetVertex x) (targetVertex z) := by
  rcases x with v | a <;> rcases y with w | b <;> rcases z with t | c <;>
    simp only [subdivide, sourceVertex, targetVertex] at hxy hyz ⊢ <;> grind

theorem transportArc (e : (subdivide G).Adj ≃r (subdivide H).Adj)
    {v w : V} (h : G.Adj v w) :
    H.Adj (sourceVertex (e (.inl v))) (sourceVertex (e (.inl w))) ∧
      H.Adj (targetVertex (e (.inl v))) (targetVertex (e (.inl w))) :=
  contractTwoSteps (y := e (.inr ⟨(v, w), h⟩)) (e.map_rel_iff.mpr rfl) (e.map_rel_iff.mpr rfl)

def lowerIso (e : (subdivide G).Adj ≃r (subdivide H).Adj) : G.Adj ≃r H.Adj := by
  have hL v : targetVertex (e.symm (.inl (sourceVertex (e (.inl v))))) = v := by
    cases hv : e (.inl v) with
    | inl w => simp [e.symm_apply_eq.2 hv.symm, sourceVertex, targetVertex]
    | inr a =>
      have hp := e.symm.map_rel_iff.mpr (show (subdivide H).Adj (.inl a.val.1) (.inr a) from rfl)
      rw [← hv, e.symm_apply_apply] at hp
      cases h : e.symm (.inl a.val.1) <;> simp_all [subdivide, sourceVertex, targetVertex]
  refine ⟨⟨fun v => sourceVertex (e (.inl v)), fun w => targetVertex (e.symm (.inl w)), hL, fun w => ?_⟩,
    fun {v w} => ⟨fun h => by simpa [hL] using (transportArc e.symm h).2, fun h => (transportArc e h).1⟩⟩
  beta_reduce
  cases hw : e.symm (.inl w) with
  | inl v => simp [(e.symm_apply_eq.1 hw).symm, sourceVertex, targetVertex]
  | inr a =>
    have hp := e.map_rel_iff.mpr (show (subdivide G).Adj (.inr a) (.inl a.val.2) from rfl)
    rw [← hw, e.apply_symm_apply] at hp
    cases h : e (.inl a.val.2) <;> simp_all [subdivide, sourceVertex, targetVertex]

theorem OMA.solution : type_of% @OMA.S_mo_295340.main := fun V W _ _ G H =>
  ⟨fun ⟨e⟩ => ⟨liftIso e⟩, fun ⟨e⟩ => ⟨lowerIso e⟩⟩
