import OMAStatements.S_e_sandpile_2d

open OMA.S_e_sandpile_2d

private theorem topple2D_persists (c : Config2D) (u v : Cell)
    (huv : u ≠ v) (hv : unstable2D c v) : unstable2D (topple2D c u) v := by
  unfold unstable2D topple2D at *
  have hne : (v == u) = false := beq_false_of_ne (Ne.symm huv)
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> omega

private theorem topple2D_comm (c : Config2D) (u v : Cell)
    (huv : u ≠ v) (hu : unstable2D c u) (hv : unstable2D c v) :
    topple2D (topple2D c u) v = topple2D (topple2D c v) u := by
  funext w
  unfold unstable2D at hu hv
  unfold topple2D
  by_cases hwu : w = u
  · subst hwu
    have hwv : (w == v) = false := beq_false_of_ne huv
    have hww : (w == w) = true := beq_self_eq_true w
    rw [hwv, hww]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases isNeighbor2D v w <;> simp <;> omega
  · by_cases hwv : w = v
    · subst hwv
      have hwu' : (w == u) = false := beq_false_of_ne (Ne.symm huv)
      have hww : (w == w) = true := beq_self_eq_true w
      rw [hwu', hww]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases isNeighbor2D u w <;> simp <;> omega
    · have hwu' : (w == u) = false := beq_false_of_ne hwu
      have hwv' : (w == v) = false := beq_false_of_ne hwv
      rw [hwu', hwv']
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases isNeighbor2D u w <;> cases isNeighbor2D v w <;> simp <;> omega

private theorem topple2D_mono (c₁ c₂ : Config2D) (v : Cell)
    (hle : Le2D c₁ c₂) (hv : unstable2D c₁ v) :
    unstable2D c₂ v ∧ Le2D (topple2D c₁ v) (topple2D c₂ v) := by
  refine ⟨?_, ?_⟩
  · have h := hle v
    unfold unstable2D at *
    omega
  · intro w
    have h := hle w
    unfold topple2D
    by_cases hwv : (w == v) = true
    · rw [hwv]; simp only [↓reduceIte]; omega
    · rw [Bool.eq_false_iff.mpr hwv]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases isNeighbor2D v w <;> simp <;> omega

private theorem topple1D_comm (c : Config1D) (u v : Int)
    (huv : u ≠ v) (hu : c u ≥ 2) (hv : c v ≥ 2) :
    topple1D (topple1D c u) v = topple1D (topple1D c v) u := by
  funext w
  unfold topple1D
  by_cases hwu : w = u
  · subst hwu
    have hwv : (w == v) = false := beq_false_of_ne huv
    have hww : (w == w) = true := beq_self_eq_true w
    rw [hwv, hww]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases isNeighbor1D v w <;> simp <;> omega
  · by_cases hwv : w = v
    · subst hwv
      have hwu' : (w == u) = false := beq_false_of_ne (Ne.symm huv)
      have hww : (w == w) = true := beq_self_eq_true w
      rw [hwu', hww]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases isNeighbor1D u w <;> simp <;> omega
    · have hwu' : (w == u) = false := beq_false_of_ne hwu
      have hwv' : (w == v) = false := beq_false_of_ne hwv
      rw [hwu', hwv']
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases isNeighbor1D u w <;> cases isNeighbor1D v w <;> simp <;> omega

theorem OMA.solution : type_of% @OMA.S_e_sandpile_2d.main :=
  ⟨topple2D_persists, topple2D_comm, topple2D_mono, topple1D_comm⟩

