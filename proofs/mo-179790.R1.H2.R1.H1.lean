import OMAReductions.R_mo_179790_R1_H2_R1

/-!
# Fixed-point property for the union of two coordinate axes

Proves `mo-179790.R1.H2.R1.H1`: if two posets `P` and `Q` have the fixed-point property (`FPP`)
and `p₀ : P`, `q₀ : Q`, then the union of the two coordinate axes
`W = {z : P × Q // z.1 = p₀ ∨ z.2 = q₀}` also has the fixed-point property.

Given a monotone map `f : W →o W`, consider the induced monotone self-maps
`gP : P →o P`, `p ↦ (f (p, q₀)).1`, and `gQ : Q →o Q`, `q ↦ (f (p₀, q)).2`.
By `FPP P` and `FPP Q`, there exist `p* : P` with `(f (p*, q₀)).1 = p*` and `q* : Q` with
`(f (p₀, q*)).2 = q*`.
- If `(f (p*, q₀)).2 = q₀`, then `(p*, q₀)` is a fixed point of `f`.
- If `(f (p₀, q*)).1 = p₀`, then `(p₀, q*)` is a fixed point of `f`.
- Otherwise, `f (p*, q₀) ∈ W` forces `p* = p₀` (so `(f (p₀, q₀)).1 = p₀`) and `f (p₀, q*) ∈ W`
  forces `q* = q₀` (so `(f (p₀, q₀)).2 = q₀`), whence `(p₀, q₀)` is a fixed point of `f`.
-/

open OMA.S_mo_179790

theorem OMA.solution : OMA.R_mo_179790_R1_H2_R1.H1 := by
  intro P Q _ _ p₀ q₀ hP hQ f
  let W := {z : P × Q // z.1 = p₀ ∨ z.2 = q₀}
  let iP : P →o W := ⟨fun p => ⟨(p, q₀), Or.inr rfl⟩, fun _ _ h => ⟨h, le_rfl⟩⟩
  let iQ : Q →o W := ⟨fun q => ⟨(p₀, q), Or.inl rfl⟩, fun _ _ h => ⟨le_rfl, h⟩⟩
  obtain ⟨p, hp⟩ := hP ⟨fun p => (f (iP p)).1.1, fun _ _ h => (f.monotone (iP.monotone h)).1⟩
  obtain ⟨q, hq⟩ := hQ ⟨fun q => (f (iQ q)).1.2, fun _ _ h => (f.monotone (iQ.monotone h)).2⟩
  rcases (f (iP p)).2 with hp1 | hp2
  · rcases (f (iQ q)).2 with hq1 | hq2
    · exact ⟨iQ q, Subtype.ext (Prod.ext hq1 hq)⟩
    · have heq : iP p = iQ q :=
        Subtype.ext (Prod.ext (hp.symm.trans hp1) (hq.symm.trans hq2).symm)
      refine ⟨iP p, Subtype.ext (Prod.ext hp ?_)⟩
      rw [heq]
      exact hq
  · exact ⟨iP p, Subtype.ext (Prod.ext hp hp2)⟩
