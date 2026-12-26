import OMAStatements.S_mo_293599

/-!
# Proof for equivariant invariance of the Tate conjecture

Source: https://mathoverflow.net/questions/293599
Credit: @Kay0k1
-/

open OMA.S_mo_293599

theorem OMA.solution : type_of% @OMA.S_mo_293599.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Direct-sum / blow-up splitting
    intro G K CA VA CB VB _ _ _ _ _ _ _ _ _ _ _ _ clA clB
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro v hv
        have hinv : ∀ g : G, g • (v, (0 : VB)) = (v, (0 : VB)) := by
          intro g; exact Prod.ext (hv g) (smul_zero g)
        obtain ⟨⟨ca, cb⟩, hc⟩ := h (v, 0) hinv
        exact ⟨ca, congrArg Prod.fst hc⟩
      · intro w hw
        have hinv : ∀ g : G, g • ((0 : VA), w) = ((0 : VA), w) := by
          intro g; exact Prod.ext (smul_zero g) (hw g)
        obtain ⟨⟨ca, cb⟩, hc⟩ := h (0, w) hinv
        exact ⟨cb, congrArg Prod.snd hc⟩
    · rintro ⟨hA, hB⟩ ⟨v, w⟩ hvw
      have hv : ∀ g : G, g • v = v := fun g => congrArg Prod.fst (hvw g)
      have hw : ∀ g : G, g • w = w := fun g => congrArg Prod.snd (hvw g)
      obtain ⟨ca, hca⟩ := hA v hv
      obtain ⟨cb, hcb⟩ := hB w hw
      exact ⟨(ca, cb), Prod.ext hca hcb⟩
  · -- (2) Generically finite morphism of degree d ≠ 0
    intro G K CX VX CY VY _ _ _ _ _ _ _ _ _ _ _ _ clX clY pull push cpush d hd
      hpull_eq hcompat hretract hY x hx
    have hinv : ∀ g : G, g • pull x = pull x := by
      intro g
      rw [← hpull_eq, hx g]
    obtain ⟨c, hc⟩ := hY (pull x) hinv
    refine ⟨d⁻¹ • cpush c, ?_⟩
    rw [map_smul, hcompat, hc, hretract, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · -- (3) Birational equivalence with algebraic exceptional summand
    intro G K CX VX CE VE _ _ _ _ _ _ _ _ _ _ _ _ clX clE hE
    constructor
    · intro hXE v hv
      have hinv : ∀ g : G, g • (v, (0 : VE)) = (v, (0 : VE)) := by
        intro g; exact Prod.ext (hv g) (smul_zero g)
      obtain ⟨⟨cx, ce⟩, hc⟩ := hXE (v, 0) hinv
      exact ⟨cx, congrArg Prod.fst hc⟩
    · intro hX ⟨v, w⟩ hvw
      have hv : ∀ g : G, g • v = v := fun g => congrArg Prod.fst (hvw g)
      have hw : ∀ g : G, g • w = w := fun g => congrArg Prod.snd (hvw g)
      obtain ⟨cx, hcx⟩ := hX v hv
      obtain ⟨ce, hce⟩ := hE w hw
      exact ⟨(cx, ce), Prod.ext hcx hce⟩
  · -- (4) Transitivity along any chain of Tate-equivalences
    intro α P x y hrel
    induction hrel with
    | rel _ _ h => exact h
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
