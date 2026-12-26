import OMAStatements.S_mo_204049
import Mathlib

open OMA.S_mo_204049

theorem OMA.solution : type_of% @OMA.S_mo_204049.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ B X _
    let e : {f : B × G → X // ∀ (g : G) (b : B) (h : G), f (b, g * h) = g • f (b, h)} ≃ (B → X) :=
      { toFun := fun f b => f.1 (b, 1)
        invFun := fun f₀ => ⟨fun p => p.2 • f₀ p.1, fun g b h => mul_smul g h (f₀ b)⟩
        left_inv := fun f => by
          apply Subtype.ext; funext ⟨b, h⟩
          simpa using (f.2 h b 1).symm
        right_inv := fun f₀ => by
          funext b; exact one_smul G (f₀ b) }
    exact ⟨e⟩
  · intro G _ B X P _ _ E
    let mkSec : {f : P → X // ∀ (g : G) (p : P), f (g • p) = g • f p} →
        {s : B → AssocBundle G P X // ∀ b, assocProj E (s b) = b} :=
      fun f => ⟨fun b =>
        let p := (E.proj_surj b).choose
        Quotient.mk (assocSetoid G P X) (p, f.1 p), by
          intro b
          change E.proj (E.proj_surj b).choose = b
          exact (E.proj_surj b).choose_spec⟩
    have hsec_eq : ∀ (f : {f : P → X // ∀ (g : G) (p : P), f (g • p) = g • f p})
        (p : P), (mkSec f).1 (E.proj p) = Quotient.mk (assocSetoid G P X) (p, f.1 p) := by
      intro f p
      dsimp only [mkSec]
      set q := (E.proj_surj (E.proj p)).choose
      have hq : E.proj q = E.proj p := (E.proj_surj (E.proj p)).choose_spec
      obtain ⟨g, hg, _⟩ := E.fiber_trans q p hq
      apply Quotient.sound
      exact ⟨g, hg, by rw [← hg, f.2 g q]⟩
    have hex : ∀ (s : {s : B → AssocBundle G P X // ∀ b, assocProj E (s b) = b}) (p : P),
        ∃! x : X, s.1 (E.proj p) = Quotient.mk (assocSetoid G P X) (p, x) := by
      intro s p
      obtain ⟨⟨q, y⟩, hqy⟩ := Quotient.exists_rep (s.1 (E.proj p))
      have hpq : E.proj q = E.proj p := by
        have := s.2 (E.proj p)
        rw [← hqy] at this
        exact this
      obtain ⟨g, hg, _⟩ := E.fiber_trans q p hpq
      refine ⟨g • y, ?_, ?_⟩
      · rw [← hqy]; apply Quotient.sound; exact ⟨g, hg, rfl⟩
      · intro x hx
        rw [← hqy] at hx
        obtain ⟨k, hk1, hk2⟩ := Quotient.exact hx
        dsimp only at hk1 hk2
        have hk_eq : k = g := (E.fiber_trans q p hpq).unique hk1 hg
        rw [← hk2, hk_eq]
    let mkMap : {s : B → AssocBundle G P X // ∀ b, assocProj E (s b) = b} →
        {f : P → X // ∀ (g : G) (p : P), f (g • p) = g • f p} :=
      fun s =>
        ⟨fun p => (hex s p).choose, by
          intro g p
          have hp := (hex s p).choose_spec.1
          have hgp_uniq := (hex s (g • p)).choose_spec.2
          symm
          apply hgp_uniq
          rw [E.proj_smul, hp]
          apply Quotient.sound
          exact ⟨g, rfl, rfl⟩⟩
    let e : {f : P → X // ∀ (g : G) (p : P), f (g • p) = g • f p} ≃
        {s : B → AssocBundle G P X // ∀ b, assocProj E (s b) = b} :=
      { toFun := mkSec
        invFun := mkMap
        left_inv := fun f => by
          apply Subtype.ext; funext p
          have h1 : (mkSec f).1 (E.proj p) = Quotient.mk (assocSetoid G P X) (p, f.1 p) :=
            hsec_eq f p
          have h2 : (mkSec f).1 (E.proj p) =
              Quotient.mk (assocSetoid G P X) (p, (mkMap (mkSec f)).1 p) :=
            (hex (mkSec f) p).choose_spec.1
          rw [h1] at h2
          obtain ⟨g, hg1, hg2⟩ := Quotient.exact h2
          dsimp only at hg1 hg2
          have hg_one : g = 1 :=
            (E.fiber_trans p p rfl).unique hg1 (one_smul G p)
          rw [hg_one, one_smul] at hg2
          exact hg2.symm
        right_inv := fun s => by
          apply Subtype.ext; funext b
          obtain ⟨p, rfl⟩ := E.proj_surj b
          rw [hsec_eq (mkMap s) p]
          exact (hex s p).choose_spec.1.symm }
    exact ⟨e⟩
  · intro G _ B
    let e : {φ : B × G ≃ B × G // (∀ b h, (φ (b, h)).1 = b) ∧
        (∀ g b h, φ (b, g * h) = ((φ (b, h)).1, g * (φ (b, h)).2))} ≃ (B → G) :=
      { toFun := fun φ b => (φ.1 (b, 1)).2
        invFun := fun α =>
          ⟨{ toFun := fun p => (p.1, p.2 * α p.1)
             invFun := fun p => (p.1, p.2 * (α p.1)⁻¹)
             left_inv := fun ⟨b, h⟩ => by simp [mul_assoc]
             right_inv := fun ⟨b, h⟩ => by simp [mul_assoc] },
           ⟨fun _ _ => rfl, fun g b h => by simp [mul_assoc]⟩⟩
        left_inv := fun φ => by
          apply Subtype.ext; apply Equiv.ext; rintro ⟨b, h⟩
          apply Prod.ext
          · exact (φ.2.1 b h).symm
          · have heq := φ.2.2 h b 1
            rw [mul_one] at heq
            exact (congrArg Prod.snd heq).symm
        right_inv := fun α => by funext b; exact one_mul (α b) }
    exact ⟨e⟩
  · intro G _ B X _ f₀ σ hσ
    refine ⟨fun g b h => mul_smul g h (f₀ b), fun ⟨b, h⟩ => ?_⟩
    have hb : f₀ (σ b) = f₀ b := congrFun hσ b
    simp [hb]
  · intro k _ w d
    refine ⟨fun t₁ t₂ x => ?_, by simp, mul_comm w d⟩
    rw [mul_zpow, mul_assoc]
