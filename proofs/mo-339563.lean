import OMAStatements.S_mo_339563
import Mathlib

namespace OMA_H_S

lemma char_sep {G : Type} [AddCommGroup G] (S : AddSubgroup G) (x : G) (hx : x ∉ S) :
    ∃ c : G →+ AddCircle (1 : ℚ), (∀ s ∈ S, c s = 0) ∧ c x ≠ 0 := by
  have hx' : (QuotientAddGroup.mk x : G ⧸ S) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx'
  refine ⟨AddMonoidHom.comp c (QuotientAddGroup.mk' S), ?_, hc⟩
  intro s hs
  have : (QuotientAddGroup.mk s : G ⧸ S) = 0 := (QuotientAddGroup.eq_zero_iff s).2 hs
  show c (QuotientAddGroup.mk s : G ⧸ S) = 0
  rw [this]; exact map_zero c

lemma fac {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (c : G →+ AddCircle (1 : ℚ))
    (h : ∀ x, f x = 0 → c x = 0) : ∃ d : H →+ AddCircle (1 : ℚ), c = d.comp f := by
  have hk : f.ker ≤ c.ker := fun x hx => h x hx
  let c' : G ⧸ f.ker →+ AddCircle (1 : ℚ) := QuotientAddGroup.lift f.ker c hk
  let i : G ⧸ f.ker →+ H := QuotientAddGroup.kerLift f
  have hi : Function.Injective i := QuotientAddGroup.kerLift_injective f
  obtain ⟨d, hd⟩ := CharacterModule.dual_surjective_of_injective i.toIntLinearMap hi c'
  refine ⟨d, ?_⟩
  ext x
  have := DFunLike.congr_fun hd (QuotientAddGroup.mk x : G ⧸ f.ker)
  exact this.symm

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_339563.main := by
  intro A₁ A₂ A₃ B₁ B₂ B₃ _ _ _ _ _ _ d₁ d₂ e₁ e₂ f₁ f₂ f₃ hd he h1 h2
  have hd' : ∀ x, d₂ (d₁ x) = 0 := fun x => DFunLike.congr_fun hd x
  have he' : ∀ x, e₂ (e₁ x) = 0 := fun x => DFunLike.congr_fun he x
  have h1' : ∀ x, f₂ (d₁ x) = e₁ (f₁ x) := fun x => DFunLike.congr_fun h1 x
  have h2' : ∀ x, f₃ (d₂ x) = e₂ (f₂ x) := fun x => DFunLike.congr_fun h2 x
  -- M : the map A₂ × B₁ → A₃ × B₂
  let M : A₂ × B₁ →+ A₃ × B₂ :=
    (d₂.comp (AddMonoidHom.fst _ _)).prod
      (f₂.comp (AddMonoidHom.fst _ _) + e₁.comp (AddMonoidHom.snd _ _))
  have hM : ∀ a b, M (a, b) = (d₂ a, f₂ a + e₁ b) := fun a b => rfl
  constructor
  · rintro ⟨hinj, hsur⟩
    constructor
    · rintro ψ hψ ⟨χ, hχ⟩
      have hψ' : ∀ x, ψ (e₁ x) = 0 := fun x => DFunLike.congr_fun hψ x
      have hχ' : ∀ x, ψ (f₂ x) = χ (d₂ x) := fun x => DFunLike.congr_fun hχ x
      apply OMA_H_S.fac
      intro b hb
      obtain ⟨a, ha, c, hc⟩ := hsur b hb
      have : b = f₂ a + e₁ c := by rw [hc]; abel
      rw [this, map_add, hψ', hχ', ha, map_zero, add_zero]
    · intro φ hφ
      have hφ' : ∀ x, φ (d₁ x) = 0 := fun x => DFunLike.congr_fun hφ x
      obtain ⟨Φ, hΦ⟩ := OMA_H_S.fac M (φ.comp (AddMonoidHom.fst _ _)) (by
        rintro ⟨a, b⟩ h
        rw [hM, Prod.mk_eq_zero] at h
        have : f₂ a ∈ e₁.range := ⟨-b, by rw [map_neg]; exact neg_eq_of_add_eq_zero_left h.2⟩
        obtain ⟨x, hx⟩ := hinj a h.1 this
        show φ a = 0
        rw [← hx, hφ'])
      have key : ∀ a b, φ a = Φ (d₂ a, 0) + Φ (0, f₂ a + e₁ b) := by
        intro a b
        have := DFunLike.congr_fun hΦ (a, b)
        change φ a = Φ (M (a, b)) at this
        rw [this, hM, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      refine ⟨Φ.comp (AddMonoidHom.inr _ _), ?_, Φ.comp (AddMonoidHom.inl _ _), ?_⟩
      · ext b
        have := key 0 b
        simp only [map_zero, zero_add, Prod.mk_zero_zero] at this
        exact this.symm
      · ext a
        have := key a 0
        simp only [map_zero, add_zero] at this
        show φ a - Φ (0, f₂ a) = Φ (d₂ a, 0)
        rw [this]; abel
  · rintro ⟨hA, hB⟩
    constructor
    · intro a ha ⟨b, hb⟩
      by_contra hn
      obtain ⟨φ, hφ, hφa⟩ := OMA_H_S.char_sep d₁.range a hn
      obtain ⟨ψ, hψ, χ, hχ⟩ := hB φ (by ext x; exact hφ _ ⟨x, rfl⟩)
      have := DFunLike.congr_fun hχ a
      change φ a - ψ (f₂ a) = χ (d₂ a) at this
      have h0 : ψ (e₁ b) = 0 := DFunLike.congr_fun hψ b
      rw [ha, map_zero, ← hb, h0, sub_zero] at this
      exact hφa this
    · intro b hb
      by_contra hn
      let S : AddSubgroup B₂ := (d₂.ker.map f₂) ⊔ e₁.range
      have hbS : b ∉ S := by
        intro h
        obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.1 h
        obtain ⟨a, ha, rfl⟩ := hy
        refine hn ⟨a, ha, ?_⟩
        rw [← hyz, add_sub_cancel_left]; exact hz
      obtain ⟨ψ, hψ, hψb⟩ := OMA_H_S.char_sep S b hbS
      have h3 : ψ.comp e₁ = 0 := by
        ext x; exact hψ _ (AddSubgroup.mem_sup_right ⟨x, rfl⟩)
      obtain ⟨χ, hχ⟩ := hA ψ h3 (OMA_H_S.fac d₂ (ψ.comp f₂) (fun a ha =>
        hψ _ (AddSubgroup.mem_sup_left ⟨a, ha, rfl⟩)))
      apply hψb
      rw [hχ]
      show χ (e₂ b) = 0
      rw [hb, map_zero]
