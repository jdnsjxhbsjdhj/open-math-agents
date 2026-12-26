import OMAStatements.S_mo_430780
import Mathlib

section
open OMA.S_mo_430780 CategoryTheory

def H {X : ModuleCat ℤ} {T} [AddCommGroup T] (g : X →+ T) : X ⟶ ModuleCat.of ℤ T :=
  ModuleCat.ofHom { g with map_smul' := map_intCast_smul g ℤ ℤ }

theorem OMA.solution : type_of% @OMA.S_mo_430780.main :=
  ⟨fun C _ W _ => ⟨fun D _ L _ => ⟨Localization.exists_leftFraction L W,
      by simp [MorphismProperty.map_eq_iff_postcomp L W], MorphismProperty.LeftFraction.map_eq_iff L W⟩,
    fun E _ F hF => open MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget in
      ⟨_, fac F hF, fun G hG => uniq _ _ (by rw [hG, fac])⟩⟩,
  { id_mem _ := ⟨fun x hx => ⟨1, one_pos, by simpa using hx⟩, fun y => ⟨1, one_pos, y, by simp⟩⟩
    comp_mem f g hf hg := ⟨fun x hx =>
        let ⟨m, hm, h⟩ := hg.1 (f x) hx
        let ⟨n, hn, h⟩ := hf.1 (m • x) (by simpa using h)
        ⟨n * m, mul_pos hn hm, by simpa [mul_smul] using h⟩,
      fun z =>
        let ⟨m, hm, y, hy⟩ := hg.2 z
        let ⟨n, hn, x, hx⟩ := hf.2 y
        ⟨n * m, mul_pos hn hm, x, by simp [hx, hy, mul_smul]⟩⟩
    exists_leftFraction X Y φ := by
      let R := ((-φ.s.hom).prod φ.f.hom).toAddMonoidHom.range
      refine ⟨⟨H ((QuotientAddGroup.mk' R).comp (.inl _ _)), H ((QuotientAddGroup.mk' R).comp (.inr _ _)),
        fun y hy => ?_, fun w => ?_⟩, ?_⟩
      · simp [H, R] at hy
        obtain ⟨a, h, rfl⟩ := hy
        obtain ⟨n, hn, h⟩ := φ.hs.1 a h
        exact ⟨n, hn, by rw [← map_zsmul, h, map_zero]⟩
      · obtain ⟨⟨x, y⟩, rfl⟩ := QuotientAddGroup.mk'_surjective R w
        obtain ⟨n, hn, a, ha⟩ := φ.hs.2 x
        exact ⟨n, hn, n • y + φ.f a, by
          rw [← map_zsmul]; exact QuotientAddGroup.eq.2 ⟨-a, by simp [ha]⟩⟩
      · ext a
        simp [H]
        exact QuotientAddGroup.eq.2 ⟨-a, by simp⟩
    ext _ _ _ f₁ f₂ s hs h := ⟨_, H (f₁.hom - f₂.hom).range.mkQ.toAddMonoidHom,
      ⟨fun y hy => by
        obtain ⟨x, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
        obtain ⟨n, hn, a, ha⟩ := hs.2 x
        exact ⟨n, hn, by simpa [ha, smul_sub, sub_eq_zero] using ConcreteCategory.congr_hom h a⟩,
      fun w => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ w
        exact ⟨1, one_pos, y, by simp [H]⟩⟩,
      by ext x; exact (Submodule.Quotient.eq _).2 ⟨x, rfl⟩⟩ },
  fun f g => ⟨fun hf hfg => ⟨fun y hy =>
      let ⟨m, hm, x, hx⟩ := hf.2 y
      let ⟨n, hn, h⟩ := hfg.1 x (by simp [hx, hy])
      ⟨n * m, mul_pos hn hm, by rw [Nat.cast_mul, mul_smul, ← hx, ← map_zsmul, h, map_zero]⟩,
    fun z =>
      let ⟨n, hn, x, hx⟩ := hfg.2 z
      ⟨n, hn, f x, hx⟩⟩,
    fun hg hfg => ⟨fun x hx => hfg.1 x (by simp [hx]), fun y =>
      let ⟨m, hm, x, hx⟩ := hfg.2 (g y)
      let ⟨n, hn, h⟩ := hg.1 (f x - m • y) (by simpa [sub_eq_zero] using hx)
      ⟨n * m, mul_pos hn hm, n • x, by simpa [sub_eq_zero, smul_sub, mul_smul] using h⟩⟩⟩,
  ⟨fun x hx => ⟨1, one_pos, by simpa [mulTwoZ] using hx⟩, fun y => ⟨2, two_pos, y, rfl⟩⟩,
  fun _ => by
    obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso mulTwoZ).2 (1 : ℤ)
    simp [mulTwoZ] at hx
    omega⟩

end
