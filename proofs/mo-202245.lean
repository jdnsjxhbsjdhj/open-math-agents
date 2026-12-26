import OMAStatements.S_mo_202245

open OMA.S_mo_202245

theorem OMA.solution : type_of% @OMA.S_mo_202245.main := by
  intro V W M _ _ _ x hx G _ _ hVW R hR
  rcases hVW with ⟨K, _, _, φ, _, hW, hV⟩
  let f : M × G →* M × K := MonoidHom.prodMap (MonoidHom.id M) φ
  let RK : Submonoid (M × K) := R.map f
  have hRK : IsRelMorphism RK := by
    intro m
    rcases hR m with ⟨g, hg⟩
    exact ⟨φ g, (m, g), hg, rfl⟩
  let j : VKernel W M × φ.ker →* M × G :=
    MonoidHom.prodMap (VKernel W M).subtype φ.ker.subtype
  let R' : Submonoid (VKernel W M × φ.ker) := R.comap j
  have hR' : IsRelMorphism R' := by
    intro y
    have hy : ((y : M), (1 : K)) ∈ RK := y.property K hW RK hRK
    rcases hy with ⟨⟨m, g⟩, hmg, heq⟩
    have hm : m = (y : M) := congrArg Prod.fst heq
    have hg1 : φ g = 1 := congrArg Prod.snd heq
    subst hm
    exact ⟨⟨g, hg1⟩, hmg⟩
  exact hx φ.ker hV R' hR'
