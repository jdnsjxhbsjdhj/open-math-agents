import OMAStatements.S_mo_370198

noncomputable section
open TopCat TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
namespace OMA.S_mo_370198

private lemma natural {Y : Scheme} {E F : Y.Modules} (a : E ⟶ F)
    {W U : Y.Opens} (i : W ≤ U) (t : Γ(E, U)) :
    F.presheaf.map (homOfLE i).op ((a.app U).hom t) =
      (a.app W).hom (E.presheaf.map (homOfLE i).op t) := by
  exact ConcreteCategory.congr_hom (a.mapPresheaf.naturality (homOfLE i).op).symm t

private lemma lastPower {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : R) (t : M) (ht : t ≠ 0) (n : ℕ) (hn : s ^ n • t = 0) :
    ∃ k : ℕ, s ^ k • t ≠ 0 ∧ s • (s ^ k • t) = 0 := by
  induction n with
  | zero => simp [ht] at hn
  | succ n ih =>
    by_cases h : s ^ n • t = 0
    · exact ih h
    · exact ⟨n, h, by rw [← mul_smul, ← pow_succ']; exact hn⟩

private lemma extendZero {Y : Scheme} (F : Y.Modules) (U V : Y.Opens)
    (cover : U ⊔ V = ⊤) (z : Γ(F, U))
    (hz : ∀ (W : Y.Opens) (i : W ≤ U), W ≤ V →
      F.presheaf.map (homOfLE i).op z = 0) :
    ∃ w : Γ(F, ⊤), F.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op w = z ∧
      F.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op w = 0 := by
  let H : TopCat.Sheaf Ab Y.toTopCat := ⟨F.presheaf, F.isSheaf⟩
  let C : Bool → Y.Opens := fun b => cond b U V
  let v : (b : Bool) → Γ(F, C b) := fun b => match b with
    | true => z
    | false => 0
  have cv : ⊤ ≤ iSup C := cover ▸ (show U ⊔ V ≤ iSup C from
    sup_le (le_iSup C true) (le_iSup C false))
  have compat : TopCat.Presheaf.IsCompatible F.presheaf C v := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact (map_zero _).trans (hz (V ⊓ U) inf_le_right inf_le_left).symm
    · exact (hz (U ⊓ V) inf_le_left inf_le_right).trans (map_zero _).symm
    · rfl
  obtain ⟨w, hw, _⟩ := H.existsUnique_gluing' C ⊤ (fun _ => homOfLE le_top) cv v compat
  exact ⟨w, hw true, hw false⟩

end OMA.S_mo_370198
open OMA.S_mo_370198

theorem OMA.solution : type_of% @OMA.S_mo_370198.main := by
  intro Y E F G a d y hc U _hu hy s hs ha frame hd hq T j hj ht hoff
  let V : Y.Opens := ⟨{y}ᶜ, hc.isOpen_compl⟩
  have cover (W : Y.Opens) (h : y ∈ W) : W ⊔ V = ⊤ := by
    apply top_unique
    intro p _
    by_cases hp : p = y
    · exact Or.inl (hp.symm ▸ h)
    · exact Or.inr hp
  have away (W : Y.Opens) (h : y ∉ W) (z : Γ(T, W)) : z = 0 := by
    apply TopCat.Presheaf.section_ext (⟨T.presheaf, T.isSheaf⟩ : TopCat.Sheaf Ab Y.toTopCat) W z 0
    intro p hp
    exact (hoff p (fun e => h (e ▸ hp))).elim _ _
  obtain ⟨g, hg⟩ := exists_ne (0 : T.presheaf.stalk y)
  obtain ⟨B, hb, b, hbg⟩ := T.presheaf.exists_germ_eq g
  obtain ⟨q, hqB, _⟩ := extendZero T B V (cover B hb) b
    (fun W _ i => away W (fun h => (i h) rfl) _)
  let u : Γ(T, U) := T.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op q
  have ug : T.presheaf.germ U y hy u = g := by
    unfold u
    rw [T.presheaf.germ_res_apply, ← T.presheaf.germ_res_apply
      (homOfLE (show B ≤ ⊤ from le_top)) y hb q, hqB, hbg]
  have un : u ≠ 0 := by
    intro h
    rw [h, map_zero] at ug
    exact hg ug.symm
  let t := (j.app U).hom u
  have tn : t ≠ 0 := fun h => un (hj (h.trans (map_zero _).symm))
  have supp (W : Y.Opens) (i : W ≤ U) (h : y ∉ W) :
      E.presheaf.map (homOfLE i).op t = 0 := by
    unfold t
    rw [natural j i u, away W h (T.presheaf.map (homOfLE i).op u), map_zero]
  let x := (a.app U).hom t
  have hx : x ≠ 0 := fun h => tn (ha (h.trans (map_zero _).symm))
  have vanish (W : Y.Opens) (i : W ≤ U) (h : y ∉ W) :
      F.presheaf.map (homOfLE i).op x = 0 := by
    rw [show x = _ from rfl, natural a i t, supp W i h, map_zero]
  obtain ⟨e, he⟩ := hq s
  have hl := (he x).symm
  rw [vanish _ _ hs, map_zero] at hl
  obtain ⟨⟨r, hr⟩, hkill⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers s) _).mp hl
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hr
  obtain ⟨k, hk, hk'⟩ := lastPower s x hx n hkill
  have cv := cover U hy
  obtain ⟨w, hw, hv⟩ := extendZero F U V cv (s ^ k • x) (by
    intro W i j
    rw [F.map_smul, vanish W i (fun h => (j h) rfl), smul_zero])
  have dz : (d.app U).hom (s ^ k • x) = 0 :=
    frame.injective (by rw [hd, hk', map_zero])
  have dw : (d.app ⊤).hom w = 0 := by
    let H : TopCat.Sheaf Ab Y.toTopCat := ⟨G.presheaf, G.isSheaf⟩
    let C : Bool → Y.Opens := fun b => cond b U V
    have hC : ⊤ ≤ iSup C := cv ▸ (show U ⊔ V ≤ iSup C from
      sup_le (le_iSup C true) (le_iSup C false))
    apply H.eq_of_locally_eq' C ⊤ (fun _ => homOfLE le_top) hC
    intro b
    change G.presheaf.map (homOfLE (show C b ≤ ⊤ from le_top)).op ((d.app ⊤).hom w) =
      G.presheaf.map (homOfLE (show C b ≤ ⊤ from le_top)).op 0
    rw [natural, map_zero]
    cases b
    · change (d.app V).hom _ = 0
      rw [hv, map_zero]
    · change (d.app U).hom _ = 0
      rw [hw, dz]
  intro inj
  have wz := inj (dw.trans (map_zero _).symm)
  rw [wz, map_zero] at hw
  exact hk hw.symm
