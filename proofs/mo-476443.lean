import OMAStatements.S_mo_476443
import Mathlib

namespace OMA.P_mo_476443

open CategoryTheory TopologicalSpace OMA.S_mo_476443

private lemma res_comp {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    {U V W : Opens X} (h1 : U ≤ V) (h2 : V ≤ W) (s : F.obj.obj (Opposite.op W)) :
    F.obj.map (homOfLE h1).op (F.obj.map (homOfLE h2).op s) =
    F.obj.map (homOfLE (h1.trans h2)).op s := by
  have hc : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op :=
    Subsingleton.elim _ _
  rw [← hc, F.obj.map_comp]
  rfl

private lemma part1 {X : TopCat.{u}} {F' F F'' : TopCat.Sheaf AddCommGrpCat.{u} X}
    (ι : F' ⟶ F) (π : F ⟶ F'')
    (hι : ∀ U : Opens X, Function.Injective (ι.hom.app (Opposite.op U)))
    (hex : ∀ (U : Opens X) (x : F.obj.obj (Opposite.op U)),
      π.hom.app (Opposite.op U) x = 0 ↔ ∃ y : F'.obj.obj (Opposite.op U), ι.hom.app (Opposite.op U) y = x) :
    (∀ s : F'.obj.obj (Opposite.op ⊤), s ∈ compactSupp F' ↔ ι.hom.app (Opposite.op ⊤) s ∈ compactSupp F) ∧
    (∀ s : F.obj.obj (Opposite.op ⊤), s ∈ compactSupp F → π.hom.app (Opposite.op ⊤) s ∈ compactSupp F'') ∧
    (∀ s : F.obj.obj (Opposite.op ⊤), s ∈ compactSupp F →
      (π.hom.app (Opposite.op ⊤) s = 0 ↔ ∃ r ∈ compactSupp F', ι.hom.app (Opposite.op ⊤) r = s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s; constructor
    · rintro ⟨K, hK, hKc, hs⟩
      refine ⟨K, hK, hKc, ?_⟩
      let U : Opens X := ⟨Kᶜ, hKc.isOpen_compl⟩
      have hn := congrArg (fun φ => φ s) (ι.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      change ι.hom.app (Opposite.op U) (F'.obj.map _ s) = F.obj.map _ (ι.hom.app (Opposite.op ⊤) s) at hn
      rw [← hn, hs, map_zero]
    · rintro ⟨K, hK, hKc, hs⟩
      refine ⟨K, hK, hKc, hι ⟨Kᶜ, hKc.isOpen_compl⟩ ?_⟩
      let U : Opens X := ⟨Kᶜ, hKc.isOpen_compl⟩
      have hn := congrArg (fun φ => φ s) (ι.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      change ι.hom.app (Opposite.op U) (F'.obj.map _ s) = F.obj.map _ (ι.hom.app (Opposite.op ⊤) s) at hn
      rw [hn, hs, map_zero]
  · rintro s ⟨K, hK, hKc, hs⟩
    refine ⟨K, hK, hKc, ?_⟩
    let U : Opens X := ⟨Kᶜ, hKc.isOpen_compl⟩
    have hn := congrArg (fun φ => φ s) (π.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op)
    change π.hom.app (Opposite.op U) (F.obj.map _ s) = F''.obj.map _ (π.hom.app (Opposite.op ⊤) s) at hn
    rw [← hn, hs, map_zero]
  · rintro s ⟨K, hK, hKc, hs⟩
    constructor
    · intro h0
      obtain ⟨r, hr⟩ := (hex ⊤ s).mp h0
      refine ⟨r, ⟨K, hK, hKc, hι ⟨Kᶜ, hKc.isOpen_compl⟩ ?_⟩, hr⟩
      let U : Opens X := ⟨Kᶜ, hKc.isOpen_compl⟩
      have hn := congrArg (fun φ => φ r) (ι.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      change ι.hom.app (Opposite.op U) (F'.obj.map _ r) = F.obj.map _ (ι.hom.app (Opposite.op ⊤) r) at hn
      rw [hn, hr, hs, map_zero]
    · rintro ⟨r, _, rfl⟩
      exact (hex ⊤ _).mpr ⟨r, rfl⟩

private lemma part2 {X : TopCat.{u}} {F' F F'' : TopCat.Sheaf AddCommGrpCat.{u} X}
    (ι : F' ⟶ F) (π : F ⟶ F'')
    (hι : ∀ U : Opens X, Function.Injective (ι.hom.app (Opposite.op U)))
    (hex : ∀ (U : Opens X) (x : F.obj.obj (Opposite.op U)),
      π.hom.app (Opposite.op U) x = 0 ↔ ∃ y : F'.obj.obj (Opposite.op U), ι.hom.app (Opposite.op U) y = x)
    (hfl : isFlasque F') (hsurj : isLocallySurjective π) :
    (∀ (s : F''.obj.obj (Opposite.op ⊤)) (K : Set X) (_ : IsCompact K) (hKc : IsClosed K),
      F''.obj.map (homOfLE (le_top : (⟨Kᶜ, hKc.isOpen_compl⟩ : Opens X) ≤ ⊤)).op s = 0 →
      ∃ t : F.obj.obj (Opposite.op ⊤),
        π.hom.app (Opposite.op ⊤) t = s ∧
        F.obj.map (homOfLE (le_top : (⟨Kᶜ, hKc.isOpen_compl⟩ : Opens X) ≤ ⊤)).op t = 0) ∧
    (isFlasque F → isFlasque F'') := by
  have hglobal : ∀ (U : Opens X) (s : F''.obj.obj (Opposite.op U)),
      ∃ t : F.obj.obj (Opposite.op U), π.hom.app (Opposite.op U) t = s := by
    intro U s
    let P := { p : Σ V : Opens X, F.obj.obj (Opposite.op V) //
      ∃ hVU : p.1 ≤ U, π.hom.app (Opposite.op p.1) p.2 = F''.obj.map (homOfLE hVU).op s }
    letI : PartialOrder P :=
      { le := fun a b => ∃ h : a.1.1 ≤ b.1.1, F.obj.map (homOfLE h).op b.1.2 = a.1.2
        le_refl := fun a => ⟨le_rfl, by
          have : (homOfLE (le_rfl : a.1.1 ≤ a.1.1)).op = 𝟙 _ := Subsingleton.elim _ _
          rw [this, F.obj.map_id]; rfl⟩
        le_trans := fun a b c ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨h1.trans h2, by
          rw [← res_comp F h1 h2 c.1.2, e2, e1]⟩
        le_antisymm := fun a b ⟨h1, e1⟩ ⟨h2, e2⟩ => by
          have heq : a.1.1 = b.1.1 := le_antisymm h1 h2
          apply Subtype.ext
          rcases a with ⟨⟨Va, ta⟩, ha⟩
          rcases b with ⟨⟨Vb, tb⟩, hb⟩
          dsimp only at heq h1 h2 e1 e2
          subst heq
          have : (homOfLE (le_rfl : Va ≤ Va)).op = 𝟙 _ := Subsingleton.elim _ _
          rw [this, F.obj.map_id] at e1
          exact congrArg (Sigma.mk Va) e1.symm }
    have hchain : ∀ c : Set P, IsChain (· ≤ ·) c → ∃ ub : P, ∀ a ∈ c, a ≤ ub := by
      intro c hc
      let W : Opens X := ⨆ a : c, a.1.1.1
      have hWU : W ≤ U := iSup_le fun a => a.1.2.choose
      let sf : ∀ a : c, F.obj.obj (Opposite.op a.1.1.1) := fun a => a.1.1.2
      have hcompat : TopCat.Presheaf.IsCompatible F.obj (fun a : c => a.1.1.1) sf := by
        intro a b
        change F.obj.map (homOfLE (inf_le_left : a.1.1.1 ⊓ b.1.1.1 ≤ a.1.1.1)).op a.1.1.2 =
          F.obj.map (homOfLE (inf_le_right : a.1.1.1 ⊓ b.1.1.1 ≤ b.1.1.1)).op b.1.1.2
        rcases hc.total a.2 b.2 with ⟨hab, hmap⟩ | ⟨hba, hmap⟩
        · rw [← hmap, res_comp F inf_le_left hab b.1.1.2]
        · rw [← hmap, res_comp F inf_le_right hba a.1.1.2]
      have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F.obj).mp F.property
      obtain ⟨tW, htW, _⟩ := hsh (fun a : c => a.1.1.1) sf hcompat
      have hpi : π.hom.app (Opposite.op W) tW = F''.obj.map (homOfLE hWU).op s := by
        have hsh2 := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F''.obj).mp F''.property
        let sfc : ∀ a : c, F''.obj.obj (Opposite.op a.1.1.1) :=
          fun a => F''.obj.map (homOfLE (le_iSup (fun b : c => b.1.1.1) a)).op (F''.obj.map (homOfLE hWU).op s)
        have hcomp2 : TopCat.Presheaf.IsCompatible F''.obj (fun a : c => a.1.1.1) sfc := by
          intro a b
          change F''.obj.map (homOfLE inf_le_left).op (F''.obj.map _ (F''.obj.map _ s)) =
            F''.obj.map (homOfLE inf_le_right).op (F''.obj.map _ (F''.obj.map _ s))
          rw [res_comp, res_comp, res_comp, res_comp]
        exact (hsh2 (fun a : c => a.1.1.1) sfc hcomp2).unique
          (fun a => by
            have hle : a.1.1.1 ≤ W := le_iSup (fun b : c => b.1.1.1) a
            have hn := congrArg (fun φ => φ tW) (π.hom.naturality (homOfLE hle).op)
            change π.hom.app _ (F.obj.map _ tW) = F''.obj.map _ (π.hom.app _ tW) at hn
            change F''.obj.map (homOfLE hle).op (π.hom.app (Opposite.op W) tW) = sfc a
            have hta : F.obj.map (homOfLE hle).op tW = sf a :=
              (congrArg (fun φ => F.obj.map φ tW) (Subsingleton.elim _ _)).trans (htW a)
            rw [← hn, hta, a.1.2.choose_spec]
            change F''.obj.map (homOfLE _).op s = F''.obj.map (homOfLE hle).op (F''.obj.map (homOfLE hWU).op s)
            exact (res_comp F'' hle hWU s).symm)
          (fun a => rfl)
      refine ⟨⟨⟨W, tW⟩, hWU, hpi⟩, fun a ha => ⟨le_iSup (fun b : c => b.1.1.1) ⟨a, ha⟩, htW ⟨a, ha⟩⟩⟩
    obtain ⟨m, hm⟩ := zorn_le hchain
    have hm_eq : m.1.1 = U := by
      apply le_antisymm m.2.choose
      intro x hx
      by_contra hxnot
      obtain ⟨W, hWU, hxW, u, hu⟩ := hsurj U s x hx
      let I : Opens X := m.1.1 ⊓ W
      have hm_le : m.1.1 ≤ U := m.2.choose
      let diff : F.obj.obj (Opposite.op I) :=
        F.obj.map (homOfLE inf_le_left).op m.1.2 - F.obj.map (homOfLE inf_le_right).op u
      have hdiff0 : π.hom.app (Opposite.op I) diff = 0 := by
        rw [map_sub]
        have h1 := congrArg (fun φ => φ m.1.2) (π.hom.naturality (homOfLE (inf_le_left : I ≤ m.1.1)).op)
        have h2 := congrArg (fun φ => φ u) (π.hom.naturality (homOfLE (inf_le_right : I ≤ W)).op)
        change π.hom.app _ (F.obj.map _ m.1.2) = F''.obj.map _ (π.hom.app _ m.1.2) at h1
        change π.hom.app _ (F.obj.map _ u) = F''.obj.map _ (π.hom.app _ u) at h2
        rw [h1, h2, m.2.choose_spec, hu, res_comp F'' inf_le_left hm_le s,
            res_comp F'' inf_le_right hWU s, sub_self]
      obtain ⟨r₀, hr₀⟩ := (hex I diff).mp hdiff0
      obtain ⟨r, hr⟩ := hfl (inf_le_right : I ≤ W) r₀
      let u' : F.obj.obj (Opposite.op W) := u + ι.hom.app (Opposite.op W) r
      have hu'_pi : π.hom.app (Opposite.op W) u' = F''.obj.map (homOfLE hWU).op s := by
        rw [map_add, hu, (hex W _).mpr ⟨r, rfl⟩, add_zero]
      have hagree : F.obj.map (homOfLE (inf_le_left : I ≤ m.1.1)).op m.1.2 =
          F.obj.map (homOfLE (inf_le_right : I ≤ W)).op u' := by
        rw [map_add]
        have hn := congrArg (fun φ => φ r) (ι.hom.naturality (homOfLE (inf_le_right : I ≤ W)).op)
        change ι.hom.app _ (F'.obj.map _ r) = F.obj.map _ (ι.hom.app _ r) at hn
        rw [← hn, hr, hr₀]
        simp [diff]
      let cov : ULift.{u} Bool → Opens X := fun b => if b.down then m.1.1 else W
      let secs : ∀ b : ULift.{u} Bool, F.obj.obj (Opposite.op (cov b)) := fun b =>
        match b with | ⟨true⟩ => m.1.2 | ⟨false⟩ => u'
      have hcompat : TopCat.Presheaf.IsCompatible F.obj cov secs := by
        rintro ⟨b₁⟩ ⟨b₂⟩
        cases b₁ <;> cases b₂
        · rfl
        · have hle : W ⊓ m.1.1 ≤ I := fun y hy => ⟨hy.2, hy.1⟩
          have h1 : F.obj.map ((cov ⟨false⟩).infLELeft (cov ⟨true⟩)).op (secs ⟨false⟩) =
              F.obj.map (homOfLE (inf_le_left : W ⊓ m.1.1 ≤ W)).op u' := rfl
          have h2 : F.obj.map ((cov ⟨false⟩).infLERight (cov ⟨true⟩)).op (secs ⟨true⟩) =
              F.obj.map (homOfLE (inf_le_right : W ⊓ m.1.1 ≤ m.1.1)).op m.1.2 := rfl
          rw [h1, h2, ← res_comp F hle (inf_le_right : I ≤ W) u',
              ← res_comp F hle (inf_le_left : I ≤ m.1.1) m.1.2, hagree]
        · exact (congrArg (fun φ => F.obj.map φ m.1.2) (Subsingleton.elim _ _)).trans
            (hagree.trans (congrArg (fun φ => F.obj.map φ u') (Subsingleton.elim _ _)))
        · rfl
      have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F.obj).mp F.property
      obtain ⟨tVW, htVW, _⟩ := hsh cov secs hcompat
      let VW : Opens X := ⨆ b : ULift.{u} Bool, cov b
      have hVW_le : VW ≤ U := iSup_le fun ⟨b⟩ => by cases b; exact hWU; exact hm_le
      have hpiVW : π.hom.app (Opposite.op VW) tVW = F''.obj.map (homOfLE hVW_le).op s := by
        have hsh2 := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F''.obj).mp F''.property
        let sfc : ∀ b : ULift.{u} Bool, F''.obj.obj (Opposite.op (cov b)) :=
          fun b => F''.obj.map (homOfLE (le_iSup cov b)).op (F''.obj.map (homOfLE hVW_le).op s)
        have hcomp2 : TopCat.Presheaf.IsCompatible F''.obj cov sfc := by
          intro b₁ b₂
          change F''.obj.map (homOfLE inf_le_left).op (F''.obj.map _ (F''.obj.map _ s)) =
            F''.obj.map (homOfLE inf_le_right).op (F''.obj.map _ (F''.obj.map _ s))
          rw [res_comp, res_comp, res_comp, res_comp]
        exact (hsh2 cov sfc hcomp2).unique
          (fun ⟨b⟩ => by
            have hle : cov ⟨b⟩ ≤ VW := le_iSup cov ⟨b⟩
            have hn := congrArg (fun φ => φ tVW) (π.hom.naturality (homOfLE hle).op)
            change π.hom.app _ (F.obj.map _ tVW) = F''.obj.map _ (π.hom.app _ tVW) at hn
            change F''.obj.map (homOfLE hle).op (π.hom.app (Opposite.op VW) tVW) = sfc ⟨b⟩
            have htb : F.obj.map (homOfLE hle).op tVW = secs ⟨b⟩ :=
              (congrArg (fun φ => F.obj.map φ tVW) (Subsingleton.elim _ _)).trans (htVW ⟨b⟩)
            rw [← hn, htb]
            cases b
            · simp only [secs, sfc, res_comp]; exact hu'_pi
            · simp only [secs, sfc, res_comp]; exact m.2.choose_spec)
          (fun _ => rfl)
      let m' : P := ⟨⟨VW, tVW⟩, hVW_le, hpiVW⟩
      have hle_mm' : m ≤ m' :=
        ⟨le_iSup cov ⟨true⟩, (congrArg (fun φ => F.obj.map φ tVW) (Subsingleton.elim _ _)).trans (htVW ⟨true⟩)⟩
      have heq_mm' : m = m' := le_antisymm hle_mm' (hm hle_mm')
      have : x ∈ m.1.1 := by
        rw [heq_mm']
        exact Opens.mem_iSup.mpr ⟨⟨false⟩, hxW⟩
      exact hxnot this
    refine ⟨F.obj.map (homOfLE hm_eq.symm.le).op m.1.2, ?_⟩
    have hn := congrArg (fun φ => φ m.1.2) (π.hom.naturality (homOfLE hm_eq.symm.le).op)
    change π.hom.app _ (F.obj.map _ m.1.2) = F''.obj.map _ (π.hom.app _ m.1.2) at hn
    rw [hn, m.2.choose_spec, res_comp F'' hm_eq.symm.le m.2.choose s]
    have : (homOfLE (hm_eq.symm.le.trans m.2.choose)).op = 𝟙 (Opposite.op U) := Subsingleton.elim _ _
    rw [this, F''.obj.map_id]; rfl
  refine ⟨?_, ?_⟩
  · intro s K hK hKc hsK
    obtain ⟨t₀, ht₀⟩ := hglobal ⊤ s
    let U : Opens X := ⟨Kᶜ, hKc.isOpen_compl⟩
    have hπ0 : π.hom.app (Opposite.op U) (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op t₀) = 0 := by
      have hn := congrArg (fun φ => φ t₀) (π.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      change π.hom.app _ (F.obj.map _ t₀) = F''.obj.map _ (π.hom.app _ t₀) at hn
      rw [hn, ht₀, hsK]
    obtain ⟨r₁, hr₁⟩ := (hex U _).mp hπ0
    obtain ⟨r, hr⟩ := hfl (le_top : U ≤ ⊤) r₁
    refine ⟨t₀ - ι.hom.app (Opposite.op ⊤) r, ?_, ?_⟩
    · rw [map_sub, ht₀, (hex ⊤ _).mpr ⟨r, rfl⟩, sub_zero]
    · rw [map_sub]
      have hn := congrArg (fun φ => φ r) (ι.hom.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      change ι.hom.app _ (F'.obj.map _ r) = F.obj.map _ (ι.hom.app _ r) at hn
      rw [← hn, hr, hr₁, sub_self]
  · intro hflF U V hUV s
    obtain ⟨tU, htU⟩ := hglobal U s
    obtain ⟨tV, htV⟩ := hflF hUV tU
    refine ⟨π.hom.app (Opposite.op V) tV, ?_⟩
    have hn := congrArg (fun φ => φ tV) (π.hom.naturality (homOfLE hUV).op)
    change π.hom.app _ (F.obj.map _ tV) = F''.obj.map _ (π.hom.app _ tV) at hn
    rw [← hn, htV, htU]

private def godementZero (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    TopCat.Sheaf AddCommGrpCat.{u} X where
  obj :=
    { obj := fun U => AddCommGrpCat.of (U.unop → A)
      map := fun {U V} h => AddCommGrpCat.ofHom
        { toFun := fun f x => f ⟨x.1, (leOfHom h.unop) x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr <| by
    intro ι U sf hcompat
    classical
    refine ⟨fun x =>
      sf (Opens.mem_iSup.mp x.2).choose ⟨x.1, (Opens.mem_iSup.mp x.2).choose_spec⟩, ?_, ?_⟩
    · intro i; ext ⟨x, hx⟩
      let j := (Opens.mem_iSup.mp (Opens.mem_iSup.mpr ⟨i, hx⟩ : x ∈ ⨆ k, U k)).choose
      have hj : x ∈ U j := (Opens.mem_iSup.mp (Opens.mem_iSup.mpr ⟨i, hx⟩ : x ∈ ⨆ k, U k)).choose_spec
      have hc := congrArg (fun f : ↑(U j ⊓ U i) → A => f ⟨x, hj, hx⟩) (hcompat j i)
      exact hc
    · intro g hg; ext ⟨x, hx⟩
      let i := (Opens.mem_iSup.mp hx).choose
      have hi : x ∈ U i := (Opens.mem_iSup.mp hx).choose_spec
      exact congrArg (fun f : ↑(U i) → A => f ⟨x, hi⟩) (hg i)

private def locConstSheaf (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    TopCat.Sheaf AddCommGrpCat.{u} X where
  obj :=
    { obj := fun U => AddCommGrpCat.of (locConstSubgroup U.unop A)
      map := fun {U V} h => AddCommGrpCat.ofHom
        { toFun := fun f => ⟨fun x => f.1 ⟨x.1, (leOfHom h.unop) x.2⟩,
            f.2.comp_continuous (continuous_subtype_val.subtype_mk _)⟩
          map_zero' := by ext; rfl
          map_add' := fun _ _ => by ext; rfl }
      map_id := fun _ => by ext; rfl
      map_comp := fun _ _ => by ext; rfl }
  property := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr <| by
    intro ι U sf hcompat
    classical
    let g : ↑(⨆ i, U i) → A := fun x =>
      let i := (Opens.mem_iSup.mp x.2).choose
      (sf i).1 ⟨x.1, (Opens.mem_iSup.mp x.2).choose_spec⟩
    have hg_res : ∀ (i : ι) (x : ↑(U i)), g ⟨x.1, Opens.mem_iSup.mpr ⟨i, x.2⟩⟩ = (sf i).1 x := by
      intro i ⟨x, hx⟩
      let j := (Opens.mem_iSup.mp (Opens.mem_iSup.mpr ⟨i, hx⟩ : x ∈ ⨆ k, U k)).choose
      have hj : x ∈ U j := (Opens.mem_iSup.mp (Opens.mem_iSup.mpr ⟨i, hx⟩ : x ∈ ⨆ k, U k)).choose_spec
      exact congrArg (fun s : locConstSubgroup (U j ⊓ U i) A => s.1 ⟨x, hj, hx⟩) (hcompat j i)
    have hg_lc : IsLocallyConstant g := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro a
      rw [isOpen_iff_forall_mem_open]
      intro ⟨x, hx⟩ hgx
      let i := (Opens.mem_iSup.mp hx).choose
      have hi : x ∈ U i := (Opens.mem_iSup.mp hx).choose_spec
      have hopen_i : IsOpen { y : ↑(U i) | (sf i).1 y = a } :=
        (IsLocallyConstant.iff_isOpen_fiber.mp (sf i).2) a
      have hmem_i : (⟨x, hi⟩ : ↑(U i)) ∈ { y : ↑(U i) | (sf i).1 y = a } := by
        change (sf i).1 ⟨x, hi⟩ = a
        rw [← hg_res i ⟨x, hi⟩]; exact hgx
      obtain ⟨W, hWopen, hWsub⟩ := isOpen_induced_iff.mp hopen_i
      refine ⟨{ y : ↑(⨆ k, U k) | y.1 ∈ W ∩ (U i).1 }, ?_, ?_, ?_⟩
      · rintro ⟨y, hy⟩ ⟨hyW, hyi⟩
        change g ⟨y, hy⟩ = a
        rw [hg_res i ⟨y, hyi⟩]
        have hmem_pre : (⟨y, hyi⟩ : ↑(U i)) ∈ Subtype.val ⁻¹' W := hyW
        rw [hWsub] at hmem_pre
        exact hmem_pre
      · exact (hWopen.inter (U i).2).preimage continuous_subtype_val
      · refine ⟨?_, hi⟩
        have : (⟨x, hi⟩ : ↑(U i)) ∈ Subtype.val ⁻¹' W := by rwa [hWsub]
        exact this
    refine ⟨⟨g, hg_lc⟩, ?_, ?_⟩
    · intro i; apply Subtype.ext; ext x; exact hg_res i x
    · intro h hh; apply Subtype.ext; ext ⟨x, hx⟩
      let i := (Opens.mem_iSup.mp hx).choose
      have hi : x ∈ U i := (Opens.mem_iSup.mp hx).choose_spec
      exact congrArg (fun s : locConstSubgroup (U i) A => s.1 ⟨x, hi⟩) (hh i)

private lemma part3 (A : Type u) [AddCommGroup A] (X : TopCat.{u}) :
    ∃ (C G : TopCat.Sheaf AddCommGrpCat.{u} X) (ι : C ⟶ G),
      isFlasque G ∧
      (∀ U : Opens X, Function.Injective (ι.hom.app (Opposite.op U))) ∧
      (∃ eG : ∀ U : Opens X, G.obj.obj (Opposite.op U) ≃+ (U → A),
        ∀ {U V : Opens X} (h : U ≤ V) (s : G.obj.obj (Opposite.op V)) (x : U),
          eG U (G.obj.map (homOfLE h).op s) x = eG V s ⟨x.1, h x.2⟩) ∧
      (∃ eC : ∀ U : Opens X, C.obj.obj (Opposite.op U) ≃+ locConstSubgroup U A,
        ∀ {U V : Opens X} (h : U ≤ V) (s : C.obj.obj (Opposite.op V)) (x : U),
          (eC U (C.obj.map (homOfLE h).op s)).1 x = (eC V s).1 ⟨x.1, h x.2⟩) := by
  let C := locConstSheaf X A
  let G := godementZero X A
  let ι : C ⟶ G :=
    ⟨{ app := fun U => AddCommGrpCat.ofHom
          { toFun := fun f => f.1
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
       naturality := fun _ _ _ => rfl }⟩
  refine ⟨C, G, ι, ?_, ?_, ⟨fun _ => AddEquiv.refl _, fun _ _ _ => rfl⟩,
    ⟨fun _ => AddEquiv.refl _, fun _ _ _ => rfl⟩⟩
  · intro U V hUV s
    classical
    refine ⟨fun x => if hx : x.1 ∈ U then s ⟨x.1, hx⟩ else 0, ?_⟩
    funext ⟨x, hx⟩
    change (if h : x ∈ U then s ⟨x, h⟩ else 0) = s ⟨x, hx⟩
    rw [dif_pos hx]
  · intro U f g hfg
    exact Subtype.ext hfg

private lemma part4 (A : Type u) [AddCommGroup A] (X Y : TopCat.{u})
    (f : C(X, Y)) (hf : IsProperMap f) :
    (∀ s ∈ compactSuppLocConst Y A, (fun x => s (f x)) ∈ compactSuppLocConst X A) ∧
    (∀ s ∈ compactSuppFun Y A, (fun x => s (f x)) ∈ compactSuppFun X A) := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨hlc, K, hK, hKc, hs⟩
    exact ⟨hlc.comp_continuous f.continuous, f ⁻¹' K, hf.isCompact_preimage hK,
      hKc.preimage f.continuous, fun x hx => hs (f x) hx⟩
  · rintro s ⟨K, hK, hKc, hs⟩
    exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, hKc.preimage f.continuous,
      fun x hx => hs (f x) hx⟩

private lemma part5 :
    ∃ (f : C(ℝ, PUnit.{1})) (s : PUnit.{1} → ℤ),
      s ∈ compactSuppLocConst (TopCat.of PUnit.{1}) ℤ ∧
      (fun x => s (f x)) ∉ compactSuppLocConst (TopCat.of ℝ) ℤ := by
  refine ⟨⟨fun _ => PUnit.unit, continuous_const⟩, fun _ => 1, ?_, ?_⟩
  · exact ⟨IsLocallyConstant.const 1, Set.univ, isCompact_univ, isClosed_univ,
      fun x hx => absurd (Set.mem_univ x) hx⟩
  · rintro ⟨_, K, hK, _, hvan⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    have hnot : (max R 0 + 1 : ℝ) ∉ K := fun hmem => by
      have := hR hmem
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      have hpos : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
      rw [abs_of_nonneg hpos] at this
      linarith [le_max_left R 0]
    exact one_ne_zero (hvan _ hnot)

end OMA.P_mo_476443

theorem OMA.solution : type_of% @OMA.S_mo_476443.main :=
  ⟨fun ι π hι hex => OMA.P_mo_476443.part1 ι π hι hex,
   fun ι π hι hex hfl hsurj => OMA.P_mo_476443.part2 ι π hι hex hfl hsurj,
   fun A _ X => OMA.P_mo_476443.part3 A X,
   fun A _ X Y f hf => OMA.P_mo_476443.part4 A X Y f hf,
   OMA.P_mo_476443.part5⟩
