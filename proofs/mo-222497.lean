import OMAStatements.S_mo_222497
import Mathlib.Tactic

open OMA.S_mo_222497

namespace OMA.S_mo_222497.Proof

universe u

/-! ### Part 1: `OD`, `HOD`, and Automorphism Rigidity -/

section HODTheory

lemma mem_asymm {W : Type u} (M : SetModel W) {x y : W} (hxy : M.mem x y) : ¬ M.mem y x := by
  have h : ∀ a b : W, M.mem a b → ¬ M.mem b a := by
    intro a
    have hacc := M.wf.apply a
    induction hacc with
    | intro a' _ ih =>
      intro b hab hba
      exact ih b hba a' hba hab
  exact h x y hxy

lemma mem_no_3cycle {W : Type u} (M : SetModel W) {x y z : W}
    (hxy : M.mem x y) (hyz : M.mem y z) : ¬ M.mem z x := by
  have h : ∀ a b c : W, M.mem a b → M.mem b c → ¬ M.mem c a := by
    intro a
    have hacc := M.wf.apply a
    induction hacc with
    | intro a' _ ih =>
      intro b c hab hbc hca
      exact ih c hca a' b hca hab hbc
  exact h x y z hxy hyz

lemma mem_isOrdinal {W : Type u} (M : SetModel W) {α x : W}
    (hα : IsOrdinal M α) (hx : M.mem x α) : IsOrdinal M x := by
  refine ⟨?_, ?_⟩
  · intro y z hyx hzy
    have hyα : M.mem y α := hα.1 x y hx hyx
    have hzα : M.mem z α := hα.1 y z hyα hzy
    rcases hα.2 z x hzα hx with h | rfl | h
    · exact h
    · exact False.elim (mem_asymm M hyx hzy)
    · exact False.elim (mem_no_3cycle M h hzy hyx)
  · intro a b ha hb
    exact hα.2 a b (hα.1 x a hx ha) (hα.1 x b hx hb)

lemma ord_isOD {W : Type u} (M : SetModel W) (α : W) (hα : IsOrdinal M α) : IsOD M α := by
  refine ⟨.eq 0 1, 1, fun _ => α, fun _ => hα, fun y => ?_⟩
  simp [Sat, paramEnv]

lemma ord_isHOD {W : Type u} (M : SetModel W) (α : W) (hα : IsOrdinal M α) : IsHOD M α :=
  ⟨{β : W | IsOrdinal M β}, hα, fun _ ha _ hb => mem_isOrdinal M ha hb, fun β hβ => ord_isOD M β hβ⟩

lemma hod_mem {W : Type u} (M : SetModel W) {x y : W} (hx : IsHOD M x) (hyx : M.mem y x) :
    IsHOD M y := by
  obtain ⟨T, hxT, hTtrans, hTOD⟩ := hx
  exact ⟨T, hTtrans x hxT y hyx, hTtrans, hTOD⟩

lemma aut_map_sat {W : Type u} (M : SetModel W) (π : ModelAut M) :
    ∀ (φ : SetFormula) (ρ : ℕ → W), Sat M.mem (π.toEquiv ∘ ρ) φ ↔ Sat M.mem ρ φ := by
  intro φ
  induction φ with
  | mem i j =>
    intro ρ
    exact π.map_mem (ρ i) (ρ j)
  | eq i j =>
    intro ρ
    exact π.toEquiv.injective.eq_iff
  | bot =>
    intro _
    exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro ρ
    simp only [Sat]
    exact imp_congr (ihφ ρ) (ihψ ρ)
  | all φ ih =>
    intro ρ
    simp only [Sat]
    constructor
    · intro h a
      have h' := h (π.toEquiv a)
      have hcomp : consVal (π.toEquiv a) (π.toEquiv ∘ ρ) = π.toEquiv ∘ consVal a ρ := by
        funext n; cases n <;> rfl
      rw [hcomp, ih] at h'
      exact h'
    · intro h a
      have h' := h (π.toEquiv.symm a)
      have hcomp : consVal a (π.toEquiv ∘ ρ) = π.toEquiv ∘ consVal (π.toEquiv.symm a) ρ := by
        funext n; cases n <;> simp [consVal]
      rw [hcomp, ih]
      exact h'

lemma aut_fix_ordinal {W : Type u} (M : SetModel W) (π : ModelAut M) :
    ∀ α : W, IsOrdinal M α → π.toEquiv α = α := by
  intro α
  have hacc := M.wf.apply α
  induction hacc with
  | intro a _ ih =>
    intro ha
    apply M.ext
    intro z
    constructor
    · intro hz
      have hsymm : M.mem (π.toEquiv.symm z) a :=
        (π.map_mem (π.toEquiv.symm z) a).mp (by simpa using hz)
      have hord := mem_isOrdinal M ha hsymm
      have hfix := ih (π.toEquiv.symm z) hsymm hord
      have hz_eq : z = π.toEquiv.symm z := by
        simpa using hfix
      rw [hz_eq]
      exact hsymm
    · intro hz
      have hord := mem_isOrdinal M ha hz
      have hfix := ih z hz hord
      have h := (π.map_mem z a).mpr hz
      rwa [hfix] at h

lemma aut_fix_OD {W : Type u} (M : SetModel W) (π : ModelAut M) (x : W) (hx : IsOD M x) :
    π.toEquiv x = x := by
  obtain ⟨φ, k, αs, hαs, hdef⟩ := hx
  have hsatx : Sat M.mem (paramEnv x αs) φ := (hdef x).mpr rfl
  have hsatπ : Sat M.mem (π.toEquiv ∘ paramEnv x αs) φ := (aut_map_sat M π φ _).mpr hsatx
  have hcomp : π.toEquiv ∘ paramEnv x αs = paramEnv (π.toEquiv x) αs := by
    funext n
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Function.comp_apply, paramEnv]
      split_ifs with h
      · exact aut_fix_ordinal M π (αs ⟨m, h⟩) (hαs ⟨m, h⟩)
      · rfl
  rw [hcomp] at hsatπ
  exact (hdef (π.toEquiv x)).mp hsatπ

lemma aut_fix_HOD {W : Type u} (M : SetModel W) (π : ModelAut M) (x : W) (hx : IsHOD M x) :
    π.toEquiv x = x := by
  obtain ⟨T, hxT, _, hTOD⟩ := hx
  exact aut_fix_OD M π x (hTOD x hxT)

lemma part1 {W : Type u} (M : SetModel W) :
    (∀ α : W, IsOrdinal M α → IsHOD M α) ∧
    (∀ x y : W, IsHOD M x → M.mem y x → IsHOD M y) ∧
    (∀ (π : ModelAut M) (x : W), IsOD M x → π.toEquiv x = x) ∧
    (∀ (π : ModelAut M) (x : W), IsHOD M x → π.toEquiv x = x) ∧
    (∀ V : Set W,
      (∀ a ∈ V, ∀ b : W, M.mem b a → b ∈ V) →
      (∀ y : W, y ∉ V → ∃ π : ModelAut M, (∀ v ∈ V, π.toEquiv v = v) ∧ π.toEquiv y ≠ y) →
      (∀ x : W, IsHOD M x → x ∈ V) ∧
      ((∀ v ∈ V, IsOD M v) → ∀ x : W, IsHOD M x ↔ x ∈ V)) := by
  refine ⟨ord_isHOD M, fun _ _ hx hyx => hod_mem M hx hyx, aut_fix_OD M, aut_fix_HOD M, ?_⟩
  intro V hVtrans hVhom
  have hHOD_sub : ∀ x : W, IsHOD M x → x ∈ V := by
    intro x hx
    by_contra hxV
    obtain ⟨π, _, hmove⟩ := hVhom x hxV
    exact hmove (aut_fix_HOD M π x hx)
  refine ⟨hHOD_sub, fun hVOD x => ⟨hHOD_sub x, fun hxV => ⟨V, hxV, hVtrans, hVOD⟩⟩⟩

end HODTheory

/-! ### Part 2: Levy–Solovay Weak Homogeneity Dichotomy -/

lemma part2 {B : Type u} [BooleanAlgebra B] (hB : IsWeaklyHomogeneousBA B)
    (b : B) (hinv : ∀ π : B ≃o B, π b = b) : b = ⊥ ∨ b = ⊤ := by
  by_contra h
  push Not at h
  have hcb : bᶜ ≠ ⊥ := by
    intro hc
    exact h.2 (by rw [← compl_compl b, hc, compl_bot])
  obtain ⟨π, hπ⟩ := hB b bᶜ h.1 hcb
  rw [hinv π, inf_compl_eq_bot] at hπ
  exact hπ rfl

/-! ### Part 3: Cofinality Preservation under `κ`-c.c. Forcing -/

lemma part3 {P : Type u} [Preorder P] {κ lam : Cardinal.{u}}
    (hκreg : κ.IsRegular) (hlamreg : lam.IsRegular) (hκlam : κ ≤ lam)
    (hcc : HasChainCond P κ)
    {α : Type u} (f : α → Ordinal.{u}) (S : α → Set Ordinal.{u})
    (hα : Cardinal.mk α < lam)
    (hfS : ∀ i : α, f i ∈ S i)
    (hSlt : ∀ i : α, ∀ γ ∈ S i, γ < lam.ord)
    (hdec : ∀ i : α, ∃ dec : S i → P, ∀ x y : S i, x ≠ y → ¬ Compat (dec x) (dec y)) :
    (∀ i : α, Cardinal.mk (S i) < Cardinal.lift.{u + 1} κ) ∧
    ∃ δ : Ordinal.{u}, δ < lam.ord ∧ ∀ i : α, f i < δ := by
  have hSsmall : ∀ i : α, ∃ A : Set P, Nonempty (S i ≃ A) ∧ Cardinal.mk A < κ := by
    intro i
    obtain ⟨dec, hdeci⟩ := hdec i
    have hinj : Function.Injective dec := by
      intro x y hxy
      by_contra hne
      exact hdeci x y hne ⟨dec x, le_rfl, hxy.le⟩
    let A : Set P := Set.range dec
    have hAanti : IsForcingAntichain A := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      exact hdeci x y (fun hxy => hne (congrArg dec hxy))
    exact ⟨A, ⟨Equiv.ofInjective dec hinj⟩, hcc A hAanti⟩
  have hScard : ∀ i : α, Cardinal.mk (S i) < Cardinal.lift.{u + 1} κ := by
    intro i
    obtain ⟨A, ⟨e⟩, hAcard⟩ := hSsmall i
    have hSeq : Cardinal.mk (S i) = Cardinal.lift.{u + 1, u} (Cardinal.mk A) :=
      Quotient.sound ⟨e.trans Equiv.ulift.symm⟩
    rw [hSeq]
    exact Cardinal.lift_lt.mpr hAcard
  refine ⟨hScard, ?_⟩
  -- For each i, reindex S i by A : Type u (with #A < κ ≤ lam = lam.ord.cof)
  have hlim : Order.IsSuccLimit lam.ord := Cardinal.isSuccLimit_ord hlamreg.aleph0_le
  have hcof : lam.ord.cof = lam := hlamreg.cof_ord
  have hbound_i : ∀ i : α, ∃ β : Ordinal.{u}, β < lam.ord ∧ ∀ γ ∈ S i, γ < β := by
    intro i
    obtain ⟨A, ⟨e⟩, hAcard⟩ := hSsmall i
    let g : A → Ordinal.{u} := fun a => Order.succ (e.symm a).1
    have hg_lt : ∀ a : A, g a < lam.ord := fun a => hlim.succ_lt (hSlt i (e.symm a).1 (e.symm a).2)
    have hcard_lt : Cardinal.lift.{u, u} (Cardinal.mk A) < (Ordinal.lift.{u, u} lam.ord).cof := by
      simp only [Cardinal.lift_id, Ordinal.lift_id, hcof]
      exact lt_of_lt_of_le hAcard hκlam
    have hsup_lt : ⨆ a : A, g a < lam.ord :=
      Ordinal.lift_iSup_lt_of_lt_cof hcard_lt hg_lt
    refine ⟨⨆ a : A, g a, hsup_lt, fun γ hγ => ?_⟩
    have hle : g (e ⟨γ, hγ⟩) ≤ ⨆ a : A, g a :=
      le_ciSup Ordinal.bddAbove_of_small (e ⟨γ, hγ⟩)
    have hgeq : g (e ⟨γ, hγ⟩) = Order.succ γ := by simp [g]
    rw [hgeq] at hle
    exact lt_of_lt_of_le (Order.lt_succ γ) hle
  -- Now bound the α-indexed family of upper bounds β_i below lam.ord
  let β : α → Ordinal.{u} := fun i => Classical.choose (hbound_i i)
  have hβ_lt : ∀ i : α, β i < lam.ord := fun i => (Classical.choose_spec (hbound_i i)).1
  have hβ_spec : ∀ i : α, ∀ γ ∈ S i, γ < β i := fun i => (Classical.choose_spec (hbound_i i)).2
  have hα_lt : Cardinal.lift.{u, u} (Cardinal.mk α) < (Ordinal.lift.{u, u} lam.ord).cof := by
    simp only [Cardinal.lift_id, Ordinal.lift_id, hcof]
    exact hα
  have hδ_lt : ⨆ i : α, β i < lam.ord :=
    Ordinal.lift_iSup_lt_of_lt_cof hα_lt hβ_lt
  refine ⟨⨆ i : α, β i, hδ_lt, fun i => ?_⟩
  exact lt_of_lt_of_le (hβ_spec i (f i) (hfS i)) (le_ciSup Ordinal.bddAbove_of_small i)

/-! ### Part 4: Weak Homogeneity and C.C.C. of Cohen Forcing `Add(ω, I)` -/

section CohenForcing

lemma cohenCond_ext {I : Type u} {p q : CohenCond I}
    (hdom : p.dom = q.dom) (hval : ∀ i ∈ p.dom, p.val i = q.val i) : p = q := by
  cases p with | mk dp vp op =>
  cases q with | mk dq vq oq =>
  simp only at hdom hval
  subst hdom
  congr
  funext i
  by_cases hi : i ∈ dp
  · exact hval i hi
  · rw [op i hi, oq i hi]

lemma cohen_compat_of_agree {I : Type u} [DecidableEq I] {p q : CohenCond I}
    (hagree : ∀ i ∈ p.dom ∩ q.dom, p.val i = q.val i) : Compat p q := by
  let r : CohenCond I :=
    { dom := p.dom ∪ q.dom
      val := fun i => if i ∈ p.dom then p.val i else if i ∈ q.dom then q.val i else false
      outside := fun i hi => by
        simp only [Finset.mem_union, not_or] at hi
        simp [hi.1, hi.2] }
  refine ⟨r, ⟨Finset.subset_union_left, fun i hi => by simp [r, hi]⟩,
    ⟨Finset.subset_union_right, fun i hi => ?_⟩⟩
  simp only [r]
  split_ifs with hp
  · exact hagree i (Finset.mem_inter.mpr ⟨hp, hi⟩)
  · simp

/-- Involutive bit-flip order automorphism of `CohenCond I` flipping coordinates in `D`. -/
def cohenFlip {I : Type u} [DecidableEq I] (D : Finset I) (p : CohenCond I) : CohenCond I where
  dom := p.dom
  val i := if i ∈ p.dom then (if i ∈ D then !(p.val i) else p.val i) else false
  outside i hi := by simp [hi]

lemma cohenFlip_invol {I : Type u} [DecidableEq I] (D : Finset I) (p : CohenCond I) :
    cohenFlip D (cohenFlip D p) = p := by
  refine cohenCond_ext rfl ?_
  intro i hi
  have hip : i ∈ p.dom := hi
  simp only [cohenFlip, hip, ↓reduceIte]
  split_ifs <;> simp

lemma cohenFlip_le_iff {I : Type u} [DecidableEq I] (D : Finset I) (p q : CohenCond I) :
    cohenFlip D p ≤ cohenFlip D q ↔ p ≤ q := by
  constructor
  · rintro ⟨hsub, hval⟩
    refine ⟨hsub, fun i hi => ?_⟩
    have hip : i ∈ p.dom := hsub hi
    have h := hval i hi
    simp only [cohenFlip, hip, hi, ↓reduceIte] at h
    split_ifs at h
    · exact Bool.not_inj h
    · exact h
  · rintro ⟨hsub, hval⟩
    refine ⟨hsub, fun i hi => ?_⟩
    have hiq : i ∈ q.dom := hi
    simp only [cohenFlip, hsub hiq, hiq, ↓reduceIte, hval i hiq]

def cohenFlipIso {I : Type u} [DecidableEq I] (D : Finset I) : CohenCond I ≃o CohenCond I where
  toFun := cohenFlip D
  invFun := cohenFlip D
  left_inv := cohenFlip_invol D
  right_inv := cohenFlip_invol D
  map_rel_iff' := cohenFlip_le_iff D _ _

lemma cohen_weakly_homogeneous (I : Type u) [DecidableEq I] :
    IsWeaklyHomogeneousPoset (CohenCond I) := by
  intro p q
  let D : Finset I := (p.dom ∩ q.dom).filter (fun i => p.val i ≠ q.val i)
  refine ⟨cohenFlipIso D, cohen_compat_of_agree ?_⟩
  change ∀ i ∈ (cohenFlip D p).dom ∩ q.dom, (cohenFlip D p).val i = q.val i
  intro i hi
  simp only [cohenFlip] at hi ⊢
  obtain ⟨hip, hiq⟩ := Finset.mem_inter.mp hi
  simp only [hip, ↓reduceIte]
  by_cases hne : p.val i = q.val i
  · have hnotD : i ∉ D := by simp [D, hip, hiq, hne]
    simp [hnotD, hne]
  · have hinD : i ∈ D := by simp [D, hip, hiq, hne]
    simp only [hinD, ↓reduceIte]
    cases hp : p.val i <;> cases hq : q.val i <;> simp_all

/-- The `Δ`-system lemma for uncountable families of finite sets of uniform cardinality `n`. -/
lemma delta_system_of_card {I : Type u} [DecidableEq I] :
    ∀ (n : ℕ) (F : Set (Finset I)),
      ¬ F.Countable → (∀ A ∈ F, A.card = n) →
      ∃ (R : Finset I) (G : Set (Finset I)),
        G ⊆ F ∧ ¬ G.Countable ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = R := by
  intro n
  induction n with
  | zero =>
    intro F hFunc hcard
    exfalso
    apply hFunc
    have hsub : F ⊆ {∅} := fun A hA => by
      rw [Set.mem_singleton_iff, ← Finset.card_eq_zero]
      exact hcard A hA
    exact (Set.countable_singleton ∅).mono hsub
  | succ k ih =>
    intro F hFunc hcard
    by_cases hpoint : ∃ x : I, ¬ ({A ∈ F | x ∈ A}).Countable
    · -- Case 1: some element x belongs to uncountably many sets in F
      obtain ⟨x, hxunc⟩ := hpoint
      let Fx : Set (Finset I) := {A ∈ F | x ∈ A}
      let F' : Set (Finset I) := (fun A => A.erase x) '' Fx
      have hinj : Set.InjOn (fun A : Finset I => A.erase x) Fx := by
        intro A hA B hB hab
        dsimp only at hab
        rw [← Finset.insert_erase hA.2, ← Finset.insert_erase hB.2, hab]
      have hF'unc : ¬ F'.Countable := by
        intro hF'c
        apply hxunc
        have hF'cnt : Countable F' := Set.countable_coe_iff.mpr hF'c
        have hFxcnt : Countable Fx :=
          Function.Injective.countable
            (f := fun A : Fx => (⟨A.1.erase x, Set.mem_image_of_mem _ A.2⟩ : F'))
            (fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)))
        exact Set.countable_coe_iff.mp hFxcnt
      have hF'card : ∀ B ∈ F', B.card = k := by
        rintro _ ⟨A, hA, rfl⟩
        rw [Finset.card_erase_of_mem hA.2, hcard A hA.1]
        simp
      obtain ⟨R', G', hG'sub, hG'unc, hG'delta⟩ := ih F' hF'unc hF'card
      let G : Set (Finset I) := (fun B => insert x B) '' G'
      refine ⟨insert x R', G, ?_, ?_, ?_⟩
      · rintro _ ⟨B, hBG', rfl⟩
        obtain ⟨A, hAFx, rfl⟩ := hG'sub hBG'
        dsimp only
        rw [Finset.insert_erase hAFx.2]
        exact hAFx.1
      · intro hGc
        apply hG'unc
        have hinj2 : Set.InjOn (fun B : Finset I => insert x B) G' := by
          intro B₁ hB₁ B₂ hB₂ heq
          obtain ⟨A₁, hA₁, rfl⟩ := hG'sub hB₁
          obtain ⟨A₂, hA₂, rfl⟩ := hG'sub hB₂
          have hx1 : x ∉ A₁.erase x := Finset.notMem_erase x A₁
          have hx2 : x ∉ A₂.erase x := Finset.notMem_erase x A₂
          have h1 := congrArg (fun s => s.erase x) heq
          dsimp only at h1
          rwa [Finset.erase_insert hx1, Finset.erase_insert hx2] at h1
        have hGcnt : Countable G := Set.countable_coe_iff.mpr hGc
        have hG'cnt : Countable G' :=
          Function.Injective.countable
            (f := fun B : G' => (⟨insert x B.1, Set.mem_image_of_mem _ B.2⟩ : G))
            (fun a b h => Subtype.ext (hinj2 a.2 b.2 (congrArg Subtype.val h)))
        exact Set.countable_coe_iff.mp hG'cnt
      · rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
        have hBne : B₁ ≠ B₂ := fun h => hne (congrArg (insert x) h)
        have hinter : insert x B₁ ∩ insert x B₂ = insert x (B₁ ∩ B₂) := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          tauto
        rw [hinter, hG'delta B₁ hB₁ B₂ hB₂ hBne]
    · -- Case 2: every element belongs to only countably many sets in F -> Zorn's lemma!
      push Not at hpoint
      let S : Set (Set (Finset I)) :=
        {D | D ⊆ F ∧ ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B}
      have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
        intro c hcS hch
        refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
        · exact Set.sUnion_subset fun s hs => (hcS hs).1
        · rintro A ⟨s₁, hs₁, hAs₁⟩ B ⟨s₂, hs₂, hBs₂⟩ hne
          rcases hch.total hs₁ hs₂ with h12 | h21
          · exact (hcS hs₂).2 A (h12 hAs₁) B hBs₂ hne
          · exact (hcS hs₁).2 A hAs₁ B (h21 hBs₂) hne
      obtain ⟨M, hMS, hMmax⟩ := zorn_subset S hchain
      have hMunc : ¬ M.Countable := by
        intro hMc
        let U : Set I := ⋃ A ∈ M, (A : Set I)
        have hUc : U.Countable := hMc.biUnion fun A _ => A.countable_toSet
        let Bad : Set (Finset I) := ⋃ x ∈ U, {A ∈ F | x ∈ A}
        have hBadc : Bad.Countable := hUc.biUnion fun x _ => hpoint x
        have hdiff : (F \ Bad).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          exact hFunc (hBadc.mono hempty)
        obtain ⟨A₀, hA₀F, hA₀notBad⟩ := hdiff
        have hA₀disj : ∀ B ∈ M, Disjoint A₀ B := by
          intro B hBM
          rw [Finset.disjoint_left]
          intro x hxA₀ hxB
          apply hA₀notBad
          refine Set.mem_iUnion₂.mpr ⟨x, Set.mem_iUnion₂.mpr ⟨B, hBM, hxB⟩, hA₀F, hxA₀⟩
        have hA₀notM : A₀ ∉ M := by
          intro hA₀M
          have hdisj := hA₀disj A₀ hA₀M
          rw [disjoint_self, Finset.bot_eq_empty] at hdisj
          have := hcard A₀ hA₀F
          simp [hdisj] at this
        have hM'S : insert A₀ M ∈ S := by
          refine ⟨Set.insert_subset hA₀F hMS.1, ?_⟩
          intro A hA B hB hne
          rcases Set.mem_insert_iff.mp hA with rfl | hAM <;>
            rcases Set.mem_insert_iff.mp hB with rfl | hBM
          · exact False.elim (hne rfl)
          · exact hA₀disj B hBM
          · exact (hA₀disj A hAM).symm
          · exact hMS.2 A hAM B hBM hne
        have hsub : M ⊆ insert A₀ M := Set.subset_insert A₀ M
        have hback : insert A₀ M ⊆ M := hMmax hM'S hsub
        exact hA₀notM (hback (Set.mem_insert A₀ M))
      refine ⟨∅, M, hMS.1, hMunc, fun A hA B hB hne => ?_⟩
      exact Finset.disjoint_iff_inter_eq_empty.mp (hMS.2 A hA B hB hne)

/-- General `Δ`-system lemma for any uncountable family of finite sets. -/
lemma delta_system_lemma {I : Type u} [DecidableEq I] (F : Set (Finset I)) (hFunc : ¬ F.Countable) :
    ∃ (R : Finset I) (G : Set (Finset I)),
      G ⊆ F ∧ ¬ G.Countable ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = R := by
  have hex : ∃ n : ℕ, ¬ ({A ∈ F | A.card = n}).Countable := by
    by_contra hall
    push Not at hall
    apply hFunc
    have hsub : F ⊆ ⋃ n : ℕ, {A ∈ F | A.card = n} := fun A hA =>
      Set.mem_iUnion.mpr ⟨A.card, hA, rfl⟩
    exact (Set.countable_iUnion hall).mono hsub
  obtain ⟨n, hn⟩ := hex
  obtain ⟨R, G, hGsub, hGunc, hGdelta⟩ := delta_system_of_card n {A ∈ F | A.card = n} hn (fun _ h => h.2)
  exact ⟨R, G, hGsub.trans (fun _ h => h.1), hGunc, hGdelta⟩

lemma cohen_ccc (I : Type u) [DecidableEq I] :
    HasChainCond (CohenCond I) (Cardinal.aleph 1) := by
  intro A hAanti
  -- Show A is countable, hence #A ≤ ℵ₀ < ℵ₁
  have hAc : A.Countable := by
    by_contra hAunc
    let F : Set (Finset I) := CohenCond.dom '' A
    have hFunc : ¬ F.Countable := by
      intro hFc
      apply hAunc
      have hfib : ∀ S : Finset I, ({p ∈ A | p.dom = S}).Countable := by
        intro S
        let φ : {p : CohenCond I // p ∈ A ∧ p.dom = S} → (S → Bool) :=
          fun p i => p.1.val i.1
        have hφinj : Function.Injective φ := by
          intro p q hpq
          apply Subtype.ext
          apply cohenCond_ext (p.2.2.trans q.2.2.symm)
          intro i hi
          have hiS : i ∈ S := p.2.2 ▸ hi
          exact congrFun hpq ⟨i, hiS⟩
        have hfin : Finite {p : CohenCond I // p ∈ A ∧ p.dom = S} := Finite.of_injective φ hφinj
        have hcnt : Countable {p : CohenCond I // p ∈ A ∧ p.dom = S} := Finite.to_countable
        exact Set.countable_coe_iff.mp hcnt
      have hsub : A ⊆ ⋃ S ∈ F, {p ∈ A | p.dom = S} := fun p hp =>
        Set.mem_iUnion₂.mpr ⟨p.dom, Set.mem_image_of_mem _ hp, hp, rfl⟩
      exact (hFc.biUnion fun S _ => hfib S).mono hsub
    obtain ⟨R, G, hGsub, hGunc, hGdelta⟩ := delta_system_lemma F hFunc
    -- Choose one condition p_S ∈ A for each S ∈ G
    have hchoose : ∀ S : G, ∃ p ∈ A, p.dom = S.1 := fun S => hGsub S.2
    let f : G → CohenCond I := fun S => Classical.choose (hchoose S)
    have hfA : ∀ S : G, f S ∈ A := fun S => (Classical.choose_spec (hchoose S)).1
    have hfdom : ∀ S : G, (f S).dom = S.1 := fun S => (Classical.choose_spec (hchoose S)).2
    have hGinf : Infinite G := by
      rw [Set.infinite_coe_iff]
      intro hfin
      exact hGunc hfin.countable
    -- Map S : G to the restriction of (f S).val to R : Finset I
    let res : G → (R → Bool) := fun S i => (f S).val i.1
    obtain ⟨S₁, S₂, hSne, hreseq⟩ := Finite.exists_ne_map_eq_of_infinite res
    have hdom_ne : S₁.1 ≠ S₂.1 := fun h => hSne (Subtype.ext h)
    have hpne : f S₁ ≠ f S₂ := fun h => hdom_ne ((hfdom S₁).symm.trans ((congrArg CohenCond.dom h).trans (hfdom S₂)))
    have hcompat : Compat (f S₁) (f S₂) := by
      apply cohen_compat_of_agree
      intro i hi
      rw [hfdom S₁, hfdom S₂, hGdelta S₁.1 S₁.2 S₂.1 S₂.2 hdom_ne] at hi
      exact congrFun hreseq ⟨i, hi⟩
    exact hAanti (f S₁) (hfA S₁) (f S₂) (hfA S₂) hpne hcompat
  have hle : Cardinal.mk A ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hAc.to_subtype
  have hlt : Cardinal.aleph0 < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact lt_of_le_of_lt hle hlt

end CohenForcing

end OMA.S_mo_222497.Proof

theorem OMA.solution : type_of% @OMA.S_mo_222497.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W M
    exact OMA.S_mo_222497.Proof.part1 M
  · intro B _ hB b hinv
    exact OMA.S_mo_222497.Proof.part2 hB b hinv
  · intro P _ κ lam hκ hlam hle hcc α f S hα hfS hSlt hdec
    exact OMA.S_mo_222497.Proof.part3 hκ hlam hle hcc f S hα hfS hSlt hdec
  · intro I _
    exact ⟨OMA.S_mo_222497.Proof.cohen_weakly_homogeneous I,
      OMA.S_mo_222497.Proof.cohen_ccc I⟩
