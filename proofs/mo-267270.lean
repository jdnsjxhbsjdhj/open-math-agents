import OMAStatements.S_mo_267270

/-!
Source: https://mathoverflow.net/questions/267270
Credit: @Kay0k1

The argument of Magidor and Shelah: one complete ultrafilter gives an unbounded set of levels with a
narrow system of comparable nodes, a second one with more completeness gives a branch through it.
-/

open Cardinal Order

namespace OMA.S_mo_267270

universe u

/-- `D` is unbounded below `L`. -/
def Unb (L : Cardinal.{u}) (D : Set Ordinal.{u}) : Prop := ∀ α < L.ord, ∃ β ∈ D, α ≤ β ∧ β < L.ord

lemma sup_bound {L : Cardinal.{u}} (hL : L.IsRegular) {Z : Type u} (hZ : #Z < L)
    (g : Z → Ordinal.{u}) (hg : ∀ z, g z < L.ord) : ∃ β < L.ord, ∀ z, g z ≤ β :=
  ⟨iSup g, iSup_lt_ord_of_isRegular hL hZ hg, Ordinal.le_iSup g⟩

lemma pigeon {L : Cardinal.{u}} (hL : L.IsRegular) {Z : Type u} (hZ : #Z < L)
    {D : Set Ordinal.{u}} (hD : Unb L D) (P : Ordinal.{u} → Z → Prop)
    (hP : ∀ α ∈ D, α < L.ord → ∃ z, P α z) : ∃ z, Unb L {α | α ∈ D ∧ P α z} := by
  by_contra hcon
  have h1 : ∀ z, ∃ b < L.ord, ∀ β, β ∈ D → P β z → b ≤ β → ¬ β < L.ord := by
    intro z
    by_contra h2
    refine hcon ⟨z, fun α hα => ?_⟩
    by_contra h3
    exact h2 ⟨α, hα, fun β hβ hz hb hl => h3 ⟨β, ⟨hβ, hz⟩, hb, hl⟩⟩
  choose b hb hb' using h1
  obtain ⟨s, hs, hs'⟩ := sup_bound hL hZ b hb
  obtain ⟨β, hβ, h4, h5⟩ := hD s hs
  obtain ⟨z, hz⟩ := hP β hβ h5
  exact hb' z β hβ hz ((hs' z).trans h4) h5

lemma pick {T : Type u} (U : Ultrafilter T) {κ : Cardinal.{u}}
    [hU : CardinalInterFilter (U : Filter T) κ] {Z : Type u} (hZ : #Z < κ) (A : Z → Set T)
    {B : Set T} (hB : B ∈ U) (h : ∀ x ∈ B, ∃ z, x ∈ A z) : ∃ z, A z ∈ U := by
  by_contra hcon
  have h1 : ∀ z, (A z)ᶜ ∈ (U : Filter T) := fun z =>
    Ultrafilter.compl_mem_iff_notMem.2 fun hz => hcon ⟨z, hz⟩
  have h2 : (⋂ z, (A z)ᶜ) ∈ (U : Filter T) := (Filter.cardinal_iInter_mem hZ).2 h1
  obtain ⟨x, hx, hx'⟩ := U.neBot.nonempty_of_mem (Filter.inter_mem hB h2)
  obtain ⟨z, hz⟩ := h x hx
  exact Set.mem_iInter.1 hx' z hz

section Tree

variable {L : Cardinal.{u}} {T : Type u} [PartialOrder T] {h : T → Ordinal.{u}}

/-- Sets of nodes that contain all nodes on a final segment of the levels in `D`. -/
def tail (hL : L.IsRegular) (h : T → Ordinal.{u}) (D : Set Ordinal.{u}) : Filter T where
  sets := {S | ∃ α < L.ord, ∀ x, α ≤ h x → h x ∈ D → x ∈ S}
  univ_sets := ⟨0, hL.ord_pos, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro S S' ⟨α, hα, h1⟩ hS
    exact ⟨α, hα, fun x h2 h3 => hS (h1 x h2 h3)⟩
  inter_sets := by
    rintro S S' ⟨α, hα, h1⟩ ⟨β, hβ, h2⟩
    exact ⟨max α β, max_lt hα hβ, fun x h3 h4 =>
      ⟨h1 x ((le_max_left _ _).trans h3) h4, h2 x ((le_max_right _ _).trans h3) h4⟩⟩

lemma mem_tail (hL : L.IsRegular) {D : Set Ordinal.{u}} {S : Set T} :
    S ∈ tail hL h D ↔ ∃ α < L.ord, ∀ x, α ≤ h x → h x ∈ D → x ∈ S := Iff.rfl

lemma uf (hT : IsTree L h) (hL : L.IsRegular) {D : Set Ordinal.{u}} (hD : Unb L D)
    {κ : Cardinal.{u}} (hκ : StronglyCompact κ) (hκL : κ ≤ L) :
    ∃ U : Ultrafilter T, (∀ S : Set T, (∃ α < L.ord, ∀ x, α ≤ h x → h x ∈ D → x ∈ S) → S ∈ U) ∧
      CardinalInterFilter (U : Filter T) κ := by
  have h1 : (tail hL h D).NeBot := by
    refine ⟨fun hb => ?_⟩
    have h2 : (∅ : Set T) ∈ tail hL h D := by
      rw [hb]
      exact Filter.mem_bot
    obtain ⟨α, hα, h3⟩ := (mem_tail hL).1 h2
    obtain ⟨β, hβ, h4, h5⟩ := hD α hα
    obtain ⟨x, hx⟩ := hT.nonempty β h5
    exact h3 x (hx ▸ h4) (hx ▸ hβ)
  have h2 : CardinalInterFilter (tail hL h D) κ := by
    refine ⟨fun S hS h3 => ?_⟩
    have h4 : ∀ s : S, ∃ α < L.ord, ∀ x, α ≤ h x → h x ∈ D → x ∈ s.1 :=
      fun s => (mem_tail hL).1 (h3 s.1 s.2)
    choose a ha ha' using h4
    obtain ⟨β, hβ, hβ'⟩ := sup_bound hL (hS.trans_le hκL) a ha
    refine (mem_tail hL).2 ⟨β, hβ, fun x h5 h6 => Set.mem_sInter.2 fun s hs => ?_⟩
    exact ha' ⟨s, hs⟩ x ((hβ' ⟨s, hs⟩).trans h5) h6
  obtain ⟨U, hU, hU'⟩ := hκ.2.2 T _ h1 h2
  exact ⟨U, fun S hS => hU ((mem_tail hL).2 hS), hU'⟩

lemma at_level (hT : IsTree L h) (x : T) {α : Ordinal.{u}} (hα : α ≤ h x) :
    ∃ y, y ≤ x ∧ h y = α := by
  rcases hα.lt_or_eq with h1 | h1
  · obtain ⟨y, hy, hy'⟩ := hT.pred x α h1
    exact ⟨y, hy.le, hy'⟩
  · exact ⟨x, le_rfl, h1.symm⟩

lemma le_of_level (hT : IsTree L h) {u v x : T} (hu : u ≤ x) (hv : v ≤ x) (huv : h u ≤ h v) :
    u ≤ v := by
  rcases hT.chain u v x hu hv with h1 | h1
  · exact h1
  · rcases h1.lt_or_eq with h2 | h2
    · exact absurd (hT.mono _ _ h2) (not_lt.2 huv)
    · exact h2.ge

end Tree

/-- The main step, with the singular cardinal given as a short union of small pieces. -/
lemma branch {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hs : ∀ ν < μ, ∃ κ, ν < κ ∧ κ < μ ∧ StronglyCompact κ)
    {W ι : Type u} (hW : #W = μ) (hι : #ι < μ) (A : ι → Set W) (hA : ∀ i, #(A i) < μ)
    (hcov : ∀ w, ∃ i, w ∈ A i)
    {T : Type u} [PartialOrder T] {h : T → Ordinal.{u}} (hT : IsTree (succ μ) h) :
    ∃ b : Set T, CofinalBranch (succ μ) h b := by
  have hL : (succ μ).IsRegular := isRegular_succ hμ
  have hlt : μ < succ μ := lt_succ μ
  -- an injective labelling of every level by `W`
  have hlev : ∀ α, ∃ e : {x // h x = α} → W, Function.Injective e := by
    intro α
    have h1 : #{x // h x = α} ≤ #W := by
      rw [hW]
      by_cases hα : α < (succ μ).ord
      · exact lt_succ_iff.1 (hT.level α hα)
      · have : IsEmpty {x // h x = α} := ⟨fun x => hα (x.2 ▸ hT.lt x.1)⟩
        rw [mk_eq_zero]
        exact zero_le
    obtain ⟨e⟩ := h1
    exact ⟨e, e.injective⟩
  choose e he using hlev
  let c : T → W := fun x => e (h x) ⟨x, rfl⟩
  have hc : ∀ x y, h x = h y → c x = c y → x = y := by
    intro x y hxy hcxy
    have key : ∀ α (hα : h y = α), e (h y) ⟨y, rfl⟩ = e α ⟨y, hα⟩ := by
      rintro _ rfl
      rfl
    have h1 : e (h x) ⟨x, rfl⟩ = e (h x) ⟨y, hxy.symm⟩ := hcxy.trans (key _ hxy.symm)
    exact congrArg Subtype.val (he _ h1)
  -- first ultrafilter
  obtain ⟨κ₀, hκ₀, hκ₀', sc₀⟩ := hs _ hι
  have hD : Unb (succ μ) Set.univ := fun α hα => ⟨α, trivial, le_rfl, hα⟩
  obtain ⟨U, hU, hU'⟩ := uf hT hL hD sc₀ (hκ₀'.trans hlt).le
  let E : Ordinal.{u} → ι → Set T := fun α i => {x | ∃ y, y ≤ x ∧ h y = α ∧ c y ∈ A i}
  have hE : ∀ α ∈ (Set.univ : Set Ordinal.{u}), α < (succ μ).ord → ∃ i, E α i ∈ U := by
    intro α _ hα
    refine pick U hκ₀ (E α) (B := {x | α ≤ h x}) (hU _ ⟨α, hα, fun x hx _ => hx⟩) fun x hx => ?_
    obtain ⟨y, hy, hy'⟩ := at_level hT x hx
    obtain ⟨i, hi⟩ := hcov (c y)
    exact ⟨i, y, hy, hy', hi⟩
  obtain ⟨i, hi⟩ := pigeon hL (hι.trans hlt) hD (fun α i => E α i ∈ U) hE
  set D₁ : Set Ordinal.{u} := {α | α ∈ Set.univ ∧ E α i ∈ U} with hD₁
  have sys : ∀ α ∈ D₁, ∀ β ∈ D₁, α ≤ β →
      ∃ x y, x ≤ y ∧ h x = α ∧ h y = β ∧ c x ∈ A i ∧ c y ∈ A i := by
    intro α hα β hβ hαβ
    obtain ⟨x, ⟨y, hy, hy1, hy2⟩, z, hz, hz1, hz2⟩ :=
      U.neBot.nonempty_of_mem (Filter.inter_mem hα.2 hβ.2)
    exact ⟨y, z, le_of_level hT hy hz (by rw [hy1, hz1]; exact hαβ), hy1, hz1, hy2, hz2⟩
  -- second ultrafilter
  have hAA : #(A i × A i) < μ := by
    rw [mk_prod, lift_id]
    exact mul_lt_of_lt hμ (hA i) (hA i)
  obtain ⟨κ₁, hκ₁, hκ₁', sc₁⟩ := hs _ hAA
  obtain ⟨V, hV, hV'⟩ := uf hT hL hi sc₁ (hκ₁'.trans hlt).le
  let G : Ordinal.{u} → A i × A i → Set T := fun α z =>
    {x | ∃ v w, h v = h x ∧ c v = z.2.1 ∧ w ≤ v ∧ h w = α ∧ c w = z.1.1}
  have hG : ∀ α ∈ D₁, α < (succ μ).ord → ∃ z, G α z ∈ V := by
    intro α hα hα'
    refine pick V hκ₁ (G α) (B := {x | α ≤ h x ∧ h x ∈ D₁})
      (hV _ ⟨α, hα', fun x h1 h2 => ⟨h1, h2⟩⟩) fun x hx => ?_
    obtain ⟨w, v, h1, h2, h3, h4, h5⟩ := sys α hα (h x) hx.2 hx.1
    exact ⟨(⟨c w, h4⟩, ⟨c v, h5⟩), v, w, h3, rfl, h1, h2, rfl⟩
  obtain ⟨z, hz⟩ := pigeon hL (hAA.trans hlt) hi (fun α z => G α z ∈ V) hG
  set D₂ : Set Ordinal.{u} := {α | α ∈ D₁ ∧ G α z ∈ V} with hD₂
  have sys₂ : ∀ α ∈ D₂, ∀ β ∈ D₂,
      ∃ w w' v, w ≤ v ∧ w' ≤ v ∧ h w = α ∧ h w' = β ∧ c w = z.1.1 ∧ c w' = z.1.1 := by
    intro α hα β hβ
    obtain ⟨x, ⟨v, w, h1, h2, h3, h4, h5⟩, v', w', h1', h2', h3', h4', h5'⟩ :=
      V.neBot.nonempty_of_mem (Filter.inter_mem hα.2 hβ.2)
    have hvv : v = v' := hc _ _ (h1.trans h1'.symm) (h2.trans h2'.symm)
    subst hvv
    exact ⟨w, w', v, h3, h3', h4, h4', h5, h5'⟩
  refine ⟨{x | ∃ α w, α ∈ D₂ ∧ h w = α ∧ c w = z.1.1 ∧ x ≤ w}, ?_, ?_⟩
  · rintro x ⟨α, w, hα, h1, h2, h3⟩ x' ⟨α', w', hα', h1', h2', h3'⟩ -
    obtain ⟨y, y', v, h4, h5, h6, h7, h8, h9⟩ := sys₂ α hα α' hα'
    have e1 : w = y := hc _ _ (h1.trans h6.symm) (h2.trans h8.symm)
    have e2 : w' = y' := hc _ _ (h1'.trans h7.symm) (h2'.trans h9.symm)
    subst e1 e2
    exact hT.chain x x' v (h3.trans h4) (h3'.trans h5)
  · intro γ hγ
    obtain ⟨α, hα, h1, _⟩ := hz γ hγ
    obtain ⟨w, _, _, _, _, h2, _, h3, _⟩ := sys₂ α hα α hα
    obtain ⟨x, hx, hx'⟩ := at_level hT w (α := γ) (h2 ▸ h1)
    exact ⟨x, ⟨α, w, hα, h2, h3, hx⟩, hx'⟩

lemma pieces {μ : Cardinal.{u}} (hμ : μ.IsSingular) : ∃ (W ι : Type u) (A : ι → Set W),
    #W = μ ∧ #ι < μ ∧ (∀ i, #(A i) < μ) ∧ ∀ w, ∃ i, w ∈ A i := by
  obtain ⟨S, hS, hS'⟩ := exists_cof_eq μ.ord.ToType
  refine ⟨μ.ord.ToType, S, fun s => Set.Iic s.1, mk_ord_toType μ, ?_, fun s => ?_, fun w => ?_⟩
  · rw [hS', Ordinal.cof_toType]
    exact hμ.cof_ord_lt
  · change #(Set.Iic s.1) < μ
    rw [← Set.Iio_insert]
    refine mk_insert_le.trans_lt (add_lt_of_lt hμ.aleph0_le (mk_Iio_toType_ord_lt _) ?_)
    exact one_lt_aleph0.trans_le hμ.aleph0_le
  · obtain ⟨s, hs, hs'⟩ := hS w
    exact ⟨⟨s, hs⟩, hs'⟩

lemma part1 {μ : Cardinal.{u}} (hμ : μ.IsSingular)
    (hs : ∀ ν < μ, ∃ κ, ν < κ ∧ κ < μ ∧ StronglyCompact κ) : ¬ HasAronszajnTree (succ μ) := by
  rintro ⟨T, _, h, hT, hb⟩
  obtain ⟨W, ι, A, hW, hι, hA, hcov⟩ := pieces hμ
  obtain ⟨b, hb'⟩ := branch hμ.aleph0_le hs hW hι A hA hcov hT
  exact hb b hb'

end OMA.S_mo_267270

open OMA.S_mo_267270 in
theorem OMA.solution : type_of% @OMA.S_mo_267270.main := by
  refine ⟨fun μ hμ hs => part1 hμ hs, ?_⟩
  intro κ hκ hinc α hα hlim μ hμ
  have lt_mu : ∀ ξ < α, κ ξ < μ := by
    intro ξ hξ
    have h1 : succ ξ < α := hlim.succ_lt hξ
    exact (hinc ξ (succ ξ) (lt_succ ξ) (h1.trans_le hα)).trans_le (hμ.1 ⟨_, h1, rfl⟩)
  have h0 : 0 < α := by
    refine lt_of_le_of_ne zero_le fun h => ?_
    rw [← h] at hlim
    exact hlim.1 isMin_bot
  have h1 : succ 0 < α := hlim.succ_lt h0
  have big : (ℵ₁ : Cardinal) < μ := by
    refine lt_of_le_of_lt ?_ (lt_mu 0 h0)
    rw [← succ_aleph0]
    exact succ_le_of_lt (hκ 0 (h0.trans_le hα)).2.1
  have inf : ℵ₀ ≤ μ := (aleph0_le_aleph 1).trans big.le
  have sing : μ.IsSingular := by
    refine IsSingular.of_not_isRegular inf fun hreg => ?_
    let g : α.ToType → Cardinal := fun i => κ (Ordinal.ToType.mk.symm i).1
    have hcard : #α.ToType < μ := by
      rw [mk_toType]
      refine lt_of_le_of_lt ?_ big
      have := Ordinal.card_le_card hα
      rwa [card_ord] at this
    have h2 : iSup g < μ := iSup_lt_of_isRegular hreg hcard fun i =>
      lt_mu _ (Ordinal.ToType.mk.symm i).2
    refine absurd (hμ.2 ?_) (not_le.2 h2)
    rintro _ ⟨ξ, hξ, rfl⟩
    have h3 : g (Ordinal.ToType.mk ⟨ξ, hξ⟩) ≤ iSup g :=
      le_ciSup (bddAbove_range g) _
    simpa [g] using h3
  refine ⟨sing, part1 sing fun ν hν => ?_⟩
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, h2⟩ := (lt_isLUB_iff hμ).1 hν
  exact ⟨κ ξ, h2, lt_mu ξ hξ, hκ ξ (lt_of_lt_of_le hξ hα)⟩
