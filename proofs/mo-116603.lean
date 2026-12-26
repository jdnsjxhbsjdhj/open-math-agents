import OMAStatements.S_mo_116603

namespace OMA.P_mo_116603

open OMA.S_mo_116603
open scoped Matrix

/-! ### Part 1: Abstract Chow Group Intersection Product & Indispensability of Part 2 -/

section Part1_AbstractChow

lemma proper_sub_left {Z : Type} [AddCommGroup Z] (D : CycleInterData Z)
    {W₁ W₂ W : Z} (h₁ : D.Proper W₁ W) (h₂ : D.Proper W₂ W) : D.Proper (W₁ - W₂) W := by
  rw [sub_eq_add_neg]
  exact D.proper_add_left h₁ (D.proper_neg_left h₂)

lemma proper_sub_right {Z : Type} [AddCommGroup Z] (D : CycleInterData Z)
    {W W₁ W₂ : Z} (h₁ : D.Proper W W₁) (h₂ : D.Proper W W₂) : D.Proper W (W₁ - W₂) := by
  rw [sub_eq_add_neg]
  exact D.proper_add_right h₁ (D.proper_neg_right h₂)

lemma inter_congr_left {Z : Type} [AddCommGroup Z] (D : CycleInterData Z)
    {W₁ W₁' W : Z} (heq : W₁ = W₁') (h : D.Proper W₁ W) (h' : D.Proper W₁' W) :
    D.inter W₁ W h = D.inter W₁' W h' := by
  subst heq; rfl

lemma inter_congr_right {Z : Type} [AddCommGroup Z] (D : CycleInterData Z)
    {W W₁ W₁' : Z} (heq : W₁ = W₁') (h : D.Proper W W₁) (h' : D.Proper W W₁') :
    D.inter W W₁ h = D.inter W W₁' h' := by
  subst heq; rfl

lemma inter_sub_left {Z : Type} [AddCommGroup Z] (D : CycleInterData Z)
    {W₁ W₂ W : Z} (h₁ : D.Proper W₁ W) (h₂ : D.Proper W₂ W) :
    D.inter (W₁ - W₂) W (proper_sub_left D h₁ h₂) = D.inter W₁ W h₁ - D.inter W₂ W h₂ := by
  refine (inter_congr_left D (sub_eq_add_neg W₁ W₂) _
    (D.proper_add_left h₁ (D.proper_neg_left h₂))).trans ?_
  rw [D.inter_add_left h₁ (D.proper_neg_left h₂), D.inter_neg_left h₂, sub_eq_add_neg]

lemma inter_sub_right {Z : Type} [AddCommGroup Z] (D : CycleInterData Z)
    {W W₁ W₂ : Z} (h₁ : D.Proper W W₁) (h₂ : D.Proper W W₂) :
    D.inter W (W₁ - W₂) (proper_sub_right D h₁ h₂) = D.inter W W₁ h₁ - D.inter W W₂ h₂ := by
  refine (inter_congr_right D (sub_eq_add_neg W₁ W₂) _
    (D.proper_add_right h₁ (D.proper_neg_right h₂))).trans ?_
  rw [D.inter_add_right h₁ (D.proper_neg_right h₂), D.inter_neg_right h₂, sub_eq_add_neg]

lemma chow_inter_unique_of_moving (Z : Type) [AddCommGroup Z] (D : CycleInterData Z)
    (hM1 : MovingPart1 D) (hM2 : MovingPart2 D) :
    ∃! cap : (Z ⧸ D.R) → (Z ⧸ D.R) → (Z ⧸ D.R),
      (∀ x₁ x₂ y, cap (x₁ + x₂) y = cap x₁ y + cap x₂ y) ∧
      (∀ x y₁ y₂, cap x (y₁ + y₂) = cap x y₁ + cap x y₂) ∧
      (∀ W₁ W₂ (h : D.Proper W₁ W₂),
        cap (QuotientAddGroup.mk W₁) (QuotientAddGroup.mk W₂) =
          QuotientAddGroup.mk (D.inter W₁ W₂ h)) := by
  classical
  -- Independence of representatives for any proper pairs (W₁, W₂) and (W₁', W₂')
  have hwell : ∀ (W₁ W₂ W₁' W₂' : Z) (h : D.Proper W₁ W₂) (h' : D.Proper W₁' W₂'),
      W₁' - W₁ ∈ D.R → W₂' - W₂ ∈ D.R →
      (QuotientAddGroup.mk (D.inter W₁ W₂ h) : Z ⧸ D.R) =
        QuotientAddGroup.mk (D.inter W₁' W₂' h') := by
    intro W₁ W₂ W₁' W₂' h h' hR1 hR2
    rcases hM1 W₁ W₁' W₂ with ⟨W₂s, hR2s, hp1, hp1'⟩
    have hdiff1 : D.inter W₁ W₂ h - D.inter W₁ W₂s hp1 ∈ D.R := by
      rw [← inter_sub_right D h hp1]
      apply hM2.1 W₁ (W₂ - W₂s) (proper_sub_right D h hp1)
      have : W₂ - W₂s = -(W₂s - W₂) := by abel
      rw [this]
      exact D.R.neg_mem hR2s
    have hdiff2 : D.inter W₁ W₂s hp1 - D.inter W₁' W₂s hp1' ∈ D.R := by
      rw [← inter_sub_left D hp1 hp1']
      apply hM2.2 (W₁ - W₁') W₂s (proper_sub_left D hp1 hp1')
      have : W₁ - W₁' = -(W₁' - W₁) := by abel
      rw [this]
      exact D.R.neg_mem hR1
    have hdiff3 : D.inter W₁' W₂s hp1' - D.inter W₁' W₂' h' ∈ D.R := by
      rw [← inter_sub_right D hp1' h']
      apply hM2.1 W₁' (W₂s - W₂') (proper_sub_right D hp1' h')
      have : W₂s - W₂' = (W₂s - W₂) - (W₂' - W₂) := by abel
      rw [this]
      exact D.R.sub_mem hR2s hR2
    have htot : -(D.inter W₁ W₂ h) + D.inter W₁' W₂' h' ∈ D.R := by
      have : -(D.inter W₁ W₂ h) + D.inter W₁' W₂' h' =
          -((D.inter W₁ W₂ h - D.inter W₁ W₂s hp1) +
            (D.inter W₁ W₂s hp1 - D.inter W₁' W₂s hp1') +
            (D.inter W₁' W₂s hp1' - D.inter W₁' W₂' h')) := by abel
      rw [this]
      exact D.R.neg_mem (D.R.add_mem (D.R.add_mem hdiff1 hdiff2) hdiff3)
    exact QuotientAddGroup.eq.mpr htot
  -- Define cap on Z ⧸ D.R by moving representatives via hM1
  let pickRep : (Z ⧸ D.R) → Z := fun q => Classical.choose (QuotientAddGroup.mk_surjective q)
  have hpickRep : ∀ q : Z ⧸ D.R, (QuotientAddGroup.mk (pickRep q) : Z ⧸ D.R) = q :=
    fun q => Classical.choose_spec (QuotientAddGroup.mk_surjective q)
  let cap : (Z ⧸ D.R) → (Z ⧸ D.R) → (Z ⧸ D.R) := fun x y =>
    let W₁ := pickRep x
    let W₂ := pickRep y
    let hmove := hM1 W₁ W₁ W₂
    let W₂' := Classical.choose hmove
    let hp : D.Proper W₁ W₂' := (Classical.choose_spec hmove).2.1
    QuotientAddGroup.mk (D.inter W₁ W₂' hp)
  have hcap_proper : ∀ W₁ W₂ (h : D.Proper W₁ W₂),
      cap (QuotientAddGroup.mk W₁) (QuotientAddGroup.mk W₂) =
        QuotientAddGroup.mk (D.inter W₁ W₂ h) := by
    intro W₁ W₂ h
    dsimp only [cap]
    set a₁ := pickRep (QuotientAddGroup.mk W₁)
    set a₂ := pickRep (QuotientAddGroup.mk W₂)
    set hmove := hM1 a₁ a₁ a₂
    set a₂' := Classical.choose hmove
    have ha₂'_R : a₂' - a₂ ∈ D.R := (Classical.choose_spec hmove).1
    have hp : D.Proper a₁ a₂' := (Classical.choose_spec hmove).2.1
    have hR1 : W₁ - a₁ ∈ D.R := by
      have heq : (QuotientAddGroup.mk a₁ : Z ⧸ D.R) = QuotientAddGroup.mk W₁ := hpickRep _
      have hm := QuotientAddGroup.eq.mp heq
      have : W₁ - a₁ = -a₁ + W₁ := by abel
      rw [this]; exact hm
    have hR2 : W₂ - a₂' ∈ D.R := by
      have heq : (QuotientAddGroup.mk a₂ : Z ⧸ D.R) = QuotientAddGroup.mk W₂ := hpickRep _
      have hm := QuotientAddGroup.eq.mp heq
      have : W₂ - a₂' = (-a₂ + W₂) - (a₂' - a₂) := by abel
      rw [this]
      exact D.R.sub_mem hm ha₂'_R
    exact hwell a₁ a₂' W₁ W₂ hp h hR1 hR2
  refine ⟨cap, ⟨?_, ?_, hcap_proper⟩, ?_⟩
  · -- Additivity in first variable
    intro x₁ x₂ y
    obtain ⟨W₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
    obtain ⟨W₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
    obtain ⟨V, rfl⟩ := QuotientAddGroup.mk_surjective y
    rcases hM1 W₁ W₂ V with ⟨V', hV'R, hp1, hp2⟩
    have hVeq : (QuotientAddGroup.mk V : Z ⧸ D.R) = QuotientAddGroup.mk V' := by
      apply QuotientAddGroup.eq.mpr
      have : -V + V' = V' - V := by abel
      rw [this]; exact hV'R
    rw [hVeq, ← QuotientAddGroup.mk_add, hcap_proper (W₁ + W₂) V' (D.proper_add_left hp1 hp2),
      hcap_proper W₁ V' hp1, hcap_proper W₂ V' hp2, D.inter_add_left, QuotientAddGroup.mk_add]
  · -- Additivity in second variable
    intro x y₁ y₂
    obtain ⟨W, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨V₁, rfl⟩ := QuotientAddGroup.mk_surjective y₁
    obtain ⟨V₂, rfl⟩ := QuotientAddGroup.mk_surjective y₂
    rcases hM1 W W V₁ with ⟨V₁', hR1, hp1, _⟩
    rcases hM1 W W V₂ with ⟨V₂', hR2, hp2, _⟩
    have hV1 : (QuotientAddGroup.mk V₁ : Z ⧸ D.R) = QuotientAddGroup.mk V₁' := by
      apply QuotientAddGroup.eq.mpr
      have : -V₁ + V₁' = V₁' - V₁ := by abel
      rw [this]; exact hR1
    have hV2 : (QuotientAddGroup.mk V₂ : Z ⧸ D.R) = QuotientAddGroup.mk V₂' := by
      apply QuotientAddGroup.eq.mpr
      have : -V₂ + V₂' = V₂' - V₂ := by abel
      rw [this]; exact hR2
    rw [hV1, hV2, ← QuotientAddGroup.mk_add, hcap_proper W (V₁' + V₂') (D.proper_add_right hp1 hp2),
      hcap_proper W V₁' hp1, hcap_proper W V₂' hp2, D.inter_add_right, QuotientAddGroup.mk_add]
  · -- Uniqueness
    intro cap' ⟨_, _, hcap'_prop⟩
    funext x y
    obtain ⟨W₁, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨W₂, rfl⟩ := QuotientAddGroup.mk_surjective y
    rcases hM1 W₁ W₁ W₂ with ⟨W₂', hR2, hp, _⟩
    have hW2 : (QuotientAddGroup.mk W₂ : Z ⧸ D.R) = QuotientAddGroup.mk W₂' := by
      apply QuotientAddGroup.eq.mpr
      have : -W₂ + W₂' = W₂' - W₂ := by abel
      rw [this]; exact hR2
    rw [hW2, hcap'_prop W₁ W₂' hp, hcap_proper W₁ W₂' hp]

lemma moving_part2_necessary (Z : Type) [AddCommGroup Z] (D : CycleInterData Z)
    (cap : (Z ⧸ D.R) → (Z ⧸ D.R) → (Z ⧸ D.R))
    (h0r : ∀ x, cap x 0 = 0) (h0l : ∀ y, cap 0 y = 0)
    (hext : ∀ W₁ W₂ (h : D.Proper W₁ W₂),
      cap (QuotientAddGroup.mk W₁) (QuotientAddGroup.mk W₂) =
        QuotientAddGroup.mk (D.inter W₁ W₂ h)) :
    MovingPart2 D := by
  constructor
  · intro W X h hX
    have hX0 : (QuotientAddGroup.mk X : Z ⧸ D.R) = 0 := (QuotientAddGroup.eq_zero_iff X).mpr hX
    have hq : (QuotientAddGroup.mk (D.inter W X h) : Z ⧸ D.R) = 0 := by
      rw [← hext W X h, hX0, h0r]
    exact (QuotientAddGroup.eq_zero_iff _).mp hq
  · intro X W h hX
    have hX0 : (QuotientAddGroup.mk X : Z ⧸ D.R) = 0 := (QuotientAddGroup.eq_zero_iff X).mpr hX
    have hq : (QuotientAddGroup.mk (D.inter X W h) : Z ⧸ D.R) = 0 := by
      rw [← hext X W h, hX0, h0l]
    exact (QuotientAddGroup.eq_zero_iff _).mp hq

end Part1_AbstractChow

/-! ### Part 2: Affine Translation Moving Lemma ($\dim U_1 + \dim U_2 < n$) -/

section Part2_AffineTranslation

lemma affine_translation_moving (K : Type) [Field K] (n : ℕ)
    (U₁ U₂ : Submodule K (Fin n → K)) (a₁ a₂ : Fin n → K)
    (hdim : Module.finrank K U₁ + Module.finrank K U₂ < n) :
    ∃ v : Fin n → K,
      (∀ t₁ t₂ : K,
        (affineSubspace a₁ U₁ ∩ affineSubspace (a₂ + t₁ • v) U₂).Nonempty →
        (affineSubspace a₁ U₁ ∩ affineSubspace (a₂ + t₂ • v) U₂).Nonempty →
        t₁ = t₂) ∧
      (Infinite K → ∃ t : K, affineSubspace a₁ U₁ ∩ affineSubspace (a₂ + t • v) U₂ = ∅) := by
  have hlt : Module.finrank K ↥(U₁ ⊔ U₂) < Module.finrank K (Fin n → K) := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    have hfin : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K
    omega
  have hne_top : U₁ ⊔ U₂ ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hlt
    omega
  have hex : ∃ v : Fin n → K, v ∉ U₁ ⊔ U₂ := by
    by_contra hall
    push Not at hall
    apply hne_top
    rw [eq_top_iff]
    intro x _
    exact hall x
  rcases hex with ⟨v, hv⟩
  refine ⟨v, ?_, ?_⟩
  · intro t₁ t₂ hne1 hne2
    rcases hne1 with ⟨x₁, ⟨u₁, hu₁, hx1a⟩, ⟨w₁, hw₁, hx1b⟩⟩
    rcases hne2 with ⟨x₂, ⟨u₂, hu₂, hx2a⟩, ⟨w₂, hw₂, hx2b⟩⟩
    have h1 : a₁ - a₂ - t₁ • v ∈ U₁ ⊔ U₂ := by
      have heq : a₁ - a₂ - t₁ • v = w₁ - u₁ := by
        have : a₁ + u₁ = a₂ + t₁ • v + w₁ := hx1a.symm.trans hx1b
        calc a₁ - a₂ - t₁ • v = (a₁ + u₁) - (a₂ + t₁ • v) - u₁ := by abel
          _ = (a₂ + t₁ • v + w₁) - (a₂ + t₁ • v) - u₁ := by rw [this]
          _ = w₁ - u₁ := by abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hw₁) (Submodule.mem_sup_left hu₁)
    have h2 : a₁ - a₂ - t₂ • v ∈ U₁ ⊔ U₂ := by
      have heq : a₁ - a₂ - t₂ • v = w₂ - u₂ := by
        have : a₁ + u₂ = a₂ + t₂ • v + w₂ := hx2a.symm.trans hx2b
        calc a₁ - a₂ - t₂ • v = (a₁ + u₂) - (a₂ + t₂ • v) - u₂ := by abel
          _ = (a₂ + t₂ • v + w₂) - (a₂ + t₂ • v) - u₂ := by rw [this]
          _ = w₂ - u₂ := by abel
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hw₂) (Submodule.mem_sup_left hu₂)
    have hdiff : (t₂ - t₁) • v ∈ U₁ ⊔ U₂ := by
      have heq : (t₂ - t₁) • v = (a₁ - a₂ - t₁ • v) - (a₁ - a₂ - t₂ • v) := by
        rw [sub_smul]; abel
      rw [heq]
      exact Submodule.sub_mem _ h1 h2
    by_contra hne
    have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hvmem : v ∈ U₁ ⊔ U₂ := by
      have := Submodule.smul_mem (U₁ ⊔ U₂) (t₂ - t₁)⁻¹ hdiff
      rwa [inv_smul_smul₀ hsub] at this
    exact hv hvmem
  · intro _hInf
    by_contra hall
    push Not at hall
    have hne : ∀ t : K, (affineSubspace a₁ U₁ ∩ affineSubspace (a₂ + t • v) U₂).Nonempty := hall
    -- Every t₁, t₂ : K must be equal, contradicting Infinite K!
    have huniq : ∀ t₁ t₂ : K, t₁ = t₂ := by
      intro t₁ t₂
      rcases hne t₁ with ⟨x₁, ⟨u₁, hu₁, hx1a⟩, ⟨w₁, hw₁, hx1b⟩⟩
      rcases hne t₂ with ⟨x₂, ⟨u₂, hu₂, hx2a⟩, ⟨w₂, hw₂, hx2b⟩⟩
      have h1 : a₁ - a₂ - t₁ • v ∈ U₁ ⊔ U₂ := by
        have : a₁ + u₁ = a₂ + t₁ • v + w₁ := hx1a.symm.trans hx1b
        have heq : a₁ - a₂ - t₁ • v = w₁ - u₁ := by
          calc a₁ - a₂ - t₁ • v = (a₁ + u₁) - (a₂ + t₁ • v) - u₁ := by abel
            _ = (a₂ + t₁ • v + w₁) - (a₂ + t₁ • v) - u₁ := by rw [this]
            _ = w₁ - u₁ := by abel
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right hw₁) (Submodule.mem_sup_left hu₁)
      have h2 : a₁ - a₂ - t₂ • v ∈ U₁ ⊔ U₂ := by
        have : a₁ + u₂ = a₂ + t₂ • v + w₂ := hx2a.symm.trans hx2b
        have heq : a₁ - a₂ - t₂ • v = w₂ - u₂ := by
          calc a₁ - a₂ - t₂ • v = (a₁ + u₂) - (a₂ + t₂ • v) - u₂ := by abel
            _ = (a₂ + t₂ • v + w₂) - (a₂ + t₂ • v) - u₂ := by rw [this]
            _ = w₂ - u₂ := by abel
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right hw₂) (Submodule.mem_sup_left hu₂)
      have hdiff : (t₂ - t₁) • v ∈ U₁ ⊔ U₂ := by
        have heq : (t₂ - t₁) • v = (a₁ - a₂ - t₁ • v) - (a₁ - a₂ - t₂ • v) := by
          rw [sub_smul]; abel
        rw [heq]
        exact Submodule.sub_mem _ h1 h2
      by_contra hneq
      have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hneq)
      have hvmem : v ∈ U₁ ⊔ U₂ := by
        have := Submodule.smul_mem (U₁ ⊔ U₂) (t₂ - t₁)⁻¹ hdiff
        rwa [inv_smul_smul₀ hsub] at this
      exact hv hvmem
    have h01 : (0 : K) = 1 := huniq 0 1
    exact zero_ne_one h01

end Part2_AffineTranslation

/-! ### Part 3: Transversal Moving Lemma & Roberts's Polynomial $\mathbb{A}^1$-Family -/

section Part3_TransversalMoving

lemma finrank_inter_of_transverse {K : Type} [Field K] {n : ℕ}
    (U₁ U₂ : Submodule K (Fin n → K)) (g : Matrix (Fin n) (Fin n) K)
    (hdet : IsUnit g.det) (hsup : U₁ ⊔ U₂.map (Matrix.mulVecLin g) = ⊤) :
    Module.finrank K ↥(U₁ ⊓ U₂.map (Matrix.mulVecLin g)) =
      Module.finrank K U₁ + Module.finrank K U₂ - n := by
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq U₁ (U₂.map (Matrix.mulVecLin g))
  rw [hsup, finrank_top, Module.finrank_fin_fun K] at hgr
  have hinj : Function.Injective (Matrix.mulVecLin g) := by
    let gInv : Matrix (Fin n) (Fin n) K := g⁻¹
    have hmul : gInv * g = 1 := Matrix.nonsing_inv_mul g hdet
    intro x y hxy
    have h1 : (gInv * g) *ᵥ x = (gInv * g) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (gInv *ᵥ ·) hxy
    simpa [hmul] using h1
  have hmap_fin : Module.finrank K ↥(U₂.map (Matrix.mulVecLin g)) = Module.finrank K U₂ :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Matrix.mulVecLin g) hinj U₂).symm
  omega

lemma transversal_moving_family (K : Type) [Field K] (n : ℕ)
    (U₁ U₂ : Submodule K (Fin n → K))
    (hdim : n ≤ Module.finrank K U₁ + Module.finrank K U₂) :
    ∃ g : Matrix (Fin n) (Fin n) K,
      IsUnit g.det ∧
      U₁ ⊔ U₂.map (Matrix.mulVecLin g) = ⊤ ∧
      Module.finrank K ↥(U₁ ⊓ U₂.map (Matrix.mulVecLin g)) =
        Module.finrank K U₁ + Module.finrank K U₂ - n ∧
      Set.Finite {t : K | ¬ IsUnit (linFamily g t).det ∨
        U₁ ⊔ U₂.map (Matrix.mulVecLin (linFamily g t)) ≠ ⊤} ∧
      (∀ t : K, IsUnit (linFamily g t).det →
        U₁ ⊔ U₂.map (Matrix.mulVecLin (linFamily g t)) = ⊤ →
        Module.finrank K ↥(U₁ ⊓ U₂.map (Matrix.mulVecLin (linFamily g t))) =
          Module.finrank K U₁ + Module.finrank K U₂ - n) := by
  classical
  -- Step 1: Choose complements W₁ of U₁ and W₂ of U₂
  rcases Submodule.exists_isCompl U₁ with ⟨W₁, hW₁⟩
  rcases Submodule.exists_isCompl U₂ with ⟨W₂, hW₂⟩
  set d₁ := Module.finrank K U₁
  set dW₁ := Module.finrank K W₁
  set d₂ := Module.finrank K U₂
  set dW₂ := Module.finrank K W₂
  have hsum1 : d₁ + dW₁ = n := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq U₁ W₁
    rw [hW₁.sup_eq_top, hW₁.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun K] at hgr
    exact hgr.symm
  have hsum2 : d₂ + dW₂ = n := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq U₂ W₂
    rw [hW₂.sup_eq_top, hW₂.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun K] at hgr
    exact hgr.symm
  have hdW1_le_d2 : dW₁ ≤ d₂ := by omega
  -- Step 2: Construct bases e (from U₁ ⊕ W₁) and f (from U₂ ⊕ W₂)
  let b₁ : Module.Basis (Fin d₁) K U₁ := Module.finBasis K U₁
  let bW₁ : Module.Basis (Fin dW₁) K W₁ := Module.finBasis K W₁
  let b₂ : Module.Basis (Fin d₂) K U₂ := Module.finBasis K U₂
  let bW₂ : Module.Basis (Fin dW₂) K W₂ := Module.finBasis K W₂
  let e : Module.Basis (Fin d₁ ⊕ Fin dW₁) K (Fin n → K) :=
    (b₁.prod bW₁).map (Submodule.prodEquivOfIsCompl U₁ W₁ hW₁)
  let f : Module.Basis (Fin d₂ ⊕ Fin dW₂) K (Fin n → K) :=
    (b₂.prod bW₂).map (Submodule.prodEquivOfIsCompl U₂ W₂ hW₂)
  -- Bijection σ : Fin d₂ ⊕ Fin dW₂ ≃ Fin d₁ ⊕ Fin dW₁ mapping first dW₁ elements of Fin d₂ to Fin dW₁
  let σ : (Fin d₂ ⊕ Fin dW₂) ≃ (Fin d₁ ⊕ Fin dW₁) :=
    finSumFinEquiv.trans
      ((finCongr (by omega : d₂ + dW₂ = dW₁ + d₁)).trans
        (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin dW₁) (Fin d₁))))
  have hσ_map : ∀ j : Fin dW₁,
      σ (Sum.inl ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩) = Sum.inr j := by
    intro j
    have h1 : finSumFinEquiv (Sum.inl ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩ : Fin d₂ ⊕ Fin dW₂) =
        ⟨j.val, by omega⟩ := by
      ext; simp [finSumFinEquiv]
    have h2 : finCongr (by omega : d₂ + dW₂ = dW₁ + d₁) ⟨j.val, by omega⟩ =
        (⟨j.val, by omega⟩ : Fin (dW₁ + d₁)) := by
      ext; rfl
    have h3 : (finSumFinEquiv : Fin dW₁ ⊕ Fin d₁ ≃ Fin (dW₁ + d₁)) (Sum.inl j) =
        ⟨j.val, by omega⟩ := by
      ext; simp [finSumFinEquiv]
    dsimp only [σ, Equiv.trans_apply]
    rw [h1, h2, ← h3, Equiv.symm_apply_apply]
    rfl
  -- Step 3: Build gEquiv : (Fin n → K) ≃ₗ[K] (Fin n → K) and its matrix g
  let gEquiv : (Fin n → K) ≃ₗ[K] (Fin n → K) := f.equiv e σ
  let g : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' gEquiv.toLinearMap
  have hg_mulVec : Matrix.mulVecLin g = gEquiv.toLinearMap := Matrix.toLin'_toMatrix' _
  have hg_det : IsUnit g.det := by
    let gInv : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' gEquiv.symm.toLinearMap
    have hmul : g * gInv = 1 := by
      rw [← LinearMap.toMatrix'_comp, gEquiv.comp_symm, LinearMap.toMatrix'_id]
    have hdetmul : g.det * gInv.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdetmul)
  have he_inl : ∀ i : Fin d₁, e (Sum.inl i) = (b₁ i).1 := by
    intro i
    simp [e, Submodule.prodEquivOfIsCompl]
    change (U₁.subtype.coprod W₁.subtype) (b₁ i, 0) = (b₁ i).1
    simp
  have he_inr : ∀ j : Fin dW₁, e (Sum.inr j) = (bW₁ j).1 := by
    intro j
    simp [e, Submodule.prodEquivOfIsCompl]
    change (U₁.subtype.coprod W₁.subtype) (0, bW₁ j) = (bW₁ j).1
    simp
  have hf_inl : ∀ i : Fin d₂, f (Sum.inl i) = (b₂ i).1 := by
    intro i
    simp [f, Submodule.prodEquivOfIsCompl]
    change (U₂.subtype.coprod W₂.subtype) (b₂ i, 0) = (b₂ i).1
    simp
  have hg_b2 : ∀ j : Fin dW₁,
      g *ᵥ (b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).1 = (bW₁ j).1 := by
    intro j
    have h1 : g *ᵥ (b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).1 =
        gEquiv (f (Sum.inl ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩)) := by
      rw [hf_inl, ← Matrix.mulVecLin_apply, hg_mulVec]; rfl
    rw [h1, Module.Basis.equiv_apply, hσ_map j, he_inr]
  have hsup_g : U₁ ⊔ U₂.map (Matrix.mulVecLin g) = ⊤ := by
    rw [eq_top_iff, ← hW₁.sup_eq_top]
    apply sup_le_sup_left
    intro w hw
    have hw_rep : (⟨w, hw⟩ : W₁) = ∑ j : Fin dW₁, (bW₁.repr ⟨w, hw⟩ j) • bW₁ j :=
      (bW₁.sum_repr ⟨w, hw⟩).symm
    have hw_eq : w = ∑ j : Fin dW₁, (bW₁.repr ⟨w, hw⟩ j) • (bW₁ j).1 := by
      have hval := congrArg Subtype.val hw_rep
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval
    rw [hw_eq]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    refine ⟨(b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).1,
      (b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).2, ?_⟩
    exact hg_b2 j
  have hinter_g := finrank_inter_of_transverse U₁ U₂ g hg_det hsup_g
  -- Step 4: Polynomial family Gp and column matrix Mp for Roberts's "almost all t" theorem
  let Gp : Matrix (Fin n) (Fin n) (Polynomial K) :=
    ((1 : Polynomial K) - Polynomial.X) • (1 : Matrix (Fin n) (Fin n) (Polynomial K)) +
    (Polynomial.X : Polynomial K) • g.map Polynomial.C
  have hGp_eval : ∀ t : K, Gp.map (Polynomial.evalRingHom t) = linFamily g t := by
    intro t
    ext i j
    simp only [Gp, linFamily, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Polynomial.coe_evalRingHom]
    split_ifs <;> simp <;> ring
  have hp1_eval : ∀ t : K, Polynomial.eval t Gp.det = (linFamily g t).det := by
    intro t
    rw [← hGp_eval t]
    exact RingHom.map_det (Polynomial.evalRingHom t) Gp
  have hp1_ne : Gp.det ≠ 0 := by
    intro h0
    have h0' := congrArg (Polynomial.eval (0 : K)) h0
    rw [hp1_eval 0, Polynomial.eval_zero] at h0'
    have hG0 : linFamily g 0 = 1 := by simp [linFamily]
    rw [hG0, Matrix.det_one] at h0'
    exact one_ne_zero h0'
  -- Column-index equivalence idxEquiv : Fin n ≃ Fin d₁ ⊕ Fin dW₁
  let idxEquiv : Fin n ≃ Fin d₁ ⊕ Fin dW₁ :=
    (finCongr hsum1.symm).trans finSumFinEquiv.symm
  let Mp : Matrix (Fin n) (Fin n) (Polynomial K) := Matrix.of fun r c =>
    match idxEquiv c with
    | Sum.inl i => Polynomial.C ((b₁ i).1 r)
    | Sum.inr j =>
        (Gp *ᵥ (fun k => Polynomial.C ((b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).1 k))) r
  let Mt : K → Matrix (Fin n) (Fin n) K := fun t => Mp.map (Polynomial.evalRingHom t)
  have hMt_col : ∀ (t : K) (c : Fin n) (r : Fin n),
      Mt t r c = match idxEquiv c with
        | Sum.inl i => (b₁ i).1 r
        | Sum.inr j =>
            (linFamily g t *ᵥ (b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).1) r := by
    intro t c r
    simp only [Mt, Mp, Matrix.map_apply, Matrix.of_apply]
    cases idxEquiv c with
    | inl i => simp
    | inr j =>
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
      apply Finset.sum_congr rfl
      intro k _
      have hcell := congrArg (fun M : Matrix (Fin n) (Fin n) K => M r k) (hGp_eval t)
      simp only [Matrix.map_apply, Polynomial.coe_evalRingHom] at hcell
      rw [hcell]
  have hp2_eval : ∀ t : K, Polynomial.eval t Mp.det = (Mt t).det := by
    intro t
    exact RingHom.map_det (Polynomial.evalRingHom t) Mp
  -- At t = 1, columns of Mt 1 are the basis e (reindexed by idxEquiv), so det (Mt 1) ≠ 0!
  have hp2_ne : Mp.det ≠ 0 := by
    intro h0
    have hdet1 : (Mt 1).det = 0 := by
      rw [← hp2_eval 1, h0, Polynomial.eval_zero]
    -- Since det (Mt 1) = 0, Matrix.mulVecLin (Mt 1) is not injective, contradicting basis e!
    have hcol1 : ∀ c : Fin n, (Mt 1) *ᵥ (Pi.single c 1) = e (idxEquiv c) := by
      intro c
      ext r
      have hmv : ((Mt 1) *ᵥ (Pi.single c 1)) r = Mt 1 r c := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmv, hMt_col 1 c r]
      have hG1 : linFamily g 1 = g := by simp [linFamily]
      cases hidx : idxEquiv c with
      | inl i => dsimp only; rw [he_inl]
      | inr j => dsimp only; rw [hG1, hg_b2 j, he_inr]
    have hmul_eq : ∀ x : Fin n → K, (Mt 1) *ᵥ x = ∑ c : Fin n, x c • e (idxEquiv c) := by
      intro x
      have hx : x = ∑ c : Fin n, x c • Pi.single c (1 : K) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc (Mt 1) *ᵥ x
          = (Mt 1) *ᵥ (∑ c : Fin n, x c • Pi.single c (1 : K)) := by rw [← hx]
        _ = ∑ c : Fin n, x c • ((Mt 1) *ᵥ Pi.single c (1 : K)) := by
              rw [Matrix.mulVec_sum]
              apply Finset.sum_congr rfl
              intro c _; rw [Matrix.mulVec_smul]
        _ = ∑ c : Fin n, x c • e (idxEquiv c) := by
              apply Finset.sum_congr rfl
              intro c _; rw [hcol1 c]
    have hinj1 : Function.Injective (Matrix.mulVecLin (Mt 1)) := by
      intro x y hxy
      have hsub : (Mt 1) *ᵥ (x - y) = 0 := by
        change Matrix.mulVecLin (Mt 1) (x - y) = 0
        rw [map_sub, hxy, sub_self]
      rw [hmul_eq] at hsub
      let e' : Module.Basis (Fin n) K (Fin n → K) := e.reindex idxEquiv.symm
      have hlin := e'.linearIndependent
      have hsub' : ∑ c : Fin n, (x - y) c • e' c = 0 := by
        simpa [e', Module.Basis.reindex_apply] using hsub
      have hzero : ∀ c : Fin n, (x - y) c = 0 := fun c =>
        Fintype.linearIndependent_iff.mp hlin (x - y) hsub' c
      ext c
      exact sub_eq_zero.mp (hzero c)
    have hsurj1 : Function.Surjective (Matrix.mulVecLin (Mt 1)) :=
      (LinearMap.injective_iff_surjective (f := Matrix.mulVecLin (Mt 1))).mp hinj1
    let eqv1 : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective _ ⟨hinj1, hsurj1⟩
    let M1inv : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' eqv1.symm.toLinearMap
    have hM1mul : (Mt 1) * M1inv = 1 := by
      have hlin : (Matrix.mulVecLin (Mt 1)).comp eqv1.symm.toLinearMap = LinearMap.id :=
        eqv1.comp_symm
      have hmat := congrArg LinearMap.toMatrix' hlin
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at hmat
      have hMt1 : LinearMap.toMatrix' (Matrix.mulVecLin (Mt 1)) = Mt 1 := by
        ext i j
        simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hMt1] at hmat
      exact hmat
    have hdetprod : (Mt 1).det * M1inv.det = 1 := by
      rw [← Matrix.det_mul, hM1mul, Matrix.det_one]
    rw [hdet1, zero_mul] at hdetprod
    exact zero_ne_one hdetprod
  -- If Polynomial.eval t Mp.det ≠ 0, then U₁ ⊔ U₂.map (linFamily g t) = ⊤
  have hgood_sup : ∀ t : K, Polynomial.eval t Mp.det ≠ 0 →
      U₁ ⊔ U₂.map (Matrix.mulVecLin (linFamily g t)) = ⊤ := by
    intro t hne
    have hdet_unit : IsUnit (Mt t).det := isUnit_iff_ne_zero.mpr (by rw [← hp2_eval t]; exact hne)
    rw [eq_top_iff]
    intro y _
    -- Write y = (Mt t) *ᵥ ((Mt t)⁻¹ *ᵥ y) = ∑ c, x c • col_c(Mt t)
    set x : Fin n → K := (Mt t)⁻¹ *ᵥ y
    have hy : y = (Mt t) *ᵥ x := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Mt t) hdet_unit, Matrix.one_mulVec]
    have hy_sum : y = ∑ c : Fin n, x c • ((Mt t) *ᵥ Pi.single c 1) := by
      have hx : x = ∑ c : Fin n, x c • Pi.single c (1 : K) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc y = (Mt t) *ᵥ x := hy
        _ = (Mt t) *ᵥ (∑ c : Fin n, x c • Pi.single c (1 : K)) := by rw [← hx]
        _ = ∑ c : Fin n, x c • ((Mt t) *ᵥ Pi.single c (1 : K)) := by
              rw [Matrix.mulVec_sum]
              apply Finset.sum_congr rfl
              intro c _; rw [Matrix.mulVec_smul]
    rw [hy_sum]
    apply Submodule.sum_mem
    intro c _
    apply Submodule.smul_mem
    have hcol_mem : (Mt t) *ᵥ Pi.single c 1 ∈ U₁ ⊔ U₂.map (Matrix.mulVecLin (linFamily g t)) := by
      have hcol : ∀ r, ((Mt t) *ᵥ Pi.single c 1) r = Mt t r c := fun r => by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      cases hidx : idxEquiv c with
      | inl i =>
        have heq : (Mt t) *ᵥ Pi.single c 1 = (b₁ i).1 := by
          ext r; rw [hcol r, hMt_col t c r, hidx]
        rw [heq]
        exact Submodule.mem_sup_left (b₁ i).2
      | inr j =>
        have heq : (Mt t) *ᵥ Pi.single c 1 =
            linFamily g t *ᵥ (b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).1 := by
          ext r; rw [hcol r, hMt_col t c r, hidx]
        rw [heq]
        exact Submodule.mem_sup_right
          ⟨(b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).1,
           (b₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdW1_le_d2⟩).2, rfl⟩
    exact hcol_mem
  -- Bad set is contained in roots of Gp.det ∪ roots of Mp.det, hence finite!
  have hfin : Set.Finite {t : K | ¬ IsUnit (linFamily g t).det ∨
      U₁ ⊔ U₂.map (Matrix.mulVecLin (linFamily g t)) ≠ ⊤} := by
    have hsub : {t : K | ¬ IsUnit (linFamily g t).det ∨
        U₁ ⊔ U₂.map (Matrix.mulVecLin (linFamily g t)) ≠ ⊤} ⊆
        ((Gp.det.roots.toFinset ∪ Mp.det.roots.toFinset : Finset K) : Set K) := by
      intro t ht
      simp only [Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset,
        Polynomial.mem_roots hp1_ne, Polynomial.mem_roots hp2_ne, Polynomial.IsRoot]
      rcases ht with h1 | h2
      · left
        rw [hp1_eval t]
        by_contra hne
        exact h1 (isUnit_iff_ne_zero.mpr hne)
      · right
        by_contra hne
        exact h2 (hgood_sup t hne)
    exact (Finset.finite_toSet _).subset hsub
  exact ⟨g, hg_det, hsup_g, hinter_g, hfin,
    fun t hdet hsup => finrank_inter_of_transverse U₁ U₂ (linFamily g t) hdet hsup⟩

end Part3_TransversalMoving

/-! ### Part 4: Principal Hypersurface Moving in $\mathbb{C}[X_0, \dots, X_{n-1}]$ -/

section Part4_HypersurfaceMoving

lemma hypersurface_moving (n : ℕ) (f : MvPolynomial (Fin n) ℂ) (t : ℂ) (ht : t ≠ 0) :
    Ideal.span ({f, f - MvPolynomial.C t} : Set (MvPolynomial (Fin n) ℂ)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hf : f ∈ Ideal.span ({f, f - MvPolynomial.C t} : Set (MvPolynomial (Fin n) ℂ)) :=
    Ideal.subset_span (by simp)
  have hft : f - MvPolynomial.C t ∈
      Ideal.span ({f, f - MvPolynomial.C t} : Set (MvPolynomial (Fin n) ℂ)) :=
    Ideal.subset_span (by simp)
  have hCt : MvPolynomial.C t ∈
      Ideal.span ({f, f - MvPolynomial.C t} : Set (MvPolynomial (Fin n) ℂ)) := by
    have hsub := Ideal.sub_mem _ hf hft
    rwa [sub_sub_cancel] at hsub
  have h1 : MvPolynomial.C t⁻¹ * MvPolynomial.C t = (1 : MvPolynomial (Fin n) ℂ) := by
    rw [← map_mul, inv_mul_cancel₀ ht, map_one]
  rw [← h1]
  exact Ideal.mul_mem_left _ (MvPolynomial.C t⁻¹) hCt

end Part4_HypersurfaceMoving

end OMA.P_mo_116603

open OMA.S_mo_116603 OMA.P_mo_116603

theorem OMA.solution : type_of% @OMA.S_mo_116603.main :=
  ⟨⟨chow_inter_unique_of_moving, moving_part2_necessary⟩,
   affine_translation_moving,
   transversal_moving_family,
   hypersurface_moving⟩
