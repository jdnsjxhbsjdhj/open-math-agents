import OMAStatements.S_mo_275827
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_275827

namespace OMA.P_mo_275827

open Classical

private def AlmostSub (a b : Set ℕ) : Prop :=
  (a \ b).Finite

private def AlmostDisj (a b : Set ℕ) : Prop :=
  (a ∩ b).Finite

private def IsAD (M : Set (Set ℕ)) : Prop :=
  (∀ a ∈ M, a.Infinite) ∧ M.Pairwise AlmostDisj

private def IsMAD (M : Set (Set ℕ)) : Prop :=
  IsAD M ∧ ∀ x : Set ℕ, x.Infinite → ∃ a ∈ M, (x ∩ a).Infinite

private def Refines (M₂ M₁ : Set (Set ℕ)) : Prop :=
  ∀ b ∈ M₂, ∃ a ∈ M₁, AlmostSub b a

private def Shatters (M : Set (Set ℕ)) (x : Set ℕ) : Prop :=
  ∃ a₁ ∈ M, ∃ a₂ ∈ M, a₁ ≠ a₂ ∧ (x ∩ a₁).Infinite ∧ (x ∩ a₂).Infinite

private def IsShattering (Fam : Set (Set (Set ℕ))) : Prop :=
  (∀ M ∈ Fam, IsMAD M) ∧ ∀ x : Set ℕ, x.Infinite → ∃ M ∈ Fam, Shatters M x

private lemma almostSub_refl (a : Set ℕ) : AlmostSub a a := by
  simp [AlmostSub]

private lemma almostSub_of_subset {a b : Set ℕ} (h : a ⊆ b) : AlmostSub a b := by
  rw [AlmostSub, Set.sdiff_eq_empty.mpr h]
  exact Set.finite_empty

private lemma almostSub_trans {a b c : Set ℕ} (hab : AlmostSub a b) (hbc : AlmostSub b c) :
    AlmostSub a c := by
  refine (hab.union hbc).subset ?_
  intro x hx
  by_cases hxb : x ∈ b
  · exact Or.inr ⟨hxb, hx.2⟩
  · exact Or.inl ⟨hx.1, hxb⟩

private lemma infinite_inter_of_almostSub {x a b : Set ℕ}
    (hxa : (x ∩ a).Infinite) (hab : AlmostSub a b) : (x ∩ b).Infinite := by
  intro hfin
  apply hxa
  refine (hfin.union hab).subset ?_
  intro n hn
  by_cases hnb : n ∈ b
  · exact Or.inl ⟨hn.1, hnb⟩
  · exact Or.inr ⟨hn.2, hnb⟩

private lemma unique_of_isAD_inter_almostSub {M : Set (Set ℕ)} (hM : IsAD M)
    {a₁ a₂ x : Set ℕ} (ha₁ : a₁ ∈ M) (ha₂ : a₂ ∈ M)
    (hinter : (x ∩ a₁).Infinite) (hsub : AlmostSub x a₂) : a₁ = a₂ := by
  by_contra hne
  apply hinter
  refine (hsub.union (hM.2 ha₁ ha₂ hne)).subset ?_
  intro n hn
  by_cases hn₂ : n ∈ a₂
  · exact Or.inr ⟨hn.2, hn₂⟩
  · exact Or.inl ⟨hn.1, hn₂⟩

private lemma unique_of_isAD_almostSub {M : Set (Set ℕ)} (hM : IsAD M)
    {a₁ a₂ x : Set ℕ} (ha₁ : a₁ ∈ M) (ha₂ : a₂ ∈ M)
    (hx : x.Infinite) (h₁ : AlmostSub x a₁) (h₂ : AlmostSub x a₂) : a₁ = a₂ := by
  have hinter : (x ∩ a₁).Infinite := by
    intro hfin
    apply hx
    refine (hfin.union h₁).subset ?_
    intro n hn
    by_cases hn₁ : n ∈ a₁
    · exact Or.inl ⟨hn, hn₁⟩
    · exact Or.inr ⟨hn, hn₁⟩
  exact unique_of_isAD_inter_almostSub hM ha₁ ha₂ hinter h₂

private lemma refines_refl (M : Set (Set ℕ)) : Refines M M :=
  fun b hb => ⟨b, hb, almostSub_refl b⟩

private lemma refines_trans {M₃ M₂ M₁ : Set (Set ℕ)}
    (h₃₂ : Refines M₃ M₂) (h₂₁ : Refines M₂ M₁) : Refines M₃ M₁ := by
  intro c hc
  obtain ⟨b, hb, hcb⟩ := h₃₂ c hc
  obtain ⟨a, ha, hba⟩ := h₂₁ b hb
  exact ⟨a, ha, almostSub_trans hcb hba⟩

private lemma almostSub_of_refines_inter {M₂ M₁ : Set (Set ℕ)}
    (hM₁ : IsAD M₁) (href : Refines M₂ M₁) {b a : Set ℕ}
    (hb : b ∈ M₂) (ha : a ∈ M₁) (hinter : (b ∩ a).Infinite) : AlmostSub b a := by
  obtain ⟨a', ha', hba'⟩ := href b hb
  have heq : a = a' := unique_of_isAD_inter_almostSub hM₁ ha ha' hinter hba'
  rwa [heq]

private lemma not_shatters_iff {M : Set (Set ℕ)} (hM : IsMAD M) {x : Set ℕ} (hx : x.Infinite) :
    ¬ Shatters M x ↔ ∃ a ∈ M, AlmostSub x a := by
  constructor
  · intro hns
    obtain ⟨a, ha, hxa⟩ := hM.2 x hx
    refine ⟨a, ha, ?_⟩
    by_contra hinf
    obtain ⟨b, hb, hxb⟩ := hM.2 (x \ a) hinf
    have hne : a ≠ b := by
      rintro rfl
      apply hxb
      have : (x \ a) ∩ a = ∅ := Set.sdiff_inter_self
      rw [this]
      exact Set.finite_empty
    have hxb' : (x ∩ b).Infinite := hxb.mono (Set.inter_subset_inter_left b Set.sdiff_subset)
    exact hns ⟨a, ha, b, hb, hne, hxa, hxb'⟩
  · rintro ⟨a, ha, hxa⟩ ⟨a₁, ha₁, a₂, ha₂, hne, hx₁, hx₂⟩
    have h1 : a₁ = a := unique_of_isAD_inter_almostSub hM.1 ha₁ ha hx₁ hxa
    have h2 : a₂ = a := unique_of_isAD_inter_almostSub hM.1 ha₂ ha hx₂ hxa
    exact hne (h1.trans h2.symm)

private lemma exists_ad_family_continuum {X : Set ℕ} (hX : X.Infinite) :
    ∃ f : Set ℕ → Set ℕ,
      (∀ s, (f s).Infinite) ∧ (∀ s, f s ⊆ X) ∧ (∀ s t, s ≠ t → AlmostDisj (f s) (f t)) := by
  let g : List Bool → ℕ := fun l => Nat.nth (· ∈ X) (Encodable.encode l)
  have hg_inj : Function.Injective g :=
    (Nat.nth_injective hX).comp Encodable.encode_injective
  have hg_mem : ∀ l, g l ∈ X := fun l => Nat.nth_mem_of_infinite hX (Encodable.encode l)
  let pref : Set ℕ → ℕ → List Bool := fun s n =>
    List.ofFn (fun i : Fin n => if i.1 ∈ s then true else false)
  let f : Set ℕ → Set ℕ := fun s => Set.range (fun n => g (pref s n))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s
    apply Set.infinite_range_of_injective
    intro n₁ n₂ heq
    have hp : pref s n₁ = pref s n₂ := hg_inj heq
    have hlen := congrArg List.length hp
    simpa [pref] using hlen
  · intro s
    rintro _ ⟨n, rfl⟩
    exact hg_mem _
  · intro s t hst
    have hex : ∃ k : ℕ, ¬ (k ∈ s ↔ k ∈ t) := by
      by_contra hall
      push Not at hall
      exact hst (Set.ext hall)
    obtain ⟨k, hk⟩ := hex
    refine ((Set.finite_Iic k).image (fun n => g (pref s n))).subset ?_
    rintro x ⟨⟨n₁, rfl⟩, ⟨n₂, h2⟩⟩
    have hp : pref s n₁ = pref t n₂ := hg_inj h2.symm
    have hlen : n₁ = n₂ := by
      have := congrArg List.length hp
      simpa [pref] using this
    have hle : n₁ ≤ k := by
      by_contra hgt
      have hlt₁ : k < n₁ := Nat.lt_of_not_ge hgt
      have hlt₂ : k < n₂ := hlen ▸ hlt₁
      have hget := congrArg (fun l : List Bool => l[k]?) hp
      simp only [pref, List.getElem?_ofFn, hlt₁, hlt₂, dite_true, Option.some.injEq] at hget
      apply hk
      by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp [hs, ht] at hget ⊢
    exact ⟨n₁, hle, rfl⟩

private lemma exists_ad_reaping_continuum :
    ∃ family : Set (Set ℕ), IsReaping family ∧ family.Pairwise AlmostDisj := by
  obtain ⟨A, hA_inf, _, hA_ad⟩ := exists_ad_family_continuum Set.infinite_univ
  let B : Set ℕ → Set ℕ := fun d => if (A d ∩ d).Infinite then A d ∩ d else A d \ d
  refine ⟨Set.range B, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨d, rfl⟩
    dsimp only [B]
    split_ifs with h
    · exact h
    · intro hfin
      apply hA_inf d
      have hsub : A d ⊆ (A d ∩ d) ∪ (A d \ d) := by
        intro n hn
        by_cases hnd : n ∈ d
        · exact Or.inl ⟨hn, hnd⟩
        · exact Or.inr ⟨hn, hnd⟩
      exact ((Set.not_infinite.mp h).union hfin).subset hsub
  · intro d
    refine ⟨B d, ⟨d, rfl⟩, ?_⟩
    dsimp only [B]
    split_ifs with h
    · left
      have : (A d ∩ d) \ d = ∅ := by ext x; simp
      rw [this]
      exact Set.finite_empty
    · right
      have : (A d \ d) ∩ d = ∅ := by ext x; simp
      rw [this]
      exact Set.finite_empty
  · rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩ hne
    have hd : d₁ ≠ d₂ := fun heq => hne (congrArg B heq)
    have hsub₁ : B d₁ ⊆ A d₁ := by
      dsimp only [B]
      split_ifs
      · exact Set.inter_subset_left
      · exact Set.sdiff_subset
    have hsub₂ : B d₂ ⊆ A d₂ := by
      dsimp only [B]
      split_ifs
      · exact Set.inter_subset_left
      · exact Set.sdiff_subset
    exact (hA_ad d₁ d₂ hd).subset (Set.inter_subset_inter hsub₁ hsub₂)

private lemma zorn_ad_on {X : Set ℕ} {D M₀ : Set (Set ℕ)}
    (hD_inf : ∀ a ∈ D, a.Infinite)
    (hD_dense : ∀ z : Set ℕ, z.Infinite → z ⊆ X → ∃ y ∈ D, y ⊆ z)
    (hM₀_sub : M₀ ⊆ D) (hM₀_ad : IsAD M₀) :
    ∃ M : Set (Set ℕ), M₀ ⊆ M ∧ M ⊆ D ∧ IsAD M ∧
      ∀ z : Set ℕ, z.Infinite → z ⊆ X → ∃ a ∈ M, (z ∩ a).Infinite := by
  let S : Set (Set (Set ℕ)) := { M | M₀ ⊆ M ∧ M ⊆ D ∧ IsAD M }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc ⟨M₁, hM₁⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact (hcS hM₁).1.trans (Set.subset_sUnion_of_mem hM₁)
    · exact Set.sUnion_subset fun M hM => (hcS hM).2.1
    · rintro a ⟨M, hMc, haM⟩
      exact (hcS hMc).2.2.1 a haM
    · rintro a ⟨Mₐ, hMₐ, ha⟩ b ⟨M_b, hM_b, hb⟩ hne
      rcases hc.total hMₐ hM_b with hle | hle
      · exact (hcS hM_b).2.2.2 (hle ha) hb hne
      · exact (hcS hMₐ).2.2.2 ha (hle hb) hne
  obtain ⟨M, _, hMmax⟩ := zorn_subset_nonempty S hchain M₀ ⟨Set.Subset.rfl, hM₀_sub, hM₀_ad⟩
  obtain ⟨hM₀M, hMD, hMad⟩ := hMmax.prop
  refine ⟨M, hM₀M, hMD, hMad, ?_⟩
  intro z hz hzX
  by_contra hall
  push Not at hall
  obtain ⟨y, hyD, hyz⟩ := hD_dense z hz hzX
  have hy_inf : y.Infinite := hD_inf y hyD
  have hy_disj : ∀ a ∈ M, AlmostDisj y a := fun a ha =>
    (hall a ha).subset (Set.inter_subset_inter_left a hyz)
  have hy_not : y ∉ M := by
    intro hyM
    have := hy_disj y hyM
    rw [AlmostDisj, Set.inter_self] at this
    exact hy_inf this
  have hM' : insert y M ∈ S := by
    refine ⟨hM₀M.trans (Set.subset_insert y M), Set.insert_subset hyD hMD, ?_, ?_⟩
    · rintro a (rfl | haM)
      · exact hy_inf
      · exact hMad.1 a haM
    · rintro a (rfl | haM) b (rfl | hbM) hne
      · exact (hne rfl).elim
      · exact hy_disj b hbM
      · rw [AlmostDisj, Set.inter_comm]
        exact hy_disj a haM
      · exact hMad.2 haM hbM hne
  have heq : insert y M = M := (hMmax.eq_of_subset hM' (Set.subset_insert y M)).symm
  exact hy_not (heq ▸ Set.mem_insert y M)

private lemma exists_mad_splitting {M : Set (Set ℕ)} (hM : IsMAD M) :
    ∃ M' : Set (Set ℕ), IsMAD M' ∧ Refines M' M ∧
      ∀ a ∈ M, Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥{ b ∈ M' | AlmostSub b a } := by
  have hpiece : ∀ a : ↥M, ∃ Mₐ : Set (Set ℕ),
      IsAD Mₐ ∧ (∀ b ∈ Mₐ, b ⊆ a.1) ∧
      (∀ z : Set ℕ, z.Infinite → z ⊆ a.1 → ∃ b ∈ Mₐ, (z ∩ b).Infinite) ∧
      Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥Mₐ := by
    intro a
    have ha_inf : a.1.Infinite := hM.1.1 a.1 a.2
    obtain ⟨f, hf_inf, hf_sub, hf_ad⟩ := exists_ad_family_continuum ha_inf
    have hf_inj : Function.Injective f := by
      intro s t heq
      by_contra hne
      have hfin := hf_ad s t hne
      rw [AlmostDisj, heq, Set.inter_self] at hfin
      exact hf_inf t hfin
    have hF_ad : IsAD (Set.range f) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨s, rfl⟩; exact hf_inf s
      · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
        exact hf_ad s t (fun h => hne (congrArg f h))
    let D : Set (Set ℕ) := { y | y.Infinite ∧ y ⊆ a.1 }
    obtain ⟨Mₐ, hsub, hMD, hMₐ_ad, hMₐ_max⟩ := zorn_ad_on
      (X := a.1) (D := D) (M₀ := Set.range f)
      (fun _ hy => hy.1) (fun z hz hzX => ⟨z, ⟨hz, hzX⟩, Set.Subset.rfl⟩)
      (by rintro _ ⟨s, rfl⟩; exact ⟨hf_inf s, hf_sub s⟩) hF_ad
    refine ⟨Mₐ, hMₐ_ad, fun b hb => (hMD hb).2, hMₐ_max, ?_⟩
    have hle1 : Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥(Set.range f) := by
      refine Cardinal.mk_le_of_injective (f := fun s => ⟨f s, ⟨s, rfl⟩⟩) ?_
      intro s t h
      exact hf_inj (congrArg Subtype.val h)
    exact hle1.trans (Cardinal.mk_le_mk_of_subset hsub)
  choose Mₐ hMₐ_ad hMₐ_sub hMₐ_max hMₐ_card using hpiece
  let M' : Set (Set ℕ) := ⋃ a : ↥M, Mₐ a
  refine ⟨M', ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro b ⟨_, ⟨a, rfl⟩, hb⟩
    exact (hMₐ_ad a).1 b hb
  · rintro b₁ ⟨_, ⟨a₁, rfl⟩, hb₁⟩ b₂ ⟨_, ⟨a₂, rfl⟩, hb₂⟩ hne
    by_cases ha : a₁ = a₂
    · subst ha
      exact (hMₐ_ad a₁).2 hb₁ hb₂ hne
    · have hne' : a₁.1 ≠ a₂.1 := fun h => ha (Subtype.ext h)
      exact (hM.1.2 a₁.2 a₂.2 hne').subset
        (Set.inter_subset_inter (hMₐ_sub a₁ b₁ hb₁) (hMₐ_sub a₂ b₂ hb₂))
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := hM.2 x hx
    obtain ⟨b, hb, hxb⟩ := hMₐ_max ⟨a, ha⟩ (x ∩ a) hxa Set.inter_subset_right
    refine ⟨b, Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hb⟩, ?_⟩
    exact hxb.mono (Set.inter_subset_inter_left b Set.inter_subset_left)
  · rintro b ⟨_, ⟨a, rfl⟩, hb⟩
    exact ⟨a.1, a.2, almostSub_of_subset (hMₐ_sub a b hb)⟩
  · intro a ha
    have hsub : Mₐ ⟨a, ha⟩ ⊆ { b ∈ M' | AlmostSub b a } := by
      intro b hb
      exact ⟨Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hb⟩, almostSub_of_subset (hMₐ_sub ⟨a, ha⟩ b hb)⟩
    exact (hMₐ_card ⟨a, ha⟩).trans (Cardinal.mk_le_mk_of_subset hsub)

private lemma exists_shattering : ∃ Fam : Set (Set (Set ℕ)), IsShattering Fam := by
  have hsplit : ∀ x : { s : Set ℕ // s.Infinite }, ∃ M : Set (Set ℕ), IsMAD M ∧ Shatters M x.1 := by
    intro x
    let g := Nat.nth (· ∈ x.1)
    have hg_inj : Function.Injective g := Nat.nth_injective x.2
    let x₁ : Set ℕ := Set.range (fun k => g (2 * k))
    let x₂ : Set ℕ := Set.range (fun k => g (2 * k + 1))
    have hx₁_inf : x₁.Infinite :=
      Set.infinite_range_of_injective (hg_inj.comp fun a b h => by omega)
    have hx₂_inf : x₂.Infinite :=
      Set.infinite_range_of_injective (hg_inj.comp fun a b h => by omega)
    have hdisj : x₁ ∩ x₂ = ∅ := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨a, rfl⟩ ⟨b, hab⟩
      have := hg_inj hab
      omega
    have hne : x₁ ≠ x₂ := by
      intro heq
      rw [heq, Set.inter_self] at hdisj
      exact hx₂_inf (hdisj ▸ Set.finite_empty)
    have hx₁_sub : x₁ ⊆ x.1 := by
      rintro _ ⟨k, rfl⟩; exact Nat.nth_mem_of_infinite x.2 _
    have hx₂_sub : x₂ ⊆ x.1 := by
      rintro _ ⟨k, rfl⟩; exact Nat.nth_mem_of_infinite x.2 _
    have hM₀_ad : IsAD ({x₁, x₂} : Set (Set ℕ)) := by
      refine ⟨?_, ?_⟩
      · rintro a (rfl | rfl)
        · exact hx₁_inf
        · exact hx₂_inf
      · rintro a (rfl | rfl) b (rfl | rfl) h
        · exact (h rfl).elim
        · rw [AlmostDisj, hdisj]; exact Set.finite_empty
        · rw [AlmostDisj, Set.inter_comm, hdisj]; exact Set.finite_empty
        · exact (h rfl).elim
    obtain ⟨M, hsub, _, hMad, hMmax⟩ := zorn_ad_on
      (X := Set.univ) (D := { y | y.Infinite }) (M₀ := {x₁, x₂})
      (fun _ hy => hy) (fun z hz _ => ⟨z, hz, Set.Subset.rfl⟩)
      (by rintro a (rfl | rfl); exact hx₁_inf; exact hx₂_inf) hM₀_ad
    refine ⟨M, ⟨hMad, fun z hz => hMmax z hz (Set.subset_univ _)⟩, ?_⟩
    refine ⟨x₁, hsub (Set.mem_insert _ _), x₂, hsub (Set.mem_insert_of_mem _ rfl), hne, ?_, ?_⟩
    · rw [Set.inter_eq_right.mpr hx₁_sub]; exact hx₁_inf
    · rw [Set.inter_eq_right.mpr hx₂_sub]; exact hx₂_inf
  choose M hM_mad hM_shat using hsplit
  refine ⟨Set.range M, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact hM_mad x
  · intro x hx; exact ⟨M ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hM_shat ⟨x, hx⟩⟩

private noncomputable def hCard : Cardinal.{0} :=
  sInf { c : Cardinal.{0} | ∃ Fam : Set (Set (Set ℕ)), IsShattering Fam ∧ Cardinal.mk ↥Fam = c }

private lemma hCard_mem :
    ∃ Fam : Set (Set (Set ℕ)), IsShattering Fam ∧ Cardinal.mk ↥Fam = hCard := by
  have hne : { c : Cardinal.{0} | ∃ Fam, IsShattering Fam ∧ Cardinal.mk ↥Fam = c }.Nonempty := by
    obtain ⟨Fam, hFam⟩ := exists_shattering
    exact ⟨Cardinal.mk ↥Fam, Fam, hFam, rfl⟩
  exact csInf_mem hne

private lemma not_shattering_of_lt_hCard {Fam : Set (Set (Set ℕ))}
    (hcard : Cardinal.mk ↥Fam < hCard) : ¬ IsShattering Fam := by
  intro hFam
  have hle : hCard ≤ Cardinal.mk ↥Fam :=
    csInf_le (OrderBot.bddBelow _) ⟨Fam, hFam, rfl⟩
  exact not_lt_of_ge hle hcard

private lemma one_lt_hCard : (1 : Cardinal.{0}) < hCard := by
  obtain ⟨Fam, hFam, hcard⟩ := hCard_mem
  rw [← hcard]
  by_contra hle
  have hle1 : Cardinal.mk ↥Fam ≤ 1 := not_lt.mp hle
  have hsub : Subsingleton ↥Fam := Cardinal.le_one_iff_subsingleton.mp hle1
  by_cases hemp : Fam.Nonempty
  · obtain ⟨M, hM⟩ := hemp
    obtain ⟨a, ha, hinf⟩ := (hFam.1 M hM).2 Set.univ Set.infinite_univ
    rw [Set.univ_inter] at hinf
    obtain ⟨M', hM', hshat⟩ := hFam.2 a hinf
    have heq : M' = M := congrArg Subtype.val (hsub.elim ⟨M', hM'⟩ ⟨M, hM⟩)
    rw [heq] at hshat
    exact ((not_shatters_iff (hFam.1 M hM) hinf).mpr ⟨a, ha, almostSub_refl a⟩) hshat
  · obtain ⟨M, hM, _⟩ := hFam.2 Set.univ Set.infinite_univ
    exact hemp ⟨M, hM⟩

private lemma restriction_lemma {Γ : Set (Set (Set ℕ))}
    (hΓ_mad : ∀ M ∈ Γ, IsMAD M) (hΓ_card : Cardinal.mk ↥Γ < hCard)
    {X : Set ℕ} (hX : X.Infinite) :
    ∃ Y : Set ℕ, Y.Infinite ∧ Y ⊆ X ∧ ∀ M ∈ Γ, ∃ a ∈ M, AlmostSub Y a := by
  let e : ℕ → ℕ := Nat.nth (· ∈ X)
  have he_inj : Function.Injective e := Nat.nth_injective hX
  have he_range : Set.range e = X := Nat.range_nth_of_infinite hX
  let restrict : Set (Set ℕ) → Set (Set ℕ) :=
    fun M => (fun a => e ⁻¹' a) '' { a ∈ M | (a ∩ X).Infinite }
  have hrestrict_mad : ∀ M ∈ Γ, IsMAD (restrict M) := by
    intro M hM
    have hMad := hΓ_mad M hM
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, ⟨_, haX⟩, rfl⟩
      intro hfin
      apply haX
      have hsub : a ∩ X ⊆ e '' (e ⁻¹' a) := by
        rintro n ⟨hna, hnX⟩
        rw [← he_range] at hnX
        obtain ⟨k, rfl⟩ := hnX
        exact ⟨k, hna, rfl⟩
      exact (hfin.image e).subset hsub
    · rintro _ ⟨a₁, ⟨ha₁, _⟩, rfl⟩ _ ⟨a₂, ⟨ha₂, _⟩, rfl⟩ hne
      have ha_ne : a₁ ≠ a₂ := fun h => hne (congrArg (e ⁻¹' ·) h)
      have hfin : (a₁ ∩ a₂).Finite := hMad.1.2 ha₁ ha₂ ha_ne
      rw [AlmostDisj, ← Set.preimage_inter]
      exact hfin.preimage he_inj.injOn
    · intro Z hZ
      have heZ : (e '' Z).Infinite := hZ.image he_inj.injOn
      obtain ⟨a, haM, hza⟩ := hMad.2 (e '' Z) heZ
      have haX : (a ∩ X).Infinite := by
        refine hza.mono ?_
        rintro n ⟨⟨k, _, rfl⟩, hna⟩
        exact ⟨hna, he_range ▸ ⟨k, rfl⟩⟩
      refine ⟨e ⁻¹' a, ⟨a, ⟨haM, haX⟩, rfl⟩, ?_⟩
      intro hfin
      apply hza
      have hsub : (e '' Z) ∩ a ⊆ e '' (Z ∩ e ⁻¹' a) := by
        rintro n ⟨⟨k, hkZ, rfl⟩, hna⟩
        exact ⟨k, ⟨hkZ, hna⟩, rfl⟩
      exact (hfin.image e).subset hsub
  let Γ' : Set (Set (Set ℕ)) := restrict '' Γ
  have hΓ'_card : Cardinal.mk ↥Γ' < hCard :=
    (Cardinal.mk_image_le).trans_lt hΓ_card
  have hns : ¬ IsShattering Γ' := not_shattering_of_lt_hCard hΓ'_card
  have hΓ'_mad : ∀ M' ∈ Γ', IsMAD M' := by
    rintro _ ⟨M, hM, rfl⟩; exact hrestrict_mad M hM
  have hexZ : ∃ Z : Set ℕ, Z.Infinite ∧ ∀ M' ∈ Γ', ¬ Shatters M' Z := by
    by_contra hall
    push Not at hall
    exact hns ⟨hΓ'_mad, hall⟩
  obtain ⟨Z, hZ_inf, hZ_ns⟩ := hexZ
  refine ⟨e '' Z, hZ_inf.image he_inj.injOn, ?_, ?_⟩
  · rintro _ ⟨k, _, rfl⟩; exact Nat.nth_mem_of_infinite hX k
  · intro M hM
    have hM' : restrict M ∈ Γ' := ⟨M, hM, rfl⟩
    obtain ⟨b, ⟨a, ⟨haM, _⟩, rfl⟩, hZb⟩ :=
      (not_shatters_iff (hrestrict_mad M hM) hZ_inf).mp (hZ_ns (restrict M) hM')
    refine ⟨a, haM, ?_⟩
    have hsub : (e '' Z) \ a ⊆ e '' (Z \ e ⁻¹' a) := by
      rintro _ ⟨⟨k, hkZ, rfl⟩, hna⟩
      exact ⟨k, ⟨hkZ, hna⟩, rfl⟩
    exact (hZb.image e).subset hsub

private lemma countable_union_not_shattering {Γ : ℕ → Set (Set (Set ℕ))}
    (hΓ_mad : ∀ n, ∀ M ∈ Γ n, IsMAD M)
    (hΓ_card : ∀ n, Cardinal.mk ↥(Γ n) < hCard) :
    ¬ IsShattering (⋃ n, Γ n) := by
  have hstep : ∀ n (X : { s : Set ℕ // s.Infinite }),
      ∃ Y : { s : Set ℕ // s.Infinite },
        Y.1 ⊆ X.1 ∧ ∀ M ∈ Γ n, ∃ a ∈ M, AlmostSub Y.1 a := by
    intro n X
    obtain ⟨Y, hY_inf, hYX, hY_ref⟩ := restriction_lemma (hΓ_mad n) (hΓ_card n) X.2
    exact ⟨⟨Y, hY_inf⟩, hYX, hY_ref⟩
  let X : ℕ → { s : Set ℕ // s.Infinite } :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun n prev => Classical.choose (hstep n prev))
  have hX_sub : ∀ n, (X (n + 1)).1 ⊆ (X n).1 :=
    fun n => (Classical.choose_spec (hstep n (X n))).1
  have hX_ref : ∀ n, ∀ M ∈ Γ n, ∃ a ∈ M, AlmostSub (X (n + 1)).1 a :=
    fun n => (Classical.choose_spec (hstep n (X n))).2
  have hX_anti : ∀ {m n}, m ≤ n → (X n).1 ⊆ (X m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hX_sub _).trans ih
  let y : ℕ → ℕ :=
    Nat.rec (Classical.choose (X 1).2.nonempty)
      (fun n prev => Classical.choose ((X (n + 2)).2.exists_gt prev))
  have hy_mem : ∀ n, y n ∈ (X (n + 1)).1 := by
    intro n
    cases n with
    | zero => exact Classical.choose_spec (X 1).2.nonempty
    | succ k => exact (Classical.choose_spec ((X (k + 2)).2.exists_gt (y k))).1
  have hy_strict : StrictMono y :=
    strictMono_nat_of_lt_succ fun n => (Classical.choose_spec ((X (n + 2)).2.exists_gt (y n))).2
  let Y : Set ℕ := Set.range y
  have hY_inf : Y.Infinite := Set.infinite_range_of_injective hy_strict.injective
  intro hshat
  obtain ⟨M, hM_mem, hM_shat⟩ := hshat.2 Y hY_inf
  obtain ⟨n, hMn⟩ := Set.mem_iUnion.mp hM_mem
  obtain ⟨a, haM, hXa⟩ := hX_ref n M hMn
  have hYX : AlmostSub Y (X (n + 1)).1 := by
    refine ((Set.finite_Iio n).image y).subset ?_
    rintro _ ⟨⟨m, rfl⟩, hnot⟩
    refine ⟨m, ?_, rfl⟩
    by_contra hge
    have hle : n + 1 ≤ m + 1 := Nat.add_le_add_right (Nat.le_of_not_lt hge) 1
    exact hnot (hX_anti hle (hy_mem m))
  have hYa : AlmostSub Y a := almostSub_trans hYX hXa
  exact ((not_shatters_iff (hΓ_mad n M hMn) hY_inf).mpr ⟨a, haM, hYa⟩) hM_shat

private lemma aleph0_lt_hCard : Cardinal.aleph0 < hCard := by
  obtain ⟨Fam, hFam, hcard⟩ := hCard_mem
  by_contra hle
  have hle' : Cardinal.mk ↥Fam ≤ Cardinal.aleph0 := hcard.symm ▸ not_lt.mp hle
  have hcount : Countable ↥Fam := Cardinal.mk_le_aleph0_iff.mp hle'
  have hne : Nonempty ↥Fam := by
    obtain ⟨M, hM, _⟩ := hFam.2 Set.univ Set.infinite_univ
    exact ⟨⟨M, hM⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat ↥Fam
  let Γ : ℕ → Set (Set (Set ℕ)) := fun n => {(g n).1}
  have hunion : (⋃ n, Γ n) = Fam := by
    ext M
    simp only [Set.mem_iUnion, Γ, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩; exact (g n).2
    · intro hM
      obtain ⟨n, hn⟩ := hg ⟨M, hM⟩
      exact ⟨n, congrArg Subtype.val hn.symm⟩
  have hnot := countable_union_not_shattering (Γ := Γ)
    (fun n M hM => by rw [Set.mem_singleton_iff.mp hM]; exact hFam.1 _ (g n).2)
    (fun n => by
      have : Cardinal.mk ↥(Γ n) = 1 := Cardinal.mk_singleton _
      rw [this]
      exact one_lt_hCard)
  rw [hunion] at hnot
  exact hnot hFam

private abbrev HIdx : Type := hCard.ord.ToType

private lemma mk_Iio_HIdx_lt (i : HIdx) : Cardinal.mk (Set.Iio i) < hCard := by
  have h := Cardinal.mk_Iio_lt i (by simp [HIdx])
  simpa [HIdx] using h

private lemma exists_gt_HIdx (i : HIdx) : ∃ j : HIdx, i < j := by
  by_contra hall
  push Not at hall
  have huniv : (Set.univ : Set HIdx) = insert i (Set.Iio i) := by
    ext j
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_Iio, true_iff]
    exact (hall j).eq_or_lt
  have h1 : hCard = Cardinal.mk (Set.univ : Set HIdx) := by
    rw [Cardinal.mk_univ]
    exact (Cardinal.mk_ord_toType hCard).symm
  have h2 : Cardinal.mk ↥(insert i (Set.Iio i)) ≤ Cardinal.mk (Set.Iio i) + 1 := by
    calc Cardinal.mk ↥(insert i (Set.Iio i))
        ≤ Cardinal.mk ({i} : Set HIdx) + Cardinal.mk (Set.Iio i) := by
          rw [Set.insert_eq]
          exact Cardinal.mk_union_le {i} (Set.Iio i)
      _ = 1 + Cardinal.mk (Set.Iio i) := by rw [Cardinal.mk_singleton]
      _ = Cardinal.mk (Set.Iio i) + 1 := add_comm _ _
  have h3 : Cardinal.mk (Set.Iio i) + 1 < hCard :=
    Cardinal.add_lt_of_lt aleph0_lt_hCard.le (mk_Iio_HIdx_lt i) one_lt_hCard
  have hlt : hCard < hCard :=
    calc hCard
        = Cardinal.mk (Set.univ : Set HIdx) := h1
      _ = Cardinal.mk ↥(insert i (Set.Iio i)) := by rw [huniv]
      _ ≤ Cardinal.mk (Set.Iio i) + 1 := h2
      _ < hCard := h3
  exact lt_irrefl _ hlt

private noncomputable def succH (i : HIdx) : HIdx :=
  WellFounded.min (wellFounded_lt (α := HIdx)) { j : HIdx | i < j } (exists_gt_HIdx i)

private lemma lt_succH (i : HIdx) : i < succH i :=
  WellFounded.min_mem (wellFounded_lt (α := HIdx)) { j : HIdx | i < j } (exists_gt_HIdx i)

private lemma succH_le_of_lt {i j : HIdx} (hij : i < j) : succH i ≤ j :=
  le_of_not_gt (WellFounded.not_lt_min (wellFounded_lt (α := HIdx)) { k : HIdx | i < k } hij)

private lemma exists_upper_bound_nat_HIdx (f : ℕ → HIdx) : ∃ β : HIdx, ∀ n, f n ≤ β := by
  by_contra hall
  push Not at hall
  obtain ⟨Fam, hFam, hcard⟩ := hCard_mem
  have hmk : Cardinal.mk HIdx = Cardinal.mk ↥Fam := by
    rw [Cardinal.mk_ord_toType, hcard]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  let Γ : ℕ → Set (Set (Set ℕ)) := fun n => (fun i : HIdx => (e i).1) '' Set.Iio (f n)
  have hunion : (⋃ n, Γ n) = Fam := by
    ext M
    simp only [Set.mem_iUnion, Γ, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨n, i, _, rfl⟩; exact (e i).2
    · intro hM
      let i := e.symm ⟨M, hM⟩
      obtain ⟨n, hn⟩ := hall i
      exact ⟨n, i, hn, by simp [i]⟩
  have hnot := countable_union_not_shattering (Γ := Γ)
    (fun n M hM => by
      rcases hM with ⟨i, _, rfl⟩
      exact hFam.1 _ (e i).2)
    (fun n => (Cardinal.mk_image_le).trans_lt (mk_Iio_HIdx_lt (f n)))
  rw [hunion] at hnot
  exact hnot hFam

private lemma exists_mad_refining_family {Γ : Set (Set (Set ℕ))}
    (hΓ_mad : ∀ M ∈ Γ, IsMAD M) (hΓ_card : Cardinal.mk ↥Γ < hCard) :
    ∃ M : Set (Set ℕ), IsMAD M ∧ ∀ G ∈ Γ, Refines M G := by
  let D : Set (Set ℕ) := { y | y.Infinite ∧ ∀ G ∈ Γ, ∃ a ∈ G, AlmostSub y a }
  have hD_dense : ∀ z : Set ℕ, z.Infinite → z ⊆ Set.univ → ∃ y ∈ D, y ⊆ z := by
    intro z hz _
    obtain ⟨y, hy_inf, hyz, hy_ref⟩ := restriction_lemma hΓ_mad hΓ_card hz
    exact ⟨y, ⟨hy_inf, hy_ref⟩, hyz⟩
  obtain ⟨M, _, hMD, hMad, hMmax⟩ := zorn_ad_on
    (X := Set.univ) (D := D) (M₀ := ∅)
    (fun _ hy => hy.1) hD_dense (Set.empty_subset _)
    ⟨fun _ h => h.elim, Set.pairwise_empty _⟩
  exact ⟨M, ⟨hMad, fun z hz => hMmax z hz (Set.subset_univ _)⟩, fun G hG b hb => (hMD hb).2 G hG⟩

private lemma build_refining_tree (F : HIdx → Set (Set ℕ)) (hF : ∀ i, IsMAD (F i)) :
    ∃ A : HIdx → Set (Set ℕ),
      (∀ i, IsMAD (A i)) ∧
      (∀ i, Refines (A i) (F i)) ∧
      (∀ i j, i ≤ j → Refines (A j) (A i)) ∧
      (∀ i j, i < j → ∀ t ∈ A i, Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥{ s ∈ A j | AlmostSub s t }) := by
  let step : ∀ (i : HIdx), (∀ j, j < i → { M : Set (Set ℕ) // IsMAD M }) →
      { M : Set (Set ℕ) // IsMAD M } := fun i prev =>
    let Γ : Set (Set (Set ℕ)) :=
      insert (F i) (Set.range (fun j : Set.Iio i => (prev j.1 (Set.mem_Iio.mp j.2)).1))
    have hΓ_mad : ∀ G ∈ Γ, IsMAD G := by
      rintro G (rfl | ⟨j, rfl⟩)
      · exact hF i
      · exact (prev j.1 (Set.mem_Iio.mp j.2)).2
    have hΓ_card : Cardinal.mk ↥Γ < hCard := by
      have h1 : Cardinal.mk ↥Γ ≤ Cardinal.mk (Set.Iio i) + 1 := by
        calc Cardinal.mk ↥Γ
            ≤ Cardinal.mk ({F i} : Set (Set (Set ℕ))) +
                Cardinal.mk ↥(Set.range (fun j : Set.Iio i => (prev j.1 (Set.mem_Iio.mp j.2)).1)) := by
              dsimp only [Γ]
              rw [Set.insert_eq]
              exact Cardinal.mk_union_le _ _
          _ ≤ 1 + Cardinal.mk (Set.Iio i) := by
              rw [Cardinal.mk_singleton]
              exact add_le_add le_rfl Cardinal.mk_range_le
          _ = Cardinal.mk (Set.Iio i) + 1 := add_comm _ _
      exact h1.trans_lt (Cardinal.add_lt_of_lt aleph0_lt_hCard.le (mk_Iio_HIdx_lt i) one_lt_hCard)
    let M₀ := Classical.choose (exists_mad_refining_family hΓ_mad hΓ_card)
    have hM₀_mad : IsMAD M₀ := (Classical.choose_spec (exists_mad_refining_family hΓ_mad hΓ_card)).1
    let M' := Classical.choose (exists_mad_splitting hM₀_mad)
    have hM'_mad : IsMAD M' := (Classical.choose_spec (exists_mad_splitting hM₀_mad)).1
    ⟨M', hM'_mad⟩
  let A_sub : HIdx → { M : Set (Set ℕ) // IsMAD M } :=
    WellFounded.fix (wellFounded_lt (α := HIdx)) step
  let A : HIdx → Set (Set ℕ) := fun i => (A_sub i).1
  have hA_mad : ∀ i, IsMAD (A i) := fun i => (A_sub i).2
  have hstep_spec : ∀ i, ∃ M₀ : Set (Set ℕ),
      IsMAD M₀ ∧ Refines M₀ (F i) ∧ (∀ j, j < i → Refines M₀ (A j)) ∧
      Refines (A i) M₀ ∧
      (∀ c ∈ M₀, Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥{ s ∈ A i | AlmostSub s c }) := by
    intro i
    have heq : A_sub i = step i (fun j _ => A_sub j) :=
      WellFounded.fix_eq (wellFounded_lt (α := HIdx)) step i
    have hAeq : A i = (step i (fun j _ => A_sub j)).1 := congrArg Subtype.val heq
    dsimp only [step] at hAeq
    set Γ : Set (Set (Set ℕ)) := insert (F i) (Set.range (fun j : Set.Iio i => (A_sub j.1).1))
    have hΓ_mad : ∀ G ∈ Γ, IsMAD G := by
      rintro G (rfl | ⟨j, rfl⟩)
      · exact hF i
      · exact (A_sub j.1).2
    have hΓ_card : Cardinal.mk ↥Γ < hCard := by
      have h1 : Cardinal.mk ↥Γ ≤ Cardinal.mk (Set.Iio i) + 1 := by
        calc Cardinal.mk ↥Γ
            ≤ Cardinal.mk ({F i} : Set (Set (Set ℕ))) +
                Cardinal.mk ↥(Set.range (fun j : Set.Iio i => (A_sub j.1).1)) := by
              dsimp only [Γ]
              rw [Set.insert_eq]
              exact Cardinal.mk_union_le _ _
          _ ≤ 1 + Cardinal.mk (Set.Iio i) := by
              rw [Cardinal.mk_singleton]
              exact add_le_add le_rfl Cardinal.mk_range_le
          _ = Cardinal.mk (Set.Iio i) + 1 := add_comm _ _
      exact h1.trans_lt (Cardinal.add_lt_of_lt aleph0_lt_hCard.le (mk_Iio_HIdx_lt i) one_lt_hCard)
    have hspec₀ := Classical.choose_spec (exists_mad_refining_family hΓ_mad hΓ_card)
    have hspec₁ := Classical.choose_spec (exists_mad_splitting hspec₀.1)
    refine ⟨_, hspec₀.1, hspec₀.2 (F i) (Set.mem_insert _ _), ?_, ?_, ?_⟩
    · intro j hj
      exact hspec₀.2 (A j) (Set.mem_insert_of_mem _ ⟨⟨j, hj⟩, rfl⟩)
    · rw [hAeq]; exact hspec₁.2.1
    · intro c hc; rw [hAeq]; exact hspec₁.2.2 c hc
  refine ⟨A, hA_mad, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨M₀, _, hM₀F, _, hAM₀, _⟩ := hstep_spec i
    exact refines_trans hAM₀ hM₀F
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact refines_refl _
    · obtain ⟨M₀, _, _, hM₀A, hAM₀, _⟩ := hstep_spec j
      exact refines_trans hAM₀ (hM₀A i hlt)
  · intro i j hij t ht
    obtain ⟨M₀, hM₀_mad, _, hM₀A, _, hsplit⟩ := hstep_spec j
    obtain ⟨c, hcM₀, htc⟩ := hM₀_mad.2 t ((hA_mad i).1.1 t ht)
    have hct : AlmostSub c t :=
      almostSub_of_refines_inter (hA_mad i).1 (hM₀A i hij) hcM₀ ht (by rwa [Set.inter_comm])
    have hsub : { s ∈ A j | AlmostSub s c } ⊆ { s ∈ A j | AlmostSub s t } :=
      fun s hs => ⟨hs.1, almostSub_trans hs.2 hct⟩
    exact (hsplit c hcM₀).trans (Cardinal.mk_le_mk_of_subset hsub)

private lemma exists_continuum_traces {A : HIdx → Set (Set ℕ)}
    (hA_mad : ∀ i, IsMAD (A i))
    (hA_ref : ∀ i j, i ≤ j → Refines (A j) (A i))
    (hA_shat : ∀ z : Set ℕ, z.Infinite → ∃ i : HIdx, Shatters (A i) z)
    {X : Set ℕ} (hX : X.Infinite) :
    ∃ α : HIdx, Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥{ a ∈ A α | (X ∩ a).Infinite } := by
  have hHne : Nonempty HIdx := by
    have hpos : (0 : Cardinal.{0}) < Cardinal.mk HIdx := by
      rw [Cardinal.mk_ord_toType]
      exact zero_lt_one.trans one_lt_hCard
    exact Cardinal.mk_ne_zero_iff.mp hpos.ne'
  let i₀ : HIdx := Classical.arbitrary HIdx
  have hbase : ∃ a ∈ A i₀, (X ∩ a).Infinite := (hA_mad i₀).2 X hX
  let State (n : ℕ) :=
    { p : HIdx × ((Fin n → Bool) → Set ℕ) //
      (∀ s, p.2 s ∈ A p.1) ∧
      (∀ s, (X ∩ p.2 s).Infinite) ∧
      Function.Injective p.2 }
  let init : State 0 :=
    ⟨(i₀, fun _ => Classical.choose hbase),
      fun _ => (Classical.choose_spec hbase).1,
      fun _ => (Classical.choose_spec hbase).2,
      fun s t _ => Subsingleton.elim s t⟩
  have hstep : ∀ n (st : State n), ∃ st' : State (n + 1),
      st.1.1 < st'.1.1 ∧
      ∀ s : Fin (n + 1) → Bool, AlmostSub (st'.1.2 s) (st.1.2 (fun k : Fin n => s k.castSucc)) := by
    intro n st
    let lev := st.1.1
    let node := st.1.2
    have hsh : ∀ s : Fin n → Bool,
        ∃ γ : HIdx, ∃ a₀ ∈ A γ, ∃ a₁ ∈ A γ, a₀ ≠ a₁ ∧
          ((X ∩ node s) ∩ a₀).Infinite ∧ ((X ∩ node s) ∩ a₁).Infinite := by
      intro s
      obtain ⟨γ, a₀, ha₀, a₁, ha₁, hne, h₀, h₁⟩ := hA_shat (X ∩ node s) (st.2.2.1 s)
      exact ⟨γ, a₀, ha₀, a₁, ha₁, hne, h₀, h₁⟩
    choose γ a₀ ha₀ a₁ ha₁ hne_a hinf₀ hinf₁ using hsh
    let lev' : HIdx := Finset.univ.fold max (succH lev) γ
    have hfold_le : ∀ T : Finset (Fin n → Bool), succH lev ≤ T.fold max (succH lev) γ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert x t hxt ih =>
        rw [Finset.fold_insert hxt]
        exact le_max_of_le_right ih
    have hlev_lt : lev < lev' := (lt_succH lev).trans_le (hfold_le Finset.univ)
    have hfold_mem : ∀ (T : Finset (Fin n → Bool)) (s : Fin n → Bool),
        s ∈ T → γ s ≤ T.fold max (succH lev) γ := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro s hs; exact (Finset.notMem_empty s hs).elim
      | @insert x t hxt ih =>
        intro s hs
        rw [Finset.fold_insert hxt]
        rcases Finset.mem_insert.mp hs with rfl | hst
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih s hst)
    have hγ_le : ∀ s, γ s ≤ lev' := fun s => hfold_mem Finset.univ s (Finset.mem_univ s)
    let pickB : (Fin n → Bool) → Bool → Set ℕ := fun s b => if b then a₁ s else a₀ s
    have hpickB_mem : ∀ s b, pickB s b ∈ A (γ s) := by
      intro s b; cases b <;> simp [pickB, ha₀, ha₁]
    have hpickB_inf : ∀ s b, ((X ∩ node s) ∩ pickB s b).Infinite := by
      intro s b; cases b <;> simp [pickB, hinf₀, hinf₁]
    have hchild : ∀ u : Fin (n + 1) → Bool,
        ∃ c ∈ A lev', (((X ∩ node (fun k : Fin n => u k.castSucc)) ∩
          pickB (fun k : Fin n => u k.castSucc) (u (Fin.last n))) ∩ c).Infinite := by
      intro u
      exact (hA_mad lev').2 _ (hpickB_inf _ _)
    choose node' hnode'_mem hnode'_inf using hchild
    have hnode'_X : ∀ u, (X ∩ node' u).Infinite := fun u =>
      (hnode'_inf u).mono fun k hk => ⟨hk.1.1.1, hk.2⟩
    have hnode'_sub : ∀ u, AlmostSub (node' u) (node (fun k : Fin n => u k.castSucc)) := by
      intro u
      have hinter : (node' u ∩ node (fun k : Fin n => u k.castSucc)).Infinite :=
        (hnode'_inf u).mono fun k hk => ⟨hk.2, hk.1.1.2⟩
      exact almostSub_of_refines_inter (hA_mad lev).1 (hA_ref lev lev' hlev_lt.le)
        (hnode'_mem u) (st.2.1 _) hinter
    have hnode'_subB : ∀ u,
        AlmostSub (node' u) (pickB (fun k : Fin n => u k.castSucc) (u (Fin.last n))) := by
      intro u
      let s_eq := fun k : Fin n => u k.castSucc
      have hinter : (node' u ∩ pickB s_eq (u (Fin.last n))).Infinite :=
        (hnode'_inf u).mono fun k hk => ⟨hk.2, hk.1.2⟩
      exact almostSub_of_refines_inter (hA_mad (γ s_eq)).1 (hA_ref (γ s_eq) lev' (hγ_le s_eq))
        (hnode'_mem u) (hpickB_mem s_eq (u (Fin.last n))) hinter
    have hnode'_inj : Function.Injective node' := by
      intro u v heq
      let su : Fin n → Bool := fun k => u k.castSucc
      let sv : Fin n → Bool := fun k => v k.castSucc
      have hsu : su = sv := by
        apply st.2.2.2
        have h1 := hnode'_sub u
        have h2 := hnode'_sub v
        rw [heq] at h1
        exact unique_of_isAD_almostSub (hA_mad lev).1 (st.2.1 su) (st.2.1 sv)
          ((hA_mad lev').1.1 _ (hnode'_mem v)) h1 h2
      have hlast : u (Fin.last n) = v (Fin.last n) := by
        have h1 := hnode'_subB u
        have h2 := hnode'_subB v
        rw [heq] at h1
        have h1' : AlmostSub (node' v) (pickB sv (u (Fin.last n))) := by
          simpa [su, sv, hsu] using h1
        have hBeq : pickB sv (u (Fin.last n)) = pickB sv (v (Fin.last n)) :=
          unique_of_isAD_almostSub (hA_mad (γ sv)).1
            (hpickB_mem sv (u (Fin.last n))) (hpickB_mem sv (v (Fin.last n)))
            ((hA_mad lev').1.1 _ (hnode'_mem v)) h1' h2
        cases hu : u (Fin.last n) <;> cases hv : v (Fin.last n)
        · rfl
        · exfalso; simp [pickB, hu, hv] at hBeq; exact hne_a sv hBeq
        · exfalso; simp [pickB, hu, hv] at hBeq; exact hne_a sv hBeq.symm
        · rfl
      ext k
      refine Fin.lastCases hlast (fun j => ?_) k
      exact congrFun hsu j
    exact ⟨⟨(lev', node'), hnode'_mem, hnode'_X, hnode'_inj⟩, hlev_lt, hnode'_sub⟩
  let seq : ∀ n, State n := Nat.rec init (fun n prev => Classical.choose (hstep n prev))
  have hseq_lt : ∀ n, (seq n).1.1 < (seq (n + 1)).1.1 :=
    fun n => (Classical.choose_spec (hstep n (seq n))).1
  have hseq_sub : ∀ n (s : Fin (n + 1) → Bool),
      AlmostSub ((seq (n + 1)).1.2 s) ((seq n).1.2 (fun k : Fin n => s k.castSucc)) :=
    fun n => (Classical.choose_spec (hstep n (seq n))).2
  obtain ⟨β, hβ⟩ := exists_upper_bound_nat_HIdx (fun n => (seq n).1.1)
  let α := succH β
  have hlev_lt_α : ∀ n, (seq n).1.1 < α := fun n => (hβ n).trans_lt (lt_succH β)
  have hbranch : ∀ S : Set ℕ, ∃ a ∈ A α, (X ∩ a).Infinite ∧
      ∀ n, AlmostSub a ((seq n).1.2 (fun k : Fin n => if k.1 ∈ S then true else false)) := by
    intro S
    let pref : ∀ n, Fin n → Bool := fun n k => if k.1 ∈ S then true else false
    let B : ℕ → Set ℕ := fun n => X ∩ (seq n).1.2 (pref n)
    have hB_inf : ∀ n, (B n).Infinite := fun n => (seq n).2.2.1 (pref n)
    have hB_step : ∀ n, AlmostSub (B (n + 1)) (B n) := by
      intro n
      refine (hseq_sub n (pref (n + 1))).subset ?_
      rintro k ⟨⟨hkX, hk1⟩, hnot⟩
      refine ⟨hk1, fun hk0 => hnot ⟨hkX, hk0⟩⟩
    let C : ℕ → Set ℕ := fun n => ⋂ i ≤ n, B i
    have hC_sub_B : ∀ n, AlmostSub (B n) (C n) := by
      intro n
      induction n with
      | zero =>
        refine almostSub_of_subset ?_
        intro k hk
        simp only [C, Set.mem_iInter]
        intro i hi
        have : i = 0 := Nat.le_zero.mp hi
        rwa [this]
      | succ m ih =>
        have hCm : C (m + 1) = C m ∩ B (m + 1) := by
          ext k
          simp only [C, Set.mem_iInter, Set.mem_inter_iff]
          constructor
          · intro h
            exact ⟨fun i hi => h i (Nat.le_succ_of_le hi), h (m + 1) le_rfl⟩
          · rintro ⟨h1, h2⟩ i hi
            rcases Nat.of_le_succ hi with hle | rfl
            · exact h1 i hle
            · exact h2
        rw [hCm]
        have h1 : AlmostSub (B (m + 1)) (C m) := almostSub_trans (hB_step m) ih
        refine h1.subset ?_
        rintro k ⟨hk, hnot⟩
        exact ⟨hk, fun hkm => hnot ⟨hkm, hk⟩⟩
    have hC_inf : ∀ n, (C n).Infinite := by
      intro n hfin
      apply hB_inf n
      exact (hfin.union (hC_sub_B n)).subset fun k hk =>
        by by_cases h : k ∈ C n; exact Or.inl h; exact Or.inr ⟨hk, h⟩
    have hC_anti : ∀ {m n}, m ≤ n → C n ⊆ C m := by
      intro m n hmn k hk
      simp only [C, Set.mem_iInter] at hk ⊢
      exact fun i hi => hk i (hi.trans hmn)
    let y : ℕ → ℕ :=
      Nat.rec (Classical.choose (hC_inf 0).nonempty)
        (fun n prev => Classical.choose ((hC_inf (n + 1)).exists_gt prev))
    have hy_mem : ∀ n, y n ∈ C n := by
      intro n
      cases n with
      | zero => exact Classical.choose_spec (hC_inf 0).nonempty
      | succ k => exact (Classical.choose_spec ((hC_inf (k + 1)).exists_gt (y k))).1
    have hy_strict : StrictMono y :=
      strictMono_nat_of_lt_succ fun n => (Classical.choose_spec ((hC_inf (n + 1)).exists_gt (y n))).2
    let Y : Set ℕ := Set.range y
    have hY_inf : Y.Infinite := Set.infinite_range_of_injective hy_strict.injective
    have hY_X : Y ⊆ X := by
      rintro _ ⟨n, rfl⟩
      have h0 : y n ∈ B 0 := Set.mem_iInter₂.mp (hy_mem n) 0 (Nat.zero_le n)
      exact h0.1
    have hY_sub : ∀ n, AlmostSub Y ((seq n).1.2 (pref n)) := by
      intro n
      refine ((Set.finite_Iio n).image y).subset ?_
      rintro _ ⟨⟨m, rfl⟩, hnot⟩
      refine ⟨m, ?_, rfl⟩
      by_contra hge
      have hm : y m ∈ C n := hC_anti (Nat.le_of_not_lt hge) (hy_mem m)
      have hBn : y m ∈ B n := Set.mem_iInter₂.mp hm n le_rfl
      exact hnot hBn.2
    obtain ⟨a, haA, hYa⟩ := (hA_mad α).2 Y hY_inf
    refine ⟨a, haA, hYa.mono (Set.inter_subset_inter_left a hY_X), ?_⟩
    intro n
    have hinter : (a ∩ (seq n).1.2 (pref n)).Infinite :=
      infinite_inter_of_almostSub (by rwa [Set.inter_comm]) (hY_sub n)
    exact almostSub_of_refines_inter (hA_mad (seq n).1.1).1
      (hA_ref (seq n).1.1 α (hlev_lt_α n).le) haA ((seq n).2.1 (pref n)) hinter
  choose aS haS_mem haS_inf haS_sub using hbranch
  have haS_inj : Function.Injective aS := by
    intro S₁ S₂ heq
    by_contra hne
    have hex : ∃ k : ℕ, ¬ (k ∈ S₁ ↔ k ∈ S₂) := by
      by_contra hall
      push Not at hall
      exact hne (Set.ext hall)
    obtain ⟨k, hk⟩ := hex
    let n := k + 1
    let p₁ : Fin n → Bool := fun i => if i.1 ∈ S₁ then true else false
    let p₂ : Fin n → Bool := fun i => if i.1 ∈ S₂ then true else false
    have hp_ne : p₁ ≠ p₂ := by
      intro h
      have hval := congrFun h ⟨k, Nat.lt_succ_self k⟩
      dsimp only [p₁, p₂] at hval
      apply hk
      by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2] at hval ⊢
    have h1 := haS_sub S₁ n
    have h2 := haS_sub S₂ n
    rw [heq] at h1
    have hnode_eq : (seq n).1.2 p₁ = (seq n).1.2 p₂ :=
      unique_of_isAD_almostSub (hA_mad (seq n).1.1).1
        ((seq n).2.1 p₁) ((seq n).2.1 p₂) ((hA_mad α).1.1 _ (haS_mem S₂)) h1 h2
    exact hp_ne ((seq n).2.2.2 hnode_eq)
  refine ⟨α, Cardinal.mk_le_of_injective
    (f := fun S : Set ℕ => ⟨aS S, haS_mem S, haS_inf S⟩) ?_⟩
  intro S₁ S₂ h
  exact haS_inj (congrArg Subtype.val h)

private lemma exists_ad_reaping_of_lt_continuum {R₀ : Set (Set ℕ)}
    (hR₀ : IsReaping R₀) (hR₀_lt : Cardinal.mk ↥R₀ < Cardinal.mk (Set ℕ)) :
    ∃ family : Set (Set ℕ),
      IsReaping family ∧ family.Pairwise AlmostDisj ∧ Cardinal.mk ↥family ≤ Cardinal.mk ↥R₀ := by
  obtain ⟨Fam₀, hFam₀, hFam₀_card⟩ := hCard_mem
  have hmkFam : Cardinal.mk HIdx = Cardinal.mk ↥Fam₀ := by
    rw [Cardinal.mk_ord_toType, hFam₀_card]
  obtain ⟨eFam⟩ := Cardinal.eq.mp hmkFam
  let F₁ : HIdx → Set (Set ℕ) := fun i => (eFam i).1
  have hF₁_mad : ∀ i, IsMAD (F₁ i) := fun i => hFam₀.1 _ (eFam i).2
  obtain ⟨A₁, hA₁_mad, hA₁_F, hA₁_ref, _⟩ := build_refining_tree F₁ hF₁_mad
  have hA₁_shat : ∀ z : Set ℕ, z.Infinite → ∃ i : HIdx, Shatters (A₁ i) z := by
    intro z hz
    obtain ⟨M, hMFam, hMshat⟩ := hFam₀.2 z hz
    let i := eFam.symm ⟨M, hMFam⟩
    refine ⟨i, ?_⟩
    by_contra hns
    obtain ⟨a, ha, hza⟩ := (not_shatters_iff (hA₁_mad i) hz).mp hns
    obtain ⟨c, hc, hac⟩ := hA₁_F i a ha
    have hFM : F₁ i = M := by simp [F₁, i]
    rw [hFM] at hc
    exact ((not_shatters_iff (hFam₀.1 M hMFam) hz).mpr ⟨c, hc, almostSub_trans hza hac⟩) hMshat
  have htr : ∀ R : ↥R₀, ∃ α : HIdx,
      Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥{ a ∈ A₁ α | (R.1 ∩ a).Infinite } :=
    fun R => exists_continuum_traces hA₁_mad hA₁_ref hA₁_shat (hR₀.1 R.1 R.2)
  choose α₀ hα₀ using htr
  let rCard : Cardinal.{0} := Cardinal.mk ↥R₀
  let RIdx : Type := rCard.ord.ToType
  have hmkR : Cardinal.mk RIdx = Cardinal.mk ↥R₀ := Cardinal.mk_ord_toType rCard
  obtain ⟨eR⟩ := Cardinal.eq.mp hmkR
  let pickStep : ∀ (β : RIdx), (∀ γ, γ < β → Set ℕ) → Set ℕ := fun β prev =>
    let S := { a ∈ A₁ (α₀ (eR β)) | ((eR β).1 ∩ a).Infinite }
    let used := Set.range (fun γ : Set.Iio β => prev γ.1 (Set.mem_Iio.mp γ.2))
    have hne : (S \ used).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have h1 : Cardinal.mk ↥S ≤ Cardinal.mk ↥used := Cardinal.mk_le_mk_of_subset hemp
      have h2 : Cardinal.mk ↥used ≤ Cardinal.mk (Set.Iio β) := Cardinal.mk_range_le
      have h3 : Cardinal.mk (Set.Iio β) < rCard := by
        have h := Cardinal.mk_Iio_lt β (by simp [RIdx])
        simpa [RIdx] using h
      have h4 : Cardinal.mk (Set ℕ) < Cardinal.mk (Set ℕ) :=
        (hα₀ (eR β)).trans_lt (h1.trans_lt (h2.trans_lt (h3.trans hR₀_lt)))
      exact lt_irrefl _ h4
    Classical.choose hne
  let pick : RIdx → Set ℕ := WellFounded.fix (wellFounded_lt (α := RIdx)) pickStep
  have hpick_spec : ∀ β : RIdx,
      pick β ∈ A₁ (α₀ (eR β)) ∧ ((eR β).1 ∩ pick β).Infinite ∧
      ∀ γ : RIdx, γ < β → pick β ≠ pick γ := by
    intro β
    have heq : pick β = pickStep β (fun γ _ => pick γ) :=
      WellFounded.fix_eq (wellFounded_lt (α := RIdx)) pickStep β
    dsimp only [pickStep] at heq
    set S := { a ∈ A₁ (α₀ (eR β)) | ((eR β).1 ∩ a).Infinite }
    set used := Set.range (fun γ : Set.Iio β => pick γ.1)
    have hne : (S \ used).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have h1 : Cardinal.mk ↥S ≤ Cardinal.mk ↥used := Cardinal.mk_le_mk_of_subset hemp
      have h2 : Cardinal.mk ↥used ≤ Cardinal.mk (Set.Iio β) := Cardinal.mk_range_le
      have h3 : Cardinal.mk (Set.Iio β) < rCard := by
        have h := Cardinal.mk_Iio_lt β (by simp [RIdx])
        simpa [RIdx] using h
      exact lt_irrefl _ ((hα₀ (eR β)).trans_lt (h1.trans_lt (h2.trans_lt (h3.trans hR₀_lt))))
    have hmem : pick β ∈ S \ used := by
      rw [heq]
      exact Classical.choose_spec hne
    refine ⟨hmem.1.1, hmem.1.2, fun γ hγ hpeq => hmem.2 ⟨⟨γ, hγ⟩, hpeq.symm⟩⟩
  have hpick_inj : Function.Injective pick := by
    intro γ₁ γ₂ heq
    rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
    · exact ((hpick_spec γ₂).2.2 γ₁ hlt heq.symm).elim
    · rfl
    · exact ((hpick_spec γ₁).2.2 γ₂ hgt heq).elim
  let pieces : HIdx → Set ℕ → Set (Set ℕ) := fun α a =>
    if h : ∃ β : RIdx, α₀ (eR β) = α ∧ pick β = a then
      let R := (eR (Classical.choose h)).1
      if (a \ R).Infinite then {a ∩ R, a \ R} else {a ∩ R}
    else {a}
  let B : HIdx → Set (Set ℕ) := fun α => ⋃ a ∈ A₁ α, pieces α a
  have hpieces_sub : ∀ α a, ∀ b ∈ pieces α a, b ⊆ a := by
    intro α a b hb
    dsimp only [pieces] at hb
    split_ifs at hb with h1 h2
    · rcases hb with rfl | rfl
      · exact Set.inter_subset_left
      · exact Set.sdiff_subset
    · rw [Set.mem_singleton_iff.mp hb]
      exact Set.inter_subset_left
    · rw [Set.mem_singleton_iff.mp hb]
  have hB_mad : ∀ α, IsMAD (B α) := by
    intro α
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro b ⟨_, ⟨a, rfl⟩, ⟨_, ⟨haA, rfl⟩, hb⟩⟩
      dsimp only [pieces] at hb
      split_ifs at hb with h1 h2
      · rcases hb with rfl | rfl
        · rw [Set.inter_comm]
          have hinf := (hpick_spec (Classical.choose h1)).2.1
          rwa [(Classical.choose_spec h1).2] at hinf
        · exact h2
      · rw [Set.mem_singleton_iff.mp hb, Set.inter_comm]
        have hinf := (hpick_spec (Classical.choose h1)).2.1
        rwa [(Classical.choose_spec h1).2] at hinf
      · rw [Set.mem_singleton_iff.mp hb]
        exact (hA₁_mad α).1.1 a haA
    · rintro b₁ ⟨_, ⟨a₁, rfl⟩, ⟨_, ⟨ha₁, rfl⟩, hb₁⟩⟩
             b₂ ⟨_, ⟨a₂, rfl⟩, ⟨_, ⟨ha₂, rfl⟩, hb₂⟩⟩ hne
      by_cases ha : a₁ = a₂
      · subst ha
        dsimp only [pieces] at hb₁ hb₂
        split_ifs at hb₁ hb₂ with h1 h2
        · rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
          · exact (hne rfl).elim
          · have : (a₁ ∩ (eR (Classical.choose h1)).1) ∩ (a₁ \ (eR (Classical.choose h1)).1) = ∅ := by
              ext x; simp; tauto
            rw [AlmostDisj, this]; exact Set.finite_empty
          · have : (a₁ \ (eR (Classical.choose h1)).1) ∩ (a₁ ∩ (eR (Classical.choose h1)).1) = ∅ := by
              ext x; simp; tauto
            rw [AlmostDisj, this]; exact Set.finite_empty
          · exact (hne rfl).elim
        · rw [Set.mem_singleton_iff.mp hb₁, Set.mem_singleton_iff.mp hb₂] at hne
          exact (hne rfl).elim
        · rw [Set.mem_singleton_iff.mp hb₁, Set.mem_singleton_iff.mp hb₂] at hne
          exact (hne rfl).elim
      · exact ((hA₁_mad α).1.2 ha₁ ha₂ ha).subset
          (Set.inter_subset_inter (hpieces_sub α a₁ b₁ hb₁) (hpieces_sub α a₂ b₂ hb₂))
    · intro x hx
      obtain ⟨a, haA, hxa⟩ := (hA₁_mad α).2 x hx
      by_cases h1 : ∃ β : RIdx, α₀ (eR β) = α ∧ pick β = a
      · let R := (eR (Classical.choose h1)).1
        by_cases hxR : (x ∩ (a ∩ R)).Infinite
        · refine ⟨a ∩ R, Set.mem_biUnion haA ?_, hxR⟩
          dsimp only [pieces]
          rw [dif_pos h1]
          split_ifs
          · exact Set.mem_insert _ _
          · exact Set.mem_singleton _
        · have hxDiff : (x ∩ (a \ R)).Infinite := by
            intro hfin
            apply hxa
            refine ((Set.not_infinite.mp hxR).union hfin).subset ?_
            rintro n ⟨hnx, hna⟩
            by_cases hnR : n ∈ R
            · exact Or.inl ⟨hnx, hna, hnR⟩
            · exact Or.inr ⟨hnx, hna, hnR⟩
          have haDiff : (a \ R).Infinite := hxDiff.mono Set.inter_subset_right
          refine ⟨a \ R, Set.mem_biUnion haA ?_, hxDiff⟩
          dsimp only [pieces]
          rw [dif_pos h1, if_pos haDiff]
          exact Set.mem_insert_of_mem _ rfl
      · refine ⟨a, Set.mem_biUnion haA ?_, hxa⟩
        dsimp only [pieces]
        rw [dif_neg h1]
        exact Set.mem_singleton a
  have hB_contains : ∀ β : RIdx, pick β ∩ (eR β).1 ∈ B (α₀ (eR β)) := by
    intro β
    have hpA : pick β ∈ A₁ (α₀ (eR β)) := (hpick_spec β).1
    refine Set.mem_biUnion hpA ?_
    have h1 : ∃ γ : RIdx, α₀ (eR γ) = α₀ (eR β) ∧ pick γ = pick β := ⟨β, rfl, rfl⟩
    dsimp only [pieces]
    rw [dif_pos h1]
    have hch : Classical.choose h1 = β := hpick_inj (Classical.choose_spec h1).2
    rw [hch]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_singleton _
  obtain ⟨A₂, hA₂_mad, hA₂_B, hA₂_ref, hA₂_split⟩ := build_refining_tree B hB_mad
  have hnodeR : ∀ β : RIdx, ∃ t ∈ A₂ (α₀ (eR β)), AlmostSub t (eR β).1 := by
    intro β
    let b := pick β ∩ (eR β).1
    have hb_mem : b ∈ B (α₀ (eR β)) := hB_contains β
    have hb_inf : b.Infinite := by
      dsimp only [b]; rw [Set.inter_comm]; exact (hpick_spec β).2.1
    obtain ⟨t, htA, hbt⟩ := (hA₂_mad (α₀ (eR β))).2 b hb_inf
    have htb : AlmostSub t b :=
      almostSub_of_refines_inter (hB_mad (α₀ (eR β))).1 (hA₂_B (α₀ (eR β)))
        htA hb_mem (by rwa [Set.inter_comm])
    exact ⟨t, htA, almostSub_trans htb (almostSub_of_subset Set.inter_subset_right)⟩
  choose nodeR hnodeR_mem hnodeR_sub using hnodeR
  have hchildR : ∀ β : RIdx, ∃ s ∈ A₂ (succH (α₀ (eR β))),
      AlmostSub s (nodeR β) ∧ ∀ γ : RIdx, ¬ AlmostSub (nodeR γ) s := by
    intro β
    let α := α₀ (eR β)
    let α' := succH α
    let Ch : Set (Set ℕ) := { s ∈ A₂ α' | AlmostSub s (nodeR β) }
    let Bad : Set (Set ℕ) := { s ∈ Ch | ∃ γ : RIdx, AlmostSub (nodeR γ) s }
    have hCh_card : Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥Ch :=
      hA₂_split α α' (lt_succH α) (nodeR β) (hnodeR_mem β)
    have hBad_card : Cardinal.mk ↥Bad ≤ Cardinal.mk RIdx := by
      refine Cardinal.mk_le_of_injective
        (f := fun s : ↥Bad => Classical.choose s.2.2) ?_
      intro s₁ s₂ heq
      dsimp only at heq
      let γ := Classical.choose s₁.2.2
      have h1 : AlmostSub (nodeR γ) s₁.1 := Classical.choose_spec s₁.2.2
      have h2 : AlmostSub (nodeR γ) s₂.1 := by
        have h2' := Classical.choose_spec s₂.2.2
        rwa [← heq] at h2'
      have hγ_inf : (nodeR γ).Infinite := (hA₂_mad (α₀ (eR γ))).1.1 _ (hnodeR_mem γ)
      exact Subtype.ext (unique_of_isAD_almostSub (hA₂_mad α').1
        s₁.2.1.1 s₂.2.1.1 hγ_inf h1 h2)
    have hne : (Ch \ Bad).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥Bad :=
        hCh_card.trans (Cardinal.mk_le_mk_of_subset hemp)
      have h2 : Cardinal.mk (Set ℕ) < Cardinal.mk (Set ℕ) :=
        h1.trans_lt (hBad_card.trans_lt (hmkR.symm ▸ hR₀_lt))
      exact lt_irrefl _ h2
    obtain ⟨s, hsCh, hsNotBad⟩ := hne
    refine ⟨s, hsCh.1, hsCh.2, fun γ hsub => hsNotBad ⟨hsCh, γ, hsub⟩⟩
  choose childR hchildR_mem hchildR_sub hchildR_good using hchildR
  refine ⟨Set.range childR, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact (hA₂_mad (succH (α₀ (eR β)))).1.1 _ (hchildR_mem β)
  · intro d
    obtain ⟨R, hR, hRd⟩ := hR₀.2 d
    let β := eR.symm ⟨R, hR⟩
    have hβR : (eR β).1 = R := by simp [β]
    have hcR : AlmostSub (childR β) R := by
      rw [← hβR]
      exact almostSub_trans (hchildR_sub β) (hnodeR_sub β)
    refine ⟨childR β, ⟨β, rfl⟩, ?_⟩
    rcases hRd with hfin | hfin
    · left
      exact almostSub_trans hcR hfin
    · right
      refine (hcR.union hfin).subset ?_
      rintro n ⟨hnc, hnd⟩
      by_cases hnR : n ∈ R
      · exact Or.inr ⟨hnR, hnd⟩
      · exact Or.inl ⟨hnc, hnR⟩
  · rintro _ ⟨β₁, rfl⟩ _ ⟨β₂, rfl⟩ hne
    by_contra hinf
    have hinter : (childR β₁ ∩ childR β₂).Infinite := hinf
    rcases lt_trichotomy (α₀ (eR β₁)) (α₀ (eR β₂)) with hlt | heq | hgt
    · have hle : succH (α₀ (eR β₁)) ≤ α₀ (eR β₂) := succH_le_of_lt hlt
      obtain ⟨u, huA, hnode_u⟩ :=
        hA₂_ref (succH (α₀ (eR β₁))) (α₀ (eR β₂)) hle (nodeR β₂) (hnodeR_mem β₂)
      have hc2_u : AlmostSub (childR β₂) u := almostSub_trans (hchildR_sub β₂) hnode_u
      have heq_u : childR β₁ = u :=
        unique_of_isAD_inter_almostSub (hA₂_mad (succH (α₀ (eR β₁)))).1
          (hchildR_mem β₁) huA (by rwa [Set.inter_comm]) hc2_u
      rw [← heq_u] at hnode_u
      exact hchildR_good β₁ β₂ hnode_u
    · have hmem₂ : childR β₂ ∈ A₂ (succH (α₀ (eR β₁))) := by
        rw [heq]; exact hchildR_mem β₂
      exact hinf ((hA₂_mad (succH (α₀ (eR β₁)))).1.2 (hchildR_mem β₁) hmem₂ hne)
    · have hle : succH (α₀ (eR β₂)) ≤ α₀ (eR β₁) := succH_le_of_lt hgt
      obtain ⟨u, huA, hnode_u⟩ :=
        hA₂_ref (succH (α₀ (eR β₂))) (α₀ (eR β₁)) hle (nodeR β₁) (hnodeR_mem β₁)
      have hc1_u : AlmostSub (childR β₁) u := almostSub_trans (hchildR_sub β₁) hnode_u
      have heq_u : childR β₂ = u :=
        unique_of_isAD_inter_almostSub (hA₂_mad (succH (α₀ (eR β₂)))).1
          (hchildR_mem β₂) huA hinter hc1_u
      rw [← heq_u] at hnode_u
      exact hchildR_good β₂ β₁ hnode_u
  · calc Cardinal.mk ↥(Set.range childR)
        ≤ Cardinal.mk RIdx := Cardinal.mk_range_le
      _ = Cardinal.mk ↥R₀ := hmkR

end OMA.P_mo_275827

theorem OMA.solution : type_of% @OMA.S_mo_275827.main := by
  let S : Set Cardinal.{0} :=
    { c : Cardinal.{0} | ∃ R : Set (Set ℕ), IsReaping R ∧ Cardinal.mk ↥R = c }
  have hSne : S.Nonempty := by
    obtain ⟨fam, hfam, _⟩ := OMA.P_mo_275827.exists_ad_reaping_continuum
    exact ⟨Cardinal.mk ↥fam, fam, hfam, rfl⟩
  obtain ⟨R₀, hR₀, hR₀_card⟩ := csInf_mem hSne
  have hmin : ∀ other : Set (Set ℕ), IsReaping other → Cardinal.mk ↥R₀ ≤ Cardinal.mk ↥other := by
    intro other hother
    rw [hR₀_card]
    exact csInf_le (OrderBot.bddBelow S) ⟨other, hother, rfl⟩
  by_cases hlt : Cardinal.mk ↥R₀ < Cardinal.mk (Set ℕ)
  · obtain ⟨family, hreap, had, hcard⟩ :=
      OMA.P_mo_275827.exists_ad_reaping_of_lt_continuum hR₀ hlt
    exact ⟨family, hreap, had, fun other hother => hcard.trans (hmin other hother)⟩
  · obtain ⟨family, hreap, had⟩ := OMA.P_mo_275827.exists_ad_reaping_continuum
    have hge : Cardinal.mk (Set ℕ) ≤ Cardinal.mk ↥R₀ := not_lt.mp hlt
    refine ⟨family, hreap, had, fun other hother => ?_⟩
    exact (Cardinal.mk_set_le family).trans (hge.trans (hmin other hother))
