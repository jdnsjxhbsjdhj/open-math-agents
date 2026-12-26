import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1_H2_R1
open Filter Real

/-- Elementary partition count, by labelling each block with its least point. -/
def H1 : Prop :=
  ∀ n : ℕ,
  let blocks := fun (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) =>
    {y | ∃ g ∈ G, g x = y}
  ∀ S : Finset (Subgroup (Equiv.Perm (Fin n))),
    Set.InjOn blocks (S : Set _) → S.card ≤ n ^ n

/-- Count lists of transitive constituents on a fixed partition.
This only requires counting transitive groups, since orbit sizes sum to n. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
  let blocks := fun (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) =>
    {y | ∃ g ∈ G, g x = y}
  let profile := fun (G : Subgroup (Equiv.Perm (Fin n))) =>
    (blocks G, fun x : Fin n => {f : Fin n → Fin n |
      ∃ g ∈ G, ∀ y ∈ blocks G x, f y = g y})
  ∀ S : Finset (Subgroup (Equiv.Perm (Fin n))),
      (∀ G ∈ S, ∀ K ∈ S, blocks G = blocks K) →
      Set.InjOn profile (S : Set _) →
      (S.card : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)^2)

/-- Uniform count of subdirect products with prescribed orbit projections. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
  let blocks := fun (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) =>
    {y | ∃ g ∈ G, g x = y}
  let profile := fun (G : Subgroup (Equiv.Perm (Fin n))) =>
    (blocks G, fun x : Fin n => {f : Fin n → Fin n |
      ∃ g ∈ G, ∀ y ∈ blocks G x, f y = g y})
  ∀ S : Finset (Subgroup (Equiv.Perm (Fin n))),
      (∀ G ∈ S, ∀ K ∈ S, profile G = profile K) →
      (S.card : ℝ) ≤ (2 : ℝ) ^ ((1/16 + δ) * (n : ℝ)^2)

open scoped Classical in
lemma count_fibers {α β : Type} (S : Finset α) (f : α → β) (a b : ℝ)
    (hb : 0 ≤ b)
    (ha : ∀ T ⊆ S, Set.InjOn f (T : Set α) → (T.card : ℝ) ≤ a)
    (hf : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, f x = f y) → (T.card : ℝ) ≤ b) :
    (S.card : ℝ) ≤ a * b := by
  obtain ⟨T, hTS, hinj, him⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := f) (S : Set α) (S.image f) (by rw [Finset.coe_image]; exact Set.surjOn_image _ _)
  have ht := ha T hTS hinj
  have he : S = T.biUnion (fun x => S.filter fun y => f y = f x) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hy
      have hm : f y ∈ T.image f := by rw [him]; exact Finset.mem_image_of_mem f hy
      obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hm
      exact ⟨x,hx,hy,hxy.symm⟩
    · rintro ⟨x,_,hy,_⟩
      exact hy
  calc
    (S.card : ℝ) ≤ ∑ x ∈ T, ((S.filter fun y => f y = f x).card : ℝ) := by
      conv => lhs; rw [he]
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ T, b := by
      refine Finset.sum_le_sum fun x _ => hf _ (Finset.filter_subset _ _) ?_
      intro y hy z hz
      exact (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hz).2.symm
    _ ≤ a * b := by simpa using mul_le_mul_of_nonneg_right ht hb

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1.H2 := by
  classical
  intro part transitive subdirect ε hε
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have little := isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [transitive (ε/3) (by positivity), subdirect (ε/3) (by positivity),
    little.bound (show 0 < ε/3 * log 2 by positivity), eventually_gt_atTop (0:ℕ)]
    with n ht hs hl hn
  let blocks := fun (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) =>
    {y | ∃ g ∈ G, g x = y}
  let profile := fun (G : Subgroup (Equiv.Perm (Fin n))) =>
    (blocks G, fun x : Fin n => {f : Fin n → Fin n |
      ∃ g ∈ G, ∀ y ∈ blocks G x, f y = g y})
  let S : Finset (Subgroup (Equiv.Perm (Fin n))) := Finset.univ
  refine ⟨S, fun G => ⟨G, Finset.mem_univ _, 1, by ext x; simp [Subgroup.mem_map, MulAut.conj_apply]⟩, ?_⟩
  have hp : (n : ℝ)^n ≤ (2 : ℝ) ^ (ε/3 * (n : ℝ)^2) := by
    change ‖log (n:ℝ)‖ ≤ ε/3 * log 2 * ‖(n:ℝ)‖ at hl
    rw [Real.norm_natCast] at hl
    have lh := (le_abs_self (log n)).trans hl
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_rpow (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left lh (Nat.cast_nonneg (α := ℝ) n)]
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨⊥, Finset.mem_univ _⟩
  apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr hpos)).mpr
  rw [show (1/16 + ε) * (n:ℝ)^2 = ε/3 * n^2 + (ε/3 * n^2 +
    (1/16 + ε/3) * n^2) by ring, rpow_add (by norm_num : (0:ℝ)<2),
    rpow_add (by norm_num : (0:ℝ)<2)]
  refine count_fibers S blocks _ _ (by positivity) ?_ ?_
  · intro T _ hi
    exact le_trans (by exact_mod_cast part n T hi) hp
  · intro T _ hT
    refine count_fibers T profile _ _ (by positivity) ?_ (fun U _ => hs U)
    exact fun U hu => ht U (fun G hg K hk => hT G (hu hg) K (hu hk))

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R1_H2_R1
