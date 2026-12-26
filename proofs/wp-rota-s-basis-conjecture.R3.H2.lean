-- Credit: @longvvy
import OMAReductions.R_wp_rota_s_basis_conjecture_R3


/-!
# Part 1: Matroid Rank/Closure Helpers, Auxiliary Operations, and Disjoint Gluing
-/

namespace RotaR3H2Proof

open Set

/- ### Basic Finite Rank, Closure, and Matrix Injectivity Helpers -/

lemma finset_image_encard_of_injOn {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (hinj : Set.InjOn f (S : Set α)) :
    ((S.image f : Finset β) : Set β).encard = (S.card : ℕ∞) := by
  rw [Finset.coe_image, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]

lemma eRk_le_coe_rank {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n) (T : Set ℕ) :
    M.eRk T ≤ (n : ℕ∞) := by
  rw [← M.eRk_inter_ground, ← hrank, ← M.eRk_ground]
  exact M.eRk_mono Set.inter_subset_right

lemma coe_eRk_toNat {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n) (T : Set ℕ) :
    ((M.eRk T).toNat : ℕ∞) = M.eRk T := by
  have hle := eRk_le_coe_rank hrank T
  have hne : M.eRk T ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    exact ENat.natCast_ne_top n (top_le_iff.mp hle)
  exact ENat.natCast_toNat hne

lemma eRk_toNat_mono {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {T₁ T₂ : Set ℕ} (hsub : T₁ ⊆ T₂) :
    (M.eRk T₁).toNat ≤ (M.eRk T₂).toNat := by
  have h : ((M.eRk T₁).toNat : ℕ∞) ≤ ((M.eRk T₂).toNat : ℕ∞) := by
    rw [coe_eRk_toNat hrank T₁, coe_eRk_toNat hrank T₂]
    exact M.eRk_mono hsub
  exact_mod_cast h

lemma eRk_toNat_closure {M : Matroid ℕ} (T : Set ℕ) :
    (M.eRk (M.closure T)).toNat = (M.eRk T).toNat := by
  rw [M.eRk_closure_eq]

lemma eRk_toNat_union_le {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n) (T₁ T₂ : Set ℕ) :
    (M.eRk (T₁ ∪ T₂)).toNat ≤ (M.eRk T₁).toNat + (M.eRk T₂).toNat := by
  have h : ((M.eRk (T₁ ∪ T₂)).toNat : ℕ∞) ≤
      (((M.eRk T₁).toNat + (M.eRk T₂).toNat : ℕ) : ℕ∞) := by
    push_cast
    rw [coe_eRk_toNat hrank (T₁ ∪ T₂), coe_eRk_toNat hrank T₁, coe_eRk_toNat hrank T₂]
    exact M.eRk_union_le_eRk_add_eRk T₁ T₂
  exact_mod_cast h

lemma eRk_toNat_le_card_finset {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n) (W : Finset ℕ) :
    (M.eRk (W : Set ℕ)).toNat ≤ W.card := by
  have h : ((M.eRk (W : Set ℕ)).toNat : ℕ∞) ≤ (W.card : ℕ∞) := by
    rw [coe_eRk_toNat hrank (W : Set ℕ), ← Set.encard_coe_eq_coe_finsetCard]
    exact M.eRk_le_encard (W : Set ℕ)
  exact_mod_cast h

lemma union_bases_finite {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) :
    (⋃ i, B i).Finite :=
  Set.finite_iUnion fun i =>
    Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hrank)

lemma row_col_global_injective {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i) :
    (∀ i, Function.Injective (A i)) ∧
      (∀ z, Function.Injective (fun i => A i z)) ∧
      Function.Injective (fun p : Fin n × Fin n => A p.1 p.2) := by
  have hrow_inj : ∀ i : Fin n, Function.Injective (A i) := by
    intro i
    classical
    have henc : (B i).encard = (n : ℕ∞) := (hB i).encard_eq_eRank.trans hrank
    have himg : ((Finset.univ.image (A i) : Finset ℕ) : Set ℕ) = B i := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hA i]
    have hcard_eq : (Finset.univ.image (A i)).card = (Finset.univ : Finset (Fin n)).card := by
      have h1 : ((Finset.univ.image (A i)).card : ℕ∞) = (n : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, himg, henc]
      have h2 : (Finset.univ.image (A i)).card = n := by exact_mod_cast h1
      rw [h2, Finset.card_fin]
    have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
    intro x y hxy
    exact hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hglob_inj : Function.Injective (fun p : Fin n × Fin n => A p.1 p.2) := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hEq
    dsimp at hEq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hm1 : A i₁ x₁ ∈ B i₁ := by rw [← hA i₁]; exact Set.mem_range_self x₁
      have hm2 : A i₁ x₁ ∈ B i₂ := by rw [hEq, ← hA i₂]; exact Set.mem_range_self x₂
      exact Set.disjoint_left.mp (hD hne) hm1 hm2
    subst hi
    exact Prod.ext rfl (hrow_inj i₁ hEq)
  have hcol_inj : ∀ z : Fin n, Function.Injective (fun i => A i z) := by
    intro z i₁ i₂ hEq
    exact congrArg Prod.fst (hglob_inj (show A (i₁, z).1 (i₁, z).2 = A (i₂, z).1 (i₂, z).2 from hEq))
  exact ⟨hrow_inj, hcol_inj, hglob_inj⟩

lemma mem_union_of_cell {n : ℕ} {B : Fin n → Set ℕ} {A : Fin n → Fin n → ℕ}
    (hA : ∀ i, Set.range (A i) = B i) (i z : Fin n) :
    A i z ∈ ⋃ k, B k :=
  Set.mem_iUnion.mpr ⟨i, hA i ▸ Set.mem_range_self z⟩

lemma mem_ground_of_cell {M : Matroid ℕ} {n : ℕ} {B : Fin n → Set ℕ}
    (hB : ∀ i, M.IsBase (B i)) {A : Fin n → Fin n → ℕ}
    (hA : ∀ i, Set.range (A i) = B i) (i z : Fin n) :
    A i z ∈ M.E :=
  (hB i).subset_ground (hA i ▸ Set.mem_range_self z)

lemma indep_singleton_of_cell {M : Matroid ℕ} {n : ℕ} {B : Fin n → Set ℕ}
    (hB : ∀ i, M.IsBase (B i)) {A : Fin n → Fin n → ℕ}
    (hA : ∀ i, Set.range (A i) = B i) (i z : Fin n) :
    M.Indep ({A i z} : Set ℕ) :=
  (hB i).indep.subset (Set.singleton_subset_iff.mpr (hA i ▸ Set.mem_range_self z))

/-- In any row `i` (which is a base `B i` of `M`), the number of columns `w` whose token `A i w`
lies in `M.closure W` is at most `(M.eRk W).toNat`. -/
lemma card_row_mem_closure_le {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    (i : Fin n) (W : Set ℕ) (S_cols : Finset (Fin n))
    (hS : ∀ w ∈ S_cols, A i w ∈ M.closure W) :
    S_cols.card ≤ (M.eRk W).toNat := by
  have hrow_inj := (row_col_global_injective hrank hB hD hA).1 i
  let Img : Set ℕ := ((S_cols.image (A i) : Finset ℕ) : Set ℕ)
  have hImg_sub_Bi : Img ⊆ B i := by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [← hA i]
    exact Set.mem_range_self w
  have hImg_ind : M.Indep Img := (hB i).indep.subset hImg_sub_Bi
  have hImg_sub_cl : Img ⊆ M.closure W := by
    rintro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hS w hw
  have henc : Img.encard = (S_cols.card : ℕ∞) :=
    finset_image_encard_of_injOn S_cols (A i) hrow_inj.injOn
  have hle : (S_cols.card : ℕ∞) ≤ ((M.eRk W).toNat : ℕ∞) := by
    calc (S_cols.card : ℕ∞)
        = M.eRk Img := by rw [← henc, hImg_ind.eRk_eq_encard]
      _ ≤ M.eRk (M.closure W) := M.eRk_mono hImg_sub_cl
      _ = M.eRk W := M.eRk_closure_eq W
      _ = ((M.eRk W).toNat : ℕ∞) := (coe_eRk_toNat hrank W).symm
  exact_mod_cast hle

/-- In any column `z` whose active tokens `S ∩ col_A z` are `M`-independent, the number of rows `r`
with `A r z ∈ F` (for `F ⊆ S`) is at most `(M.eRk F).toNat`. -/
lemma card_col_mem_F_le {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {S F : Set ℕ} (hFS : F ⊆ S) (z : Fin n)
    (hcol : M.Indep (S ∩ Set.range fun i => A i z))
    (S_rows : Finset (Fin n)) (hS : ∀ r ∈ S_rows, A r z ∈ F) :
    S_rows.card ≤ (M.eRk F).toNat := by
  have hcol_inj := (row_col_global_injective hrank hB hD hA).2.1 z
  let Img : Set ℕ := ((S_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ)
  have hImg_sub_F : Img ⊆ F := by
    rintro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hS r hr
  have hImg_sub_col : Img ⊆ S ∩ Set.range (fun i => A i z) := by
    rintro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨hFS (hS r hr), Set.mem_range_self r⟩
  have hImg_ind : M.Indep Img := hcol.subset hImg_sub_col
  have henc : Img.encard = (S_rows.card : ℕ∞) :=
    finset_image_encard_of_injOn S_rows (fun r => A r z) hcol_inj.injOn
  have hle : (S_rows.card : ℕ∞) ≤ ((M.eRk F).toNat : ℕ∞) := by
    rw [← henc, ← hImg_ind.eRk_eq_encard, coe_eRk_toNat hrank F]
    exact M.eRk_mono hImg_sub_F
  exact_mod_cast hle

/-- Small-flat `cap` bound transferred to any `Target : Finset (Fin n × Fin n)` of cells whose
tokens lie in a nonspanning set `W` (`(M.eRk W).toNat < n`). -/
lemma card_cells_in_nonspanning_le {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    (hcap : ∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n → 1000 * T.ncard ≤ n ^ 2)
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {W : Set ℕ} (hW : (M.eRk W).toNat < n)
    (Target : Finset (Fin n × Fin n)) (hTarget : ∀ p ∈ Target, A p.1 p.2 ∈ W) :
    1000 * Target.card ≤ n ^ 2 := by
  have hglob_inj := (row_col_global_injective hrank hB hD hA).2.2
  let f : Fin n × Fin n → ℕ := fun p => A p.1 p.2
  let T : Set ℕ := ((Target.image f : Finset ℕ) : Set ℕ)
  have hT_sub_X : T ⊆ ⋃ i, B i := by
    rintro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact mem_union_of_cell hA p.1 p.2
  have hT_sub_W : T ⊆ W := by
    rintro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hTarget p hp
  have hT_rk : (M.eRk T).toNat < n := lt_of_le_of_lt (eRk_toNat_mono hrank hT_sub_W) hW
  have hT_ncard : T.ncard = Target.card := by
    dsimp [T]
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective Target hglob_inj]
  rw [← hT_ncard]
  exact hcap T hT_sub_X hT_rk

/-- Because `F` maximizes `25 * |T| - n * rk(T)` among nonspanning subsets of `X = ⋃ i, B i`,
`F` is closed inside `X`: `M.closure F ∩ X ⊆ F`. -/
lemma mem_F_of_mem_closure_F {M : Matroid ℕ} {n : ℕ} (hn : 10000 ≤ n) (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i))
    {F : Set ℕ} (hFX : F ⊆ ⋃ i, B i) (hF_rk : 40 * (M.eRk F).toNat ≤ n)
    (hbest : ∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n →
      25 * T.ncard + n * (M.eRk F).toNat ≤ 25 * F.ncard + n * (M.eRk T).toNat)
    {x : ℕ} (hxX : x ∈ ⋃ i, B i) (hxcl : x ∈ M.closure F) :
    x ∈ F := by
  by_contra hxF
  have hXfin : (⋃ i, B i).Finite := union_bases_finite hrank hB
  have hFfin : F.Finite := hXfin.subset hFX
  let T : Set ℕ := insert x F
  have hTX : T ⊆ ⋃ i, B i := Set.insert_subset hxX hFX
  have hTrk_eq : (M.eRk T).toNat = (M.eRk F).toNat := by
    apply le_antisymm
    · rw [← eRk_toNat_closure F]
      refine eRk_toNat_mono hrank ?_
      have hXE : (⋃ i, B i) ⊆ M.E := Set.iUnion_subset fun i => (hB i).subset_ground
      exact Set.insert_subset hxcl (M.subset_closure F (hFX.trans hXE))
    · exact eRk_toNat_mono hrank (Set.subset_insert x F)
  have hTrk_lt : (M.eRk T).toNat < n := by omega
  have hb := hbest T hTX hTrk_lt
  rw [hTrk_eq, Set.ncard_insert_of_notMem hxF hFfin] at hb
  omega

/-- Relative basis extraction over `F`: for any `T ⊆ (⋃ i, B i) \ F` (represented as a `Finset ℕ`
disjoint from `F`), there exists `J ⊆ T` of size `(M.eRk ((T : Set ℕ) ∪ F)).toNat - (M.eRk F).toNat`
such that for any `W : Finset ℕ` and any `J' ⊆ J` with `(J' : Set ℕ) ⊆ M.closure (F ∪ W)`, we have
`J'.card ≤ W.card`. -/
lemma exists_rel_basis_over_F {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i))
    {F : Set ℕ} (hFX : F ⊆ ⋃ i, B i)
    (T : Finset ℕ) (hTX : (T : Set ℕ) ⊆ ⋃ i, B i) (hTF : Disjoint (T : Set ℕ) F) :
    ∃ J : Finset ℕ, J ⊆ T ∧
      J.card = (M.eRk ((T : Set ℕ) ∪ F)).toNat - (M.eRk F).toNat ∧
      ∀ (W : Finset ℕ) (J' : Finset ℕ), J' ⊆ J →
        (∀ e ∈ J', e ∈ M.closure (F ∪ (W : Set ℕ))) →
        J'.card ≤ W.card := by
  classical
  have hXE : (⋃ i, B i) ⊆ M.E := Set.iUnion_subset fun i => (hB i).subset_ground
  have hFE : F ⊆ M.E := hFX.trans hXE
  have hTE : (T : Set ℕ) ⊆ M.E := hTX.trans hXE
  have hFfin : F.Finite := (union_bases_finite hrank hB).subset hFX
  let Ffs : Finset ℕ := hFfin.toFinset
  have hFfs_coe : (Ffs : Set ℕ) = F := hFfin.coe_toFinset
  -- Pick a maximum-cardinality independent subset `I_F ⊆ Ffs`.
  let AdmF : Finset (Finset ℕ) := Ffs.powerset.filter (fun I => M.Indep (I : Set ℕ))
  have hAdmF_ne : AdmF.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [M.empty_indep]⟩⟩
  obtain ⟨IF, hIF_mem, hIF_max⟩ := AdmF.exists_max_image Finset.card hAdmF_ne
  have hIF_sub : IF ⊆ Ffs := Finset.mem_powerset.mp (Finset.mem_filter.mp hIF_mem).1
  have hIF_ind : M.Indep (IF : Set ℕ) := (Finset.mem_filter.mp hIF_mem).2
  have hF_sub_clIF : F ⊆ M.closure (IF : Set ℕ) := by
    intro x hxF
    by_contra hxcl
    have hxE : x ∈ M.E := hFE hxF
    have hx_not_IF : x ∉ IF := by
      intro hxIF
      exact hxcl (M.subset_closure (IF : Set ℕ) hIF_ind.subset_ground (Finset.mem_coe.mpr hxIF))
    have hind' : M.Indep (insert x (IF : Set ℕ)) := by
      by_contra hni
      exact hxcl (hIF_ind.mem_closure_iff'.mpr ⟨hxE, fun hi => False.elim (hni hi)⟩)
    have hxFfs : x ∈ Ffs := hFfin.mem_toFinset.mpr hxF
    have hins_mem : insert x IF ∈ AdmF := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hxFfs, hIF_sub⟩), ?_⟩
      simpa [Finset.coe_insert] using hind'
    have hle := hIF_max (insert x IF) hins_mem
    rw [Finset.card_insert_of_notMem hx_not_IF] at hle
    omega
  have hIF_card : IF.card = (M.eRk F).toNat := by
    have h1 : (M.eRk (IF : Set ℕ)).toNat = (M.eRk F).toNat := by
      apply le_antisymm
      · exact eRk_toNat_mono hrank ((Finset.coe_subset.mpr hIF_sub).trans (by rw [hFfs_coe]))
      · rw [← eRk_toNat_closure (IF : Set ℕ)]
        exact eRk_toNat_mono hrank hF_sub_clIF
    have h2 : (IF.card : ℕ∞) = M.eRk (IF : Set ℕ) := by
      rw [hIF_ind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
    rw [← coe_eRk_toNat hrank (IF : Set ℕ), h1] at h2
    exact_mod_cast h2
  -- Now pick a maximum-cardinality `J ⊆ T` such that `M.Indep ((IF ∪ J : Finset ℕ) : Set ℕ)`.
  let AdmJ : Finset (Finset ℕ) := T.powerset.filter (fun J => M.Indep (((IF ∪ J : Finset ℕ) : Set ℕ)))
  have hAdmJ_ne : AdmJ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simpa using hIF_ind⟩⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ := AdmJ.exists_max_image Finset.card hAdmJ_ne
  have hJ_sub : J ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hIJ_ind : M.Indep (((IF ∪ J : Finset ℕ) : Set ℕ)) := (Finset.mem_filter.mp hJ_mem).2
  have hIF_J_disj : Disjoint IF J := by
    rw [Finset.disjoint_left]
    intro x hxIF hxJ
    have hxF : x ∈ F := by rw [← hFfs_coe]; exact Finset.mem_coe.mpr (hIF_sub hxIF)
    have hxT : x ∈ (T : Set ℕ) := Finset.mem_coe.mpr (hJ_sub hxJ)
    exact Set.disjoint_left.mp hTF hxT hxF
  have hTF_sub_cl : (T : Set ℕ) ∪ F ⊆ M.closure (((IF ∪ J : Finset ℕ) : Set ℕ)) := by
    rintro x (hxT | hxF)
    · by_contra hxcl
      have hxE : x ∈ M.E := hTE hxT
      have hx_not_J : x ∉ J := by
        intro hxJ
        have hxIJ : x ∈ (((IF ∪ J : Finset ℕ) : Set ℕ)) :=
          Finset.mem_coe.mpr (Finset.mem_union_right IF hxJ)
        exact hxcl (M.subset_closure _ hIJ_ind.subset_ground hxIJ)
      have hind' : M.Indep (insert x (((IF ∪ J : Finset ℕ) : Set ℕ))) := by
        by_contra hni
        exact hxcl (hIJ_ind.mem_closure_iff'.mpr ⟨hxE, fun hi => False.elim (hni hi)⟩)
      have hins_mem : insert x J ∈ AdmJ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨Finset.mem_coe.mp hxT, hJ_sub⟩), ?_⟩
        have hEq : (((IF ∪ insert x J : Finset ℕ) : Set ℕ)) = insert x (((IF ∪ J : Finset ℕ) : Set ℕ)) := by
          rw [Finset.union_insert, Finset.coe_insert]
        rwa [hEq]
      have hle := hJ_max (insert x J) hins_mem
      rw [Finset.card_insert_of_notMem hx_not_J] at hle
      omega
    · exact M.closure_mono (by rw [Finset.coe_union]; exact Set.subset_union_left) (hF_sub_clIF hxF)
  have hIJ_rk : (M.eRk (((IF ∪ J : Finset ℕ) : Set ℕ))).toNat = (M.eRk ((T : Set ℕ) ∪ F)).toNat := by
    apply le_antisymm
    · refine eRk_toNat_mono hrank ?_
      rw [Finset.coe_union]
      refine Set.union_subset ?_ ((Finset.coe_subset.mpr hJ_sub).trans Set.subset_union_left)
      exact ((Finset.coe_subset.mpr hIF_sub).trans (by rw [hFfs_coe])).trans Set.subset_union_right
    · rw [← eRk_toNat_closure (((IF ∪ J : Finset ℕ) : Set ℕ))]
      exact eRk_toNat_mono hrank hTF_sub_cl
  have hIJ_card : (IF ∪ J).card = (M.eRk ((T : Set ℕ) ∪ F)).toNat := by
    have h2 : ((IF ∪ J).card : ℕ∞) = M.eRk (((IF ∪ J : Finset ℕ) : Set ℕ)) := by
      rw [hIJ_ind.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard]
    rw [← coe_eRk_toNat hrank (((IF ∪ J : Finset ℕ) : Set ℕ)), hIJ_rk] at h2
    exact_mod_cast h2
  rw [Finset.card_union_of_disjoint hIF_J_disj] at hIJ_card
  refine ⟨J, hJ_sub, by omega, ?_⟩
  intro W J' hJ'sub hJ'cl
  have hIF_J'_disj : Disjoint IF J' := hIF_J_disj.mono_right hJ'sub
  have hIJ'_ind : M.Indep (((IF ∪ J' : Finset ℕ) : Set ℕ)) :=
    hIJ_ind.subset (Finset.coe_subset.mpr (Finset.union_subset_union_right hJ'sub))
  have hIJ'_sub_cl : (((IF ∪ J' : Finset ℕ) : Set ℕ)) ⊆ M.closure (F ∪ (W : Set ℕ)) := by
    rintro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxIF | hxJ'
    · have hxF : x ∈ F := by rw [← hFfs_coe]; exact Finset.mem_coe.mpr (hIF_sub hxIF)
      exact M.closure_mono Set.subset_union_left (M.subset_closure F hFE hxF)
    · exact hJ'cl x hxJ'
  have hIJ'_card_le : (IF ∪ J').card ≤ (M.eRk (F ∪ (W : Set ℕ))).toNat := by
    have h1 : (((IF ∪ J').card : ℕ) : ℕ∞) ≤ ((M.eRk (F ∪ (W : Set ℕ))).toNat : ℕ∞) := by
      calc (((IF ∪ J').card : ℕ) : ℕ∞)
          = M.eRk (((IF ∪ J' : Finset ℕ) : Set ℕ)) := by
              rw [← Set.encard_coe_eq_coe_finsetCard, hIJ'_ind.eRk_eq_encard]
        _ ≤ M.eRk (M.closure (F ∪ (W : Set ℕ))) := M.eRk_mono hIJ'_sub_cl
        _ = M.eRk (F ∪ (W : Set ℕ)) := M.eRk_closure_eq _
        _ = ((M.eRk (F ∪ (W : Set ℕ))).toNat : ℕ∞) := (coe_eRk_toNat hrank (F ∪ (W : Set ℕ))).symm
    exact_mod_cast h1
  rw [Finset.card_union_of_disjoint hIF_J'_disj] at hIJ'_card_le
  have hub := (eRk_toNat_union_le hrank F (W : Set ℕ)).trans
    (Nat.add_le_add_left (eRk_toNat_le_card_finset hrank W) _)
  omega

/- ### Auxiliary Operation Cost, Specification, and Disjoint Gluing -/

/-- Auxiliary column cost sequence `2, 5, 11, 23, 35, 47, ...`. -/
def cost : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 11
  | m + 3 => 23 + 12 * m

lemma cost_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : cost m₁ ≤ cost m₂ := by
  have hstep : ∀ k, cost k ≤ cost (k + 1) := by
    intro k
    rcases k with _ | _ | _ | k <;> simp [cost]
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

lemma cost_five_add (j : ℕ) : cost (5 + j) = 47 + 12 * j := by
  have hEq : 5 + j = (2 + j) + 3 := by omega
  rw [hEq, cost]
  omega

/-- An auxiliary operation of column cost `c` on cell `(i₀, v₀)` of `A` avoiding frozen columns
`Z_tree` and placing donor `A i₀ w` into `(i₀, v₀)` while keeping `F` fixed and restoring all
auxiliary columns `u ∈ U` to `(insert a S)`-independent columns. -/
def ValidOp (M : Matroid ℕ) {n : ℕ} (B : Fin n → Set ℕ) (F S : Set ℕ) (a : ℕ)
    (A : Fin n → Fin n → ℕ) (c : ℕ) (Z_tree : Finset (Fin n)) (i₀ v₀ w : Fin n) : Prop :=
  ∃ (U : Finset (Fin n)) (D : Fin n → Fin n → ℕ),
    Disjoint U Z_tree ∧
    U.card ≤ c ∧
    w ∈ U ∧
    A i₀ w ∉ F ∧
    (∀ i, Set.range (D i) = B i) ∧
    (∀ i z, A i z ∈ F → D i z = A i z) ∧
    (∀ i z, z ∉ insert v₀ U → D i z = A i z) ∧
    (∀ i, i ≠ i₀ → D i v₀ = A i v₀) ∧
    D i₀ v₀ = A i₀ w ∧
    (∀ u ∈ U, M.Indep (insert a S ∩ Set.range fun i => D i u))

lemma ValidOp.mono_cost {M : Matroid ℕ} {n : ℕ} {B : Fin n → Set ℕ} {F S : Set ℕ} {a : ℕ}
    {A : Fin n → Fin n → ℕ} {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    {Z_tree : Finset (Fin n)} {i₀ v₀ w : Fin n}
    (h : ValidOp M B F S a A c₁ Z_tree i₀ v₀ w) :
    ValidOp M B F S a A c₂ Z_tree i₀ v₀ w := by
  rcases h with ⟨U, D, hdisj, hcard, hwU, hwF, hrange, hfix, hout, hv₀, htarget, hind⟩
  exact ⟨U, D, hdisj, hcard.trans hc, hwU, hwF, hrange, hfix, hout, hv₀, htarget, hind⟩

/-- Cell `(i₀, v₀)` succeeds at level `m` with total forbidden budget `B_bud` (in thousandths)
and maximum tree budget `C_max = 70 + 12 * j + 3`. -/
def Succeeds (M : Matroid ℕ) {n : ℕ} (j : ℕ) (B : Fin n → Set ℕ) (F S : Set ℕ) (a : ℕ)
    (A : Fin n → Fin n → ℕ) (z_a : Fin n) (m B_bud : ℕ) (i₀ v₀ : Fin n) : Prop :=
  ∀ (Z_tree D_ban : Finset (Fin n)),
    v₀ ∈ Z_tree →
    z_a ∈ Z_tree →
    Z_tree.card + cost m ≤ 70 + 12 * j + 3 →
    1000 * (Z_tree ∪ D_ban).card ≤ B_bud * n →
    ∃ w : Fin n, w ∉ D_ban ∧ ValidOp M B F S a A (cost m) Z_tree i₀ v₀ w

def Blocked (M : Matroid ℕ) {n : ℕ} (j : ℕ) (B : Fin n → Set ℕ) (F S : Set ℕ) (a : ℕ)
    (A : Fin n → Fin n → ℕ) (z_a : Fin n) (m B_bud : ℕ) (i₀ v₀ : Fin n) : Prop :=
  ¬ Succeeds M j B F S a A z_a m B_bud i₀ v₀

lemma blocked_mono_budget {M : Matroid ℕ} {n : ℕ} {j : ℕ} {B : Fin n → Set ℕ}
    {F S : Set ℕ} {a : ℕ} {A : Fin n → Fin n → ℕ} {z_a : Fin n}
    {m B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {i₀ v₀ : Fin n}
    (hblk : Blocked M j B F S a A z_a m B₁ i₀ v₀) :
    Blocked M j B F S a A z_a m B₂ i₀ v₀ := by
  intro hsuc
  apply hblk
  intro Z_tree D_ban hv₀ hz_a htree hbud
  exact hsuc Z_tree D_ban hv₀ hz_a htree (le_trans hbud (Nat.mul_le_mul_right n hB))

lemma blocked_anti_level {M : Matroid ℕ} {n : ℕ} {j : ℕ} {B : Fin n → Set ℕ}
    {F S : Set ℕ} {a : ℕ} {A : Fin n → Fin n → ℕ} {z_a : Fin n}
    {m₁ m₂ B_bud : ℕ} (hm : m₁ ≤ m₂) {i₀ v₀ : Fin n}
    (hblk : Blocked M j B F S a A z_a m₂ B_bud i₀ v₀) :
    Blocked M j B F S a A z_a m₁ B_bud i₀ v₀ := by
  intro hsuc
  apply hblk
  intro Z_tree D_ban hv₀ hz_a htree hbud
  have hcm : cost m₁ ≤ cost m₂ := cost_mono hm
  obtain ⟨w, hwD, hval⟩ := hsuc Z_tree D_ban hv₀ hz_a (by omega) hbud
  exact ⟨w, hwD, hval.mono_cost hcm⟩

/- ### Permutation-Preserving Row Range Helper -/

lemma range_comp_perm_eq {α β : Type*} (f : α → β) (σ : Equiv.Perm α) :
    Set.range (fun x => f (σ x)) = Set.range f := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact Set.mem_range_self (σ x)
  · rintro ⟨x, rfl⟩
    exact ⟨σ.symm x, by simp⟩

/-- If `D` agrees with `A` outside a finite column set `W` in row `i` and `Set.range (D i) = B i = Set.range (A i)`
with `A i` injective, then `D i` maps `W` into `A i '' W` (and in fact bijects `W` with `A i '' W`). -/
lemma image_subset_of_agree_outside {n : ℕ} {A_row D_row : Fin n → ℕ}
    (hinj : Function.Injective A_row)
    (hrange : Set.range D_row = Set.range A_row)
    (W : Finset (Fin n)) (hout : ∀ z, z ∉ W → D_row z = A_row z) :
    D_row '' (W : Set (Fin n)) = A_row '' (W : Set (Fin n)) := by
  classical
  have hD_inj : Function.Injective D_row := by
    have himg : ((Finset.univ.image D_row : Finset ℕ) : Set ℕ) =
        ((Finset.univ.image A_row : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.image_univ, hrange]
    have hcard : (Finset.univ.image D_row).card = (Finset.univ : Finset (Fin n)).card := by
      have hc := congrArg Set.ncard himg
      rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj] at hc
      exact hc
    intro x y hxy
    exact Finset.injOn_of_card_image_eq hcard (Finset.mem_univ x) (Finset.mem_univ y) hxy
  apply Set.Subset.antisymm
  · rintro y ⟨w, hwW, rfl⟩
    have hy : D_row w ∈ Set.range A_row := by rw [← hrange]; exact Set.mem_range_self w
    obtain ⟨u, hu⟩ := hy
    by_cases huW : u ∈ (W : Set (Fin n))
    · exact ⟨u, huW, hu⟩
    · have hu' : D_row u = A_row u := hout u (Finset.mem_coe.not.mp huW)
      have hwu : w = u := hD_inj (hu.symm.trans hu'.symm)
      subst hwu
      exact False.elim (huW hwW)
  · rintro y ⟨w, hwW, rfl⟩
    have hy : A_row w ∈ Set.range D_row := by rw [hrange]; exact Set.mem_range_self w
    obtain ⟨u, hu⟩ := hy
    by_cases huW : u ∈ (W : Set (Fin n))
    · exact ⟨u, huW, hu⟩
    · have hu' : D_row u = A_row u := hout u (Finset.mem_coe.not.mp huW)
      have hwu : u = w := hinj (hu'.symm.trans hu)
      subst hwu
      exact False.elim (huW hwW)

/- ### Explicit Constructors for `ValidOp` -/

/-- Level-0 single exchange `(i₀, v₀) ↔ (i₀, z)` (`U = {z}`). -/
lemma validOp_single {M : Matroid ℕ} {n : ℕ} {B : Fin n → Set ℕ} {F S : Set ℕ} {a : ℕ}
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {c : ℕ} (hc : 1 ≤ c) {Z_tree : Finset (Fin n)} {i₀ v₀ z : Fin n}
    (hv₀ : v₀ ∈ Z_tree) (hz : z ∉ Z_tree)
    (hi₀v₀F : A i₀ v₀ ∉ F) (hi₀zF : A i₀ z ∉ F)
    (hind_z : M.Indep (insert a S ∩
      Set.range (fun i => if i = i₀ then A i₀ v₀ else A i z))) :
    ValidOp M B F S a A c Z_tree i₀ v₀ z := by
  classical
  have hzv₀ : z ≠ v₀ := fun h => hz (h ▸ hv₀)
  let σ : Equiv.Perm (Fin n) := Equiv.swap v₀ z
  let D : Fin n → Fin n → ℕ := fun i x => if i = i₀ then A i₀ (σ x) else A i x
  refine ⟨{z}, D, Finset.disjoint_singleton_left.mpr hz, by simpa using hc,
    Finset.mem_singleton_self z, hi₀zF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simpa [D] using (range_comp_perm_eq (A i) σ).trans (hA i)
    · simpa [D, hi] using hA i
  · intro i x hF
    dsimp [D]
    split_ifs with hi
    · subst hi
      by_cases hxv : x = v₀
      · subst hxv; exact False.elim (hi₀v₀F hF)
      · by_cases hxz : x = z
        · subst hxz; exact False.elim (hi₀zF hF)
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hxv hxz]
    · rfl
  · intro i x hx
    have hxv : x ≠ v₀ := fun h => by rw [h] at hx; exact hx (Finset.mem_insert_self _ _)
    have hxz : x ≠ z := fun h => by rw [h] at hx; exact hx (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    dsimp [D]
    split_ifs with hi
    · subst hi; simp [σ, Equiv.swap_apply_of_ne_of_ne hxv hxz]
    · rfl
  · intro i hi
    simp [D, hi]
  · simp [D, σ]
  · intro u hu
    rw [Finset.mem_singleton] at hu
    rw [hu]
    have hcol : (fun i => D i z) = (fun i => if i = i₀ then A i₀ v₀ else A i z) := by
      funext i
      dsimp [D, σ]
      split_ifs with hi
      · subst hi; simp
      · rfl
    rwa [hcol]

/-- Level-0 two-column cycle `{z, w}` in row `i₀` (`v₀ ↦ A i₀ w`, `z ↦ A i₀ v₀`, `w ↦ A i₀ z`)
combined with a second row `j ≠ i₀` swap `(j, z) ↔ (j, w)`. -/
lemma validOp_cycle {M : Matroid ℕ} {n : ℕ} {B : Fin n → Set ℕ} {F S : Set ℕ} {a : ℕ}
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {c : ℕ} (hc : 2 ≤ c) {Z_tree : Finset (Fin n)} {i₀ j v₀ z w : Fin n}
    (hij : j ≠ i₀) (hv₀ : v₀ ∈ Z_tree) (hz : z ∉ Z_tree) (hw : w ∉ Z_tree) (hzw : z ≠ w)
    (hi₀v₀F : A i₀ v₀ ∉ F) (hi₀zF : A i₀ z ∉ F) (hi₀wF : A i₀ w ∉ F)
    (hjzF : A j z ∉ F) (hjwF : A j w ∉ F)
    (hind_z : M.Indep (insert a S ∩
      Set.range (fun i => if i = i₀ then A i₀ v₀ else if i = j then A j w else A i z)))
    (hind_w : M.Indep (insert a S ∩
      Set.range (fun i => if i = i₀ then A i₀ z else if i = j then A j z else A i w))) :
    ValidOp M B F S a A c Z_tree i₀ v₀ w := by
  classical
  have hzv₀ : z ≠ v₀ := fun h => hz (h ▸ hv₀)
  have hwv₀ : w ≠ v₀ := fun h => hw (h ▸ hv₀)
  -- `σ₀ = swap v₀ w * swap v₀ z` sends `v₀ ↦ w`, `z ↦ v₀`, `w ↦ z`!
  let σ₀ : Equiv.Perm (Fin n) := (Equiv.swap v₀ w).trans (Equiv.swap v₀ z)
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap z w
  have hσ₀_v₀ : σ₀ v₀ = w := by
    simp [σ₀, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwv₀ hzw.symm]
  have hσ₀_z : σ₀ z = v₀ := by
    simp [σ₀, Equiv.swap_apply_of_ne_of_ne hzv₀ hzw, Equiv.swap_apply_right]
  have hσ₀_w : σ₀ w = z := by
    simp [σ₀, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hσ₀_other : ∀ x, x ≠ v₀ → x ≠ z → x ≠ w → σ₀ x = x := by
    intro x hxv hxz hxw
    simp [σ₀, Equiv.swap_apply_of_ne_of_ne hxv hxw, Equiv.swap_apply_of_ne_of_ne hxv hxz]
  let D : Fin n → Fin n → ℕ := fun i x =>
    if i = i₀ then A i₀ (σ₀ x) else if i = j then A j (σ₁ x) else A i x
  let U : Finset (Fin n) := {z, w}
  have hU_disj : Disjoint U Z_tree := by
    rw [Finset.disjoint_left]
    intro x hxU hxZ
    rcases Finset.mem_insert.mp hxU with rfl | hxw
    · exact hz hxZ
    · rw [Finset.mem_singleton] at hxw
      exact hw (hxw ▸ hxZ)
  have hU_card : U.card ≤ c := by
    have hcU : U.card ≤ 2 := Finset.card_le_two
    exact hcU.trans hc
  refine ⟨U, D, hU_disj, hU_card, Finset.mem_insert_of_mem (Finset.mem_singleton_self w), hi₀wF,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi₀ : i = i₀
    · subst hi₀
      simpa [D] using (range_comp_perm_eq (A i) σ₀).trans (hA i)
    · by_cases hij' : i = j
      · subst hij'
        simpa [D, hij] using (range_comp_perm_eq (A i) σ₁).trans (hA i)
      · simpa [D, hi₀, hij'] using hA i
  · intro i x hF
    dsimp [D]
    split_ifs with hi₀ hij'
    · subst hi₀
      by_cases hxv : x = v₀
      · subst hxv; exact False.elim (hi₀v₀F hF)
      · by_cases hxz : x = z
        · subst hxz; exact False.elim (hi₀zF hF)
        · by_cases hxw : x = w
          · subst hxw; exact False.elim (hi₀wF hF)
          · rw [hσ₀_other x hxv hxz hxw]
    · subst hij'
      by_cases hxz : x = z
      · subst hxz; exact False.elim (hjzF hF)
      · by_cases hxw : x = w
        · subst hxw; exact False.elim (hjwF hF)
        · simp [σ₁, Equiv.swap_apply_of_ne_of_ne hxz hxw]
    · rfl
  · intro i x hx
    have hxv : x ≠ v₀ := fun h => hx (h ▸ Finset.mem_insert_self v₀ U)
    have hxz : x ≠ z := fun h => hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self z {w}))
    have hxw : x ≠ w := fun h => hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
    dsimp [D]
    split_ifs with hi₀ hij'
    · subst hi₀; rw [hσ₀_other x hxv hxz hxw]
    · subst hij'; simp [σ₁, Equiv.swap_apply_of_ne_of_ne hxz hxw]
    · rfl
  · intro i hi
    have hvz : v₀ ≠ z := hzv₀.symm
    have hvw : v₀ ≠ w := hwv₀.symm
    dsimp [D]
    rw [if_neg hi]
    split_ifs with hij'
    · subst hij'; simp [σ₁, Equiv.swap_apply_of_ne_of_ne hvz hvw]
    · rfl
  · simp [D, hσ₀_v₀]
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huw
    · have hcol : (fun i => D i u) =
          (fun i => if i = i₀ then A i₀ v₀ else if i = j then A j w else A i u) := by
        funext i
        dsimp [D]
        split_ifs with hi₀ hij'
        · subst hi₀; rw [hσ₀_z]
        · subst hij'; simp [σ₁]
        · rfl
      rwa [hcol]
    · rw [Finset.mem_singleton] at huw
      subst huw
      have hcol : (fun i => D i u) =
          (fun i => if i = i₀ then A i₀ z else if i = j then A j z else A i u) := by
        funext i
        dsimp [D]
        split_ifs with hi₀ hij'
        · subst hi₀; rw [hσ₀_w]
        · subst hij'; simp [σ₁]
        · rfl
      rwa [hcol]

/-- Disjoint 1-sub-operation gluing: combines a valid operation `h₁` on `(i₁, z)` avoiding
`insert z Z_tree` with the swap `(i₀, v₀) ↔ (i₀, z)` (`i₁ ≠ i₀`). -/
lemma validOp_glue1 {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD_disj : Pairwise (Function.onFun Disjoint B))
    {F S : Set ℕ} {a : ℕ} {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {c₁ c : ℕ} (hc : 1 + c₁ ≤ c)
    {Z_tree : Finset (Fin n)} {i₀ i₁ v₀ z w₁ : Fin n}
    (hi₁ : i₁ ≠ i₀) (hv₀ : v₀ ∈ Z_tree) (hz : z ∉ Z_tree)
    (hi₀v₀F : A i₀ v₀ ∉ F) (hi₀zF : A i₀ z ∉ F)
    (h₁ : ValidOp M B F S a A c₁ (insert z Z_tree) i₁ z w₁)
    (hind_z : M.Indep (insert a S ∩
      Set.range (fun i => if i = i₀ then A i₀ v₀ else if i = i₁ then A i₁ w₁ else A i z))) :
    ValidOp M B F S a A c Z_tree i₀ v₀ z := by
  classical
  have hrow_inj := (row_col_global_injective hrank hB hD_disj hA).1
  rcases h₁ with ⟨U₁, D₁, hU₁_disj, hU₁_card, _hw₁U₁, _hw₁F, hD₁_range, hD₁_fix, hD₁_out, hD₁_z, hD₁_t, hD₁_ind⟩
  have hz_not_U₁ : z ∉ U₁ := Finset.disjoint_right.mp hU₁_disj (Finset.mem_insert_self z Z_tree)
  have hv₀_not_U₁ : v₀ ∉ U₁ := Finset.disjoint_right.mp hU₁_disj (Finset.mem_insert_of_mem hv₀)
  have hzv₀ : z ≠ v₀ := fun h => hz (h ▸ hv₀)
  let U : Finset (Fin n) := insert z U₁
  let D : Fin n → Fin n → ℕ := fun i x =>
    if i = i₀ then
      if x = v₀ then A i₀ z else if x = z then A i₀ v₀ else D₁ i₀ x
    else D₁ i x
  have hU_disj : Disjoint U Z_tree := by
    rw [Finset.disjoint_insert_left]
    exact ⟨hz, hU₁_disj.mono_right (Finset.subset_insert z Z_tree)⟩
  have hU_card : U.card ≤ c := by
    rw [Finset.card_insert_of_notMem hz_not_U₁]
    omega
  refine ⟨U, D, hU_disj, hU_card, Finset.mem_insert_self z U₁, hi₀zF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      -- In row `i`, `D₁ i` agrees with `A i` outside `U₁` (including at `z` and `v₀` since `i ≠ i₁`)!
      have hD₁_out_i : ∀ x, x ∉ U₁ → D₁ i x = A i x := by
        intro x hxU₁
        by_cases hxz : x = z
        · subst hxz; exact hD₁_z i hi₁.symm
        · exact hD₁_out i x (by simp [Finset.mem_insert, hxz, hxU₁])
      have himg₁ := image_subset_of_agree_outside (hrow_inj i) ((hD₁_range i).trans (hA i).symm) U₁ hD₁_out_i
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        dsimp [D]
        rw [if_pos rfl]
        split_ifs with hxv hxz
        · rw [← hA i]; exact Set.mem_range_self z
        · rw [← hA i]; exact Set.mem_range_self v₀
        · rw [← hD₁_range i]; exact Set.mem_range_self x
      · intro hy
        rw [← hA i] at hy
        obtain ⟨x, rfl⟩ := hy
        by_cases hxv : x = v₀
        · subst hxv
          refine ⟨z, ?_⟩
          simp [D, hzv₀]
        · by_cases hxz : x = z
          · subst hxz
            refine ⟨v₀, ?_⟩
            simp [D]
          · by_cases hxU₁ : x ∈ U₁
            · have hy_img : A i x ∈ D₁ i '' (U₁ : Set (Fin n)) := by
                rw [himg₁]
                exact ⟨x, Finset.mem_coe.mpr hxU₁, rfl⟩
              obtain ⟨u, huU₁, huEq⟩ := hy_img
              have huv : u ≠ v₀ := fun h => hv₀_not_U₁ (h ▸ Finset.mem_coe.mp huU₁)
              have huz : u ≠ z := fun h => hz_not_U₁ (h ▸ Finset.mem_coe.mp huU₁)
              refine ⟨u, ?_⟩
              simp [D, huv, huz, huEq]
            · refine ⟨x, ?_⟩
              simp [D, hxv, hxz, hD₁_out_i x hxU₁]
    · simpa [D, hi] using hD₁_range i
  · intro i x hF
    dsimp [D]
    split_ifs with hi hxv hxz
    · subst hi; subst hxv; exact False.elim (hi₀v₀F hF)
    · subst hi; subst hxz; exact False.elim (hi₀zF hF)
    · subst hi; exact hD₁_fix i x hF
    · exact hD₁_fix i x hF
  · intro i x hx
    have hxv : x ≠ v₀ := fun h => hx (h ▸ Finset.mem_insert_self v₀ U)
    have hxz : x ≠ z := fun h => hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self z U₁))
    have hxU₁ : x ∉ U₁ := fun h => hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hx_not_zU₁ : x ∉ insert z U₁ := by simp [Finset.mem_insert, hxz, hxU₁]
    dsimp [D]
    by_cases hi : i = i₀
    · subst hi; simp [hxv, hxz, hD₁_out i x hx_not_zU₁]
    · rw [if_neg hi]; exact hD₁_out i x hx_not_zU₁
  · intro i hi
    have hvnz : v₀ ∉ insert z U₁ := by simp [Finset.mem_insert, hzv₀.symm, hv₀_not_U₁]
    simp [D, hi, hD₁_out i v₀ hvnz]
  · simp [D]
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huU₁
    · have hcol : (fun i => D i u) =
          (fun i => if i = i₀ then A i₀ v₀ else if i = i₁ then A i₁ w₁ else A i u) := by
        funext i
        dsimp [D]
        by_cases hi₀ : i = i₀
        · subst hi₀; rw [if_pos rfl, if_neg hzv₀, if_pos rfl, if_pos rfl]
        · rw [if_neg hi₀, if_neg hi₀]
          by_cases hi₁' : i = i₁
          · subst hi₁'; rw [if_pos rfl, hD₁_t]
          · rw [if_neg hi₁', hD₁_z i hi₁']
      rwa [hcol]
    · have huv : u ≠ v₀ := fun h => hv₀_not_U₁ (h ▸ huU₁)
      have huz : u ≠ z := fun h => hz_not_U₁ (h ▸ huU₁)
      have hcol : (fun i => D i u) = (fun i => D₁ i u) := by
        funext i
        dsimp [D]
        by_cases hi₀ : i = i₀
        · subst hi₀; simp [huv, huz]
        · rw [if_neg hi₀]
      rw [hcol]
      exact hD₁_ind u huU₁

/-- Disjoint 2-sub-operation gluing: combines valid operations `h₁` on `(i₁, z)` (avoiding
`insert z Z_tree`) and `h₂` on `(i₂, z)` (avoiding `insert z Z_tree ∪ U₁`, with `i₀, i₁, i₂`
pairwise distinct) together with the swap `(i₀, v₀) ↔ (i₀, z)`. -/
lemma validOp_glue2 {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD_disj : Pairwise (Function.onFun Disjoint B))
    {F S : Set ℕ} {a : ℕ} {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {c₁ c₂ c : ℕ} (hc : 1 + c₁ + c₂ ≤ c)
    {Z_tree U₁ : Finset (Fin n)} {D₁ : Fin n → Fin n → ℕ}
    {i₀ i₁ i₂ v₀ z w₁ w₂ : Fin n}
    (hi₁₀ : i₁ ≠ i₀) (hi₂₀ : i₂ ≠ i₀) (hi₂₁ : i₂ ≠ i₁)
    (hv₀ : v₀ ∈ Z_tree) (hz : z ∉ Z_tree)
    (hi₀v₀F : A i₀ v₀ ∉ F) (hi₀zF : A i₀ z ∉ F)
    (hU₁_disj : Disjoint U₁ (insert z Z_tree)) (hU₁_card : U₁.card ≤ c₁)
    (hD₁_range : ∀ i, Set.range (D₁ i) = B i)
    (hD₁_fix : ∀ i x, A i x ∈ F → D₁ i x = A i x)
    (hD₁_out : ∀ i x, x ∉ insert z U₁ → D₁ i x = A i x)
    (hD₁_z : ∀ i, i ≠ i₁ → D₁ i z = A i z)
    (hD₁_t : D₁ i₁ z = A i₁ w₁)
    (hD₁_ind : ∀ u ∈ U₁, M.Indep (insert a S ∩ Set.range fun i => D₁ i u))
    (h₂ : ValidOp M B F S a A c₂ (insert z Z_tree ∪ U₁) i₂ z w₂)
    (hind_z : M.Indep (insert a S ∩
      Set.range (fun i =>
        if i = i₀ then A i₀ v₀ else if i = i₁ then A i₁ w₁ else if i = i₂ then A i₂ w₂ else A i z))) :
    ValidOp M B F S a A c Z_tree i₀ v₀ z := by
  classical
  have hrow_inj := (row_col_global_injective hrank hB hD_disj hA).1
  rcases h₂ with ⟨U₂, D₂, hU₂_disj, hU₂_card, _hw₂U₂, _hw₂F, hD₂_range, hD₂_fix, hD₂_out, hD₂_z, hD₂_t, hD₂_ind⟩
  have hz_not_U₁ : z ∉ U₁ := Finset.disjoint_right.mp hU₁_disj (Finset.mem_insert_self z Z_tree)
  have hv₀_not_U₁ : v₀ ∉ U₁ := Finset.disjoint_right.mp hU₁_disj (Finset.mem_insert_of_mem hv₀)
  have hz_not_U₂ : z ∉ U₂ :=
    Finset.disjoint_right.mp hU₂_disj (Finset.mem_union_left U₁ (Finset.mem_insert_self z Z_tree))
  have hv₀_not_U₂ : v₀ ∉ U₂ :=
    Finset.disjoint_right.mp hU₂_disj (Finset.mem_union_left U₁ (Finset.mem_insert_of_mem hv₀))
  have hU₁₂_disj : Disjoint U₁ U₂ :=
    (hU₂_disj.mono_right Finset.subset_union_right).symm
  have hzv₀ : z ≠ v₀ := fun h => hz (h ▸ hv₀)
  let U : Finset (Fin n) := insert z (U₁ ∪ U₂)
  let D : Fin n → Fin n → ℕ := fun i x =>
    if x ∈ U₁ then D₁ i x
    else if x ∈ U₂ then D₂ i x
    else if x = z then
      if i = i₀ then A i₀ v₀ else if i = i₁ then A i₁ w₁ else if i = i₂ then A i₂ w₂ else A i z
    else if x = v₀ then
      if i = i₀ then A i₀ z else A i v₀
    else A i x
  have hU_disj : Disjoint U Z_tree := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_union_left]
    refine ⟨hz, hU₁_disj.mono_right (Finset.subset_insert z Z_tree), ?_⟩
    exact hU₂_disj.mono_right ((Finset.subset_insert z Z_tree).trans Finset.subset_union_left)
  have hU_card : U.card ≤ c := by
    have hz_not_U₁₂ : z ∉ U₁ ∪ U₂ := by simp [Finset.mem_union, hz_not_U₁, hz_not_U₂]
    rw [Finset.card_insert_of_notMem hz_not_U₁₂, Finset.card_union_of_disjoint hU₁₂_disj]
    omega
  refine ⟨U, D, hU_disj, hU_card, Finset.mem_insert_self z _, hi₀zF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Row range preservation `Set.range (D i) = B i` for each row `i`:
    intro i
    -- Establish the exact subset of columns permuted by `D₁` and `D₂` in row `i`!
    have hD₁_img_U₁ : i ≠ i₁ → D₁ i '' (U₁ : Set (Fin n)) = A i '' (U₁ : Set (Fin n)) := by
      intro hi
      refine image_subset_of_agree_outside (hrow_inj i) ((hD₁_range i).trans (hA i).symm) U₁ ?_
      intro x hxU₁
      by_cases hxz : x = z
      · subst hxz; exact hD₁_z i hi
      · exact hD₁_out i x (by simp [Finset.mem_insert, hxz, hxU₁])
    have hD₁_img_zU₁ : i = i₁ → D₁ i '' ((insert z U₁ : Finset (Fin n)) : Set (Fin n)) =
        A i '' ((insert z U₁ : Finset (Fin n)) : Set (Fin n)) := by
      intro _
      exact image_subset_of_agree_outside (hrow_inj i) ((hD₁_range i).trans (hA i).symm)
        (insert z U₁) (hD₁_out i)
    have hD₂_img_U₂ : i ≠ i₂ → D₂ i '' (U₂ : Set (Fin n)) = A i '' (U₂ : Set (Fin n)) := by
      intro hi
      refine image_subset_of_agree_outside (hrow_inj i) ((hD₂_range i).trans (hA i).symm) U₂ ?_
      intro x hxU₂
      by_cases hxz : x = z
      · subst hxz; exact hD₂_z i hi
      · exact hD₂_out i x (by simp [Finset.mem_insert, hxz, hxU₂])
    have hD₂_img_zU₂ : i = i₂ → D₂ i '' ((insert z U₂ : Finset (Fin n)) : Set (Fin n)) =
        A i '' ((insert z U₂ : Finset (Fin n)) : Set (Fin n)) := by
      intro _
      exact image_subset_of_agree_outside (hrow_inj i) ((hD₂_range i).trans (hA i).symm)
        (insert z U₂) (hD₂_out i)
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      dsimp [D]
      split_ifs with hx1 hx2 hxz hi₀ hi₁ hi₂ hxv hi₀'
      · rw [← hD₁_range i]; exact Set.mem_range_self x
      · rw [← hD₂_range i]; exact Set.mem_range_self x
      · subst hi₀; rw [← hA i]; exact Set.mem_range_self v₀
      · subst hi₁; rw [← hA i]; exact Set.mem_range_self w₁
      · subst hi₂; rw [← hA i]; exact Set.mem_range_self w₂
      · rw [← hA i]; exact Set.mem_range_self z
      · subst hi₀'; rw [← hA i]; exact Set.mem_range_self z
      · rw [← hA i]; exact Set.mem_range_self v₀
      · rw [← hA i]; exact Set.mem_range_self x
    · intro hy
      rw [← hA i] at hy
      obtain ⟨x, rfl⟩ := hy
      by_cases hi₀ : i = i₀
      · subst hi₀
        have h1 : D₁ i '' (U₁ : Set (Fin n)) = A i '' (U₁ : Set (Fin n)) := hD₁_img_U₁ hi₁₀.symm
        have h2 : D₂ i '' (U₂ : Set (Fin n)) = A i '' (U₂ : Set (Fin n)) := hD₂_img_U₂ hi₂₀.symm
        by_cases hx1 : x ∈ U₁
        · have hm : A i x ∈ D₁ i '' (U₁ : Set (Fin n)) := by rw [h1]; exact ⟨x, hx1, rfl⟩
          obtain ⟨u, hu1, huEq⟩ := hm
          exact ⟨u, by simp [D, Finset.mem_coe.mp hu1, huEq]⟩
        · by_cases hx2 : x ∈ U₂
          · have hm : A i x ∈ D₂ i '' (U₂ : Set (Fin n)) := by rw [h2]; exact ⟨x, hx2, rfl⟩
            obtain ⟨u, hu2, huEq⟩ := hm
            have hu_not1 : u ∉ U₁ := Finset.disjoint_right.mp hU₁₂_disj (Finset.mem_coe.mp hu2)
            exact ⟨u, by simp [D, hu_not1, Finset.mem_coe.mp hu2, huEq]⟩
          · by_cases hxz : x = z
            · subst hxz
              exact ⟨v₀, by simp [D, hv₀_not_U₁, hv₀_not_U₂, hzv₀.symm]⟩
            · by_cases hxv : x = v₀
              · subst hxv
                exact ⟨z, by simp [D, hz_not_U₁, hz_not_U₂]⟩
              · exact ⟨x, by simp [D, hx1, hx2, hxz, hxv]⟩
      · by_cases hi₁ : i = i₁
        · subst hi₁
          have h1 : D₁ i '' ((insert z U₁ : Finset (Fin n)) : Set (Fin n)) =
              A i '' ((insert z U₁ : Finset (Fin n)) : Set (Fin n)) := hD₁_img_zU₁ rfl
          have h2 : D₂ i '' (U₂ : Set (Fin n)) = A i '' (U₂ : Set (Fin n)) := hD₂_img_U₂ hi₂₁.symm
          by_cases hxz1 : x ∈ insert z U₁
          · have hm : A i x ∈ D₁ i '' ((insert z U₁ : Finset (Fin n)) : Set (Fin n)) := by
              rw [h1]; exact ⟨x, hxz1, rfl⟩
            obtain ⟨u, hu, huEq⟩ := hm
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu1
            · refine ⟨u, ?_⟩
              simp [D, hz_not_U₁, hz_not_U₂, hi₀, ← huEq, hD₁_t]
            · exact ⟨u, by simp [D, hu1, huEq]⟩
          · have hxz : x ≠ z := fun h => hxz1 (h ▸ Finset.mem_insert_self z U₁)
            have hx1 : x ∉ U₁ := fun h => hxz1 (Finset.mem_insert_of_mem h)
            by_cases hx2 : x ∈ U₂
            · have hm : A i x ∈ D₂ i '' (U₂ : Set (Fin n)) := by rw [h2]; exact ⟨x, hx2, rfl⟩
              obtain ⟨u, hu2, huEq⟩ := hm
              have hu_not1 : u ∉ U₁ := Finset.disjoint_right.mp hU₁₂_disj (Finset.mem_coe.mp hu2)
              exact ⟨u, by simp [D, hu_not1, Finset.mem_coe.mp hu2, huEq]⟩
            · by_cases hxv : x = v₀
              · subst hxv
                exact ⟨x, by simp [D, hv₀_not_U₁, hv₀_not_U₂, hzv₀.symm, hi₀]⟩
              · exact ⟨x, by simp [D, hx1, hx2, hxz, hxv]⟩
        · by_cases hi₂ : i = i₂
          · subst hi₂
            have h1 : D₁ i '' (U₁ : Set (Fin n)) = A i '' (U₁ : Set (Fin n)) := hD₁_img_U₁ hi₂₁
            have h2 : D₂ i '' ((insert z U₂ : Finset (Fin n)) : Set (Fin n)) =
                A i '' ((insert z U₂ : Finset (Fin n)) : Set (Fin n)) := hD₂_img_zU₂ rfl
            by_cases hxz2 : x ∈ insert z U₂
            · have hm : A i x ∈ D₂ i '' ((insert z U₂ : Finset (Fin n)) : Set (Fin n)) := by
                rw [h2]; exact ⟨x, hxz2, rfl⟩
              obtain ⟨u, hu, huEq⟩ := hm
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu2
              · refine ⟨u, ?_⟩
                simp [D, hz_not_U₁, hz_not_U₂, hi₀, hi₁, ← huEq, hD₂_t]
              · have hu_not1 : u ∉ U₁ := Finset.disjoint_right.mp hU₁₂_disj hu2
                exact ⟨u, by simp [D, hu_not1, hu2, huEq]⟩
            · have hxz : x ≠ z := fun h => hxz2 (h ▸ Finset.mem_insert_self z U₂)
              have hx2 : x ∉ U₂ := fun h => hxz2 (Finset.mem_insert_of_mem h)
              by_cases hx1 : x ∈ U₁
              · have hm : A i x ∈ D₁ i '' (U₁ : Set (Fin n)) := by rw [h1]; exact ⟨x, hx1, rfl⟩
                obtain ⟨u, hu1, huEq⟩ := hm
                exact ⟨u, by simp [D, Finset.mem_coe.mp hu1, huEq]⟩
              · by_cases hxv : x = v₀
                · subst hxv
                  exact ⟨x, by simp [D, hv₀_not_U₁, hv₀_not_U₂, hzv₀.symm, hi₀]⟩
                · exact ⟨x, by simp [D, hx1, hx2, hxz, hxv]⟩
          · -- `i ∉ {i₀, i₁, i₂}`:
            have h1 : D₁ i '' (U₁ : Set (Fin n)) = A i '' (U₁ : Set (Fin n)) := hD₁_img_U₁ hi₁
            have h2 : D₂ i '' (U₂ : Set (Fin n)) = A i '' (U₂ : Set (Fin n)) := hD₂_img_U₂ hi₂
            by_cases hx1 : x ∈ U₁
            · have hm : A i x ∈ D₁ i '' (U₁ : Set (Fin n)) := by rw [h1]; exact ⟨x, hx1, rfl⟩
              obtain ⟨u, hu1, huEq⟩ := hm
              exact ⟨u, by simp [D, Finset.mem_coe.mp hu1, huEq]⟩
            · by_cases hx2 : x ∈ U₂
              · have hm : A i x ∈ D₂ i '' (U₂ : Set (Fin n)) := by rw [h2]; exact ⟨x, hx2, rfl⟩
                obtain ⟨u, hu2, huEq⟩ := hm
                have hu_not1 : u ∉ U₁ := Finset.disjoint_right.mp hU₁₂_disj (Finset.mem_coe.mp hu2)
                exact ⟨u, by simp [D, hu_not1, Finset.mem_coe.mp hu2, huEq]⟩
              · by_cases hxz : x = z
                · subst hxz
                  exact ⟨x, by simp [D, hz_not_U₁, hz_not_U₂, hi₀, hi₁, hi₂]⟩
                · by_cases hxv : x = v₀
                  · subst hxv
                    exact ⟨x, by simp [D, hv₀_not_U₁, hv₀_not_U₂, hzv₀.symm, hi₀]⟩
                  · exact ⟨x, by simp [D, hx1, hx2, hxz, hxv]⟩
  · -- Fixed cells untouched:
    intro i x hF
    dsimp [D]
    split_ifs with hx1 hx2 hxz hi₀ hi₁ hi₂ hxv hi₀'
    · exact hD₁_fix i x hF
    · exact hD₂_fix i x hF
    · subst hxz; subst hi₀; exact False.elim (hi₀zF hF)
    · subst hxz; subst hi₁; rw [← hD₁_t]; exact hD₁_fix i x hF
    · subst hxz; subst hi₂; rw [← hD₂_t]; exact hD₂_fix i x hF
    · subst hxz; rfl
    · subst hxv; subst hi₀'; exact False.elim (hi₀v₀F hF)
    · subst hxv; rfl
    · rfl
  · -- Outside `insert v₀ U`:
    intro i x hx
    have hxv : x ≠ v₀ := fun h => hx (h ▸ Finset.mem_insert_self v₀ U)
    have hxz : x ≠ z := fun h => hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self z _))
    have hx1 : x ∉ U₁ := fun h => hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left U₂ h)))
    have hx2 : x ∉ U₂ := fun h => hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right U₁ h)))
    simp [D, hx1, hx2, hxz, hxv]
  · -- Column `v₀` away from `i₀`:
    intro i hi
    simp [D, hv₀_not_U₁, hv₀_not_U₂, hzv₀.symm, hi]
  · -- Target `(i₀, v₀)`:
    simp [D, hv₀_not_U₁, hv₀_not_U₂, hzv₀.symm]
  · -- Auxiliary columns `u ∈ U`:
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu12
    · have hcol : (fun i => D i u) =
          (fun i => if i = i₀ then A i₀ v₀ else if i = i₁ then A i₁ w₁ else if i = i₂ then A i₂ w₂ else A i u) := by
        funext i
        simp [D, hz_not_U₁, hz_not_U₂]
      rwa [hcol]
    · rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · have hcol : (fun i => D i u) = (fun i => D₁ i u) := by
          funext i
          simp [D, hu1]
        rw [hcol]
        exact hD₁_ind u hu1
      · have hu_not1 : u ∉ U₁ := Finset.disjoint_right.mp hU₁₂_disj hu2
        have hcol : (fun i => D i u) = (fun i => D₂ i u) := by
          funext i
          simp [D, hu_not1, hu2]
        rw [hcol]
        exact hD₂_ind u hu2

/-- Final activation gluing on `z_a`: combines valid operations `(U₁, D₁)` on `(i_a, z_a)` (avoiding
`{z_a}`) and `(U₂, D₂)` on `(i₂, z_a)` (`i₂ ≠ i_a`, avoiding `insert z_a U₁`) so that every column of
the combined matrix `D` is `(insert a S)`-independent. -/
lemma activation_glue2 {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD_disj : Pairwise (Function.onFun Disjoint B))
    {F S : Set ℕ} {a : ℕ} {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {z_a i_a i₂ w₁ w₂ : Fin n} (hi₂ : i₂ ≠ i_a)
    (haux_ind : ∀ z, z ≠ z_a → M.Indep (insert a S ∩ Set.range fun i => A i z))
    {U₁ : Finset (Fin n)} {D₁ : Fin n → Fin n → ℕ}
    (hU₁_disj : Disjoint U₁ ({z_a} : Finset (Fin n)))
    (hD₁_range : ∀ i, Set.range (D₁ i) = B i)
    (hD₁_out : ∀ i x, x ∉ insert z_a U₁ → D₁ i x = A i x)
    (hD₁_z : ∀ i, i ≠ i_a → D₁ i z_a = A i z_a)
    (hD₁_t : D₁ i_a z_a = A i_a w₁)
    (hD₁_ind : ∀ u ∈ U₁, M.Indep (insert a S ∩ Set.range fun i => D₁ i u))
    {c₂ : ℕ} (h₂ : ValidOp M B F S a A c₂ (insert z_a U₁) i₂ z_a w₂)
    (hind_za : M.Indep (insert a S ∩
      Set.range (fun i => if i = i_a then A i_a w₁ else if i = i₂ then A i₂ w₂ else A i z_a))) :
    ∃ D : Fin n → Fin n → ℕ, (∀ i, Set.range (D i) = B i) ∧
      ∀ z, M.Indep (insert a S ∩ Set.range fun i => D i z) := by
  classical
  have hrow_inj := (row_col_global_injective hrank hB hD_disj hA).1
  rcases h₂ with ⟨U₂, D₂, hU₂_disj, _hU₂_card, _hw₂U₂, _hw₂F, hD₂_range, _hD₂_fix, hD₂_out, hD₂_z, hD₂_t, hD₂_ind⟩
  have hza_not_U₁ : z_a ∉ U₁ := Finset.disjoint_right.mp hU₁_disj (Finset.mem_singleton_self z_a)
  have hza_not_U₂ : z_a ∉ U₂ := Finset.disjoint_right.mp hU₂_disj (Finset.mem_insert_self z_a U₁)
  have hU₁₂_disj : Disjoint U₁ U₂ :=
    (hU₂_disj.mono_right (Finset.subset_insert z_a U₁)).symm
  let D : Fin n → Fin n → ℕ := fun i x =>
    if x ∈ U₁ then D₁ i x
    else if x ∈ U₂ then D₂ i x
    else if x = z_a then
      if i = i_a then A i_a w₁ else if i = i₂ then A i₂ w₂ else A i z_a
    else A i x
  refine ⟨D, ?_, ?_⟩
  · intro i
    have hD₁_img_U₁ : i ≠ i_a → D₁ i '' (U₁ : Set (Fin n)) = A i '' (U₁ : Set (Fin n)) := by
      intro hi
      refine image_subset_of_agree_outside (hrow_inj i) ((hD₁_range i).trans (hA i).symm) U₁ ?_
      intro x hxU₁
      by_cases hxz : x = z_a
      · subst hxz; exact hD₁_z i hi
      · exact hD₁_out i x (by simp [Finset.mem_insert, hxz, hxU₁])
    have hD₁_img_zU₁ : i = i_a → D₁ i '' ((insert z_a U₁ : Finset (Fin n)) : Set (Fin n)) =
        A i '' ((insert z_a U₁ : Finset (Fin n)) : Set (Fin n)) := by
      intro _
      exact image_subset_of_agree_outside (hrow_inj i) ((hD₁_range i).trans (hA i).symm)
        (insert z_a U₁) (hD₁_out i)
    have hD₂_img_U₂ : i ≠ i₂ → D₂ i '' (U₂ : Set (Fin n)) = A i '' (U₂ : Set (Fin n)) := by
      intro hi
      refine image_subset_of_agree_outside (hrow_inj i) ((hD₂_range i).trans (hA i).symm) U₂ ?_
      intro x hxU₂
      by_cases hxz : x = z_a
      · subst hxz; exact hD₂_z i hi
      · exact hD₂_out i x (by simp [Finset.mem_insert, hxz, hxU₂])
    have hD₂_img_zU₂ : i = i₂ → D₂ i '' ((insert z_a U₂ : Finset (Fin n)) : Set (Fin n)) =
        A i '' ((insert z_a U₂ : Finset (Fin n)) : Set (Fin n)) := by
      intro _
      exact image_subset_of_agree_outside (hrow_inj i) ((hD₂_range i).trans (hA i).symm)
        (insert z_a U₂) (hD₂_out i)
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      dsimp [D]
      split_ifs with hx1 hx2 hxz hi₁ hi₂'
      · rw [← hD₁_range i]; exact Set.mem_range_self x
      · rw [← hD₂_range i]; exact Set.mem_range_self x
      · subst hi₁; rw [← hA i]; exact Set.mem_range_self w₁
      · subst hi₂'; rw [← hA i]; exact Set.mem_range_self w₂
      · rw [← hA i]; exact Set.mem_range_self z_a
      · rw [← hA i]; exact Set.mem_range_self x
    · intro hy
      rw [← hA i] at hy
      obtain ⟨x, rfl⟩ := hy
      by_cases hi₁ : i = i_a
      · subst hi₁
        have h1 := hD₁_img_zU₁ rfl
        have h2 := hD₂_img_U₂ hi₂.symm
        by_cases hxz1 : x ∈ insert z_a U₁
        · have hm : A i x ∈ D₁ i '' ((insert z_a U₁ : Finset (Fin n)) : Set (Fin n)) := by
            rw [h1]; exact ⟨x, hxz1, rfl⟩
          obtain ⟨u, hu, huEq⟩ := hm
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu1
          · exact ⟨u, by simp [D, hza_not_U₁, hza_not_U₂, ← huEq, hD₁_t]⟩
          · exact ⟨u, by simp [D, hu1, huEq]⟩
        · have hxz : x ≠ z_a := fun h => hxz1 (h ▸ Finset.mem_insert_self z_a U₁)
          have hx1 : x ∉ U₁ := fun h => hxz1 (Finset.mem_insert_of_mem h)
          by_cases hx2 : x ∈ U₂
          · have hm : A i x ∈ D₂ i '' (U₂ : Set (Fin n)) := by rw [h2]; exact ⟨x, hx2, rfl⟩
            obtain ⟨u, hu2, huEq⟩ := hm
            have hu_not1 : u ∉ U₁ := Finset.disjoint_right.mp hU₁₂_disj (Finset.mem_coe.mp hu2)
            exact ⟨u, by simp [D, hu_not1, Finset.mem_coe.mp hu2, huEq]⟩
          · exact ⟨x, by simp [D, hx1, hx2, hxz]⟩
      · by_cases hi₂' : i = i₂
        · subst hi₂'
          have h1 := hD₁_img_U₁ hi₂
          have h2 := hD₂_img_zU₂ rfl
          by_cases hxz2 : x ∈ insert z_a U₂
          · have hm : A i x ∈ D₂ i '' ((insert z_a U₂ : Finset (Fin n)) : Set (Fin n)) := by
              rw [h2]; exact ⟨x, hxz2, rfl⟩
            obtain ⟨u, hu, huEq⟩ := hm
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu2
            · exact ⟨u, by simp [D, hza_not_U₁, hza_not_U₂, hi₁, ← huEq, hD₂_t]⟩
            · have hu_not1 : u ∉ U₁ := Finset.disjoint_right.mp hU₁₂_disj hu2
              exact ⟨u, by simp [D, hu_not1, hu2, huEq]⟩
          · have hxz : x ≠ z_a := fun h => hxz2 (h ▸ Finset.mem_insert_self z_a U₂)
            have hx2 : x ∉ U₂ := fun h => hxz2 (Finset.mem_insert_of_mem h)
            by_cases hx1 : x ∈ U₁
            · have hm : A i x ∈ D₁ i '' (U₁ : Set (Fin n)) := by rw [h1]; exact ⟨x, hx1, rfl⟩
              obtain ⟨u, hu1, huEq⟩ := hm
              exact ⟨u, by simp [D, Finset.mem_coe.mp hu1, huEq]⟩
            · exact ⟨x, by simp [D, hx1, hx2, hxz]⟩
        · have h1 := hD₁_img_U₁ hi₁
          have h2 := hD₂_img_U₂ hi₂'
          by_cases hx1 : x ∈ U₁
          · have hm : A i x ∈ D₁ i '' (U₁ : Set (Fin n)) := by rw [h1]; exact ⟨x, hx1, rfl⟩
            obtain ⟨u, hu1, huEq⟩ := hm
            exact ⟨u, by simp [D, Finset.mem_coe.mp hu1, huEq]⟩
          · by_cases hx2 : x ∈ U₂
            · have hm : A i x ∈ D₂ i '' (U₂ : Set (Fin n)) := by rw [h2]; exact ⟨x, hx2, rfl⟩
              obtain ⟨u, hu2, huEq⟩ := hm
              have hu_not1 : u ∉ U₁ := Finset.disjoint_right.mp hU₁₂_disj (Finset.mem_coe.mp hu2)
              exact ⟨u, by simp [D, hu_not1, Finset.mem_coe.mp hu2, huEq]⟩
            · by_cases hxz : x = z_a
              · subst hxz
                exact ⟨x, by simp [D, hza_not_U₁, hza_not_U₂, hi₁, hi₂']⟩
              · exact ⟨x, by simp [D, hx1, hx2, hxz]⟩
  · intro z
    by_cases hz1 : z ∈ U₁
    · have hcol : (fun i => D i z) = (fun i => D₁ i z) := by funext i; simp [D, hz1]
      rw [hcol]; exact hD₁_ind z hz1
    · by_cases hz2 : z ∈ U₂
      · have hcol : (fun i => D i z) = (fun i => D₂ i z) := by funext i; simp [D, hz1, hz2]
        rw [hcol]; exact hD₂_ind z hz2
      · by_cases hza : z = z_a
        · subst hza
          have hcol : (fun i => D i z) =
              (fun i => if i = i_a then A i_a w₁ else if i = i₂ then A i₂ w₂ else A i z) := by
            funext i; simp [D, hza_not_U₁, hza_not_U₂]
          rwa [hcol]
        · have hcol : (fun i => D i z) = (fun i => A i z) := by
            funext i; simp [D, hz1, hz2, hza]
          rw [hcol]; exact haux_ind z hza

end RotaR3H2Proof


/-!
# Part 2: Level-Zero Four-Hyperplane Bound and Unified Two-Refresh Column Restoration
-/

namespace RotaR3H2Proof

open Set

/- ### Active Column Slices and Single/Double Replacement Matroid Lemmas -/

def colMinus {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ) (z r : Fin n) : Set ℕ :=
  S_plus ∩ (((Finset.univ.erase r).image (fun i => A i z) : Finset ℕ) : Set ℕ)

def colMinus2 {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ) (z r₁ r₂ : Fin n) : Set ℕ :=
  S_plus ∩ ((((Finset.univ.erase r₁).erase r₂).image (fun i => A i z) : Finset ℕ) : Set ℕ)

lemma colMinus_subset_col {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ) (z r : Fin n) :
    colMinus A S_plus z r ⊆ S_plus ∩ Set.range (fun i => A i z) := by
  rintro x ⟨hxS, hxI⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
  exact ⟨hxS, Set.mem_range_self i⟩

lemma colMinus2_subset_left {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ) (z r₁ r₂ : Fin n) :
    colMinus2 A S_plus z r₁ r₂ ⊆ colMinus A S_plus z r₁ := by
  rintro x ⟨hxS, hxI⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
  exact ⟨hxS, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hi))⟩

lemma colMinus2_subset_right {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ) (z r₁ r₂ : Fin n) :
    colMinus2 A S_plus z r₁ r₂ ⊆ colMinus A S_plus z r₂ := by
  rintro x ⟨hxS, hxI⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
  have hir₂ : i ≠ r₂ := Finset.ne_of_mem_erase hi
  exact ⟨hxS, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hir₂, Finset.mem_univ i⟩))⟩

lemma eRk_closure_colMinus_lt {M : Matroid ℕ} {n : ℕ} (hn : 1 ≤ n) (hrank : M.eRank = n)
    (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ) (z r : Fin n) :
    (M.eRk (M.closure (colMinus A S_plus z r))).toNat < n := by
  rw [eRk_toNat_closure]
  let W : Finset ℕ := (Finset.univ.erase r).image (fun i => A i z)
  have hsub : colMinus A S_plus z r ⊆ (W : Set ℕ) := Set.inter_subset_right
  have h1 : (M.eRk (colMinus A S_plus z r)).toNat ≤ W.card :=
    (eRk_toNat_mono hrank hsub).trans (eRk_toNat_le_card_finset hrank W)
  have h2 : W.card ≤ (Finset.univ.erase r).card := Finset.card_image_le
  have h3 : (Finset.univ.erase r).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
  omega

lemma range_replace_one_of_mem {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ)
    (z i₀ : Fin n) {e : ℕ} (heS : e ∈ S_plus) :
    S_plus ∩ Set.range (fun i => if i = i₀ then e else A i z) =
      insert e (colMinus A S_plus z i₀) := by
  ext x
  constructor
  · rintro ⟨hxS, i, rfl⟩
    dsimp at hxS ⊢
    by_cases hi : i = i₀
    · rw [hi, if_pos rfl]; exact Set.mem_insert e _
    · rw [if_neg hi] at hxS ⊢
      exact Set.mem_insert_of_mem e
        ⟨hxS, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))⟩
  · rintro (rfl | ⟨hxS, hxI⟩)
    · exact ⟨heS, i₀, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
      exact ⟨hxS, i, by simp [Finset.ne_of_mem_erase hi]⟩

lemma range_replace_one_of_notMem {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ)
    (z i₀ : Fin n) {e : ℕ} (heS : e ∉ S_plus) :
    S_plus ∩ Set.range (fun i => if i = i₀ then e else A i z) =
      colMinus A S_plus z i₀ := by
  ext x
  constructor
  · rintro ⟨hxS, i, rfl⟩
    dsimp at hxS ⊢
    by_cases hi : i = i₀
    · rw [hi, if_pos rfl] at hxS; exact False.elim (heS hxS)
    · rw [if_neg hi] at hxS ⊢
      exact ⟨hxS, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))⟩
  · rintro ⟨hxS, hxI⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
    exact ⟨hxS, i, by simp [Finset.ne_of_mem_erase hi]⟩

lemma not_indep_replace_one_imp {M : Matroid ℕ} {n : ℕ}
    {A : Fin n → Fin n → ℕ} {S_plus : Set ℕ} {z i₀ : Fin n}
    (hcol_ind : M.Indep (S_plus ∩ Set.range fun i => A i z))
    {e : ℕ} (heE : e ∈ M.E)
    (hnot : ¬ M.Indep (S_plus ∩ Set.range fun i => if i = i₀ then e else A i z)) :
    e ∈ S_plus ∧ e ∈ M.closure (colMinus A S_plus z i₀) := by
  have hI : M.Indep (colMinus A S_plus z i₀) := hcol_ind.subset (colMinus_subset_col A S_plus z i₀)
  by_cases heS : e ∈ S_plus
  · rw [range_replace_one_of_mem A S_plus z i₀ heS] at hnot
    refine ⟨heS, ?_⟩
    rw [hI.mem_closure_iff']
    exact ⟨heE, fun hi => False.elim (hnot hi)⟩
  · rw [range_replace_one_of_notMem A S_plus z i₀ heS] at hnot
    exact False.elim (hnot hI)

lemma range_replace_two_of_mem {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ)
    (z i₀ j : Fin n) (hij : j ≠ i₀) {e₁ e₂ : ℕ} (he₁S : e₁ ∈ S_plus) (he₂S : e₂ ∈ S_plus) :
    S_plus ∩ Set.range (fun i => if i = i₀ then e₁ else if i = j then e₂ else A i z) =
      insert e₂ (insert e₁ (colMinus2 A S_plus z i₀ j)) := by
  ext x
  constructor
  · rintro ⟨hxS, i, rfl⟩
    dsimp at hxS ⊢
    by_cases hi₀ : i = i₀
    · rw [if_pos hi₀]
      exact Set.mem_insert_of_mem e₂ (Set.mem_insert e₁ _)
    · by_cases hij' : i = j
      · rw [if_neg hi₀, if_pos hij']
        exact Set.mem_insert e₂ _
      · rw [if_neg hi₀, if_neg hij'] at hxS ⊢
        exact Set.mem_insert_of_mem e₂ (Set.mem_insert_of_mem e₁
          ⟨hxS, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hij', Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i⟩⟩))⟩)
  · rintro (rfl | rfl | ⟨hxS, hxI⟩)
    · exact ⟨he₂S, j, by simp [hij]⟩
    · exact ⟨he₁S, i₀, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
      have hij' : i ≠ j := Finset.ne_of_mem_erase hi
      have hi₀ : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      exact ⟨hxS, i, by simp [hi₀, hij']⟩

lemma range_replace_two_of_notMem {n : ℕ} (A : Fin n → Fin n → ℕ) (S_plus : Set ℕ)
    (z i₀ j : Fin n) (_hij : j ≠ i₀) {e₁ e₂ : ℕ} (he₁S : e₁ ∈ S_plus) (he₂S : e₂ ∉ S_plus) :
    S_plus ∩ Set.range (fun i => if i = i₀ then e₁ else if i = j then e₂ else A i z) =
      insert e₁ (colMinus2 A S_plus z i₀ j) := by
  ext x
  constructor
  · rintro ⟨hxS, i, rfl⟩
    dsimp at hxS ⊢
    by_cases hi₀ : i = i₀
    · rw [if_pos hi₀]
      exact Set.mem_insert e₁ _
    · by_cases hij' : i = j
      · rw [if_neg hi₀, if_pos hij'] at hxS
        exact False.elim (he₂S hxS)
      · rw [if_neg hi₀, if_neg hij'] at hxS ⊢
        exact Set.mem_insert_of_mem e₁
          ⟨hxS, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hij', Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i⟩⟩))⟩
  · rintro (rfl | ⟨hxS, hxI⟩)
    · exact ⟨he₁S, i₀, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
      have hij' : i ≠ j := Finset.ne_of_mem_erase hi
      have hi₀ : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      exact ⟨hxS, i, by simp [hi₀, hij']⟩

/-- Core 2-row replacement test in column `z`: if `e₁ ∈ S_plus ∩ M.closure (colMinus z i₀)`,
`e₁ ∉ colMinus z i₀`, and replacing row `i₀` by `e₁` and row `j ≠ i₀` by `e₂` fails to be
`(S_plus)`-independent, then either `e₁ ∈ M.closure (colMinus z j)` or `e₂ ∈ M.closure (colMinus z i₀)`. -/
lemma not_indep_replace_two_imp {M : Matroid ℕ} {n : ℕ}
    {A : Fin n → Fin n → ℕ} {S_plus : Set ℕ} {z i₀ j : Fin n} (hij : j ≠ i₀)
    (hcol_ind : M.Indep (S_plus ∩ Set.range fun i => A i z))
    (hAjzE : A j z ∈ M.E)
    {e₁ e₂ : ℕ} (he₁E : e₁ ∈ M.E) (he₂E : e₂ ∈ M.E)
    (he₁S : e₁ ∈ S_plus)
    (he₁_not : e₁ ∉ colMinus A S_plus z i₀)
    (he₁_cl : e₁ ∈ M.closure (colMinus A S_plus z i₀))
    (hnot : ¬ M.Indep (S_plus ∩ Set.range fun i =>
      if i = i₀ then e₁ else if i = j then e₂ else A i z)) :
    e₁ ∈ M.closure (colMinus A S_plus z j) ∨ e₂ ∈ M.closure (colMinus A S_plus z i₀) := by
  let I₀ : Set ℕ := colMinus A S_plus z i₀
  let I₂ : Set ℕ := colMinus2 A S_plus z i₀ j
  have hI₀_ind : M.Indep I₀ := hcol_ind.subset (colMinus_subset_col A S_plus z i₀)
  have hI₂_ind : M.Indep I₂ := hI₀_ind.subset (colMinus2_subset_left A S_plus z i₀ j)
  have hnot_e₁_I₀ : ¬ M.Indep (insert e₁ I₀) := by
    intro hi
    have hmem : e₁ ∈ I₀ := (hI₀_ind.mem_closure_iff'.mp he₁_cl).2 hi
    exact he₁_not hmem
  by_cases hJ₁_ind : M.Indep (insert e₁ I₂)
  · right
    -- In this case `A j z ∈ S_plus` (otherwise `I₂ = I₀`, contradicting `hnot_e₁_I₀`) and
    -- `M.closure (insert e₁ I₂) = M.closure I₀`!
    have hAjz_S : A j z ∈ S_plus := by
      by_contra hnotS
      have hEq : I₂ = I₀ := by
        apply Set.Subset.antisymm (colMinus2_subset_left A S_plus z i₀ j)
        rintro x ⟨hxS, hxI⟩
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
        have hrj : r ≠ j := fun h => hnotS (h ▸ hxS)
        exact ⟨hxS, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hrj, hr⟩))⟩
      rw [hEq] at hJ₁_ind
      exact hnot_e₁_I₀ hJ₁_ind
    have hI₀_eq : I₀ = insert (A j z) I₂ := by
      apply Set.Subset.antisymm
      · rintro x ⟨hxS, hxI⟩
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
        by_cases hrj : r = j
        · subst hrj; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨hxS,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hrj, hr⟩))⟩
      · refine Set.insert_subset ?_ (colMinus2_subset_left A S_plus z i₀ j)
        exact ⟨hAjz_S, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩))⟩
    have hins_eq : insert (A j z) (insert e₁ I₂) = insert e₁ I₀ := by
      rw [hI₀_eq, Set.insert_comm]
    have hAjz_cl : A j z ∈ M.closure (insert e₁ I₂) := by
      rw [hJ₁_ind.mem_closure_iff']
      refine ⟨hAjzE, fun hi => ?_⟩
      rw [hins_eq] at hi
      exact False.elim (hnot_e₁_I₀ hi)
    have hcl_eq : M.closure (insert e₁ I₂) = M.closure I₀ := by
      calc M.closure (insert e₁ I₂)
          = M.closure (insert (A j z) (insert e₁ I₂)) := (M.closure_insert_eq_of_mem_closure hAjz_cl).symm
        _ = M.closure (insert e₁ I₀) := by rw [hins_eq]
        _ = M.closure I₀ := M.closure_insert_eq_of_mem_closure he₁_cl
    by_cases he₂S : e₂ ∈ S_plus
    · rw [range_replace_two_of_mem A S_plus z i₀ j hij he₁S he₂S] at hnot
      rw [← hcl_eq, hJ₁_ind.mem_closure_iff']
      exact ⟨he₂E, fun hi => False.elim (hnot hi)⟩
    · rw [range_replace_two_of_notMem A S_plus z i₀ j hij he₁S he₂S] at hnot
      exact False.elim (hnot hJ₁_ind)
  · left
    have he₁_cl2 : e₁ ∈ M.closure I₂ := by
      rw [hI₂_ind.mem_closure_iff']
      exact ⟨he₁E, fun hi => False.elim (hJ₁_ind hi)⟩
    exact M.closure_mono (colMinus2_subset_right A S_plus z i₀ j) he₁_cl2

/- ### Level-Zero 5-Tuple Hyperplane Bound & First-Moment Column Bounds -/

lemma card_five_tuples_one_test_le {M : Matroid ℕ} {n : ℕ} (hn : 1 ≤ n) (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    (hcap : ∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n → 1000 * T.ncard ≤ n ^ 2)
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    (S_plus : Set ℕ)
    (colSel rowFlatSel : Fin n × Fin n × Fin n → Fin n)
    (T5 : Finset ((Fin n × Fin n × Fin n) × (Fin n × Fin n)))
    (hT5 : ∀ q ∈ T5, A q.2.1 q.2.2 ∈ M.closure (colMinus A S_plus (colSel q.1) (rowFlatSel q.1))) :
    1000 * T5.card ≤ n ^ 5 := by
  classical
  -- Fiber `T5` over `q.1 : Fin n × Fin n × Fin n`!
  have hfib_eq : T5.card = ∑ a : Fin n × Fin n × Fin n,
      (Finset.univ.filter (fun p : Fin n × Fin n => (a, p) ∈ T5)).card := by
    have hbij : T5 = (Finset.univ.sigma fun a : Fin n × Fin n × Fin n =>
        Finset.univ.filter (fun p : Fin n × Fin n => (a, p) ∈ T5)).map
      ⟨fun s => (s.1, s.2), fun s₁ s₂ h => by
        rcases s₁ with ⟨a₁, b₁⟩
        rcases s₂ with ⟨a₂, b₂⟩
        cases h
        rfl⟩ := by
      ext ⟨a, p⟩
      simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hmem
        exact ⟨⟨a, p⟩, hmem, rfl⟩
      · rintro ⟨⟨a', p'⟩, hmem, hEq⟩
        cases hEq; exact hmem
    conv_lhs => rw [hbij]
    rw [Finset.card_map, Finset.card_sigma]
  rw [hfib_eq, Finset.mul_sum]
  have hbound : ∀ a : Fin n × Fin n × Fin n,
      1000 * (Finset.univ.filter (fun p : Fin n × Fin n => (a, p) ∈ T5)).card ≤ n ^ 2 := by
    intro a
    refine card_cells_in_nonspanning_le hrank hB hD hcap hA
      (eRk_closure_colMinus_lt hn hrank A S_plus (colSel a) (rowFlatSel a)) _ ?_
    intro p hp
    exact hT5 (a, p) (Finset.mem_filter.mp hp).2
  calc ∑ a : Fin n × Fin n × Fin n,
        1000 * (Finset.univ.filter (fun p : Fin n × Fin n => (a, p) ∈ T5)).card
      ≤ ∑ _a : Fin n × Fin n × Fin n, n ^ 2 := Finset.sum_le_sum fun a _ => hbound a
    _ = (Fintype.card (Fin n × Fin n × Fin n)) * n ^ 2 := by simp
    _ = n ^ 5 := by
        simp [Fintype.card_prod, Fintype.card_fin]
        ring

private lemma nested_triple_sum_lower_bound {α : Type*}
    (S1 : Finset α) (S2 : α → Finset α) (S3 : α → α → Finset α) (S4 : α → α → Finset α)
    {n c3 c4 total_card : ℕ} {q1 q2 : ℚ}
    (_hn : (0 : ℚ) ≤ (n : ℚ)) (hq2 : 0 ≤ q2)
    (htotal : total_card = ∑ v ∈ S1, ∑ z ∈ S2 v, ∑ w ∈ S3 v z, (S4 z w).card)
    (h4 : ∀ z w, c4 * n ≤ 1000 * (S4 z w).card)
    (h3 : ∀ v ∈ S1, ∀ z ∈ S2 v, c3 * n ≤ 1000 * (S3 v z).card)
    (h2 : ∀ v ∈ S1, (n : ℚ) * q2 ≤ 1000 * ((S2 v).card : ℚ))
    (h1 : (n : ℚ) * q1 ≤ 1000 * (S1.card : ℚ)) :
    (c4 : ℚ) * (c3 : ℚ) * q1 * q2 * (n : ℚ) ^ 4 ≤ 1000 ^ 4 * (total_card : ℚ) := by
  have step1 : ∀ v ∈ S1, ∀ z ∈ S2 v,
      (c4 * n) * (c3 * n) ≤ 1000 * 1000 * ∑ w ∈ S3 v z, (S4 z w).card := by
    intro v hv z hz
    have hs : ∑ _w ∈ S3 v z, c4 * n ≤ ∑ w ∈ S3 v z, 1000 * (S4 z w).card :=
      Finset.sum_le_sum fun w _ => h4 z w
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hs
    calc (c4 * n) * (c3 * n)
        ≤ (c4 * n) * (1000 * (S3 v z).card) := Nat.mul_le_mul_left _ (h3 v hv z hz)
      _ = 1000 * ((S3 v z).card * (c4 * n)) := by ring
      _ ≤ 1000 * (1000 * ∑ w ∈ S3 v z, (S4 z w).card) := Nat.mul_le_mul_left 1000 hs
      _ = 1000 * 1000 * ∑ w ∈ S3 v z, (S4 z w).card := by ring
  have step2 : ∀ v ∈ S1,
      (c4 : ℚ) * (c3 : ℚ) * q2 * (n : ℚ) ^ 3 ≤
        1000 ^ 3 * (∑ z ∈ S2 v, ∑ w ∈ S3 v z, ((S4 z w).card : ℚ)) := by
    intro v hv
    have hs : ∑ _z ∈ S2 v, (c4 : ℚ) * (c3 : ℚ) * (n : ℚ) ^ 2 ≤
        ∑ z ∈ S2 v, 1000 ^ 2 * (∑ w ∈ S3 v z, ((S4 z w).card : ℚ)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hq := Nat.cast_le (α := ℚ).mpr (step1 v hv z hz)
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hq
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
    have hmul := mul_le_mul_of_nonneg_right (h2 v hv)
      (show (0 : ℚ) ≤ (c4 : ℚ) * (c3 : ℚ) * (n : ℚ) ^ 2 by positivity)
    have hs1000 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℚ) ≤ 1000)
    linarith
  have hs : ∑ _v ∈ S1, (c4 : ℚ) * (c3 : ℚ) * q2 * (n : ℚ) ^ 3 ≤
      ∑ v ∈ S1, 1000 ^ 3 * (∑ z ∈ S2 v, ∑ w ∈ S3 v z, ((S4 z w).card : ℚ)) :=
    Finset.sum_le_sum fun v hv => step2 v hv
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hcast : (total_card : ℚ) =
      ∑ v ∈ S1, ∑ z ∈ S2 v, ∑ w ∈ S3 v z, ((S4 z w).card : ℚ) := by
    rw [htotal]
    simp only [Nat.cast_sum]
  rw [hcast]
  have hmul := mul_le_mul_of_nonneg_right h1
    (show (0 : ℚ) ≤ (c4 : ℚ) * (c3 : ℚ) * q2 * (n : ℚ) ^ 3 by positivity)
  have hs1000 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℚ) ≤ 1000)
  linarith

set_option maxHeartbeats 400000 in
/-- Constructs the level-0 proportions `x, y : Fin n → ℚ` and regular-column counts `g, h : ℚ`
together with the explicit regular-column finsets `G151, G400` and all four level-0 inequalities
of `H2`. -/
lemma level_zero_construction
    {M : Matroid ℕ} {n j : ℕ} (hn : 10000 ≤ n) (_hsize : 10000 * (70 + 12 * j + 3) ≤ 73 * n)
    (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    (hcap : ∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n → 1000 * T.ncard ≤ n ^ 2)
    {F : Set ℕ} (hFX : F ⊆ ⋃ i, B i) (hF_rk : 40 * (M.eRk F).toNat ≤ n)
    {S : Set ℕ} (hFS : F ⊆ S)
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    (hcols : ∀ z, M.Indep (S ∩ Set.range fun i => A i z))
    {a : ℕ} {z_a : Fin n}
    (haux_ind : ∀ z, z ≠ z_a → M.Indep (insert a S ∩ Set.range fun i => A i z)) :
    ∃ (G151 G400 : Finset (Fin n)) (x y : Fin n → ℚ) (g h : ℚ),
      (∀ z ∈ G151, z ≠ z_a ∧
        ∀ Exc : Finset (Fin n),
          (∀ i ∈ Exc, A i z ∈ F ∨ Blocked M j B F S a A z_a 0 165 i z) →
          1000 * Exc.card ≤ 151 * n) ∧
      (∀ z ∈ G400, z ≠ z_a ∧
        ∀ Exc : Finset (Fin n),
          (∀ i ∈ Exc, A i z ∈ F ∨ Blocked M j B F S a A z_a 0 410 i z) →
          1000 * Exc.card ≤ 400 * n) ∧
      g = (1000 * (G151.card : ℚ)) / n ∧
      h = (1000 * (G400.card : ℚ)) / n ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ y i) ∧
      949 * (∑ i, (375 * x i * max 0 (y i - 165) +
        130 * (y i - x i) * max 0 (y i - 410))) ≤ 4000000000 * n ∧
      151 * (1000 - g) * n ≤ 1000 * (∑ i, x i) + 2100 * n ∧
      400 * (1000 - h) * n ≤ 1000 * (∑ i, y i) + 2100 * n := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnpos_Q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hglob_inj := (row_col_global_injective hrank hB hD hA).2.2
  let S_plus : Set ℕ := insert a S
  let E165 : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun v => v ≠ z_a ∧ A i v ∉ F ∧ Blocked M j B F S a A z_a 0 165 i v)
  let E410 : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun v => v ≠ z_a ∧ A i v ∉ F ∧ Blocked M j B F S a A z_a 0 410 i v)
  let Frow : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun v => A i v ∈ F)
  let Fcol : Fin n → Finset (Fin n) := fun z =>
    Finset.univ.filter (fun i => A i z ∈ F)
  have hE_sub : ∀ i, E165 i ⊆ E410 i := by
    intro i v hv
    rcases Finset.mem_filter.mp hv with ⟨_, hv1, hv2, hv3⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv1, hv2,
      blocked_mono_budget (by decide : 165 ≤ 410) hv3⟩
  have hFrow_card : ∀ i, 1000 * (Frow i).card ≤ 25 * n := by
    intro i
    have h1 : (Frow i).card ≤ (M.eRk F).toNat := by
      refine card_row_mem_closure_le hrank hB hD hA i F (Frow i) ?_
      intro w hw
      have hFE : F ⊆ M.E := hFX.trans (Set.iUnion_subset fun k => (hB k).subset_ground)
      exact M.subset_closure F hFE (Finset.mem_filter.mp hw).2
    omega
  have hFcol_card : ∀ z, 1000 * (Fcol z).card ≤ 25 * n := by
    intro z
    have h1 : (Fcol z).card ≤ (M.eRk F).toNat :=
      card_col_mem_F_le hrank hB hD hA hFS z (hcols z) (Fcol z)
        (fun r hr => (Finset.mem_filter.mp hr).2)
    omega
  let x : Fin n → ℚ := fun i =>
    max 0 ((1000 * ((E165 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ))
  let y : Fin n → ℚ := fun i =>
    max 0 ((1000 * ((E410 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ))
  let ExcSet165 : Fin n → Finset (Fin n) := fun z =>
    Finset.univ.filter (fun i => A i z ∈ F ∨ Blocked M j B F S a A z_a 0 165 i z)
  let ExcSet410 : Fin n → Finset (Fin n) := fun z =>
    Finset.univ.filter (fun i => A i z ∈ F ∨ Blocked M j B F S a A z_a 0 410 i z)
  let G151 : Finset (Fin n) :=
    Finset.univ.filter (fun z => z ≠ z_a ∧ 1000 * (ExcSet165 z).card ≤ 151 * n)
  let G400 : Finset (Fin n) :=
    Finset.univ.filter (fun z => z ≠ z_a ∧ 1000 * (ExcSet410 z).card ≤ 400 * n)
  let g : ℚ := (1000 * (G151.card : ℚ)) / (n : ℚ)
  let h : ℚ := (1000 * (G400.card : ℚ)) / (n : ℚ)
  have hnested : ∀ i, 0 ≤ x i ∧ x i ≤ y i := by
    intro i
    refine ⟨le_max_left _ _, max_le_max_left 0 ?_⟩
    have hcard : ((E165 i).card : ℚ) ≤ ((E410 i).card : ℚ) :=
      by exact_mod_cast Finset.card_le_card (hE_sub i)
    exact div_le_div_of_nonneg_right (by linarith) hnpos_Q.le
  -- First-moment bounds for `g` and `h`:
  have hF_sum_card : 1000 * (∑ i : Fin n, (Frow i).card) ≤ n ^ 2 := by
    let Fcells : Finset (Fin n × Fin n) := (Finset.univ.sigma Frow).map
      ⟨fun s => (s.1, s.2), fun s₁ s₂ h => by rcases s₁ with ⟨a₁, b₁⟩; rcases s₂ with ⟨a₂, b₂⟩; cases h; rfl⟩
    have hFcells_eq : Fcells.card = ∑ i : Fin n, (Frow i).card := by
      simp [Fcells, Finset.card_sigma]
    rw [← hFcells_eq]
    refine card_cells_in_nonspanning_le hrank hB hD hcap hA (W := F) (by omega) Fcells ?_
    intro p hp
    simp only [Fcells, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨i', v'⟩, hv', hEq⟩
    cases hEq
    exact (Finset.mem_filter.mp hv').2
  have hmarkov : ∀ (b_cut : ℕ) (hb_le : b_cut ≤ 400)
      (E_row : Fin n → Finset (Fin n))
      (Exc_col : Fin n → Finset (Fin n))
      (hExc_sub : ∀ z, z ≠ z_a → ∀ i ∈ Exc_col z, z ∈ E_row i ∨ z ∈ Frow i)
      (G_reg : Finset (Fin n))
      (hG_def : G_reg = Finset.univ.filter (fun z => z ≠ z_a ∧ 1000 * (Exc_col z).card ≤ b_cut * n))
      (q_row : Fin n → ℚ)
      (hq_def : ∀ i, q_row i = max 0 ((1000 * ((E_row i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ))),
      (b_cut : ℚ) * (1000 - (1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (n : ℚ) ≤
        1000 * (∑ i, q_row i) + 2100 * (n : ℚ) := by
    intro b_cut hb_le E_row Exc_col hExc_sub G_reg hG_def q_row hq_def
    let IrregAux : Finset (Fin n) := (Finset.univ.erase z_a) \ G_reg
    have hG_sub_er : G_reg ⊆ Finset.univ.erase z_a := by
      intro z hz
      rw [hG_def] at hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.1, Finset.mem_univ z⟩
    have hIrreg_card : IrregAux.card + G_reg.card = n - 1 := by
      have hc := Finset.card_sdiff_add_card_eq_card hG_sub_er
      rw [Finset.card_erase_of_mem (Finset.mem_univ z_a), Finset.card_fin] at hc
      exact hc
    have hsum_irreg : b_cut * n * IrregAux.card ≤ 1000 * ∑ z ∈ Finset.univ.erase z_a, (Exc_col z).card := by
      have h1 : ∑ z ∈ IrregAux, b_cut * n ≤ ∑ z ∈ IrregAux, 1000 * (Exc_col z).card := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hza : z ≠ z_a := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hz).1
        have hnotG : z ∉ G_reg := (Finset.mem_sdiff.mp hz).2
        rw [hG_def, Finset.mem_filter] at hnotG
        by_contra hlt
        exact hnotG ⟨Finset.mem_univ z, hza, by omega⟩
      have h2 : ∑ z ∈ IrregAux, (Exc_col z).card ≤
          ∑ z ∈ Finset.univ.erase z_a, (Exc_col z).card :=
        Finset.sum_le_sum_of_subset Finset.sdiff_subset
      rw [Finset.sum_const, smul_eq_mul, mul_comm IrregAux.card] at h1
      exact h1.trans ((Finset.mul_sum _ _ _).symm.le.trans (Nat.mul_le_mul_left 1000 h2))
    have hcol_to_row : ∑ z ∈ Finset.univ.erase z_a, (Exc_col z).card ≤
        ∑ i : Fin n, ((E_row i).card + (Frow i).card) := by
      -- Double-count pairs `(i, z)` with `z ≠ z_a` and `i ∈ Exc_col z`!
      have hswap : ∑ z ∈ Finset.univ.erase z_a, (Exc_col z).card =
          ∑ i : Fin n, ((Finset.univ.erase z_a).filter (fun z => i ∈ Exc_col z)).card := by
        have h1 : ∀ z : Fin n, (Exc_col z).card = ∑ i : Fin n, if i ∈ Exc_col z then 1 else 0 := by
          intro z
          rw [← Finset.card_filter, Finset.filter_univ_mem]
        calc ∑ z ∈ Finset.univ.erase z_a, (Exc_col z).card
            = ∑ z ∈ Finset.univ.erase z_a, ∑ i : Fin n, (if i ∈ Exc_col z then 1 else 0) :=
                Finset.sum_congr rfl fun z _ => h1 z
          _ = ∑ i : Fin n, ∑ z ∈ Finset.univ.erase z_a, (if i ∈ Exc_col z then 1 else 0) :=
                Finset.sum_comm
          _ = ∑ i : Fin n, ((Finset.univ.erase z_a).filter (fun z => i ∈ Exc_col z)).card :=
                Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
      rw [hswap]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsub_i : (Finset.univ.erase z_a).filter (fun z => i ∈ Exc_col z) ⊆ E_row i ∪ Frow i := by
        intro z hz
        have hza : z ≠ z_a := Finset.ne_of_mem_erase (Finset.mem_filter.mp hz).1
        have hiExc : i ∈ Exc_col z := (Finset.mem_filter.mp hz).2
        rcases hExc_sub z hza i hiExc with hzE | hzF
        · exact Finset.mem_union_left _ hzE
        · exact Finset.mem_union_right _ hzF
      exact (Finset.card_le_card hsub_i).trans (Finset.card_union_le _ _)
    -- Combine into `ℕ` inequality, then cast to `ℚ`:
    have hrow_Q : ∀ i : Fin n,
        1000 * (((E_row i).card : ℚ) + ((Frow i).card : ℚ)) ≤
          (n : ℚ) * q_row i + 2000 * ((Frow i).card : ℚ) := by
      intro i
      rw [hq_def i]
      have hle_max : (1000 * ((E_row i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ) ≤
          max 0 ((1000 * ((E_row i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) :=
        le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle_max hnpos_Q.le
      rw [mul_div_cancel₀ _ hnpos_Q.ne'] at hmul
      linarith
    have hsum_row_Q : 1000 * (∑ i : Fin n, (((E_row i).card : ℚ) + ((Frow i).card : ℚ))) ≤
        (n : ℚ) * (∑ i : Fin n, q_row i) + 2000 * (∑ i : Fin n, ((Frow i).card : ℚ)) := by
      calc 1000 * (∑ i : Fin n, (((E_row i).card : ℚ) + ((Frow i).card : ℚ)))
          = ∑ i : Fin n, 1000 * (((E_row i).card : ℚ) + ((Frow i).card : ℚ)) := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin n, ((n : ℚ) * q_row i + 2000 * ((Frow i).card : ℚ)) :=
            Finset.sum_le_sum fun i _ => hrow_Q i
        _ = (n : ℚ) * (∑ i : Fin n, q_row i) + 2000 * (∑ i : Fin n, ((Frow i).card : ℚ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hF_Q : 1000 * (∑ i : Fin n, ((Frow i).card : ℚ)) ≤ (n : ℚ) ^ 2 := by
      exact_mod_cast hF_sum_card
    have hirreg_Q : (b_cut : ℚ) * (n : ℚ) * (IrregAux.card : ℚ) ≤
        1000 * (∑ i : Fin n, (((E_row i).card : ℚ) + ((Frow i).card : ℚ))) := by
      have hnat : b_cut * n * IrregAux.card ≤ 1000 * ∑ i : Fin n, ((E_row i).card + (Frow i).card) :=
        hsum_irreg.trans (Nat.mul_le_mul_left 1000 hcol_to_row)
      exact_mod_cast hnat
    have hcard_Q : (IrregAux.card : ℚ) + (G_reg.card : ℚ) = (n : ℚ) - 1 := by
      have hnat : IrregAux.card + G_reg.card + 1 = n := by omega
      have hq : (IrregAux.card : ℚ) + (G_reg.card : ℚ) + 1 = (n : ℚ) := by exact_mod_cast hnat
      linarith
    have hlhs_eq : (b_cut : ℚ) * (1000 - (1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (n : ℚ) =
        1000 * ((b_cut : ℚ) * ((IrregAux.card : ℚ) + 1)) := by
      have hn_ne : (n : ℚ) ≠ 0 := hnpos_Q.ne'
      field_simp [hn_ne]
      nlinarith [hcard_Q]
    have hb_Q : (b_cut : ℚ) ≤ 400 := by exact_mod_cast hb_le
    have hn10000_Q : (10000 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    -- Divide `1000 * (b_cut * n * IrregAux.card) + 1000 * b_cut * n` by `n`!
    have hmain_mul : (n : ℚ) * ((b_cut : ℚ) * (1000 - (1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (n : ℚ)) ≤
        (n : ℚ) * (1000 * (∑ i, q_row i) + 2100 * (n : ℚ)) := by
      rw [hlhs_eq]
      nlinarith [hirreg_Q, hsum_row_Q, hF_Q, hb_Q, hn10000_Q]
    exact le_of_mul_le_mul_left hmain_mul hnpos_Q
  have hthin : 151 * (1000 - g) * (n : ℚ) ≤ 1000 * (∑ i, x i) + 2100 * (n : ℚ) := by
    refine hmarkov 151 (by decide) E165 ExcSet165 ?_ G151 rfl x (fun _ => rfl)
    intro z hza i hi
    rcases (Finset.mem_filter.mp hi).2 with hF | hblk
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hF⟩)
    · by_cases hF' : A i z ∈ F
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hF'⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hza, hF', hblk⟩)
  have hthick : 400 * (1000 - h) * (n : ℚ) ≤ 1000 * (∑ i, y i) + 2100 * (n : ℚ) := by
    refine hmarkov 400 (by decide) E410 ExcSet410 ?_ G400 rfl y (fun _ => rfl)
    intro z hza i hi
    rcases (Finset.mem_filter.mp hi).2 with hF | hblk
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hF⟩)
    · by_cases hF' : A i z ∈ F
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hF'⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hza, hF', hblk⟩)
  -- Joint 5-tuple bound:
  -- Define the 4 bad 5-tuple sets `Bad1, Bad2, Bad3, Bad4 ⊆ Fin n × Fin n × Fin n × Fin n × Fin n`!
  let Tup5 := Fin n × Fin n × Fin n × Fin n × Fin n
  let Bad5 : Finset Tup5 := Finset.univ.filter fun t =>
    let i := t.1; let v := t.2.1; let z := t.2.2.1; let w := t.2.2.2.1; let r := t.2.2.2.2
    A i v ∈ M.closure (colMinus A S_plus z r) ∨
    A r w ∈ M.closure (colMinus A S_plus z i) ∨
    A i z ∈ M.closure (colMinus A S_plus w r) ∨
    A r z ∈ M.closure (colMinus A S_plus w i)
  have hBad5_card : 1000 * Bad5.card ≤ 4 * n ^ 5 := by
    let B1 : Finset Tup5 := Finset.univ.filter fun t =>
      A t.1 t.2.1 ∈ M.closure (colMinus A S_plus t.2.2.1 t.2.2.2.2)
    let B2 : Finset Tup5 := Finset.univ.filter fun t =>
      A t.2.2.2.2 t.2.2.2.1 ∈ M.closure (colMinus A S_plus t.2.2.1 t.1)
    let B3 : Finset Tup5 := Finset.univ.filter fun t =>
      A t.1 t.2.2.1 ∈ M.closure (colMinus A S_plus t.2.2.2.1 t.2.2.2.2)
    let B4 : Finset Tup5 := Finset.univ.filter fun t =>
      A t.2.2.2.2 t.2.2.1 ∈ M.closure (colMinus A S_plus t.2.2.2.1 t.1)
    have hsub : Bad5 ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with h1 | h2 | h3 | h4
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h2⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h3⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h4⟩)
    -- Map each `B_k` injectively into `(Fin n × Fin n × Fin n) × (Fin n × Fin n)`!
    let e1 : Tup5 ↪ (Fin n × Fin n × Fin n) × (Fin n × Fin n) :=
      ⟨fun t => ((t.2.2.1, t.2.2.2.1, t.2.2.2.2), (t.1, t.2.1)),
       fun t₁ t₂ h => by rcases t₁ with ⟨a1, b1, c1, d1, f1⟩; rcases t₂ with ⟨a2, b2, c2, d2, f2⟩; cases h; rfl⟩
    let e2 : Tup5 ↪ (Fin n × Fin n × Fin n) × (Fin n × Fin n) :=
      ⟨fun t => ((t.1, t.2.1, t.2.2.1), (t.2.2.2.2, t.2.2.2.1)),
       fun t₁ t₂ h => by rcases t₁ with ⟨a1, b1, c1, d1, f1⟩; rcases t₂ with ⟨a2, b2, c2, d2, f2⟩; cases h; rfl⟩
    let e3 : Tup5 ↪ (Fin n × Fin n × Fin n) × (Fin n × Fin n) :=
      ⟨fun t => ((t.2.1, t.2.2.2.1, t.2.2.2.2), (t.1, t.2.2.1)),
       fun t₁ t₂ h => by rcases t₁ with ⟨a1, b1, c1, d1, f1⟩; rcases t₂ with ⟨a2, b2, c2, d2, f2⟩; cases h; rfl⟩
    let e4 : Tup5 ↪ (Fin n × Fin n × Fin n) × (Fin n × Fin n) :=
      ⟨fun t => ((t.1, t.2.1, t.2.2.2.1), (t.2.2.2.2, t.2.2.1)),
       fun t₁ t₂ h => by rcases t₁ with ⟨a1, b1, c1, d1, f1⟩; rcases t₂ with ⟨a2, b2, c2, d2, f2⟩; cases h; rfl⟩
    have hc1 : 1000 * B1.card ≤ n ^ 5 := by
      rw [← Finset.card_map e1]
      refine card_five_tuples_one_test_le hn1 hrank hB hD hcap hA S_plus
        (fun a => a.1) (fun a => a.2.2) (B1.map e1) ?_
      intro q hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hq
      exact (Finset.mem_filter.mp ht).2
    have hc2 : 1000 * B2.card ≤ n ^ 5 := by
      rw [← Finset.card_map e2]
      refine card_five_tuples_one_test_le hn1 hrank hB hD hcap hA S_plus
        (fun a => a.2.2) (fun a => a.1) (B2.map e2) ?_
      intro q hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hq
      exact (Finset.mem_filter.mp ht).2
    have hc3 : 1000 * B3.card ≤ n ^ 5 := by
      rw [← Finset.card_map e3]
      refine card_five_tuples_one_test_le hn1 hrank hB hD hcap hA S_plus
        (fun a => a.2.1) (fun a => a.2.2) (B3.map e3) ?_
      intro q hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hq
      exact (Finset.mem_filter.mp ht).2
    have hc4 : 1000 * B4.card ≤ n ^ 5 := by
      rw [← Finset.card_map e4]
      refine card_five_tuples_one_test_le hn1 hrank hB hD hcap hA S_plus
        (fun a => a.2.2) (fun a => a.1) (B4.map e4) ?_
      intro q hq
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hq
      exact (Finset.mem_filter.mp ht).2
    have hu_card : Bad5.card ≤ B1.card + B2.card + B3.card + B4.card := by
      calc Bad5.card
          ≤ (B1 ∪ B2 ∪ B3 ∪ B4).card := Finset.card_le_card hsub
        _ ≤ (B1 ∪ B2 ∪ B3).card + B4.card := Finset.card_union_le _ _
        _ ≤ (B1 ∪ B2).card + B3.card + B4.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ B1.card + B2.card + B3.card + B4.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    omega
  -- Witness extraction for any cell `(i, v)` blocked at level 0 with budget `B_bud`:
  have hex_wit : ∀ (B_bud : ℕ) (i v : Fin n),
      Blocked M j B F S a A z_a 0 B_bud i v →
      ∃ (Z_v D_v : Finset (Fin n)),
        v ∈ Z_v ∧ z_a ∈ Z_v ∧
        1000 * (Z_v ∪ D_v).card ≤ B_bud * n ∧
        ∀ w : Fin n, w ∉ D_v → ¬ ValidOp M B F S a A 2 Z_v i v w := by
    intro B_bud i v hblk
    dsimp [Blocked, Succeeds, cost] at hblk
    by_contra hno
    apply hblk
    intro Z_tree D_ban hv hza _htree hbud
    by_contra hnw
    exact hno ⟨Z_tree, D_ban, hv, hza, hbud, fun w hw hvop => hnw ⟨w, hw, hvop⟩⟩
  -- Key lemma: for fixed row `i`, if `v` has witness `(Z_v, D_v)` (`A i v ∉ F`), `z ∈ E410 i \ (Z_v ∪ D_v)`
  -- has witness `(Z_z, D_z)`, `w ∉ (Z_v ∪ D_v) ∪ (Z_z ∪ D_z) ∪ Frow i`, and
  -- `r ∉ {i} ∪ Fcol z ∪ Fcol w`, then `(i, v, z, w, r) ∈ Bad5`!
  have hmem_Bad5 : ∀ (i v z w r : Fin n) (Z_v D_v Z_z D_z : Finset (Fin n)),
      A i v ∉ F →
      v ∈ Z_v → z_a ∈ Z_v →
      (∀ u, u ∉ D_v → ¬ ValidOp M B F S a A 2 Z_v i v u) →
      z ∈ E410 i → z ∉ Z_v ∪ D_v →
      z ∈ Z_z → z_a ∈ Z_z →
      (∀ u, u ∉ D_z → ¬ ValidOp M B F S a A 2 Z_z i z u) →
      w ∉ (Z_v ∪ D_v) ∪ (Z_z ∪ D_z) ∪ Frow i →
      r ∉ ({i} : Finset (Fin n)) ∪ Fcol z ∪ Fcol w →
      (i, v, z, w, r) ∈ Bad5 := by
    intro i v z w r Z_v D_v Z_z D_z hivF hvZv hzaZv hfail_v hzE hz_not_Kv hzZz hzaZz hfail_z hw_out hr_out
    have hza_z : z ≠ z_a := (Finset.mem_filter.mp hzE).2.1
    have hizF : A i z ∉ F := (Finset.mem_filter.mp hzE).2.2.1
    have hz_not_Zv : z ∉ Z_v := fun h => hz_not_Kv (Finset.mem_union_left _ h)
    have hz_not_Dv : z ∉ D_v := fun h => hz_not_Kv (Finset.mem_union_right _ h)
    have hw_not_Kv : w ∉ Z_v ∪ D_v := fun h => hw_out (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hw_not_Kz : w ∉ Z_z ∪ D_z := fun h => hw_out (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hw_not_Fi : w ∉ Frow i := fun h => hw_out (Finset.mem_union_right _ h)
    have hw_not_Zv : w ∉ Z_v := fun h => hw_not_Kv (Finset.mem_union_left _ h)
    have hw_not_Dv : w ∉ D_v := fun h => hw_not_Kv (Finset.mem_union_right _ h)
    have hw_not_Zz : w ∉ Z_z := fun h => hw_not_Kz (Finset.mem_union_left _ h)
    have hw_not_Dz : w ∉ D_z := fun h => hw_not_Kz (Finset.mem_union_right _ h)
    have hiwF : A i w ∉ F := fun h => hw_not_Fi (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
    have hza_w : w ≠ z_a := fun h => hw_not_Zv (h ▸ hzaZv)
    have hzw : z ≠ w := fun h => hw_not_Zz (h ▸ hzZz)
    have hvz : v ≠ z := fun h => hz_not_Zv (h ▸ hvZv)
    have hri : r ≠ i := fun h => hr_out (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
    have hrzF : A r z ∉ F := fun h => hr_out (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)))
    have hrwF : A r w ∉ F := fun h => hr_out (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩))
    -- 1. Single exchange `(i, v) ↔ (i, z)` failed!
    have hnot_1z : ¬ M.Indep (S_plus ∩ Set.range fun k => if k = i then A i v else A k z) := by
      intro hind
      exact hfail_v z hz_not_Dv
        (validOp_single hA (by decide : 1 ≤ 2) hvZv hz_not_Zv hivF hizF hind)
    have ⟨hivS, hiv_cl⟩ := not_indep_replace_one_imp (haux_ind z hza_z) (mem_ground_of_cell hB hA i v) hnot_1z
    -- 2. Single exchange `(i, z) ↔ (i, w)` failed!
    have hnot_1w : ¬ M.Indep (S_plus ∩ Set.range fun k => if k = i then A i z else A k w) := by
      intro hind
      exact hfail_z w hw_not_Dz
        (validOp_single hA (by decide : 1 ≤ 2) hzZz hw_not_Zz hizF hiwF hind)
    have ⟨hizS, hiz_cl⟩ := not_indep_replace_one_imp (haux_ind w hza_w) (mem_ground_of_cell hB hA i z) hnot_1w
    -- 3. 2-column cycle `{z, w}` with row `r ≠ i` failed!
    have hnot_cyc : ¬ (M.Indep (S_plus ∩ Set.range fun k => if k = i then A i v else if k = r then A r w else A k z) ∧
        M.Indep (S_plus ∩ Set.range fun k => if k = i then A i z else if k = r then A r z else A k w)) := by
      rintro ⟨hind_z, hind_w⟩
      exact hfail_v w hw_not_Dv
        (validOp_cycle hA le_rfl hri hvZv hz_not_Zv hw_not_Zv hzw hivF hizF hiwF hrzF hrwF hind_z hind_w)
    have hiv_not_colz : A i v ∉ colMinus A S_plus z i := by
      rintro ⟨_, hxI⟩
      obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
      have hpair := hglob_inj (show A (k, z).1 (k, z).2 = A (i, v).1 (i, v).2 from hEq)
      exact hvz (congrArg Prod.snd hpair).symm
    have hiz_not_colw : A i z ∉ colMinus A S_plus w i := by
      rintro ⟨_, hxI⟩
      obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
      have hpair := hglob_inj (show A (k, w).1 (k, w).2 = A (i, z).1 (i, z).2 from hEq)
      exact hzw (congrArg Prod.snd hpair).symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hcz : M.Indep (S_plus ∩ Set.range fun k => if k = i then A i v else if k = r then A r w else A k z)
    · have hnot_cw : ¬ M.Indep (S_plus ∩ Set.range fun k => if k = i then A i z else if k = r then A r z else A k w) :=
        fun hcw => hnot_cyc ⟨hcz, hcw⟩
      rcases not_indep_replace_two_imp hri (haux_ind w hza_w) (mem_ground_of_cell hB hA r w)
          (mem_ground_of_cell hB hA i z) (mem_ground_of_cell hB hA r z) hizS hiz_not_colw hiz_cl hnot_cw with h3 | h4
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    · rcases not_indep_replace_two_imp hri (haux_ind z hza_z) (mem_ground_of_cell hB hA r z)
          (mem_ground_of_cell hB hA i v) (mem_ground_of_cell hB hA r w) hivS hiv_not_colz hiv_cl hcz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  -- For each row `i`, bound the number of `(v, z, w, r)` 4-tuples with `(i, v, z, w, r) ∈ Bad5`:
  have hrow_bad : ∀ i : Fin n,
      949 * (375 * x i * max 0 (y i - 165) + 130 * (y i - x i) * max 0 (y i - 410)) *
        (n : ℚ) ^ 4 ≤
      1000 ^ 4 * (((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        (i, q.1, q.2.1, q.2.2.1, q.2.2.2) ∈ Bad5).card : ℚ)) := by
    intro i
    -- Choose witnesses for every `z ∈ E410 i` and `v ∈ E165 i` / `v ∈ E410 i \ E165 i`!
    have hex410 : ∀ z : Fin n, ∃ Z_z D_z : Finset (Fin n),
        z ∈ E410 i → (z ∈ Z_z ∧ z_a ∈ Z_z ∧ 1000 * (Z_z ∪ D_z).card ≤ 410 * n ∧
          ∀ u, u ∉ D_z → ¬ ValidOp M B F S a A 2 Z_z i z u) := by
      intro z
      by_cases hz : z ∈ E410 i
      · obtain ⟨Z_z, D_z, h1, h2, h3, h4⟩ := hex_wit 410 i z (Finset.mem_filter.mp hz).2.2.2
        exact ⟨Z_z, D_z, fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨∅, ∅, fun h => False.elim (hz h)⟩
    choose Z410 D410 h410 using hex410
    have hex165 : ∀ v : Fin n, ∃ Z_v D_v : Finset (Fin n),
        v ∈ E165 i → (v ∈ Z_v ∧ z_a ∈ Z_v ∧ 1000 * (Z_v ∪ D_v).card ≤ 165 * n ∧
          ∀ u, u ∉ D_v → ¬ ValidOp M B F S a A 2 Z_v i v u) := by
      intro v
      by_cases hv : v ∈ E165 i
      · obtain ⟨Z_v, D_v, h1, h2, h3, h4⟩ := hex_wit 165 i v (Finset.mem_filter.mp hv).2.2.2
        exact ⟨Z_v, D_v, fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨∅, ∅, fun h => False.elim (hv h)⟩
    choose Z165 D165 h165 using hex165
    let Ediff : Finset (Fin n) := E410 i \ E165 i
    let Jset : Fin n → Fin n → Finset (Fin n) := fun z w =>
      Finset.univ \ (({i} : Finset (Fin n)) ∪ Fcol z ∪ Fcol w)
    have hJ_card : ∀ z w : Fin n, 949 * n ≤ 1000 * (Jset z w).card := by
      intro z w
      have hbad_le : (({i} : Finset (Fin n)) ∪ Fcol z ∪ Fcol w).card ≤ 1 + (Fcol z).card + (Fcol w).card := by
        calc (({i} : Finset (Fin n)) ∪ Fcol z ∪ Fcol w).card
            ≤ (({i} : Finset (Fin n)) ∪ Fcol z).card + (Fcol w).card := Finset.card_union_le _ _
          _ ≤ ({i} : Finset (Fin n)).card + (Fcol z).card + (Fcol w).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = 1 + (Fcol z).card + (Fcol w).card := by simp
      have hsdiff : (Jset z w).card + (({i} : Finset (Fin n)) ∪ Fcol z ∪ Fcol w).card = n := by
        have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (({i} : Finset (Fin n)) ∪ Fcol z ∪ Fcol w))
        rw [Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have hfz := hFcol_card z
      have hfw := hFcol_card w
      omega
    -- Build the two disjoint subsets `S_A` (from `v ∈ E165 i`) and `S_B` (from `v ∈ Ediff`)
    -- inside `BadRow_i`!
    let BadRow : Finset (Fin n × Fin n × Fin n × Fin n) :=
      Finset.univ.filter fun q => (i, q.1, q.2.1, q.2.2.1, q.2.2.2) ∈ Bad5
    let ZsetA : Fin n → Finset (Fin n) := fun v => E410 i \ (Z165 v ∪ D165 v)
    let WsetA : Fin n → Fin n → Finset (Fin n) := fun v z =>
      Finset.univ \ ((Z165 v ∪ D165 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i)
    let ZsetB : Fin n → Finset (Fin n) := fun v => E410 i \ (Z410 v ∪ D410 v)
    let WsetB : Fin n → Fin n → Finset (Fin n) := fun v z =>
      Finset.univ \ ((Z410 v ∪ D410 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i)
    let SA : Finset (Fin n × Fin n × Fin n × Fin n) :=
      Finset.univ.filter fun q =>
        q.1 ∈ E165 i ∧ q.2.1 ∈ ZsetA q.1 ∧ q.2.2.1 ∈ WsetA q.1 q.2.1 ∧ q.2.2.2 ∈ Jset q.2.1 q.2.2.1
    let SB : Finset (Fin n × Fin n × Fin n × Fin n) :=
      Finset.univ.filter fun q =>
        q.1 ∈ Ediff ∧ q.2.1 ∈ ZsetB q.1 ∧ q.2.2.1 ∈ WsetB q.1 q.2.1 ∧ q.2.2.2 ∈ Jset q.2.1 q.2.2.1
    have hSA_sub : SA ⊆ BadRow := by
      intro ⟨v, z, w, r⟩ hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hv, hz, hw, hr⟩
      have hvF : A i v ∉ F := (Finset.mem_filter.mp hv).2.2.1
      obtain ⟨hv1, hv2, _, hv4⟩ := h165 v hv
      have hzE : z ∈ E410 i := (Finset.mem_sdiff.mp hz).1
      have hz_not : z ∉ Z165 v ∪ D165 v := (Finset.mem_sdiff.mp hz).2
      obtain ⟨hz1, hz2, _, hz4⟩ := h410 z hzE
      have hw_not : w ∉ (Z165 v ∪ D165 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i := (Finset.mem_sdiff.mp hw).2
      have hr_not : r ∉ ({i} : Finset (Fin n)) ∪ Fcol z ∪ Fcol w := (Finset.mem_sdiff.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmem_Bad5 i v z w r (Z165 v) (D165 v) (Z410 z) (D410 z)
          hvF hv1 hv2 hv4 hzE hz_not hz1 hz2 hz4 hw_not hr_not⟩
    have hSB_sub : SB ⊆ BadRow := by
      intro ⟨v, z, w, r⟩ hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hv, hz, hw, hr⟩
      have hvE : v ∈ E410 i := (Finset.mem_sdiff.mp hv).1
      have hvF : A i v ∉ F := (Finset.mem_filter.mp hvE).2.2.1
      obtain ⟨hv1, hv2, _, hv4⟩ := h410 v hvE
      have hzE : z ∈ E410 i := (Finset.mem_sdiff.mp hz).1
      have hz_not : z ∉ Z410 v ∪ D410 v := (Finset.mem_sdiff.mp hz).2
      obtain ⟨hz1, hz2, _, hz4⟩ := h410 z hzE
      have hw_not : w ∉ (Z410 v ∪ D410 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i := (Finset.mem_sdiff.mp hw).2
      have hr_not : r ∉ ({i} : Finset (Fin n)) ∪ Fcol z ∪ Fcol w := (Finset.mem_sdiff.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmem_Bad5 i v z w r (Z410 v) (D410 v) (Z410 z) (D410 z)
          hvF hv1 hv2 hv4 hzE hz_not hz1 hz2 hz4 hw_not hr_not⟩
    have hSAB_disj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro q hqA hqB
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqB).2.1).2 (Finset.mem_filter.mp hqA).2.1
    have hSAB_le : SA.card + SB.card ≤ BadRow.card := by
      rw [← Finset.card_union_of_disjoint hSAB_disj]
      exact Finset.card_le_card (Finset.union_subset hSA_sub hSB_sub)
    -- Lower-bound `1000^4 * SA.card` and `1000^4 * SB.card` via nested sums!
    have hSA_eq : SA.card =
        ∑ v ∈ E165 i, ∑ z ∈ ZsetA v, ∑ w ∈ WsetA v z, (Jset z w).card := by
      let Sig := (E165 i).sigma fun v => (ZsetA v).sigma fun z => (WsetA v z).sigma fun w => Jset z w
      have hmap : SA = Sig.map ⟨fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2),
          fun s₁ s₂ h => by
            rcases s₁ with ⟨a1, b1, c1, d1⟩
            rcases s₂ with ⟨a2, b2, c2, d2⟩
            cases h; rfl⟩ := by
        ext ⟨v, z, w, r⟩
        simp only [SA, Sig, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
        constructor
        · rintro ⟨hv, hz, hw, hr⟩
          exact ⟨⟨v, ⟨z, ⟨w, r⟩⟩⟩, ⟨hv, hz, hw, hr⟩, rfl⟩
        · rintro ⟨⟨v', ⟨z', ⟨w', r'⟩⟩⟩, hmem, hEq⟩
          cases hEq; exact hmem
      rw [hmap, Finset.card_map, Finset.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_sigma]
    have hSB_eq : SB.card =
        ∑ v ∈ Ediff, ∑ z ∈ ZsetB v, ∑ w ∈ WsetB v z, (Jset z w).card := by
      let Sig := Ediff.sigma fun v => (ZsetB v).sigma fun z => (WsetB v z).sigma fun w => Jset z w
      have hmap : SB = Sig.map ⟨fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2),
          fun s₁ s₂ h => by
            rcases s₁ with ⟨a1, b1, c1, d1⟩
            rcases s₂ with ⟨a2, b2, c2, d2⟩
            cases h; rfl⟩ := by
        ext ⟨v, z, w, r⟩
        simp only [SB, Sig, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
        constructor
        · rintro ⟨hv, hz, hw, hr⟩
          exact ⟨⟨v, ⟨z, ⟨w, r⟩⟩⟩, ⟨hv, hz, hw, hr⟩, rfl⟩
        · rintro ⟨⟨v', ⟨z', ⟨w', r'⟩⟩⟩, hmem, hEq⟩
          cases hEq; exact hmem
      rw [hmap, Finset.card_map, Finset.card_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_sigma]
    have hWA_card : ∀ v ∈ E165 i, ∀ z ∈ ZsetA v, 375 * n ≤ 1000 * (WsetA v z).card := by
      intro v hv z hz
      have hb1 := (h165 v hv).2.2.1
      have hb2 := (h410 z (Finset.mem_sdiff.mp hz).1).2.2.1
      have hbf := hFrow_card i
      have hu_le : ((Z165 v ∪ D165 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i).card ≤
          (Z165 v ∪ D165 v).card + (Z410 z ∪ D410 z).card + (Frow i).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hsdiff : (WsetA v z).card + ((Z165 v ∪ D165 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i).card = n := by
        have hc := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ ((Z165 v ∪ D165 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i))
        rw [Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      omega
    have hWB_card : ∀ v ∈ Ediff, ∀ z ∈ ZsetB v, 130 * n ≤ 1000 * (WsetB v z).card := by
      intro v hv z hz
      have hb1 := (h410 v (Finset.mem_sdiff.mp hv).1).2.2.1
      have hb2 := (h410 z (Finset.mem_sdiff.mp hz).1).2.2.1
      have hbf := hFrow_card i
      have hu_le : ((Z410 v ∪ D410 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i).card ≤
          (Z410 v ∪ D410 v).card + (Z410 z ∪ D410 z).card + (Frow i).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hsdiff : (WsetB v z).card + ((Z410 v ∪ D410 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i).card = n := by
        have hc := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ ((Z410 v ∪ D410 v) ∪ (Z410 z ∪ D410 z) ∪ Frow i))
        rw [Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      omega
    have hZA_Q : ∀ v ∈ E165 i, (n : ℚ) * max 0 (y i - 165) ≤ 1000 * ((ZsetA v).card : ℚ) := by
      intro v hv
      rw [mul_max_of_nonneg _ _ hnpos_Q.le, mul_zero]
      refine max_le (by positivity) ?_
      have hb1 : (1000 : ℚ) * ((Z165 v ∪ D165 v).card : ℚ) ≤ 165 * (n : ℚ) :=
        by exact_mod_cast (h165 v hv).2.2.1
      have hsdiff : (E410 i).card ≤ (ZsetA v).card + (Z165 v ∪ D165 v).card := by
        have hsub : E410 i ⊆ ZsetA v ∪ (Z165 v ∪ D165 v) := fun u hu => by
          by_cases hu' : u ∈ Z165 v ∪ D165 v
          · exact Finset.mem_union_right _ hu'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hu'⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsdiff_Q : ((E410 i).card : ℚ) ≤ ((ZsetA v).card : ℚ) + ((Z165 v ∪ D165 v).card : ℚ) :=
        by exact_mod_cast hsdiff
      have hy_le : (n : ℚ) * y i ≤ 1000 * ((E410 i).card : ℚ) := by
        dsimp [y]
        rcases le_total (0 : ℚ) ((1000 * ((E410 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) with hm | hm
        · rw [max_eq_right hm, mul_div_cancel₀ _ hnpos_Q.ne']
          have hf_nn : (0 : ℚ) ≤ ((Frow i).card : ℚ) := by positivity
          linarith
        · rw [max_eq_left hm, mul_zero]
          positivity
      linarith
    have hZB_Q : ∀ v ∈ Ediff, (n : ℚ) * max 0 (y i - 410) ≤ 1000 * ((ZsetB v).card : ℚ) := by
      intro v hv
      rw [mul_max_of_nonneg _ _ hnpos_Q.le, mul_zero]
      refine max_le (by positivity) ?_
      have hb1 : (1000 : ℚ) * ((Z410 v ∪ D410 v).card : ℚ) ≤ 410 * (n : ℚ) :=
        by exact_mod_cast (h410 v (Finset.mem_sdiff.mp hv).1).2.2.1
      have hsdiff : (E410 i).card ≤ (ZsetB v).card + (Z410 v ∪ D410 v).card := by
        have hsub : E410 i ⊆ ZsetB v ∪ (Z410 v ∪ D410 v) := fun u hu => by
          by_cases hu' : u ∈ Z410 v ∪ D410 v
          · exact Finset.mem_union_right _ hu'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hu'⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsdiff_Q : ((E410 i).card : ℚ) ≤ ((ZsetB v).card : ℚ) + ((Z410 v ∪ D410 v).card : ℚ) :=
        by exact_mod_cast hsdiff
      have hy_le : (n : ℚ) * y i ≤ 1000 * ((E410 i).card : ℚ) := by
        dsimp [y]
        rcases le_total (0 : ℚ) ((1000 * ((E410 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) with hm | hm
        · rw [max_eq_right hm, mul_div_cancel₀ _ hnpos_Q.ne']
          have hf_nn : (0 : ℚ) ≤ ((Frow i).card : ℚ) := by positivity
          linarith
        · rw [max_eq_left hm, mul_zero]
          positivity
      linarith
    have hx_le_E : (n : ℚ) * x i ≤ 1000 * ((E165 i).card : ℚ) := by
      dsimp [x]
      rcases le_total (0 : ℚ) ((1000 * ((E165 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) with hm | hm
      · rw [max_eq_right hm, mul_div_cancel₀ _ hnpos_Q.ne']
        have hf_nn : (0 : ℚ) ≤ ((Frow i).card : ℚ) := by positivity
        linarith
      · rw [max_eq_left hm, mul_zero]
        positivity
    have hyx_le_Ediff : (n : ℚ) * (y i - x i) ≤ 1000 * (Ediff.card : ℚ) := by
      have hcard_diff : Ediff.card + (E165 i).card = (E410 i).card :=
        Finset.card_sdiff_add_card_eq_card (hE_sub i)
      have hcard_Q : (Ediff.card : ℚ) = ((E410 i).card : ℚ) - ((E165 i).card : ℚ) := by
        have hq : (Ediff.card : ℚ) + ((E165 i).card : ℚ) = ((E410 i).card : ℚ) := by exact_mod_cast hcard_diff
        linarith
      rw [hcard_Q]
      dsimp [x, y]
      rcases le_total (0 : ℚ) ((1000 * ((E410 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) with hy0 | hy0
      · rw [max_eq_right hy0]
        have hx_lb : ((1000 * ((E165 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) ≤
            max 0 ((1000 * ((E165 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left hx_lb hnpos_Q.le
        have h1 : (n : ℚ) * ((1000 * ((E410 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) =
            1000 * ((E410 i).card : ℚ) - 1000 * ((Frow i).card : ℚ) := mul_div_cancel₀ _ hnpos_Q.ne'
        have h2 : (n : ℚ) * ((1000 * ((E165 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) =
            1000 * ((E165 i).card : ℚ) - 1000 * ((Frow i).card : ℚ) := mul_div_cancel₀ _ hnpos_Q.ne'
        linarith
      · rw [max_eq_left hy0]
        have hx0 : (0 : ℚ) ≤ max 0 ((1000 * ((E165 i).card : ℚ) - 1000 * ((Frow i).card : ℚ)) / (n : ℚ)) :=
          le_max_left _ _
        have hE_le : ((E165 i).card : ℚ) ≤ ((E410 i).card : ℚ) :=
          by exact_mod_cast Finset.card_le_card (hE_sub i)
        nlinarith [hnpos_Q.le]
    -- Propagate the nested lower bounds for `SA` and `SB` via `nested_triple_sum_lower_bound`!
    have hSA_Q : (949 : ℚ) * (375 : ℚ) * x i * max 0 (y i - 165) * (n : ℚ) ^ 4 ≤ 1000 ^ 4 * (SA.card : ℚ) :=
      nested_triple_sum_lower_bound (E165 i) ZsetA WsetA Jset
        hnpos_Q.le (le_max_left 0 _) hSA_eq hJ_card hWA_card hZA_Q hx_le_E
    have hSB_Q : (949 : ℚ) * (130 : ℚ) * (y i - x i) * max 0 (y i - 410) * (n : ℚ) ^ 4 ≤ 1000 ^ 4 * (SB.card : ℚ) :=
      nested_triple_sum_lower_bound Ediff ZsetB WsetB Jset
        hnpos_Q.le (le_max_left 0 _) hSB_eq hJ_card hWB_card hZB_Q hyx_le_Ediff
    have hSAB_Q : (SA.card : ℚ) + (SB.card : ℚ) ≤ (BadRow.card : ℚ) := by
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr hSAB_le
    linarith only [hSA_Q, hSB_Q, hSAB_Q]
  -- Sum `hrow_bad` over all rows `i : Fin n`!
  have hBad5_sum : ∑ i : Fin n,
      (Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
        (i, q.1, q.2.1, q.2.2.1, q.2.2.2) ∈ Bad5).card = Bad5.card := by
    have hbij : Bad5 = (Finset.univ.sigma fun i : Fin n =>
        Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          (i, q.1, q.2.1, q.2.2.1, q.2.2.2) ∈ Bad5).map
      ⟨fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2),
       fun s₁ s₂ h => by
         rcases s₁ with ⟨i1, a1, b1, c1, d1⟩
         rcases s₂ with ⟨i2, a2, b2, c2, d2⟩
         cases h; rfl⟩ := by
      ext ⟨i, v, z, w, r⟩
      simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hmem
        exact ⟨⟨i, (v, z, w, r)⟩, hmem, rfl⟩
      · rintro ⟨⟨i', v', z', w', r'⟩, hmem, hEq⟩
        cases hEq; exact hmem
    conv_rhs => rw [hbij]
    rw [Finset.card_map, Finset.card_sigma]
  have hcross : 949 * (∑ i, (375 * x i * max 0 (y i - 165) +
      130 * (y i - x i) * max 0 (y i - 410))) ≤ 4000000000 * (n : ℚ) := by
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow_bad i
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have hBad5_Q : (∑ i : Fin n,
        ((Finset.univ.filter fun q : Fin n × Fin n × Fin n × Fin n =>
          (i, q.1, q.2.1, q.2.2.1, q.2.2.2) ∈ Bad5).card : ℚ)) = (Bad5.card : ℚ) := by
      rw [← hBad5_sum, Nat.cast_sum]
    rw [hBad5_Q] at hs
    have hcap5_Q : (1000 : ℚ) * (Bad5.card : ℚ) ≤ 4 * (n : ℚ) ^ 5 := by
      have hq := Nat.cast_le (α := ℚ).mpr hBad5_card
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hq
      exact hq
    have hn4_pos : (0 : ℚ) < (n : ℚ) ^ 4 := by positivity
    have hmul : (949 * ∑ i, (375 * x i * max 0 (y i - 165) +
        130 * (y i - x i) * max 0 (y i - 410))) * (n : ℚ) ^ 4 ≤
        (4000000000 * (n : ℚ)) * (n : ℚ) ^ 4 := by
      have htmp : (1000 ^ 4 : ℚ) * (Bad5.card : ℚ) ≤ (4000000000 * (n : ℚ)) * (n : ℚ) ^ 4 := by
        have hmul1M := mul_le_mul_of_nonneg_left hcap5_Q (by norm_num : (0 : ℚ) ≤ 1000 ^ 3)
        have hpow : (4 : ℚ) * (n : ℚ) ^ 5 = 4 * (n : ℚ) * (n : ℚ) ^ 4 := by ring
        rw [hpow] at hmul1M
        linarith only [hmul1M]
      exact hs.trans htmp
    exact le_of_mul_le_mul_right hmul hn4_pos
  refine ⟨G151, G400, x, y, g, h, ?_, ?_, rfl, rfl, hnested, hcross, hthin, hthick⟩
  · intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨hza, hle⟩
    refine ⟨hza, fun Exc hExc => ?_⟩
    have hsub : Exc ⊆ ExcSet165 z := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hExc i hi⟩
    exact (Nat.mul_le_mul_left 1000 (Finset.card_le_card hsub)).trans hle
  · intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨hza, hle⟩
    refine ⟨hza, fun Exc hExc => ?_⟩
    have hsub : Exc ⊆ ExcSet410 z := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hExc i hi⟩
    exact (Nat.mul_le_mul_left 1000 (Finset.card_le_card hsub)).trans hle

/- ### Unified Two-Step Matroid Core & Column Restoration -/

/-- Unified two-step matroid core:
Given a partial column `f : Fin n → ℕ` around a vacated row `i₁` such that `f` is injective on
`Finset.univ.erase i₁` and `J₁ := S_plus ∩ ((Finset.univ.erase i₁).image f)` is `M`-independent,
and a set of bad rows `BadRows : Finset (Fin n)` (`i₁ ∉ BadRows`) with
`W_bad := S_plus ∩ (BadRows.image f) ⊆ J₁`:
If a token `e₁' ∈ M.E` satisfies `e₁' ∉ J₁` and `¬ (e₁' ∈ S_plus ∧ e₁' ∈ M.closure W_bad)`, then:
- EITHER `M.Indep (S_plus ∩ Set.range (fun r => if r = i₁ then e₁' else f r))`,
- OR there exists a row `i₂ ≠ i₁` with `i₂ ∉ BadRows` such that for EVERY token `e₂' ∈ M.E`
  satisfying `¬ (e₂' ∈ S_plus ∧ e₂' ∈ M.closure J₁)`,
  `M.Indep (S_plus ∩ Set.range (fun r => if r = i₁ then e₁' else if r = i₂ then e₂' else f r))`! -/
lemma two_step_matroid_core {M : Matroid ℕ} {n : ℕ}
    (S_plus : Set ℕ) (f : Fin n → ℕ) (i₁ : Fin n)
    (hfinj : Set.InjOn f ((Finset.univ.erase i₁ : Finset (Fin n)) : Set (Fin n)))
    (hJ₁_ind : M.Indep (S_plus ∩ (((Finset.univ.erase i₁).image f : Finset ℕ) : Set ℕ)))
    (BadRows : Finset (Fin n)) (hi₁_not_bad : i₁ ∉ BadRows)
    {e₁' : ℕ} (he₁'E : e₁' ∈ M.E)
    (he₁'_not_J₁ : e₁' ∉ S_plus ∩ (((Finset.univ.erase i₁).image f : Finset ℕ) : Set ℕ))
    (he₁'_avoid : ¬ (e₁' ∈ S_plus ∧
      e₁' ∈ M.closure (S_plus ∩ ((BadRows.image f : Finset ℕ) : Set ℕ)))) :
    M.Indep (S_plus ∩ Set.range (fun r => if r = i₁ then e₁' else f r)) ∨
      ∃ i₂ : Fin n, i₂ ≠ i₁ ∧ i₂ ∉ BadRows ∧
        ∀ e₂' : ℕ, e₂' ∈ M.E →
          ¬ (e₂' ∈ S_plus ∧
            e₂' ∈ M.closure (S_plus ∩ (((Finset.univ.erase i₁).image f : Finset ℕ) : Set ℕ))) →
          M.Indep (S_plus ∩ Set.range (fun r => if r = i₁ then e₁' else if r = i₂ then e₂' else f r)) := by
  classical
  let J₁ : Set ℕ := S_plus ∩ (((Finset.univ.erase i₁).image f : Finset ℕ) : Set ℕ)
  let W_bad : Set ℕ := S_plus ∩ ((BadRows.image f : Finset ℕ) : Set ℕ)
  by_cases h1 : M.Indep (S_plus ∩ Set.range (fun r => if r = i₁ then e₁' else f r))
  · exact Or.inl h1
  right
  -- Express `S_plus ∩ range (if r = i₁ then e₁' else f r)` in terms of `J₁`!
  have hrange1 : S_plus ∩ Set.range (fun r => if r = i₁ then e₁' else f r) =
      if e₁' ∈ S_plus then insert e₁' J₁ else J₁ := by
    ext x
    constructor
    · rintro ⟨hxS, r, rfl⟩
      dsimp at hxS ⊢
      by_cases hr : r = i₁
      · rw [if_pos hr] at hxS ⊢
        rw [if_pos hxS]
        exact Set.mem_insert e₁' _
      · simp only [if_neg hr] at hxS ⊢
        have hm : f r ∈ J₁ := ⟨hxS, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩))⟩
        split_ifs
        · exact Set.mem_insert_of_mem e₁' hm
        · exact hm
    · intro hx
      split_ifs at hx with heS
      · rcases Set.mem_insert_iff.mp hx with rfl | ⟨hxS, hxI⟩
        · exact ⟨heS, i₁, by simp⟩
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
          exact ⟨hxS, r, by simp [Finset.ne_of_mem_erase hr]⟩
      · rcases hx with ⟨hxS, hxI⟩
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
        exact ⟨hxS, r, by simp [Finset.ne_of_mem_erase hr]⟩
  have he₁'S : e₁' ∈ S_plus := by
    by_contra hnotS
    rw [hrange1, if_neg hnotS] at h1
    exact h1 hJ₁_ind
  rw [hrange1, if_pos he₁'S] at h1
  have he₁'_cl_J₁ : e₁' ∈ M.closure J₁ := by
    rw [hJ₁_ind.mem_closure_iff']
    exact ⟨he₁'E, fun hi => False.elim (h1 hi)⟩
  have he₁'_not_cl_W : e₁' ∉ M.closure W_bad := fun hcl => he₁'_avoid ⟨he₁'S, hcl⟩
  have hBad_sub_er : BadRows ⊆ Finset.univ.erase i₁ := by
    intro r hr
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ r⟩
    intro hEq
    subst hEq
    exact hi₁_not_bad hr
  have hW_sub_J₁ : W_bad ⊆ J₁ :=
    Set.inter_subset_inter_right S_plus (Finset.coe_subset.mpr (Finset.image_subset_image hBad_sub_er))
  have hW_ind : M.Indep W_bad := hJ₁_ind.subset hW_sub_J₁
  have hW_e₁_ind : M.Indep (insert e₁' W_bad) := by
    by_contra hni
    exact he₁'_not_cl_W (hW_ind.mem_closure_iff'.mpr ⟨he₁'E, fun hi => False.elim (hni hi)⟩)
  -- Decompose `J₁` as `W_bad ∪ (S_act.image f)` where `S_act` are active rows outside `BadRows ∪ {i₁}`!
  let S_act : Finset (Fin n) := ((Finset.univ.erase i₁) \ BadRows).filter (fun r => f r ∈ S_plus)
  let W_rows : Finset (Fin n) := BadRows.filter (fun r => f r ∈ S_plus)
  have hW_eq : W_bad = ((W_rows.image f : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [W_bad, W_rows, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, r, hrB, rfl⟩
      exact ⟨r, ⟨hrB, hxS⟩, rfl⟩
    · rintro ⟨r, ⟨hrB, hxS⟩, rfl⟩
      exact ⟨hxS, r, hrB, rfl⟩
  have hJ₁_eq : J₁ = (((W_rows ∪ S_act).image f : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [J₁, W_rows, S_act, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxS, r, hrer, rfl⟩
      by_cases hrB : r ∈ BadRows
      · exact ⟨r, Or.inl ⟨hrB, hxS⟩, rfl⟩
      · exact ⟨r, Or.inr ⟨⟨hrer, hrB⟩, hxS⟩, rfl⟩
    · rintro ⟨r, (⟨hrB, hxS⟩ | ⟨⟨hrer, _⟩, hxS⟩), rfl⟩
      · exact ⟨hxS, r, hBad_sub_er hrB, rfl⟩
      · exact ⟨hxS, r, hrer, rfl⟩
  have hWS_sub : W_rows ∪ S_act ⊆ Finset.univ.erase i₁ := by
    intro r hr
    rcases Finset.mem_union.mp hr with hrW | hrS
    · exact hBad_sub_er (Finset.mem_filter.mp hrW).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrS).1).1
  have hWS_disj : Disjoint W_rows S_act := by
    rw [Finset.disjoint_left]
    intro r hrW hrS
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrS).1).2 (Finset.mem_filter.mp hrW).1
  -- Pick maximum-cardinality `T ⊆ S_act` such that `M.Indep (insert e₁' (W_bad ∪ (T.image f)))`!
  let Adm : Finset (Finset (Fin n)) := S_act.powerset.filter fun T =>
    M.Indep (insert e₁' (W_bad ∪ ((T.image f : Finset ℕ) : Set ℕ)))
  have hAdm_ne : Adm.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simpa using hW_e₁_ind⟩⟩
  obtain ⟨T, hT_mem, hT_max⟩ := Adm.exists_max_image Finset.card hAdm_ne
  have hT_sub : T ⊆ S_act := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_ind : M.Indep (insert e₁' (W_bad ∪ ((T.image f : Finset ℕ) : Set ℕ))) :=
    (Finset.mem_filter.mp hT_mem).2
  have hWT_eq : W_bad ∪ ((T.image f : Finset ℕ) : Set ℕ) = (((W_rows ∪ T).image f : Finset ℕ) : Set ℕ) := by
    rw [hW_eq, Finset.image_union, Finset.coe_union]
  have hT_ne : T ≠ S_act := by
    intro hEq
    have hEq2 : W_bad ∪ ((T.image f : Finset ℕ) : Set ℕ) = J₁ := by
      rw [hWT_eq, hEq, hJ₁_eq]
    rw [hEq2] at hT_ind
    exact h1 hT_ind
  have hT_lt : T.card < S_act.card := Finset.card_lt_card (lt_of_le_of_ne hT_sub hT_ne)
  have hT_card : T.card + 1 = S_act.card := by
    by_contra hne
    have hlt2 : T.card + 1 < S_act.card := by omega
    let Kset : Set ℕ := insert e₁' (W_bad ∪ ((T.image f : Finset ℕ) : Set ℕ))
    have he₁'_not_WT : e₁' ∉ (((W_rows ∪ T).image f : Finset ℕ) : Set ℕ) := by
      intro hm
      apply he₁'_not_J₁
      change e₁' ∈ J₁
      rw [hJ₁_eq]
      exact Finset.mem_coe.mpr (Finset.image_subset_image (Finset.union_subset_union_right hT_sub) (Finset.mem_coe.mp hm))
    have hWT_sub_er : W_rows ∪ T ⊆ Finset.univ.erase i₁ :=
      (Finset.union_subset_union_right hT_sub).trans hWS_sub
    have hK_enc : Kset.encard = ((W_rows.card + T.card + 1 : ℕ) : ℕ∞) := by
      dsimp [Kset]
      rw [hWT_eq, Set.encard_insert_of_notMem he₁'_not_WT,
        finset_image_encard_of_injOn (W_rows ∪ T) f (hfinj.mono (Finset.coe_subset.mpr hWT_sub_er)),
        Finset.card_union_of_disjoint (hWS_disj.mono_right hT_sub)]
      norm_cast
    have hJ₁_enc : J₁.encard = ((W_rows.card + S_act.card : ℕ) : ℕ∞) := by
      rw [hJ₁_eq, finset_image_encard_of_injOn (W_rows ∪ S_act) f (hfinj.mono (Finset.coe_subset.mpr hWS_sub)),
        Finset.card_union_of_disjoint hWS_disj]
    have henc_lt : Kset.encard < J₁.encard := by
      rw [hK_enc, hJ₁_enc]
      exact_mod_cast (by omega : W_rows.card + T.card + 1 < W_rows.card + S_act.card)
    obtain ⟨y, hy_diff, hy_ind⟩ := hT_ind.exists_insert_of_encard_lt hJ₁_ind henc_lt
    have hy_WS : y ∈ ((W_rows ∪ S_act).image f : Finset ℕ) := by
      have hm : y ∈ J₁ := hy_diff.1
      rw [hJ₁_eq] at hm
      exact Finset.mem_coe.mp hm
    obtain ⟨r, hrWS, rfl⟩ := Finset.mem_image.mp hy_WS
    rcases Finset.mem_union.mp hrWS with hrW | hrS
    · exfalso
      apply hy_diff.2
      refine Set.mem_insert_of_mem e₁' (Set.mem_union_left _ ?_)
      rw [hW_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f hrW)
    · have hr_not_T : r ∉ T := by
        intro hrT
        apply hy_diff.2
        exact Set.mem_insert_of_mem e₁' (Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hrT)))
      let T' : Finset (Fin n) := insert r T
      have hT'_sub : T' ⊆ S_act := Finset.insert_subset_iff.mpr ⟨hrS, hT_sub⟩
      have hEq_ins : insert (f r) Kset = insert e₁' (W_bad ∪ ((T'.image f : Finset ℕ) : Set ℕ)) := by
        dsimp [Kset, T']
        rw [Finset.image_insert, Finset.coe_insert, Set.union_insert, Set.insert_comm]
      have hT'_mem : T' ∈ Adm := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT'_sub, ?_⟩
        rwa [← hEq_ins]
      have hle := hT_max T' hT'_mem
      rw [Finset.card_insert_of_notMem hr_not_T] at hle
      omega
  -- Extract the unique row `i₂ ∈ S_act \ T`!
  have hdiff_card : (S_act \ T).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub]
    omega
  obtain ⟨i₂, hi₂_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hi₂_sdiff : i₂ ∈ S_act \ T := by rw [hi₂_eq]; exact Finset.mem_singleton_self i₂
  have hi₂_Sact : i₂ ∈ S_act := (Finset.mem_sdiff.mp hi₂_sdiff).1
  have hi₂_not_T : i₂ ∉ T := (Finset.mem_sdiff.mp hi₂_sdiff).2
  have hi₂_ne_i₁ : i₂ ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi₂_Sact).1).1
  have hi₂_not_bad : i₂ ∉ BadRows := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi₂_Sact).1).2
  have hT_eq_er : T = S_act.erase i₂ := by
    ext r
    constructor
    · intro hrT
      refine Finset.mem_erase.mpr ⟨?_, hT_sub hrT⟩
      intro hr2; subst hr2; exact hi₂_not_T hrT
    · intro hrEr
      by_contra hrnotT
      have hs : r ∈ S_act \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hrEr, hrnotT⟩
      rw [hi₂_eq, Finset.mem_singleton] at hs
      exact (Finset.ne_of_mem_erase hrEr) hs
  let Kset : Set ℕ := insert e₁' (W_bad ∪ ((T.image f : Finset ℕ) : Set ℕ))
  -- Show `insert (f i₂) Kset = insert e₁' J₁` and `M.closure Kset = M.closure J₁`!
  have hJ₁_ins_eq : J₁ = insert (f i₂) (W_bad ∪ ((T.image f : Finset ℕ) : Set ℕ)) := by
    rw [hWT_eq, hJ₁_eq, hT_eq_er]
    have hunion : W_rows ∪ S_act = insert i₂ (W_rows ∪ S_act.erase i₂) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (hrW | hrS)
        · exact Or.inr (Or.inl hrW)
        · by_cases hr2 : r = i₂
          · exact Or.inl hr2
          · exact Or.inr (Or.inr ⟨hr2, hrS⟩)
      · rintro (rfl | hrW | ⟨_, hrS⟩)
        · exact Or.inr hi₂_Sact
        · exact Or.inl hrW
        · exact Or.inr hrS
    rw [hunion, Finset.image_insert, Finset.coe_insert]
  have hins_K : insert (f i₂) Kset = insert e₁' J₁ := by
    dsimp [Kset]
    rw [hJ₁_ins_eq, Set.insert_comm]
  have hfi₂_J₁ : f i₂ ∈ J₁ := by rw [hJ₁_ins_eq]; exact Set.mem_insert _ _
  have hfi₂_E : f i₂ ∈ M.E := hJ₁_ind.subset_ground hfi₂_J₁
  have hfi₂_cl : f i₂ ∈ M.closure Kset := by
    rw [hT_ind.mem_closure_iff']
    refine ⟨hfi₂_E, fun hi => ?_⟩
    rw [hins_K] at hi
    exact False.elim (h1 hi)
  have hcl_K : M.closure Kset = M.closure J₁ := by
    calc M.closure Kset
        = M.closure (insert (f i₂) Kset) := (M.closure_insert_eq_of_mem_closure hfi₂_cl).symm
      _ = M.closure (insert e₁' J₁) := by rw [hins_K]
      _ = M.closure J₁ := M.closure_insert_eq_of_mem_closure he₁'_cl_J₁
  -- Express the 2-replaced column active set in terms of `Kset`!
  have hWT_rows_eq : W_rows ∪ T = ((Finset.univ.erase i₁).erase i₂).filter (fun r => f r ∈ S_plus) := by
    rw [hT_eq_er]
    ext r
    simp only [W_rows, S_act, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_univ, and_true]
    constructor
    · rintro (⟨hrB, hxS⟩ | ⟨hr2, ⟨hr1, _⟩, hxS⟩)
      · exact ⟨⟨fun h => hi₂_not_bad (h ▸ hrB), Finset.ne_of_mem_erase (hBad_sub_er hrB)⟩, hxS⟩
      · exact ⟨⟨hr2, hr1⟩, hxS⟩
    · rintro ⟨⟨hr2, hr1⟩, hxS⟩
      by_cases hrB : r ∈ BadRows
      · exact Or.inl ⟨hrB, hxS⟩
      · exact Or.inr ⟨hr2, ⟨hr1, hrB⟩, hxS⟩
  have hrange2 : ∀ e₂' : ℕ,
      S_plus ∩ Set.range (fun r => if r = i₁ then e₁' else if r = i₂ then e₂' else f r) =
        if e₂' ∈ S_plus then insert e₂' Kset else Kset := by
    intro e₂'
    have hK_eq : Kset = insert e₁' (((((Finset.univ.erase i₁).erase i₂).filter (fun r => f r ∈ S_plus)).image f : Finset ℕ) : Set ℕ) := by
      dsimp [Kset]
      rw [hWT_eq, hWT_rows_eq]
    rw [hK_eq]
    ext x
    constructor
    · rintro ⟨hxS, r, rfl⟩
      by_cases hr1 : r = i₁
      · subst hr1
        simp only [↓reduceIte] at hxS ⊢
        split_ifs
        · exact Set.mem_insert_of_mem e₂' (Set.mem_insert e₁' _)
        · exact Set.mem_insert e₁' _
      · by_cases hr2 : r = i₂
        · subst hr2
          simp only [if_neg hi₂_ne_i₁, ↓reduceIte] at hxS ⊢
          rw [if_pos hxS]
          exact Set.mem_insert e₂' _
        · simp only [if_neg hr1, if_neg hr2] at hxS ⊢
          have hm : f r ∈ ((((Finset.univ.erase i₁).erase i₂).filter (fun k => f k ∈ S_plus)).image f : Finset ℕ) :=
            Finset.mem_image_of_mem f (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hr2, Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ r⟩⟩, hxS⟩)
          split_ifs
          · exact Set.mem_insert_of_mem e₂' (Set.mem_insert_of_mem e₁' (Finset.mem_coe.mpr hm))
          · exact Set.mem_insert_of_mem e₁' (Finset.mem_coe.mpr hm)
    · intro hx
      split_ifs at hx with he₂S
      · rcases Set.mem_insert_iff.mp hx with rfl | hx1
        · exact ⟨he₂S, i₂, by simp [hi₂_ne_i₁]⟩
        · rcases Set.mem_insert_iff.mp hx1 with rfl | hxI
          · exact ⟨he₁'S, i₁, by simp⟩
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
            rcases Finset.mem_filter.mp hr with ⟨hrer, hxS⟩
            have hr2 : r ≠ i₂ := Finset.ne_of_mem_erase hrer
            have hr1 : r ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hrer)
            exact ⟨hxS, r, by simp [hr1, hr2]⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | hxI
        · exact ⟨he₁'S, i₁, by simp⟩
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
          rcases Finset.mem_filter.mp hr with ⟨hrer, hxS⟩
          have hr2 : r ≠ i₂ := Finset.ne_of_mem_erase hrer
          have hr1 : r ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hrer)
          exact ⟨hxS, r, by simp [hr1, hr2]⟩
  refine ⟨i₂, hi₂_ne_i₁, hi₂_not_bad, ?_⟩
  intro e₂' he₂'E he₂'_avoid
  rw [hrange2 e₂']
  by_cases he₂'S : e₂' ∈ S_plus
  · rw [if_pos he₂'S]
    have he₂'_not_clK : e₂' ∉ M.closure Kset := by
      rw [hcl_K]
      exact fun hcl => he₂'_avoid ⟨he₂'S, hcl⟩
    by_contra hni
    exact he₂'_not_clK (hT_ind.mem_closure_iff'.mpr ⟨he₂'E, fun hi => False.elim (hni hi)⟩)
  · rw [if_neg he₂'S]
    exact hT_ind

/- ### Heavy-Row Budget Arithmetic Helper -/

/-- For any nonspanning `H_set ⊆ ⋃ i, B i` (`(M.eRk H_set).toNat < n`), the number of rows `r`
having more than `τ * n / 1000` columns in `H_set` (`τ * n < 1000 * row_count(r)`) satisfies
`τ * Heavy.card ≤ n`. -/
lemma card_heavy_rows_le {M : Matroid ℕ} {n : ℕ} (hn : 1 ≤ n) (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    (hcap : ∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n → 1000 * T.ncard ≤ n ^ 2)
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {W : Set ℕ} (hW : (M.eRk W).toNat < n)
    (τ : ℕ) (Heavy : Finset (Fin n))
    (hHeavy : ∀ r ∈ Heavy, ∃ C_r : Finset (Fin n),
      (∀ w ∈ C_r, A r w ∈ W) ∧ τ * n < 1000 * C_r.card) :
    τ * Heavy.card ≤ n := by
  classical
  have hex : ∀ r : Fin n, ∃ C_r : Finset (Fin n),
      r ∈ Heavy → (∀ w ∈ C_r, A r w ∈ W) ∧ τ * n < 1000 * C_r.card := by
    intro r
    by_cases hr : r ∈ Heavy
    · obtain ⟨C_r, h1, h2⟩ := hHeavy r hr
      exact ⟨C_r, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => False.elim (hr h)⟩
  choose Cr hCr using hex
  let Target : Finset (Fin n × Fin n) :=
    (Heavy.sigma Cr).map ⟨fun s => (s.1, s.2),
      fun s₁ s₂ h => by rcases s₁ with ⟨a1, b1⟩; rcases s₂ with ⟨a2, b2⟩; cases h; rfl⟩
  have hT_card : Target.card = ∑ r ∈ Heavy, (Cr r).card := by
    simp [Target, Finset.card_sigma]
  have hcapT : 1000 * Target.card ≤ n ^ 2 := by
    refine card_cells_in_nonspanning_le hrank hB hD hcap hA hW Target ?_
    intro p hp
    simp only [Target, Finset.mem_map, Finset.mem_sigma] at hp
    rcases hp with ⟨⟨r, w⟩, ⟨hr, hw⟩, hEq⟩
    cases hEq
    exact (hCr r hr).1 w hw
  have hlb : ∑ _r ∈ Heavy, τ * n ≤ ∑ r ∈ Heavy, 1000 * (Cr r).card :=
    Finset.sum_le_sum fun r hr => le_of_lt (hCr r hr).2
  rw [Finset.sum_const, smul_eq_mul] at hlb
  have hmul : Heavy.card * (τ * n) ≤ n * n := by
    calc Heavy.card * (τ * n)
        ≤ 1000 * Target.card := by rw [hT_card, Finset.mul_sum]; exact hlb
      _ ≤ n ^ 2 := hcapT
      _ = n * n := sq n
  have hmul' : (τ * Heavy.card) * n ≤ n * n := by linarith
  exact Nat.le_of_mul_le_mul_right hmul' (by omega : 0 < n)

set_option maxHeartbeats 400000 in
/-- Unified Two-Refresh Arrival Theorem:
Suppose cell `(i₀, v₀)` (`A i₀ v₀ ∉ F`) fails `Succeeds` at level `m_out` with budget `73` via
witness `(Z₀, D₀)`, and `z : Fin n` satisfies `z ∉ Z₀ ∪ D₀` and `A i₀ z ∉ F` (so `z ≠ z_a` and `z ≠ v₀`).
Given sub-levels `(m₁, B_sub)` and `(m₂, B_sub)` with `1 + cost m₁ + cost m₂ ≤ cost m_out` and a
sub-level blockedness budget hypothesis:
- Either `(B_sub = 165 ∧ 1000 * rk_bad₂ ≤ 151 * n)`
- Or `(B_sub = 410 ∧ 1000 * rk_bad₂ ≤ 400 * n)`
- Or `(B_sub = 73 ∧ 1000 * rk_bad₂ < 50 * n)`
where `rk_bad₂ = (M.eRk ((col_A(z) ∩ F) ∪ NonfixedBlk_{m₂, B_sub}(z))).toNat`,
the arriving token `A i₀ v₀` MUST be spanned by the fixed + `(m₁, B_sub)`-blocked tokens of column `z`:
`A i₀ v₀ ∈ insert a S ∧ A i₀ v₀ ∈ M.closure ((col_A(z) ∩ F) ∪ NonfixedBlk_{m₁, B_sub}(z))`! -/
lemma two_refresh_arrival
    {M : Matroid ℕ} {n j : ℕ} (hn : 10000 ≤ n) (hsize : 10000 * (70 + 12 * j + 3) ≤ 73 * n)
    (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    (hcap : ∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n → 1000 * T.ncard ≤ n ^ 2)
    {F S : Set ℕ} {a : ℕ}
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i)
    {z_a : Fin n}
    (haux_ind : ∀ u, u ≠ z_a → M.Indep (insert a S ∩ Set.range fun i => A i u))
    {m_out m₁ m₂ B_sub : ℕ}
    (hcost : 1 + cost m₁ + cost m₂ ≤ cost m_out)
    (_hm_le : m₂ ≤ m₁)
    {i₀ v₀ z : Fin n} (hi₀v₀F : A i₀ v₀ ∉ F) (hi₀zF : A i₀ z ∉ F)
    {Z₀ : Finset (Fin n)} (hv₀Z₀ : v₀ ∈ Z₀) (hzaZ₀ : z_a ∈ Z₀)
    (htree₀ : Z₀.card + cost m_out ≤ 70 + 12 * j + 3)
    (hz_not_Z₀ : z ∉ Z₀)
    (hfail₀ : ¬ ValidOp M B F S a A (cost m_out) Z₀ i₀ v₀ z)
    (Blk₂_rows : Finset (Fin n))
    (hBlk₂_cover : ∀ r : Fin n, A r z ∈ F ∨ Blocked M j B F S a A z_a m₂ B_sub r z → r ∈ Blk₂_rows)
    (hbud_case :
      (B_sub = 165 ∧ 1000 * (M.eRk (((Blk₂_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ))).toNat ≤ 151 * n) ∨
      (B_sub = 410 ∧ 1000 * (M.eRk (((Blk₂_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ))).toNat ≤ 400 * n) ∨
      (B_sub = 73 ∧ 1000 * (M.eRk (((Blk₂_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ))).toNat < 50 * n))
    (Blk₁_tok : Finset ℕ)
    (hBlk₁_cover : ∀ r : Fin n, r ≠ i₀ →
      (A r z ∈ F ∨ Blocked M j B F S a A z_a m₁ B_sub r z) → A r z ∈ Blk₁_tok) :
    A i₀ v₀ ∈ insert a S ∧ A i₀ v₀ ∈ M.closure (Blk₁_tok : Set ℕ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hglob_inj := (row_col_global_injective hrank hB hD hA).2.2
  have hcol_inj := (row_col_global_injective hrank hB hD hA).2.1
  let S_plus : Set ℕ := insert a S
  have hza_z : z ≠ z_a := fun h => hz_not_Z₀ (h ▸ hzaZ₀)
  have hzv₀ : z ≠ v₀ := fun h => hz_not_Z₀ (h ▸ hv₀Z₀)
  -- 1. Single exchange `(i₀, v₀) ↔ (i₀, z)` cannot succeed!
  have hnot_1 : ¬ M.Indep (S_plus ∩ Set.range fun i => if i = i₀ then A i₀ v₀ else A i z) := by
    intro hind
    exact hfail₀ (validOp_single hA (by have := cost_mono (Nat.zero_le m_out); simp [cost] at this; omega)
      hv₀Z₀ hz_not_Z₀ hi₀v₀F hi₀zF hind)
  have ⟨heS, _he_cl⟩ := not_indep_replace_one_imp (haux_ind z hza_z) (mem_ground_of_cell hB hA i₀ v₀) hnot_1
  refine ⟨heS, ?_⟩
  -- 2. Extract a supporting row `i₁ ≠ i₀` in column `z`!
  -- Let `S_act₀` be the rows `r ≠ i₀` with `A r z ∈ S_plus`.
  let S_act₀ : Finset (Fin n) := (Finset.univ.erase i₀).filter (fun r => A r z ∈ S_plus)
  have hcolMinus_eq : colMinus A S_plus z i₀ = ((S_act₀.image (fun r => A r z) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [colMinus, S_act₀, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, r, hrer, rfl⟩
      exact ⟨r, ⟨hrer, hxS⟩, rfl⟩
    · rintro ⟨r, ⟨hrer, hxS⟩, rfl⟩
      exact ⟨hxS, r, hrer, rfl⟩
  have hI₀_ind : M.Indep ((S_act₀.image (fun r => A r z) : Finset ℕ) : Set ℕ) := by
    rw [← hcolMinus_eq]
    exact (haux_ind z hza_z).subset (colMinus_subset_col A S_plus z i₀)
  -- Suppose for contradiction `A i₀ v₀ ∉ M.closure (Blk₁_tok : Set ℕ)`!
  by_contra hnot_cl_Blk₁
  -- Filter `S_act₀` into `B₁_rows` (those fixed or `(m₁, B_sub)`-blocked) and `U₁_rows` (unblocked)!
  let B₁_rows : Finset (Fin n) := S_act₀.filter (fun r => A r z ∈ F ∨ Blocked M j B F S a A z_a m₁ B_sub r z)
  have hB₁_sub_Blk₁ : (((B₁_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ)) ⊆ (Blk₁_tok : Set ℕ) := by
    rintro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rcases Finset.mem_filter.mp hr with ⟨hrS, hfb⟩
    exact Finset.mem_coe.mpr (hBlk₁_cover r (Finset.ne_of_mem_erase (Finset.mem_filter.mp hrS).1) hfb)
  have he_not_cl_B₁ : A i₀ v₀ ∉ M.closure (((B₁_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ)) :=
    fun hcl => hnot_cl_Blk₁ (M.closure_mono hB₁_sub_Blk₁ hcl)
  have hnot_ind_ins : ¬ M.Indep (insert (A i₀ v₀) (((S_act₀.image (fun r => A r z) : Finset ℕ) : Set ℕ))) := by
    rw [← hcolMinus_eq]
    rw [range_replace_one_of_mem A S_plus z i₀ heS] at hnot_1
    exact hnot_1
  -- Apply `two_step_matroid_core` in reverse (or `exists_insert_of_encard_lt`) to get `i₁ ∈ S_act₀ \ B₁_rows`
  -- such that `M.Indep (insert (A i₀ v₀) (((S_act₀.erase i₁).image (fun r => A r z))))`!
  -- Wait: we ALREADY have `two_step_matroid_core`! Apply `two_step_matroid_core` with `f := fun r => A r z`,
  -- `i₁_dummy := i₀`, `BadRows := B₁_rows`, `e₁' := A i₀ v₀`!!
  have hi₀_not_B₁ : i₀ ∉ B₁_rows := fun hm =>
    (Finset.ne_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1) rfl
  have hB₁_img_eq : S_plus ∩ ((B₁_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ) =
      ((B₁_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ) := by
    rw [Set.inter_eq_self_of_subset_right]
    rintro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
  have hcore₀ := two_step_matroid_core S_plus (fun r => A r z) i₀ (hcol_inj z).injOn
    (by simpa [colMinus] using (haux_ind z hza_z).subset (colMinus_subset_col A S_plus z i₀))
    B₁_rows hi₀_not_B₁ (mem_ground_of_cell hB hA i₀ v₀)
    (by
      rintro ⟨_, hxI⟩
      obtain ⟨r, _, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
      have hp := hglob_inj (show A (r, z).1 (r, z).2 = A (i₀, v₀).1 (i₀, v₀).2 from hEq)
      exact hzv₀ (congrArg Prod.snd hp))
    (by rw [hB₁_img_eq]; exact fun ⟨_, hcl⟩ => he_not_cl_B₁ hcl)
  rcases hcore₀ with h1_ok | ⟨i₁, hi₁₀, hi₁_not_B₁, hstep₁⟩
  · exact hnot_1 h1_ok
  let f_arr : Fin n → ℕ := fun r => if r = i₀ then A i₀ v₀ else A r z
  have hex_outside : ∃ e₂' ∈ M.E, e₂' ∉ M.closure (colMinus A S_plus z i₀) := by
    by_contra hno
    have hE_sub : M.E ⊆ M.closure (colMinus A S_plus z i₀) := by
      intro y hyE
      by_contra hynot
      exact hno ⟨y, hyE, hynot⟩
    have hrk_ge : n ≤ (M.eRk (M.closure (colMinus A S_plus z i₀))).toNat := by
      have h1 : (n : ℕ∞) ≤ ((M.eRk (M.closure (colMinus A S_plus z i₀))).toNat : ℕ∞) := by
        rw [coe_eRk_toNat hrank _, ← hrank, ← M.eRk_ground]
        exact M.eRk_mono hE_sub
      exact_mod_cast h1
    have hrk_lt := eRk_closure_colMinus_lt hn1 hrank A S_plus z i₀
    omega
  obtain ⟨e_wit, he_wit_E, he_wit_not_cl⟩ := hex_outside
  have hind_wit := hstep₁ e_wit he_wit_E (fun ⟨_, hcl⟩ => he_wit_not_cl hcl)
  let J₁_arr : Set ℕ := S_plus ∩ (((Finset.univ.erase i₁).image f_arr : Finset ℕ) : Set ℕ)
  have hJ₁_arr_sub : J₁_arr ⊆
      S_plus ∩ Set.range (fun r => if r = i₀ then A i₀ v₀ else if r = i₁ then e_wit else A r z) := by
    rintro y ⟨hyS, hyI⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyI)
    have hr1 : r ≠ i₁ := Finset.ne_of_mem_erase hr
    refine ⟨hyS, r, ?_⟩
    by_cases hr0 : r = i₀
    · subst hr0; simp [f_arr]
    · simp [f_arr, hr0, hr1]
  have hJ₁_arr_ind : M.Indep J₁_arr := hind_wit.subset hJ₁_arr_sub
  -- Also prove `A i₁ z ∈ S_plus` (if `A i₁ z ∉ S_plus`, then `insert (A i₀ v₀) (colMinus z i₀) ⊆ J₁_arr`,
  -- contradicting `hnot_ind_ins`!)
  have hAi₁z_S : A i₁ z ∈ S_plus := by
    by_contra hnotS
    apply hnot_ind_ins
    rw [← hcolMinus_eq]
    refine hJ₁_arr_ind.subset ?_
    rintro y (rfl | ⟨hyS, hyI⟩)
    · exact ⟨heS, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i₀,
        Finset.mem_erase.mpr ⟨hi₁₀.symm, Finset.mem_univ i₀⟩, by simp [f_arr]⟩)⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyI)
      have hr0 : r ≠ i₀ := Finset.ne_of_mem_erase hr
      have hr1 : r ≠ i₁ := fun h => hnotS (h ▸ hyS)
      exact ⟨hyS, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r,
        Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ r⟩, by simp [f_arr, hr0]⟩)⟩
  -- Since `A i₁ z ∈ S_plus`, `i₁ ∈ S_act₀`, and `i₁ ∉ B₁_rows`, row `(i₁, z)` is nonfixed AND `(m₁, B_sub)`-UNBLOCKED!
  have hi₁_Sact₀ : i₁ ∈ S_act₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ i₁⟩, hAi₁z_S⟩
  have hi₁_unblk : A i₁ z ∉ F ∧ Succeeds M j B F S a A z_a m₁ B_sub i₁ z := by
    have hnot : ¬ (A i₁ z ∈ F ∨ Blocked M j B F S a A z_a m₁ B_sub i₁ z) :=
      fun h => hi₁_not_B₁ (Finset.mem_filter.mpr ⟨hi₁_Sact₀, h⟩)
    have hnf : A i₁ z ∉ F := fun h => hnot (Or.inl h)
    have hsuc : Succeeds M j B F S a A z_a m₁ B_sub i₁ z := by
      by_contra hns
      exact hnot (Or.inr hns)
    exact ⟨hnf, hsuc⟩
  -- 3. Now apply `two_step_matroid_core` to `f_arr` around vacated row `i₁`!
  -- Define `τ` and `Heavy` for `J₁_arr`:
  have hJ₁_arr_rk_lt : (M.eRk (S_plus ∩ M.closure J₁_arr)).toNat < n := by
    have hsub : M.eRk (S_plus ∩ M.closure J₁_arr) ≤ M.eRk (M.closure J₁_arr) :=
      M.eRk_mono Set.inter_subset_right
    have h1 : (M.eRk (S_plus ∩ M.closure J₁_arr)).toNat ≤ (M.eRk J₁_arr).toNat := by
      rw [← eRk_toNat_closure J₁_arr]
      exact eRk_toNat_mono hrank Set.inter_subset_right
    let W_arr : Finset ℕ := (Finset.univ.erase i₁).image f_arr
    have h2 : (M.eRk J₁_arr).toNat ≤ W_arr.card :=
      (eRk_toNat_mono hrank Set.inter_subset_right).trans (eRk_toNat_le_card_finset hrank W_arr)
    have h3 : W_arr.card ≤ n - 1 := by
      calc W_arr.card
          ≤ (Finset.univ.erase i₁).card := Finset.card_image_le
        _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
    omega
  let τ : ℕ := if B_sub = 165 then 157 else if B_sub = 410 then 402 else 65
  let H_set : Set ℕ := S_plus ∩ M.closure J₁_arr
  let Heavy : Finset (Fin n) := Finset.univ.filter fun r =>
    τ * n < 1000 * (Finset.univ.filter fun w => A r w ∈ H_set).card
  have hHeavy_card : τ * Heavy.card ≤ n := by
    refine card_heavy_rows_le hn1 hrank hB hD hcap hA hJ₁_arr_rk_lt τ Heavy ?_
    intro r hr
    exact ⟨Finset.univ.filter fun w => A r w ∈ H_set,
      fun w hw => (Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hr).2⟩
  -- Define `BadRows := ({i₀} ∪ Blk₂_rows ∪ Heavy).erase i₁`!
  let BadRows : Finset (Fin n) := (({i₀} : Finset (Fin n)) ∪ Blk₂_rows ∪ Heavy).erase i₁
  have hi₁_not_BadRows : i₁ ∉ BadRows := Finset.notMem_erase i₁ _
  let W_bad : Set ℕ := S_plus ∩ ((BadRows.image f_arr : Finset ℕ) : Set ℕ)
  -- Bound `(M.eRk W_bad).toNat`:
  -- Every element of `BadRows.image f_arr` is either `A i₀ v₀` (1 element), in `Blk₂_rows.image (A · z)`,
  -- or in `Heavy.image (A · z)`!
  have hW_bad_sub : W_bad ⊆
      ({A i₀ v₀} : Set ℕ) ∪ (((Blk₂_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ) ∪
        (((Heavy.image (fun r => A r z) : Finset ℕ) : Set ℕ))) := by
    rintro x ⟨_, hxI⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
    have hr_u := Finset.mem_of_mem_erase hr
    by_cases hr0 : r = i₀
    · subst hr0; simp [f_arr]
    · simp only [f_arr, if_neg hr0]
      rcases Finset.mem_union.mp hr_u with hr12 | hrH
      · rcases Finset.mem_union.mp hr12 with hr0' | hrB2
        · exact False.elim (hr0 (Finset.mem_singleton.mp hr0'))
        · exact Set.mem_union_right _ (Set.mem_union_left _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hrB2)))
      · exact Set.mem_union_right _ (Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hrH)))
  have hW_bad_rk : (M.eRk W_bad).toNat ≤
      1 + (M.eRk (((Blk₂_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ))).toNat + Heavy.card := by
    have h1 := eRk_toNat_mono hrank hW_bad_sub
    have h2 := eRk_toNat_union_le hrank ({A i₀ v₀} : Set ℕ)
      (((Blk₂_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ) ∪
        (((Heavy.image (fun r => A r z) : Finset ℕ) : Set ℕ)))
    have h3 := eRk_toNat_union_le hrank
      (((Blk₂_rows.image (fun r => A r z) : Finset ℕ) : Set ℕ))
      (((Heavy.image (fun r => A r z) : Finset ℕ) : Set ℕ))
    have hsing : (M.eRk ({A i₀ v₀} : Set ℕ)).toNat ≤ 1 := by
      have hs : ({A i₀ v₀} : Set ℕ) = (({A i₀ v₀} : Finset ℕ) : Set ℕ) := by simp
      rw [hs]
      exact (eRk_toNat_le_card_finset hrank {A i₀ v₀}).trans (by simp)
    have hHrk : (M.eRk (((Heavy.image (fun r => A r z) : Finset ℕ) : Set ℕ))).toNat ≤ Heavy.card :=
      (eRk_toNat_le_card_finset hrank _).trans Finset.card_image_le
    omega
  -- Run Operation 1 on `(i₁, z)` at `(m₁, B_sub)` with `Z₁ := insert z Z₀` and
  -- `D₁_ban := Finset.univ.filter (fun w => A i₁ w ∈ S_plus ∩ M.closure W_bad)`!
  let Z₁ : Finset (Fin n) := insert z Z₀
  let D₁_ban : Finset (Fin n) := Finset.univ.filter (fun w => A i₁ w ∈ S_plus ∧ A i₁ w ∈ M.closure W_bad)
  have hD₁_card : D₁_ban.card ≤ (M.eRk W_bad).toNat :=
    card_row_mem_closure_le hrank hB hD hA i₁ W_bad D₁_ban (fun w hw => (Finset.mem_filter.mp hw).2.2)
  have hZ₁_tree : Z₁.card + cost m₁ ≤ 70 + 12 * j + 3 := by
    rw [Finset.card_insert_of_notMem hz_not_Z₀]
    omega
  have hZ₁_card_bound : 10000 * Z₁.card ≤ 73 * n := by omega
  have hbud₁ : 1000 * (Z₁ ∪ D₁_ban).card ≤ B_sub * n := by
    have hu : (Z₁ ∪ D₁_ban).card ≤ Z₁.card + D₁_ban.card := Finset.card_union_le _ _
    rcases hbud_case with ⟨rfl, hb2⟩ | ⟨rfl, hb2⟩ | ⟨rfl, hb2⟩
    · have hH : 157 * Heavy.card ≤ n := by simpa [τ] using hHeavy_card
      omega
    · have hH : 402 * Heavy.card ≤ n := by simpa [τ] using hHeavy_card
      omega
    · have hH : 65 * Heavy.card ≤ n := by simpa [τ] using hHeavy_card
      omega
  obtain ⟨w₁, hw₁_not_D₁, hval₁⟩ :=
    hi₁_unblk.2 Z₁ D₁_ban (Finset.mem_insert_self z Z₀) (Finset.mem_insert_of_mem hzaZ₀) hZ₁_tree hbud₁
  have hw₁_avoid : ¬ (A i₁ w₁ ∈ S_plus ∧ A i₁ w₁ ∈ M.closure W_bad) :=
    fun h => hw₁_not_D₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, h⟩)
  -- Check `f_arr` injectivity on `Finset.univ.erase i₁` and `A i₁ w₁ ∉ J₁_arr`:
  have hf_arr_inj : Set.InjOn f_arr ((Finset.univ.erase i₁ : Finset (Fin n)) : Set (Fin n)) := by
    intro r₁ _hr₁ r₂ _hr₂ hEq
    dsimp [f_arr] at hEq
    by_cases h10 : r₁ = i₀ <;> by_cases h20 : r₂ = i₀
    · rw [h10, h20]
    · rw [if_pos h10, if_neg h20] at hEq
      have hp := hglob_inj (show A (i₀, v₀).1 (i₀, v₀).2 = A (r₂, z).1 (r₂, z).2 from hEq)
      exact False.elim (hzv₀ (congrArg Prod.snd hp).symm)
    · rw [if_neg h10, if_pos h20] at hEq
      have hp := hglob_inj (show A (r₁, z).1 (r₁, z).2 = A (i₀, v₀).1 (i₀, v₀).2 from hEq)
      exact False.elim (hzv₀ (congrArg Prod.snd hp))
    · rw [if_neg h10, if_neg h20] at hEq
      exact hcol_inj z hEq
  have hw₁_not_J₁ : A i₁ w₁ ∉ J₁_arr := by
    rintro ⟨_, hxI⟩
    obtain ⟨r, hr, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxI)
    have hr1 : r ≠ i₁ := Finset.ne_of_mem_erase hr
    dsimp [f_arr] at hEq
    by_cases hr0 : r = i₀
    · rw [if_pos hr0] at hEq
      have hp := hglob_inj (show A (i₀, v₀).1 (i₀, v₀).2 = A (i₁, w₁).1 (i₁, w₁).2 from hEq)
      exact hi₁₀ (congrArg Prod.fst hp).symm
    · rw [if_neg hr0] at hEq
      have hp := hglob_inj (show A (r, z).1 (r, z).2 = A (i₁, w₁).1 (i₁, w₁).2 from hEq)
      exact hr1 (congrArg Prod.fst hp)
  have hcore₁ := two_step_matroid_core S_plus f_arr i₁ hf_arr_inj hJ₁_arr_ind
    BadRows hi₁_not_BadRows (mem_ground_of_cell hB hA i₁ w₁) hw₁_not_J₁ hw₁_avoid
  rcases hcore₁ with h1_done | ⟨i₂, hi₂₁, hi₂_not_Bad, hstep₂⟩
  · -- 1 refresh already restored column `z`!
    have hcol_eq : (fun r => if r = i₁ then A i₁ w₁ else f_arr r) =
        (fun r => if r = i₀ then A i₀ v₀ else if r = i₁ then A i₁ w₁ else A r z) := by
      funext r
      dsimp [f_arr]
      by_cases hr0 : r = i₀
      · subst hr0; simp [hi₁₀.symm]
      · simp [hr0]
    rw [hcol_eq] at h1_done
    exact hfail₀ (validOp_glue1 hrank hB hD hA (by omega : 1 + cost m₁ ≤ cost m_out)
      hi₁₀ hv₀Z₀ hz_not_Z₀ hi₀v₀F hi₀zF hval₁ h1_done)
  -- 4. Otherwise, Operation 2 refreshes `(i₂, z)` at `(m₂, B_sub)` avoiding `H_set = S_plus ∩ M.closure J₁_arr`!
  have hi₂_not_union : i₂ ∉ ({i₀} : Finset (Fin n)) ∪ Blk₂_rows ∪ Heavy :=
    fun hm => hi₂_not_Bad (Finset.mem_erase.mpr ⟨hi₂₁, hm⟩)
  have hi₂₀ : i₂ ≠ i₀ := fun h => hi₂_not_union
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
  have hi₂_not_Blk₂ : i₂ ∉ Blk₂_rows := fun h => hi₂_not_union
    (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hi₂_not_Heavy : i₂ ∉ Heavy := fun h => hi₂_not_union
    (Finset.mem_union_right _ h)
  have hi₂_unblk : A i₂ z ∉ F ∧ Succeeds M j B F S a A z_a m₂ B_sub i₂ z := by
    have hnot : ¬ (A i₂ z ∈ F ∨ Blocked M j B F S a A z_a m₂ B_sub i₂ z) :=
      fun h => hi₂_not_Blk₂ (hBlk₂_cover i₂ h)
    refine ⟨fun h => hnot (Or.inl h), ?_⟩
    by_contra hns
    exact hnot (Or.inr hns)
  rcases hval₁ with ⟨U₁, D₁, hU₁_disj, hU₁_card, _hw₁U₁, _hw₁F, hD₁_range, hD₁_fix, hD₁_out, hD₁_z, hD₁_t, hD₁_ind⟩
  let Z₂ : Finset (Fin n) := Z₁ ∪ U₁
  let D₂_ban : Finset (Fin n) := Finset.univ.filter (fun w => A i₂ w ∈ H_set)
  have hD₂_card : 1000 * D₂_ban.card ≤ τ * n := by
    by_contra hgt
    dsimp [D₂_ban] at hgt
    exact hi₂_not_Heavy (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, by omega⟩)
  have hZ₂_tree : Z₂.card + cost m₂ ≤ 70 + 12 * j + 3 := by
    have hu : Z₂.card ≤ Z₁.card + U₁.card := Finset.card_union_le _ _
    rw [Finset.card_insert_of_notMem hz_not_Z₀] at hu
    omega
  have hZ₂_card_bound : 10000 * Z₂.card ≤ 73 * n := by omega
  have hbud₂ : 1000 * (Z₂ ∪ D₂_ban).card ≤ B_sub * n := by
    have hu : (Z₂ ∪ D₂_ban).card ≤ Z₂.card + D₂_ban.card := Finset.card_union_le _ _
    rcases hbud_case with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hD2 : 1000 * D₂_ban.card ≤ 157 * n := by simpa [τ] using hD₂_card
      omega
    · have hD2 : 1000 * D₂_ban.card ≤ 402 * n := by simpa [τ] using hD₂_card
      omega
    · have hD2 : 1000 * D₂_ban.card ≤ 65 * n := by simpa [τ] using hD₂_card
      omega
  obtain ⟨w₂, hw₂_not_D₂, hval₂⟩ :=
    hi₂_unblk.2 Z₂ D₂_ban
      (Finset.mem_union_left _ (Finset.mem_insert_self z Z₀))
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem hzaZ₀))
      hZ₂_tree hbud₂
  have hw₂_avoid : ¬ (A i₂ w₂ ∈ S_plus ∧ A i₂ w₂ ∈ M.closure J₁_arr) :=
    fun h => hw₂_not_D₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, h⟩)
  have h2_done := hstep₂ (A i₂ w₂) (mem_ground_of_cell hB hA i₂ w₂) hw₂_avoid
  have hcol_eq2 : (fun r => if r = i₁ then A i₁ w₁ else if r = i₂ then A i₂ w₂ else f_arr r) =
      (fun r => if r = i₀ then A i₀ v₀ else if r = i₁ then A i₁ w₁ else if r = i₂ then A i₂ w₂ else A r z) := by
    funext r
    dsimp [f_arr]
    by_cases hr0 : r = i₀
    · subst hr0; simp [hi₁₀.symm, hi₂₀.symm]
    · simp [hr0]
  rw [hcol_eq2] at h2_done
  exact hfail₀ (validOp_glue2 hrank hB hD hA hcost hi₁₀ hi₂₀ hi₂₁ hv₀Z₀ hz_not_Z₀ hi₀v₀F hi₀zF
    hU₁_disj hU₁_card hD₁_range hD₁_fix hD₁_out hD₁_z hD₁_t hD₁_ind hval₂ h2_done)

end RotaR3H2Proof


/-!
# Part 3: Higher-Level Rank Contraction over `F`, Final Single-Token Activation, and `OMA.solution`
-/

namespace RotaR3H2Proof

open Set

/- ### Cost Recurrence Equality for Pools `U` and `V` -/

lemma cost_step_U : 1 + cost 1 + cost 1 ≤ cost 2 := by
  simp [cost]

lemma cost_step_V (i_cur : ℕ) (hi : 1 ≤ i_cur) :
    1 + cost (i_cur + 1) + cost 2 ≤ cost (i_cur + 2) := by
  rcases Nat.exists_eq_add_of_le hi with ⟨s, rfl⟩
  rcases s with _ | s'
  · simp [cost]
  · have h1 : 1 + (s' + 1) + 1 = s' + 3 := by omega
    have h2 : 1 + (s' + 1) + 2 = (s' + 1) + 3 := by omega
    rw [h1, h2]
    simp [cost]
    omega

/- ### Main Theorem `OMA.R_wp_rota_s_basis_conjecture_R3.H2` -/

set_option maxHeartbeats 500000 in
theorem prove_H2 : OMA.R_wp_rota_s_basis_conjecture_R3.H2 := by
  intro M n j hn hsize hrank B hB hD hcap F hFX hF_rk hbest S _hSX hFS A hA hcols a ha
  classical
  have hn1 : 1 ≤ n := by omega
  have hnpos_Q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hXfin : (⋃ i, B i).Finite := union_bases_finite hrank hB
  have hFfin : F.Finite := hXfin.subset hFX
  have ⟨_hrow_inj, hcol_inj, hglob_inj⟩ := row_col_global_injective hrank hB hD hA
  -- Locate the unique activation cell `(i_a, z_a)` with `A i_a z_a = a`!
  have haX : a ∈ ⋃ i, B i := ha.1
  have ha_not_S : a ∉ S := ha.2
  have ha_not_F : a ∉ F := fun h => ha_not_S (hFS h)
  obtain ⟨i_a, hi_a⟩ := Set.mem_iUnion.mp haX
  rw [← hA i_a] at hi_a
  obtain ⟨z_a, hza_eq⟩ := hi_a
  let S_plus : Set ℕ := insert a S
  -- Every auxiliary column `z ≠ z_a` already has `M.Indep (insert a S ∩ col_A z)`!
  have haux_ind : ∀ z : Fin n, z ≠ z_a → M.Indep (S_plus ∩ Set.range fun i => A i z) := by
    intro z hza
    have ha_not_col : a ∉ Set.range (fun i => A i z) := by
      rintro ⟨i, hi_eq⟩
      have hp := hglob_inj (show A (i, z).1 (i, z).2 = A (i_a, z_a).1 (i_a, z_a).2 from hi_eq.trans hza_eq.symm)
      exact hza (congrArg Prod.snd hp)
    have hinter_eq : S_plus ∩ Set.range (fun i => A i z) = S ∩ Set.range (fun i => A i z) := by
      ext y
      simp only [S_plus, Set.mem_inter_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | hyS, hyR⟩
        · exact False.elim (ha_not_col hyR)
        · exact ⟨hyS, hyR⟩
      · rintro ⟨hyS, hyR⟩
        exact ⟨Or.inr hyS, hyR⟩
    rw [hinter_eq]
    exact hcols z
  -- 1. Construct level-0 data `(G151, G400, x, y, g, h)`!
  obtain ⟨G151, G400, x, y, g, h, hG151, hG400, hg_eq, hh_eq, hnested, hcross, hthin, hthick⟩ :=
    level_zero_construction hn hsize hrank hB hD hcap hFX hF_rk hFS hA hcols haux_ind
  refine ⟨x, y, g, h, hnested, hcross, hthin, hthick, ?_⟩
  -- 2. Given `(b, k)` with `(b = 151 ∧ k = g) ∨ (b = 400 ∧ k = h)`, construct `r, u, v`!
  intro b k hbk
  let Frow : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun v => A i v ∈ F)
  have hFrow_card : ∀ i, 1000 * (Frow i).card ≤ 25 * n := by
    intro i
    have h1 : (Frow i).card ≤ (M.eRk F).toNat := by
      refine card_row_mem_closure_le hrank hB hD hA i F (Frow i) ?_
      intro w hw
      have hFE : F ⊆ M.E := hFX.trans (Set.iUnion_subset fun r => (hB r).subset_ground)
      exact M.subset_closure F hFE (Finset.mem_filter.mp hw).2
    omega
  -- Define blocked cell finsets `BlkCells m` and blocked token finsets `T_tok m` at budget `73`!
  let BlkCells : ℕ → Finset (Fin n × Fin n) := fun m =>
    Finset.univ.filter (fun p => A p.1 p.2 ∉ F ∧ Blocked M j B F S a A z_a m 73 p.1 p.2)
  let T_tok : ℕ → Finset ℕ := fun m => (BlkCells m).image (fun p => A p.1 p.2)
  let ColFixedAndBlk : ℕ → Fin n → Finset (Fin n) := fun m z =>
    Finset.univ.filter (fun i => A i z ∈ F ∨ Blocked M j B F S a A z_a m 73 i z)
  let ColNonfixedBlk : ℕ → Fin n → Finset ℕ := fun m z =>
    (Finset.univ.filter (fun i => A i z ∉ F ∧ Blocked M j B F S a A z_a m 73 i z)).image (fun i => A i z)
  have hT_sub_X : ∀ m, ((T_tok m : Finset ℕ) : Set ℕ) ⊆ ⋃ i, B i := by
    intro m y hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact mem_union_of_cell hA p.1 p.2
  have hT_disj_F : ∀ m, Disjoint ((T_tok m : Finset ℕ) : Set ℕ) F := by
    intro m
    rw [Set.disjoint_left]
    intro y hyT hyF
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyT)
    exact (Finset.mem_filter.mp hp).2.1 hyF
  have hT_anti : ∀ {m₁ m₂}, m₁ ≤ m₂ → T_tok m₂ ⊆ T_tok m₁ := by
    intro m₁ m₂ hm
    refine Finset.image_subset_image fun p hp => ?_
    rcases (Finset.mem_filter.mp hp).2 with ⟨hnf, hblk⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnf, blocked_anti_level hm hblk⟩
  have hT_card_eq_sum : ∀ m, (T_tok m).card = ∑ z : Fin n, (ColNonfixedBlk m z).card := by
    intro m
    rw [Finset.card_image_of_injective _ hglob_inj]
    have hbij : BlkCells m = (Finset.univ.sigma fun z : Fin n =>
        Finset.univ.filter (fun i => A i z ∉ F ∧ Blocked M j B F S a A z_a m 73 i z)).map
      ⟨fun s => (s.2, s.1), fun s₁ s₂ h => by
        rcases s₁ with ⟨z1, i1⟩; rcases s₂ with ⟨z2, i2⟩; cases h; rfl⟩ := by
      ext ⟨i, z⟩
      simp only [BlkCells, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      constructor
      · intro h
        exact ⟨⟨z, i⟩, h, rfl⟩
      · rintro ⟨⟨z', i'⟩, h, hEq⟩
        cases hEq; exact h
    rw [hbij, Finset.card_map, Finset.card_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.card_image_of_injective _ (hcol_inj z)]
  have hColFB_sub : ∀ m z,
      (((ColFixedAndBlk m z).image (fun i => A i z) : Finset ℕ) : Set ℕ) ⊆
        ((T_tok m : Finset ℕ) : Set ℕ) ∪ F := by
    intro m z y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rcases (Finset.mem_filter.mp hi).2 with hF | hblk
    · exact Set.mem_union_right _ hF
    · by_cases hF' : A i z ∈ F
      · exact Set.mem_union_right _ hF'
      · exact Set.mem_union_left _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun p : Fin n × Fin n => A p.1 p.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, z), hF', hblk⟩)))
  -- Normalized relative ranks `d_rk` and `r`:
  let d_rk : ℕ → ℕ := fun i =>
    if i ≤ 4 + j then (M.eRk (((T_tok (i + 1) : Finset ℕ) : Set ℕ) ∪ F)).toNat - (M.eRk F).toNat else 0
  let r : ℕ → ℚ := fun i => (1000 * (d_rk i : ℚ)) / (n : ℚ)
  have hd_rk_eq : ∀ i, i ≤ 4 + j →
      (M.eRk F).toNat + d_rk i = (M.eRk (((T_tok (i + 1) : Finset ℕ) : Set ℕ) ∪ F)).toNat := by
    intro i hi
    have hle : (M.eRk F).toNat ≤ (M.eRk (((T_tok (i + 1) : Finset ℕ) : Set ℕ) ∪ F)).toNat :=
      eRk_toNat_mono hrank Set.subset_union_right
    simp only [d_rk, if_pos hi]
    omega
  -- Regular column pools `U_pool, V_pool` and proportions `u, v`:
  let U_pool : Finset (Fin n) := Finset.univ.filter fun z =>
    z = z_a ∨ 1000 * (M.eRk (((ColFixedAndBlk 1 z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat < 50 * n
  let V_pool : Finset (Fin n) := Finset.univ.filter fun z =>
    z = z_a ∨ 1000 * (M.eRk (((ColFixedAndBlk 2 z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat < 50 * n
  let u : ℚ := (1000 * (U_pool.card : ℚ)) / (n : ℚ)
  let v : ℚ := (1000 * (V_pool.card : ℚ)) / (n : ℚ)
  have hr_nonneg : ∀ i, 0 ≤ r i := fun _ => by positivity
  -- Helper: witness extraction for `Blocked m 73 i₀ v₀` (`m ≤ 5 + j`)!
  have hex_wit73 : ∀ {m : ℕ} {i₀ v₀ : Fin n},
      Blocked M j B F S a A z_a m 73 i₀ v₀ →
      ∃ Z₀ D₀ : Finset (Fin n),
        v₀ ∈ Z₀ ∧ z_a ∈ Z₀ ∧
        Z₀.card + cost m ≤ 70 + 12 * j + 3 ∧
        1000 * (Z₀ ∪ D₀).card ≤ 73 * n ∧
        ∀ w, w ∉ D₀ → ¬ ValidOp M B F S a A (cost m) Z₀ i₀ v₀ w := by
    intro m i₀ v₀ hblk
    dsimp [Blocked, Succeeds] at hblk
    by_contra hno
    apply hblk
    intro Z_tree D_ban hv₀ hza htree hbud
    by_contra hnw
    exact hno ⟨Z_tree, D_ban, hv₀, hza, htree, hbud, fun w hw hvop => hnw ⟨w, hw, hvop⟩⟩
  -- 3. Prove `(k - 98) * r 0 ≤ k * b`!
  have hfirst_bound : (k - 98) * r 0 ≤ k * b := by
    -- Unify `(b = 151, k = g, G_reg = G151, B_sub = 165)` and `(b = 400, k = h, G_reg = G400, B_sub = 410)`!
    have hcase : ∃ (B_sub b_nat : ℕ) (G_reg : Finset (Fin n)),
        b = (b_nat : ℚ) ∧ k = (1000 * (G_reg.card : ℚ)) / (n : ℚ) ∧
        (∀ z ∈ G_reg, z ≠ z_a ∧
          ∀ Exc : Finset (Fin n),
            (∀ i ∈ Exc, A i z ∈ F ∨ Blocked M j B F S a A z_a 0 B_sub i z) →
            1000 * Exc.card ≤ b_nat * n) ∧
        ((B_sub = 165 ∧ b_nat = 151) ∨ (B_sub = 410 ∧ b_nat = 400)) := by
      rcases hbk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨165, 151, G151, by norm_num, hg_eq, hG151, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨410, 400, G400, by norm_num, hh_eq, hG400, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨B_sub, b_nat, G_reg, rfl, rfl, hGreg, hBb_cases⟩ := hcase
    rcases le_or_gt ((1000 * (G_reg.card : ℚ)) / (n : ℚ)) 98 with hkle | _hkgt
    · have h1 : ((1000 * (G_reg.card : ℚ)) / (n : ℚ) - 98) * r 0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hr_nonneg 0)
      have h2 : (0 : ℚ) ≤ ((1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (b_nat : ℚ) := by positivity
      exact h1.trans h2
    obtain ⟨J₀, hJ₀_sub, hJ₀_card, hJ₀_rel⟩ :=
      exists_rel_basis_over_F hrank hB hFX (T_tok 1) (hT_sub_X 1) (hT_disj_F 1)
    have hJ₀_d : J₀.card = d_rk 0 := by
      simp only [d_rk, Nat.zero_le, ↓reduceIte, zero_add]
      exact hJ₀_card
    -- Map each `e ∈ J₀` to its unique cell `p_e ∈ BlkCells 1` and witness `(Z_e, D_e)`!
    have hex_cell : ∀ e : ℕ, ∃ (p : Fin n × Fin n) (Z_e D_e : Finset (Fin n)),
        e ∈ J₀ →
          A p.1 p.2 = e ∧ A p.1 p.2 ∉ F ∧
          p.2 ∈ Z_e ∧ z_a ∈ Z_e ∧
          Z_e.card + cost 1 ≤ 70 + 12 * j + 3 ∧
          1000 * (Z_e ∪ D_e).card ≤ 73 * n ∧
          ∀ w, w ∉ D_e → ¬ ValidOp M B F S a A (cost 1) Z_e p.1 p.2 w := by
      intro e
      by_cases he : e ∈ J₀
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hJ₀_sub he)
        rcases (Finset.mem_filter.mp hp).2 with ⟨hnf, hblk⟩
        obtain ⟨Z_e, D_e, h1, h2, h3, h4, h5⟩ := hex_wit73 hblk
        exact ⟨p, Z_e, D_e, fun _ => ⟨rfl, hnf, h1, h2, h3, h4, h5⟩⟩
      · exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), ∅, ∅, fun h => False.elim (he h)⟩
    choose p_cell Z_wit D_wit hwit using hex_cell
    let Exc0 : Fin n → Finset (Fin n) := fun z =>
      Finset.univ.filter (fun i => A i z ∈ F ∨ Blocked M j B F S a A z_a 0 B_sub i z)
    -- Double-count pairs `(e, z) ∈ J₀ × G_reg` with `e ∈ M.closure (F ∪ ((Exc0 z).image (A · z)))`!
    let Hit : Finset (ℕ × Fin n) := (J₀.product G_reg).filter fun q =>
      q.1 ∈ M.closure (F ∪ (((Exc0 q.2).image (fun i => A i q.2) : Finset ℕ) : Set ℕ))
    have hHit_row : ∀ e ∈ J₀,
        ((1000 * (G_reg.card : ℚ)) / (n : ℚ) - 98) * (n : ℚ) ≤
          1000 * ((G_reg.filter fun z => (e, z) ∈ Hit).card : ℚ) := by
      intro e he
      obtain ⟨rfl_e, hnf, hp2Z, hzaZ, htreeZ, hbudZ, hfailZ⟩ := hwit e he
      let Avail : Finset (Fin n) := G_reg \ ((Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1)
      have hAvail_sub : Avail ⊆ G_reg.filter (fun z => (e, z) ∈ Hit) := by
        intro z hz
        have hzG : z ∈ G_reg := (Finset.mem_sdiff.mp hz).1
        have hz_out : z ∉ (Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1 := (Finset.mem_sdiff.mp hz).2
        have hz_not_Z : z ∉ Z_wit e := fun h => hz_out (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hz_not_D : z ∉ D_wit e := fun h => hz_out (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hiz_not_F : A (p_cell e).1 z ∉ F := fun h =>
          hz_out (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩))
        have hExc_card : 1000 * (Exc0 z).card ≤ b_nat * n :=
          (hGreg z hzG).2 (Exc0 z) (fun i hi => (Finset.mem_filter.mp hi).2)
        have hExc_rk : 1000 * (M.eRk (((Exc0 z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat ≤ b_nat * n := by
          have hrk_le := (eRk_toNat_le_card_finset hrank ((Exc0 z).image (fun i => A i z))).trans Finset.card_image_le
          exact (Nat.mul_le_mul_left 1000 hrk_le).trans hExc_card
        have hbud_case :
            (B_sub = 165 ∧ 1000 * (M.eRk (((Exc0 z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat ≤ 151 * n) ∨
            (B_sub = 410 ∧ 1000 * (M.eRk (((Exc0 z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat ≤ 400 * n) ∨
            (B_sub = 73 ∧ 1000 * (M.eRk (((Exc0 z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat < 50 * n) := by
          rcases hBb_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, hExc_rk⟩
          · exact Or.inr (Or.inl ⟨rfl, hExc_rk⟩)
        have ⟨_, hcl⟩ := two_refresh_arrival hn hsize hrank hB hD hcap hA haux_ind
          (by simp [cost] : 1 + cost 0 + cost 0 ≤ cost 1) le_rfl
          hnf hiz_not_F hp2Z hzaZ htreeZ hz_not_Z (hfailZ z hz_not_D)
          (Exc0 z) (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩) hbud_case
          ((Exc0 z).image (fun i => A i z))
          (fun r _ hr => Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩))
        rw [rfl_e] at hcl
        refine Finset.mem_filter.mpr ⟨hzG, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hzG⟩, ?_⟩⟩
        exact M.closure_mono Set.subset_union_right hcl
      have hcard_le := Finset.card_le_card hAvail_sub
      have hsdiff : G_reg.card ≤ Avail.card + (Z_wit e ∪ D_wit e).card + (Frow (p_cell e).1).card := by
        have hsub : G_reg ⊆ Avail ∪ ((Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1) := fun z hz => by
          by_cases h' : z ∈ (Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1
          · exact Finset.mem_union_right _ h'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h'⟩)
        calc G_reg.card
            ≤ (Avail ∪ ((Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1)).card := Finset.card_le_card hsub
          _ ≤ Avail.card + ((Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1).card := Finset.card_union_le _ _
          _ ≤ Avail.card + ((Z_wit e ∪ D_wit e).card + (Frow (p_cell e).1).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = Avail.card + (Z_wit e ∪ D_wit e).card + (Frow (p_cell e).1).card := by omega
      have hnat : 1000 * G_reg.card ≤ 1000 * (G_reg.filter fun z => (e, z) ∈ Hit).card + 98 * n := by
        have hf := hFrow_card (p_cell e).1
        omega
      have hq : 1000 * (G_reg.card : ℚ) ≤
          1000 * ((G_reg.filter fun z => (e, z) ∈ Hit).card : ℚ) + 98 * (n : ℚ) := by exact_mod_cast hnat
      have hdiv : ((1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (n : ℚ) = 1000 * (G_reg.card : ℚ) :=
        div_mul_cancel₀ _ hnpos_Q.ne'
      linarith
    have hHit_col : ∀ z ∈ G_reg, 1000 * (J₀.filter fun e => (e, z) ∈ Hit).card ≤ b_nat * n := by
      intro z hzG
      have hrel := hJ₀_rel ((Exc0 z).image (fun i => A i z))
        (J₀.filter fun e => (e, z) ∈ Hit) (Finset.filter_subset _ _)
        (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2)
      have hle : (J₀.filter fun e => (e, z) ∈ Hit).card ≤ (Exc0 z).card :=
        hrel.trans Finset.card_image_le
      exact (Nat.mul_le_mul_left 1000 hle).trans ((hGreg z hzG).2 (Exc0 z) (fun i hi => (Finset.mem_filter.mp hi).2))
    -- Equate row sum and column sum of `Hit.card`!
    have hHit_sum_row : Hit.card = ∑ e ∈ J₀, (G_reg.filter fun z => (e, z) ∈ Hit).card := by
      have hbij : Hit = (J₀.sigma fun e => G_reg.filter fun z => (e, z) ∈ Hit).map
        ⟨fun s => (s.1, s.2), fun s₁ s₂ h => by rcases s₁ with ⟨a1, b1⟩; rcases s₂ with ⟨a2, b2⟩; cases h; rfl⟩ := by
        ext ⟨e, z⟩
        simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter]
        constructor
        · intro h
          have he : e ∈ J₀ := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
          have hz : z ∈ G_reg := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
          exact ⟨⟨e, z⟩, ⟨he, hz, h⟩, rfl⟩
        · rintro ⟨⟨e', z'⟩, ⟨_, _, h⟩, hEq⟩
          cases hEq; exact h
      conv_lhs => rw [hbij]
      rw [Finset.card_map, Finset.card_sigma]
    have hHit_sum_col : Hit.card = ∑ z ∈ G_reg, (J₀.filter fun e => (e, z) ∈ Hit).card := by
      have hbij : Hit = (G_reg.sigma fun z => J₀.filter fun e => (e, z) ∈ Hit).map
        ⟨fun s => (s.2, s.1), fun s₁ s₂ h => by rcases s₁ with ⟨a1, b1⟩; rcases s₂ with ⟨a2, b2⟩; cases h; rfl⟩ := by
        ext ⟨e, z⟩
        simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter]
        constructor
        · intro h
          have he : e ∈ J₀ := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
          have hz : z ∈ G_reg := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
          exact ⟨⟨z, e⟩, ⟨hz, he, h⟩, rfl⟩
        · rintro ⟨⟨z', e'⟩, ⟨_, _, h⟩, hEq⟩
          cases hEq; exact h
      conv_lhs => rw [hbij]
      rw [Finset.card_map, Finset.card_sigma]
    have hrow_sum_Q : (J₀.card : ℚ) * (((1000 * (G_reg.card : ℚ)) / (n : ℚ) - 98) * (n : ℚ)) ≤
        1000 * (Hit.card : ℚ) := by
      have hs := Finset.sum_le_sum fun e he => hHit_row e he
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
      have hc : (Hit.card : ℚ) = ∑ e ∈ J₀, ((G_reg.filter fun z => (e, z) ∈ Hit).card : ℚ) := by
        rw [hHit_sum_row, Nat.cast_sum]
      linarith
    have hcol_sum_Q : 1000 * (Hit.card : ℚ) ≤ (G_reg.card : ℚ) * ((b_nat : ℚ) * (n : ℚ)) := by
      have hs : ∑ z ∈ G_reg, 1000 * (J₀.filter fun e => (e, z) ∈ Hit).card ≤
          ∑ _z ∈ G_reg, b_nat * n := Finset.sum_le_sum fun z hz => hHit_col z hz
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, ← hHit_sum_col] at hs
      have hq := Nat.cast_le (α := ℚ).mpr hs
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hq
      exact hq
    have hcomb := hrow_sum_Q.trans hcol_sum_Q
    rw [hJ₀_d] at hcomb
    have hr0_mul : r 0 * (n : ℚ) = 1000 * (d_rk 0 : ℚ) := div_mul_cancel₀ _ hnpos_Q.ne'
    have hk_mul : ((1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (n : ℚ) = 1000 * (G_reg.card : ℚ) :=
      div_mul_cancel₀ _ hnpos_Q.ne'
    have hn2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    have hmul2 : (((1000 * (G_reg.card : ℚ)) / (n : ℚ) - 98) * r 0) * (n : ℚ) ^ 2 ≤
        (((1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (b_nat : ℚ)) * (n : ℚ) ^ 2 := by
      calc (((1000 * (G_reg.card : ℚ)) / (n : ℚ) - 98) * r 0) * (n : ℚ) ^ 2
          = (r 0 * (n : ℚ)) * (((1000 * (G_reg.card : ℚ)) / (n : ℚ) - 98) * (n : ℚ)) := by ring
        _ = 1000 * ((d_rk 0 : ℚ) * (((1000 * (G_reg.card : ℚ)) / (n : ℚ) - 98) * (n : ℚ))) := by
            rw [hr0_mul]; ring
        _ ≤ 1000 * ((G_reg.card : ℚ) * ((b_nat : ℚ) * (n : ℚ))) :=
            mul_le_mul_of_nonneg_left hcomb (by norm_num)
        _ = (1000 * (G_reg.card : ℚ)) * (b_nat : ℚ) * (n : ℚ) := by ring
        _ = (((1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (n : ℚ)) * (b_nat : ℚ) * (n : ℚ) := by
            rw [hk_mul]
        _ = (((1000 * (G_reg.card : ℚ)) / (n : ℚ)) * (b_nat : ℚ)) * (n : ℚ) ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul2 hn2_pos
  -- 4. Unified Pool-Size Lower Bound (`5 * 1000 ≤ 5 * p + 4 * r i₀` whenever `i₀ ≤ 4 + j` and `r i₀ ≤ 930`):
  have hpool_lb : ∀ (i₀ : ℕ) (hi₀ : i₀ ≤ 4 + j) (hr_le : r i₀ ≤ 930),
      let Pool := Finset.univ.filter fun z =>
        z = z_a ∨ 1000 * (M.eRk (((ColFixedAndBlk (i₀ + 1) z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat < 50 * n
      let p : ℚ := (1000 * (Pool.card : ℚ)) / (n : ℚ)
      (M.eRk (((T_tok (i₀ + 1) : Finset ℕ) : Set ℕ) ∪ F)).toNat < n ∧
      5 * 1000 ≤ 5 * p + 4 * r i₀ := by
    intro i₀ hi₀ hr_le Pool p
    have hd_bound : 1000 * (d_rk i₀ : ℚ) ≤ 930 * (n : ℚ) := by
      have hmul := mul_le_mul_of_nonneg_right hr_le hnpos_Q.le
      have hdiv : r i₀ * (n : ℚ) = 1000 * (d_rk i₀ : ℚ) := div_mul_cancel₀ _ hnpos_Q.ne'
      linarith
    have hd_nat : 1000 * d_rk i₀ ≤ 930 * n := by exact_mod_cast hd_bound
    have hrk_sum := hd_rk_eq i₀ hi₀
    have hrk_lt : (M.eRk (((T_tok (i₀ + 1) : Finset ℕ) : Set ℕ) ∪ F)).toNat < n := by omega
    refine ⟨hrk_lt, ?_⟩
    by_cases hsmall : 1000 * (M.eRk (((T_tok (i₀ + 1) : Finset ℕ) : Set ℕ) ∪ F)).toNat < 50 * n
    · -- Every column `z` satisfies the `< 50 * n` rank bound, so `Pool = Finset.univ` (`p = 1000`)!
      have hPool_all : Pool = Finset.univ := by
        ext z
        simp only [Pool, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        right
        have hmono := eRk_toNat_mono hrank (hColFB_sub (i₀ + 1) z)
        omega
      have hp_1000 : p = 1000 := by
        dsimp [p]
        rw [hPool_all, Finset.card_fin, mul_div_cancel_right₀ _ hnpos_Q.ne']
      rw [hp_1000]
      linarith [hr_nonneg i₀]
    · -- `50 * n ≤ 1000 * rk(T_tok ∪ F)`, so `25 ≤ r i₀`, while `cap` forces `980 ≤ p`!
      have hr_ge_25 : (25 : ℚ) ≤ r i₀ := by
        have hnat25 : 25 * n ≤ 1000 * d_rk i₀ := by omega
        have hq25 : 25 * (n : ℚ) ≤ 1000 * (d_rk i₀ : ℚ) := by exact_mod_cast hnat25
        have hdiv : r i₀ * (n : ℚ) = 1000 * (d_rk i₀ : ℚ) := div_mul_cancel₀ _ hnpos_Q.ne'
        have hmul : 25 * (n : ℚ) ≤ r i₀ * (n : ℚ) := by linarith
        exact le_of_mul_le_mul_right hmul hnpos_Q
      let Comp : Finset (Fin n) := Finset.univ \ Pool
      have hComp_card : Comp.card + Pool.card = n := by
        have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Pool)
        rw [Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have hComp_sum : 50 * n * Comp.card ≤ 1000 * ∑ z : Fin n, (ColFixedAndBlk (i₀ + 1) z).card := by
        have h1 : ∑ _z ∈ Comp, 50 * n ≤ ∑ z ∈ Comp, 1000 * (ColFixedAndBlk (i₀ + 1) z).card := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hnotP : z ∉ Pool := (Finset.mem_sdiff.mp hz).2
          have hge : 50 * n ≤ 1000 * (M.eRk (((ColFixedAndBlk (i₀ + 1) z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat := by
            by_contra hlt
            exact hnotP (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Or.inr (by omega)⟩)
          have hrk_card := (eRk_toNat_le_card_finset hrank ((ColFixedAndBlk (i₀ + 1) z).image (fun i => A i z))).trans Finset.card_image_le
          exact hge.trans (Nat.mul_le_mul_left 1000 hrk_card)
        rw [Finset.sum_const, smul_eq_mul, mul_comm Comp.card] at h1
        exact h1.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ Comp)).trans (by rw [Finset.mul_sum]))
      -- Bound `1000 * ∑ z, (ColFixedAndBlk (i₀ + 1) z).card ≤ n ^ 2` by `cap` on `T_tok (i₀ + 1) ∪ F`!
      let AllFB : Finset (Fin n × Fin n) :=
        (Finset.univ.sigma (ColFixedAndBlk (i₀ + 1))).map
          ⟨fun s => (s.2, s.1), fun s₁ s₂ h => by rcases s₁ with ⟨a1, b1⟩; rcases s₂ with ⟨a2, b2⟩; cases h; rfl⟩
      have hAllFB_card : AllFB.card = ∑ z : Fin n, (ColFixedAndBlk (i₀ + 1) z).card := by
        simp [AllFB, Finset.card_sigma]
      have hAllFB_cap : 1000 * AllFB.card ≤ n ^ 2 := by
        refine card_cells_in_nonspanning_le hrank hB hD hcap hA hrk_lt AllFB ?_
        intro q hq
        simp only [AllFB, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨⟨z, i⟩, hi, hEq⟩
        cases hEq
        exact hColFB_sub (i₀ + 1) z (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
      rw [hAllFB_card] at hAllFB_cap
      have h50 : (50 * Comp.card) * n ≤ n * n := by
        have h' := hComp_sum.trans hAllFB_cap
        rw [sq] at h'
        linarith
      have hComp_le : 50 * Comp.card ≤ n := Nat.le_of_mul_le_mul_right h50 (by omega : 0 < n)
      have hp_ge_980 : (980 : ℚ) ≤ p := by
        have hnat980 : 980 * n ≤ 1000 * Pool.card := by omega
        have hq980 : 980 * (n : ℚ) ≤ 1000 * (Pool.card : ℚ) := by exact_mod_cast hnat980
        have hdiv : p * (n : ℚ) = 1000 * (Pool.card : ℚ) := div_mul_cancel₀ _ hnpos_Q.ne'
        exact le_of_mul_le_mul_right (by linarith : 980 * (n : ℚ) ≤ p * (n : ℚ)) hnpos_Q
      linarith
  -- 5. Unified Rank-Contraction Lemma `(p - 98) * r (i_cur + 1) ≤ 40 * r i_cur`!
  have hrank_step : ∀ (m_pool i_cur : ℕ)
      (hi_lt : i_cur < 4 + j)
      (hm_le : m_pool ≤ i_cur + 1)
      (hcost_step : 1 + cost (i_cur + 1) + cost m_pool ≤ cost (i_cur + 2))
      (hrk_nonspan : (M.eRk (((T_tok (i_cur + 1) : Finset ℕ) : Set ℕ) ∪ F)).toNat < n),
      let Pool := Finset.univ.filter fun z =>
        z = z_a ∨ 1000 * (M.eRk (((ColFixedAndBlk m_pool z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat < 50 * n
      let p : ℚ := (1000 * (Pool.card : ℚ)) / (n : ℚ)
      (p - 98) * r (i_cur + 1) ≤ 40 * r i_cur := by
    intro m_pool i_cur hi_lt hm_le hcost_step hrk_nonspan Pool p
    rcases le_or_gt p 98 with hple | _hpgt
    · have h1 : (p - 98) * r (i_cur + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hr_nonneg (i_cur + 1))
      have h2 : (0 : ℚ) ≤ 40 * r i_cur := by linarith [hr_nonneg i_cur]
      exact h1.trans h2
    -- Apply `hbest` to `(T_tok (i_cur + 1) : Set ℕ) ∪ F`!
    have hT_best : 25 * (T_tok (i_cur + 1)).card ≤ n * d_rk i_cur := by
      let Tset : Set ℕ := ((T_tok (i_cur + 1) : Finset ℕ) : Set ℕ)
      have hTU_X : Tset ∪ F ⊆ ⋃ i, B i := Set.union_subset (hT_sub_X _) hFX
      have hb := hbest (Tset ∪ F) hTU_X hrk_nonspan
      have hncard : (Tset ∪ F).ncard = (T_tok (i_cur + 1)).card + F.ncard := by
        rw [Set.ncard_union_eq (hT_disj_F (i_cur + 1)) (Finset.finite_toSet _) hFfin,
          Set.ncard_coe_finset]
      rw [hncard, ← hd_rk_eq i_cur (by omega), Nat.mul_add, Nat.mul_add] at hb
      omega
    -- Extract relative basis `J_next ⊆ T_tok (i_cur + 2)` over `F`!
    obtain ⟨J_next, hJn_sub, hJn_card, hJn_rel⟩ :=
      exists_rel_basis_over_F hrank hB hFX (T_tok (i_cur + 2)) (hT_sub_X _) (hT_disj_F _)
    have hJn_d : J_next.card = d_rk (i_cur + 1) := by
      have hi1 : i_cur + 1 ≤ 4 + j := by omega
      simp only [d_rk, if_pos hi1]
      exact hJn_card
    have hex_cell : ∀ e : ℕ, ∃ (p_c : Fin n × Fin n) (Z_e D_e : Finset (Fin n)),
        e ∈ J_next →
          A p_c.1 p_c.2 = e ∧ A p_c.1 p_c.2 ∉ F ∧
          p_c.2 ∈ Z_e ∧ z_a ∈ Z_e ∧
          Z_e.card + cost (i_cur + 2) ≤ 70 + 12 * j + 3 ∧
          1000 * (Z_e ∪ D_e).card ≤ 73 * n ∧
          ∀ w, w ∉ D_e → ¬ ValidOp M B F S a A (cost (i_cur + 2)) Z_e p_c.1 p_c.2 w := by
      intro e
      by_cases he : e ∈ J_next
      · obtain ⟨p_c, hp_c, rfl⟩ := Finset.mem_image.mp (hJn_sub he)
        rcases (Finset.mem_filter.mp hp_c).2 with ⟨hnf, hblk⟩
        obtain ⟨Z_e, D_e, h1, h2, h3, h4, h5⟩ := hex_wit73 hblk
        exact ⟨p_c, Z_e, D_e, fun _ => ⟨rfl, hnf, h1, h2, h3, h4, h5⟩⟩
      · exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), ∅, ∅, fun h => False.elim (he h)⟩
    choose p_cell Z_wit D_wit hwit using hex_cell
    -- Double-count `(e, z) ∈ J_next × Pool` with `e ∈ M.closure (F ∪ ColNonfixedBlk (i_cur + 1) z)`!
    let Hit : Finset (ℕ × Fin n) := (J_next.product Pool).filter fun q =>
      q.1 ∈ M.closure (F ∪ ((ColNonfixedBlk (i_cur + 1) q.2 : Finset ℕ) : Set ℕ))
    have hHit_row : ∀ e ∈ J_next,
        (p - 98) * (n : ℚ) ≤ 1000 * ((Pool.filter fun z => (e, z) ∈ Hit).card : ℚ) := by
      intro e he
      obtain ⟨rfl_e, hnf, hp2Z, hzaZ, htreeZ, hbudZ, hfailZ⟩ := hwit e he
      let Avail : Finset (Fin n) := Pool \ ((Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1)
      have hAvail_sub : Avail ⊆ Pool.filter (fun z => (e, z) ∈ Hit) := by
        intro z hz
        have hzP : z ∈ Pool := (Finset.mem_sdiff.mp hz).1
        have hz_out : z ∉ (Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1 := (Finset.mem_sdiff.mp hz).2
        have hz_not_Z : z ∉ Z_wit e := fun h => hz_out (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hz_not_D : z ∉ D_wit e := fun h => hz_out (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hiz_not_F : A (p_cell e).1 z ∉ F := fun h =>
          hz_out (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩))
        have hza_z : z ≠ z_a := fun h => hz_not_Z (h ▸ hzaZ)
        have hPool_rk : 1000 * (M.eRk (((ColFixedAndBlk m_pool z).image (fun i => A i z) : Finset ℕ) : Set ℕ)).toNat < 50 * n := by
          rcases (Finset.mem_filter.mp hzP).2 with hEq | hlt
          · exact False.elim (hza_z hEq)
          · exact hlt
        have ⟨_, hcl⟩ := two_refresh_arrival hn hsize hrank hB hD hcap hA haux_ind
          hcost_step hm_le hnf hiz_not_F hp2Z hzaZ htreeZ hz_not_Z (hfailZ z hz_not_D)
          (ColFixedAndBlk m_pool z)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
          (Or.inr (Or.inr ⟨rfl, hPool_rk⟩))
          ((ColFixedAndBlk (i_cur + 1) z).image (fun i => A i z))
          (fun r _ hr => Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩))
        rw [rfl_e] at hcl
        have hsub_cl : (((ColFixedAndBlk (i_cur + 1) z).image (fun i => A i z) : Finset ℕ) : Set ℕ) ⊆
            F ∪ ((ColNonfixedBlk (i_cur + 1) z : Finset ℕ) : Set ℕ) := by
          rintro y hy
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          rcases (Finset.mem_filter.mp hr).2 with hF | hblk
          · exact Set.mem_union_left _ hF
          · by_cases hF' : A r z ∈ F
            · exact Set.mem_union_left _ hF'
            · exact Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hF', hblk⟩)))
        refine Finset.mem_filter.mpr ⟨hzP, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hzP⟩, ?_⟩⟩
        exact M.closure_mono hsub_cl hcl
      have hcard_le := Finset.card_le_card hAvail_sub
      have hsdiff : Pool.card ≤ Avail.card + (Z_wit e ∪ D_wit e).card + (Frow (p_cell e).1).card := by
        have hsub : Pool ⊆ Avail ∪ ((Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1) := fun z hz => by
          by_cases h' : z ∈ (Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1
          · exact Finset.mem_union_right _ h'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h'⟩)
        calc Pool.card
            ≤ (Avail ∪ ((Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1)).card := Finset.card_le_card hsub
          _ ≤ Avail.card + ((Z_wit e ∪ D_wit e) ∪ Frow (p_cell e).1).card := Finset.card_union_le _ _
          _ ≤ Avail.card + ((Z_wit e ∪ D_wit e).card + (Frow (p_cell e).1).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = Avail.card + (Z_wit e ∪ D_wit e).card + (Frow (p_cell e).1).card := by omega
      have hnat : 1000 * Pool.card ≤ 1000 * (Pool.filter fun z => (e, z) ∈ Hit).card + 98 * n := by
        have hf := hFrow_card (p_cell e).1
        omega
      have hq : 1000 * (Pool.card : ℚ) ≤
          1000 * ((Pool.filter fun z => (e, z) ∈ Hit).card : ℚ) + 98 * (n : ℚ) := by exact_mod_cast hnat
      have hdiv : p * (n : ℚ) = 1000 * (Pool.card : ℚ) := div_mul_cancel₀ _ hnpos_Q.ne'
      linarith
    have hHit_col : ∀ z ∈ Pool,
        (J_next.filter fun e => (e, z) ∈ Hit).card ≤ (ColNonfixedBlk (i_cur + 1) z).card := by
      intro z _
      exact hJn_rel (ColNonfixedBlk (i_cur + 1) z) (J_next.filter fun e => (e, z) ∈ Hit)
        (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2)
    have hHit_sum_row : Hit.card = ∑ e ∈ J_next, (Pool.filter fun z => (e, z) ∈ Hit).card := by
      have hbij : Hit = (J_next.sigma fun e => Pool.filter fun z => (e, z) ∈ Hit).map
        ⟨fun s => (s.1, s.2), fun s₁ s₂ h => by rcases s₁ with ⟨a1, b1⟩; rcases s₂ with ⟨a2, b2⟩; cases h; rfl⟩ := by
        ext ⟨e, z⟩
        simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter]
        constructor
        · intro h
          have he : e ∈ J_next := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
          have hz : z ∈ Pool := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
          exact ⟨⟨e, z⟩, ⟨he, hz, h⟩, rfl⟩
        · rintro ⟨⟨e', z'⟩, ⟨_, _, h⟩, hEq⟩
          cases hEq; exact h
      conv_lhs => rw [hbij]
      rw [Finset.card_map, Finset.card_sigma]
    have hHit_sum_col : Hit.card = ∑ z ∈ Pool, (J_next.filter fun e => (e, z) ∈ Hit).card := by
      have hbij : Hit = (Pool.sigma fun z => J_next.filter fun e => (e, z) ∈ Hit).map
        ⟨fun s => (s.2, s.1), fun s₁ s₂ h => by rcases s₁ with ⟨a1, b1⟩; rcases s₂ with ⟨a2, b2⟩; cases h; rfl⟩ := by
        ext ⟨e, z⟩
        simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter]
        constructor
        · intro h
          have he : e ∈ J_next := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
          have hz : z ∈ Pool := (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
          exact ⟨⟨z, e⟩, ⟨hz, he, h⟩, rfl⟩
        · rintro ⟨⟨z', e'⟩, ⟨_, _, h⟩, hEq⟩
          cases hEq; exact h
      conv_lhs => rw [hbij]
      rw [Finset.card_map, Finset.card_sigma]
    have hcol_nat : 25 * Hit.card ≤ n * d_rk i_cur := by
      have h1 : Hit.card ≤ (T_tok (i_cur + 1)).card := by
        rw [hHit_sum_col, hT_card_eq_sum (i_cur + 1)]
        exact (Finset.sum_le_sum fun z hz => hHit_col z hz).trans
          (Finset.sum_le_sum_of_subset (Finset.subset_univ Pool))
      exact (Nat.mul_le_mul_left 25 h1).trans hT_best
    have hrow_Q : (J_next.card : ℚ) * ((p - 98) * (n : ℚ)) ≤ 1000 * (Hit.card : ℚ) := by
      have hs := Finset.sum_le_sum fun e he => hHit_row e he
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
      have hc : (Hit.card : ℚ) = ∑ e ∈ J_next, ((Pool.filter fun z => (e, z) ∈ Hit).card : ℚ) := by
        rw [hHit_sum_row, Nat.cast_sum]
      linarith
    have hcol_Q : 25 * (Hit.card : ℚ) ≤ (n : ℚ) * (d_rk i_cur : ℚ) := by
      have hq := Nat.cast_le (α := ℚ).mpr hcol_nat
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hq
      exact hq
    rw [hJn_d] at hrow_Q
    have hr_cur_mul : r i_cur * (n : ℚ) = 1000 * (d_rk i_cur : ℚ) := div_mul_cancel₀ _ hnpos_Q.ne'
    have hr_nxt_mul : r (i_cur + 1) * (n : ℚ) = 1000 * (d_rk (i_cur + 1) : ℚ) := div_mul_cancel₀ _ hnpos_Q.ne'
    have hn2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    have hmul2 : ((p - 98) * r (i_cur + 1)) * (n : ℚ) ^ 2 ≤ (40 * r i_cur) * (n : ℚ) ^ 2 := by
      calc ((p - 98) * r (i_cur + 1)) * (n : ℚ) ^ 2
          = (r (i_cur + 1) * (n : ℚ)) * ((p - 98) * (n : ℚ)) := by ring
        _ = 1000 * ((d_rk (i_cur + 1) : ℚ) * ((p - 98) * (n : ℚ))) := by rw [hr_nxt_mul]; ring
        _ ≤ 1000 * (1000 * (Hit.card : ℚ)) := mul_le_mul_of_nonneg_left hrow_Q (by norm_num)
        _ = 40000 * (25 * (Hit.card : ℚ)) := by ring
        _ ≤ 40000 * ((n : ℚ) * (d_rk i_cur : ℚ)) := mul_le_mul_of_nonneg_left hcol_Q (by norm_num)
        _ = 40 * (1000 * (d_rk i_cur : ℚ)) * (n : ℚ) := by ring
        _ = 40 * (r i_cur * (n : ℚ)) * (n : ℚ) := by rw [hr_cur_mul]
        _ = (40 * r i_cur) * (n : ℚ) ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul2 hn2_pos
  -- 6. Assemble the existential `(r, u, v)` and prove all implications including Final Activation!
  refine ⟨r, u, v, hr_nonneg, hfirst_bound, ?_⟩
  intro hr0_le
  obtain ⟨hrk1_lt, hu_lb⟩ := hpool_lb 0 (by omega) hr0_le
  have hu_step : (u - 98) * r 1 ≤ 40 * r 0 :=
    hrank_step 1 0 (by omega) le_rfl cost_step_U hrk1_lt
  refine ⟨hu_lb, hu_step, ?_⟩
  intro hr1_le
  obtain ⟨hrk2_lt, hv_lb⟩ := hpool_lb 1 (by omega) (hr1_le.trans (by norm_num))
  have hv_steps : ∀ i, 1 ≤ i → i < 4 + j → (v - 98) * r (i + 1) ≤ 40 * r i := by
    intro i hi1 hilt
    have hT_sub2 : (((T_tok (i + 1) : Finset ℕ) : Set ℕ) ∪ F) ⊆ (((T_tok 2 : Finset ℕ) : Set ℕ) ∪ F) :=
      Set.union_subset_union_left F (Finset.coe_subset.mpr (hT_anti (by omega : 2 ≤ i + 1)))
    have hrk_i_lt : (M.eRk (((T_tok (i + 1) : Finset ℕ) : Set ℕ) ∪ F)).toNat < n :=
      lt_of_le_of_lt (eRk_toNat_mono hrank hT_sub2) hrk2_lt
    exact hrank_step 2 i hilt (by omega) (cost_step_V i hi1) hrk_i_lt
  have hunit : r (4 + j) = 0 ∨ 1000 ≤ (n : ℚ) * r (4 + j) := by
    rcases Nat.eq_zero_or_pos (d_rk (4 + j)) with hd0 | hdpos
    · left
      dsimp [r]
      rw [hd0]
      simp
    · right
      have hdiv : (n : ℚ) * r (4 + j) = 1000 * (d_rk (4 + j) : ℚ) := mul_div_cancel₀ _ hnpos_Q.ne'
      have hd1 : (1 : ℚ) ≤ (d_rk (4 + j) : ℚ) := by exact_mod_cast hdpos
      linarith
  refine ⟨hv_lb, hv_steps, hunit, ?_⟩
  -- 7. FINAL ACTIVATION (`r 2 ≤ 14 → r (4 + j) = 0 → ∃ D, ...`)!
  intro hr2_le hr_end_zero
  -- If `A` ALREADY has `M.Indep (S_plus ∩ col_A z_a)`, `D := A` works immediately!
  by_cases hza_already : M.Indep (S_plus ∩ Set.range fun i => A i z_a)
  · refine ⟨A, hA, fun z => ?_⟩
    by_cases hzz : z = z_a
    · subst hzz; exact hza_already
    · exact haux_ind z hzz
  -- Otherwise, deduce from `r (4 + j) = 0` that `(i_a, z_a)` SUCCEEDS at level `5 + j` (`budget 73`)!
  have hd_end_zero : d_rk (4 + j) = 0 := by
    have hdiv : (n : ℚ) * r (4 + j) = 1000 * (d_rk (4 + j) : ℚ) := mul_div_cancel₀ _ hnpos_Q.ne'
    rw [hr_end_zero, mul_zero] at hdiv
    have hq : (d_rk (4 + j) : ℚ) = 0 := by linarith
    exact_mod_cast hq
  have hrk_end_eq : (M.eRk (((T_tok (5 + j) : Finset ℕ) : Set ℕ) ∪ F)).toNat = (M.eRk F).toNat := by
    have h1 := hd_rk_eq (4 + j) le_rfl
    have h5 : 4 + j + 1 = 5 + j := by omega
    rw [h5, hd_end_zero, add_zero] at h1
    exact h1.symm
  have hia_za_suc : Succeeds M j B F S a A z_a (5 + j) 73 i_a z_a := by
    by_contra hblk_a
    have ha_in_T : a ∈ T_tok (5 + j) := by
      rw [← hza_eq]
      exact Finset.mem_image_of_mem (fun p : Fin n × Fin n => A p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i_a, z_a), hza_eq.symm ▸ ha_not_F, hblk_a⟩)
    have hins_sub : insert a F ⊆ ((T_tok (5 + j) : Finset ℕ) : Set ℕ) ∪ F :=
      Set.insert_subset (Set.mem_union_left _ (Finset.mem_coe.mpr ha_in_T)) Set.subset_union_right
    have hins_rk_le : (M.eRk (insert a F)).toNat ≤ (M.eRk F).toNat := by
      rw [← hrk_end_eq]
      exact eRk_toNat_mono hrank hins_sub
    have hb := hbest (insert a F) (Set.insert_subset haX hFX) (by omega)
    rw [Set.ncard_insert_of_notMem ha_not_F hFfin] at hb
    have hmul_rk := Nat.mul_le_mul_left n hins_rk_le
    omega
  -- Verify `J₁_za := S_plus ∩ ((Finset.univ.erase i_a).image (A · z_a))` is `M.Indep`!
  let J₁_za : Set ℕ := S_plus ∩ (((Finset.univ.erase i_a).image (fun i => A i z_a) : Finset ℕ) : Set ℕ)
  have hJ₁_za_sub : J₁_za ⊆ S ∩ Set.range (fun i => A i z_a) := by
    rintro y ⟨hyS, hyI⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyI)
    have hne : i ≠ i_a := Finset.ne_of_mem_erase hi
    rcases Set.mem_insert_iff.mp hyS with hEq | hyS'
    · exfalso
      have hp := hglob_inj (show A (i, z_a).1 (i, z_a).2 = A (i_a, z_a).1 (i_a, z_a).2 from hEq.trans hza_eq.symm)
      exact hne (congrArg Prod.fst hp)
    · exact ⟨hyS', Set.mem_range_self i⟩
  have hJ₁_za_ind : M.Indep J₁_za := (hcols z_a).subset hJ₁_za_sub
  -- Bound `rk(ColFixedAndBlk 3 z_a) ≤ 39 * n / 1000 < 50 * n / 1000` using `r 2 ≤ 14`!
  have hd2_nat : 1000 * d_rk 2 ≤ 14 * n := by
    have hmul := mul_le_mul_of_nonneg_right hr2_le hnpos_Q.le
    have hdiv : r 2 * (n : ℚ) = 1000 * (d_rk 2 : ℚ) := div_mul_cancel₀ _ hnpos_Q.ne'
    have hq : 1000 * (d_rk 2 : ℚ) ≤ 14 * (n : ℚ) := by linarith
    exact_mod_cast hq
  have hBlk3_rk : 1000 * (M.eRk (((ColFixedAndBlk 3 z_a).image (fun i => A i z_a) : Finset ℕ) : Set ℕ)).toNat ≤ 39 * n := by
    have hmono := eRk_toNat_mono hrank (hColFB_sub 3 z_a)
    have hrk3 : (M.eRk F).toNat + d_rk 2 = (M.eRk (((T_tok 3 : Finset ℕ) : Set ℕ) ∪ F)).toNat :=
      hd_rk_eq 2 (by omega)
    omega
  -- Define `H_za := S_plus ∩ M.closure J₁_za` and `Heavy` at threshold `τ = 65`!
  let H_za : Set ℕ := S_plus ∩ M.closure J₁_za
  have hH_za_rk : (M.eRk H_za).toNat < n := by
    have h1 : (M.eRk H_za).toNat ≤ (M.eRk J₁_za).toNat := by
      rw [← eRk_toNat_closure J₁_za]
      exact eRk_toNat_mono hrank Set.inter_subset_right
    let W_za : Finset ℕ := (Finset.univ.erase i_a).image (fun i => A i z_a)
    have h2 : (M.eRk J₁_za).toNat ≤ W_za.card :=
      (eRk_toNat_mono hrank Set.inter_subset_right).trans (eRk_toNat_le_card_finset hrank W_za)
    have h3 : W_za.card ≤ n - 1 := by
      calc W_za.card
          ≤ (Finset.univ.erase i_a).card := Finset.card_image_le
        _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i_a), Finset.card_fin]
    omega
  let Heavy : Finset (Fin n) := Finset.univ.filter fun r_row =>
    65 * n < 1000 * (Finset.univ.filter fun w => A r_row w ∈ H_za).card
  have hHeavy_card : 65 * Heavy.card ≤ n := by
    refine card_heavy_rows_le hn1 hrank hB hD hcap hA hH_za_rk 65 Heavy ?_
    intro r_row hr
    exact ⟨Finset.univ.filter fun w => A r_row w ∈ H_za,
      fun w hw => (Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hr).2⟩
  let BadRows : Finset (Fin n) := (ColFixedAndBlk 3 z_a ∪ Heavy).erase i_a
  have hia_not_Bad : i_a ∉ BadRows := Finset.notMem_erase i_a _
  let W_bad : Set ℕ := S_plus ∩ ((BadRows.image (fun i => A i z_a) : Finset ℕ) : Set ℕ)
  have hW_bad_sub : W_bad ⊆
      (((ColFixedAndBlk 3 z_a).image (fun i => A i z_a) : Finset ℕ) : Set ℕ) ∪
        (((Heavy.image (fun i => A i z_a) : Finset ℕ) : Set ℕ)) := by
    rintro y ⟨_, hyI⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyI)
    rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hi) with hiB | hiH
    · exact Set.mem_union_left _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hiB))
    · exact Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hiH))
  have hW_bad_rk : (M.eRk W_bad).toNat ≤
      (M.eRk (((ColFixedAndBlk 3 z_a).image (fun i => A i z_a) : Finset ℕ) : Set ℕ)).toNat + Heavy.card := by
    have h1 := eRk_toNat_mono hrank hW_bad_sub
    have h2 := eRk_toNat_union_le hrank
      (((ColFixedAndBlk 3 z_a).image (fun i => A i z_a) : Finset ℕ) : Set ℕ)
      (((Heavy.image (fun i => A i z_a) : Finset ℕ) : Set ℕ))
    have h3 : (M.eRk (((Heavy.image (fun i => A i z_a) : Finset ℕ) : Set ℕ))).toNat ≤ Heavy.card :=
      (eRk_toNat_le_card_finset hrank _).trans Finset.card_image_le
    omega
  -- Run Operation 1 on `(i_a, z_a)` at level `5 + j` (`cost = 47 + 12 * j`)!
  let Z₁ : Finset (Fin n) := {z_a}
  let D₁_ban : Finset (Fin n) := Finset.univ.filter (fun w => A i_a w ∈ S_plus ∧ A i_a w ∈ M.closure W_bad)
  have hD₁_card : D₁_ban.card ≤ (M.eRk W_bad).toNat :=
    card_row_mem_closure_le hrank hB hD hA i_a W_bad D₁_ban (fun w hw => (Finset.mem_filter.mp hw).2.2)
  have hZ₁_tree : Z₁.card + cost (5 + j) ≤ 70 + 12 * j + 3 := by
    rw [Finset.card_singleton, cost_five_add]
    omega
  have hbud₁ : 1000 * (Z₁ ∪ D₁_ban).card ≤ 73 * n := by
    have hu : (Z₁ ∪ D₁_ban).card ≤ 1 + D₁_ban.card := by
      simpa [Z₁] using Finset.card_union_le Z₁ D₁_ban
    omega
  obtain ⟨w₁, hw₁_not_D₁, hval₁⟩ :=
    hia_za_suc Z₁ D₁_ban (Finset.mem_singleton_self z_a) (Finset.mem_singleton_self z_a) hZ₁_tree hbud₁
  have hw₁_avoid : ¬ (A i_a w₁ ∈ S_plus ∧ A i_a w₁ ∈ M.closure W_bad) :=
    fun h => hw₁_not_D₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, h⟩)
  rcases hval₁ with ⟨U₁, D₁, hU₁_disj, hU₁_card, hw₁U₁, _hw₁F, hD₁_range, _hD₁_fix, hD₁_out, hD₁_z, hD₁_t, hD₁_ind⟩
  have hw₁_ne_za : w₁ ≠ z_a := fun h =>
    Finset.disjoint_left.mp hU₁_disj hw₁U₁ (Finset.mem_singleton.mpr h)
  have hw₁_not_J₁ : A i_a w₁ ∉ J₁_za := by
    rintro ⟨_, hyI⟩
    obtain ⟨i, _hi, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyI)
    have hp := hglob_inj (show A (i, z_a).1 (i, z_a).2 = A (i_a, w₁).1 (i_a, w₁).2 from hEq)
    exact hw₁_ne_za (congrArg Prod.snd hp).symm
  have hcore := two_step_matroid_core S_plus (fun i => A i z_a) i_a (hcol_inj z_a).injOn hJ₁_za_ind
    BadRows hia_not_Bad (mem_ground_of_cell hB hA i_a w₁) hw₁_not_J₁ hw₁_avoid
  rcases hcore with h1_done | ⟨i₂, hi₂_ne_ia, hi₂_not_Bad, hstep₂⟩
  · -- `D₁` itself is ALREADY the desired final matrix `D`!
    refine ⟨D₁, hD₁_range, fun z => ?_⟩
    by_cases hzU₁ : z ∈ U₁
    · exact hD₁_ind z hzU₁
    · by_cases hzza : z = z_a
      · subst hzza
        have hcol : (fun i => D₁ i z) = (fun i => if i = i_a then A i_a w₁ else A i z) := by
          funext i
          by_cases hia : i = i_a
          · rw [hia, if_pos rfl, hD₁_t]
          · rw [if_neg hia, hD₁_z i hia]
        rwa [hcol]
      · have hz_not_ins : z ∉ insert z_a U₁ := by simp [Finset.mem_insert, hzza, hzU₁]
        have hcol : (fun i => D₁ i z) = (fun i => A i z) := by
          funext i
          exact hD₁_out i z hz_not_ins
        rw [hcol]
        exact haux_ind z hzza
  · -- Otherwise run Operation 2 on `(i₂, z_a)` at level `3` (`cost 3 = 23`) avoiding `H_za`!
    have hi₂_not_union : i₂ ∉ ColFixedAndBlk 3 z_a ∪ Heavy :=
      fun hm => hi₂_not_Bad (Finset.mem_erase.mpr ⟨hi₂_ne_ia, hm⟩)
    have hi₂_not_Blk3 : i₂ ∉ ColFixedAndBlk 3 z_a := fun h => hi₂_not_union (Finset.mem_union_left _ h)
    have hi₂_not_Heavy : i₂ ∉ Heavy := fun h => hi₂_not_union (Finset.mem_union_right _ h)
    have hi₂_suc : Succeeds M j B F S a A z_a 3 73 i₂ z_a := by
      by_contra hblk3
      exact hi₂_not_Blk3 (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, Or.inr hblk3⟩)
    let Z₂ : Finset (Fin n) := insert z_a U₁
    let D₂_ban : Finset (Fin n) := Finset.univ.filter (fun w => A i₂ w ∈ H_za)
    have hD₂_card : 1000 * D₂_ban.card ≤ 65 * n := by
      by_contra hgt
      dsimp [D₂_ban] at hgt
      exact hi₂_not_Heavy (Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, by omega⟩)
    have hZ₂_tree : Z₂.card + cost 3 ≤ 70 + 12 * j + 3 := by
      have hza_not_U₁ : z_a ∉ U₁ := Finset.disjoint_right.mp hU₁_disj (Finset.mem_singleton_self z_a)
      rw [Finset.card_insert_of_notMem hza_not_U₁]
      rw [cost_five_add] at hU₁_card
      simp only [cost]
      omega
    have hZ₂_card_bound : 10000 * Z₂.card ≤ 73 * n := by
      simp only [cost] at hZ₂_tree
      omega
    have hbud₂ : 1000 * (Z₂ ∪ D₂_ban).card ≤ 73 * n := by
      have hu : (Z₂ ∪ D₂_ban).card ≤ Z₂.card + D₂_ban.card := Finset.card_union_le _ _
      omega
    obtain ⟨w₂, hw₂_not_D₂, hval₂⟩ :=
      hi₂_suc Z₂ D₂_ban (Finset.mem_insert_self z_a U₁) (Finset.mem_insert_self z_a U₁) hZ₂_tree hbud₂
    have hw₂_avoid : ¬ (A i₂ w₂ ∈ S_plus ∧ A i₂ w₂ ∈ M.closure J₁_za) :=
      fun h => hw₂_not_D₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, h⟩)
    have h2_done := hstep₂ (A i₂ w₂) (mem_ground_of_cell hB hA i₂ w₂) hw₂_avoid
    exact activation_glue2 hrank hB hD hA hi₂_ne_ia haux_ind
      hU₁_disj hD₁_range hD₁_out hD₁_z hD₁_t hD₁_ind hval₂ h2_done

end RotaR3H2Proof

theorem OMA.solution : OMA.R_wp_rota_s_basis_conjecture_R3.H2 :=
  RotaR3H2Proof.prove_H2
