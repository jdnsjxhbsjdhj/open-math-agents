-- Credit: @longvvy
import OMAReductions.R_wp_rota_s_basis_conjecture_R2

/-!
# Local Vacancy Exchange Data for Rota's Basis Conjecture with Small Flats (`R2.H1`)

Proves `OMA.R_wp_rota_s_basis_conjecture_R2.H1`: given a rank-`n` matroid `M` on `ℕ` with `n`
pairwise disjoint bases `B i` whose proper flats each contain at most `n - 1 + d` elements of
`⋃ i, B i`, any obstruction to a full `n × n` transversal basis arrangement yields a first
column-major failure prefix and multi-step vacancy exchange sets `E t x i` satisfying both
the initial two-circuit-row seed lower bound and the local hyperplane exchange growth bounds.
-/

namespace RotaR2H1Proof

open Set

/- ### Basic Finite Rank, Proper Flat, and Base Criteria -/

lemma closure_ne_ground_of_indep_lt {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {I : Set ℕ} (hI : M.Indep I) (hlt : I.encard < (n : ℕ∞)) :
    M.closure I ≠ M.E := by
  intro hEq
  have hrk := congrArg M.eRk hEq
  rw [M.eRk_closure_eq, hI.eRk_eq_encard, M.eRk_ground, hrank] at hrk
  exact ne_of_lt hlt hrk

lemma finset_image_encard_of_injOn {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (hinj : Set.InjOn f (S : Set α)) :
    ((S.image f : Finset β) : Set β).encard = (S.card : ℕ∞) := by
  rw [Finset.coe_image, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]

lemma isBase_range_of_indep_inj {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {f : Fin n → ℕ} (hinj : Function.Injective f) (hind : M.Indep (Set.range f)) :
    M.IsBase (Set.range f) := by
  have hfin : (Set.range f).Finite := Set.finite_range f
  apply hind.isBase_of_eRk_ge hfin
  rw [hrank, hind.eRk_eq_encard]
  have hcard : (Set.range f).encard = (n : ℕ∞) := by
    rw [← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [hcard]

/- ### Single-Element Circuit Exchange Without Explicit Circuit API -/

/-- If `I = (S.image g : Set ℕ)` is independent with `g` injective on `S`, and `e ∈ M.E` satisfies
`M.Indep {e}`, `e ∉ I`, and `¬ M.Indep (insert e I)`, then:
1. `e ∈ M.closure I`, AND
2. There exists `k ∈ S` such that `M.Indep (insert e ((S.erase k).image g : Set ℕ))`. -/
lemma exists_erase_indep_of_insert_not_indep {ι : Type*} [DecidableEq ι]
    {M : Matroid ℕ} (S : Finset ι) (g : ι → ℕ)
    (hginj : Set.InjOn g (S : Set ι))
    (hI : M.Indep ((S.image g : Finset ℕ) : Set ℕ))
    {e : ℕ} (he_ind : M.Indep ({e} : Set ℕ))
    (he_notMem : e ∉ ((S.image g : Finset ℕ) : Set ℕ))
    (hnot_ind : ¬ M.Indep (insert e ((S.image g : Finset ℕ) : Set ℕ))) :
    e ∈ M.closure ((S.image g : Finset ℕ) : Set ℕ) ∧
      ∃ k ∈ S, M.Indep (insert e (((S.erase k).image g : Finset ℕ) : Set ℕ)) := by
  classical
  let Iset : Set ℕ := ((S.image g : Finset ℕ) : Set ℕ)
  have heE : e ∈ M.E := he_ind.subset_ground (Set.mem_singleton e)
  have he_cl : e ∈ M.closure Iset := by
    rw [hI.mem_closure_iff']
    exact ⟨heE, fun hind => False.elim (hnot_ind hind)⟩
  refine ⟨he_cl, ?_⟩
  -- Pick a subset `T ⊆ S` of maximum cardinality such that `M.Indep (insert e (T.image g))`!
  let Adm : Finset (Finset ι) :=
    S.powerset.filter (fun T => M.Indep (insert e ((T.image g : Finset ℕ) : Set ℕ)))
  have hAdm_ne : Adm.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, ?_⟩⟩
    simpa using he_ind
  obtain ⟨T, hT_mem, hT_max⟩ := Adm.exists_max_image Finset.card hAdm_ne
  have hT_sub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_ind : M.Indep (insert e ((T.image g : Finset ℕ) : Set ℕ)) :=
    (Finset.mem_filter.mp hT_mem).2
  have hT_ne_S : T ≠ S := fun hEq => hnot_ind (hEq ▸ hT_ind)
  have hT_lt_S : T.card < S.card := Finset.card_lt_card (lt_of_le_of_ne hT_sub hT_ne_S)
  -- Show `T.card + 1 = S.card`; otherwise augmentation against `Iset` enlarges `T`!
  have hT_card : T.card + 1 = S.card := by
    by_contra hlt'
    have hlt2 : T.card + 1 < S.card := by omega
    let Jset : Set ℕ := insert e ((T.image g : Finset ℕ) : Set ℕ)
    have he_not_T : e ∉ ((T.image g : Finset ℕ) : Set ℕ) := fun hm =>
      he_notMem (Finset.mem_coe.mpr (Finset.image_subset_image hT_sub (Finset.mem_coe.mp hm)))
    have hJ_enc : Jset.encard = ((T.card + 1 : ℕ) : ℕ∞) := by
      dsimp [Jset]
      rw [Set.encard_insert_of_notMem he_not_T,
        finset_image_encard_of_injOn T g (hginj.mono (Finset.coe_subset.mpr hT_sub))]
      norm_cast
    have hI_enc : Iset.encard = (S.card : ℕ∞) :=
      finset_image_encard_of_injOn S g hginj
    have henc_lt : Jset.encard < Iset.encard := by
      rw [hJ_enc, hI_enc]
      exact_mod_cast hlt2
    obtain ⟨y, hy_diff, hy_ind⟩ := hT_ind.exists_insert_of_encard_lt hI henc_lt
    have hy_I : y ∈ (S.image g : Finset ℕ) := Finset.mem_coe.mp hy_diff.1
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hy_I
    have ha_not_T : a ∉ T := by
      intro haT
      apply hy_diff.2
      exact Set.mem_insert_of_mem e (Finset.mem_coe.mpr (Finset.mem_image_of_mem g haT))
    let T' : Finset ι := insert a T
    have hT'_sub : T' ⊆ S := Finset.insert_subset_iff.mpr ⟨haS, hT_sub⟩
    have hset_eq : (insert (g a) Jset : Set ℕ) =
        insert e (((T'.image g : Finset ℕ) : Set ℕ)) := by
      dsimp [Jset, T']
      rw [Finset.image_insert, Finset.coe_insert, Set.insert_comm]
    have hT'_mem : T' ∈ Adm := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT'_sub, ?_⟩
      rwa [← hset_eq]
    have hle := hT_max T' hT'_mem
    rw [Finset.card_insert_of_notMem ha_not_T] at hle
    omega
  -- Since `T ⊆ S` and `T.card + 1 = S.card`, `S \ T` has cardinality `1`!
  have hdiff_card : (S \ T).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub]
    omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hk_mem_sdiff : k ∈ S \ T := by rw [hk_eq]; exact Finset.mem_singleton_self k
  have hkS : k ∈ S := (Finset.mem_sdiff.mp hk_mem_sdiff).1
  have hT_eq_erase : T = S.erase k := by
    ext x
    constructor
    · intro hxT
      refine Finset.mem_erase.mpr ⟨?_, hT_sub hxT⟩
      intro hxk
      subst hxk
      exact (Finset.mem_sdiff.mp hk_mem_sdiff).2 hxT
    · intro hxEr
      have hxS : x ∈ S := Finset.mem_of_mem_erase hxEr
      have hxk : x ≠ k := Finset.ne_of_mem_erase hxEr
      by_contra hxnotT
      have hxsdiff : x ∈ S \ T := Finset.mem_sdiff.mpr ⟨hxS, hxnotT⟩
      rw [hk_eq, Finset.mem_singleton] at hxsdiff
      exact hxk hxsdiff
  refine ⟨k, hkS, ?_⟩
  rwa [← hT_eq_erase]

/-- Closure invariance under circuit exchange: if `I = S.image g` is independent (`g` injective on
`S`), `e ∉ I` has `¬ M.Indep (insert e I)`, `k ∈ S`, and `J = insert e ((S.erase k).image g)` is
independent, then `M.closure J = M.closure I`. -/
lemma closure_exchange_eq {ι : Type*} [DecidableEq ι]
    {M : Matroid ℕ} (S : Finset ι) (g : ι → ℕ)
    (hI : M.Indep ((S.image g : Finset ℕ) : Set ℕ))
    {e : ℕ} (heE : e ∈ M.E)
    (hnot_ind : ¬ M.Indep (insert e ((S.image g : Finset ℕ) : Set ℕ)))
    {k : ι} (hkS : k ∈ S)
    (hJ : M.Indep (insert e (((S.erase k).image g : Finset ℕ) : Set ℕ))) :
    M.closure (insert e (((S.erase k).image g : Finset ℕ) : Set ℕ)) =
      M.closure ((S.image g : Finset ℕ) : Set ℕ) := by
  let Iset : Set ℕ := ((S.image g : Finset ℕ) : Set ℕ)
  let Jset : Set ℕ := insert e (((S.erase k).image g : Finset ℕ) : Set ℕ)
  have he_cl : e ∈ M.closure Iset := by
    rw [hI.mem_closure_iff']
    exact ⟨heE, fun hind => False.elim (hnot_ind hind)⟩
  have hgk_I : g k ∈ Iset := Finset.mem_coe.mpr (Finset.mem_image_of_mem g hkS)
  have hgk_E : g k ∈ M.E := hI.subset_ground hgk_I
  have hins_eq : insert (g k) Jset = insert e Iset := by
    dsimp [Jset, Iset]
    rw [Set.insert_comm]
    congr 1
    rw [← Finset.coe_insert, ← Finset.image_insert, Finset.insert_erase hkS]
  have hgk_cl : g k ∈ M.closure Jset := by
    rw [hJ.mem_closure_iff']
    refine ⟨hgk_E, fun hind => ?_⟩
    rw [hins_eq] at hind
    exact False.elim (hnot_ind hind)
  calc M.closure Jset
      = M.closure (insert (g k) Jset) := (M.closure_insert_eq_of_mem_closure hgk_cl).symm
    _ = M.closure (insert e Iset) := by rw [hins_eq]
    _ = M.closure Iset := M.closure_insert_eq_of_mem_closure he_cl

/-- Non-circuit-row closure containment: if `I = S.image g` is independent (`k ∈ S`), `e ∈ M.E`,
and `¬ M.Indep (insert e ((S.erase k).image g))`, then `e ∈ M.closure ((S.erase k).image g)`. -/
lemma mem_closure_erase_of_not_indep {ι : Type*} [DecidableEq ι]
    {M : Matroid ℕ} (S : Finset ι) (g : ι → ℕ)
    (hI : M.Indep ((S.image g : Finset ℕ) : Set ℕ))
    {e : ℕ} (heE : e ∈ M.E) (k : ι)
    (hnot : ¬ M.Indep (insert e (((S.erase k).image g : Finset ℕ) : Set ℕ))) :
    e ∈ M.closure (((S.erase k).image g : Finset ℕ) : Set ℕ) := by
  have hsub : (((S.erase k).image g : Finset ℕ) : Set ℕ) ⊆ ((S.image g : Finset ℕ) : Set ℕ) := by
    rw [Finset.coe_subset]
    exact Finset.image_subset_image (Finset.erase_subset k S)
  have hI' : M.Indep (((S.erase k).image g : Finset ℕ) : Set ℕ) := hI.subset hsub
  rw [hI'.mem_closure_iff']
  exact ⟨heE, fun hind => False.elim (hnot hind)⟩

/- ### Row-Bijection Setup, Padding Hyperplane, and First Column-Major Failure -/

/-- Every base `B i` of a rank-`n` matroid `M` admits an injective enumeration `Fin n → ℕ`. -/
lemma exists_row_bijections {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    (B : Fin n → Set ℕ) (hB : ∀ i, M.IsBase (B i)) :
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ i, Function.Injective (A i) := by
  have hex : ∀ i : Fin n, ∃ f : Fin n → ℕ, Set.range f = B i ∧ Function.Injective f := by
    intro i
    have henc : (B i).encard = (n : ℕ∞) := (hB i).encard_eq_eRank.trans hrank
    have hfin : (B i).Finite := Set.finite_of_encard_eq_coe henc
    have hcard : hfin.toFinset.card = n := by
      have h1 : (hfin.toFinset.card : ℕ∞) = (B i).encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      rw [henc] at h1
      exact_mod_cast h1
    let e : Fin n ≃ hfin.toFinset := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    refine ⟨fun x => (e x : ℕ), ?_, fun x y hxy => e.injective (Subtype.ext hxy)⟩
    ext u
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact (Set.Finite.mem_toFinset hfin).mp (e x).2
    · intro hu
      have hu' : u ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hu
      exact ⟨e.symm ⟨u, hu'⟩, by simp⟩
  choose A hA_range hA_inj using hex
  exact ⟨A, hA_range, hA_inj⟩

/-- Any `A : Fin n → Fin n → ℕ` enumerating pairwise disjoint bases `B i` of a rank-`n` matroid
is injective in each row and globally injective as a function `Fin n × Fin n → ℕ`. -/
lemma row_and_global_injective {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    {A : Fin n → Fin n → ℕ} (hA : ∀ i, Set.range (A i) = B i) :
    (∀ i, Function.Injective (A i)) ∧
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
  refine ⟨hrow_inj, ?_⟩
  rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hEq
  dsimp at hEq
  have hi : i₁ = i₂ := by
    by_contra hne
    have hm1 : A i₁ x₁ ∈ B i₁ := by rw [← hA i₁]; exact Set.mem_range_self x₁
    have hm2 : A i₁ x₁ ∈ B i₂ := by rw [hEq, ← hA i₂]; exact Set.mem_range_self x₂
    exact Set.disjoint_left.mp (hD hne) hm1 hm2
  subst hi
  exact Prod.ext rfl (hrow_inj i₁ hEq)

/-- Translates the small-flat `ncard` bound into a `Finset.card` bound on any `Target` subset of
`Fin n × Fin n` whose `A₀`-tokens lie in a proper flat `F`. -/
lemma card_pairs_in_flat_le {M : Matroid ℕ} {n d : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    (hflat : ∀ F, M.IsFlat F → F ≠ M.E → (F ∩ ⋃ i, B i).ncard ≤ n - 1 + d)
    {A₀ : Fin n → Fin n → ℕ} (hA₀ : ∀ i, Set.range (A₀ i) = B i)
    {F : Set ℕ} (hF : M.IsFlat F) (hne : F ≠ M.E)
    (Target : Finset (Fin n × Fin n)) (hTarget : ∀ p ∈ Target, A₀ p.1 p.2 ∈ F) :
    Target.card ≤ n - 1 + d := by
  classical
  have hglob := (row_and_global_injective hrank hB hD hA₀).2
  let tok : Fin n × Fin n → ℕ := fun p => A₀ p.1 p.2
  have himg_sub : ((Target.image tok : Finset ℕ) : Set ℕ) ⊆ F ∩ ⋃ i, B i := by
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨⟨i, x⟩, hp, rfl⟩
    exact ⟨hTarget (i, x) hp, Set.mem_iUnion.mpr ⟨i, by rw [← hA₀ i]; exact Set.mem_range_self x⟩⟩
  have hfin_all : (F ∩ ⋃ i, B i).Finite := by
    refine Set.Finite.subset (Set.finite_iUnion fun i => ?_) Set.inter_subset_right
    exact Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hrank)
  have hcard_le : ((Target.image tok : Finset ℕ) : Set ℕ).ncard ≤ (F ∩ ⋃ i, B i).ncard :=
    Set.ncard_le_ncard himg_sub hfin_all
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective Target hglob] at hcard_le
  exact le_trans hcard_le (hflat F hF hne)

/-- Pads an independent subset `I₀` of size `r.1` living in rows `< r` with one element from each
row `s` (`r < s < n`) to obtain an independent set of size `n - 1` spanning a proper hyperplane. -/
lemma exists_padding_cols {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    {A₀ : Fin n → Fin n → ℕ} (hA₀ : ∀ i, Set.range (A₀ i) = B i)
    (q r : Fin n)
    (hI₀ : M.Indep (((Finset.univ.filter (· < r)).image (fun i => A₀ i q) : Finset ℕ) : Set ℕ)) :
    ∃ col_pad : Fin n → Fin n,
      let S_low : Finset (Fin n × Fin n) :=
        (Finset.univ.filter (· < r)).image (fun i => (i, q))
      let S_hi : Finset (Fin n × Fin n) :=
        (Finset.univ.filter (r < ·)).image (fun s => (s, col_pad s))
      M.Indep (((S_low ∪ S_hi).image (fun p => A₀ p.1 p.2) : Finset ℕ) : Set ℕ) ∧
        (S_low ∪ S_hi).card = n - 1 := by
  classical
  have hglob := (row_and_global_injective hrank hB hD hA₀).2
  let tok : Fin n × Fin n → ℕ := fun p => A₀ p.1 p.2
  let S_low : Finset (Fin n × Fin n) := (Finset.univ.filter (· < r)).image (fun i => (i, q))
  have hlow_img : S_low.image tok = (Finset.univ.filter (· < r)).image (fun i => A₀ i q) := by
    ext u
    simp [S_low, tok]
  have hlow_card : S_low.card = r.1 := by
    dsimp [S_low]
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    have hflt : (Finset.univ.filter (· < r)).card = r.1 := by
      have heq : Finset.univ.filter (· < r) =
          (Finset.range r.1).attach.image
            (fun x => (⟨x.1, lt_trans (Finset.mem_range.mp x.2) r.2⟩ : Fin n)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Fin.lt_def, Fin.ext_iff]
        exact ⟨fun h => ⟨⟨i.1, Finset.mem_range.mpr h⟩, rfl⟩,
          fun ⟨x, hx⟩ => hx ▸ Finset.mem_range.mp x.2⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)),
        Finset.card_attach, Finset.card_range]
    exact hflt
  -- Inductively add rows `s` with `r.1 < s.1 < r.1 + m` for `m ≤ n - 1 - r.1`:
  have hind_step : ∀ m : ℕ, r.1 + m ≤ n - 1 →
      ∃ col_pad : Fin n → Fin n,
        let F_m : Finset (Fin n) := Finset.univ.filter (fun s : Fin n => r.1 < s.1 ∧ s.1 ≤ r.1 + m)
        let S_m : Finset (Fin n × Fin n) := F_m.image (fun s => (s, col_pad s))
        M.Indep (((S_low ∪ S_m).image tok : Finset ℕ) : Set ℕ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => r, ?_⟩
      have hF0 : Finset.univ.filter (fun s : Fin n => r.1 < s.1 ∧ s.1 ≤ r.1 + 0) = ∅ := by
        ext s; simp
      dsimp only
      simp only [hF0, Finset.image_empty, Finset.union_empty]
      rwa [hlow_img]
    | succ m ih =>
      intro hm_le
      obtain ⟨cp, hcp_ind⟩ := ih (by omega)
      let F_m : Finset (Fin n) := Finset.univ.filter (fun s : Fin n => r.1 < s.1 ∧ s.1 ≤ r.1 + m)
      let S_m : Finset (Fin n × Fin n) := F_m.image (fun s => (s, cp s))
      change M.Indep (((S_low ∪ S_m).image tok : Finset ℕ) : Set ℕ) at hcp_ind
      let s_new : Fin n := ⟨r.1 + m + 1, by omega⟩
      have hdisj : Disjoint S_low S_m := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hp2
        have his : s = i := (Prod.mk.inj hEq).1
        subst his
        have h1 : s.1 < r.1 := (Finset.mem_filter.mp hi).2
        have h2 : r.1 < s.1 := (Finset.mem_filter.mp hs).2.1
        omega
      have hFm_card : F_m.card = m := by
        have heq : F_m = (Finset.range m).attach.image
            (fun j => (⟨r.1 + 1 + j.1, by have := Finset.mem_range.mp j.2; omega⟩ : Fin n)) := by
          ext s
          simp only [F_m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Fin.ext_iff]
          constructor
          · intro hs
            refine ⟨⟨s.1 - (r.1 + 1), Finset.mem_range.mpr (by omega)⟩, ?_⟩
            show r.1 + 1 + (s.1 - (r.1 + 1)) = s.1
            omega
          · rintro ⟨j, hj⟩
            have := Finset.mem_range.mp j.2
            omega
        rw [heq, Finset.card_image_of_injective _ (fun a b h => by
          have h1 := Fin.mk.inj h
          exact Subtype.ext (by omega)),
          Finset.card_attach, Finset.card_range]
      have hSm_card : S_m.card = m := by
        dsimp [S_m]
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), hFm_card]
      have hcur_card : (S_low ∪ S_m).card < n := by
        rw [Finset.card_union_of_disjoint hdisj, hlow_card, hSm_card]
        omega
      have hcur_enc : (((S_low ∪ S_m).image tok : Finset ℕ) : Set ℕ).encard < (B s_new).encard := by
        rw [finset_image_encard_of_injOn _ tok hglob.injOn,
          (hB s_new).encard_eq_eRank, hrank]
        exact_mod_cast hcur_card
      obtain ⟨y, hy_diff, hy_ind⟩ :=
        hcp_ind.exists_insert_of_encard_lt (hB s_new).indep hcur_enc
      have hy_B : y ∈ Set.range (A₀ s_new) := by rw [hA₀ s_new]; exact hy_diff.1
      rcases hy_B with ⟨c_new, rfl⟩
      let cp' : Fin n → Fin n := fun s => if s = s_new then c_new else cp s
      refine ⟨cp', ?_⟩
      let F_next : Finset (Fin n) :=
        Finset.univ.filter (fun s : Fin n => r.1 < s.1 ∧ s.1 ≤ r.1 + (m + 1))
      have hF_next_eq : F_next = insert s_new F_m := by
        ext s
        simp only [F_next, F_m, s_new, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff]
        omega
      have hS_next_eq : F_next.image (fun s => (s, cp' s)) = insert (s_new, c_new) S_m := by
        rw [hF_next_eq, Finset.image_insert]
        congr 1
        · simp [cp']
        · refine Finset.image_congr fun s hs => ?_
          have hne : s ≠ s_new := by
            have hlt := (Finset.mem_filter.mp hs).2.2
            intro hEq; rw [hEq] at hlt; dsimp [s_new] at hlt; omega
          simp [cp', hne]
      have hunion_eq : (((S_low ∪ F_next.image (fun s => (s, cp' s))).image tok : Finset ℕ) : Set ℕ) =
          insert (A₀ s_new c_new) (((S_low ∪ S_m).image tok : Finset ℕ) : Set ℕ) := by
        rw [hS_next_eq, Finset.union_insert, Finset.image_insert, Finset.coe_insert]
      dsimp only
      rw [hunion_eq]
      exact hy_ind
  have hr_le : r.1 + (n - 1 - r.1) ≤ n - 1 := by omega
  obtain ⟨col_pad, hpad_ind⟩ := hind_step (n - 1 - r.1) hr_le
  refine ⟨col_pad, ?_⟩
  have hF_all : Finset.univ.filter (fun s : Fin n => r.1 < s.1 ∧ s.1 ≤ r.1 + (n - 1 - r.1)) =
      Finset.univ.filter (r < ·) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have hs_lt : s.1 < n := s.2
    have hr_lt : r.1 < n := r.2
    omega
  dsimp only at hpad_ind
  rw [hF_all] at hpad_ind
  dsimp only
  refine ⟨hpad_ind, ?_⟩
  let S_hi : Finset (Fin n × Fin n) :=
    (Finset.univ.filter (r < ·)).image (fun s => (s, col_pad s))
  have hdisj : Disjoint S_low S_hi := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨s, hs, hEq⟩ := Finset.mem_image.mp hp2
    have his : s = i := (Prod.mk.inj hEq).1
    subst his
    have h1 : s < r := (Finset.mem_filter.mp hi).2
    have h2 : r < s := (Finset.mem_filter.mp hs).2
    exact lt_asymm h1 h2
  have hShi_card : S_hi.card = n - 1 - r.1 := by
    dsimp [S_hi]
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    have hpart : (Finset.univ.filter (· < r)).card + (Finset.univ.filter (r < ·)).card + 1 = n := by
      have huniv : (Finset.univ : Finset (Fin n)) =
          insert r (Finset.univ.filter (· < r) ∪ Finset.univ.filter (r < ·)) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and]
        refine iff_of_true trivial ?_
        rcases lt_trichotomy x r with hlt | rfl | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hgt)
      have hr_not : r ∉ Finset.univ.filter (· < r) ∪ Finset.univ.filter (r < ·) := by
        simp
      have hdj2 : Disjoint (Finset.univ.filter (· < r)) (Finset.univ.filter (r < ·)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      have hc := congrArg Finset.card huniv
      rw [Finset.card_fin, Finset.card_insert_of_notMem hr_not,
        Finset.card_union_of_disjoint hdj2] at hc
      omega
    have hlow_c : (Finset.univ.filter (· < r)).card = r.1 := by
      have := hlow_card
      dsimp [S_low] at this
      rwa [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)] at this
    omega
  rw [Finset.card_union_of_disjoint hdisj, hlow_card, hShi_card]
  have hr_lt : r.1 < n := r.2
  omega

/-- Extracts the first unrealizable column-major prefix `(q, r)` and a fixed realizing row-bijection
matrix `A₀` for its predecessor. -/
lemma exists_first_failure {M : Matroid ℕ} {n : ℕ} (hn2 : 2 ≤ n) (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B))
    (hfail : ¬ ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.IsBase (Set.range fun i => A i z)) :
    ∃ (q r : Fin n) (A₀ : Fin n → Fin n → ℕ),
      0 < r.1 ∧
      (∀ i, Set.range (A₀ i) = B i) ∧
      (∀ z < q, M.IsBase (Set.range fun i => A₀ i z)) ∧
      M.Indep (((Finset.univ.filter (· < r)).image (fun i => A₀ i q) : Finset ℕ) : Set ℕ) ∧
      ¬ ∃ A : Fin n → Fin n → ℕ,
          (∀ i, Set.range (A i) = B i) ∧
          (∀ z < q, M.IsBase (Set.range fun i => A i z)) ∧
          M.Indep (((Finset.univ.filter (· ≤ r)).image (fun i => A i q) : Finset ℕ) : Set ℕ) := by
  classical
  let Realizable (k : ℕ) : Prop :=
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z : Fin n,
        M.Indep (((Finset.univ.filter (fun i : Fin n => z.1 * n + i.1 < k)).image
          (fun i => A i z) : Finset ℕ) : Set ℕ)
  have hR0 : Realizable 0 := by
    obtain ⟨A, hA_range, _⟩ := exists_row_bijections hrank B hB
    refine ⟨A, hA_range, fun z => ?_⟩
    simp
  have hR_not_all : ¬ Realizable (n * n) := by
    rintro ⟨A, hA_range, hA_ind⟩
    apply hfail
    refine ⟨A, hA_range, fun z => ?_⟩
    have hglob := (row_and_global_injective hrank hB hD hA_range).2
    have hcol_inj : Function.Injective (fun i : Fin n => A i z) := fun i₁ i₂ hEq =>
      (Prod.mk.inj (@hglob (i₁, z) (i₂, z) hEq)).1
    have hall : Finset.univ.filter (fun i : Fin n => z.1 * n + i.1 < n * n) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true (by
        have hz : z.1 + 1 ≤ n := z.2
        have hi : i.1 < n := i.2
        calc z.1 * n + i.1 < z.1 * n + n := by omega
          _ = (z.1 + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hz) trivial
    have hind_z := hA_ind z
    rw [hall, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hind_z
    exact isBase_range_of_indep_inj hrank hcol_inj hind_z
  -- Find the least `k` that is NOT realizable; since `hR0`, `1 ≤ k ≤ n * n`!
  let k_fail : ℕ := Nat.find (⟨n * n, hR_not_all⟩ : ∃ k, ¬ Realizable k)
  have hk_not : ¬ Realizable k_fail := Nat.find_spec (⟨n * n, hR_not_all⟩ : ∃ k, ¬ Realizable k)
  have hk_le : k_fail ≤ n * n := Nat.find_min' _ hR_not_all
  have hk_pos : 0 < k_fail := by
    by_contra h0
    have hk0 : k_fail = 0 := by omega
    exact hk_not (hk0 ▸ hR0)
  let k₀ : ℕ := k_fail - 1
  have hk₀_lt : k₀ < n * n := by omega
  have hk₀_real : Realizable k₀ := by
    by_contra hnot
    have := Nat.find_min (⟨n * n, hR_not_all⟩ : ∃ k, ¬ Realizable k) (m := k₀) (by omega)
    exact this hnot
  have hn_pos : 0 < n := by omega
  let q : Fin n := ⟨k₀ / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hk₀_lt⟩
  let r : Fin n := ⟨k₀ % n, Nat.mod_lt k₀ hn_pos⟩
  have hk₀_eq : q.1 * n + r.1 = k₀ := by
    dsimp [q, r]
    have := Nat.div_add_mod k₀ n
    linarith
  have hk_fail_eq : k_fail = q.1 * n + r.1 + 1 := by omega
  obtain ⟨A₀, hA₀_range, hA₀_ind⟩ := hk₀_real
  -- Equivalence between `Realizable (q.1 * n + r.1 + 1)` and the structured prefix condition:
  have hnot_next : ¬ ∃ A : Fin n → Fin n → ℕ,
      (∀ i, Set.range (A i) = B i) ∧
      (∀ z < q, M.IsBase (Set.range fun i => A i z)) ∧
      M.Indep (((Finset.univ.filter (· ≤ r)).image (fun i => A i q) : Finset ℕ) : Set ℕ) := by
    rintro ⟨A, hA_range, hA_lt, hA_q⟩
    apply hk_not
    rw [hk_fail_eq]
    refine ⟨A, hA_range, fun z => ?_⟩
    rcases lt_trichotomy z q with hlt | rfl | hgt
    · have hflt : Finset.univ.filter (fun i : Fin n => z.1 * n + i.1 < q.1 * n + r.1 + 1) =
          Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_true (by
          have hzq : z.1 + 1 ≤ q.1 := hlt
          have hi : i.1 < n := i.2
          calc z.1 * n + i.1 < z.1 * n + n := by omega
            _ = (z.1 + 1) * n := by ring
            _ ≤ q.1 * n := Nat.mul_le_mul_right n hzq
            _ < q.1 * n + r.1 + 1 := by omega) trivial
      rw [hflt]
      have hset : ((Finset.univ.image (fun i => A i z) : Finset ℕ) : Set ℕ) =
          Set.range (fun i => A i z) := by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rw [hset]
      exact (hA_lt z hlt).indep
    · have hflt : Finset.univ.filter (fun i : Fin n => q.1 * n + i.1 < q.1 * n + r.1 + 1) =
          Finset.univ.filter (· ≤ r) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rwa [hflt]
    · have hflt : Finset.univ.filter (fun i : Fin n => z.1 * n + i.1 < q.1 * n + r.1 + 1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have hqz : q.1 + 1 ≤ z.1 := hgt
        have hr_lt : r.1 < n := r.2
        have h1 : (q.1 + 1) * n ≤ z.1 * n := Nat.mul_le_mul_right n hqz
        linarith
      rw [hflt, Finset.image_empty, Finset.coe_empty]
      exact M.empty_indep
  have hA₀_lt : ∀ z < q, M.IsBase (Set.range fun i => A₀ i z) := by
    intro z hlt
    have hglob := (row_and_global_injective hrank hB hD hA₀_range).2
    have hcol_inj : Function.Injective (fun i : Fin n => A₀ i z) := fun i₁ i₂ hEq =>
      (Prod.mk.inj (@hglob (i₁, z) (i₂, z) hEq)).1
    have hflt : Finset.univ.filter (fun i : Fin n => z.1 * n + i.1 < k₀) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true (by
        have hzq : z.1 + 1 ≤ q.1 := hlt
        have hi : i.1 < n := i.2
        calc z.1 * n + i.1 < z.1 * n + n := by omega
          _ = (z.1 + 1) * n := by ring
          _ ≤ q.1 * n := Nat.mul_le_mul_right n hzq
          _ ≤ q.1 * n + r.1 := by omega
          _ = k₀ := hk₀_eq) trivial
    have hind_z := hA₀_ind z
    rw [hflt, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hind_z
    exact isBase_range_of_indep_inj hrank hcol_inj hind_z
  have hA₀_q : M.Indep (((Finset.univ.filter (· < r)).image (fun i => A₀ i q) : Finset ℕ) : Set ℕ) := by
    have hflt : Finset.univ.filter (fun i : Fin n => q.1 * n + i.1 < k₀) =
        Finset.univ.filter (· < r) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, ← hk₀_eq]
      omega
    have hind_q := hA₀_ind q
    rwa [hflt] at hind_q
  -- Finally prove `0 < r.1` (a singleton from `B r` is always independent!):
  have hr_pos : 0 < r.1 := by
    by_contra hr0
    have hr_eq0 : r.1 = 0 := by omega
    apply hnot_next
    refine ⟨A₀, hA₀_range, hA₀_lt, ?_⟩
    have hflt0 : Finset.univ.filter (· ≤ r) = {r} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff, hr_eq0]
      omega
    rw [hflt0, Finset.image_singleton, Finset.coe_singleton]
    have hmem : A₀ r q ∈ B r := by rw [← hA₀_range r]; exact Set.mem_range_self q
    exact (hB r).indep.subset (Set.singleton_subset_iff.mpr hmem)
  exact ⟨q, r, A₀, hr_pos, hA₀_range, hA₀_lt, hA₀_q, hnot_next⟩

end RotaR2H1Proof

namespace RotaR2H1Proof

open Set

/- ### Row Transposition and Vacancy Witness Configurations -/

/-- Swap the tokens in row `i` between columns `x` and `z`. -/
def swapRow {n : ℕ} (A : Fin n → Fin n → ℕ) (i x z : Fin n) : Fin n → Fin n → ℕ :=
  fun ℓ w => if ℓ = i then A i (Equiv.swap x z w) else A ℓ w

lemma swapRow_range {n : ℕ} {B : Fin n → Set ℕ} {A : Fin n → Fin n → ℕ}
    (hA : ∀ ℓ, Set.range (A ℓ) = B ℓ) (i x z : Fin n) :
    ∀ ℓ, Set.range (swapRow A i x z ℓ) = B ℓ := by
  intro ℓ
  by_cases hℓ : ℓ = i
  · subst hℓ
    ext u
    simp only [swapRow, ↓reduceIte, Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      rw [← hA ℓ]; exact Set.mem_range_self _
    · intro hu
      rw [← hA ℓ] at hu
      rcases hu with ⟨w, rfl⟩
      exact ⟨Equiv.swap x z w, by simp⟩
  · have hfun : swapRow A i x z ℓ = A ℓ := by ext w; simp [swapRow, hℓ]
    rw [hfun, hA ℓ]

lemma swapRow_col_other {n : ℕ} (A : Fin n → Fin n → ℕ) (i x z w : Fin n)
    (hwx : w ≠ x) (hwz : w ≠ z) (ℓ : Fin n) :
    swapRow A i x z ℓ w = A ℓ w := by
  dsimp [swapRow]
  split_ifs with hℓ
  · rw [Equiv.swap_apply_of_ne_of_ne hwx hwz, hℓ]
  · rfl

lemma swapRow_range_col_left {n : ℕ} (A : Fin n → Fin n → ℕ) (i x z : Fin n) :
    Set.range (fun ℓ => swapRow A i x z ℓ x) =
      insert (A i z) (((Finset.univ.erase i).image (fun ℓ => A ℓ x) : Finset ℕ) : Set ℕ) := by
  ext u
  simp only [Set.mem_range, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨ℓ, rfl⟩
    by_cases hℓ : ℓ = i
    · subst hℓ; left; simp [swapRow]
    · right; exact ⟨ℓ, hℓ, by simp [swapRow, hℓ]⟩
  · rintro (rfl | ⟨ℓ, hℓ, rfl⟩)
    · exact ⟨i, by simp [swapRow]⟩
    · exact ⟨ℓ, by simp [swapRow, hℓ]⟩

lemma swapRow_range_col_right {n : ℕ} (A : Fin n → Fin n → ℕ) (i x z : Fin n) (_hxz : x ≠ z) :
    Set.range (fun ℓ => swapRow A i x z ℓ z) =
      insert (A i x) (((Finset.univ.erase i).image (fun ℓ => A ℓ z) : Finset ℕ) : Set ℕ) := by
  ext u
  simp only [Set.mem_range, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨ℓ, rfl⟩
    by_cases hℓ : ℓ = i
    · subst hℓ; left; simp [swapRow]
    · right; exact ⟨ℓ, hℓ, by simp [swapRow, hℓ]⟩
  · rintro (rfl | ⟨ℓ, hℓ, rfl⟩)
    · exact ⟨i, by simp [swapRow]⟩
    · exact ⟨ℓ, by simp [swapRow, hℓ]⟩

/-- A depth-`t` vacancy state at `(x, i)` (`x < q`): column `q` is repaired on `≤ r`, every column
`w < q` other than `x` is a full base, column `x` has `Fin n \ {i}` independent and holds its
original token `A₀ i x` in slot `(i, x)`, and at most `t + 2` columns (`q, x ∈ T`) were touched. -/
def VacancyAt (M : Matroid ℕ) {n : ℕ} (A₀ : Fin n → Fin n → ℕ) (B : Fin n → Set ℕ)
    (q r : Fin n) (t : ℕ) (x i : Fin n) : Prop :=
  ∃ (A : Fin n → Fin n → ℕ) (T : Finset (Fin n)),
    (∀ ℓ, Set.range (A ℓ) = B ℓ) ∧
    q ∈ T ∧ x ∈ T ∧ x < q ∧ T.card ≤ t + 2 ∧
    (∀ w, w ∉ T → ∀ ℓ, A ℓ w = A₀ ℓ w) ∧
    A i x = A₀ i x ∧
    M.Indep (((Finset.univ.filter (· ≤ r)).image (fun ℓ => A ℓ q) : Finset ℕ) : Set ℕ) ∧
    (∀ w < q, w ≠ x → M.IsBase (Set.range fun ℓ => A ℓ w)) ∧
    M.Indep (((Finset.univ.erase i).image (fun ℓ => A ℓ x) : Finset ℕ) : Set ℕ)

/-- `z ∈ E_set ... t x i` iff some witness `(A, T)` of `VacancyAt ... t x i` can swap `(i, x)` into
untouched column `z ∉ T` so that column `x` becomes a full base. -/
noncomputable def E_set (M : Matroid ℕ) {n : ℕ} (A₀ : Fin n → Fin n → ℕ) (B : Fin n → Set ℕ)
    (q r : Fin n) (t : ℕ) (x i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun z =>
    ∃ (A : Fin n → Fin n → ℕ) (T : Finset (Fin n)),
      (∀ ℓ, Set.range (A ℓ) = B ℓ) ∧
      q ∈ T ∧ x ∈ T ∧ x < q ∧ T.card ≤ t + 2 ∧
      (∀ w, w ∉ T → ∀ ℓ, A ℓ w = A₀ ℓ w) ∧
      A i x = A₀ i x ∧
      M.Indep (((Finset.univ.filter (· ≤ r)).image (fun ℓ => A ℓ q) : Finset ℕ) : Set ℕ) ∧
      (∀ w < q, w ≠ x → M.IsBase (Set.range fun ℓ => A ℓ w)) ∧
      M.Indep (((Finset.univ.erase i).image (fun ℓ => A ℓ x) : Finset ℕ) : Set ℕ) ∧
      z ∉ T ∧
      M.Indep (insert (A₀ i z) (((Finset.univ.erase i).image (fun ℓ => A ℓ x) : Finset ℕ) : Set ℕ))

lemma mem_E_set_iff {M : Matroid ℕ} {n : ℕ} {A₀ : Fin n → Fin n → ℕ} {B : Fin n → Set ℕ}
    {q r : Fin n} {t : ℕ} {x i z : Fin n} :
    z ∈ E_set M A₀ B q r t x i ↔
      ∃ (A : Fin n → Fin n → ℕ) (T : Finset (Fin n)),
        (∀ ℓ, Set.range (A ℓ) = B ℓ) ∧
        q ∈ T ∧ x ∈ T ∧ x < q ∧ T.card ≤ t + 2 ∧
        (∀ w, w ∉ T → ∀ ℓ, A ℓ w = A₀ ℓ w) ∧
        A i x = A₀ i x ∧
        M.Indep (((Finset.univ.filter (· ≤ r)).image (fun ℓ => A ℓ q) : Finset ℕ) : Set ℕ) ∧
        (∀ w < q, w ≠ x → M.IsBase (Set.range fun ℓ => A ℓ w)) ∧
        M.Indep (((Finset.univ.erase i).image (fun ℓ => A ℓ x) : Finset ℕ) : Set ℕ) ∧
        z ∉ T ∧
        M.Indep (insert (A₀ i z) (((Finset.univ.erase i).image (fun ℓ => A ℓ x) : Finset ℕ) : Set ℕ)) := by
  unfold E_set
  classical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Consequences of `z ∈ E_set M A₀ B q r t x i` under unrealizability of `(q, r)`:
`x ≠ z`, `z < q`, and arriving `A₀ i x` into `orig_col(z) \ {i}` creates a dependent set. -/
lemma arrival_props_of_mem_E {M : Matroid ℕ} {n : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ ℓ, M.IsBase (B ℓ)) (hD : Pairwise (Function.onFun Disjoint B))
    {q r : Fin n} {A₀ : Fin n → Fin n → ℕ}
    (hnot_next : ¬ ∃ A : Fin n → Fin n → ℕ,
      (∀ ℓ, Set.range (A ℓ) = B ℓ) ∧
      (∀ w < q, M.IsBase (Set.range fun ℓ => A ℓ w)) ∧
      M.Indep (((Finset.univ.filter (· ≤ r)).image (fun ℓ => A ℓ q) : Finset ℕ) : Set ℕ))
    {t : ℕ} {x i z : Fin n} (hz : z ∈ E_set M A₀ B q r t x i) :
    x ≠ z ∧ z < q ∧
      ¬ M.Indep (insert (A₀ i x)
        (((Finset.univ.erase i).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ)) := by
  obtain ⟨A, T, hA_rng, hqT, hxT, hxq, hTcard, hA_unt, hAix, hAq, hA_bases, _, hz_notT, h_rep⟩ :=
    mem_E_set_iff.mp hz
  have hxz : x ≠ z := fun hEq => hz_notT (hEq ▸ hxT)
  have hzq_ne : z ≠ q := fun hEq => hz_notT (hEq ▸ hqT)
  let A' := swapRow A i x z
  have hA'_rng : ∀ ℓ, Set.range (A' ℓ) = B ℓ := swapRow_range hA_rng i x z
  have hglob' := (row_and_global_injective hrank hB hD hA'_rng).2
  have hA'_q : M.Indep (((Finset.univ.filter (· ≤ r)).image (fun ℓ => A' ℓ q) : Finset ℕ) : Set ℕ) := by
    have hq_eq : (fun ℓ => A' ℓ q) = (fun ℓ => A ℓ q) := by
      ext ℓ; exact swapRow_col_other A i x z q (ne_of_gt hxq) hzq_ne.symm ℓ
    rwa [hq_eq]
  have hA'_x_base : M.IsBase (Set.range fun ℓ => A' ℓ x) := by
    have hinj : Function.Injective (fun ℓ => A' ℓ x) := fun ℓ₁ ℓ₂ hEq =>
      (Prod.mk.inj (@hglob' (ℓ₁, x) (ℓ₂, x) hEq)).1
    apply isBase_range_of_indep_inj hrank hinj
    dsimp [A']
    rw [swapRow_range_col_left, hA_unt z hz_notT i]
    exact h_rep
  have hzq : z < q := by
    by_contra hnot_lt
    apply hnot_next
    refine ⟨A', hA'_rng, fun w hw => ?_, hA'_q⟩
    by_cases hwx : w = x
    · subst hwx; exact hA'_x_base
    · have hwz : w ≠ z := fun hEq => hnot_lt (hEq ▸ hw)
      have hw_eq : (fun ℓ => A' ℓ w) = (fun ℓ => A ℓ w) := by
        ext ℓ; exact swapRow_col_other A i x z w hwx hwz ℓ
      rw [hw_eq]
      exact hA_bases w hw hwx
  refine ⟨hxz, hzq, ?_⟩
  intro hind_z
  apply hnot_next
  refine ⟨A', hA'_rng, fun w hw => ?_, hA'_q⟩
  by_cases hwx : w = x
  · subst hwx; exact hA'_x_base
  · by_cases hwz : w = z
    · subst hwz
      have hinj : Function.Injective (fun ℓ => A' ℓ w) := fun ℓ₁ ℓ₂ hEq =>
        (Prod.mk.inj (@hglob' (ℓ₁, w) (ℓ₂, w) hEq)).1
      apply isBase_range_of_indep_inj hrank hinj
      dsimp [A']
      rw [swapRow_range_col_right A i x w hxz, hAix]
      have himg_eq : (Finset.univ.erase i).image (fun ℓ => A ℓ w) =
          (Finset.univ.erase i).image (fun ℓ => A₀ ℓ w) :=
        Finset.image_congr fun ℓ _ => hA_unt w hz_notT ℓ
      rwa [himg_eq]
    · have hw_eq : (fun ℓ => A' ℓ w) = (fun ℓ => A ℓ w) := by
        ext ℓ; exact swapRow_col_other A i x z w hwx hwz ℓ
      rw [hw_eq]
      exact hA_bases w hw hwx

/- ### Alternate Circuit Rows `AltRows` and Local Exchange Charts `K_of` -/

noncomputable def AltRows (M : Matroid ℕ) {n : ℕ} (A₀ : Fin n → Fin n → ℕ)
    (z i : Fin n) (e : ℕ) : Finset (Fin n) := by
  classical
  exact (Finset.univ.erase i).filter fun k =>
    M.Indep (insert e ((((Finset.univ.erase i).erase k).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ))

lemma mem_AltRows_iff {M : Matroid ℕ} {n : ℕ} {A₀ : Fin n → Fin n → ℕ}
    {z i : Fin n} {e : ℕ} {k : Fin n} :
    k ∈ AltRows M A₀ z i e ↔
      k ≠ i ∧
      M.Indep (insert e ((((Finset.univ.erase i).erase k).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ)) := by
  unfold AltRows
  classical
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]

noncomputable def K_of (M : Matroid ℕ) {n : ℕ} (A₀ : Fin n → Fin n → ℕ) (B : Fin n → Set ℕ)
    (q r : Fin n) (t : ℕ) (z j : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun k =>
    ∃ x : Fin n, z ∈ E_set M A₀ B q r t x j ∧ k ∈ AltRows M A₀ z j (A₀ j x)

lemma mem_K_of_iff {M : Matroid ℕ} {n : ℕ} {A₀ : Fin n → Fin n → ℕ} {B : Fin n → Set ℕ}
    {q r : Fin n} {t : ℕ} {z j k : Fin n} :
    k ∈ K_of M A₀ B q r t z j ↔
      ∃ x : Fin n, z ∈ E_set M A₀ B q r t x j ∧ k ∈ AltRows M A₀ z j (A₀ j x) := by
  unfold K_of
  classical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/- ### Step Chart Verification (`t → t + 1`) -/

lemma step_chart_props {M : Matroid ℕ} {n d : ℕ} (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ ℓ, M.IsBase (B ℓ)) (hD : Pairwise (Function.onFun Disjoint B))
    (hflat : ∀ F, M.IsFlat F → F ≠ M.E → (F ∩ ⋃ ℓ, B ℓ).ncard ≤ n - 1 + d)
    {q r : Fin n} {A₀ : Fin n → Fin n → ℕ}
    (hA₀ : ∀ ℓ, Set.range (A₀ ℓ) = B ℓ)
    (hA₀_lt : ∀ w < q, M.IsBase (Set.range fun ℓ => A₀ ℓ w))
    (hnot_next : ¬ ∃ A : Fin n → Fin n → ℕ,
      (∀ ℓ, Set.range (A ℓ) = B ℓ) ∧
      (∀ w < q, M.IsBase (Set.range fun ℓ => A ℓ w)) ∧
      M.Indep (((Finset.univ.filter (· ≤ r)).image (fun ℓ => A ℓ q) : Finset ℕ) : Set ℕ))
    (t : ℕ) (z : Fin n) :
    let K := K_of M A₀ B q r t z
    (∀ j, j ∉ K j) ∧
    (∀ j x, z ∈ E_set M A₀ B q r t x j → (K j).Nonempty) ∧
    ∀ j, ∀ k ∈ K j, ∀ S : Finset (Fin n), k ∉ S → (∀ i ∈ S, j ∉ K i) →
      let m := ∑ i ∈ S, (Finset.univ.filter fun x => z ∈ E_set M A₀ B q r t x i).card
      m ≤ d ∧ n + m ≤ (E_set M A₀ B q r (t + 1) z k).card + d + t + 3 := by
  classical
  have hglob₀ := (row_and_global_injective hrank hB hD hA₀).2
  let K := K_of M A₀ B q r t z
  have hloop : ∀ j, j ∉ K j := by
    intro j hj
    rcases mem_K_of_iff.mp hj with ⟨x, _, hkAlt⟩
    exact (mem_AltRows_iff.mp hkAlt).1 rfl
  have hnonempty : ∀ j x, z ∈ E_set M A₀ B q r t x j → (K j).Nonempty := by
    intro j x hzE
    obtain ⟨hxz, hzq, hnot_ind⟩ := arrival_props_of_mem_E hrank hB hD hnot_next hzE
    have hcol_ind : M.Indep (((Finset.univ.erase j).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ) := by
      refine (hA₀_lt z hzq).indep.subset ?_
      intro u hu
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨ℓ, _, rfl⟩
      exact Set.mem_range_self ℓ
    have hinjOn : Set.InjOn (fun ℓ : Fin n => A₀ ℓ z) (Finset.univ.erase j : Set (Fin n)) :=
      fun ℓ₁ _ ℓ₂ _ hEq => (Prod.mk.inj (@hglob₀ (ℓ₁, z) (ℓ₂, z) hEq)).1
    have he_mem_B : A₀ j x ∈ B j := by rw [← hA₀ j]; exact Set.mem_range_self x
    have he_ind : M.Indep ({A₀ j x} : Set ℕ) :=
      (hB j).indep.subset (Set.singleton_subset_iff.mpr he_mem_B)
    have he_notMem : A₀ j x ∉ (((Finset.univ.erase j).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ) := by
      intro hm
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨ℓ, hℓ, hEq⟩
      have hℓ_ne : ℓ ≠ j := Finset.ne_of_mem_erase hℓ
      have := Prod.mk.inj (@hglob₀ (ℓ, z) (j, x) hEq)
      exact hℓ_ne this.1
    obtain ⟨_, k, hk_er, hk_ind⟩ :=
      exists_erase_indep_of_insert_not_indep (Finset.univ.erase j) (fun ℓ => A₀ ℓ z)
        hinjOn hcol_ind he_ind he_notMem hnot_ind
    refine ⟨k, mem_K_of_iff.mpr ⟨x, hzE, ?_⟩⟩
    exact mem_AltRows_iff.mpr ⟨Finset.ne_of_mem_erase hk_er, hk_ind⟩
  refine ⟨hloop, hnonempty, ?_⟩
  intro j k hkK S hk_not_S havoid_j
  rcases mem_K_of_iff.mp hkK with ⟨x_j, hzx_j, hk_alt⟩
  obtain ⟨hk_ne_j, hk_ind⟩ := mem_AltRows_iff.mp hk_alt
  obtain ⟨hxj_ne_z, hzq, hnot_ind_j⟩ := arrival_props_of_mem_E hrank hB hD hnot_next hzx_j
  -- Define the hyperplane `F := M.closure {A₀ ℓ z | ℓ ≠ j}`:
  let I_zj : Set ℕ := (((Finset.univ.erase j).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ)
  let F : Set ℕ := M.closure I_zj
  have hIzj_ind : M.Indep I_zj := by
    refine (hA₀_lt z hzq).indep.subset ?_
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨ℓ, _, rfl⟩
    exact Set.mem_range_self ℓ
  have hcol_injOn : ∀ U : Finset (Fin n), Set.InjOn (fun ℓ : Fin n => A₀ ℓ z) (U : Set (Fin n)) :=
    fun _ ℓ₁ _ ℓ₂ _ hEq => (Prod.mk.inj (@hglob₀ (ℓ₁, z) (ℓ₂, z) hEq)).1
  have hIzj_lt : I_zj.encard < (n : ℕ∞) := by
    dsimp [I_zj]
    rw [finset_image_encard_of_injOn _ _ (hcol_injOn _)]
    have hc : (Finset.univ.erase j).card < n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      have := j.2
      omega
    exact_mod_cast hc
  have hF_flat : M.IsFlat F := M.isFlat_closure I_zj
  have hF_ne : F ≠ M.E := closure_ne_ground_of_indep_lt hrank hIzj_ind hIzj_lt
  -- 1. Build the depth-`(t + 1)` witness `(A', T')` at `(z, k)` from `hzx_j`:
  obtain ⟨A, T, hA_rng, hqT, hxjT, hxj_lt_q, hT_card, hA_unt, hAjxj, hAq, hA_bases, _, hz_notT, h_rep⟩ :=
    mem_E_set_iff.mp hzx_j
  let A' := swapRow A j x_j z
  let T' : Finset (Fin n) := insert z T
  have hA'_rng : ∀ ℓ, Set.range (A' ℓ) = B ℓ := swapRow_range hA_rng j x_j z
  have hglob' := (row_and_global_injective hrank hB hD hA'_rng).2
  have hzq_ne : z ≠ q := ne_of_lt hzq
  have hT'_card : T'.card ≤ (t + 1) + 2 := by
    rw [Finset.card_insert_of_notMem hz_notT]
    omega
  have hA'_unt : ∀ w, w ∉ T' → ∀ ℓ, A' ℓ w = A₀ ℓ w := by
    intro w hw ℓ
    have hwz : w ≠ z := fun hEq => hw (hEq ▸ Finset.mem_insert_self z T)
    have hwT : w ∉ T := fun hm => hw (Finset.mem_insert_of_mem hm)
    have hwxj : w ≠ x_j := fun hEq => hwT (hEq ▸ hxjT)
    dsimp only [A']
    rw [swapRow_col_other A j x_j z w hwxj hwz ℓ, hA_unt w hwT ℓ]
  have hA'_kz : A' k z = A₀ k z := by
    dsimp [A', swapRow]
    rw [if_neg hk_ne_j, hA_unt z hz_notT k]
  have hA'_q : M.Indep (((Finset.univ.filter (· ≤ r)).image (fun ℓ => A' ℓ q) : Finset ℕ) : Set ℕ) := by
    have hq_eq : (fun ℓ => A' ℓ q) = (fun ℓ => A ℓ q) := by
      ext ℓ; exact swapRow_col_other A j x_j z q (ne_of_gt hxj_lt_q) hzq_ne.symm ℓ
    rwa [hq_eq]
  have hA'_bases : ∀ w < q, w ≠ z → M.IsBase (Set.range fun ℓ => A' ℓ w) := by
    intro w hw hwz
    by_cases hwxj : w = x_j
    · subst hwxj
      have hinj : Function.Injective (fun ℓ => A' ℓ w) := fun ℓ₁ ℓ₂ hEq =>
        (Prod.mk.inj (@hglob' (ℓ₁, w) (ℓ₂, w) hEq)).1
      apply isBase_range_of_indep_inj hrank hinj
      dsimp [A']
      rw [swapRow_range_col_left, hA_unt z hz_notT j]
      exact h_rep
    · have hw_eq : (fun ℓ => A' ℓ w) = (fun ℓ => A ℓ w) := by
        ext ℓ; exact swapRow_col_other A j x_j z w hwxj hwz ℓ
      rw [hw_eq]
      exact hA_bases w hw hwxj
  have hJ_z_eq : (((Finset.univ.erase k).image (fun ℓ => A' ℓ z) : Finset ℕ) : Set ℕ) =
      insert (A₀ j x_j) ((((Finset.univ.erase j).erase k).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ) := by
    ext u
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      Set.mem_insert_iff]
    constructor
    · rintro ⟨ℓ, hℓk, rfl⟩
      by_cases hℓj : ℓ = j
      · subst hℓj
        left
        dsimp [A', swapRow]
        rw [if_pos rfl, Equiv.swap_apply_right, hAjxj]
      · right
        refine ⟨ℓ, ⟨hℓk, hℓj⟩, ?_⟩
        dsimp [A', swapRow]
        rw [if_neg hℓj, hA_unt z hz_notT ℓ]
    · rintro (rfl | ⟨ℓ, ⟨hℓk, hℓj⟩, rfl⟩)
      · refine ⟨j, hk_ne_j.symm, ?_⟩
        dsimp [A', swapRow]
        rw [if_pos rfl, Equiv.swap_apply_right, hAjxj]
      · refine ⟨ℓ, hℓk, ?_⟩
        dsimp [A', swapRow]
        rw [if_neg hℓj, hA_unt z hz_notT ℓ]
  have hA'_z_ind : M.Indep (((Finset.univ.erase k).image (fun ℓ => A' ℓ z) : Finset ℕ) : Set ℕ) := by
    rw [hJ_z_eq]; exact hk_ind
  have he_xj_E : A₀ j x_j ∈ M.E :=
    (hB j).subset_ground (by rw [← hA₀ j]; exact Set.mem_range_self x_j)
  have hcl_Jz_eq_F : M.closure (((Finset.univ.erase k).image (fun ℓ => A' ℓ z) : Finset ℕ) : Set ℕ) = F := by
    rw [hJ_z_eq]
    exact closure_exchange_eq (Finset.univ.erase j) (fun ℓ => A₀ ℓ z)
      hIzj_ind he_xj_E hnot_ind_j (Finset.mem_erase.mpr ⟨hk_ne_j, Finset.mem_univ k⟩) hk_ind
  -- Every `w ∉ T'` with `A₀ k w ∉ F` belongs to `E_set M A₀ B q r (t + 1) z k`!
  have hmem_next_E : ∀ w : Fin n, w ∉ T' → A₀ k w ∉ F →
      w ∈ E_set M A₀ B q r (t + 1) z k := by
    intro w hw_notT' hw_notF
    have hkw_E : A₀ k w ∈ M.E :=
      (hB k).subset_ground (by rw [← hA₀ k]; exact Set.mem_range_self w)
    rw [← hcl_Jz_eq_F] at hw_notF
    have hind_ins : M.Indep (insert (A₀ k w)
        (((Finset.univ.erase k).image (fun ℓ => A' ℓ z) : Finset ℕ) : Set ℕ)) :=
      ((hA'_z_ind.notMem_closure_iff hkw_E).mp hw_notF).1
    exact mem_E_set_iff.mpr ⟨A', T', hA'_rng, Finset.mem_insert_of_mem hqT,
      Finset.mem_insert_self z T, hzq, hT'_card, hA'_unt, hA'_kz, hA'_q, hA'_bases,
      hA'_z_ind, hw_notT', hind_ins⟩
  -- 2. Show every arrival `(i, x)` with `i ∈ S` and `z ∈ E_set ... t x i` satisfies `x ≠ z` and `A₀ i x ∈ F`:
  have harr_in_F : ∀ i ∈ S, ∀ x : Fin n, z ∈ E_set M A₀ B q r t x i →
      x ≠ z ∧ A₀ i x ∈ F := by
    intro i hiS x hzE
    obtain ⟨hxz, _, hnot_ind_i⟩ := arrival_props_of_mem_E hrank hB hD hnot_next hzE
    refine ⟨hxz, ?_⟩
    have he_ix_E : A₀ i x ∈ M.E :=
      (hB i).subset_ground (by rw [← hA₀ i]; exact Set.mem_range_self x)
    by_cases hij : i = j
    · subst hij
      rw [hIzj_ind.mem_closure_iff']
      exact ⟨he_ix_E, fun hind => False.elim (hnot_ind_i hind)⟩
    · have hj_not_Ki : j ∉ K i := havoid_j i hiS
      have hj_not_alt : j ∉ AltRows M A₀ z i (A₀ i x) := fun hAlt =>
        hj_not_Ki (mem_K_of_iff.mpr ⟨x, hzE, hAlt⟩)
      have hnot_ind_ij : ¬ M.Indep (insert (A₀ i x)
          ((((Finset.univ.erase i).erase j).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ)) := by
        intro hind
        exact hj_not_alt (mem_AltRows_iff.mpr ⟨ Ne.symm hij, hind ⟩)
      have hIz_i_ind : M.Indep (((Finset.univ.erase i).image (fun ℓ => A₀ ℓ z) : Finset ℕ) : Set ℕ) := by
        refine (hA₀_lt z hzq).indep.subset ?_
        intro u hu
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨ℓ, _, rfl⟩
        exact Set.mem_range_self ℓ
      have hmem_sub := mem_closure_erase_of_not_indep (Finset.univ.erase i) (fun ℓ => A₀ ℓ z)
        hIz_i_ind he_ix_E j hnot_ind_ij
      refine M.closure_subset_closure ?_ hmem_sub
      rw [Finset.coe_subset]
      exact Finset.image_subset_image (fun ℓ hℓ =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hℓ).1, Finset.mem_univ ℓ⟩)
  -- 3. Count the three pairwise disjoint pair-sets inside `F`!
  let P_base : Finset (Fin n × Fin n) := (Finset.univ.erase j).image (fun ℓ => (ℓ, z))
  let P_arr : Finset (Fin n × Fin n) :=
    S.biUnion (fun i => (Finset.univ.filter (fun x => z ∈ E_set M A₀ B q r t x i)).image (fun x => (i, x)))
  let U_blk : Finset (Fin n) := (Finset.univ.erase z).filter (fun w => A₀ k w ∈ F)
  let P_blk : Finset (Fin n × Fin n) := U_blk.image (fun w => (k, w))
  have hP_base_card : P_base.card = n - 1 := by
    dsimp [P_base]
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hP_arr_card : P_arr.card =
      ∑ i ∈ S, (Finset.univ.filter fun x => z ∈ E_set M A₀ B q r t x i).card := by
    dsimp [P_arr]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hP_blk_card : P_blk.card = U_blk.card :=
    Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
  have hdj_base_arr : Disjoint P_base P_arr := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨ℓ, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨i, hiS, hp_i⟩
    rcases Finset.mem_image.mp hp_i with ⟨x, hx, hEq⟩
    have hxz_eq : x = z := (Prod.mk.inj hEq).2
    exact (harr_in_F i hiS x (Finset.mem_filter.mp hx).2).1 hxz_eq
  have hdj_base_blk : Disjoint P_base P_blk := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨ℓ, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨w, hw, hEq⟩
    have hwz : w = z := (Prod.mk.inj hEq).2
    exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1) hwz
  have hdj_arr_blk : Disjoint P_arr P_blk := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨i, hiS, hp_i⟩
    rcases Finset.mem_image.mp hp_i with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨w, _, hEq⟩
    have hki : k = i := (Prod.mk.inj hEq).1
    exact hk_not_S (hki ▸ hiS)
  have hall_in_F : ∀ p ∈ (P_base ∪ P_arr) ∪ P_blk, A₀ p.1 p.2 ∈ F := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp12 | hp3
    · rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · rcases Finset.mem_image.mp hp1 with ⟨ℓ, hℓ, rfl⟩
        have hmem_I : A₀ ℓ z ∈ I_zj :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun ℓ => A₀ ℓ z) hℓ)
        exact M.subset_closure I_zj hIzj_ind.subset_ground hmem_I
      · rcases Finset.mem_biUnion.mp hp2 with ⟨i, hiS, hp_i⟩
        rcases Finset.mem_image.mp hp_i with ⟨x, hx, rfl⟩
        exact (harr_in_F i hiS x (Finset.mem_filter.mp hx).2).2
    · rcases Finset.mem_image.mp hp3 with ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
  have hflat_bound := card_pairs_in_flat_le hrank hB hD hflat hA₀ hF_flat hF_ne _ hall_in_F
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_base_blk, hdj_arr_blk⟩),
    Finset.card_union_of_disjoint hdj_base_arr, hP_base_card, hP_arr_card, hP_blk_card] at hflat_bound
  -- Cover `Finset.univ : Finset (Fin n)` by `E_set (t + 1) z k ∪ U_blk ∪ T'`:
  have huniv_cov : (Finset.univ : Finset (Fin n)) ⊆
      (E_set M A₀ B q r (t + 1) z k ∪ U_blk) ∪ T' := by
    intro w _
    by_cases hwT' : w ∈ T'
    · exact Finset.mem_union_right _ hwT'
    · by_cases hwF : A₀ k w ∈ F
      · have hwz : w ≠ z := fun hEq => hwT' (hEq ▸ Finset.mem_insert_self z T)
        have hw_blk : w ∈ U_blk :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ w⟩, hwF⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hw_blk)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmem_next_E w hwT' hwF))
  have hcov_card : n ≤ (E_set M A₀ B q r (t + 1) z k).card + U_blk.card + T'.card := by
    have h1 := Finset.card_le_card huniv_cov
    rw [Finset.card_fin] at h1
    exact le_trans h1 (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hn_pos : 1 ≤ n := by have := j.2; omega
  constructor <;> omega

/- ### Initial Seed Bound at `t = 0` (`(n - (d+1)/2) * (n - d - 1) ≤ ∑ x, ∑ i, (E 0 x i).card`) -/

lemma seed_bound {M : Matroid ℕ} {n d : ℕ} (hn2 : 2 ≤ n) (hd2 : d + 2 ≤ n)
    (hrank : M.eRank = n)
    {B : Fin n → Set ℕ} (hB : ∀ ℓ, M.IsBase (B ℓ)) (hD : Pairwise (Function.onFun Disjoint B))
    (hflat : ∀ F, M.IsFlat F → F ≠ M.E → (F ∩ ⋃ ℓ, B ℓ).ncard ≤ n - 1 + d)
    {q r : Fin n} {A₀ : Fin n → Fin n → ℕ}
    (hr_pos : 0 < r.1)
    (hA₀ : ∀ ℓ, Set.range (A₀ ℓ) = B ℓ)
    (hA₀_lt : ∀ w < q, M.IsBase (Set.range fun ℓ => A₀ ℓ w))
    (hA₀_q : M.Indep (((Finset.univ.filter (· < r)).image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ))
    (hnot_next : ¬ ∃ A : Fin n → Fin n → ℕ,
      (∀ ℓ, Set.range (A ℓ) = B ℓ) ∧
      (∀ w < q, M.IsBase (Set.range fun ℓ => A ℓ w)) ∧
      M.Indep (((Finset.univ.filter (· ≤ r)).image (fun ℓ => A ℓ q) : Finset ℕ) : Set ℕ)) :
    (n - (d + 1) / 2) * (n - d - 1) ≤
      ∑ x : Fin n, ∑ i : Fin n, (E_set M A₀ B q r 0 x i).card := by
  classical
  have hglob₀ := (row_and_global_injective hrank hB hD hA₀).2
  -- 1. Extract the second circuit row `i₂ < r` in column `q`:
  let S_lt : Finset (Fin n) := Finset.univ.filter (· < r)
  let S_le : Finset (Fin n) := Finset.univ.filter (· ≤ r)
  have hSle_eq : S_le = insert r S_lt := by
    ext ℓ
    simp only [S_le, S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.lt_def, Fin.ext_iff]
    omega
  have hr_not_Slt : r ∉ S_lt := by simp [S_lt]
  have hnot_ind_rq : ¬ M.Indep (insert (A₀ r q) ((S_lt.image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ)) := by
    intro hind
    apply hnot_next
    refine ⟨A₀, hA₀, hA₀_lt, ?_⟩
    change M.Indep ((S_le.image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ)
    rwa [hSle_eq, Finset.image_insert, Finset.coe_insert]
  have hinj_q : Set.InjOn (fun ℓ : Fin n => A₀ ℓ q) (S_lt : Set (Fin n)) :=
    fun ℓ₁ _ ℓ₂ _ hEq => (Prod.mk.inj (@hglob₀ (ℓ₁, q) (ℓ₂, q) hEq)).1
  have herq_B : A₀ r q ∈ B r := by rw [← hA₀ r]; exact Set.mem_range_self q
  have herq_ind : M.Indep ({A₀ r q} : Set ℕ) :=
    (hB r).indep.subset (Set.singleton_subset_iff.mpr herq_B)
  have herq_notMem : A₀ r q ∉ ((S_lt.image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ) := by
    intro hm
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨ℓ, hℓ, hEq⟩
    have hℓ_lt : ℓ < r := (Finset.mem_filter.mp hℓ).2
    have := Prod.mk.inj (@hglob₀ (ℓ, q) (r, q) hEq)
    exact (ne_of_lt hℓ_lt) this.1
  obtain ⟨herq_cl, i₂, hi₂_Slt, hi₂_ind⟩ :=
    exists_erase_indep_of_insert_not_indep S_lt (fun ℓ => A₀ ℓ q)
      hinj_q hA₀_q herq_ind herq_notMem hnot_ind_rq
  have hi₂_lt_r : i₂ < r := (Finset.mem_filter.mp hi₂_Slt).2
  have hi₂_ne_r : i₂ ≠ r := ne_of_lt hi₂_lt_r
  -- Notice both `S_le.erase r = S_lt` and `S_le.erase i₂ = insert r (S_lt.erase i₂)` are independent
  -- with the exact same closure `F_q := M.closure (S_lt.image (A₀ · q))`!
  let F_q : Set ℕ := M.closure ((S_lt.image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ)
  have hcl_i₂_eq : M.closure (((S_le.erase i₂).image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ) = F_q := by
    have hset : (((S_le.erase i₂).image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ) =
        insert (A₀ r q) (((S_lt.erase i₂).image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ) := by
      rw [hSle_eq, Finset.erase_insert_of_ne hi₂_ne_r.symm, Finset.image_insert, Finset.coe_insert]
    rw [hset]
    exact closure_exchange_eq S_lt (fun ℓ => A₀ ℓ q) hA₀_q
      ((hB r).subset_ground herq_B) hnot_ind_rq hi₂_Slt hi₂_ind
  have hSle_erase_ind : ∀ i_c : Fin n, (i_c = r ∨ i_c = i₂) →
      M.Indep (((S_le.erase i_c).image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ) ∧
      M.closure (((S_le.erase i_c).image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ) = F_q := by
    intro i_c hic
    rcases hic with rfl | rfl
    · have h1 : S_le.erase i_c = S_lt := by
        rw [hSle_eq, Finset.erase_insert hr_not_Slt]
      rw [h1]
      exact ⟨hA₀_q, rfl⟩
    · refine ⟨?_, hcl_i₂_eq⟩
      rw [hSle_eq, Finset.erase_insert_of_ne hi₂_ne_r.symm, Finset.image_insert, Finset.coe_insert]
      exact hi₂_ind
  -- 2. Pad `S_lt` to a size-`(n - 1)` independent set `S_low ∪ S_hi` and proper hyperplane `H_q ⊇ F_q`:
  obtain ⟨col_pad, hpad_ind, hpad_card⟩ := exists_padding_cols hrank hB hD hA₀ q r hA₀_q
  let S_low : Finset (Fin n × Fin n) := S_lt.image (fun ℓ => (ℓ, q))
  let S_hi : Finset (Fin n × Fin n) := (Finset.univ.filter (r < ·)).image (fun s => (s, col_pad s))
  let I_pad : Set ℕ := (((S_low ∪ S_hi).image (fun p => A₀ p.1 p.2) : Finset ℕ) : Set ℕ)
  let H_q : Set ℕ := M.closure I_pad
  have hIpad_lt : I_pad.encard < (n : ℕ∞) := by
    dsimp [I_pad]
    rw [finset_image_encard_of_injOn _ _ hglob₀.injOn, hpad_card]
    exact_mod_cast (show n - 1 < n by omega)
  have hHq_flat : M.IsFlat H_q := M.isFlat_closure I_pad
  have hHq_ne : H_q ≠ M.E := closure_ne_ground_of_indep_lt hrank hpad_ind hIpad_lt
  have hFq_sub_Hq : F_q ⊆ H_q := by
    refine M.closure_subset_closure ?_
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨ℓ, hℓ, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(ℓ, q), Finset.mem_union_left _ (Finset.mem_image_of_mem _ hℓ), rfl⟩)
  -- Bound the blocked columns in rows `r` and `i₂` against `H_q`:
  let Blk_r : Finset (Fin n) := Finset.univ.filter (fun x => A₀ r x ∈ H_q)
  let Blk_i2 : Finset (Fin n) := Finset.univ.filter (fun x => A₀ i₂ x ∈ H_q)
  have hBlk_sum : Blk_r.card + Blk_i2.card ≤ d + 1 := by
    let P_base : Finset (Fin n × Fin n) := (S_low ∪ S_hi).erase (i₂, q)
    let P_r : Finset (Fin n × Fin n) := Blk_r.image (fun x => (r, x))
    let P_i2 : Finset (Fin n × Fin n) := Blk_i2.image (fun x => (i₂, x))
    have hi₂_mem_pad : (i₂, q) ∈ S_low ∪ S_hi :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi₂_Slt)
    have hPbase_card : P_base.card = n - 2 := by
      dsimp [P_base]
      rw [Finset.card_erase_of_mem hi₂_mem_pad, hpad_card]
      omega
    have hPr_card : P_r.card = Blk_r.card :=
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
    have hPi2_card : P_i2.card = Blk_i2.card :=
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
    have hp_row_base : ∀ p ∈ P_base, p.1 ≠ r ∧ p.1 ≠ i₂ := by
      intro p hp
      have hp_ne : p ≠ (i₂, q) := Finset.ne_of_mem_erase hp
      rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hp) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨ℓ, hℓ, rfl⟩
        have hlt : ℓ < r := (Finset.mem_filter.mp hℓ).2
        exact ⟨ne_of_lt hlt, fun hEq => hp_ne (Prod.ext hEq rfl)⟩
      · rcases Finset.mem_image.mp h2 with ⟨s, hs, rfl⟩
        have hgt : r < s := (Finset.mem_filter.mp hs).2
        exact ⟨ne_of_gt hgt, ne_of_gt (lt_trans hi₂_lt_r hgt)⟩
    have hdj_base_r : Disjoint P_base P_r := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨_, _, rfl⟩
      exact (hp_row_base _ hp1).1 rfl
    have hdj_base_i2 : Disjoint P_base P_i2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨_, _, rfl⟩
      exact (hp_row_base _ hp1).2 rfl
    have hdj_r_i2 : Disjoint P_r P_i2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hi₂_ne_r (Prod.mk.inj hEq).1
    have hall_Hq : ∀ p ∈ (P_base ∪ P_r) ∪ P_i2, A₀ p.1 p.2 ∈ H_q := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp12 | hp3
      · rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · have hmem : A₀ p.1 p.2 ∈ I_pad :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun p => A₀ p.1 p.2)
              (Finset.mem_of_mem_erase hp1))
          exact M.subset_closure I_pad hpad_ind.subset_ground hmem
        · rcases Finset.mem_image.mp hp2 with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
      · rcases Finset.mem_image.mp hp3 with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
    have hbound := card_pairs_in_flat_le hrank hB hD hflat hA₀ hHq_flat hHq_ne _ hall_Hq
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_base_i2, hdj_r_i2⟩),
      Finset.card_union_of_disjoint hdj_base_r, hPbase_card, hPr_card, hPi2_card] at hbound
    omega
  -- Choose whichever row `i_star ∈ {r, i₂}` has at least `n - (d + 1) / 2` unblocked columns!
  let Good (i_c : Fin n) : Finset (Fin n) := Finset.univ.filter (fun x => A₀ i_c x ∉ H_q)
  have hGood_compl : ∀ i_c : Fin n,
      (Good i_c).card + (Finset.univ.filter (fun x => A₀ i_c x ∈ H_q)).card = n := by
    intro i_c
    have hun : (Finset.univ : Finset (Fin n)) =
        Good i_c ∪ Finset.univ.filter (fun x => A₀ i_c x ∈ H_q) := by
      ext x
      simp only [Good, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
      exact iff_of_true trivial (em (A₀ i_c x ∈ H_q)).symm
    have hdj : Disjoint (Good i_c) (Finset.univ.filter (fun x => A₀ i_c x ∈ H_q)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hc := congrArg Finset.card hun
    rw [Finset.card_fin, Finset.card_union_of_disjoint hdj] at hc
    exact hc.symm
  have hGood_sum : 2 * n - (d + 1) ≤ (Good r).card + (Good i₂).card := by
    have h1 := hGood_compl r
    have h2 := hGood_compl i₂
    change (Good r).card + Blk_r.card = n at h1
    change (Good i₂).card + Blk_i2.card = n at h2
    omega
  obtain ⟨i_star, histar_cases, histar_card⟩ :
      ∃ i_star : Fin n, (i_star = r ∨ i_star = i₂) ∧ n - (d + 1) / 2 ≤ (Good i_star).card := by
    by_cases hcmp : n - (d + 1) / 2 ≤ (Good r).card
    · exact ⟨r, Or.inl rfl, hcmp⟩
    · refine ⟨i₂, Or.inr rfl, ?_⟩
      omega
  -- 3. For every `x ∈ Good i_star`, produce SOME `k_x : Fin n` with `n - d - 1 ≤ (E_set 0 x k_x).card`!
  have hper_col : ∀ x ∈ Good i_star, ∃ k_x : Fin n,
      n - d - 1 ≤ (E_set M A₀ B q r 0 x k_x).card := by
    intro x hx_good
    have hx_notHq : A₀ i_star x ∉ H_q := (Finset.mem_filter.mp hx_good).2
    have hx_notFq : A₀ i_star x ∉ F_q := fun hm => hx_notHq (hFq_sub_Hq hm)
    obtain ⟨hSle_er_ind, hSle_er_cl⟩ := hSle_erase_ind i_star histar_cases
    rw [← hSle_er_cl] at hx_notFq
    have hx_E : A₀ i_star x ∈ M.E :=
      (hB i_star).subset_ground (by rw [← hA₀ i_star]; exact Set.mem_range_self x)
    have hq_rep_ind : M.Indep (insert (A₀ i_star x)
        (((S_le.erase i_star).image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ)) :=
      ((hSle_er_ind.notMem_closure_iff hx_E).mp hx_notFq).1
    have histar_mem_Sle : i_star ∈ S_le := by
      rcases histar_cases with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hi₂_lt_r⟩
    have hxq_ne : x ≠ q := by
      intro hEq
      subst hEq
      apply hx_notFq
      rw [hSle_er_cl]
      rcases histar_cases with rfl | rfl
      · exact herq_cl
      · have hm : A₀ i_star x ∈ ((S_lt.image (fun ℓ => A₀ ℓ x) : Finset ℕ) : Set ℕ) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi₂_Slt)
        exact M.subset_closure _ hA₀_q.subset_ground hm
    -- Perform the initial kick `A₁ := swapRow A₀ i_star q x`:
    let A₁ := swapRow A₀ i_star q x
    have hA₁_rng : ∀ ℓ, Set.range (A₁ ℓ) = B ℓ := swapRow_range hA₀ i_star q x
    have hglob₁ := (row_and_global_injective hrank hB hD hA₁_rng).2
    have hA₁_q_ind : M.Indep ((S_le.image (fun ℓ => A₁ ℓ q) : Finset ℕ) : Set ℕ) := by
      have hset : ((S_le.image (fun ℓ => A₁ ℓ q) : Finset ℕ) : Set ℕ) =
          insert (A₀ i_star x) (((S_le.erase i_star).image (fun ℓ => A₀ ℓ q) : Finset ℕ) : Set ℕ) := by
        ext u
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, Set.mem_insert_iff]
        constructor
        · rintro ⟨ℓ, hℓ, rfl⟩
          by_cases hEq : ℓ = i_star
          · subst hEq; left; simp [A₁, swapRow]
          · right; exact ⟨ℓ, ⟨hEq, hℓ⟩, by simp [A₁, swapRow, hEq]⟩
        · rintro (rfl | ⟨ℓ, ⟨hEq, hℓ⟩, rfl⟩)
          · exact ⟨i_star, histar_mem_Sle, by simp [A₁, swapRow]⟩
          · exact ⟨ℓ, hℓ, by simp [A₁, swapRow, hEq]⟩
      rw [hset]; exact hq_rep_ind
    have hxq : x < q := by
      by_contra hnot_lt
      apply hnot_next
      refine ⟨A₁, hA₁_rng, fun w hw => ?_, hA₁_q_ind⟩
      have hwq : w ≠ q := ne_of_lt hw
      have hwx : w ≠ x := fun hEq => hnot_lt (hEq ▸ hw)
      have hw_eq : (fun ℓ => A₁ ℓ w) = (fun ℓ => A₀ ℓ w) := by
        ext ℓ; exact swapRow_col_other A₀ i_star q x w hwq hwx ℓ
      rw [hw_eq]
      exact hA₀_lt w hw
    have hnot_ind_x : ¬ M.Indep (insert (A₀ i_star q)
        (((Finset.univ.erase i_star).image (fun ℓ => A₀ ℓ x) : Finset ℕ) : Set ℕ)) := by
      intro hind_x
      apply hnot_next
      refine ⟨A₁, hA₁_rng, fun w hw => ?_, hA₁_q_ind⟩
      by_cases hwx : w = x
      · subst hwx
        have hinj : Function.Injective (fun ℓ => A₁ ℓ w) := fun ℓ₁ ℓ₂ hEq =>
          (Prod.mk.inj (@hglob₁ (ℓ₁, w) (ℓ₂, w) hEq)).1
        apply isBase_range_of_indep_inj hrank hinj
        dsimp [A₁]
        rw [swapRow_range_col_right A₀ i_star q w hxq_ne.symm]
        exact hind_x
      · have hwq : w ≠ q := ne_of_lt hw
        have hw_eq : (fun ℓ => A₁ ℓ w) = (fun ℓ => A₀ ℓ w) := by
          ext ℓ; exact swapRow_col_other A₀ i_star q x w hwq hwx ℓ
        rw [hw_eq]
        exact hA₀_lt w hw
    -- Extract alternate circuit row `k_x ≠ i_star` in column `x`:
    have hcol_x_ind : M.Indep (((Finset.univ.erase i_star).image (fun ℓ => A₀ ℓ x) : Finset ℕ) : Set ℕ) := by
      refine (hA₀_lt x hxq).indep.subset ?_
      intro u hu
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨ℓ, _, rfl⟩
      exact Set.mem_range_self ℓ
    have hinj_col_x : Set.InjOn (fun ℓ : Fin n => A₀ ℓ x) (Finset.univ.erase i_star : Set (Fin n)) :=
      fun ℓ₁ _ ℓ₂ _ hEq => (Prod.mk.inj (@hglob₀ (ℓ₁, x) (ℓ₂, x) hEq)).1
    have he_iq_B : A₀ i_star q ∈ B i_star := by rw [← hA₀ i_star]; exact Set.mem_range_self q
    have he_iq_ind : M.Indep ({A₀ i_star q} : Set ℕ) :=
      (hB i_star).indep.subset (Set.singleton_subset_iff.mpr he_iq_B)
    have he_iq_notMem : A₀ i_star q ∉
        (((Finset.univ.erase i_star).image (fun ℓ => A₀ ℓ x) : Finset ℕ) : Set ℕ) := by
      intro hm
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨ℓ, hℓ, hEq⟩
      exact (Finset.ne_of_mem_erase hℓ) (Prod.mk.inj (@hglob₀ (ℓ, x) (i_star, q) hEq)).1
    obtain ⟨he_iq_cl, k_x, hkx_er, hkx_ind⟩ :=
      exists_erase_indep_of_insert_not_indep (Finset.univ.erase i_star) (fun ℓ => A₀ ℓ x)
        hinj_col_x hcol_x_ind he_iq_ind he_iq_notMem hnot_ind_x
    have hkx_ne : k_x ≠ i_star := Finset.ne_of_mem_erase hkx_er
    refine ⟨k_x, ?_⟩
    -- Verify `(A₁, {q, x})` witnesses `z ∈ E_set ... 0 x k_x` for all `z ∉ {q, x}` with `A₀ k_x z ∉ H_x`:
    let I_xi : Set ℕ := (((Finset.univ.erase i_star).image (fun ℓ => A₀ ℓ x) : Finset ℕ) : Set ℕ)
    let H_x : Set ℕ := M.closure I_xi
    have hIxi_lt : I_xi.encard < (n : ℕ∞) := by
      dsimp [I_xi]
      rw [finset_image_encard_of_injOn _ _ hinj_col_x]
      have hc : (Finset.univ.erase i_star).card < n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i_star), Finset.card_fin]
        omega
      exact_mod_cast hc
    have hHx_flat : M.IsFlat H_x := M.isFlat_closure I_xi
    have hHx_ne : H_x ≠ M.E := closure_ne_ground_of_indep_lt hrank hcol_x_ind hIxi_lt
    have hA₁_x_eq : (((Finset.univ.erase k_x).image (fun ℓ => A₁ ℓ x) : Finset ℕ) : Set ℕ) =
        insert (A₀ i_star q)
          ((((Finset.univ.erase i_star).erase k_x).image (fun ℓ => A₀ ℓ x) : Finset ℕ) : Set ℕ) := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_insert_iff]
      constructor
      · rintro ⟨ℓ, hℓk, rfl⟩
        by_cases hℓi : ℓ = i_star
        · subst hℓi; left; simp [A₁, swapRow]
        · right; exact ⟨ℓ, ⟨hℓk, hℓi⟩, by simp [A₁, swapRow, hℓi]⟩
      · rintro (rfl | ⟨ℓ, ⟨hℓk, hℓi⟩, rfl⟩)
        · exact ⟨i_star, hkx_ne.symm, by simp [A₁, swapRow]⟩
        · exact ⟨ℓ, hℓk, by simp [A₁, swapRow, hℓi]⟩
    have hA₁_x_ind : M.Indep (((Finset.univ.erase k_x).image (fun ℓ => A₁ ℓ x) : Finset ℕ) : Set ℕ) := by
      rw [hA₁_x_eq]; exact hkx_ind
    have hcl_A₁x_eq : M.closure (((Finset.univ.erase k_x).image (fun ℓ => A₁ ℓ x) : Finset ℕ) : Set ℕ) = H_x := by
      rw [hA₁_x_eq]
      exact closure_exchange_eq (Finset.univ.erase i_star) (fun ℓ => A₀ ℓ x)
        hcol_x_ind ((hB i_star).subset_ground he_iq_B) hnot_ind_x hkx_er hkx_ind
    let T₀ : Finset (Fin n) := {q, x}
    have hT₀_card : T₀.card ≤ 0 + 2 := Finset.card_le_two
    have hmem_E0 : ∀ z : Fin n, z ∉ T₀ → A₀ k_x z ∉ H_x →
        z ∈ E_set M A₀ B q r 0 x k_x := by
      intro z hz_notT₀ hz_notHx
      have hkz_E : A₀ k_x z ∈ M.E :=
        (hB k_x).subset_ground (by rw [← hA₀ k_x]; exact Set.mem_range_self z)
      rw [← hcl_A₁x_eq] at hz_notHx
      have hind_ins : M.Indep (insert (A₀ k_x z)
          (((Finset.univ.erase k_x).image (fun ℓ => A₁ ℓ x) : Finset ℕ) : Set ℕ)) :=
        ((hA₁_x_ind.notMem_closure_iff hkz_E).mp hz_notHx).1
      refine mem_E_set_iff.mpr ⟨A₁, T₀, hA₁_rng, by simp [T₀], by simp [T₀], hxq, hT₀_card,
        fun w hw ℓ => ?_, by simp [A₁, swapRow, hkx_ne], hA₁_q_ind, fun w hw hwx => ?_,
        hA₁_x_ind, hz_notT₀, hind_ins⟩
      · have hwq : w ≠ q := fun hEq => hw (by simp [T₀, hEq])
        have hwx : w ≠ x := fun hEq => hw (by simp [T₀, hEq])
        exact swapRow_col_other A₀ i_star q x w hwq hwx ℓ
      · have hwq : w ≠ q := ne_of_lt hw
        have hw_eq : (fun ℓ => A₁ ℓ w) = (fun ℓ => A₀ ℓ w) := by
          ext ℓ; exact swapRow_col_other A₀ i_star q x w hwq hwx ℓ
        rw [hw_eq]
        exact hA₀_lt w hw
    -- Count blocked columns `U_xblk := {z ≠ x | A₀ k_x z ∈ H_x}` inside `H_x`:
    let U_xblk : Finset (Fin n) := (Finset.univ.erase x).filter (fun z => A₀ k_x z ∈ H_x)
    let P_xbase : Finset (Fin n × Fin n) := (Finset.univ.erase i_star).image (fun ℓ => (ℓ, x))
    let P_kick : Finset (Fin n × Fin n) := {(i_star, q)}
    let P_xblk : Finset (Fin n × Fin n) := U_xblk.image (fun z => (k_x, z))
    have hPxbase_card : P_xbase.card = n - 1 := by
      dsimp [P_xbase]
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ i_star), Finset.card_fin]
    have hPxblk_card : P_xblk.card = U_xblk.card :=
      Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
    have hdj1 : Disjoint P_xbase P_kick := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨ℓ, hℓ, rfl⟩
      rw [Finset.mem_singleton] at hp2
      exact (Finset.ne_of_mem_erase hℓ) (Prod.mk.inj hp2).1
    have hdj2 : Disjoint P_xbase P_xblk := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨z, hz, hEq⟩
      exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp hz).1) (Prod.mk.inj hEq).2
    have hdj3 : Disjoint P_kick P_xblk := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_singleton] at hp1
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      rw [hp1] at hEq
      exact hkx_ne (Prod.mk.inj hEq).1
    have hall_Hx : ∀ p ∈ (P_xbase ∪ P_kick) ∪ P_xblk, A₀ p.1 p.2 ∈ H_x := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp12 | hp3
      · rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · rcases Finset.mem_image.mp hp1 with ⟨ℓ, hℓ, rfl⟩
          exact M.subset_closure I_xi hcol_x_ind.subset_ground
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun ℓ => A₀ ℓ x) hℓ))
        · rw [Finset.mem_singleton] at hp2
          rw [hp2]; exact he_iq_cl
      · rcases Finset.mem_image.mp hp3 with ⟨z, hz, rfl⟩
        exact (Finset.mem_filter.mp hz).2
    have hHx_bound := card_pairs_in_flat_le hrank hB hD hflat hA₀ hHx_flat hHx_ne _ hall_Hx
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj2, hdj3⟩),
      Finset.card_union_of_disjoint hdj1, hPxbase_card, Finset.card_singleton,
      hPxblk_card] at hHx_bound
    have huniv_x : (Finset.univ : Finset (Fin n)) ⊆
        (E_set M A₀ B q r 0 x k_x ∪ U_xblk) ∪ T₀ := by
      intro z _
      by_cases hzT₀ : z ∈ T₀
      · exact Finset.mem_union_right _ hzT₀
      · by_cases hzHx : A₀ k_x z ∈ H_x
        · have hzx : z ≠ x := fun hEq => hzT₀ (by simp [T₀, hEq])
          have hz_blk : z ∈ U_xblk :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩, hzHx⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hz_blk)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmem_E0 z hzT₀ hzHx))
    have hcov_x : n ≤ (E_set M A₀ B q r 0 x k_x).card + U_xblk.card + T₀.card := by
      have h1 := Finset.card_le_card huniv_x
      rw [Finset.card_fin] at h1
      exact le_trans h1 (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  -- 4. Sum `n - d - 1 ≤ ∑ i, (E_set 0 x i).card` over all `x ∈ Good i_star`!
  have hcol_sum : ∀ x ∈ Good i_star,
      n - d - 1 ≤ ∑ i : Fin n, (E_set M A₀ B q r 0 x i).card := by
    intro x hx
    obtain ⟨k_x, hkx_le⟩ := hper_col x hx
    exact le_trans hkx_le
      (Finset.single_le_sum (f := fun i : Fin n => (E_set M A₀ B q r 0 x i).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k_x))
  calc (n - (d + 1) / 2) * (n - d - 1)
      ≤ (Good i_star).card * (n - d - 1) := Nat.mul_le_mul_right _ histar_card
    _ = ∑ _x ∈ Good i_star, (n - d - 1) := by simp
    _ ≤ ∑ x ∈ Good i_star, ∑ i : Fin n, (E_set M A₀ B q r 0 x i).card :=
        Finset.sum_le_sum hcol_sum
    _ ≤ ∑ x : Fin n, ∑ i : Fin n, (E_set M A₀ B q r 0 x i).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end RotaR2H1Proof

theorem OMA.solution : OMA.R_wp_rota_s_basis_conjecture_R2.H1 := by
  intro M n d L hn2 hsize hrank B hB hD hflat hfail
  obtain ⟨q, r, A₀, hr_pos, hA₀, hA₀_lt, hA₀_q, hnot_next⟩ :=
    RotaR2H1Proof.exists_first_failure hn2 hrank hB hD hfail
  refine ⟨RotaR2H1Proof.E_set M A₀ B q r, ?_, ?_⟩
  · exact RotaR2H1Proof.seed_bound hn2 (by omega) hrank hB hD hflat
      hr_pos hA₀ hA₀_lt hA₀_q hnot_next
  · intro t _ z
    exact ⟨RotaR2H1Proof.K_of M A₀ B q r t z,
      RotaR2H1Proof.step_chart_props hrank hB hD hflat hA₀ hA₀_lt hnot_next t z⟩
