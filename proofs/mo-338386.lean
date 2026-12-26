import OMAStatements.S_mo_338386

/-!
Proof of OMA.S_mo_338386.main (question: https://mathoverflow.net/questions/338386).
The result is known (Wang–Zhou, arXiv:2406.08664); this file uses its own elementary
chain-homotopy argument, written for this formalization:
* `F` is a "subdivide-and-push" chain map, defined recursively by cones. Each simplex σ is
  coned from a point of K near `ψ(c(σ))`, where `c(σ)` is the midpoint of a diametral pair
  of σ's vertices (within `0.87·diam` of every vertex) and `ψ` moves points 3 units toward 0.
* The homotopy `D : id ≃ F` is also defined by cones (acyclic carriers).
* Each application of `F` shrinks the radius of the support by at least 2. After enough
  steps the cycle lies near the origin and can be coned off. We take `δ₀ = 100`.
-/

namespace OMA.S_mo_338386

section Alg
variable {E : Type} [MetricSpace E] {K : Set E} {δ : ℝ}

noncomputable def bdS (n : ℕ) (σ : Simp K δ (n+1)) : Simp K δ n →₀ ℤ :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face σ i) (1 : ℤ)

noncomputable def bdL (n : ℕ) : (Simp K δ (n+1) →₀ ℤ) →ₗ[ℤ] (Simp K δ n →₀ ℤ) :=
  Finsupp.linearCombination ℤ (bdS n)

lemma bd_eq (n : ℕ) (c : Simp K δ (n+1) →₀ ℤ) : bd K δ n c = bdL n c := by
  simp [bd, bdL, bdS, Finsupp.linearCombination_apply]

lemma succAbove_val {m : ℕ} (p : Fin (m+1)) (k : Fin m) :
    ((p.succAbove k : Fin (m+1)) : ℕ) = if (k : ℕ) < p then (k : ℕ) else k + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

lemma face_face (n : ℕ) (σ : Simp K δ (n+2)) (i : Fin (n+3)) (j : Fin (n+2))
    (i' : Fin (n+3)) (j' : Fin (n+2)) (h1 : (j : ℕ) < i) (h2 : (i' : ℕ) = j) (h3 : (j' : ℕ) + 1 = i) :
    face (face σ i) j = face (face σ i') j' := by
  apply Subtype.ext
  funext k
  have : i.succAbove (j.succAbove k) = i'.succAbove (j'.succAbove k) := by
    apply Fin.ext
    rw [succAbove_val, succAbove_val, succAbove_val, succAbove_val]
    split_ifs <;> omega
  simp only [face, this]

lemma bdL_single (n : ℕ) (σ : Simp K δ (n+1)) : bdL n (Finsupp.single σ 1) = bdS n σ := by
  simp [bdL]

lemma bdL_bdS (n : ℕ) (σ : Simp K δ (n+2)) : bdL n (bdS (n+1) σ) = 0 := by
  simp only [bdS, map_sum, map_zsmul, bdL_single, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun p _ => if h : (p.2 : ℕ) < p.1 then
        ((⟨p.2, by have := p.2.isLt; omega⟩ : Fin (n+3)), (⟨(p.1 : ℕ) - 1, by have := p.1.isLt; omega⟩ : Fin (n+2)))
      else ((⟨p.2 + 1, by have := p.2.isLt; omega⟩ : Fin (n+3)), (⟨p.1, by have := p.2.isLt; omega⟩ : Fin (n+2)))) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    dsimp only
    split_ifs with h
    · rw [face_face n σ i j ⟨j, by omega⟩ ⟨(i:ℕ) - 1, by omega⟩ h rfl (by simp; omega)]
      obtain ⟨i0, hi⟩ : ∃ i0, (i : ℕ) = i0 + 1 := ⟨(i:ℕ) - 1, by omega⟩
      simp only [hi, Nat.add_sub_cancel, pow_succ]
      rw [← add_smul]; convert zero_smul ℤ _ using 2; ring
    · rw [face_face n σ ⟨j + 1, by omega⟩ ⟨i, by omega⟩ i j (by simp; omega) rfl rfl]
      simp only [pow_succ]
      rw [← add_smul]; convert zero_smul ℤ _ using 2; ring
  · rintro ⟨i, j⟩ _ _
    dsimp only
    split_ifs with h
    · intro heq; simp [Prod.ext_iff, Fin.ext_iff] at heq; omega
    · intro heq; simp [Prod.ext_iff, Fin.ext_iff] at heq; omega
  · intros; simp
  · rintro ⟨i, j⟩ _
    by_cases h : (j:ℕ) < i
    · have h2 : ¬ ((i:ℕ)-1 < (j:ℕ)) := by omega
      simp only [h, h2, dif_pos, dif_neg, not_false_eq_true, Prod.ext_iff, Fin.ext_iff]
      refine ⟨?_, trivial⟩
      rw [Nat.sub_add_cancel]
      omega
    · have h2 : (i:ℕ) < j + 1 := by omega
      simp only [h, h2, dif_pos, dif_neg, not_false_eq_true, Prod.ext_iff, Fin.ext_iff]
      simp

lemma bdL_bdL (n : ℕ) (c : Simp K δ (n+2) →₀ ℤ) : bdL n (bdL (n+1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single σ a =>
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, bdL_single, bdL_bdS, smul_zero]

def coneSimp {n : ℕ} (p : K) (τ : Simp K δ n) (h : ∀ k, dist (p:E) (τ.1 k) ≤ δ) :
    Simp K δ (n+1) :=
  ⟨Fin.cons p τ.1, by
    have hδ : 0 ≤ δ := le_trans dist_nonneg (h 0)
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hδ
    · simpa using h j
    · simpa [dist_comm] using h i
    · simpa using τ.2 i j⟩

noncomputable def cone1 (p : K) (n : ℕ) (τ : Simp K δ n) : Simp K δ (n+1) →₀ ℤ :=
  if h : ∀ k, dist (p:E) (τ.1 k) ≤ δ then Finsupp.single (coneSimp p τ h) 1 else 0

noncomputable def coneL (p : K) (n : ℕ) : (Simp K δ n →₀ ℤ) →ₗ[ℤ] (Simp K δ (n+1) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (cone1 p n)

def ptS (p : K) (hδ : 0 ≤ δ) : Simp K δ 0 := ⟨fun _ => p, by intro i j; simpa using hδ⟩

noncomputable def augL : (Simp K δ 0 →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => 1)

lemma aug_eq (c : Simp K δ 0 →₀ ℤ) : aug K δ c = augL c := by
  simp [aug, augL, Finsupp.linearCombination_apply]

def Sub (n : ℕ) (W : Set E) : Submodule ℤ (Simp K δ n →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {ρ : Simp K δ n | ∀ k, (ρ.1 k : E) ∈ W}

lemma eqOn_Sub {n : ℕ} {M : Type} [AddCommGroup M] [Module ℤ M] (W : Set E)
    (f g : (Simp K δ n →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ σ : Simp K δ n, (∀ k, (σ.1 k : E) ∈ W) → f (Finsupp.single σ 1) = g (Finsupp.single σ 1))
    (c) (hc : c ∈ Sub n W) : f c = g c := by
  unfold Sub at hc
  rw [Finsupp.supported_eq_span_single] at hc
  refine LinearMap.eqOn_span' ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  exact h σ hσ

lemma face_cone_zero {n : ℕ} (p : K) (τ : Simp K δ (n+1)) (h) :
    face (coneSimp p τ h) 0 = τ := by
  apply Subtype.ext; funext k; simp [face, coneSimp]

lemma face_cone_succ {n : ℕ} (p : K) (τ : Simp K δ (n+1)) (h) (i : Fin (n+2)) :
    face (coneSimp p τ h) i.succ = coneSimp p (face τ i) (fun _ => h _) := by
  apply Subtype.ext; funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [face, coneSimp]
  · simp [face, coneSimp, Fin.succ_succAbove_succ]

lemma bd_cone_single {n : ℕ} (p : K) (τ : Simp K δ (n+1)) (h) :
    bdL (n+1) (Finsupp.single (coneSimp p τ h) 1) = Finsupp.single τ 1 - coneL p n (bdS n τ) := by
  rw [bdL_single, bdS, Fin.sum_univ_succ, face_cone_zero]
  simp only [bdS, map_sum, map_zsmul, coneL, Finsupp.linearCombination_single, one_smul,
    face_cone_succ, cone1]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dif_pos (show ∀ k, dist (p:E) ((face τ i).1 k) ≤ δ from fun k => h _)]

lemma bd_cone_single0 (p : K) (τ : Simp K δ 0) (h) (hδ : 0 ≤ δ) :
    bdL 0 (Finsupp.single (coneSimp p τ h) 1) = Finsupp.single τ 1 - Finsupp.single (ptS p hδ) 1 := by
  rw [bdL_single, bdS, Fin.sum_univ_two]
  have e0 : face (coneSimp p τ h) 0 = τ := by
    apply Subtype.ext; funext k; simp [face, coneSimp]
  have e1 : face (coneSimp p τ h) 1 = ptS p hδ := by
    apply Subtype.ext; funext k
    have : k = 0 := Fin.ext (by have := k.isLt; simp)
    subst this; rfl
  rw [e0, e1]; simp [sub_eq_add_neg]

lemma bd_cone {n : ℕ} (p : K) (c : Simp K δ (n+1) →₀ ℤ) (hc : c ∈ Sub (n+1) (Metric.closedBall (p:E) δ)) :
    bdL (n+1) (coneL p (n+1) c) = c - coneL p n (bdL n c) := by
  refine eqOn_Sub (Metric.closedBall (p:E) δ) ((bdL (n+1)).comp (coneL p (n+1)))
    (LinearMap.id - (coneL p n).comp (bdL n)) ?_ c hc
  intro σ hσ
  have h : ∀ k, dist (p:E) (σ.1 k) ≤ δ := fun k => by
    have := hσ k; rw [Metric.mem_closedBall, dist_comm] at this; exact this
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, coneL,
    Finsupp.linearCombination_single, one_smul, cone1, dif_pos h]
  rw [bd_cone_single, bdL_single]; rfl

lemma bd_cone0 (p : K) (hδ : 0 ≤ δ) (c : Simp K δ 0 →₀ ℤ) (hc : c ∈ Sub 0 (Metric.closedBall (p:E) δ)) :
    bdL 0 (coneL p 0 c) = c - augL c • Finsupp.single (ptS p hδ) 1 := by
  refine eqOn_Sub (Metric.closedBall (p:E) δ) ((bdL 0).comp (coneL p 0))
    (LinearMap.id - augL.smulRight (Finsupp.single (ptS p hδ) 1)) ?_ c hc
  intro σ hσ
  have h : ∀ k, dist (p:E) (σ.1 k) ≤ δ := fun k => by
    have := hσ k; rw [Metric.mem_closedBall, dist_comm] at this; exact this
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, coneL,
    Finsupp.linearCombination_single, one_smul, cone1, dif_pos h, LinearMap.smulRight_apply, augL]
  rw [bd_cone_single0 p σ h hδ]

lemma aug_bd (c : Simp K δ 1 →₀ ℤ) : augL (bdL 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single σ a =>
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, bdL_single]
    simp [bdS, augL, Fin.sum_univ_two]

def Vtx {n : ℕ} (σ : Simp K δ n) : Set E := Set.range (fun k => (σ.1 k : E))

lemma hδ0 {n : ℕ} (σ : Simp K δ n) : 0 ≤ δ := by simpa using σ.2 0 0

noncomputable def Fm (qf : Set E → K) : (n : ℕ) → Simp K δ n → (Simp K δ n →₀ ℤ)
  | 0, σ => Finsupp.single (ptS (qf (Vtx σ)) (hδ0 σ)) 1
  | n+1, σ => coneL (qf (Vtx σ)) n (Finsupp.linearCombination ℤ (Fm qf n) (bdS n σ))

noncomputable def Fl (qf : Set E → K) (n : ℕ) : (Simp K δ n →₀ ℤ) →ₗ[ℤ] (Simp K δ n →₀ ℤ) :=
  Finsupp.linearCombination ℤ (Fm qf n)

noncomputable def Dm (qf : Set E → K) : (n : ℕ) → Simp K δ n → (Simp K δ (n+1) →₀ ℤ)
  | 0, σ => coneL (qf (Vtx σ)) 0 (Fm qf 0 σ - Finsupp.single σ 1)
  | n+1, σ => coneL (qf (Vtx σ)) (n+1) (Fm qf (n+1) σ - Finsupp.single σ 1
      - Finsupp.linearCombination ℤ (Dm qf n) (bdS n σ))

noncomputable def Dl (qf : Set E → K) (n : ℕ) : (Simp K δ n →₀ ℤ) →ₗ[ℤ] (Simp K δ (n+1) →₀ ℤ) :=
  Finsupp.linearCombination ℤ (Dm qf n)

def Qs (qf : Set E → K) (W : Set E) : Set E := {x | ∃ S ⊆ W, S.Nonempty ∧ x = (qf S : E)}

omit [MetricSpace E] in
lemma Qs_mono (qf : Set E → K) {W W' : Set E} (h : W ⊆ W') : Qs qf W ⊆ Qs qf W' := by
  rintro x ⟨S, hS, hne, rfl⟩; exact ⟨S, hS.trans h, hne, rfl⟩

lemma q_mem_Qs (qf : Set E → K) {n : ℕ} (σ : Simp K δ n) : (qf (Vtx σ) : E) ∈ Qs qf (Vtx σ) :=
  ⟨Vtx σ, le_rfl, ⟨_, 0, rfl⟩, rfl⟩

lemma Sub_mono {n : ℕ} {W W' : Set E} (h : W ⊆ W') : Sub (K := K) (δ := δ) n W ≤ Sub n W' :=
  Finsupp.supported_mono (fun _ hρ k => h (hρ k))

lemma single_mem_Sub {n : ℕ} (σ : Simp K δ n) (a : ℤ) {W : Set E} (h : Vtx σ ⊆ W) :
    Finsupp.single σ a ∈ Sub n W :=
  Finsupp.single_mem_supported ℤ a (fun k => h ⟨k, rfl⟩)

lemma lc_mem {n m : ℕ} {W : Set E} (f : Simp K δ n → (Simp K δ m →₀ ℤ))
    (P : Submodule ℤ (Simp K δ m →₀ ℤ)) (hf : ∀ σ : Simp K δ n, Vtx σ ⊆ W → f σ ∈ P)
    (c) (hc : c ∈ Sub n W) : Finsupp.linearCombination ℤ f c ∈ P := by
  unfold Sub at hc
  rw [Finsupp.supported_eq_span_single] at hc
  have : Submodule.span ℤ ((fun i => Finsupp.single i (1:ℤ)) ''
      {ρ : Simp K δ n | ∀ k, (ρ.1 k : E) ∈ W}) ≤ P.comap (Finsupp.linearCombination ℤ f) := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Finsupp.linearCombination_single, one_smul]
    exact hf σ (by rintro _ ⟨k, rfl⟩; exact hσ k)
  exact this hc

lemma vtx_face {n : ℕ} (σ : Simp K δ (n+1)) (i : Fin (n+2)) : Vtx (face σ i) ⊆ Vtx σ := by
  rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩

lemma bdS_mem {n : ℕ} (σ : Simp K δ (n+1)) {W : Set E} (h : Vtx σ ⊆ W) : bdS n σ ∈ Sub n W := by
  unfold bdS
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  exact single_mem_Sub _ _ ((vtx_face σ i).trans h)

lemma bdL_mem {n : ℕ} {W : Set E} (c) (hc : c ∈ Sub (K := K) (δ := δ) (n+1) W) : bdL n c ∈ Sub n W :=
  lc_mem _ _ (fun σ h => bdS_mem σ h) c hc

lemma coneL_mem {n : ℕ} (p : K) {W : Set E} (c) (hc : c ∈ Sub (K := K) (δ := δ) n W) :
    coneL p n c ∈ Sub (n+1) (insert (p:E) W) := by
  refine lc_mem _ _ (fun σ h => ?_) c hc
  unfold cone1
  split_ifs with h'
  · apply Finsupp.single_mem_supported
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [coneSimp]
    · simp only [coneSimp, Fin.cons_succ]; exact Or.inr (h ⟨k, rfl⟩)
  · exact zero_mem _

lemma Fm_mem (qf : Set E → K) (n : ℕ) (σ : Simp K δ n) : Fm qf n σ ∈ Sub n (Qs qf (Vtx σ)) := by
  induction n with
  | zero =>
    apply Finsupp.single_mem_supported
    intro k; exact q_mem_Qs qf σ
  | succ n ih =>
    simp only [Fm]
    have := coneL_mem (qf (Vtx σ)) (W := Qs qf (Vtx σ)) _
      (lc_mem (Fm qf n) _ (fun τ h => Sub_mono (Qs_mono qf h) (ih τ)) _ (bdS_mem σ le_rfl))
    rwa [Set.insert_eq_of_mem (q_mem_Qs qf σ)] at this

lemma Fl_mem (qf : Set E → K) (n : ℕ) {W : Set E} (c) (hc : c ∈ Sub (K := K) (δ := δ) n W) :
    Fl qf n c ∈ Sub n (Qs qf W) :=
  lc_mem _ _ (fun τ h => Sub_mono (Qs_mono qf h) (Fm_mem qf n τ)) c hc

lemma Dm_mem (qf : Set E → K) (n : ℕ) (σ : Simp K δ n) :
    Dm qf n σ ∈ Sub (n+1) (Vtx σ ∪ Qs qf (Vtx σ)) := by
  have hq : (qf (Vtx σ) : E) ∈ Vtx σ ∪ Qs qf (Vtx σ) := Or.inr (q_mem_Qs qf σ)
  induction n with
  | zero =>
    simp only [Dm]
    have := coneL_mem (qf (Vtx σ)) (W := Vtx σ ∪ Qs qf (Vtx σ)) _
      (Submodule.sub_mem _ (Sub_mono Set.subset_union_right (Fm_mem qf 0 σ))
        (single_mem_Sub σ 1 Set.subset_union_left))
    rwa [Set.insert_eq_of_mem hq] at this
  | succ n ih =>
    simp only [Dm]
    have := coneL_mem (qf (Vtx σ)) (W := Vtx σ ∪ Qs qf (Vtx σ)) _
      (Submodule.sub_mem _ (Submodule.sub_mem _
        (Sub_mono Set.subset_union_right (Fm_mem qf (n+1) σ))
        (single_mem_Sub σ 1 Set.subset_union_left))
        (lc_mem (Dm qf n) _ (fun τ h => Sub_mono (Set.union_subset_union h (Qs_mono qf h))
          (ih τ (Or.inr (q_mem_Qs qf τ)))) _ (bdS_mem σ le_rfl)))
    rwa [Set.insert_eq_of_mem hq] at this

def HQ (qf : Set E → K) : Prop :=
  ∀ (n : ℕ) (σ : Simp K δ n), Vtx σ ∪ Qs qf (Vtx σ) ⊆ Metric.closedBall (qf (Vtx σ) : E) δ

lemma augL_Fl (qf : Set E → K) (c : Simp K δ 0 →₀ ℤ) : augL (Fl qf 0 c) = augL c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single σ a => simp [Fl, augL, Fm]

lemma X_mem (qf : Set E → K) (hq : HQ (K := K) (δ := δ) qf) {n : ℕ} (σ : Simp K δ (n+1)) :
    Fl qf n (bdS n σ) ∈ Sub n (Metric.closedBall (qf (Vtx σ) : E) δ) :=
  Sub_mono (Set.subset_union_right.trans (hq (n+1) σ)) (Fl_mem qf n _ (bdS_mem σ le_rfl))

lemma chain_map (qf : Set E → K) (hq : HQ (K := K) (δ := δ) qf) (n : ℕ) :
    (bdL (K := K) (δ := δ) n).comp (Fl qf (n+1)) = (Fl qf n).comp (bdL n) := by
  induction n with
  | zero =>
    apply Finsupp.lhom_ext; intro σ a
    rw [← Finsupp.smul_single_one]; simp only [LinearMap.comp_apply, map_zsmul]; congr 1
    have e : Fl qf 1 (Finsupp.single σ 1) = coneL (qf (Vtx σ)) 0 (Fl qf 0 (bdS 0 σ)) := by
      simp [Fl, Fm]
    rw [e, bd_cone0 _ (hδ0 σ) _ (X_mem qf hq σ), augL_Fl, ← bdL_single, aug_bd, zero_smul,
      sub_zero]
  | succ n ih =>
    apply Finsupp.lhom_ext; intro σ a
    rw [← Finsupp.smul_single_one]; simp only [LinearMap.comp_apply, map_zsmul]; congr 1
    have e : Fl qf (n+2) (Finsupp.single σ 1) = coneL (qf (Vtx σ)) (n+1) (Fl qf (n+1) (bdS (n+1) σ)) := by
      simp [Fl, Fm]
    rw [e, bd_cone _ _ (X_mem qf hq σ)]
    have := congrArg (fun f => f (bdS (n+1) σ)) ih
    simp only [LinearMap.comp_apply] at this
    rw [this, ← bdL_single, bdL_bdL, map_zero, map_zero, sub_zero, bdL_single]

lemma homotopy0 (qf : Set E → K) (hq : HQ (K := K) (δ := δ) qf) :
    (bdL (K := K) (δ := δ) 0).comp (Dl qf 0) = Fl qf 0 - LinearMap.id := by
  apply Finsupp.lhom_ext; intro σ a
  rw [← Finsupp.smul_single_one]; simp only [LinearMap.comp_apply, map_zsmul]; congr 1
  have hY : Fm qf 0 σ - Finsupp.single σ 1 ∈ Sub 0 (Metric.closedBall (qf (Vtx σ) : E) δ) :=
    Sub_mono (hq 0 σ) (Submodule.sub_mem _ (Sub_mono Set.subset_union_right (Fm_mem qf 0 σ))
        (single_mem_Sub σ 1 Set.subset_union_left))
  simp only [Dl, Finsupp.linearCombination_single, one_smul, Dm]
  rw [bd_cone0 _ (hδ0 σ) _ hY]
  simp [Fl, Fm, augL]

lemma homotopy_single (qf : Set E → K) (hq : HQ (K := K) (δ := δ) qf) (n : ℕ) (σ : Simp K δ (n+1))
    (hD : bdL n (Dl qf n (bdS n σ)) = Fl qf n (bdS n σ) - bdS n σ) :
    bdL (n+1) (Dl qf (n+1) (Finsupp.single σ 1)) =
      Fl qf (n+1) (Finsupp.single σ 1) - Finsupp.single σ 1 - Dl qf n (bdL n (Finsupp.single σ 1)) := by
  have hY : Fm qf (n+1) σ - Finsupp.single σ 1 - Dl qf n (bdS n σ) ∈
      Sub (n+1) (Metric.closedBall (qf (Vtx σ) : E) δ) :=
    Sub_mono (hq (n+1) σ) (Submodule.sub_mem _ (Submodule.sub_mem _
      (Sub_mono Set.subset_union_right (Fm_mem qf (n+1) σ))
      (single_mem_Sub σ 1 Set.subset_union_left))
      (lc_mem (Dm qf n) _ (fun τ h => Sub_mono (Set.union_subset_union h (Qs_mono qf h))
        (Dm_mem qf n τ)) _ (bdS_mem σ le_rfl)))
  have e : Dl qf (n+1) (Finsupp.single σ 1) =
      coneL (qf (Vtx σ)) (n+1) (Fm qf (n+1) σ - Finsupp.single σ 1 - Dl qf n (bdS n σ)) := by
    simp [Dl, Dm]
  have hF : bdL n (Fm qf (n+1) σ) = Fl qf n (bdS n σ) := by
    have := congrArg (fun f => f (Finsupp.single σ 1)) (chain_map qf hq n)
    simpa [Fl, bdL_single] using this
  rw [e, bd_cone _ _ hY]
  simp only [map_sub, hF, hD, bdL_single]
  simp [Fl]

lemma homotopyS (qf : Set E → K) (hq : HQ (K := K) (δ := δ) qf) (n : ℕ) :
    (bdL (K := K) (δ := δ) (n+1)).comp (Dl qf (n+1)) = Fl qf (n+1) - LinearMap.id - (Dl qf n).comp (bdL n) := by
  induction n with
  | zero =>
    apply Finsupp.lhom_ext; intro σ a
    rw [← Finsupp.smul_single_one]; simp only [LinearMap.comp_apply, map_zsmul]; congr 1
    refine homotopy_single qf hq 0 σ ?_
    have := congrArg (fun f => f (bdS 0 σ)) (homotopy0 qf hq)
    simpa using this
  | succ n ih =>
    apply Finsupp.lhom_ext; intro σ a
    rw [← Finsupp.smul_single_one]; simp only [LinearMap.comp_apply, map_zsmul]; congr 1
    refine homotopy_single qf hq (n+1) σ ?_
    have := congrArg (fun f => f (bdS (n+1) σ)) ih
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at this
    rw [this, ← bdL_single, bdL_bdL, map_zero, sub_zero]

lemma final_pos (qf : Set E → K) (hq : HQ (K := K) (δ := δ) qf) (B : ℕ → Set E) (N0 : ℕ) (p0 : K)
    (hstep : ∀ N, N0 < N → Qs qf (B N) ⊆ B (N-1))
    (hbase : ∀ N, N ≤ N0 → B N ⊆ Metric.closedBall (p0 : E) δ) :
    ∀ N n (z : Simp K δ (n+1) →₀ ℤ), z ∈ Sub (n+1) (B N) → bdL n z = 0 →
      ∃ b, bdL (n+1) b = z := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n z hz hc
  by_cases hN : N ≤ N0
  · refine ⟨coneL p0 (n+1) z, ?_⟩
    rw [bd_cone _ _ (Sub_mono (hbase N hN) hz), hc, map_zero, sub_zero]
  · replace hN : N0 < N := by omega
    have hz' : Fl qf (n+1) z ∈ Sub (n+1) (B (N-1)) := Sub_mono (hstep N hN) (Fl_mem qf _ _ hz)
    have hc' : bdL n (Fl qf (n+1) z) = 0 := by
      have := congrArg (fun f => f z) (chain_map qf hq n)
      simp only [LinearMap.comp_apply] at this
      rw [this, hc, map_zero]
    obtain ⟨b, hb⟩ := ih (N-1) (by omega) n _ hz' hc'
    refine ⟨b - Dl qf (n+1) z, ?_⟩
    have := congrArg (fun f => f z) (homotopyS qf hq n)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hc, map_zero,
      sub_zero] at this
    rw [map_sub, hb, this]; abel

lemma final_zero (qf : Set E → K) (hq : HQ (K := K) (δ := δ) qf) (B : ℕ → Set E) (N0 : ℕ) (p0 : K)
    (hδ : 0 ≤ δ)
    (hstep : ∀ N, N0 < N → Qs qf (B N) ⊆ B (N-1))
    (hbase : ∀ N, N ≤ N0 → B N ⊆ Metric.closedBall (p0 : E) δ) :
    ∀ N (z : Simp K δ 0 →₀ ℤ), z ∈ Sub 0 (B N) → augL z = 0 →
      ∃ b, bdL 0 b = z := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro z hz hc
  by_cases hN : N ≤ N0
  · refine ⟨coneL p0 0 z, ?_⟩
    rw [bd_cone0 _ hδ _ (Sub_mono (hbase N hN) hz), hc, zero_smul, sub_zero]
  · replace hN : N0 < N := by omega
    have hz' : Fl qf 0 z ∈ Sub 0 (B (N-1)) := Sub_mono (hstep N hN) (Fl_mem qf _ _ hz)
    have hc' : augL (Fl qf 0 z) = 0 := by rw [augL_Fl, hc]
    obtain ⟨b, hb⟩ := ih (N-1) (by omega) _ hz' hc'
    refine ⟨b - Dl qf 0 z, ?_⟩
    have := congrArg (fun f => f z) (homotopy0 qf hq)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at this
    rw [map_sub, hb, this]; abel

end Alg

section Geo
variable {d : ℕ}

open Classical in
noncomputable def cen (S : Set (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  if h : ∃ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      p.1 ∈ S ∧ p.2 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist p.1 p.2
  then (1/2 : ℝ) • ((Classical.choose h).1 + (Classical.choose h).2) else 0

lemma cen_spec (S : Set (EuclideanSpace ℝ (Fin d))) (hf : S.Finite) (hne : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, cen S = (1/2 : ℝ) • (a + b) ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist a b := by
  have h : ∃ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      p.1 ∈ S ∧ p.2 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist p.1 p.2 := by
    obtain ⟨p, hp, hmax⟩ := Set.exists_max_image (S ×ˢ S) (fun p => dist p.1 p.2) (hf.prod hf)
      (hne.prod hne)
    exact ⟨p, hp.1, hp.2, fun x hx y hy => hmax (x, y) ⟨hx, hy⟩⟩
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  exact ⟨_, h1, _, h2, by simp [cen, h], h3⟩

lemma cen_norm (S : Set (EuclideanSpace ℝ (Fin d))) (N : ℝ) (hN : 0 ≤ N)
    (hS : S ⊆ Metric.closedBall 0 N) : ‖cen S‖ ≤ N := by
  unfold cen
  split_ifs with h
  · obtain ⟨h1, h2, -⟩ := Classical.choose_spec h
    have a1 := hS h1; have a2 := hS h2
    simp only [Metric.mem_closedBall, dist_zero_right] at a1 a2
    calc ‖(1/2 : ℝ) • ((Classical.choose h).1 + (Classical.choose h).2)‖
        ≤ (1/2) * (‖(Classical.choose h).1‖ + ‖(Classical.choose h).2‖) := by
          rw [norm_smul]; norm_num
          exact norm_add_le _ _
      _ ≤ N := by linarith
  · simpa using hN

lemma mid_bound (a b v : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : dist v a ≤ dist a b) (hb : dist v b ≤ dist a b) (hab : dist a b ≤ δ) :
    dist v ((1/2 : ℝ) • (a + b)) ≤ 0.87 * δ := by
  have hp := parallelogram_law_with_norm ℝ (v - a) (v - b)
  have e1 : (v - a) + (v - b) = (2:ℝ) • (v - (1/2 : ℝ) • (a + b)) := by
    module
  have e2 : (v - a) - (v - b) = b - a := by abel
  rw [e1, e2, norm_smul] at hp
  have hba : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at ha hb ⊢
  rw [hba] at hp
  have h2n : ‖(2:ℝ)‖ = 2 := by norm_num
  rw [h2n] at hp
  have h0 := norm_nonneg (v - (1/2 : ℝ) • (a + b))
  have h1 := dist_nonneg (x := a) (y := b)
  have h2 := norm_nonneg (v - a)
  have h3 := norm_nonneg (v - b)
  have : ‖v - (1/2 : ℝ) • (a + b)‖ ^ 2 ≤ (0.87 * δ) ^ 2 := by nlinarith
  nlinarith

lemma cen_close (T : Set (EuclideanSpace ℝ (Fin d))) (hf : T.Finite) (hne : T.Nonempty) (δ : ℝ)
    (hT : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ δ) (v) (hv : v ∈ T) : dist v (cen T) ≤ 0.87 * δ := by
  obtain ⟨a, ha, b, hb, he, hm⟩ := cen_spec T hf hne
  have hδ : 0 ≤ δ := le_trans dist_nonneg (hT v hv v hv)
  rw [he]
  exact mid_bound a b v δ hδ (hm v hv a ha) (hm v hv b hb) (hT a ha b hb)

lemma cen_cen (T S : Set (EuclideanSpace ℝ (Fin d))) (hf : T.Finite) (hne : S.Nonempty) (hST : S ⊆ T)
    (δ : ℝ) (hT : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ δ) : dist (cen S) (cen T) ≤ 0.87 * δ := by
  obtain ⟨a, ha, b, hb, he, -⟩ := cen_spec S (hf.subset hST) hne
  have hT' : T.Nonempty := hne.mono hST
  have h1 := cen_close T hf hT' δ hT a (hST ha)
  have h2 := cen_close T hf hT' δ hT b (hST hb)
  rw [he, dist_eq_norm]
  rw [dist_eq_norm] at h1 h2
  have : (1/2 : ℝ) • (a + b) - cen T = (1/2 : ℝ) • ((a - cen T) + (b - cen T)) := by
    rw [smul_add, smul_add, smul_sub, smul_sub, ← smul_add]; module
  rw [this, norm_smul]
  have := norm_add_le (a - cen T) (b - cen T)
  norm_num
  linarith

noncomputable def psi (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x - (3 / ‖x‖) • x

lemma psi_dist (x : EuclideanSpace ℝ (Fin d)) : dist (psi x) x ≤ 3 := by
  rw [dist_eq_norm, psi]
  simp only [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ h]

lemma psi_norm (x : EuclideanSpace ℝ (Fin d)) (N : ℝ) (hN : 6 ≤ N) (hx : ‖x‖ ≤ N) :
    ‖psi x‖ ≤ N - 3 := by
  rw [psi]
  have : x - (3 / ‖x‖) • x = (1 - 3 / ‖x‖) • x := by rw [sub_smul, one_smul]
  rw [this, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]; linarith
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have : |1 - 3 / ‖x‖| * ‖x‖ = |‖x‖ - 3| := by
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, div_mul_cancel₀ _ h, one_mul]
    rw [this, abs_le]; constructor <;> linarith

end Geo

section Main
variable {d : ℕ}

noncomputable def qfE {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (S : Set (EuclideanSpace ℝ (Fin d))) : K :=
  ⟨Classical.choose (hK (psi (cen S))), (Classical.choose_spec (hK (psi (cen S)))).1⟩

lemma qfE_dist {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1)
    (S : Set (EuclideanSpace ℝ (Fin d))) : dist (psi (cen S)) (qfE hK S : EuclideanSpace ℝ (Fin d)) ≤ 1 :=
  (Classical.choose_spec (hK (psi (cen S)))).2

lemma HQ_E {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1) (δ : ℝ) (hδ : 100 ≤ δ) :
    HQ (K := K) (δ := δ) (qfE hK) := by
  intro n σ x hx
  have hTf : (Vtx σ).Finite := Set.finite_range _
  have hTne : (Vtx σ).Nonempty := ⟨_, 0, rfl⟩
  have hT : ∀ x ∈ Vtx σ, ∀ y ∈ Vtx σ, dist x y ≤ δ := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact σ.2 i j
  have hq1 := qfE_dist hK (Vtx σ)
  have hp1 := psi_dist (cen (Vtx σ))
  rw [Metric.mem_closedBall]
  rcases hx with hx | ⟨S, hST, hSne, rfl⟩
  · have := cen_close _ hTf hTne δ hT x hx
    have t1 := dist_triangle x (cen (Vtx σ)) (psi (cen (Vtx σ)))
    have t2 := dist_triangle x (psi (cen (Vtx σ))) (qfE hK (Vtx σ))
    rw [dist_comm (cen _)] at t1
    linarith
  · have := cen_cen _ S hTf hSne hST δ hT
    have hq2 := qfE_dist hK S
    have hp2 := psi_dist (cen S)
    have t1 := dist_triangle (qfE hK S : EuclideanSpace ℝ (Fin d)) (psi (cen S)) (cen S)
    have t2 := dist_triangle (qfE hK S : EuclideanSpace ℝ (Fin d)) (cen S) (cen (Vtx σ))
    have t3 := dist_triangle (qfE hK S : EuclideanSpace ℝ (Fin d)) (cen (Vtx σ)) (psi (cen (Vtx σ)))
    have t4 := dist_triangle (qfE hK S : EuclideanSpace ℝ (Fin d)) (psi (cen (Vtx σ))) (qfE hK (Vtx σ))
    have hq2' : dist (qfE hK S : EuclideanSpace ℝ (Fin d)) (psi (cen S)) ≤ 1 := by
      rw [dist_comm]; exact hq2
    have hp1' : dist (cen (Vtx σ)) (psi (cen (Vtx σ))) ≤ 3 := by rw [dist_comm]; exact hp1
    linarith

lemma hstep_E {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : ∀ x : EuclideanSpace ℝ (Fin d), ∃ y ∈ K, dist x y ≤ 1) :
    ∀ N : ℕ, 99 < N → Qs (qfE hK) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N) ⊆
      Metric.closedBall 0 ((N - 1 : ℕ) : ℝ) := by
  rintro N hN _ ⟨S, hS, -, rfl⟩
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := cen_norm S N (by linarith) hS
  have h2 := psi_norm (cen S) N (by linarith) h1
  have h3 := qfE_dist hK S
  have h4 := norm_le_of_mem_closedBall (show (qfE hK S : EuclideanSpace ℝ (Fin d)) ∈
    Metric.closedBall (psi (cen S)) 1 by rw [Metric.mem_closedBall, dist_comm]; exact h3)
  rw [Metric.mem_closedBall, dist_zero_right]
  have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [this]; linarith

lemma cover_E {K : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ} (n : ℕ) (z : Simp K δ n →₀ ℤ) :
    ∃ N : ℕ, z ∈ Sub n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N) := by
  refine ⟨⌈∑ σ ∈ z.support, ∑ k, ‖(σ.1 k : EuclideanSpace ℝ (Fin d))‖⌉₊, ?_⟩
  rw [Sub, Finsupp.mem_supported]
  intro σ hσ k
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_trans ?_ (Nat.le_ceil _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun σ : Simp K δ n =>
    ∑ k, ‖(σ.1 k : EuclideanSpace ℝ (Fin d))‖) (fun _ _ => by positivity) hσ)
  exact Finset.single_le_sum (f := fun k => ‖(σ.1 k : EuclideanSpace ℝ (Fin d))‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ k)

end Main

end OMA.S_mo_338386

theorem OMA.solution : type_of% @OMA.S_mo_338386.main := by
  intro d K _ _ hK _
  refine ⟨100, fun δ hδ => ?_⟩
  obtain ⟨p0, hp0K, hp0⟩ := hK 0
  have hq := OMA.S_mo_338386.HQ_E hK δ hδ
  have hbase : ∀ N : ℕ, N ≤ 99 → Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N ⊆
      Metric.closedBall ((⟨p0, hp0K⟩ : K) : EuclideanSpace ℝ (Fin d)) δ := by
    intro N hN x hx
    rw [Metric.mem_closedBall] at hx ⊢
    have : (N : ℝ) ≤ 99 := by exact_mod_cast hN
    have := dist_triangle x 0 p0
    simp only at *
    linarith
  refine ⟨fun c hc => ?_, fun n c hc => ?_⟩
  · obtain ⟨N, hN⟩ := OMA.S_mo_338386.cover_E 0 c
    obtain ⟨b, hb⟩ := OMA.S_mo_338386.final_zero _ hq _ 99 ⟨p0, hp0K⟩ (by linarith)
      (OMA.S_mo_338386.hstep_E hK) hbase N c hN (by rw [← OMA.S_mo_338386.aug_eq]; exact hc)
    exact ⟨b, by rw [OMA.S_mo_338386.bd_eq]; exact hb⟩
  · obtain ⟨N, hN⟩ := OMA.S_mo_338386.cover_E (n+1) c
    obtain ⟨b, hb⟩ := OMA.S_mo_338386.final_pos _ hq _ 99 ⟨p0, hp0K⟩
      (OMA.S_mo_338386.hstep_E hK) hbase N n c hN (by rw [← OMA.S_mo_338386.bd_eq]; exact hc)
    exact ⟨b, by rw [OMA.S_mo_338386.bd_eq]; exact hb⟩
