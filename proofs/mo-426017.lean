import OMAStatements.S_mo_426017

open OMA.S_mo_426017
open scoped Manifold ContDiff

namespace Work426017

variable {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {ι : Type} {U : ι → Set (M × ℝ)} {g : ι → ι → M × ℝ → F → F}

lemma sm_comp {S T Q : Set (M × ℝ)} {a b : M × ℝ → F → F} (ha : FibreSmooth I J S a)
    (hb : FibreSmooth I J T b) (hS : Q ⊆ S) (hT : Q ⊆ T) :
    FibreSmooth I J Q (fun z y => a z (b z y)) :=
  (ha.mono (Set.prod_mono hS le_rfl)).comp
    (contMDiffOn_fst.prodMk (hb.mono (Set.prod_mono hT le_rfl)))
    (fun _ hq => ⟨hq.1, trivial⟩)

lemma sm_base {S Q : Set (M × ℝ)} {a : M × ℝ → F → F} (ha : FibreSmooth I J S a)
    (f : M × ℝ → M × ℝ)
    (hf : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ f Q) (h : Set.MapsTo f Q S) :
    FibreSmooth I J Q (fun z => a (f z)) :=
  ha.comp ((hf.comp contMDiffOn_fst (fun _ hq => hq.1)).prodMk contMDiffOn_snd)
    (fun _ hq => ⟨h hq.1, trivial⟩)

lemma sm_local {S : Set (M × ℝ)} {a : M × ℝ → F → F}
    (h : ∀ z ∈ S, ∃ O, IsOpen O ∧ z ∈ O ∧ FibreSmooth I J (S ∩ O) a) :
    FibreSmooth I J S a := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro q hq
  obtain ⟨O, hO, hz, hs⟩ := h q.1 hq.1
  refine ⟨O ×ˢ Set.univ, hO.prod isOpen_univ, ⟨hz, trivial⟩, ?_⟩
  rw [Set.prod_inter_prod, Set.inter_self]
  exact hs

lemma sm_congr {S : Set (M × ℝ)} {a b : M × ℝ → F → F} (ha : FibreSmooth I J S a)
    (h : ∀ z ∈ S, ∀ y, b z y = a z y) : FibreSmooth I J S b :=
  ContMDiffOn.congr ha (fun q hq => h q.1 hq.1 q.2)

structure Cocycle (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (U : ι → Set (M × ℝ)) (g : ι → ι → M × ℝ → F → F) : Prop where
  op : ∀ i, IsOpen (U i)
  cov : ∀ z, ∃ i, z ∈ U i
  sm : ∀ i j, FibreSmooth I J (U i ∩ U j) (g i j)
  one : ∀ i z, z ∈ U i → ∀ y, g i i z y = y
  mul : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → ∀ y, g i j z (g j k z y) = g i k z y

noncomputable def kap (hc : Cocycle I J U g) (z : M × ℝ) : ι := (hc.cov z).choose

lemma kap_mem (hc : Cocycle I J U g) (z : M × ℝ) : z ∈ U (kap hc z) := (hc.cov z).choose_spec

lemma cancel (hc : Cocycle I J U g) {i j : ι} {z : M × ℝ} (hi : z ∈ U i) (hj : z ∈ U j)
    (y : F) : g i j z (g j i z y) = y := by
  rw [hc.mul i j i z hi hj hi, hc.one i z hi]

structure Triv (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (U : ι → Set (M × ℝ)) (g : ι → ι → M × ℝ → F → F)
    (O : Set (M × ℝ)) (τ σ : ι → M × ℝ → F → F) : Prop where
  st : ∀ i, FibreSmooth I J (O ∩ U i) (τ i)
  ss : ∀ i, FibreSmooth I J (O ∩ U i) (σ i)
  co : ∀ i j z, z ∈ O → z ∈ U i → z ∈ U j → ∀ y, τ i z y = g i j z (τ j z y)
  left : ∀ i z, z ∈ O → z ∈ U i → ∀ y, σ i z (τ i z y) = y
  right : ∀ i z, z ∈ O → z ∈ U i → ∀ y, τ i z (σ i z y) = y

lemma Triv.coinv {O : Set (M × ℝ)} {τ σ : ι → M × ℝ → F → F} (h : Triv I J U g O τ σ)
    {i j : ι} {z : M × ℝ} (hO : z ∈ O) (hi : z ∈ U i) (hj : z ∈ U j) (y : F) :
    σ i z y = σ j z (g j i z y) := by
  have e : τ j z (σ i z y) = g j i z y := by
    rw [h.co j i z hO hj hi, h.right i z hO hi]
  rw [← e, h.left j z hO hj]

lemma Triv.mono {O O' : Set (M × ℝ)} {τ σ : ι → M × ℝ → F → F} (h : Triv I J U g O τ σ)
    (hs : O' ⊆ O) : Triv I J U g O' τ σ where
  st i := (h.st i).mono (Set.prod_mono (Set.inter_subset_inter_left _ hs) le_rfl)
  ss i := (h.ss i).mono (Set.prod_mono (Set.inter_subset_inter_left _ hs) le_rfl)
  co i j z hz := h.co i j z (hs hz)
  left i z hz := h.left i z (hs hz)
  right i z hz := h.right i z (hs hz)

lemma chartTriv (hc : Cocycle I J U g) (i0 : ι) :
    Triv I J U g (U i0) (fun i => g i i0) (fun i => g i0 i) where
  st i := (hc.sm i i0).mono (Set.prod_mono (fun _ h => ⟨h.2, h.1⟩) le_rfl)
  ss i := hc.sm i0 i
  co i j z h0 hi hj y := (hc.mul i j i0 z hi hj h0 y).symm
  left i z h0 hi y := cancel hc h0 hi y
  right i z h0 hi y := cancel hc hi h0 y

lemma glue (hc : Cocycle I J U g) {V W : Set M} {a c l r p η : ℝ}
    {τ σ : ι → M × ℝ → F → F} (hT : Triv I J U g (V ×ˢ Set.Ioo a c) τ σ)
    (hV : IsOpen V) (i0 : ι) (hW : IsOpen W) (hWU : W ×ˢ Set.Ioo l r ⊆ U i0)
    (hap : a < p) (hlp : l < p) (hη : 0 < η) (hpc : p + η < c) (hpr : p + η < r) :
    ∃ τ' σ' : ι → M × ℝ → F → F, Triv I J U g ((V ∩ W) ×ˢ Set.Ioo a r) τ' σ' := by
  obtain ⟨ρ, hρs, hρid, hρm⟩ : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t ≤ p, ρ t = t) ∧
      (∀ t, p ≤ t → p ≤ ρ t ∧ ρ t ≤ p + η) := by
    refine ⟨fun t => p + (t - p) * (1 - Real.smoothTransition ((t - p) / η)), ?_, ?_, ?_⟩
    · exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp
          ((contDiff_id.sub contDiff_const).div_const η))))
    · intro t ht
      have : (t - p) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      simp only [Real.smoothTransition.zero_of_nonpos this]
      ring
    · intro t ht
      have h1 := Real.smoothTransition.nonneg ((t - p) / η)
      have h2 := Real.smoothTransition.le_one ((t - p) / η)
      have h3 : 0 ≤ (t - p) * (1 - Real.smoothTransition ((t - p) / η)) :=
        mul_nonneg (by linarith) (by linarith)
      refine ⟨by linarith, ?_⟩
      by_cases h : η ≤ t - p
      · have : 1 ≤ (t - p) / η := by rwa [le_div_iff₀ hη, one_mul]
        simp only [Real.smoothTransition.one_of_one_le this]
        linarith
      · have : (t - p) * (1 - Real.smoothTransition ((t - p) / η)) ≤ (t - p) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        push Not at h
        linarith
  let f : M × ℝ → M × ℝ := fun z => (z.1, ρ z.2)
  have hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ f :=
    contMDiff_fst.prodMk (hρs.contMDiff.comp contMDiff_snd)
  let O1 : Set (M × ℝ) := V ×ˢ Set.Ioo a c
  have hO1 : IsOpen O1 := hV.prod isOpen_Ioo
  let φ : M × ℝ → F → F := fun w y => g i0 (kap hc w) w (τ (kap hc w) w y)
  let ψ : M × ℝ → F → F := fun w y => σ (kap hc w) w (g (kap hc w) i0 w y)
  have φeq : ∀ (j : ι) (w : M × ℝ), w ∈ O1 → w ∈ U i0 → w ∈ U j → ∀ y,
      φ w y = g i0 j w (τ j w y) := by
    intro j w h1 h0 hj y
    have hk := kap_mem hc w
    show g i0 (kap hc w) w (τ (kap hc w) w y) = _
    rw [hT.co (kap hc w) j w h1 hk hj, hc.mul i0 _ j w h0 hk hj]
  have ψeq : ∀ (j : ι) (w : M × ℝ), w ∈ O1 → w ∈ U i0 → w ∈ U j → ∀ y,
      ψ w y = σ j w (g j i0 w y) := by
    intro j w h1 h0 hj y
    have hk := kap_mem hc w
    show σ (kap hc w) w (g (kap hc w) i0 w y) = _
    rw [hT.coinv h1 hk hj, hc.mul j _ i0 w hj hk h0]
  have φsm : FibreSmooth I J (O1 ∩ U i0) φ := by
    apply sm_local
    intro w hw
    refine ⟨U (kap hc w), hc.op _, kap_mem hc w, ?_⟩
    refine sm_congr (sm_comp (hc.sm i0 (kap hc w)) (hT.st (kap hc w))
      (fun v hv => ⟨hv.1.2, hv.2⟩) (fun v hv => ⟨hv.1.1, hv.2⟩)) ?_
    intro v hv y
    exact φeq _ v hv.1.1 hv.1.2 hv.2 y
  have ψsm : FibreSmooth I J (O1 ∩ U i0) ψ := by
    apply sm_local
    intro w hw
    refine ⟨U (kap hc w), hc.op _, kap_mem hc w, ?_⟩
    refine sm_congr (sm_comp (hT.ss (kap hc w)) (hc.sm (kap hc w) i0)
      (fun v hv => ⟨hv.1.1, hv.2⟩) (fun v hv => ⟨hv.2, hv.1.2⟩)) ?_
    intro v hv y
    exact ψeq _ v hv.1.1 hv.1.2 hv.2 y
  let DB : Set (M × ℝ) := (V ∩ W) ×ˢ (Set.Ioo a r ∩ Set.Ioi l)
  have hDB : ∀ z ∈ DB, z ∈ U i0 ∧ f z ∈ O1 ∧ f z ∈ U i0 := by
    intro z hz
    obtain ⟨⟨hzV, hzW⟩, ⟨hza, hzr⟩, hzl⟩ := hz
    have h0 : z ∈ U i0 := hWU ⟨hzW, hzl, hzr⟩
    refine ⟨h0, ?_⟩
    by_cases h : z.2 ≤ p
    · have e : f z = z := Prod.ext rfl (hρid _ h)
      rw [e]
      exact ⟨⟨hzV, hza, by linarith⟩, h0⟩
    · push Not at h
      have m := hρm z.2 h.le
      refine ⟨⟨hzV, ?_, ?_⟩, hWU ⟨hzW, ?_, ?_⟩⟩
      · show a < ρ z.2
        linarith [m.1]
      · show ρ z.2 < c
        linarith [m.2]
      · show l < ρ z.2
        linarith [m.1]
      · show ρ z.2 < r
        linarith [m.2]
  let τ' : ι → M × ℝ → F → F := fun i z y => if z.2 ≤ p then τ i z y else g i i0 z (φ (f z) y)
  let σ' : ι → M × ℝ → F → F := fun i z y => if z.2 ≤ p then σ i z y else ψ (f z) (g i0 i z y)
  have τB : ∀ i z, z ∈ DB → z ∈ U i → ∀ y, τ' i z y = g i i0 z (φ (f z) y) := by
    intro i z hz hi y
    by_cases h : z.2 ≤ p
    · have e : f z = z := Prod.ext rfl (hρid _ h)
      have h1 : z ∈ O1 := by
        have := (hDB z hz).2.1
        rwa [e] at this
      have h0 := (hDB z hz).1
      simp only [τ', if_pos h]
      rw [e, φeq i z h1 h0 hi, cancel hc hi h0]
    · simp only [τ', if_neg h]
  have σB : ∀ i z, z ∈ DB → z ∈ U i → ∀ y, σ' i z y = ψ (f z) (g i0 i z y) := by
    intro i z hz hi y
    by_cases h : z.2 ≤ p
    · have e : f z = z := Prod.ext rfl (hρid _ h)
      have h1 : z ∈ O1 := by
        have := (hDB z hz).2.1
        rwa [e] at this
      have h0 := (hDB z hz).1
      simp only [σ', if_pos h]
      rw [e, ψeq i z h1 h0 hi, cancel hc hi h0]
    · simp only [σ', if_neg h]
  have low : ∀ z ∈ (V ∩ W) ×ˢ Set.Ioo a r, z.2 ≤ p → z ∈ O1 := by
    intro z hz h
    exact ⟨hz.1.1, hz.2.1, by linarith⟩
  have high : ∀ z ∈ (V ∩ W) ×ˢ Set.Ioo a r, l < z.2 → z ∈ DB := by
    intro z hz h
    exact ⟨hz.1, hz.2, h⟩
  have smo : ∀ (i : ι) (A B C : M × ℝ → F → F),
      FibreSmooth I J (O1 ∩ U i) B →
      FibreSmooth I J (DB ∩ U i) C →
      (∀ z, z.2 ≤ p → ∀ y, A z y = B z y) →
      (∀ z ∈ DB, z ∈ U i → ∀ y, A z y = C z y) →
      FibreSmooth I J (((V ∩ W) ×ˢ Set.Ioo a r) ∩ U i) A := by
    intro i A B C hB hC e1 e2
    apply sm_local
    intro z hz
    by_cases h : z.2 < p
    · refine ⟨{z | z.2 < p}, isOpen_lt continuous_snd continuous_const, h, ?_⟩
      refine sm_congr (hB.mono (Set.prod_mono ?_ le_rfl)) ?_
      · intro v hv
        exact ⟨low v hv.1.1 (le_of_lt hv.2), hv.1.2⟩
      · intro v hv y
        exact e1 v (le_of_lt hv.2) y
    · push Not at h
      refine ⟨{z | l < z.2}, isOpen_lt continuous_const continuous_snd,
        show l < z.2 by linarith, ?_⟩
      refine sm_congr (hC.mono (Set.prod_mono ?_ le_rfl)) ?_
      · intro v hv
        exact ⟨high v hv.1.1 hv.2, hv.1.2⟩
      · intro v hv y
        exact e2 v (high v hv.1.1 hv.2) hv.1.2 y
  refine ⟨τ', σ', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine smo i (τ' i) (τ i) (fun z y => g i i0 z (φ (f z) y)) (hT.st i) ?_ ?_ (τB i)
    · exact sm_comp (hc.sm i i0) (sm_base φsm f hf.contMDiffOn
        (Q := DB ∩ U i) (fun z hz => (hDB z hz.1).2))
        (fun z hz => ⟨hz.2, (hDB z hz.1).1⟩) subset_rfl
    · intro z h y
      simp only [τ', if_pos h]
  · intro i
    refine smo i (σ' i) (σ i) (fun z y => ψ (f z) (g i0 i z y)) (hT.ss i) ?_ ?_ (σB i)
    · exact sm_comp (sm_base ψsm f hf.contMDiffOn
        (Q := DB ∩ U i) (fun z hz => (hDB z hz.1).2)) (hc.sm i0 i)
        subset_rfl (fun z hz => ⟨(hDB z hz.1).1, hz.2⟩)
    · intro z h y
      simp only [σ', if_pos h]
  · intro i j z hz hi hj y
    by_cases h : z.2 ≤ p
    · simp only [τ', if_pos h]
      exact hT.co i j z (low z hz h) hi hj y
    · have hb : z ∈ DB := high z hz (by push Not at h; linarith)
      rw [τB i z hb hi, τB j z hb hj, hc.mul i j i0 z hi hj (hDB z hb).1]
  · intro i z hz hi y
    by_cases h : z.2 ≤ p
    · simp only [τ', σ', if_pos h]
      exact hT.left i z (low z hz h) hi y
    · have hb : z ∈ DB := high z hz (by push Not at h; linarith)
      obtain ⟨h0, h1, h2⟩ := hDB z hb
      have hk := kap_mem hc (f z)
      rw [τB i z hb hi, σB i z hb hi, cancel hc h0 hi,
        φeq _ _ h1 h2 hk, ψeq _ _ h1 h2 hk, cancel hc hk h2, hT.left _ _ h1 hk]
  · intro i z hz hi y
    by_cases h : z.2 ≤ p
    · simp only [τ', σ', if_pos h]
      exact hT.right i z (low z hz h) hi y
    · have hb : z ∈ DB := high z hz (by push Not at h; linarith)
      obtain ⟨h0, h1, h2⟩ := hDB z hb
      have hk := kap_mem hc (f z)
      rw [σB i z hb hi, τB i z hb hi, ψeq _ _ h1 h2 hk, φeq _ _ h1 h2 hk,
        hT.right _ _ h1 hk, cancel hc h2 hk, cancel hc hi h0]

lemma box (hc : Cocycle I J U g) (x0 : M) (R : ℝ) (hR : 0 < R) :
    ∃ V : Set M, IsOpen V ∧ x0 ∈ V ∧ ∃ τ σ : ι → M × ℝ → F → F,
      Triv I J U g (V ×ˢ Set.Ioo (-R) R) τ σ := by
  let S : Set ℝ := {c | -R ≤ c ∧ c ≤ R ∧ ∃ V : Set M, IsOpen V ∧ x0 ∈ V ∧
    ∃ τ σ : ι → M × ℝ → F → F, Triv I J U g (V ×ˢ Set.Ioo (-R) c) τ σ}
  have h0 : -R ∈ S := by
    refine ⟨le_rfl, by linarith, Set.univ, isOpen_univ, trivial,
      fun _ _ y => y, fun _ _ y => y, ?_⟩
    have e : ∀ z : M × ℝ, z ∉ (Set.univ : Set M) ×ˢ Set.Ioo (-R) (-R) := by
      intro z hz
      have := hz.2
      rw [Set.Ioo_self] at this
      exact this
    exact ⟨fun i q hq => (e q.1 hq.1.1).elim, fun i q hq => (e q.1 hq.1.1).elim,
      fun i j z hz => (e z hz).elim, fun i z hz => (e z hz).elim, fun i z hz => (e z hz).elim⟩
  have hne : S.Nonempty := ⟨_, h0⟩
  have hbdd : BddAbove S := ⟨R, fun c hc => hc.2.1⟩
  set s := sSup S with hs
  have hs1 : -R ≤ s := le_csSup hbdd h0
  have hs2 : s ≤ R := csSup_le hne (fun c hc => hc.2.1)
  let i0 := kap hc (x0, s)
  obtain ⟨u, v, hu, hv, hxu, hsv, huv⟩ :=
    isOpen_prod_iff.mp (hc.op i0) x0 s (kap_mem hc (x0, s))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hv s hsv
  have hWU : u ×ˢ Set.Ioo (s - δ) (s + δ) ⊆ U i0 := by
    refine subset_trans (Set.prod_mono le_rfl ?_) huv
    rw [← Real.ball_eq_Ioo]
    exact hball
  have key : ∃ V : Set M, IsOpen V ∧ x0 ∈ V ∧ ∃ τ σ : ι → M × ℝ → F → F,
      Triv I J U g (V ×ˢ Set.Ioo (-R) (s + δ / 2)) τ σ := by
    by_cases h : s - δ < -R
    · refine ⟨u, hu, hxu, _, _, (chartTriv hc i0).mono ?_⟩
      intro z hz
      exact hWU ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    · push Not at h
      obtain ⟨c0, hc0, hlt⟩ := exists_lt_of_lt_csSup hne (show s - δ / 2 < sSup S by linarith)
      have hc0s : c0 ≤ s := le_csSup hbdd hc0
      obtain ⟨_, _, V, hV, hxV, τ, σ, hT⟩ := hc0
      set p := (s - δ / 2 + c0) / 2 with hp
      obtain ⟨τ', σ', hT'⟩ := glue hc (p := p) (η := (c0 - p) / 2) hT hV i0 hu hWU
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      refine ⟨V ∩ u, hV.inter hu, ⟨hxV, hxu⟩, τ', σ', hT'.mono ?_⟩
      exact Set.prod_mono le_rfl (Set.Ioo_subset_Ioo le_rfl (by linarith))
  obtain ⟨V, hV, hxV, τ, σ, hT⟩ := key
  have hmem : min (s + δ / 2) R ∈ S :=
    ⟨le_min (by linarith) (by linarith), min_le_right _ _, V, hV, hxV, τ, σ,
      hT.mono (Set.prod_mono le_rfl (Set.Ioo_subset_Ioo le_rfl (min_le_left _ _)))⟩
  have hle : min (s + δ / 2) R ≤ s := le_csSup hbdd hmem
  have hRs : R ≤ s := by
    rcases min_le_iff.mp hle with h | h
    · linarith
    · exact h
  exact ⟨V, hV, hxV, τ, σ,
    hT.mono (Set.prod_mono le_rfl (Set.Ioo_subset_Ioo le_rfl (by linarith)))⟩

def tm (a : M → ℝ) (z : M × ℝ) : M × ℝ := (z.1, a z.1 * z.2)

lemma tm_smooth {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (tm a) :=
  contMDiff_fst.prodMk ((ha.comp contMDiff_fst).mul contMDiff_snd)

def dom (U : ι → Set (M × ℝ)) (R : ℝ) (a b : M → ℝ) (i j : ι) : Set (M × ℝ) :=
  {z | |z.2| < R ∧ tm b z ∈ U i ∧ tm a z ∈ U j}

structure Good (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (U : ι → Set (M × ℝ)) (g : ι → ι → M × ℝ → F → F) (R : ℝ) (a b : M → ℝ)
    (P Q : ι → ι → M × ℝ → F → F) : Prop where
  sP : ∀ i j, FibreSmooth I J (dom U R a b i j) (P i j)
  sQ : ∀ i j, FibreSmooth I J (dom U R a b i j) (Q j i)
  cP : ∀ i i' j j' z, |z.2| < R → tm b z ∈ U i → tm b z ∈ U i' → tm a z ∈ U j →
    tm a z ∈ U j' → ∀ y, P i' j' z y = g i' i (tm b z) (P i j z (g j j' (tm a z) y))
  cQ : ∀ i i' j j' z, |z.2| < R → tm b z ∈ U i → tm b z ∈ U i' → tm a z ∈ U j →
    tm a z ∈ U j' → ∀ y, Q j' i' z y = g j' j (tm a z) (Q j i z (g i i' (tm b z) y))
  PQ : ∀ i j z, |z.2| < R → tm b z ∈ U i → tm a z ∈ U j → ∀ y, P i j z (Q j i z y) = y
  QP : ∀ i j z, |z.2| < R → tm b z ∈ U i → tm a z ∈ U j → ∀ y, Q j i z (P i j z y) = y

noncomputable def c1 (hc : Cocycle I J U g) (b : M → ℝ) (P P' : ι → ι → M × ℝ → F → F) :
    ι → ι → M × ℝ → F → F :=
  fun i j z y => P' i (kap hc (tm b z)) z (P (kap hc (tm b z)) j z y)

noncomputable def c2 (hc : Cocycle I J U g) (b : M → ℝ) (Q Q' : ι → ι → M × ℝ → F → F) :
    ι → ι → M × ℝ → F → F :=
  fun j i z y => Q j (kap hc (tm b z)) z (Q' (kap hc (tm b z)) i z y)

lemma Good.comp (hc : Cocycle I J U g) {R : ℝ} {a b c : M → ℝ}
    {P Q P' Q' : ι → ι → M × ℝ → F → F} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (h : Good I J U g R a b P Q) (h' : Good I J U g R b c P' Q') :
    Good I J U g R a c (c1 hc b P P') (c2 hc b Q Q') := by
  have e1 : ∀ i j k z, |z.2| < R → tm c z ∈ U i → tm a z ∈ U j → tm b z ∈ U k →
      ∀ y, c1 hc b P P' i j z y = P' i k z (P k j z y) := by
    intro i j k z ht hi hj hk y
    have hm := kap_mem hc (tm b z)
    show P' i (kap hc (tm b z)) z (P (kap hc (tm b z)) j z y) = _
    rw [h'.cP i i k (kap hc (tm b z)) z ht hi hi hk hm, hc.one i _ hi,
      h.cP (kap hc (tm b z)) k j j z ht hm hk hj hj, hc.one j _ hj]
  have e2 : ∀ i j k z, |z.2| < R → tm c z ∈ U i → tm a z ∈ U j → tm b z ∈ U k →
      ∀ y, c2 hc b Q Q' j i z y = Q j k z (Q' k i z y) := by
    intro i j k z ht hi hj hk y
    have hm := kap_mem hc (tm b z)
    show Q j (kap hc (tm b z)) z (Q' (kap hc (tm b z)) i z y) = _
    rw [h.cQ k (kap hc (tm b z)) j j z ht hk hm hj hj, hc.one j _ hj,
      h'.cQ i i (kap hc (tm b z)) k z ht hi hi hm hk, hc.one i _ hi]
  have hopen : ∀ k, IsOpen (tm b ⁻¹' U k) := fun k =>
    (hc.op k).preimage (tm_smooth hb).continuous
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply sm_local
    intro z _
    refine ⟨_, hopen (kap hc (tm b z)), kap_mem hc (tm b z), ?_⟩
    refine sm_congr (sm_comp (h'.sP i (kap hc (tm b z))) (h.sP (kap hc (tm b z)) j)
      (fun v hv => ⟨hv.1.1, hv.1.2.1, hv.2⟩) (fun v hv => ⟨hv.1.1, hv.2, hv.1.2.2⟩)) ?_
    intro v hv y
    exact e1 i j _ v hv.1.1 hv.1.2.1 hv.1.2.2 hv.2 y
  · intro i j
    apply sm_local
    intro z _
    refine ⟨_, hopen (kap hc (tm b z)), kap_mem hc (tm b z), ?_⟩
    refine sm_congr (sm_comp (h.sQ (kap hc (tm b z)) j) (h'.sQ i (kap hc (tm b z)))
      (fun v hv => ⟨hv.1.1, hv.2, hv.1.2.2⟩) (fun v hv => ⟨hv.1.1, hv.1.2.1, hv.2⟩)) ?_
    intro v hv y
    exact e2 i j _ v hv.1.1 hv.1.2.1 hv.1.2.2 hv.2 y
  · intro i i' j j' z ht hi hi' hj hj' y
    have hk := kap_mem hc (tm b z)
    rw [e1 i' j' _ z ht hi' hj' hk, e1 i j _ z ht hi hj hk,
      h'.cP i i' _ _ z ht hi hi' hk hk, hc.one _ _ hk,
      h.cP _ _ j j' z ht hk hk hj hj', hc.one _ _ hk]
  · intro i i' j j' z ht hi hi' hj hj' y
    have hk := kap_mem hc (tm b z)
    rw [e2 i' j' _ z ht hi' hj' hk, e2 i j _ z ht hi hj hk,
      h.cQ _ _ j j' z ht hk hk hj hj', hc.one _ _ hk,
      h'.cQ i i' _ _ z ht hi hi' hk hk, hc.one _ _ hk]
  · intro i j z ht hi hj y
    have hk := kap_mem hc (tm b z)
    rw [e1 i j _ z ht hi hj hk, e2 i j _ z ht hi hj hk, h.PQ _ j z ht hk hj,
      h'.PQ i _ z ht hi hk]
  · intro i j z ht hi hj y
    have hk := kap_mem hc (tm b z)
    rw [e2 i j _ z ht hi hj hk, e1 i j _ z ht hi hj hk, h'.QP i _ z ht hi hk,
      h.QP _ j z ht hk hj]

lemma Good.refl (hc : Cocycle I J U g) (R : ℝ) {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) :
    Good I J U g R a a (fun i j z => g i j (tm a z)) (fun j i z => g j i (tm a z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact sm_base (hc.sm i j) (tm a) (tm_smooth ha).contMDiffOn (fun v hv => ⟨hv.2.1, hv.2.2⟩)
  · intro i j
    exact sm_base (hc.sm j i) (tm a) (tm_smooth ha).contMDiffOn (fun v hv => ⟨hv.2.2, hv.2.1⟩)
  · intro i i' j j' z _ hi hi' hj hj' y
    rw [hc.mul i j j' _ hi hj hj', hc.mul i' i j' _ hi' hi hj']
  · intro i i' j j' z _ hi hi' hj hj' y
    rw [hc.mul j i i' _ hj hi hi', hc.mul j' j i' _ hj' hj hi']
  · intro i j z _ hi hj y
    exact cancel hc hi hj y
  · intro i j z _ hi hj y
    exact cancel hc hj hi y

noncomputable def stP (g : ι → ι → M × ℝ → F → F) (μ a : M → ℝ) (τ σ : ι → M × ℝ → F → F) :
    ι → ι → M × ℝ → F → F := by
  classical
  exact fun i j z y => if z.1 ∈ tsupport μ then τ i (tm (fun x => a x + μ x) z) (σ j (tm a z) y)
    else g i j (tm a z) y

noncomputable def stQ (g : ι → ι → M × ℝ → F → F) (μ a : M → ℝ) (τ σ : ι → M × ℝ → F → F) :
    ι → ι → M × ℝ → F → F := by
  classical
  exact fun j i z y => if z.1 ∈ tsupport μ then τ j (tm a z) (σ i (tm (fun x => a x + μ x) z) y)
    else g j i (tm a z) y

lemma tm_off {μ a : M → ℝ} {z : M × ℝ} (h : μ z.1 = 0) : tm (fun x => a x + μ x) z = tm a z := by
  simp [tm, h]

lemma tm_mem {V : Set M} {R : ℝ} {a : M → ℝ} {z : M × ℝ} (hz : z.1 ∈ V) (ht : |z.2| < R)
    (h0 : 0 ≤ a z.1) (h1 : a z.1 ≤ 1) : tm a z ∈ V ×ˢ Set.Ioo (-R) R := by
  refine ⟨hz, abs_lt.mp ?_⟩
  show |a z.1 * z.2| < R
  rw [abs_mul, abs_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) h1) ht

lemma Good.step (hc : Cocycle I J U g) {R : ℝ} {V : Set M} (hV : IsOpen V)
    {τ σ : ι → M × ℝ → F → F} (hT : Triv I J U g (V ×ˢ Set.Ioo (-R) R) τ σ)
    {a μ : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hμ : ContMDiff I 𝓘(ℝ, ℝ) ∞ μ)
    (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) (hb0 : ∀ x, 0 ≤ a x + μ x)
    (hb1 : ∀ x, a x + μ x ≤ 1) (hsupp : tsupport μ ⊆ V) :
    Good I J U g R a (fun x => a x + μ x) (stP g μ a τ σ) (stQ g μ a τ σ) := by
  set b : M → ℝ := fun x => a x + μ x with hbdef
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b := ha.add hμ
  have ma : ∀ z : M × ℝ, z.1 ∈ V → |z.2| < R → tm a z ∈ V ×ˢ Set.Ioo (-R) R :=
    fun z hz ht => tm_mem hz ht (ha0 _) (ha1 _)
  have mb : ∀ z : M × ℝ, z.1 ∈ V → |z.2| < R → tm b z ∈ V ×ˢ Set.Ioo (-R) R :=
    fun z hz ht => tm_mem hz ht (hb0 _) (hb1 _)
  have off : ∀ z : M × ℝ, z.1 ∉ tsupport μ → tm b z = tm a z :=
    fun z hz => tm_off (image_eq_zero_of_notMem_tsupport hz)
  have Pin : ∀ i j z, z.1 ∈ tsupport μ → ∀ y,
      stP g μ a τ σ i j z y = τ i (tm b z) (σ j (tm a z) y) := by
    intro i j z h y
    simp only [stP, if_pos h, hbdef]
  have Qin : ∀ i j z, z.1 ∈ tsupport μ → ∀ y,
      stQ g μ a τ σ j i z y = τ j (tm a z) (σ i (tm b z) y) := by
    intro i j z h y
    simp only [stQ, if_pos h, hbdef]
  have Pout : ∀ i j z, z.1 ∉ tsupport μ → ∀ y, stP g μ a τ σ i j z y = g i j (tm a z) y := by
    intro i j z h y
    simp only [stP, if_neg h]
  have Qout : ∀ i j z, z.1 ∉ tsupport μ → ∀ y, stQ g μ a τ σ j i z y = g j i (tm a z) y := by
    intro i j z h y
    simp only [stQ, if_neg h]
  have PV : ∀ i j z, z.1 ∈ V → |z.2| < R → tm b z ∈ U i → tm a z ∈ U j → ∀ y,
      stP g μ a τ σ i j z y = τ i (tm b z) (σ j (tm a z) y) := by
    intro i j z hz ht hi hj y
    by_cases h : z.1 ∈ tsupport μ
    · exact Pin i j z h y
    · rw [Pout i j z h, off z h]
      rw [off z h] at hi
      rw [hT.coinv (ma z hz ht) hj hi, hT.right i _ (ma z hz ht) hi]
  have QV : ∀ i j z, z.1 ∈ V → |z.2| < R → tm b z ∈ U i → tm a z ∈ U j → ∀ y,
      stQ g μ a τ σ j i z y = τ j (tm a z) (σ i (tm b z) y) := by
    intro i j z hz ht hi hj y
    by_cases h : z.1 ∈ tsupport μ
    · exact Qin i j z h y
    · rw [Qout i j z h, off z h]
      rw [off z h] at hi
      rw [hT.coinv (ma z hz ht) hi hj, hT.right j _ (ma z hz ht) hj]
  have copen : IsOpen {z : M × ℝ | z.1 ∈ (tsupport μ)ᶜ} :=
    (isClosed_tsupport μ).isOpen_compl.preimage continuous_fst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply sm_local
    intro z _
    by_cases h : z.1 ∈ V
    · refine ⟨_, hV.preimage continuous_fst, h, ?_⟩
      refine sm_congr (sm_comp
        (sm_base (hT.st i) (tm b) (Q := dom U R a b i j ∩ Prod.fst ⁻¹' V)
          (tm_smooth hb).contMDiffOn (fun v hv => ⟨mb v hv.2 hv.1.1, hv.1.2.1⟩))
        (sm_base (hT.ss j) (tm a) (Q := dom U R a b i j ∩ Prod.fst ⁻¹' V)
          (tm_smooth ha).contMDiffOn (fun v hv => ⟨ma v hv.2 hv.1.1, hv.1.2.2⟩))
        subset_rfl subset_rfl) ?_
      intro v hv y
      exact PV i j v hv.2 hv.1.1 hv.1.2.1 hv.1.2.2 y
    · refine ⟨_, copen, fun h' => h (hsupp h'), ?_⟩
      refine sm_congr (sm_base (hc.sm i j) (tm a) (tm_smooth ha).contMDiffOn ?_) ?_
      · intro v hv
        have := hv.1.2.1
        rw [off v hv.2] at this
        exact ⟨this, hv.1.2.2⟩
      · intro v hv y
        exact Pout i j v hv.2 y
  · intro i j
    apply sm_local
    intro z _
    by_cases h : z.1 ∈ V
    · refine ⟨_, hV.preimage continuous_fst, h, ?_⟩
      refine sm_congr (sm_comp
        (sm_base (hT.st j) (tm a) (Q := dom U R a b i j ∩ Prod.fst ⁻¹' V)
          (tm_smooth ha).contMDiffOn (fun v hv => ⟨ma v hv.2 hv.1.1, hv.1.2.2⟩))
        (sm_base (hT.ss i) (tm b) (Q := dom U R a b i j ∩ Prod.fst ⁻¹' V)
          (tm_smooth hb).contMDiffOn (fun v hv => ⟨mb v hv.2 hv.1.1, hv.1.2.1⟩))
        subset_rfl subset_rfl) ?_
      intro v hv y
      exact QV i j v hv.2 hv.1.1 hv.1.2.1 hv.1.2.2 y
    · refine ⟨_, copen, fun h' => h (hsupp h'), ?_⟩
      refine sm_congr (sm_base (hc.sm j i) (tm a) (tm_smooth ha).contMDiffOn ?_) ?_
      · intro v hv
        have := hv.1.2.1
        rw [off v hv.2] at this
        exact ⟨hv.1.2.2, this⟩
      · intro v hv y
        exact Qout i j v hv.2 y
  · intro i i' j j' z ht hi hi' hj hj' y
    by_cases h : z.1 ∈ tsupport μ
    · have hz := hsupp h
      rw [Pin i' j' z h, Pin i j z h, hT.co i' i _ (mb z hz ht) hi' hi,
        hT.coinv (ma z hz ht) hj' hj]
    · rw [Pout i' j' z h, Pout i j z h, off z h]
      rw [off z h] at hi hi'
      rw [hc.mul i j j' _ hi hj hj', hc.mul i' i j' _ hi' hi hj']
  · intro i i' j j' z ht hi hi' hj hj' y
    by_cases h : z.1 ∈ tsupport μ
    · have hz := hsupp h
      rw [Qin i' j' z h, Qin i j z h, hT.co j' j _ (ma z hz ht) hj' hj,
        hT.coinv (mb z hz ht) hi' hi]
    · rw [Qout i' j' z h, Qout i j z h, off z h]
      rw [off z h] at hi hi'
      rw [hc.mul j i i' _ hj hi hi', hc.mul j' j i' _ hj' hj hi']
  · intro i j z ht hi hj y
    by_cases h : z.1 ∈ tsupport μ
    · have hz := hsupp h
      rw [Pin i j z h, Qin i j z h, hT.left j _ (ma z hz ht) hj,
        hT.right i _ (mb z hz ht) hi]
    · rw [Pout i j z h, Qout i j z h]
      rw [off z h] at hi
      exact cancel hc hi hj y
  · intro i j z ht hi hj y
    by_cases h : z.1 ∈ tsupport μ
    · have hz := hsupp h
      rw [Qin i j z h, Pin i j z h, hT.left i _ (mb z hz ht) hi,
        hT.right j _ (ma z hz ht) hj]
    · rw [Qout i j z h, Pout i j z h]
      rw [off z h] at hi
      exact cancel hc hj hi y

def tot (lam : M → M → ℝ) : List M → M → ℝ
  | [], _ => 0
  | k :: L, x => tot lam L x + lam k x

noncomputable def chain (hc : Cocycle I J U g) (lam : M → M → ℝ)
    (τ σ : M → ι → M × ℝ → F → F) :
    List M → (ι → ι → M × ℝ → F → F) × (ι → ι → M × ℝ → F → F)
  | [] => (fun i j z => g i j (tm (fun _ => 0) z), fun j i z => g j i (tm (fun _ => 0) z))
  | k :: L => (c1 hc (tot lam L) (chain hc lam τ σ L).1 (stP g (lam k) (tot lam L) (τ k) (σ k)),
      c2 hc (tot lam L) (chain hc lam τ σ L).2 (stQ g (lam k) (tot lam L) (τ k) (σ k)))

end Work426017

open Work426017

theorem OMA.solution : type_of% @OMA.S_mo_426017.main := by
  intro E H E' H' _ _ _ _ _ _ _ I M _ _ _ _ _ J F _ _ ι U g hop hcov hsm hone hmul R hR
  have hc : Cocycle I J U g := ⟨hop, hcov, hsm, hone, hmul⟩
  choose V hVo hxV τ σ hT using fun x0 : M => box hc x0 R hR
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ V hVo
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  let lam : M → M → ℝ := fun k x => f k x
  have lsm : ∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (lam k) := fun k => (f k).contMDiff
  have lnn : ∀ k x, 0 ≤ lam k x := fun k x => f.nonneg k x
  have lsupp : ∀ k, tsupport (lam k) ⊆ V k := fun k => hf k
  have pf : ∀ x, (Function.support (fun k => lam k x)).Finite := fun x =>
    f.locallyFinite.point_finite x
  have one : ∀ (x : M) (T : Finset M), (∀ k, lam k x ≠ 0 → k ∈ T) → ∑ k ∈ T, lam k x = 1 := by
    intro x T h
    rw [← finsum_eq_sum_of_support_subset (fun k => lam k x) (s := T) (fun k hk => h k hk)]
    exact f.sum_eq_one (Set.mem_univ x)
  have le1 : ∀ (x : M) (T : Finset M), ∑ k ∈ T, lam k x ≤ 1 := by
    classical
    intro x T
    have h1 := one x (T ∪ (pf x).toFinset) (fun k hk =>
      Finset.mem_union_right _ ((pf x).mem_toFinset.2 hk))
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun k _ _ => lnn k x)
  letI : LinearOrder M := IsWellOrder.linearOrder WellOrderingRel
  have tsum : ∀ (L : List M), L.Nodup → ∀ x, tot lam L x = ∑ k ∈ L.toFinset, lam k x := by
    intro L
    induction L with
    | nil => intro _ x; simp [tot]
    | cons k L ih =>
      intro hn x
      rw [List.nodup_cons] at hn
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hn.1), tot, ih hn.2, add_comm]
  have tsm : ∀ L, ContMDiff I 𝓘(ℝ, ℝ) ∞ (tot lam L) := by
    intro L
    induction L with
    | nil => exact contMDiff_const
    | cons k L ih => exact ih.add (lsm k)
  have tb : ∀ (L : List M), L.Nodup → ∀ x, 0 ≤ tot lam L x ∧ tot lam L x ≤ 1 := by
    intro L hn x
    rw [tsum L hn]
    exact ⟨Finset.sum_nonneg (fun k _ => lnn k x), le1 x _⟩
  have good : ∀ (L : List M), L.Nodup → Good I J U g R (fun _ => 0) (tot lam L)
      (chain hc lam τ σ L).1 (chain hc lam τ σ L).2 := by
    intro L
    induction L with
    | nil => intro _; exact Good.refl hc R contMDiff_const
    | cons k L ih =>
      intro hn
      have hn' := List.nodup_cons.mp hn
      exact Good.comp hc (tsm L) (ih hn'.2)
        (Good.step hc (hVo k) (hT k) (tsm L) (lsm k) (fun x => (tb L hn'.2 x).1)
          (fun x => (tb L hn'.2 x).2) (fun x => (tb _ hn x).1) (fun x => (tb _ hn x).2)
          (lsupp k))
  have stepzero : ∀ (k : M) (a : M → ℝ) (i j : ι) (z : M × ℝ), |z.2| < R →
      0 ≤ a z.1 → a z.1 ≤ 1 → lam k z.1 = 0 → tm a z ∈ U i → tm a z ∈ U j → ∀ y,
      stP g (lam k) a (τ k) (σ k) i j z y = g i j (tm a z) y ∧
      stQ g (lam k) a (τ k) (σ k) i j z y = g i j (tm a z) y := by
    intro k a i j z ht h0 h1 hk hi hj y
    by_cases h : z.1 ∈ tsupport (lam k)
    · have m := tm_mem (V := V k) (R := R) (a := a) (lsupp k h) ht h0 h1
      simp only [stP, stQ, if_pos h, tm_off (a := a) hk]
      constructor
      · rw [(hT k).coinv m hj hi, (hT k).right i _ m hi]
      · rw [(hT k).coinv m hj hi, (hT k).right i _ m hi]
    · simp only [stP, stQ, if_neg h, and_self]
  have filt : ∀ (L : List M), L.Nodup → ∀ z : M × ℝ, |z.2| < R →
      tot lam (L.filter (fun k => decide (lam k z.1 ≠ 0))) z.1 = tot lam L z.1 ∧
      ∀ i j, tm (tot lam L) z ∈ U i → tm (fun _ => 0) z ∈ U j → ∀ y,
        (chain hc lam τ σ L).1 i j z y =
          (chain hc lam τ σ (L.filter (fun k => decide (lam k z.1 ≠ 0)))).1 i j z y ∧
        (chain hc lam τ σ L).2 j i z y =
          (chain hc lam τ σ (L.filter (fun k => decide (lam k z.1 ≠ 0)))).2 j i z y := by
    intro L
    induction L with
    | nil => intro _ z _; exact ⟨rfl, fun i j _ _ y => ⟨rfl, rfl⟩⟩
    | cons k L ih =>
      intro hn z ht
      have hn' := List.nodup_cons.mp hn
      obtain ⟨ihs, ihc⟩ := ih hn'.2 z ht
      by_cases hk : lam k z.1 = 0
      · have ef : (k :: L).filter (fun k => decide (lam k z.1 ≠ 0))
            = L.filter (fun k => decide (lam k z.1 ≠ 0)) := by
          rw [List.filter_cons_of_neg (by simpa using hk)]
        have et : tot lam (k :: L) z.1 = tot lam L z.1 := by
          simp only [tot, hk, add_zero]
        rw [ef]
        refine ⟨by rw [et]; exact ihs, ?_⟩
        intro i j hi hj y
        have hi' : tm (tot lam L) z ∈ U i := by
          have e : tm (tot lam (k :: L)) z = tm (tot lam L) z := by
            simp only [tm, et]
          rwa [e] at hi
        have hm := kap_mem hc (tm (tot lam L) z)
        have G := good L hn'.2
        have h1 := (ihc i j hi' hj y).1
        have h2 := (ihc i j hi' hj y).2
        rw [← h1, ← h2]
        constructor
        · show stP g (lam k) (tot lam L) (τ k) (σ k) i (kap hc (tm (tot lam L) z)) z
              ((chain hc lam τ σ L).1 (kap hc (tm (tot lam L) z)) j z y) = _
          rw [(stepzero k _ _ _ z ht (tb L hn'.2 _).1 (tb L hn'.2 _).2 hk hi' hm _).1,
            G.cP (kap hc (tm (tot lam L) z)) i j j z ht hm hi' hj hj, hc.one j _ hj]
        · show (chain hc lam τ σ L).2 j (kap hc (tm (tot lam L) z)) z
              (stQ g (lam k) (tot lam L) (τ k) (σ k) (kap hc (tm (tot lam L) z)) i z y) = _
          rw [(stepzero k _ _ _ z ht (tb L hn'.2 _).1 (tb L hn'.2 _).2 hk hm hi' _).2,
            G.cQ (kap hc (tm (tot lam L) z)) i j j z ht hm hi' hj hj, hc.one j _ hj]
      · have ef : (k :: L).filter (fun k => decide (lam k z.1 ≠ 0))
            = k :: L.filter (fun k => decide (lam k z.1 ≠ 0)) := by
          rw [List.filter_cons_of_pos (by simpa using hk)]
        rw [ef]
        refine ⟨by simp only [tot, ihs], ?_⟩
        intro i j _ hj y
        have em : tm (tot lam (L.filter (fun k => decide (lam k z.1 ≠ 0)))) z
            = tm (tot lam L) z := by simp only [tm, ihs]
        have hm := kap_mem hc (tm (tot lam L) z)
        constructor
        · show stP g (lam k) (tot lam L) (τ k) (σ k) i (kap hc (tm (tot lam L) z)) z
              ((chain hc lam τ σ L).1 (kap hc (tm (tot lam L) z)) j z y) = _
          rw [(ihc (kap hc (tm (tot lam L) z)) j hm hj y).1]
          simp only [chain, c1, em]
          simp only [stP, tm, ihs]
        · show (chain hc lam τ σ L).2 j (kap hc (tm (tot lam L) z)) z
              (stQ g (lam k) (tot lam L) (τ k) (σ k) (kap hc (tm (tot lam L) z)) i z y) = _
          rw [(ihc (kap hc (tm (tot lam L) z)) j hm hj _).2]
          simp only [chain, c2, em]
          simp only [stQ, tm, ihs]
  have zero : ∀ (L : List M), L.Nodup → ∀ z : M × ℝ, |z.2| < R → z.2 = 0 → ∀ i j,
      z ∈ U i → z ∈ U j → ∀ y, (chain hc lam τ σ L).1 i j z y = g i j z y := by
    intro L
    have e : ∀ (a : M → ℝ) (z : M × ℝ), z.2 = 0 → tm a z = z := by
      intro a z h
      exact Prod.ext rfl (by simp [tm, h])
    induction L with
    | nil =>
      intro _ z _ h0 i j _ _ y
      show g i j (tm (fun _ => 0) z) y = _
      rw [e _ z h0]
    | cons k L ih =>
      intro hn z ht h0 i j hi hj y
      have hn' := List.nodup_cons.mp hn
      have hm := kap_mem hc (tm (tot lam L) z)
      have hm' : z ∈ U (kap hc (tm (tot lam L) z)) := by
        have := hm
        rwa [e _ z h0] at this ⊢
      show stP g (lam k) (tot lam L) (τ k) (σ k) i (kap hc (tm (tot lam L) z)) z
          ((chain hc lam τ σ L).1 (kap hc (tm (tot lam L) z)) j z y) = _
      rw [ih hn'.2 z ht h0 _ j hm' hj]
      generalize kap hc (tm (tot lam L) z) = m0 at hm' ⊢
      by_cases h : z.1 ∈ tsupport (lam k)
      · have m := tm_mem (V := V k) (R := R) (a := tot lam L) (lsupp k h) ht
          (tb L hn'.2 _).1 (tb L hn'.2 _).2
        rw [e _ z h0] at m
        simp only [stP, if_pos h, e _ z h0]
        rw [(hT k).coinv m hm' hi, (hT k).right i _ m hi, hc.mul i _ j z hi hm' hj]
      · simp only [stP, if_neg h, e _ z h0]
        rw [hc.mul i _ j z hi hm' hj]
  let Fs : M → Finset M := fun x => (pf x).toFinset
  let L : M → List M := fun x => (Fs x).sort (· ≤ ·)
  let h : ι → ι → M × ℝ → F → F := fun i j z y => (chain hc lam τ σ (L z.1)).1 i j z y
  let k : ι → ι → M × ℝ → F → F := fun j i z y => (chain hc lam τ σ (L z.1)).2 j i z y
  have loc : ∀ x0 : M, ∃ O : Set M, IsOpen O ∧ x0 ∈ O ∧ ∃ T : Finset M,
      ∀ x ∈ O, ∀ m, lam m x ≠ 0 → m ∈ T := by
    intro x0
    obtain ⟨t, ht, hfin⟩ := f.locallyFinite x0
    obtain ⟨O, hOt, hO, hx0⟩ := mem_nhds_iff.mp ht
    refine ⟨O, hO, hx0, hfin.toFinset, ?_⟩
    intro x hx m hm
    exact hfin.mem_toFinset.2 ⟨x, hm, hOt hx⟩
  have tot1 : ∀ (x : M) (T : Finset M), (∀ m, lam m x ≠ 0 → m ∈ T) →
      tot lam (T.sort (· ≤ ·)) x = 1 := by
    intro x T hT'
    rw [tsum _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact one x T hT'
  have memF : ∀ x m, lam m x ≠ 0 → m ∈ Fs x := fun x m hm => (pf x).mem_toFinset.2 hm
  have eq : ∀ (T : Finset M) (z : M × ℝ), |z.2| < R → (∀ m, lam m z.1 ≠ 0 → m ∈ T) →
      ∀ i j, z ∈ U i → (z.1, (0 : ℝ)) ∈ U j → ∀ y,
      h i j z y = (chain hc lam τ σ (T.sort (· ≤ ·))).1 i j z y ∧
      k j i z y = (chain hc lam τ σ (T.sort (· ≤ ·))).2 j i z y := by
    intro T z ht hT' i j hi hj y
    have ef : (T.sort (· ≤ ·)).filter (fun m => decide (lam m z.1 ≠ 0)) = L z.1 := by
      have hnd : ((T.sort (· ≤ ·)).filter (fun m => decide (lam m z.1 ≠ 0))).Nodup :=
        (Finset.sort_nodup _ _).filter _
      have hpw : ((T.sort (· ≤ ·)).filter (fun m => decide (lam m z.1 ≠ 0))).Pairwise (· ≤ ·) :=
        List.Pairwise.filter _ (Finset.pairwise_sort _ _)
      have hfs : ((T.sort (· ≤ ·)).filter (fun m => decide (lam m z.1 ≠ 0))).toFinset
          = Fs z.1 := by
        ext m
        rw [List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
        constructor
        · intro hm; exact memF _ _ hm.2
        · intro hm
          have := (pf z.1).mem_toFinset.1 hm
          exact ⟨hT' m this, this⟩
      show _ = (Fs z.1).sort (· ≤ ·)
      rw [← hfs]
      exact ((List.toFinset_sort (· ≤ ·) hnd).2 hpw).symm
    have htot : tm (tot lam (T.sort (· ≤ ·))) z = z :=
      Prod.ext rfl (by simp [tm, tot1 z.1 T hT'])
    have h0 : tm (fun _ => (0 : ℝ)) z = (z.1, 0) := by simp [tm]
    have := (filt _ (Finset.sort_nodup T _) z ht).2 i j (by rwa [htot]) (by rwa [h0]) y
    rw [ef] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have smo : ∀ (i j : ι) (A : M × ℝ → F → F),
      (∀ T : Finset M, FibreSmooth I J (dom U R (fun _ => 0) (tot lam (T.sort (· ≤ ·))) i j)
        ((fun T : Finset M => A) T) → True) →
      (∀ T : Finset M, ∃ B : M × ℝ → F → F,
        FibreSmooth I J (dom U R (fun _ => 0) (tot lam (T.sort (· ≤ ·))) i j) B ∧
        ∀ z : M × ℝ, |z.2| < R → (∀ m, lam m z.1 ≠ 0 → m ∈ T) → z ∈ U i →
          (z.1, (0 : ℝ)) ∈ U j → ∀ y, A z y = B z y) →
      FibreSmooth I J {z | |z.2| < R ∧ z ∈ U i ∧ (z.1, (0 : ℝ)) ∈ U j} A := by
    intro i j A _ hA
    apply sm_local
    intro z _
    obtain ⟨O, hO, hzO, T, hOT⟩ := loc z.1
    obtain ⟨B, hB, hAB⟩ := hA T
    refine ⟨_, hO.preimage continuous_fst, hzO, ?_⟩
    refine sm_congr (hB.mono (Set.prod_mono ?_ le_rfl)) ?_
    · intro v hv
      have htot : tm (tot lam (T.sort (· ≤ ·))) v = v :=
        Prod.ext rfl (by simp [tm, tot1 v.1 T (hOT _ hv.2)])
      have h0 : tm (fun _ => (0 : ℝ)) v = (v.1, 0) := by simp [tm]
      exact ⟨hv.1.1, by rw [htot]; exact hv.1.2.1, by rw [h0]; exact hv.1.2.2⟩
    · intro v hv y
      exact hAB v hv.1.1 (hOT _ hv.2) hv.1.2.1 hv.1.2.2 y
  have at1 : ∀ z : M × ℝ, tm (tot lam (L z.1)) z = z := fun z =>
    Prod.ext rfl (by simp [tm, L, tot1 z.1 (Fs z.1) (memF z.1)])
  have at0 : ∀ z : M × ℝ, tm (fun _ => (0 : ℝ)) z = (z.1, 0) := fun z => by simp [tm]
  refine ⟨h, k, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine smo i j (h i j) (fun _ _ => trivial) (fun T => ?_)
    exact ⟨_, (good _ (Finset.sort_nodup T _)).sP i j,
      fun z ht hT' hi hj y => (eq T z ht hT' i j hi hj y).1⟩
  · intro i j
    refine smo i j (k j i) (fun _ _ => trivial) (fun T => ?_)
    exact ⟨_, (good _ (Finset.sort_nodup T _)).sQ i j,
      fun z ht hT' hi hj y => (eq T z ht hT' i j hi hj y).2⟩
  · intro i j z ht hi hj y
    have G := good (L z.1) (Finset.sort_nodup _ _)
    have a1 : tm (tot lam (L z.1)) z ∈ U i := by rwa [at1]
    have a0 : tm (fun _ => (0 : ℝ)) z ∈ U j := by rwa [at0]
    exact ⟨G.PQ i j z ht a1 a0 y, G.QP i j z ht a1 a0 y⟩
  · intro i i' j j' z ht hi hi' hj hj' y
    have G := good (L z.1) (Finset.sort_nodup _ _)
    have := G.cP i i' j j' z ht (by rwa [at1]) (by rwa [at1]) (by rwa [at0]) (by rwa [at0]) y
    rwa [at1, at0] at this
  · intro i j z ht h0 hi _ y
    have e : (z.1, (0 : ℝ)) = z := Prod.ext rfl h0.symm
    rename_i hj
    rw [e] at hj
    exact zero (L z.1) (Finset.sort_nodup _ _) z ht h0 i j hi hj y
