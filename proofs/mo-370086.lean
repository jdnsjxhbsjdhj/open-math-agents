import OMAStatements.S_mo_370086
import Mathlib

open Set OMA.S_mo_370086

namespace OMA

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def Separated {V : Type*} [NormedAddCommGroup V] (L : AddSubgroup V) : Prop :=
  ∀ x ∈ L, x ≠ 0 → 2 ≤ ‖x‖

private def grid (d : ℕ) : AddSubgroup (E d) where
  carrier := {x | ∀ i, ∃ n : ℤ, x.ofLp i = (n : ℝ) * 2}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by change x.ofLp i + y.ofLp i = _; rw [hm, hn, Int.cast_add, add_mul]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by change -x.ofLp i = _; rw [hm, Int.cast_neg, neg_mul]⟩

private lemma grid_separated (d : ℕ) : Separated (grid d) := by
  intro x hx hx0
  obtain ⟨i, hi⟩ : ∃ i, x.ofLp i ≠ 0 := by
    by_contra! h
    apply hx0
    exact WithLp.ofLp_injective 2 (funext h)
  obtain ⟨m, hm⟩ := hx i
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [hm] at hi
  have habs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have hb : 2 ≤ ‖x.ofLp i‖ := by
    rw [Real.norm_eq_abs, hm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  exact hb.trans (PiLp.norm_apply_le x i)

private lemma grid_cover (d : ℕ) (x : E d) :
    ∃ a ∈ grid d, dist x a ≤ Real.sqrt (4 * d) := by
  let a : E d := WithLp.toLp 2 (fun i => (⌊x.ofLp i / 2⌋ : ℤ) * (2 : ℝ))
  refine ⟨a, fun i => ⟨⌊x.ofLp i / 2⌋, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin d, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h₀ := Int.sub_floor_div_mul_nonneg (x.ofLp i) (by norm_num : (0 : ℝ) < 2)
      have h₂ := Int.sub_floor_div_mul_lt (x.ofLp i) (by norm_num : (0 : ℝ) < 2)
      change ‖x.ofLp i - (⌊x.ofLp i / 2⌋ : ℤ) * (2 : ℝ)‖ ^ 2 ≤ 4
      rw [Real.norm_eq_abs, abs_of_nonneg h₀]
      nlinarith
    _ = _ := by simp [mul_comm]

private lemma exists_max_separated {V : Type*} [NormedAddCommGroup V]
    (G : AddSubgroup V) (hG : Separated G) :
    ∃ L, G ≤ L ∧ Maximal Separated L := by
  apply zorn_le_nonempty₀ {L | Separated L} _ G hG
  intro c hc hchain L hL
  let : Nonempty c := ⟨⟨L, hL⟩⟩
  have hdir : Directed (· ≤ ·) (fun K : c => (K : AddSubgroup V)) := by
    intro K M
    obtain ⟨N, hN, hKN, hMN⟩ := hchain.directedOn K.1 K.2 M.1 M.2
    exact ⟨⟨N, hN⟩, hKN, hMN⟩
  refine ⟨⨆ K : c, (K : AddSubgroup V), ?_, fun K hK => le_iSup (fun K : c => K.1) ⟨K, hK⟩⟩
  intro x hx hx0
  obtain ⟨K, hK⟩ := AddSubgroup.mem_iSup_of_directed hdir |>.mp hx
  exact hc K.2 x hK hx0

private lemma separated_pairwise {V : Type*} [NormedAddCommGroup V]
    {L : AddSubgroup V} (hL : Separated L) :
    (L : Set V).Pairwise (fun a b => 2 ≤ dist a b) := by
  intro a ha b hb hab
  rw [dist_eq_norm]
  exact hL _ (L.sub_mem ha hb) (sub_ne_zero.mpr hab)

-- A third of a lattice vector can be adjoined if both new cosets stay at distance at least two.
private lemma third_close {d : ℕ} {L : AddSubgroup (E d)}
    (hL : Maximal Separated L) {y : E d} (hy : (3 : ℤ) • y ∈ L) :
    ∃ a ∈ L, dist y a ≤ 2 := by
  by_contra! h
  let K := L ⊔ AddSubgroup.zmultiples y
  have hK : Separated K := by
    intro x hx hx0
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    have hn : ∃ k : ℤ, n = k * 3 ∨ n = k * 3 + 1 ∨ n = k * 3 - 1 := by
      rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h₀ | h₁ | h₂
      · exact ⟨n / 3, Or.inl (by omega)⟩
      · exact ⟨n / 3, Or.inr (Or.inl (by omega))⟩
      · exact ⟨n / 3 + 1, Or.inr (Or.inr (by omega))⟩
    obtain ⟨k, hk | hk | hk⟩ := hn
    · exact hL.prop _ (L.add_mem ha (by rw [hk, mul_smul]; exact L.zsmul_mem hy k)) hx0
    · have hnear := h (-(a + k • ((3 : ℤ) • y))) (L.neg_mem (L.add_mem ha (L.zsmul_mem hy k)))
      rw [dist_eq_norm, sub_neg_eq_add, add_comm y] at hnear
      rw [hk, add_zsmul, mul_smul, one_zsmul, ← add_assoc]
      exact hnear.le
    · have hnear := h (a + k • ((3 : ℤ) • y)) (L.add_mem ha (L.zsmul_mem hy k))
      rw [dist_comm, dist_eq_norm] at hnear
      rw [hk, sub_zsmul, mul_smul, one_zsmul]
      simpa only [sub_eq_add_neg, add_assoc] using hnear.le
  have hKL : K ≤ L := hL.le_of_ge hK le_sup_left
  have hyL : y ∈ L := hKL (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩))
  have hyy := h y hyL
  rw [dist_self] at hyy
  norm_num at hyy

-- Approximating three times a point gives a new uniform covering bound of R / 3 + 2.
private lemma lattice_cover {d : ℕ} {L : AddSubgroup (E d)}
    (hgrid : grid d ≤ L) (hL : Maximal Separated L) :
    ∀ x : E d, ∃ a ∈ L, dist x a ≤ 3 := by
  have hclosed := Metric.isClosed_of_pairwise_le_dist (by norm_num) (separated_pairwise hL.prop)
  let f : E d → ℝ := fun x => Metric.infDist x (L : Set (E d))
  let R := sSup (range f)
  have hbounded : BddAbove (range f) := by
    refine ⟨Real.sqrt (4 * d), ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, hxa⟩ := grid_cover d x
    exact (Metric.infDist_le_dist_of_mem (hgrid ha)).trans hxa
  have hf (x : E d) : f x ≤ R := le_csSup hbounded (mem_range_self x)
  have hnearest (x : E d) : ∃ a ∈ L, f x = dist x a :=
    hclosed.exists_infDist_eq_dist ⟨0, L.zero_mem⟩ x
  have hR : R ≤ R / 3 + 2 := by
    apply csSup_le (range_nonempty f)
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, hxa⟩ := hnearest ((3 : ℝ) • x)
    let y := (1 / 3 : ℝ) • a
    have hy : (3 : ℤ) • y ∈ L := by
      rw [← Int.cast_smul_eq_zsmul ℝ, show ((3 : ℤ) : ℝ) = 3 by norm_num, smul_smul]
      simpa using ha
    obtain ⟨b, hb, hyb⟩ := third_close hL hy
    have hd : dist x y = dist ((3 : ℝ) • x) a / 3 := by
      have he : x - y = (1 / 3 : ℝ) • ((3 : ℝ) • x - a) := by
        dsimp [y]
        rw [smul_sub, smul_smul]
        norm_num
      rw [dist_eq_norm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs]
      norm_num
      ring
    calc
      f x ≤ dist x b := Metric.infDist_le_dist_of_mem hb
      _ ≤ dist x y + dist y b := dist_triangle _ _ _
      _ ≤ R / 3 + 2 := by rw [hd, ← hxa]; linarith [hf ((3 : ℝ) • x)]
  intro x
  obtain ⟨a, ha, hxa⟩ := hnearest x
  exact ⟨a, ha, by linarith [hf x]⟩

private def voronoi {d : ℕ} (L : AddSubgroup (E d)) : Set (E d) :=
  {x | ∀ a ∈ L, ‖x‖ ≤ ‖x - a‖}

private lemma halfspace_iff {d : ℕ} (a x : E d) :
    inner ℝ a x ≤ ‖a‖ ^ 2 / 2 ↔ ‖x‖ ≤ ‖x - a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, real_inner_comm x a]
  constructor <;> intro h <;> linarith

private lemma voronoi_bounds {d : ℕ} {L : AddSubgroup (E d)} (hL : Separated L)
    (hcover : ∀ x : E d, ∃ a ∈ L, dist x a ≤ 3) :
    Metric.closedBall 0 1 ⊆ voronoi L ∧ voronoi L ⊆ Metric.closedBall 0 3 := by
  constructor
  · intro x hx a ha
    by_cases h : a = 0
    · simp [h]
    have hn : ‖x‖ ≤ 1 := by simpa using hx
    have htriangle := norm_add_le (a - x) x
    rw [sub_add_cancel, norm_sub_rev] at htriangle
    linarith [hL a ha h]
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := hcover x
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hx a ha).trans (dist_eq_norm x a ▸ hxa)

private lemma lattice_finite {d : ℕ} {L : AddSubgroup (E d)} (hL : Separated L)
    (r : ℝ) : (Metric.closedBall (0 : E d) r ∩ (L : Set (E d))).Finite := by
  have hp := separated_pairwise hL
  have hd : IsDiscrete (L : Set (E d)) := by
    apply isDiscrete_iff_discreteTopology.mpr
    apply DiscreteTopology.of_forall_le_dist (by norm_num : (0 : ℝ) < 2)
    intro a b hab
    exact hp a.2 b.2 (fun h => hab (Subtype.ext h))
  exact Metric.finite_isBounded_inter_isClosed hd Metric.isBounded_closedBall
    (Metric.isClosed_of_pairwise_le_dist (by norm_num) hp)

-- The sites within distance eight suffice by testing each ray at distance four.
private lemma voronoi_cell {d : ℕ} {L : AddSubgroup (E d)} (hL : Separated L)
    (hcover : ∀ x : E d, ∃ a ∈ L, dist x a ≤ 3) : IsCell (voronoi L) := by
  classical
  obtain ⟨hin, hout⟩ := voronoi_bounds hL hcover
  refine ⟨Metric.isBounded_closedBall.subset hout, ⟨0, ?_⟩, ?_⟩
  · exact interior_mono hin (Metric.ball_subset_interior_closedBall (by simp))
  let T := (lattice_finite hL 8).toFinset
  refine ⟨T.image (fun a => (a, ‖a‖ ^ 2 / 2)), ?_⟩
  ext x
  have hT (a : E d) : a ∈ T ↔ ‖a‖ ≤ 8 ∧ a ∈ L := by
    simp [T, Metric.mem_closedBall]
  constructor
  · intro hx p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact (halfspace_iff a x).mpr (hx a ((hT a).mp ha).2)
  · intro hx
    have hlocal (a : E d) (ha : a ∈ L) (hn : ‖a‖ ≤ 8) :
        inner ℝ a x ≤ ‖a‖ ^ 2 / 2 :=
      hx _ (Finset.mem_image_of_mem _ ((hT a).mpr ⟨hn, ha⟩))
    have hx4 : ‖x‖ ≤ 4 := by
      by_contra! h
      let t := 4 / ‖x‖
      have ht₀ : 0 ≤ t := by dsimp [t]; positivity
      have ht₁ : t ≤ 1 := (div_le_one (by linarith)).mpr h.le
      let y := t • x
      have hy : ‖y‖ = 4 := by
        change ‖t • x‖ = 4
        rw [norm_smul, Real.norm_of_nonneg ht₀, div_mul_cancel₀ _ (by linarith : ‖x‖ ≠ 0)]
      obtain ⟨a, ha, hya⟩ := hcover y
      rw [dist_eq_norm] at hya
      have htriangle := norm_add_le (a - y) y
      rw [sub_add_cancel, norm_sub_rev, hy] at htriangle
      have han : ‖a‖ ≤ 8 := by linarith
      have hhalf : inner ℝ a y ≤ ‖a‖ ^ 2 / 2 := by
        change inner ℝ a (t • x) ≤ _
        rw [real_inner_smul_right]
        calc
          _ ≤ t * (‖a‖ ^ 2 / 2) := mul_le_mul_of_nonneg_left (hlocal a ha han) ht₀
          _ ≤ _ := mul_le_of_le_one_left (by positivity) ht₁
      have := (halfspace_iff a y).mp hhalf
      linarith
    intro a ha
    by_cases h : ‖a‖ ≤ 8
    · exact (halfspace_iff a x).mp (hlocal a ha h)
    · have htriangle := norm_add_le (a - x) x
      rw [sub_add_cancel, norm_sub_rev] at htriangle
      linarith

private lemma voronoi_interior_strict {d : ℕ} {L : AddSubgroup (E d)} {a x : E d}
    (hx : x ∈ interior (voronoi L)) (ha : a ∈ L) (ha₀ : a ≠ 0) : ‖x‖ < ‖x - a‖ := by
  let f : E d →L[ℝ] ℝ := innerSL ℝ a
  have hf : Function.Surjective f := by
    intro s
    refine ⟨(s / ‖a‖ ^ 2) • a, ?_⟩
    change inner ℝ a ((s / ‖a‖ ^ 2) • a) = s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha₀)
  have hs : voronoi L ⊆ f ⁻¹' Iic (‖a‖ ^ 2 / 2) :=
    fun z hz => (halfspace_iff a z).mpr (hz a ha)
  have hi := interior_mono hs hx
  rw [f.interior_preimage hf, interior_Iic] at hi
  have hlt : inner ℝ a x < ‖a‖ ^ 2 / 2 := hi
  by_contra! h
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  rw [norm_sub_sq_real, real_inner_comm a x] at hsq
  linarith

private lemma dist_translate {d : ℕ} (a x b : E d) :
    dist (a + x) b = ‖x - (b - a)‖ := by
  rw [dist_eq_norm]
  congr 1
  abel

private lemma voronoi_honeycomb {d : ℕ} {L : AddSubgroup (E d)} (hL : Separated L)
    (hcover : ∀ x : E d, ∃ a ∈ L, dist x a ≤ 3) :
    ∃ cells, IsHoneycomb (voronoi L) cells := by
  let g (a : L) : E d ≃ᵢ E d := IsometryEquiv.constVAdd (a : E d)
  let cellAt (a : L) := g a '' voronoi L
  have hclosed := Metric.isClosed_of_pairwise_le_dist (by norm_num) (separated_pairwise hL)
  have hstrict {a b : L} (hab : a ≠ b) {x : E d} (hx : x ∈ interior (cellAt a)) :
      dist x (a : E d) < dist x (b : E d) := by
    have himage : g a '' interior (voronoi L) = interior (cellAt a) :=
      (g a).toHomeomorph.image_interior _
    rw [← himage] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    change (a : E d) + y = x at hyx
    have hne : (b : E d) - (a : E d) ≠ 0 := by
      intro h
      exact hab (Subtype.ext (sub_eq_zero.mp h).symm)
    rw [← hyx, dist_translate, dist_translate, sub_self, sub_zero]
    exact voronoi_interior_strict hy (L.sub_mem b.2 a.2) hne
  refine ⟨range cellAt, ⟨voronoi_cell hL hcover, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨g a, rfl⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨a, ha, hxa⟩ := hclosed.exists_infDist_eq_dist ⟨0, L.zero_mem⟩ x
    let aL : L := ⟨a, ha⟩
    refine mem_sUnion.mpr ⟨cellAt aL, mem_range_self aL, x - a, ?_, ?_⟩
    · intro b hb
      have hnear := Metric.infDist_le_dist_of_mem (x := x)
        (show a + b ∈ (L : Set (E d)) from L.add_mem ha hb)
      rw [hxa] at hnear
      have he : x - (a + b) = x - a - b := by abel
      simpa only [dist_eq_norm, he] using hnear
    · change a + (x - a) = x
      abel
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have hne : a ≠ b := fun h => hab (congrArg cellAt h)
    exact disjoint_left.mpr fun _ hx hy => (hstrict hne hx).not_gt (hstrict hne.symm hy)

private lemma projection_bounds {d : ℕ} {C : Set (E d)}
    (hin : Metric.closedBall 0 1 ⊆ C) (hout : C ⊆ Metric.closedBall 0 3)
    (u : Metric.sphere (0 : E d) 1) : 2 ≤ projLength C u ∧ projLength C u ≤ 6 := by
  have hu : ‖(u : E d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  let A := (fun x => inner ℝ (u : E d) x) '' C
  have hA (s : ℝ) (hs : s ∈ A) : -3 ≤ s ∧ s ≤ 3 := by
    obtain ⟨x, hx, rfl⟩ := hs
    have hn : ‖x‖ ≤ 3 := by simpa using hout hx
    have hi := abs_real_inner_le_norm (u : E d) x
    rw [hu, one_mul] at hi
    exact abs_le.mp (hi.trans hn)
  have hpos : (1 : ℝ) ∈ A := by
    refine ⟨(u : E d), hin (by simp [hu]), ?_⟩
    simp [hu]
  have hneg : (-1 : ℝ) ∈ A := by
    refine ⟨-(u : E d), hin (by simp [hu]), ?_⟩
    simp [hu]
  have hs₁ := le_csSup (show BddAbove A from ⟨3, fun s hs => (hA s hs).2⟩) hpos
  have hs₃ := csSup_le ⟨1, hpos⟩ fun s hs => (hA s hs).2
  have hi₁ := csInf_le (show BddBelow A from ⟨-3, fun s hs => (hA s hs).1⟩) hneg
  have hi₃ := le_csInf ⟨1, hpos⟩ fun s hs => (hA s hs).1
  change 2 ≤ sSup A - sInf A ∧ sSup A - sInf A ≤ 6
  constructor <;> linarith

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_370086.main := by
  refine ⟨3, fun d hd => ?_⟩
  obtain ⟨L, hgrid, hL⟩ := OMA.exists_max_separated (OMA.grid d) (OMA.grid_separated d)
  have hcover := OMA.lattice_cover hgrid hL
  obtain ⟨cells, hcells⟩ := OMA.voronoi_honeycomb hL.prop hcover
  obtain ⟨hin, hout⟩ := OMA.voronoi_bounds hL.prop hcover
  refine ⟨OMA.voronoi L, cells, hcells, ?_⟩
  have : Nonempty (Metric.sphere (0 : OMA.E d) 1) := by
    let i : Fin d := ⟨0, by omega⟩
    exact ⟨⟨PiLp.single 2 i (1 : ℝ), by simp [PiLp.norm_single]⟩⟩
  have hmin : 2 ≤ minProj (OMA.voronoi L) :=
    le_ciInf fun u => (OMA.projection_bounds hin hout u).1
  have hmax : maxProj (OMA.voronoi L) ≤ 6 :=
    ciSup_le fun u => (OMA.projection_bounds hin hout u).2
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hmin)).mpr
  linarith
