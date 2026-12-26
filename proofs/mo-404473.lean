import OMAStatements.S_mo_404473

open OMA.S_mo_404473

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem homological_antitone (G : Pieces V) (δ : ℤ) :
    Antitone (homological G δ) := by
  intro a b hab
  exact iSup_le fun h => iSup_le fun hbh =>
    le_iSup_of_le h (le_iSup_of_le (hab.trans hbh) le_rfl)

private theorem quantum_eq (G : Pieces V) (δ q : ℤ) :
    quantum G δ q = homological G δ ((q - δ + 1) / 2) := by
  unfold quantum homological
  apply le_antisymm
  · exact iSup_le fun h => iSup_le fun hh =>
      le_iSup_of_le h (le_iSup_of_le (show (q - δ + 1) / 2 ≤ h by omega) le_rfl)
  · exact iSup_le fun h => iSup_le fun hh =>
      le_iSup_of_le h (le_iSup_of_le (show q ≤ 2 * h + δ by omega) le_rfl)

private theorem compressed_eq (G : Pieces V) (δ k : ℤ) :
    compressedQuantum G δ k = homological G δ (k - δ / 2) := by
  rw [compressedQuantum, quantum_eq]
  congr 1
  omega

private theorem page_congr (F F' : Pieces V) (d : Differential V) (δ p p' r r' : ℤ)
    (hbase : F δ p = F' δ p')
    (hnext : F (δ - 2) (p + r) = F' (δ - 2) (p' + r'))
    (hcut : F δ (p + 1) = F' δ (p' + 1))
    (hprev : F (δ + 2) (p - r + 1) = F' (δ + 2) (p' - r' + 1)) :
    page F d δ p r = page F' d δ p' r' := by
  simp only [page, hbase, hnext, hcut, hprev]

private theorem quantum_page_eq (G : Pieces V) (d : Differential V) (δ p s r : ℤ)
    (hlo : 2 * s - 1 ≤ r) (hhi : r ≤ 2 * s) :
    page (quantum G) d δ (2 * p + δ) r = page (homological G) d δ p (s + 1) := by
  apply page_congr <;> rw [quantum_eq] <;> congr 1 <;> omega

private theorem compressed_page_eq (G : Pieces V) (d : Differential V) (δ p s : ℤ) :
    page (compressedQuantum G) d δ (p + δ / 2) s =
      page (homological G) d δ p (s + 1) := by
  apply page_congr <;> rw [compressed_eq] <;> congr 1 <;> omega

private theorem boundaries_le_cycles (F : Pieces V) (d : Differential V)
    (hF : ∀ δ, Antitone (F δ)) (hd : ∀ x, d (d x) = 0) (δ p r : ℤ) :
    (page F d δ p r).boundaries ≤ (page F d δ p r).cycles := by
  unfold page
  apply sup_le
  · exact inf_le_inf (hF δ (by omega)) le_rfl
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    refine ⟨hy.2, ?_⟩
    change d (d y) ∈ F (δ - 2) (p + r)
    rw [hd]
    exact Submodule.zero_mem _

private theorem page_descends (F : Pieces V) (d : Differential V)
    (hd : ∀ x, d (d x) = 0) (δ p r : ℤ) :
    PageData.Descends d (page F d δ p r) (page F d (δ - 2) (p + r) r) := by
  constructor
  · intro x hx
    refine ⟨hx.2, ?_⟩
    change d (d x) ∈ F (δ - 2 - 2) (p + r + r)
    rw [hd]
    exact Submodule.zero_mem _
  · unfold page
    apply sup_le
    · intro x hx
      have hImage : d x ∈
          (F (δ - 2 + 2) (p + r - r + 1) ⊓ (F (δ - 2) (p + r)).comap d).map d := by
        refine Submodule.mem_map.mpr ⟨x, ⟨?_, hx.2⟩, rfl⟩
        simpa only [show δ - 2 + 2 = δ by omega, show p + r - r + 1 = p + 1 by omega]
          using hx.1
      exact Submodule.mem_sup_right hImage
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
      change d (d y) ∈ (page F d (δ - 2) (p + r) r).boundaries
      rw [hd]
      exact Submodule.zero_mem _

private theorem compare_differentials {d : Differential V} {A B A' B' : PageData V}
    (hA : A = A') (hB : B = B') (hd : PageData.Descends d A B) :
    PageData.SameDifferential d A B A' B' := by
  subst A'
  subst B'
  exact ⟨rfl, rfl, hd, hd, by ext x; rfl⟩

private theorem quantum_empty_column (G : Pieces V) (d : Differential V)
    (hd : ∀ x, d (d x) = 0) (δ q r : ℤ) (hpar : (q - δ) % 2 = 1) :
    (page (quantum G) d δ q r).boundaries = (page (quantum G) d δ q r).cycles := by
  apply le_antisymm
  · apply boundaries_le_cycles _ _ _ hd
    intro δ a b hab
    rw [quantum_eq, quantum_eq]
    exact homological_antitone _ _ (by omega)
  · have hcut : quantum G δ q = quantum G δ (q + 1) := by
      rw [quantum_eq, quantum_eq]
      congr 1
      omega
    unfold page
    rw [← hcut]
    exact le_sup_left

private theorem differential_eq_zero {d : Differential V} {A B : PageData V}
    (hd : PageData.Descends d A B) (hB : B.boundaries = B.cycles) :
    PageData.differential hd = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := A.relations.mkQ_surjective z
  change B.relations.mkQ ⟨d x, hd.1 x.property⟩ = 0
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  change d x ∈ B.boundaries
  rw [hB]
  exact hd.1 x.property

private theorem general_comparison : GeneralComparison := by
  intro V _ _ G d hd hshift
  dsimp only
  have hh : ∀ δ p, homological G δ p ≤ (homological G (δ - 2) (p + 1)).comap d := by
    intro δ p
    apply iSup_le
    intro h
    apply iSup_le
    intro hph
    exact (hshift δ h).trans (Submodule.comap_mono (homological_antitone _ _ (by omega)))
  refine ⟨⟨homological_antitone G, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro δ p
    exact (hh δ p).trans (Submodule.comap_mono (homological_antitone _ _ (by omega)))
  · intro δ a b hab
    rw [quantum_eq, quantum_eq]
    exact homological_antitone _ _ (by omega)
  · intro δ q
    rw [quantum_eq, quantum_eq]
    rw [show (q - (δ - 2) + 1) / 2 = (q - δ + 1) / 2 + 1 by omega]
    exact hh δ ((q - δ + 1) / 2)
  · intro δ a b hab
    rw [compressed_eq, compressed_eq]
    exact homological_antitone _ _ (by omega)
  · intro δ k
    rw [compressed_eq, compressed_eq]
    rw [show k - (δ - 2) / 2 = k - δ / 2 + 1 by omega]
    exact hh δ (k - δ / 2)
  · intro δ p s _
    have hEven := quantum_page_eq G d δ p s (2 * s) (by omega) (by omega)
    have hOdd := quantum_page_eq G d δ p s (2 * s - 1) (by omega) (by omega)
    have hStep : PageData.Descends d (page (homological G) d δ p (s + 1))
        (page (homological G) d (δ - 2) (p + s + 1) (s + 1)) := by
      rw [show p + s + 1 = p + (s + 1) by omega]
      exact page_descends (homological G) d hd δ p (s + 1)
    refine ⟨compare_differentials hEven.symm ?_ hStep, hOdd.trans hEven.symm, ?_,
      compare_differentials (compressed_page_eq G d δ p s).symm ?_ hStep⟩
    · have hEvenTarget := quantum_page_eq G d (δ - 2) (p + s + 1) s (2 * s)
        (by omega) (by omega)
      rw [show 2 * (p + s + 1) + (δ - 2) = 2 * p + δ + 2 * s by omega] at hEvenTarget
      exact hEvenTarget.symm
    · exact ⟨page_descends (quantum G) d hd δ (2 * p + δ) (2 * s - 1),
        differential_eq_zero _ (quantum_empty_column G d hd _ _ _ (by omega))⟩
    · have hTarget := compressed_page_eq G d (δ - 2) (p + s + 1) s
      rw [show p + s + 1 + (δ - 2) / 2 = p + δ / 2 + s by omega] at hTarget
      exact hTarget.symm
  · intro δ q r _ hpar
    exact quantum_empty_column G d hd δ q r hpar

namespace TorusLinkProof

open TorusLink

/-- The enhanced states appearing with coefficient one in the cycle. -/
private def source : List Generator :=
  [⟨(5, 3), by decide⟩, ⟨(6, 1), by decide⟩, ⟨(10, 3), by decide⟩,
   ⟨(17, 3), by decide⟩, ⟨(18, 1), by decide⟩, ⟨(20, 3), by decide⟩,
   ⟨(24, 1), by decide⟩, ⟨(34, 3), by decide⟩, ⟨(40, 3), by decide⟩]

/-- The coordinates summed by the functional on the target chain group. -/
private def dual : List Generator :=
  [⟨(27, 3), by decide⟩, ⟨(27, 6), by decide⟩, ⟨(43, 5), by decide⟩,
   ⟨(43, 6), by decide⟩, ⟨(45, 3), by decide⟩, ⟨(45, 6), by decide⟩,
   ⟨(46, 3), by decide⟩, ⟨(46, 5), by decide⟩, ⟨(51, 1), by decide⟩,
   ⟨(54, 5), by decide⟩, ⟨(54, 6), by decide⟩, ⟨(57, 1), by decide⟩,
   ⟨(58, 3), by decide⟩, ⟨(58, 6), by decide⟩]

private theorem source_grade (a : Generator) (ha : a ∈ source) :
    delta a = 3 ∧ h a = 2 :=
  List.all_eq_true.mp
    (show source.all (fun a => decide (delta a = 3 ∧ h a = 2)) = true by decide) a ha
    |> of_decide_eq_true

private theorem dual_grade (b : Generator) (hb : b ∈ dual) :
    delta b = 1 ∧ h b = 4 :=
  List.all_eq_true.mp
    (show dual.all (fun b => decide (delta b = 1 ∧ h b = 4)) = true by decide) b hb
    |> of_decide_eq_true

private def labels : List Label :=
  (List.range 64).flatMap fun I => (List.range 16).map fun m => (I, m)

private theorem label_mem (a : Generator) : label a ∈ labels := by
  exact List.mem_flatMap.mpr
    ⟨a.val.1.val, List.mem_range.mpr a.val.1.isLt,
      List.mem_map.mpr ⟨a.val.2.val, List.mem_range.mpr a.val.2.isLt, rfl⟩⟩

private def gradeCheck (q : ℤ) (a : Label) : Prop :=
  height a.1 = 3 ∧ quantumDegree a = q ∧ valid a = true

private theorem gradeCheck_of (a : Generator) (hd : delta a = δ) (hh : h a = 3) :
    gradeCheck (δ + 6) (label a) := by
  have hh' : (height (label a).1 : ℤ) = 3 := hh
  refine ⟨by exact_mod_cast hh', ?_, a.property⟩
  change quantumDegree (label a) - 2 * h a = δ at hd
  omega

private def incoming (b : Label) : ZMod 2 :=
  (source.map fun a => coefficient 1 (label a) b).sum

private def pairing (k : ℕ) (a : Label) : ZMod 2 :=
  (dual.map fun b => coefficient k a (label b)).sum

private def isZeroAtGrade (q : ℤ) (f : Label → ZMod 2) (a : Label) : Bool :=
  if decide (height a.1 = 3) && decide (quantumDegree a = q) && valid a
  then decide (f a = 0) else true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem cycle_check : labels.all (isZeroAtGrade 7 incoming) = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem cocycle_check : labels.all (isZeroAtGrade 9 (pairing 1)) = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem nonzero_check :
    (source.map fun a => pairing 2 (label a)).sum = 1 := by
  decide

private theorem zero_at_grade (a : Generator) (q : ℤ) (f : Label → ZMod 2)
    (hc : labels.all (isZeroAtGrade q f) = true) (ha : gradeCheck q (label a)) :
    f (label a) = 0 := by
  have he := List.all_eq_true.mp hc _ (label_mem a)
  simpa only [isZeroAtGrade, ha.1, ha.2.1, ha.2.2, decide_true, Bool.and_self,
    if_true, decide_eq_true_eq] using he

private theorem sum_basis (x : Space) : (∑ a : Generator, x a • basisVector a) = x := by
  classical
  funext a
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · simp [basisVector]
  · intro b _ hne
    simp [basisVector, hne]
  · simp

private theorem basis_supported (a : Generator) {P : Generator → Prop} (ha : P a) :
    basisVector a ∈ supported P := by
  classical
  intro b hb
  have hne : b ≠ a := fun he => hb (he.symm ▸ ha)
  simp [basisVector, hne]

private theorem filtration_eq (δ p : ℤ) :
    homological grading δ p = supported (fun a => delta a = δ ∧ p ≤ h a) := by
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro hp x hx a ha
    exact hx a (fun hj => ha ⟨hj.1, hj.2 ▸ hp⟩)
  · intro x hx
    classical
    rw [← sum_basis x]
    apply Submodule.sum_mem
    intro a _
    by_cases ha : delta a = δ ∧ p ≤ h a
    · apply Submodule.smul_mem
      have hle : grading δ (h a) ≤ homological grading δ p :=
        le_iSup_of_le (h a) (le_iSup_of_le ha.2 le_rfl)
      exact hle (basis_supported a (show delta a = δ ∧ h a = h a from ⟨ha.1, rfl⟩))
    · have hz : x a = 0 := hx a ha
      rw [hz, zero_smul]
      exact Submodule.zero_mem _

private theorem d_basis_zero {d : OMA.S_mo_404473.Differential Space}
    (hs : ∀ δ p, grading δ p ≤ (homological grading (δ - 2) (p + 1)).comap d)
    (a b : Generator) (hab : ¬ (delta b = delta a - 2 ∧ h a + 1 ≤ h b)) :
    d (basisVector a) b = 0 := by
  have hm : d (basisVector a) ∈ homological grading (delta a - 2) (h a + 1) :=
    hs _ _ (basis_supported a (show delta a = delta a ∧ h a = h a from ⟨rfl, rfl⟩))
  rw [filtration_eq] at hm
  exact hm b hab

private theorem sum_map_zero {α : Type*} (l : List α) (f : α → ZMod 2)
    (hf : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hf a (by simp), ih (fun b hb => hf b (by simp [hb])), add_zero]

private noncomputable def cycle : Space := (source.map basisVector).sum

private theorem on_cycle (L : Space →ₗ[ZMod 2] ZMod 2) :
    L cycle = (source.map fun a => L (basisVector a)).sum := by
  unfold cycle
  exact (List.sum_map_hom source basisVector L).symm

private noncomputable def dualMap (bs : List Generator) : Space →ₗ[ZMod 2] ZMod 2 :=
  (bs.map fun b => LinearMap.proj b).sum

private theorem dualMap_apply (bs : List Generator) (x : Space) :
    dualMap bs x = (bs.map x).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [dualMap, List.map_cons, List.sum_cons, LinearMap.add_apply,
      LinearMap.proj_apply]
    rw [← ih]
    rfl

private theorem in_cycles {d : OMA.S_mo_404473.Differential Space}
    (hs : ∀ δ p, grading δ p ≤ (homological grading (δ - 2) (p + 1)).comap d)
    (hc : FirstTwo d) : cycle ∈ (page (homological grading) d 3 2 2).cycles := by
  change cycle ∈ homological grading 3 2 ∧ d cycle ∈ homological grading (3 - 2) (2 + 2)
  rw [filtration_eq, filtration_eq]
  constructor
  · intro b hb
    rw [show cycle b = (LinearMap.proj b : Space →ₗ[ZMod 2] ZMod 2) cycle from rfl,
      on_cycle]
    apply sum_map_zero
    intro a ha
    exact basis_supported a (P := fun c => delta c = 3 ∧ 2 ≤ h c)
      ⟨(source_grade a ha).1, by rw [(source_grade a ha).2]⟩ b hb
  · intro b hb
    rw [show d cycle b = ((LinearMap.proj b).comp d) cycle from rfl, on_cycle]
    by_cases hgrade : delta b = 1 ∧ h b = 3
    · change (source.map fun a => d (basisVector a) b).sum = 0
      have he : (source.map fun a => d (basisVector a) b) =
          source.map (fun a => coefficient 1 (label a) (label b)) := by
        apply List.map_congr_left
        intro a ha
        obtain ⟨haδ, hah⟩ := source_grade a ha
        exact hc 1 (Or.inl rfl) a b (by omega) (by omega)
      rw [he]
      exact zero_at_grade b 7 incoming cycle_check (gradeCheck_of b hgrade.1 hgrade.2)
    · apply sum_map_zero
      intro a ha
      apply d_basis_zero hs
      obtain ⟨haδ, hah⟩ := source_grade a ha
      simp only [haδ, hah] at *
      omega

private theorem nonzero_on_cycle {d : OMA.S_mo_404473.Differential Space} (hc : FirstTwo d) :
    ((dualMap dual).comp d) cycle = 1 := by
  rw [on_cycle]
  have he : (source.map fun a => ((dualMap dual).comp d) (basisVector a)) =
      source.map (fun a => pairing 2 (label a)) := by
    apply List.map_congr_left
    intro a ha
    change dualMap dual (d (basisVector a)) = _
    rw [dualMap_apply]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    obtain ⟨haδ, hah⟩ := source_grade a ha
    obtain ⟨hbδ, hbh⟩ := dual_grade b hb
    exact hc 2 (Or.inr rfl) a b (by omega) (by omega)
  rw [he]
  exact nonzero_check

private theorem vanishes_above {d : OMA.S_mo_404473.Differential Space}
    (hs : ∀ δ p, grading δ p ≤ (homological grading (δ - 2) (p + 1)).comap d)
    (hc : FirstTwo d) {x : Space} (hx : x ∈ homological grading 3 3) :
    ((dualMap dual).comp d) x = 0 := by
  rw [filtration_eq] at hx
  rw [← sum_basis x, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul, smul_eq_mul]
  by_cases ha : delta a = 3 ∧ 3 ≤ h a
  · apply mul_eq_zero.mpr
    right
    change dualMap dual (d (basisVector a)) = 0
    rw [dualMap_apply]
    by_cases ha3 : h a = 3
    · have he : (dual.map fun b => d (basisVector a) b) =
          dual.map (fun b => coefficient 1 (label a) (label b)) := by
        apply List.map_congr_left
        intro b hb
        obtain ⟨hbδ, hbh⟩ := dual_grade b hb
        exact hc 1 (Or.inl rfl) a b (by omega) (by omega)
      rw [he]
      exact zero_at_grade a 9 (pairing 1) cocycle_check (gradeCheck_of a ha.1 ha3)
    · apply sum_map_zero
      intro b hb
      apply d_basis_zero hs
      obtain ⟨hbδ, hbh⟩ := dual_grade b hb
      omega
  · have hzero : x a = 0 := hx a ha
    rw [hzero, zero_mul]

private theorem rank_drop (A B : PageData Space)
    (hBA : B.cycles ≤ A.cycles)
    (hRel : ∀ x ∈ B.cycles, x ∈ A.boundaries → x ∈ B.boundaries)
    (L : Space →ₗ[ZMod 2] ZMod 2)
    (hA : A.boundaries ≤ L.ker) (hB : B.cycles ≤ L.ker)
    (x : A.cycles) (hx : L x = 1) :
    Module.finrank (ZMod 2) B.Page < Module.finrank (ZMod 2) A.Page := by
  classical
  let i : B.cycles →ₗ[ZMod 2] A.cycles := Submodule.inclusion hBA
  let q : B.cycles →ₗ[ZMod 2] A.Page := A.relations.mkQ.comp i
  have hker : q.ker ≤ B.relations := by
    intro z hz
    apply hRel z z.property
    have hh : A.relations.mkQ (i z) = 0 := LinearMap.mem_ker.mp hz
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hh
    exact hh
  let f : A.Page →ₗ[ZMod 2] ZMod 2 :=
    A.relations.liftQ (L.comp A.cycles.subtype) fun _ hz => hA hz
  have hf (z : A.cycles) : f (A.relations.mkQ z) = L z := rfl
  have hproper : q.range < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro he
    have hmem : A.relations.mkQ x ∈ q.range := by rw [he]; trivial
    obtain ⟨z, hz⟩ := hmem
    have hh : f (q z) = 0 := by
      rw [show q z = A.relations.mkQ (i z) from rfl, hf]
      exact hB z.property
    rw [hz, hf, hx] at hh
    exact one_ne_zero hh
  have hr := Submodule.finrank_lt_finrank_of_lt hproper
  rw [(Submodule.topEquiv : (⊤ : Submodule (ZMod 2) A.Page) ≃ₗ[ZMod 2] A.Page).finrank_eq] at hr
  have hd := q.finrank_range_add_finrank_ker
  have hq := B.relations.finrank_quotient_add_finrank
  change Module.finrank (ZMod 2) B.Page + _ = _ at hq
  have hk := Submodule.finrank_mono hker
  omega

set_option maxRecDepth 16384 in
private theorem circle_count_check :
    (List.range 64).all (fun I => decide ((circles I).length ≤ 4)) = true := by
  decide

private theorem torus_link_comparison : TorusLinkComparison := by
  constructor
  · intro I
    exact of_decide_eq_true (List.all_eq_true.mp circle_count_check I.val
      (List.mem_range.mpr I.isLt))
  intro d hd hs hc
  let F := homological grading
  let A := page F d 3 2 2
  let B := page F d 3 2 3
  let L := (dualMap dual).comp d
  have hBA : B.cycles ≤ A.cycles := by
    apply inf_le_inf_left
    exact Submodule.comap_mono (homological_antitone _ _ (by norm_num))
  have hRel : ∀ x ∈ B.cycles, x ∈ A.boundaries → x ∈ B.boundaries := by
    intro x hx hxA
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxA
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    have hy' : d y ∈ F (3 - 2) (2 + 3) := by
      have hsum := hx.2
      change d (y + d w) ∈ F (3 - 2) (2 + 3) at hsum
      rwa [map_add, hd, add_zero] at hsum
    have hw' : w ∈ F (3 + 2) (2 - 3 + 1) :=
      homological_antitone _ _ (by norm_num) hw.1
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left ⟨hy.1, hy'⟩
    · exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨w, ⟨hw', hw.2⟩, rfl⟩)
  have hA : A.boundaries ≤ L.ker := by
    apply sup_le
    · intro x hx
      exact LinearMap.mem_ker.mpr (vanishes_above hs hc hx.1)
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
      apply LinearMap.mem_ker.mpr
      change dualMap dual (d (d y)) = 0
      rw [hd, map_zero]
  have hB : B.cycles ≤ L.ker := by
    intro x hx
    have hx' : d x ∈ F 1 5 := hx.2
    change d x ∈ homological grading 1 5 at hx'
    rw [filtration_eq] at hx'
    apply LinearMap.mem_ker.mpr
    change dualMap dual (d x) = 0
    rw [dualMap_apply]
    apply sum_map_zero
    intro b hb
    obtain ⟨_, hbh⟩ := dual_grade b hb
    exact hx' b (by omega)
  have hlt := rank_drop A B hBA hRel L hA hB ⟨cycle, in_cycles hs hc⟩ (nonzero_on_cycle hc)
  change ¬ Nonempty ((page (quantum grading) d 3 7 2).Page ≃ₗ[ZMod 2] B.Page)
  rw [show page (quantum grading) d 3 7 2 = A from
    quantum_page_eq grading d 3 2 1 2 (by norm_num) (by norm_num)]
  rintro ⟨e⟩
  exact (Nat.ne_of_lt hlt) e.finrank_eq.symm

end TorusLinkProof

theorem OMA.solution : type_of% @OMA.S_mo_404473.main :=
  ⟨general_comparison, TorusLinkProof.torus_link_comparison⟩
