import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1

/-! A maximum independent set supplies separated centers with distinct representatives. -/

-- Credit: @bigdegenenergy

open SimpleGraph OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H1

private def closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin n) :
    Finset (Fin n) :=
  insert x (F.neighborFinset x)

private def ball {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin n) :
    Finset (Fin n) :=
  (closed F x).biUnion fun y => (closed F y).biUnion (closed F)

private def InCliqueComponent {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (x : Fin n) : Prop :=
  (closed F x).card = 4 ∧
  ∀ u ∈ closed F x, ∀ v ∈ closed F x, u ≠ v → F.Adj u v

private noncomputable def outside {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ¬ InCliqueComponent F x

private def Separated {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ ball F x

private def MaximumIndependent {n : ℕ} (F : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  F.IsIndepSet (I : Set (Fin n)) ∧
  ∀ J : Finset (Fin n), F.IsIndepSet (J : Set (Fin n)) → J.card ≤ I.card

private theorem mem_closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {x y : Fin n} : y ∈ closed F x ↔ y = x ∨ F.Adj x y := by
  simp [closed]

private theorem closed_symm {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {x y : Fin n} (h : y ∈ closed F x) : x ∈ closed F y := by
  rcases (mem_closed F).mp h with heq | hadj
  · exact (mem_closed F).mpr (Or.inl heq.symm)
  · exact (mem_closed F).mpr (Or.inr hadj.symm)

private lemma self_closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (x : Fin n) : x ∈ closed F x :=
  (mem_closed F).2 (Or.inl rfl)

private lemma closed_card_le {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.maxDegree ≤ 3) (x : Fin n) : (closed F x).card ≤ 4 := by
  have hx := (F.degree_le_maxDegree x).trans hF
  unfold closed
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using
    (Finset.card_insert_le x (F.neighborFinset x)).trans (Nat.add_le_add_right hx 1)

private lemma ball_symm {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {x y : Fin n} (h : y ∈ ball F x) : x ∈ ball F y := by
  obtain ⟨a, ha, hby⟩ := Finset.mem_biUnion.mp h
  obtain ⟨b, hb, hy⟩ := Finset.mem_biUnion.mp hby
  exact Finset.mem_biUnion.mpr ⟨b, closed_symm F hy, Finset.mem_biUnion.mpr
    ⟨a, closed_symm F hb, closed_symm F ha⟩⟩

private lemma self_ball {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (x : Fin n) : x ∈ ball F x :=
  Finset.mem_biUnion.mpr ⟨x, self_closed F x, Finset.mem_biUnion.mpr
    ⟨x, self_closed F x, self_closed F x⟩⟩

private lemma ball_card_le {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.maxDegree ≤ 3) (x : Fin n) : (ball F x).card ≤ 64 := by
  unfold ball
  refine (Finset.card_biUnion_le_card_mul _ _ 16 fun y _ => ?_).trans
    (Nat.mul_le_mul_right 16 (closed_card_le F hF x))
  exact (Finset.card_biUnion_le_card_mul _ _ 4 fun z _ => closed_card_le F hF z).trans
    (Nat.mul_le_mul_right 4 (closed_card_le F hF y))

private lemma separated_cover {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.maxDegree ≤ 3) (A : Finset (Fin n)) :
    ∃ S : Finset (Fin n), S ⊆ A ∧ Separated F S ∧ A.card ≤ 64 * S.card := by
  classical
  let candidates := A.powerset.filter (Separated F)
  have hne : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp [Separated]
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hsep : Separated F S := (Finset.mem_filter.mp hS).2
  have hcover : A ⊆ S.biUnion (ball F) := by
    intro x hx
    by_contra hxout
    have hxnot : x ∉ S :=
      fun hxS => hxout (Finset.mem_biUnion.mpr ⟨x, hxS, self_ball F x⟩)
    have hxsep (y : Fin n) (hy : y ∈ S) : x ∉ ball F y :=
      fun hxy => hxout (Finset.mem_biUnion.mpr ⟨y, hy, hxy⟩)
    have hinsert : Separated F (insert x S) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rcases Finset.mem_insert.mp hv with heq | hv
        · exact (huv heq.symm).elim
        · exact fun h => hxsep v hv (ball_symm F h)
      · rcases Finset.mem_insert.mp hv with heq | hv
        · subst v
          exact hxsep u hu
        · exact hsep u hu v hv huv
    have hmem : insert x S ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hSA), hinsert⟩
    have hle := hmax (insert x S) hmem
    rw [Finset.card_insert_of_notMem hxnot] at hle
    omega
  refine ⟨S, hSA, hsep, (Finset.card_le_card hcover).trans ?_⟩
  simpa [Nat.mul_comm] using
    (Finset.card_biUnion_le_card_mul S (ball F) 64 fun x _ => ball_card_le F hF x)

private theorem outside_closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.maxDegree ≤ 3) {x y : Fin n} (hx : x ∈ outside F)
    (hy : y ∈ closed F x) : y ∈ outside F := by
  classical
  have hx' : ¬ InCliqueComponent F x := by simpa [outside] using hx
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and]
  intro hcl
  have hxy : x ∈ closed F y := closed_symm F hy
  have hcard : (closed F x).card ≤ 4 := by
    have hxN : x ∉ F.neighborFinset x := by simp
    rw [closed, Finset.card_insert_of_notMem hxN, card_neighborFinset_eq_degree]
    have hdeg := (F.degree_le_maxDegree x).trans hF
    omega
  have hsub : closed F y ⊆ closed F x := by
    intro z hz
    by_cases heq : z = x
    · exact (mem_closed F).mpr (Or.inl heq)
    · exact (mem_closed F).mpr (Or.inr (hcl.2 x hxy z hz (Ne.symm heq)))
  have heq : closed F y = closed F x :=
    Finset.eq_of_subset_of_card_le hsub (hcard.trans hcl.1.ge)
  exact hx' ⟨heq ▸ hcl.1, heq ▸ hcl.2⟩

private theorem independent_dominates {n : ℕ} (F : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hI : MaximumIndependent F I)
    (x : Fin n) (hx : x ∉ I) : ∃ y ∈ I, F.Adj x y := by
  classical
  by_contra! hnone
  have hnew : F.IsIndepSet ((insert x I : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv hne
    change u ∈ insert x I at hu
    change v ∈ insert x I at hv
    rcases Finset.mem_insert.mp hu with rfl | huI
    · rcases Finset.mem_insert.mp hv with heq | hv
      · exact (hne heq.symm).elim
      · exact hnone _ hv
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact fun h => hnone _ huI h.symm
      · exact hI.1 huI hv hne
  have hmax := hI.2 (insert x I) hnew
  rw [Finset.card_insert_of_notMem hx] at hmax
  omega

private theorem guest_support :
    ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], F.maxDegree ≤ 3 →
      ∀ S : Finset (Fin n), S ⊆ outside F → Separated F S →
        ∃ I : Finset (Fin n), MaximumIndependent F I ∧
          (∀ x ∉ I, (F.neighborFinset x \ I).card ≤ 2) ∧
          S.card ≤ (I ∩ outside F).card := by
  classical
  intro n F _ hF S hS hsep
  let choices := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun I : Finset (Fin n) => F.IsIndepSet (I : Set (Fin n)))
  have hchoices : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image choices Finset.card hchoices
  have hImax : MaximumIndependent F I := by
    refine ⟨(Finset.mem_filter.mp hI).2, fun J hJ => ?_⟩
    exact hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)
  have hdom := independent_dominates F I hImax
  have hdeg (x : Fin n) (hx : x ∉ I) : (F.neighborFinset x \ I).card ≤ 2 := by
    obtain ⟨y, hy, hxy⟩ := hdom x hx
    have hyN : y ∈ F.neighborFinset x := by simpa using hxy
    have hsub : F.neighborFinset x \ I ⊆ (F.neighborFinset x).erase y := by
      intro z hz
      obtain ⟨hzN, hzI⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_erase.mpr ⟨fun h => hzI (h.symm ▸ hy), hzN⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyN, card_neighborFinset_eq_degree] at hle
    have hm := (F.degree_le_maxDegree x).trans hF
    omega
  refine ⟨I, hImax, hdeg, ?_⟩
  have rep (x : S) : ∃ y ∈ I, y ∈ closed F x := by
    by_cases hx : x.val ∈ I
    · exact ⟨x, hx, (mem_closed F).mpr (Or.inl rfl)⟩
    · obtain ⟨y, hy, hxy⟩ := hdom x hx
      exact ⟨y, hy, (mem_closed F).mpr (Or.inr hxy)⟩
  choose b hbI hb using rep
  have hb_inj : Function.Injective b := by
    intro x y h
    apply Subtype.ext
    by_contra hxy
    apply hsep x x.property y y.property hxy
    exact Finset.mem_biUnion.mpr ⟨b x, hb x, Finset.mem_biUnion.mpr
      ⟨y, by simpa only [h] using closed_symm F (hb y), (mem_closed F).mpr (Or.inl rfl)⟩⟩
  have hsub : (Finset.univ : Finset S).image b ⊆ I ∩ outside F := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_inter.mpr ⟨hbI x, outside_closed F hF (hS x.property) (hb x)⟩
  have hcount := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_coe] using hcount

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H1

open OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1.H1 := by
  intro n F _ hF S hS hsep
  obtain ⟨I, hI, hdeg, hsize⟩ := guest_support n F hF S hS hsep
  obtain ⟨T, hT, htsep, hTsize⟩ := separated_cover F hF (I ∩ outside F)
  exact ⟨I, hI, hdeg, hsize, T, hT, htsep, hsize.trans hTsize⟩
