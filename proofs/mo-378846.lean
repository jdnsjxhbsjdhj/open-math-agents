import OMAStatements.S_mo_378846
open Set MeasureTheory OMA.S_mo_378846
namespace PoseSample

theorem reps {D Y : Type} [Finite Y] (f : D → Y) :
    ∃ S : Set D, S.Finite ∧ ∀ x, ∃ y ∈ S, f y = f x := by
  have hh : ∃ t ⊆ f '' univ, t.Finite ∧ t = f '' univ :=
    ⟨_, Subset.rfl, Set.toFinite _, rfl⟩
  obtain ⟨S, _, hS, he⟩ := Set.exists_subset_image_finite_and
    (p := fun t => t = f '' univ) |>.mp hh
  refine ⟨S, hS, fun x => ?_⟩
  show f x ∈ f '' S
  rw [he]
  exact ⟨x, mem_univ _, rfl⟩

theorem area {X : Type} [MeasurableSpace X] (μ : Measure X) (B : Set X) (a : ℝ)
    (n : ℕ) (G : Fin n → Set X) (hb : μ B ≠ ⊤) (hi : ∀ i, G i ⊆ B)
    (hm : ∀ i, MeasurableSet (G i)) (ha : ∀ i, a ≤ μ.real (G i))
    (hd : ∀ i j, i ≠ j → Disjoint (G i) (G j)) : n * a ≤ μ.real B := by
  calc
    _ = ∑ _i : Fin n, a := by simp
    _ ≤ ∑ i, μ.real (G i) := Finset.sum_le_sum fun i _ => ha i
    _ = μ.real (⋃ i, G i) := (measureReal_iUnion_fintype
      (fun {i j} h => hd i j h) hm (fun i => measure_ne_top_of_subset (hi i) hb)).symm
    _ ≤ _ := measureReal_mono (iUnion_subset hi) hb

end PoseSample

theorem OMA.solution : type_of% @OMA.S_mo_378846.main := by
  constructor
  · intro X _ μ B a n G
    exact PoseSample.area μ B a n G
  intro I P X _ _ B F
  obtain ⟨T, ht, rep⟩ := PoseSample.reps (profile B F)
  let : Finite T := ht
  let evalPose : T × I → P := fun t => t.1.val t.2
  let U := range evalPose
  have hu : U.Finite := Set.finite_range evalPose
  let : Finite U := hu
  let incidence : X → I → U → Prop := fun x i p => x ∈ interior (F i p.val)
  obtain ⟨W, hw, witness⟩ := PoseSample.reps incidence
  have lib (u : I → P) : ∃ v, (∀ i, v i ∈ U) ∧ profile B F v = profile B F u := by
    obtain ⟨v, hv, he⟩ := rep u
    exact ⟨v, fun i => ⟨(⟨v, hv⟩, i), rfl⟩, he⟩
  have equiv (A : Set I) (u : I → P) :
      cover B F A U W u ↔ (∀ i ∈ A, u i ∈ U) ∧ fits B F A u := by
    constructor
    · rintro ⟨hr, hcol⟩
      refine ⟨fun i hi => (hr i hi).1, fun i hi => (hr i hi).2, ?_⟩
      intro i hi j hj hne
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨y, hy, he⟩ := witness x
      have transfer (k : I) (hk : k ∈ A) (hx : x ∈ interior (F k (u k))) :
          y ∈ interior (F k (u k)) := by
        change incidence y k ⟨u k, (hr k hk).1⟩
        rw [he]
        exact hx
      exact hne (hcol y hy i hi j hj (transfer i hi hxi) (transfer j hj hxj))
    · rintro ⟨hr, hB, hd⟩
      refine ⟨fun i hi => ⟨hr i hi, hB i hi⟩, ?_⟩
      intro x _ i hi j hj hxi hxj
      exact Classical.byContradiction fun hne =>
        Set.disjoint_left.mp (hd i hi j hj hne) hxi hxj
  refine ⟨U, W, hu, hw, lib, equiv, fun A => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hB, hd⟩
    obtain ⟨v, hv, he⟩ := lib u
    refine ⟨v, (equiv A v).mpr ⟨fun i _ => hv i, ?_, ?_⟩⟩
    · intro i hi
      change (profile B F v).1 i
      rw [he]
      exact hB i hi
    · intro i hi j hj hne
      change (profile B F v).2 i j
      rw [he]
      exact hd i hi j hj hne
  · rintro ⟨v, hv⟩
    exact ⟨v, ((equiv A v).mp hv).2⟩

