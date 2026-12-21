import OMAStatements.S_mo_115479

theorem OMA.solution : type_of% @OMA.S_mo_115479.main := by
  grind

namespace OMA.S_mo_115479.Tests

variable {n : ℕ}

private def diff (i j : Fin n) : Test n :=
  fun r => (if r = i then 1 else 0) - (if r = j then 1 else 0)

private theorem diff_ne {i j : Fin n} (hij : i ≠ j) : diff i j ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [diff, hij] at he

private theorem mem_diff (u : Row n) (i j : Fin n) : u ∈ zeros (diff i j) ↔ u i = u j := by
  simp [zeros, diff, sub_mul, Finset.sum_sub_distrib, ite_mul, sub_eq_zero]
  unfold signs
  cases u i <;> cases u j <;> norm_num

private theorem sep_range (M : Fin n → Row n) :
    Separates (Set.range M) ↔ Function.Injective (fun i r => M r i) := by
  constructor
  · intro h i j e
    apply h
    rintro _ ⟨r,rfl⟩
    exact congrFun e r
  · intro h i j e
    exact h (funext fun r => e _ (Set.mem_range_self r))

/-- Select at most n rows spanning S over the rationals, padding by repetitions.
An integer form vanishes on this square input exactly when it vanishes on S. -/
private theorem sample {S : Set (Row n)} (hs : S.Nonempty) :
    ∃ M : Fin n → Row n, Set.range M ⊆ S ∧
      ∀ k : Test n, Set.range M ⊆ zeros k → S ⊆ zeros k := by
  classical
  let V := signs '' S
  let d := Module.finrank ℚ (Submodule.span ℚ V)
  have hd : d ≤ n := by
    simpa [Module.finrank_pi] using (Submodule.span ℚ V).finrank_le
  obtain ⟨f,hf,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ V
  choose g hg he using (show ∀ i : Fin d, ∃ u ∈ S, signs u = f i from hf)
  obtain ⟨u,hu⟩ := hs
  let M := fun i : Fin n => if h : i.val < d then g ⟨i.val,h⟩ else u
  refine ⟨M, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    unfold M
    split
    · apply hg
    exact hu
  intro k hk v hv
  have hmem : signs v ∈ Submodule.span ℚ (Set.range f) := by
    rw [hspan]
    exact Submodule.subset_span ⟨v,hv,rfl⟩
  change (∑ i, (k i : ℚ) * signs v i) = 0
  refine Submodule.span_induction (p := fun w _ => ∑ i, (k i : ℚ) * w i = 0) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i,rfl⟩
    rw [← he i]
    have hm : M (Fin.castLE hd i) = g i := by simp [M]
    exact hk ⟨_,hm⟩
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  · intro c x _ hx
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (↑(k _) : ℚ) c, ← Finset.mul_sum,
      hx, mul_zero]

private theorem extend_section {S : Set (Row n)} (hs : S.Nonempty)
    (k : Test n) (hk : k ≠ 0) (h : S ⊆ zeros k) :
    ∃ U, Section U ∧ S ⊆ U := by
  classical
  let P := {U : Set (Row n) | S ⊆ U ∧ ∃ l : Test n, l ≠ 0 ∧ zeros l = U}
  obtain ⟨U,⟨hu,hw⟩,hm⟩ := (Set.toFinite P).exists_maximal ⟨zeros k,h,k,hk,rfl⟩
  exact ⟨U, ⟨hs.mono hu, hw, fun l hl he => hm ⟨hu.trans he,l,hl,rfl⟩ he⟩, hu⟩

theorem lower (F : Finset (Test n)) (hf : Universal F) : (eligible n).card ≤ F.card := by
  classical
  have hs : eligible n ⊆ F.image zeros := by
    intro S hS
    obtain ⟨⟨hne,⟨k,hk,hk'⟩,hmax⟩,hsep⟩ : Section S ∧ Separates S := by
      simpa [eligible, sections] using hS
    obtain ⟨M,hM,hspan⟩ := sample hne
    have hi : Separates (Set.range M) := by
      intro i j he
      exact hsep i j fun u hu => (mem_diff u i j).mp
        (hspan (diff i j) (fun v hv => (mem_diff v i j).mpr (he v hv)) hu)
    obtain ⟨l,hl,hl'⟩ := hf.2 M ((sep_range M).mp hi) ⟨k,hk,by rwa [hk']⟩
    have he := hspan l hl'
    exact Finset.mem_image.mpr ⟨l,hl,Set.Subset.antisymm (hmax l (hf.1 l hl) he) he⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem optimum (hn : 0 < n) :
    ∃ F : Finset (Test n), Universal F ∧ F.card = (eligible n).card := by
  classical
  have hw : ∀ S : Set (Row n), S ∈ eligible n → ∃ k : Test n, k ≠ 0 ∧ zeros k = S := by
    intro S hS
    simp [eligible, sections] at hS
    exact hS.1.2.1
  choose! f hne he using hw
  let F := (eligible n).image f
  have hf : Universal F := by
    constructor
    · intro k hk
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hk
      exact hne S hS
    rintro M hi ⟨k,hk,h⟩
    obtain ⟨S,hS,hs⟩ := extend_section ⟨_,Set.mem_range_self (f := M) ⟨0,hn⟩⟩ k hk h
    have hsep : Separates S :=
      fun i j e => (sep_range M).mpr hi i j (fun u hu => e u (hs hu))
    have hel : S ∈ eligible n := by simp [eligible, sections,hS,hsep]
    exact ⟨f S, Finset.mem_image_of_mem _ hel, by rwa [he S hel]⟩
  exact ⟨F,hf,le_antisymm Finset.card_image_le (lower F hf)⟩

private def flip (i : Fin n) : Row n := fun j => decide (j ≠ i)

private theorem diag_max {i j : Fin n} (hij : i ≠ j) : Section (zeros (diff i j)) := by
  let u : Row n := fun _ => true
  have hu : u ∈ zeros (diff i j) := (mem_diff ..).mpr rfl
  refine ⟨⟨u,hu⟩, ⟨_,diff_ne hij,rfl⟩, ?_⟩
  intro k hk hs
  have hsum : (∑ r, (k r : ℚ)) = 0 := by
    simpa [zeros,u,signs] using hs hu
  have hz (r : Fin n) (hi : r ≠ i) (hj : r ≠ j) : k r = 0 := by
    have e : flip r ∈ zeros k := hs ((mem_diff ..).mpr (by simp [flip,hi.symm,hj.symm]))
    have d (t) : (k t : ℚ) * signs (flip r) t =
        (k t : ℚ) - (if t = r then (2 : ℚ) * k t else 0) := by
      by_cases h : t = r <;> simp [signs,flip,h]; ring
    simp only [zeros,Set.mem_ofPred_eq,d,Finset.sum_sub_distrib,hsum,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at e
    exact_mod_cast (show (k r : ℚ) = 0 by linarith)
  have pair (w : Fin n → ℚ) :
      ∑ r, (k r : ℚ) * w r = k i * w i + k j * w j := by
    have hp (r) : (k r : ℚ) * w r =
        (if r = i then (k i : ℚ) * w i else 0) + (if r = j then (k j : ℚ) * w j else 0) := by
      by_cases hi : r = i
      · simp [hi,hij]
      by_cases hj : r = j
      · simp [hj,hij.symm]
      simp [hi,hj,hz r hi hj]
    rw [Finset.sum_congr rfl (fun r _ => hp r), Finset.sum_add_distrib]
    simp
  have hki : (k i : ℚ) + k j = 0 := by simpa [hsum] using (pair (fun _ => 1)).symm
  have hne : (k i : ℚ) ≠ 0 := by
    intro e
    have ei : k i = 0 := by exact_mod_cast e
    have ej : k j = 0 := by exact_mod_cast (show (k j : ℚ) = 0 by linarith)
    apply hk
    funext r
    by_cases h : r = i
    · exact h.symm ▸ ei
    by_cases g : r = j
    · exact g.symm ▸ ej
    exact hz r h g
  intro v hv
  change ∑ r, (k r : ℚ) * signs v r = 0 at hv
  rw [pair, show (k j : ℚ) = -k i by linarith, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hv
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hne)
  apply (mem_diff ..).mpr
  unfold signs at eq
  cases hi : v i <;> cases hj : v j <;> simp [hi,hj] at eq ⊢ <;> linarith

private def diag (p : Finset (Fin n)) : Set (Row n) :=
  {u | ∀ i ∈ p, ∀ j ∈ p, u i = u j}

private theorem diag_pair (i j : Fin n) : diag {i,j} = zeros (diff i j) := by
  ext u
  simp [diag,mem_diff,eq_comm (a := u j) (b := u i)]

private theorem diag_inj {p q : Finset (Fin n)} (hp : p.card = 2) (hq : q.card = 2)
    (he : diag p = diag q) : p = q := by
  have detect {s : Finset (Fin n)} (hs : s.card = 2) (r : Fin n) :
      flip r ∈ diag s ↔ r ∉ s := by
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hs
    rw [diag_pair,mem_diff]
    by_cases hi : r = i
    · simp [flip,hi,hij.symm]
    by_cases hj : r = j
    · simp [flip,hj,hij]
    simp [flip,hi,hj,Ne.symm hi,Ne.symm hj]
  ext r
  rw [← not_iff_not, ← detect hp, ← detect hq, he]

open Classical in
theorem excluded (n : ℕ) :
    ((sections n).filter (fun S => ¬ Separates S)).card = n.choose 2 := by
  let P := Finset.univ.powersetCard 2 (α := Fin n)
  have he : (sections n).filter (fun S => ¬ Separates S) = P.image diag := by
    ext S
    simp only [sections, Finset.mem_filter, Finset.mem_univ, true_and, P,
      Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨⟨_,_,hm⟩, hn⟩
      unfold Separates at hn
      push Not at hn
      obtain ⟨i,j,h,hij⟩ := hn
      have hs : S ⊆ zeros (diff i j) := fun v hv => (mem_diff ..).mpr (h v hv)
      refine ⟨{i,j}, by simp [hij], ?_⟩
      rw [diag_pair]
      exact Set.Subset.antisymm (hm _ (diff_ne hij) hs) hs
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hp
      rw [diag_pair]
      exact ⟨diag_max hij, fun h => hij (h i j fun u hu => (mem_diff ..).mp hu)⟩
  rw [he, Finset.card_image_iff.mpr (show Set.InjOn diag (P : Set (Finset (Fin n))) from
    fun _ hp _ hq => diag_inj (Finset.mem_powersetCard.mp hp).2
      (Finset.mem_powersetCard.mp hq).2)]
  simp [P, Finset.card_powersetCard]

private theorem antipodal {S : Set (Row n)} (hs : Section S) (u : Row n) :
    (fun i => !(u i)) ∈ S ↔ u ∈ S := by
  obtain ⟨k,_,rfl⟩ := hs.2.1
  have he (i) : signs (fun j => !(u j)) i = -signs u i := by
    unfold signs
    cases hx : u i <;> simp [hx]
  simp only [zeros, Set.mem_ofPred_eq, he, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]

/-- In the chart, the zeroth coefficient is the constant term. -/
theorem affine_chart {d : ℕ} {S : Set (Row (d+1))} (hs : Section S) :
    ∃ k : Test (d+1), k ≠ 0 ∧ ∀ u : Row d,
      Fin.cons true u ∈ S ↔ (k 0 : ℚ) + ∑ i : Fin d, (k i.succ : ℚ) * signs u i = 0 := by
  obtain ⟨k,hk,rfl⟩ := hs.2.1
  refine ⟨k,hk,fun u => ?_⟩
  simp [zeros, Fin.sum_univ_succ, signs]

theorem chart (d : ℕ) : h d = (sections (d+1)).card := by
  classical
  apply Finset.card_image_iff.mpr
  intro S hs T ht he
  have hs' : Section S := by simpa [sections] using hs
  have ht' : Section T := by simpa [sections] using ht
  have eq (u : Row (d+1)) (hu : u 0 = true) : u ∈ S ↔ u ∈ T := by
    have e : {v ∈ S | v 0 = true} = {v ∈ T | v 0 = true} := he
    simpa [hu] using Set.ext_iff.mp e u
  ext u
  cases h0 : u 0 with
  | true => exact eq u h0
  | false =>
    rw [← antipodal hs' u, ← antipodal ht' u]
    exact eq _ (by simp [h0])

/-- The exact minimum, with one integer normal per eligible section.
This includes d = 0 (one input column). -/
theorem minimum (d : ℕ) :
    IsLeast {m : ℕ | ∃ F : Finset (Test (d+1)), Universal F ∧ F.card = m}
      (h d - (d+1).choose 2) := by
  classical
  have he : (eligible (d+1)).card = h d - (d+1).choose 2 := by
    have hcount := Finset.card_filter_add_card_filter_not (s := sections (d+1)) Separates
    rw [excluded, ← chart] at hcount
    unfold eligible
    omega
  rw [← he]
  refine ⟨optimum (Nat.succ_pos d), ?_⟩
  rintro _ ⟨F,hF,rfl⟩
  exact lower F hF

theorem dimension_one : Universal (∅ : Finset (Test 1)) := by
  refine ⟨by simp, ?_⟩
  rintro M _ ⟨k,hk,he⟩
  have h := he (Set.mem_range_self (f := M) 0)
  simp [zeros, signs] at h
  apply (hk _).elim
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  split at h <;> simpa using h

end OMA.S_mo_115479.Tests
