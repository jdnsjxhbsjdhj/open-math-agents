import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1

section

open Finset OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [DecidableEq G] (a : ι → G) (s : Finset ι)

-- Include the empty sum in the induction.
private def sums : Finset G :=
  s.powerset.image fun t => ∑ i ∈ t, a i

private def free : Prop :=
  ∀ t : Finset ι, t.Nonempty → ∑ i ∈ t, a i ≠ 0

private lemma mem_sums {x : G} : x ∈ sums a s ↔ ∃ t ⊆ s, ∑ i ∈ t, a i = x := by
  simp [sums]

private lemma empty_sum : 0 ∈ sums a s :=
  (mem_sums a s).2 ⟨∅, by simp⟩

-- Only the full index set gives the total sum.
private lemma below (hf : free a) {t : Finset ι} (ht : t ⊂ s) :
    ∑ i ∈ t, a i ∈ (sums a s).erase (∑ i ∈ s, a i) :=
  mem_erase.2 ⟨fun h => hf _ (sdiff_nonempty.2 ht.2) (right_eq_add.1 (h.trans (sum_sdiff ht.1).symm)),
    (mem_sums a s).2 ⟨t, ht.1, rfl⟩⟩

private lemma drop_one (hf : free a) {i : ι} (hi : i ∈ s) :
    sums a (s.erase i) ⊆ (sums a s).erase (∑ i ∈ s, a i) :=
  image_subset_iff.2 fun t ht => below a s hf ((mem_powerset.1 ht).trans_ssubset (erase_ssubset hi))

private lemma include_one (hf : free a) {i : ι} (hi : i ∈ s) :
    (sums a (s.erase i)).image (· + a i) ⊆ (sums a s).erase 0 :=
  image_subset_iff.2 fun x hx => by
    obtain ⟨t, ht, rfl⟩ := (mem_sums a _).1 hx
    obtain ⟨hts, hit⟩ := subset_erase.1 ht
    rw [add_comm, ← sum_insert hit]
    exact mem_erase.2 ⟨hf _ (insert_nonempty _ _), (mem_sums a s).2 ⟨_, insert_subset hi hts, rfl⟩⟩

private lemma basic (hf : free a) : #s + 1 ≤ #(sums a s) :=
  s.strongInductionOn fun s ih => by
    obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
    · simp [sums]
    exact (card_erase_add_one hi ▸ ih _ (erase_ssubset hi)).trans_lt
      ((card_le_card (drop_one a s hf hi)).trans_lt (card_erase_lt_of_mem ((mem_sums a s).2 ⟨s, by simp⟩)))

-- If every deletion costs just one sum, the proper sums translate to the
-- nonempty sums by every term. The difference of any two terms is a period.
private lemma tight (hf : free a) (ht : ∀ i ∈ s, #(sums a s) ≤ #(sums a (s.erase i)) + 1)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) : a i = a j := by
  let A := (sums a s).erase (∑ i ∈ s, a i)
  have shift (k) (hk : k ∈ s) : A.image (· + a k) = (sums a s).erase 0 := by
    have := ht k hk
    have : sums a (s.erase k) = A := eq_of_subset_of_card_le (drop_one a s hf hk)
      ((card_erase_of_mem ((mem_sums a s).2 ⟨s, by simp⟩)).trans_le (by omega))
    rw [← this]
    exact eq_of_subset_of_card_le (include_one a s hf hk) (by
      rw [card_erase_of_mem (empty_sum a s), card_image_of_injective _ (add_left_injective _)]
      omega)
  have step (x) (hx : x ∈ A) : x + a i - a j ∈ A := by
    obtain ⟨y, hy, he⟩ := mem_image.1 (shift j hj ▸ shift i hi ▸ mem_image_of_mem (· + a i) hx)
    simpa [← he] using hy
  obtain ⟨t, hts, he⟩ := (mem_sums a s).1 (mem_erase.1 (zero_add (a i) ▸ step 0
    (mem_erase.2 ⟨(hf s ⟨i, hi⟩).symm, empty_sum a s⟩))).2
  obtain rfl | hne := t.eq_empty_or_nonempty
  · simpa [sub_eq_zero] using he.symm
  have := step _ (below a s hf (sdiff_ssubset hts hne))
  rw [add_sub_assoc, ← he, sum_sdiff hts] at this
  exact (notMem_erase _ _ this).elim

-- Small growth forces containment in a cyclic subgroup.
private lemma growth {n : ℕ} (a : ι → ZMod n × ZMod n) (hf : free a) :
    2 * #s ≤ #(sums a s) ∨ ∃ g, ∀ i ∈ s, a i ∈ ZMod n ∙ g :=
  s.strongInductionOn fun s ih => by
    by_cases ht : ∀ i ∈ s, #(sums a s) ≤ #(sums a (s.erase i)) + 1
    · obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
      · simp
      exact .inr ⟨a i, fun j hj => tight a s hf ht hi hj ▸ Submodule.mem_span_singleton_self _⟩
    obtain ⟨i, hi, hlt⟩ := not_forall₂.1 ht
    have := card_erase_add_one hi
    obtain h | ⟨g, h⟩ := ih _ (erase_ssubset hi)
    · left
      omega
    by_cases hi' : a i ∈ ZMod n ∙ g
    · exact .inr ⟨g, fun j hj => if hji : j = i then hji ▸ hi' else h j (mem_erase.2 ⟨hji, hj⟩)⟩
    -- Removing i leaves sums in a subgroup, disjoint from its translate by a i.
    left
    have hB : ∀ x ∈ sums a (s.erase i), x ∈ ZMod n ∙ g := fun x hx => by
      obtain ⟨t, ht, rfl⟩ := (mem_sums a _).1 hx
      exact sum_mem fun j hj => h j (ht hj)
    have := card_le_card (union_subset ((drop_one a s hf hi).trans (erase_subset _ _))
      ((include_one a s hf hi).trans (erase_subset _ _)))
    rw [card_union_of_disjoint (disjoint_left.2 fun x hx hy => ?_),
      card_image_of_injective _ (add_left_injective _)] at this
    · have := basic a (s.erase i) hf
      omega
    obtain ⟨y, hz, rfl⟩ := mem_image.1 hy
    exact hi' (by simpa using sub_mem (hB _ hx) (hB _ hz))

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1.H1 := by
  intro n hn a h0
  have : sums a univ ⊆ insert 0 (subseqSums a) := image_subset_iff.2 fun t _ =>
    mem_insert.2 (t.eq_empty_or_nonempty.imp (fun h => by simp [h]) fun h =>
      mem_image_of_mem _ (by simp [h]))
  have := (card_le_card this).trans (card_insert_le _ _)
  have := card_fin (n - 1 + 1)
  simp [subseqSums] at h0
  obtain h | ⟨g, h⟩ := growth univ a h0
  · omega
  have : NeZero n := ⟨by omega⟩
  have : sums a univ ⊆ (univ : Finset (ZMod n)).image (· • g) := image_subset_iff.2 fun t _ => by
    simpa [Submodule.mem_span_singleton] using sum_mem (t := t) fun i _ => h i (mem_univ _)
  have := ((card_le_card this).trans card_image_le).trans_eq (ZMod.card n)
  have := basic a univ h0
  omega

end
