import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R5

open Finset
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R5_H1_R1

/-- Perfect matching in a cubic incidence graph. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Sym2 (Fin n)))),
    (∀ t ∈ D, t.card = 3) →
    (∀ t ∈ D, ∀ x ∈ t, (D.filter fun u => x ∈ u).card = 3) →
    ∃ m : Finset (Sym2 (Fin n)) → Sym2 (Fin n),
      Set.InjOn m ↑D ∧ (∀ t ∈ D, m t ∈ t) ∧
      ∀ t ∈ D, ∀ x ∈ t, x ∈ D.image m

/-- Contract matched incidences and direct the other incidences from
blocks to points. Find an even directed cycle, given by its two alternating
sequences of points. Only a degree upper bound is needed in a closed family. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Sym2 (Fin n)))), D.Nonempty →
    (∀ t ∈ D, t.card = 3) →
    (∀ x, (D.filter fun u => x ∈ u).card ≤ 3) →
    (∀ s ∈ D, ∀ t ∈ D, s ≠ t → ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ t → e = f) →
    (∀ s ∈ D, ∀ t ∈ D, ∀ u ∈ D, s ≠ t → s ≠ u → t ≠ u →
      ∀ e ∈ s, e ∈ t → ∀ f ∈ s, f ∈ u → ∀ g ∈ t, g ∈ u → e ≠ f → e ≠ g → f ≠ g → False) →
    ∀ m : Finset (Sym2 (Fin n)) → Sym2 (Fin n),
      Set.InjOn m ↑D → (∀ t ∈ D, m t ∈ t) →
      (∀ t ∈ D, ∀ x ∈ t, x ∈ D.image m) →
      ∃ (k : ℕ) (_ : 0 < k) (a b : Fin k → Finset (Sym2 (Fin n))) (p : Equiv.Perm (Fin k)),
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
        ∀ i, a i ∈ D ∧ b i ∈ D ∧ m (b i) ∈ a i ∧ m (a (p i)) ∈ b i

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R5.H1 := by
  intro hall cycle n D _ size reg lin tri
  have deg : ∀ t ∈ D, ∀ x ∈ t, (D.filter fun u => x ∈ u).card = 3 := by
    intro t ht x hx
    exact reg x (mem_biUnion.mpr ⟨t, ht, mem_image.mpr ⟨x, hx, rfl⟩⟩)
  obtain ⟨m, inj, inc, cover⟩ := hall n D size deg
  let E := Sym2 (Fin n)
  let good (S : Finset E) (c : E → Bool) :=
    ∀ t ∈ D, m t ∈ S → ∃ x ∈ t, x ∈ S ∧ c (m t) ≠ c x
  let F := (D.image m).powerset.filter fun S => ∃ c, good S c
  have h0 : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨fun _ => false, fun _ _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F card ⟨∅, h0⟩
  obtain ⟨sub, c, hc⟩ := mem_filter.mp hS
  have extend (T : Finset E) (d : E → Bool) (st : S ⊂ T) (ts : T ⊆ D.image m)
      (agree : ∀ x ∈ S, d x = c x)
      (new : ∀ t ∈ D, m t ∈ T → m t ∉ S → ∃ x ∈ t, x ∈ T ∧ d (m t) ≠ d x) : False := by
    apply (not_lt_of_ge (hmax T (mem_filter.mpr ⟨mem_powerset.mpr ts, d, ?_⟩)))
      (card_lt_card st)
    intro t ht h
    by_cases hs : m t ∈ S
    · obtain ⟨x, hx, xs, ne⟩ := hc t ht hs
      exact ⟨x, hx, st.1 xs, by rwa [agree _ hs, agree _ xs]⟩
    exact new t ht h hs
  let R := D.filter fun t => m t ∉ S
  have closed (t : Finset E) (ht : t ∈ R) (x : E) (hx : x ∈ t) : x ∉ S := by
    obtain ⟨td, out⟩ := mem_filter.mp ht
    intro xs
    let d : E → Bool := fun y => if y ∈ S then c y else !c x
    apply extend (insert (m t) S) d (ssubset_insert out)
      (insert_subset (mem_image_of_mem m td) (mem_powerset.mp sub))
    · intro y hy
      simp [d, hy]
    intro u ud hu us
    have eq := inj ud td ((mem_insert.mp hu).resolve_right us)
    subst u
    exact ⟨x, hx, mem_insert_of_mem xs, by simp [d, out, xs]⟩
  refine ⟨c, ?_⟩
  intro t ht
  by_cases hs : m t ∈ S
  · obtain ⟨x, hx, _, ne⟩ := hc t ht hs
    exact ⟨m t, inc t ht, x, hx, ne⟩
  exfalso
  have rd : R ⊆ D := filter_subset _ _
  have cap (x : E) : (R.filter fun u => x ∈ u).card ≤ 3 := by
    by_cases h : (R.filter fun u => x ∈ u).Nonempty
    · obtain ⟨u, hu⟩ := h
      obtain ⟨ur, xu⟩ := mem_filter.mp hu
      exact (card_le_card (filter_subset_filter _ rd)).trans (deg u (rd ur) x xu).le
    simp [not_nonempty_iff_eq_empty.mp h]
  have cov (u : Finset E) (hu : u ∈ R) (x : E) (hx : x ∈ u) : x ∈ R.image m := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (cover u (rd hu) x hx)
    exact mem_image_of_mem m (mem_filter.mpr ⟨hv, closed u hu _ hx⟩)
  obtain ⟨k, hk, a, b, p, _, _, dis, h⟩ := cycle n R ⟨t, mem_filter.mpr ⟨ht, hs⟩⟩
    (fun u hu => size u (rd hu)) cap
    (fun u hu v hv => lin u (rd hu) v (rd hv))
    (fun u hu v hv w hw => tri u (rd hu) v (rd hv) w (rd hw))
    (m) (fun _ hu _ hv => inj (rd hu) (rd hv)) (fun u hu => inc u (rd hu)) cov
  let A := univ.image fun i => m (a i)
  let B := univ.image fun i => m (b i)
  let T := S ∪ (A ∪ B)
  let d : E → Bool := fun x => if x ∈ S then c x else decide (x ∈ A)
  have ha (i : Fin k) := mem_filter.mp (h i).1
  have hb (i : Fin k) := mem_filter.mp (h i).2.1
  have ma (i : Fin k) : m (a i) ∈ A := mem_image_of_mem _ (mem_univ i)
  have mb (i : Fin k) : m (b i) ∈ B := mem_image_of_mem _ (mem_univ i)
  have da (i : Fin k) : d (m (a i)) = true := by simp [d, (ha i).2, ma i]
  have db (i : Fin k) : d (m (b i)) = false := by
    have no : m (b i) ∉ A := by
      intro hm
      obtain ⟨j, _, eq⟩ := mem_image.mp hm
      exact dis j i (inj (ha j).1 (hb i).1 eq)
    simp [d, (hb i).2, no]
  apply extend T d
  · refine ⟨subset_union_left, fun rev => ?_⟩
    let i : Fin k := ⟨0, hk⟩
    exact (ha i).2 (rev (mem_union_right _ (mem_union_left _ (ma i))))
  · refine union_subset (mem_powerset.mp sub) (union_subset ?_ ?_)
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (ha i).1
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (hb i).1
  · intro x hx
    simp [d, hx]
  intro u ud hu us
  rcases mem_union.mp ((mem_union.mp hu).resolve_left us) with hA | hB
  · obtain ⟨i, _, eq⟩ := mem_image.mp hA
    have e := inj (ha i).1 ud eq
    subst u
    exact ⟨_, (h i).2.2.1, mem_union_right _ (mem_union_right _ (mb i)), by simp [da, db]⟩
  · obtain ⟨i, _, eq⟩ := mem_image.mp hB
    have e := inj (hb i).1 ud eq
    subst u
    exact ⟨_, (h i).2.2.2, mem_union_right _ (mem_union_left _ (ma (p i))), by simp [da, db]⟩

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R5_H1_R1
