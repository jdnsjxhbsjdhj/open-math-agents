import OMAReductions.R_Conway99Graph_conway99Graph_R2

-- The common neighbor of an edge determines the only possible third vertex.
-- For each fixed starting vertex, count length-two walks by their endpoints.
open SimpleGraph Conway99Graph Finset
namespace Tight99

private abbrev V := Fin 99
private noncomputable def cn (G : SimpleGraph V) (x y : V) :=
  (G.neighborSet x ∩ G.neighborSet y).ncard

private lemma triangles (G : SimpleGraph V) (hl : ∀ x y, G.Adj x y → cn G x y = 1) :
    G.LocallyLinear := by
  classical
  have third : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z ∧
      ∀ a, G.Adj x a → G.Adj y a → a = z := by
    intro x y h
    obtain ⟨z, he⟩ := Set.ncard_eq_one.mp (hl x y h)
    have hz : z ∈ G.neighborSet x ∩ G.neighborSet y := by rw [he]; exact Set.mem_singleton z
    refine ⟨z, hz.1, hz.2, ?_⟩
    intro a ha hb
    have hh : a ∈ G.neighborSet x ∩ G.neighborSet y := ⟨ha, hb⟩
    rw [he] at hh
    exact hh
  constructor
  · intro s hs t ht hst x hx y hy
    change G.IsNClique 3 s at hs
    change G.IsNClique 3 t at ht
    by_contra hne
    have he := hs.1 hx.1 hy.1 hne
    obtain ⟨z, hxz, hyz, hu⟩ := third x y he
    have heq : ∀ r : Finset V, G.IsNClique 3 r → x ∈ r → y ∈ r → r = {x,y,z} := by
      intro r hr hrx hry
      apply eq_of_subset_of_card_le
      · intro a ha
        by_cases hxa : x = a
        · simp [← hxa]
        by_cases hya : y = a
        · simp [← hya]
        have := hu a (hr.1 hrx ha hxa) (hr.1 hry ha hya)
        simp [this]
      · simp [hr.2, hne, hxz.ne, hyz.ne]
    exact hst ((heq s hs hx.1 hy.1).trans (heq t ht hx.2 hy.2).symm)
  · intro x y hxy
    obtain ⟨z, hxz, hyz, _⟩ := third x y hxy
    refine ⟨{x,y,z}, ⟨?_, by simp [hxy.ne, hxz.ne, hyz.ne]⟩, by simp, by simp⟩
    intro a ha b hb hab
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact (hab rfl).elim
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact (hab rfl).elim

private lemma total_tight {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (hl : ∀ i, f i ≤ g i) (he : ∑ i ∈ s, f i = ∑ i ∈ s, g i) (i : ι) (hi : i ∈ s) :
    f i = g i := by
  have hmono : ∀ t : Finset ι, ∑ j ∈ t, f j ≤ ∑ j ∈ t, g j := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact Nat.add_le_add (hl a) ih
  rw [← add_sum_erase _ f hi, ← add_sum_erase _ g hi] at he
  have := hmono (s.erase i)
  have := hl i
  omega

private lemma indicator_sum (P : V → Prop) [DecidablePred P] :
    (∑ i, if P i then 1 else 0 : ℕ) = {i | P i}.ncard := by
  have he : {i | P i} = (↑(univ.filter P) : Set V) := by ext; simp
  rw [he, Set.ncard_coe_finset, ← sum_filter]
  simp

private lemma walk_sum (G : SimpleGraph V) (hr : ∀ x, (G.neighborSet x).ncard = 14)
    (x : V) : ∑ y, cn G x y = 196 := by
  classical
  have hs : ∀ y, cn G x y = ∑ z, if G.Adj x z ∧ G.Adj y z then 1 else 0 := by
    intro y
    exact (indicator_sum (fun z => G.Adj x z ∧ G.Adj y z)).symm
  simp_rw [hs]
  rw [sum_comm]
  have hi : ∀ z, (∑ y, if G.Adj x z ∧ G.Adj y z then 1 else 0 : ℕ) =
      if G.Adj x z then 14 else 0 := by
    intro z
    by_cases h : G.Adj x z
    · simp only [h, true_and, if_true]
      simp_rw [G.adj_comm _ z]
      exact (indicator_sum (G.Adj z)).trans (hr z)
    · simp [h]
  simp_rw [hi]
  rw [← sum_filter, sum_const, smul_eq_mul]
  have hc : (univ.filter (G.Adj x)).card = 14 := by
    have hh := (indicator_sum (G.Adj x)).trans (hr x)
    rw [← sum_filter] at hh
    simpa using hh
  rw [hc]

private theorem tight (G : SimpleGraph V) (hr : ∀ x, (G.neighborSet x).ncard = 14)
    (hl : ∀ x y, G.Adj x y → cn G x y = 1)
    (hm : ∀ x y, x ≠ y → ¬ G.Adj x y → cn G x y ≤ 2) : NonEdgesAreDiagonals G := by
  classical
  intro x y hxy hno
  let f := fun z => cn G x z + if G.Adj x z then 1 else 0
  let g := fun z => 2 + if x = z then 12 else 0
  have le : ∀ z, f z ≤ g z := by
    intro z
    by_cases he : x = z
    · subst z
      simp [f, g, cn, hr]
    by_cases ha : G.Adj x z
    · simp [f, g, he, ha, hl x z ha]
    · simpa [f, g, he, ha] using hm x z he ha
  have eq : ∑ z, f z = ∑ z, g z := by
    have hd : (∑ z, if G.Adj x z then 1 else 0 : ℕ) = 14 :=
      (indicator_sum (G.Adj x)).trans (hr x)
    unfold f g
    rw [sum_add_distrib, sum_add_distrib, hd, walk_sum G hr]
    simp [V]
  have hh := total_tight univ f g le eq y (mem_univ _)
  simpa [f, g, hxy, hno, cn] using hh

end Tight99

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R2.H2 := by
  intro G hr hl hm
  exact ⟨Tight99.triangles G hl, Tight99.tight G hr hl hm⟩
