import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Minimize retained edges among the bipartite sets that maximize size and secondary weight. -/

open Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G A B w
  dsimp only
  intro hA hB hAB hnot4
  let mass (v : V → ℕ) (P : Set V) : ℕ := ∑ x ∈ P.toFinite.toFinset,v x
  let liftWeight (v : V → ℕ) (x : V) := (1 + ∑ y,v y) + v x
  have massUnion (v : V → ℕ) (P M : Set V) (h : Disjoint P M) :
      mass v (P ∪ M) = mass v P + mass v M := by
    unfold mass
    rw [show (P ∪ M).toFinite.toFinset = P.toFinite.toFinset ∪ M.toFinite.toFinset by
      ext x
      simp]
    apply Finset.sum_union
    simpa only [Finset.disjoint_left, Set.Finite.mem_toFinset] using Set.disjoint_left.mp h
  let k := 1 + ∑ x,w x
  have hmass (S : Set V) : mass (liftWeight w) S = S.ncard * k + mass w S := by
    simp [mass, liftWeight, k, Finset.sum_add_distrib, Set.ncard_eq_toFinset_card S S.toFinite]
  have hbound (S : Set V) : mass w S < k := by
    have hh : mass w S ≤ ∑ x,w x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    dsimp [k]
    omega
  have hmono {P M : Set V} (h : mass (liftWeight w) P ≤ mass (liftWeight w) M) :
      P.ncard ≤ M.ncard := by
    by_contra! hgt
    have hstep := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hstep
    rw [hmass, hmass] at h
    have := hbound M
    omega
  let F := {p : Set V × Set V | G.IsIndepSet p.1 ∧ G.IsIndepSet p.2 ∧ Disjoint p.1 p.2}
  have hbase : (A, B) ∈ F := ⟨hA, hB, hAB⟩
  let score (p : Set V × Set V) :=
    mass (liftWeight w) p.1 + mass (liftWeight w) p.2
  let edges (p : Set V × Set V) := (G.induce (p.1 ∪ p.2)).edgeSet.ncard
  obtain ⟨best, hbest, hmax⟩ := Finset.exists_max_image F.toFinset score
    ⟨(A, B), Set.mem_toFinset.mpr hbase⟩
  let winners := F.toFinset.filter (fun p => score p = score best)
  obtain ⟨⟨I, K⟩, hIK, hmin⟩ := Finset.exists_min_image winners edges
    ⟨best, Finset.mem_filter.mpr ⟨hbest, rfl⟩⟩
  obtain ⟨hfeasible, hscore⟩ := Finset.mem_filter.mp hIK
  obtain ⟨hI, hK, hd⟩ := Set.mem_toFinset.mp hfeasible
  have hweight (P Q : Set V) (hP : G.IsIndepSet P) (hQ : G.IsIndepSet Q)
      (hPQ : Disjoint P Q) :
      mass (liftWeight w) P + mass (liftWeight w) Q ≤ mass (liftWeight w) I + mass (liftWeight w) K := by
    change score (P, Q) ≤ score (I, K)
    rw [hscore]
    exact hmax (P, Q) (Set.mem_toFinset.mpr (show (P, Q) ∈ F from ⟨hP, hQ, hPQ⟩))
  have hsparse (P Q : Set V) (hP : G.IsIndepSet P) (hQ : G.IsIndepSet Q)
      (hPQ : Disjoint P Q)
      (heq : mass (liftWeight w) P + mass (liftWeight w) Q =
        mass (liftWeight w) I + mass (liftWeight w) K) :
      edges (I, K) ≤ edges (P, Q) := by
    change score (P, Q) = score (I, K) at heq
    apply hmin
    exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr
      (show (P, Q) ∈ F from ⟨hP, hQ, hPQ⟩), heq.trans hscore⟩
  have hopt (P Q : Set V) (hP : G.IsIndepSet P) (hQ : G.IsIndepSet Q)
      (hPQ : Disjoint P Q) : P.ncard + Q.ncard ≤ I.ncard + K.ncard := by
    rw [← Set.ncard_union_eq hPQ, ← Set.ncard_union_eq hd]
    apply hmono
    rw [massUnion _ _ _ hPQ, massUnion _ _ _ hd]
    exact hweight P Q hP hQ hPQ
  let T := (I ∪ K)ᶜ
  refine ⟨I, K, hI, hK, hd, hopt A B hA hB hAB, ?_, hopt, hweight, hsparse⟩
  intro ⟨c⟩
  apply hnot4
  have inT (x : V) (ha : x ∉ I) (hb : x ∉ K) : x ∈ T := fun hx =>
    hx.elim ha hb
  let f (x : V) : Fin 4 :=
    if ha : x ∈ I then 0 else if hb : x ∈ K then 1 else
    Fin.natAdd 2 (c ⟨x, inT x ha hb⟩)
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y hxy heq
  have hv := congrArg Fin.val heq
  by_cases hxA : x ∈ I
  · by_cases hyA : y ∈ I
    · exact hI hxA hyA hxy.ne hxy
    · by_cases hyB : y ∈ K
      · simp [f, hxA, hyA, hyB] at hv
      · simp [f, hxA, hyA, hyB, Fin.natAdd] at hv
        omega
  · by_cases hxB : x ∈ K
    · by_cases hyA : y ∈ I
      · simp [f, hxA, hxB, hyA] at hv
      · by_cases hyB : y ∈ K
        · exact hK hxB hyB hxy.ne hxy
        · simp [f, hxA, hxB, hyA, hyB, Fin.natAdd] at hv
          omega
    · by_cases hyA : y ∈ I
      · simp [f, hxA, hxB, hyA, Fin.natAdd] at hv
      · by_cases hyB : y ∈ K
        · simp [f, hxA, hxB, hyA, hyB, Fin.natAdd] at hv
          omega
        · have he : (G.induce T).Adj ⟨x, inT x hxA hxB⟩ ⟨y, inT y hyA hyB⟩ := hxy
          apply c.valid he
          apply Fin.ext
          simp only [f, hxA, hxB, hyA, hyB, dite_false, Fin.natAdd] at hv
          omega
