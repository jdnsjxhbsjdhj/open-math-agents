import OMAReductions.R_Erdos64_erdos_64_R1_H1_R4_H2_R1

open Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R4_H2_R1.H1 := by
  intro n K inst deg
  let w := fun (c : Fin n → Bool) (u v : Fin n) =>
    if K.Adj u v ∧ (c v == c u) = false then 1 else 0
  let block := fun c (A B : Finset (Fin n)) => ∑ u ∈ A, ∑ v ∈ B, w c u v
  let score := fun c => block c univ univ
  obtain ⟨c, _, best⟩ := exists_max_image univ score univ_nonempty
  have splitScore (d : Fin n → Bool) (S : Finset (Fin n)) :
      score d = block d S S + block d S Sᶜ + (block d S Sᶜ + block d Sᶜ Sᶜ) := by
    have sym : block d Sᶜ S = block d S Sᶜ := by
      unfold block
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      unfold w
      by_cases a : K.Adj u v <;> cases d u <;> cases d v <;> simp [K.adj_comm v u, a]
    conv_rhs => rhs; lhs; rw [← sym]
    unfold score block
    simp only [← sum_add_distrib, sum_add_sum_compl]
  have boundary (S : Finset (Fin n)) :
      (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = true)).card) ≤
      (∑ u ∈ S, (((K.neighborFinset u) \ S).filter (fun v => (c v == c u) = false)).card) := by
    let d := fun u => if u ∈ S then !(c u) else c u
    have same (A : Finset (Fin n)) (h : ∀ u ∈ A, ∀ v ∈ A, u ∈ S ↔ v ∈ S) :
        block d A A = block c A A := by
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      by_cases hv' : v ∈ S <;> cases eu : c u <;> cases ev : c v <;>
        simp [w, d, h u hu v hv, hv', eu, ev]
    have bound := best d (mem_univ _)
    rw [splitScore d S, splitScore c S, same S (by grind),
      same Sᶜ (by simp only [mem_compl]; grind)] at bound
    have cross : block d S Sᶜ ≤ block c S Sᶜ := by omega
    have count (e : Fin n → Bool) (b : Bool)
        (h : ∀ u ∈ S, ∀ v ∈ Sᶜ, (e v == e u) = false ↔ (c v == c u) = b) :
        block e S Sᶜ = ∑ u ∈ S, (((K.neighborFinset u) \ S).filter
          (fun v => (c v == c u) = b)).card := by
      refine sum_congr rfl fun u hu => ?_
      unfold w
      rw [sum_boole]
      apply congrArg Finset.card
      ext v
      by_cases hv : v ∈ S
      · simp [hv]
      · simp only [mem_filter, h u hu v (mem_compl.mpr hv), mem_sdiff,
          mem_neighborFinset, mem_compl]
        tauto
    rw [count d true (by
      intro u hu v hv
      cases eu : c u <;> cases ev : c v <;> simp [d, hu, mem_compl.mp hv, eu, ev]),
      count c false (by simp)] at cross
    exact cross
  refine ⟨c, ?_, boundary⟩
  intro u
  have h := boundary {u}
  have eq : K.neighborFinset u \ {u} = K.neighborFinset u := by
    ext v
    simp only [mem_sdiff, mem_singleton, mem_neighborFinset]
    exact and_iff_left_of_imp fun a => a.ne.symm
  rw [sum_singleton, sum_singleton, eq] at h
  have total := card_filter_add_card_filter_not (s := K.neighborFinset u) (fun v => c v = c u)
  rw [card_neighborFinset_eq_degree, deg] at total
  simp at h
  omega
