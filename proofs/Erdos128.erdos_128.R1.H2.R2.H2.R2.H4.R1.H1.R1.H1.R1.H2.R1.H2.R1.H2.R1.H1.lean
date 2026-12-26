import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Count common neighbors outside the removed vertices. -/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G m hcap R S hI hRS
  let T := fun x : V => S.filter (G.Adj x)
  let A := Rᶜ \ S
  let B := (∑ x ∈ S, (G.neighborSet x).ncard) - R.card * S.card
  let C := fun u v : V => Rᶜ.filter fun x => G.Adj u x ∧ G.Adj v x
  have hdisj : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun x hxR hxS => ?_
    exact (hRS x hxR x hxS).ne rfl
  have hSsub : S ⊆ Rᶜ := fun _ hx => Finset.mem_compl.mpr fun hr =>
    Finset.disjoint_left.mp hdisj hr hx
  have hAcard : A.card = Fintype.card V - S.card - R.card := by
    change #(Rᶜ \ S) = _
    rw [Finset.card_sdiff_of_subset hSsub, Finset.card_compl, Nat.sub_sub, Nat.sub_sub,
      Nat.add_comm R.card S.card]
  have hd (x : V) :
      (∑ y : V, if G.Adj x y then 1 else 0 : ℕ) = (G.neighborSet x).ncard := by
    rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hsw (s : Finset V) (x : V) :
      (∑ u ∈ s, if G.Adj u x then 1 else 0 : ℕ) =
        #(s.filter (G.Adj x)) := by
    simp_rw [Finset.card_filter, G.adj_comm x]
  have hzero (x : V) (hx : x ∈ S) : #(T x) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro y hy hxy
    exact hI hx hy hxy.ne hxy
  have hroot (x : V) (hx : x ∈ R) : #(T x) = S.card := by
    have heq : T x = S := Finset.filter_eq_self.mpr fun y hy => hRS x hx y hy
    rw [heq]
  have hsumS : (∑ x ∈ S, #(T x)) = 0 := Finset.sum_eq_zero hzero
  have hsumR : (∑ x ∈ R, #(T x)) = R.card * S.card := by
    rw [Finset.sum_congr rfl hroot, Finset.sum_const_nat (fun _ _ => rfl)]
  have htotal : (∑ x : V, #(T x)) = ∑ x ∈ S, (G.neighborSet x).ncard := by
    simp only [T, ← hsw]
    rw [Finset.sum_comm]
    simp only [hd]
  have hB : (∑ x ∈ A, #(T x)) = B := by
    rw [← Finset.sum_add_sum_compl R, hsumR, ← Finset.sum_sdiff hSsub, hsumS, add_zero]
      at htotal
    change R.card * S.card + (∑ x ∈ A, #(T x)) = _ at htotal
    change _ = (∑ x ∈ S, (G.neighborSet x).ncard) - _
    omega
  have hf (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
      #(C u v) + R.card = (G.neighborSet u ∩ G.neighborSet v).ncard := by
    have hsplit : G.neighborSet u ∩ G.neighborSet v = (↑(C u v ∪ R) : Set V) := by
      ext x
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe,
        Finset.mem_union, C, Finset.mem_filter, Finset.mem_compl]
      by_cases hx : x ∈ R
      · simp [hx, (hRS x hx u hu).symm, (hRS x hx v hv).symm]
      · simp [hx]
    rw [hsplit, Set.ncard_coe_finset, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx hr =>
      Finset.mem_compl.mp (Finset.mem_filter.mp hx).1 hr
  have hform (u v : V) : #(C u v) =
      ∑ x ∈ Rᶜ, (if G.Adj u x then 1 else 0) * (if G.Adj v x then 1 else 0) := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;> simp [hu, hv]
  have hsq : (∑ x ∈ Rᶜ, #(T x)^2) = ∑ u ∈ S, ∑ v ∈ S, #(C u v) := by
    simp only [hform]
    simp_rw [Finset.sum_comm (s := S) (t := Rᶜ)]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [← Finset.mul_sum, hsw, ← Finset.sum_mul, hsw]
    rw [pow_two]
  have hrow (u : V) (hu : u ∈ S) :
      ∑ v ∈ S, #(C u v) ≤ #(C u u) + (m - R.card) * (S.card - 1) := by
    rw [← Finset.sum_erase_add S (fun v => #(C u v)) hu, add_comm #(C u u)]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _v ∈ S.erase u, (m - R.card) := by
        apply Finset.sum_le_sum
        intro v hv
        have hvS := Finset.mem_of_mem_erase hv
        have huv := Ne.symm (Finset.ne_of_mem_erase hv)
        have hcodeg := hcap u v huv (hI hu hvS huv)
        have hsplit := hf u v hu hvS
        omega
      _ = _ := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_erase_of_mem hu, mul_comm]
  have hdiags : (∑ u ∈ S, #(C u u)) = B := by
    have hdecomp : (∑ u ∈ S, (#(C u u) + R.card)) =
        ∑ u ∈ S, (G.neighborSet u).ncard := by
      apply Finset.sum_congr rfl
      intro u hu
      simpa only [Set.inter_self] using hf u u hu hu
    rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl),
      mul_comm S.card R.card] at hdecomp
    change _ = (∑ x ∈ S, (G.neighborSet x).ncard) - _
    omega
  have hbound : ∑ x ∈ Rᶜ, #(T x)^2 ≤ B + (m - R.card) * S.card * (S.card - 1) := by
    rw [hsq]
    calc
      _ ≤ ∑ u ∈ S, (#(C u u) + (m - R.card) * (S.card - 1)) := Finset.sum_le_sum hrow
      _ = _ := by
        rw [Finset.sum_add_distrib, hdiags, Finset.sum_const_nat (fun _ _ => rfl)]
        simp only [mul_left_comm S.card (m - R.card), ← mul_assoc]
  have hsub : A ⊆ Rᶜ := Finset.sdiff_subset
  have hsqA : ∑ x ∈ A, #(T x)^2 ≤ ∑ x ∈ Rᶜ, #(T x)^2 :=
    Finset.sum_le_sum_of_subset hsub
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) (fun x => #(T x))
  have hone : (∑ _x ∈ A, (1 : ℕ)) = A.card := by simp
  simp only [one_mul, one_pow, hone, hAcard, hB] at hcs
  refine ⟨hcs.trans (Nat.mul_le_mul_left _ (hsqA.trans hbound)), ?_⟩
  intro k
  have hint (t : ℕ) : 2 * k * t + t ≤ t ^ 2 + k * (k + 1) := by
    have h : 0 ≤ ((t : ℤ) - k) * ((t : ℤ) - k - 1) := by
      by_cases htk : t ≤ k
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have h' : 2 * (k : ℤ) * t + t ≤ (t : ℤ)^2 + k * (k + 1) := by
      nlinarith only [h]
    exact_mod_cast h'
  have hlin : (∑ x ∈ A, (2 * k * #(T x) + #(T x))) ≤
      ∑ x ∈ A, (#(T x)^2 + k * (k + 1)) :=
    Finset.sum_le_sum fun x _ => hint #(T x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB, Finset.sum_add_distrib,
    Finset.sum_const_nat (fun _ _ => rfl), hAcard] at hlin
  have hmoment := hsqA.trans hbound
  rw [mul_comm (Fintype.card V - S.card - R.card) (k * (k + 1))] at hlin
  change 2 * k * B ≤
    k * (k + 1) * (Fintype.card V - S.card - R.card) + (m - R.card) * S.card * (S.card - 1)
  omega
