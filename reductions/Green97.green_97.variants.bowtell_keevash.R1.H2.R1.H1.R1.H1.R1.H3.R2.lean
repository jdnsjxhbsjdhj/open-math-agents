import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Montgomery Bipartite-Matching and Bounded-Choice Zero-Sum Slot Absorber Reduction for
`OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1.H3`.

Splits the signed-matching absorber extension of an arbitrary shell `V` (size `v = n / L^60`)
to a zero-defect absorber `B` (size `s = n / L^50`) into two decoupled components:

- `H1`: Pure graph-theoretic existence of a bounded-degree robustly matchable bipartite graph
  on `Fin (3 * v)` absorbing any deletion `S` of size `t <= 3 * k <= v / 100` from the first `v`
  vertices onto the canonical prefix `Fin (3 * v - t)`.
- `H2`: Bounded-choice zero-sum slot absorber: for any `m <= 13 * v` slots with at most `D`
  options per slot inside an equal-size universe `A` (`|A| <= 13 * v`), there is an extension
  `B >= A` of size `s = n / L^50` such that `(B \ A) u im(sel)` admits a perfect toroidal
  matching for every pairwise-disjoint zero-sum selection `sel`.

In `main`, we expand `V` with `2 * v` auxiliary vertices `X0`, `3 * k` disjoint real toroidal
edges `e_j`, `9 * v` disjoint dummy coordinates per part (splitting each bipartite vertex into
four single-coordinate slots so degree stays `<= C + 1`), and a balancing 3-tuple `W0` making
`Phi(A) = 0`. Applying `H1` in each part and `H2` to the resulting `12 * v + 3` slots yields
a perfect toroidal matching on `B \ S` for every zero-sum deletion `S <= V` of size `<= 3 * k`.
-/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2

open Filter Topology Finset Green97
open scoped BigOperators

/- Helper lemmas for `main` -/

private lemma fin_to_zmod_injective (n : ℕ) :
    Function.Injective (fun x : Fin n ↦ (x.val : ZMod n)) := by
  intro a b h
  have hne : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (Nat.zero_le a.val |>.trans_lt a.isLt)⟩
  have h1 : (a.val : ZMod n).val = a.val := ZMod.val_natCast_of_lt a.isLt
  have h2 : (b.val : ZMod n).val = b.val := ZMod.val_natCast_of_lt b.isLt
  exact Fin.ext (by rw [← h1, ← h2]; exact congrArg ZMod.val h)

private lemma zmod_to_fin (n : ℕ) [NeZero n] (z : ZMod n) :
    ∃ x : Fin n, (x.val : ZMod n) = z := by
  refine ⟨⟨z.val, ZMod.val_lt z⟩, ?_⟩
  simp

private lemma odd_two_mul_inv (n : ℕ) (hodd : Odd n) :
    ∃ inv2 : ZMod n, (2 : ZMod n) * inv2 = 1 := by
  rcases hodd with ⟨t, rfl⟩
  refine ⟨((t + 1 : ℕ) : ZMod (2 * t + 1)), ?_⟩
  have h : (2 : ℕ) * (t + 1) = (2 * t + 1) + 1 := by omega
  have hcast : ((2 * (t + 1) : ℕ) : ZMod (2 * t + 1)) = ((2 * t + 1 + 1 : ℕ) : ZMod (2 * t + 1)) :=
    congrArg Nat.cast h
  have hzero : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self (2 * t + 1)
  push_cast at hcast hzero ⊢
  rw [hzero, zero_add] at hcast
  exact hcast

private lemma mul_two_injective {n : ℕ} (hodd : Odd n) :
    Function.Injective (fun x : ZMod n ↦ (2 : ZMod n) * x) := by
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  intro x y h
  have h' := congrArg (fun z ↦ i2 * z) h
  have h1 : i2 * ((2 : ZMod n) * x) = x := by
    rw [← mul_assoc, mul_comm i2 2, hi2, one_mul]
  have h2 : i2 * ((2 : ZMod n) * y) = y := by
    rw [← mul_assoc, mul_comm i2 2, hi2, one_mul]
  rwa [h1, h2] at h'

private lemma exists_avoid_three_fin {n : ℕ} (_hodd : Odd n)
    (A : Finset (Fin n)) (B C : Finset (ZMod n))
    (fB fC : Fin n → ZMod n) (hfB : Function.Injective fB) (hfC : Function.Injective fC)
    (hcard : A.card + B.card + C.card < n) :
    ∃ x : Fin n, x ∉ A ∧ fB x ∉ B ∧ fC x ∉ C := by
  classical
  let badB := univ.filter fun x : Fin n ↦ fB x ∈ B
  let badC := univ.filter fun x : Fin n ↦ fC x ∈ C
  have hbadB : badB.card ≤ B.card := by
    have hsub : badB.image fB ⊆ B := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    calc badB.card = (badB.image fB).card := (Finset.card_image_of_injective _ hfB).symm
      _ ≤ B.card := Finset.card_le_card hsub
  have hbadC : badC.card ≤ C.card := by
    have hsub : badC.image fC ⊆ C := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    calc badC.card = (badC.image fC).card := (Finset.card_image_of_injective _ hfC).symm
      _ ≤ C.card := Finset.card_le_card hsub
  have hunion : (A ∪ badB ∪ badC).card < (univ : Finset (Fin n)).card := by
    have h1 := Finset.card_union_le (A ∪ badB) badC
    have h2 := Finset.card_union_le A badB
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : (univ \ (A ∪ badB ∪ badC)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (univ : Finset (Fin n)) ⊆ A ∪ badB ∪ badC := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hunion)
  rcases hne with ⟨x, hx⟩
  have hnot := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_union, not_or, badB, badC, Finset.mem_filter, Finset.mem_univ,
    true_and] at hnot
  exact ⟨x, hnot.1.1, hnot.1.2, hnot.2⟩

private lemma exists_avoid_five_fin {n : ℕ}
    (A : Finset (Fin n)) (B C D E : Finset (ZMod n))
    (fB fC fD fE : Fin n → ZMod n)
    (hfB : Function.Injective fB) (hfC : Function.Injective fC)
    (hfD : Function.Injective fD) (hfE : Function.Injective fE)
    (hcard : A.card + B.card + C.card + D.card + E.card < n) :
    ∃ x : Fin n, x ∉ A ∧ fB x ∉ B ∧ fC x ∉ C ∧ fD x ∉ D ∧ fE x ∉ E := by
  classical
  let badB := univ.filter fun x : Fin n ↦ fB x ∈ B
  let badC := univ.filter fun x : Fin n ↦ fC x ∈ C
  let badD := univ.filter fun x : Fin n ↦ fD x ∈ D
  let badE := univ.filter fun x : Fin n ↦ fE x ∈ E
  have hle : ∀ (S : Finset (ZMod n)) (f : Fin n → ZMod n), Function.Injective f →
      (univ.filter fun x : Fin n ↦ f x ∈ S).card ≤ S.card := by
    intro S f hf
    have hsub : (univ.filter fun x : Fin n ↦ f x ∈ S).image f ⊆ S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    calc (univ.filter fun x : Fin n ↦ f x ∈ S).card
        = ((univ.filter fun x : Fin n ↦ f x ∈ S).image f).card :=
          (Finset.card_image_of_injective _ hf).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hunion : (A ∪ badB ∪ badC ∪ badD ∪ badE).card < (univ : Finset (Fin n)).card := by
    have h1 := Finset.card_union_le (A ∪ badB ∪ badC ∪ badD) badE
    have h2 := Finset.card_union_le (A ∪ badB ∪ badC) badD
    have h3 := Finset.card_union_le (A ∪ badB) badC
    have h4 := Finset.card_union_le A badB
    have hb : badB.card ≤ B.card := hle B fB hfB
    have hc : badC.card ≤ C.card := hle C fC hfC
    have hd : badD.card ≤ D.card := hle D fD hfD
    have he : badE.card ≤ E.card := hle E fE hfE
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : (univ \ (A ∪ badB ∪ badC ∪ badD ∪ badE)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact absurd (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      (not_le_of_gt hunion)
  rcases hne with ⟨x, hx⟩
  have hnot := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_union, not_or, badB, badC, badD, badE, Finset.mem_filter,
    Finset.mem_univ, true_and] at hnot
  exact ⟨x, hnot.1.1.1.1, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hnot.2⟩

private lemma exists_disjoint_card {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α) (m : ℕ) (hm : F.card + m ≤ Fintype.card α) :
    ∃ X : Finset α, Disjoint F X ∧ X.card = m := by
  have hsd : m ≤ (univ \ F).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  rcases Finset.exists_subset_card_eq hsd with ⟨X, hXsub, hXcard⟩
  refine ⟨X, ?_, hXcard⟩
  rw [Finset.disjoint_left]
  intro x hxF hxX
  exact (Finset.mem_sdiff.mp (hXsub hxX)).2 hxF

private lemma exists_disjoint_edges {n : ℕ} (hodd : Odd n) :
    ∀ (t : ℕ) (FR FC : Finset (Fin n)) (FM FP : Finset (ZMod n)),
      FR.card + t ≤ n → FC.card + FM.card + FP.card + 3 * t < n →
      ∃ e : Fin t → Fin n × Fin n,
        let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
        let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
        (∀ i j : Fin t, i ≠ j →
          (e i).1 ≠ (e j).1 ∧ (e i).2 ≠ (e j).2 ∧ dm (e i) ≠ dm (e j) ∧ dp (e i) ≠ dp (e j)) ∧
        (∀ i : Fin t, (e i).1 ∉ FR ∧ (e i).2 ∉ FC ∧ dm (e i) ∉ FM ∧ dp (e i) ∉ FP) := by
  intro t
  induction t with
  | zero =>
    intro FR FC FM FP _ _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    intro FR FC FM FP hR hCMP
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    have hR1 : FR.card < n := by omega
    have hneR : (univ \ FR).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    rcases hneR with ⟨r0, hr0⟩
    have hr0_not : r0 ∉ FR := (Finset.mem_sdiff.mp hr0).2
    have hfin_inj := fin_to_zmod_injective n
    have hdm_inj : Function.Injective (fun c : Fin n ↦ dm (r0, c)) := by
      intro c1 c2 h
      simp only [dm] at h
      exact hfin_inj (sub_left_inj.mp h)
    have hdp_inj : Function.Injective (fun c : Fin n ↦ dp (r0, c)) := by
      intro c1 c2 h
      simp only [dp] at h
      exact hfin_inj (add_right_cancel h)
    rcases exists_avoid_three_fin hodd FC FM FP (fun c ↦ dm (r0, c)) (fun c ↦ dp (r0, c))
      hdm_inj hdp_inj (by omega) with ⟨c0, hc0, hm0, hu0⟩
    have hR' : (insert r0 FR).card + t ≤ n := by
      have := Finset.card_insert_le r0 FR; omega
    have hCMP' : (insert c0 FC).card + (insert (dm (r0, c0)) FM).card +
        (insert (dp (r0, c0)) FP).card + 3 * t < n := by
      have := Finset.card_insert_le c0 FC
      have := Finset.card_insert_le (dm (r0, c0)) FM
      have := Finset.card_insert_le (dp (r0, c0)) FP
      omega
    rcases ih (insert r0 FR) (insert c0 FC) (insert (dm (r0, c0)) FM) (insert (dp (r0, c0)) FP)
      hR' hCMP' with ⟨e, he_disj, he_av⟩
    refine ⟨Fin.cons (r0, c0) e, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
      · exact absurd rfl hij
      · have hav := he_av j'
        simp only [Fin.cons_zero, Fin.cons_succ, Finset.mem_insert, not_or] at hav ⊢
        exact ⟨Ne.symm hav.1.1, Ne.symm hav.2.1.1, Ne.symm hav.2.2.1.1, Ne.symm hav.2.2.2.1⟩
      · have hav := he_av i'
        simp only [Fin.cons_zero, Fin.cons_succ, Finset.mem_insert, not_or] at hav ⊢
        exact ⟨hav.1.1, hav.2.1.1, hav.2.2.1.1, hav.2.2.2.1⟩
      · simp only [Fin.cons_succ]
        exact he_disj i' j' (fun h ↦ hij (congrArg Fin.succ h))
    · intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.cons_zero]
        exact ⟨hr0_not, hc0, hm0, hu0⟩
      · have hav := he_av i'
        simp only [Fin.cons_succ, Finset.mem_insert, not_or] at hav ⊢
        exact ⟨hav.1.2, hav.2.1.2, hav.2.2.1.2, hav.2.2.2.2⟩

private lemma exists_phi_triple {n : ℕ} (hodd : Odd n)
    (FR FC : Finset (Fin n)) (FM FP : Finset (ZMod n))
    (target : ZMod n × ZMod n × ZMod n)
    (hcard : FR.card + FC.card + 2 * FM.card + FP.card + 10 < n) :
    ∃ w : Fin 3 → Fin n × Fin n × ZMod n × ZMod n,
      (∀ i j : Fin 3, i ≠ j →
        (w i).1 ≠ (w j).1 ∧ (w i).2.1 ≠ (w j).2.1 ∧
        (w i).2.2.1 ≠ (w j).2.2.1 ∧ (w i).2.2.2 ≠ (w j).2.2.2) ∧
      (∀ i : Fin 3, (w i).1 ∉ FR ∧ (w i).2.1 ∉ FC ∧ (w i).2.2.1 ∉ FM ∧ (w i).2.2.2 ∉ FP) ∧
      (∑ i : Fin 3, (w i).2.2.1) - ((∑ i : Fin 3, ((w i).2.1.val : ZMod n)) -
        (∑ i : Fin 3, ((w i).1.val : ZMod n))) = target.1 ∧
      (∑ i : Fin 3, (w i).2.2.2) - ((∑ i : Fin 3, ((w i).2.1.val : ZMod n)) +
        (∑ i : Fin 3, ((w i).1.val : ZMod n))) = target.2.1 ∧
      (∑ i : Fin 3, (w i).2.2.1 ^ 2) + (∑ i : Fin 3, (w i).2.2.2 ^ 2) -
        2 * ((∑ i : Fin 3, ((w i).1.val : ZMod n) ^ 2) +
          (∑ i : Fin 3, ((w i).2.1.val : ZMod n) ^ 2)) = target.2.2 := by
  classical
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn_pos⟩
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  have hfin_inj := fin_to_zmod_injective n
  have h2_inj := mul_two_injective hodd
  let a := target.1
  let b := target.2.1
  let d := target.2.2
  let a1 : ZMod n := a - 1
  let b1 : ZMod n := b - 1
  -- Pick r1 not in FR
  have hneR1 : (univ \ FR).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  rcases hneR1 with ⟨r1, hr1_mem⟩
  have hr1 : r1 ∉ FR := (Finset.mem_sdiff.mp hr1_mem).2
  -- Pick c1 avoiding FC, FM (via c - r1 + a1), FP (via c + r1 + b1)
  rcases exists_avoid_three_fin hodd FC FM FP
    (fun c : Fin n ↦ (c.val : ZMod n) - (r1.val : ZMod n) + a1)
    (fun c : Fin n ↦ (c.val : ZMod n) + (r1.val : ZMod n) + b1)
    (fun x y h ↦ hfin_inj (sub_left_inj.mp (add_right_cancel h)))
    (fun x y h ↦ hfin_inj (add_right_cancel (add_right_cancel h)))
    (by omega) with ⟨c1, hc1, hm1, hu1⟩
  let m1 : ZMod n := (c1.val : ZMod n) - (r1.val : ZMod n) + a1
  let u1 : ZMod n := (c1.val : ZMod n) + (r1.val : ZMod n) + b1
  -- Pick r2 not in insert r1 FR
  have hneR2 : (univ \ insert r1 FR).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hins := Finset.card_insert_le r1 FR
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases hneR2 with ⟨r2, hr2_mem⟩
  have hr2_ins : r2 ∉ insert r1 FR := (Finset.mem_sdiff.mp hr2_mem).2
  have hr2_ne : r2 ≠ r1 := fun h ↦ hr2_ins (Finset.mem_insert.mpr (Or.inl h))
  have hr2 : r2 ∉ FR := fun h ↦ hr2_ins (Finset.mem_insert_of_mem h)
  let rem : ZMod n := d - 2 - 2 * ((c1.val : ZMod n) - (r1.val : ZMod n)) * a1 - a1 ^ 2 -
    2 * ((c1.val : ZMod n) + (r1.val : ZMod n)) * b1 - b1 ^ 2
  let half_rem : ZMod n := rem * i2
  -- Pick c2 avoiding 5 conditions
  rcases exists_avoid_five_fin (insert c1 FC)
    (insert m1 FM) (insert u1 FP) (insert m1 FM) {half_rem + 1}
    (fun c : Fin n ↦ (c.val : ZMod n) - (r2.val : ZMod n))
    (fun c : Fin n ↦ (c.val : ZMod n) + (r2.val : ZMod n) + 1)
    (fun c : Fin n ↦ half_rem - ((c.val : ZMod n) + (r2.val : ZMod n)) + 1)
    (fun c : Fin n ↦ (2 : ZMod n) * (c.val : ZMod n))
    (fun x y h ↦ hfin_inj (sub_left_inj.mp h))
    (fun x y h ↦ hfin_inj (add_right_cancel (add_right_cancel h)))
    (fun x y h ↦ by
      have h1 : half_rem - ((x.val : ZMod n) + (r2.val : ZMod n)) =
          half_rem - ((y.val : ZMod n) + (r2.val : ZMod n)) := add_right_cancel h
      have h2 : (x.val : ZMod n) + (r2.val : ZMod n) = (y.val : ZMod n) + (r2.val : ZMod n) := by
        linear_combination -h1
      exact hfin_inj (add_right_cancel h2))
    (fun x y h ↦ hfin_inj (h2_inj h))
    (by
      have := Finset.card_insert_le c1 FC
      have := Finset.card_insert_le m1 FM
      have := Finset.card_insert_le u1 FP
      rw [Finset.card_singleton]
      omega) with ⟨c2, hc2_ins, hm2_ins, hu2_ins, hm3_ins, h2c2⟩
  let m2 : ZMod n := (c2.val : ZMod n) - (r2.val : ZMod n)
  let u2 : ZMod n := (c2.val : ZMod n) + (r2.val : ZMod n) + 1
  let t : ZMod n := half_rem - ((c2.val : ZMod n) + (r2.val : ZMod n))
  let m3 : ZMod n := t + 1
  have hm3_ne_m2 : m3 ≠ m2 := by
    intro hEq
    have h2 : (2 : ZMod n) * (c2.val : ZMod n) = half_rem + 1 := by
      dsimp only [m3, m2, t] at hEq
      linear_combination -hEq
    exact h2c2 (Finset.mem_singleton.mpr h2)
  -- Pick r3 avoiding FR u {r1, r2}, FC u {c1, c2} (via r + t), FP u {u1, u2} (via 2*r + t)
  let FC_z : Finset (ZMod n) := (insert c2 (insert c1 FC)).image (fun x : Fin n ↦ (x.val : ZMod n))
  have hFC_z_card : FC_z.card ≤ FC.card + 2 := by
    calc FC_z.card ≤ (insert c2 (insert c1 FC)).card := Finset.card_image_le
      _ ≤ (insert c1 FC).card + 1 := Finset.card_insert_le _ _
      _ ≤ FC.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = FC.card + 2 := by omega
  rcases exists_avoid_three_fin hodd (insert r2 (insert r1 FR)) FC_z (insert u2 (insert u1 FP))
    (fun r : Fin n ↦ (r.val : ZMod n) + t)
    (fun r : Fin n ↦ (2 : ZMod n) * (r.val : ZMod n) + t)
    (fun x y h ↦ hfin_inj (add_right_cancel h))
    (fun x y h ↦ hfin_inj (h2_inj (add_right_cancel h)))
    (by
      have h1 : (insert r2 (insert r1 FR)).card ≤ FR.card + 2 := by
        have := Finset.card_insert_le r2 (insert r1 FR)
        have := Finset.card_insert_le r1 FR; omega
      have h2 : (insert u2 (insert u1 FP)).card ≤ FP.card + 2 := by
        have := Finset.card_insert_le u2 (insert u1 FP)
        have := Finset.card_insert_le u1 FP; omega
      omega) with ⟨r3, hr3_ins, hc3_z, hu3_ins⟩
  rcases zmod_to_fin n ((r3.val : ZMod n) + t) with ⟨c3, hc3_eq⟩
  have hc3_ins : c3 ∉ insert c2 (insert c1 FC) := by
    intro hmem
    apply hc3_z
    rw [← hc3_eq]
    exact Finset.mem_image_of_mem _ hmem
  let u3 : ZMod n := (2 : ZMod n) * (r3.val : ZMod n) + t
  let q0 : Fin n × Fin n × ZMod n × ZMod n := (r1, c1, m1, u1)
  let q1 : Fin n × Fin n × ZMod n × ZMod n := (r2, c2, m2, u2)
  let q2 : Fin n × Fin n × ZMod n × ZMod n := (r3, c3, m3, u3)
  let w : Fin 3 → Fin n × Fin n × ZMod n × ZMod n := fun i ↦
    match i with
    | ⟨0, _⟩ => q0
    | ⟨1, _⟩ => q1
    | ⟨2, _⟩ => q2
  have hc2_ne : c2 ≠ c1 := fun h ↦ hc2_ins (Finset.mem_insert.mpr (Or.inl h))
  have hc2 : c2 ∉ FC := fun h ↦ hc2_ins (Finset.mem_insert_of_mem h)
  have hm2_ne : m2 ≠ m1 := fun h ↦ hm2_ins (Finset.mem_insert.mpr (Or.inl h))
  have hm2 : m2 ∉ FM := fun h ↦ hm2_ins (Finset.mem_insert_of_mem h)
  have hu2_ne : u2 ≠ u1 := fun h ↦ hu2_ins (Finset.mem_insert.mpr (Or.inl h))
  have hu2 : u2 ∉ FP := fun h ↦ hu2_ins (Finset.mem_insert_of_mem h)
  have hm3_ne_m1 : m3 ≠ m1 := fun h ↦ hm3_ins (Finset.mem_insert.mpr (Or.inl h))
  have hm3 : m3 ∉ FM := fun h ↦ hm3_ins (Finset.mem_insert_of_mem h)
  have hr3_ne2 : r3 ≠ r2 := fun h ↦ hr3_ins (Finset.mem_insert.mpr (Or.inl h))
  have hr3_ne1 : r3 ≠ r1 := fun h ↦ hr3_ins (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hr3 : r3 ∉ FR := fun h ↦ hr3_ins (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hc3_ne2 : c3 ≠ c2 := fun h ↦ hc3_ins (Finset.mem_insert.mpr (Or.inl h))
  have hc3_ne1 : c3 ≠ c1 := fun h ↦ hc3_ins (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hc3 : c3 ∉ FC := fun h ↦ hc3_ins (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hu3_ne2 : u3 ≠ u2 := fun h ↦ hu3_ins (Finset.mem_insert.mpr (Or.inl h))
  have hu3_ne1 : u3 ≠ u1 := fun h ↦ hu3_ins (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hu3 : u3 ∉ FP := fun h ↦ hu3_ins (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [w, q0, q1, q2] at hij ⊢
    all_goals first
      | exact absurd rfl hij
      | exact ⟨hr2_ne.symm, hc2_ne.symm, hm2_ne.symm, hu2_ne.symm⟩
      | exact ⟨hr3_ne1.symm, hc3_ne1.symm, hm3_ne_m1.symm, hu3_ne1.symm⟩
      | exact ⟨hr2_ne, hc2_ne, hm2_ne, hu2_ne⟩
      | exact ⟨hr3_ne2.symm, hc3_ne2.symm, hm3_ne_m2.symm, hu3_ne2.symm⟩
      | exact ⟨hr3_ne1, hc3_ne1, hm3_ne_m1, hu3_ne1⟩
      | exact ⟨hr3_ne2, hc3_ne2, hm3_ne_m2, hu3_ne2⟩
  · intro i
    fin_cases i <;> dsimp only [w, q0, q1, q2]
    · exact ⟨hr1, hc1, hm1, hu1⟩
    · exact ⟨hr2, hc2, hm2, hu2⟩
    · exact ⟨hr3, hc3, hm3, hu3⟩
  · simp only [Fin.sum_univ_three, w, q0, q1, q2, m1, m2, m3, a1, hc3_eq]
    ring
  · simp only [Fin.sum_univ_three, w, q0, q1, q2, u1, u2, u3, b1, hc3_eq]
    ring
  · simp only [Fin.sum_univ_three, w, q0, q1, q2, m1, m2, m3, u1, u2, u3, hc3_eq, t, half_rem, rem,
      a1, b1]
    have h2i2 : (2 : ZMod n) * i2 = 1 := hi2
    linear_combination (d - 2 - 2 * ((c1.val : ZMod n) - (r1.val : ZMod n)) * (a - 1) -
      (a - 1) ^ 2 - 2 * ((c1.val : ZMod n) + (r1.val : ZMod n)) * (b - 1) - (b - 1) ^ 2) * h2i2

private lemma phi_zero_of_signed {n : ℕ} [NeZero n]
    (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n))
    (φ : Fin n × Fin n → ℤ)
    (hR : ∀ r : Fin n, ∑ c : Fin n, φ (r, c) = if r ∈ SR then 1 else 0)
    (hC : ∀ c : Fin n, ∑ r : Fin n, φ (r, c) = if c ∈ SC then 1 else 0)
    (hM : ∀ m : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦
      (p.2.val : ZMod n) - (p.1.val : ZMod n) = m), φ p = if m ∈ SM then 1 else 0)
    (hP : ∀ u : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦
      (p.2.val : ZMod n) + (p.1.val : ZMod n) = u), φ p = if u ∈ SP then 1 else 0) :
    (∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)) ∧
    (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)) ∧
    (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2)) := by
  classical
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  have sum_R : ∀ g : Fin n → ZMod n,
      ∑ r ∈ SR, g r = ∑ p : Fin n × Fin n, (φ p : ZMod n) * g p.1 := by
    intro g
    calc ∑ r ∈ SR, g r
        = ∑ r : Fin n, (if r ∈ SR then (1 : ZMod n) else 0) * g r := by
          simp [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ r : Fin n, ((∑ c : Fin n, φ (r, c) : ℤ) : ZMod n) * g r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hR r]; split_ifs <;> simp
      _ = ∑ r : Fin n, ∑ c : Fin n, (φ (r, c) : ZMod n) * g r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Int.cast_sum, Finset.sum_mul]
      _ = ∑ p : Fin n × Fin n, (φ p : ZMod n) * g p.1 := by
          rw [Fintype.sum_prod_type]
  have sum_C : ∀ g : Fin n → ZMod n,
      ∑ c ∈ SC, g c = ∑ p : Fin n × Fin n, (φ p : ZMod n) * g p.2 := by
    intro g
    calc ∑ c ∈ SC, g c
        = ∑ c : Fin n, (if c ∈ SC then (1 : ZMod n) else 0) * g c := by
          simp [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ c : Fin n, ((∑ r : Fin n, φ (r, c) : ℤ) : ZMod n) * g c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hC c]; split_ifs <;> simp
      _ = ∑ c : Fin n, ∑ r : Fin n, (φ (r, c) : ZMod n) * g c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Int.cast_sum, Finset.sum_mul]
      _ = ∑ p : Fin n × Fin n, (φ p : ZMod n) * g p.2 := by
          rw [Fintype.sum_prod_type_right]
  have sum_M : ∀ g : ZMod n → ZMod n,
      ∑ m ∈ SM, g m = ∑ p : Fin n × Fin n, (φ p : ZMod n) * g (dm p) := by
    intro g
    calc ∑ m ∈ SM, g m
        = ∑ m : ZMod n, (if m ∈ SM then (1 : ZMod n) else 0) * g m := by
          simp [Finset.sum_ite_mem]
      _ = ∑ m : ZMod n, ((∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p : ℤ) : ZMod n) * g m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hM m]; split_ifs <;> simp
      _ = ∑ m : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m),
            (φ p : ZMod n) * g (dm p) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ p : Fin n × Fin n, (φ p : ZMod n) * g (dm p) := by
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have sum_P : ∀ g : ZMod n → ZMod n,
      ∑ u ∈ SP, g u = ∑ p : Fin n × Fin n, (φ p : ZMod n) * g (dp p) := by
    intro g
    calc ∑ u ∈ SP, g u
        = ∑ u : ZMod n, (if u ∈ SP then (1 : ZMod n) else 0) * g u := by
          simp [Finset.sum_ite_mem]
      _ = ∑ u : ZMod n, ((∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p : ℤ) : ZMod n) * g u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hP u]; split_ifs <;> simp
      _ = ∑ u : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u),
            (φ p : ZMod n) * g (dp p) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ p : Fin n × Fin n, (φ p : ZMod n) * g (dp p) := by
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_M (fun x ↦ x), sum_C (fun c ↦ (c.val : ZMod n)), sum_R (fun r ↦ (r.val : ZMod n)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [dm]; ring
  · rw [sum_P (fun x ↦ x), sum_C (fun c ↦ (c.val : ZMod n)), sum_R (fun r ↦ (r.val : ZMod n)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [dp]; ring
  · rw [sum_M (fun x ↦ x ^ 2), sum_P (fun x ↦ x ^ 2),
      sum_R (fun r ↦ (r.val : ZMod n) ^ 2), sum_C (fun c ↦ (c.val : ZMod n) ^ 2),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [dm, dp]; ring

private lemma phi_zero_of_matching {n : ℕ} (M : Finset (Fin n × Fin n))
    (BR BC : Finset (Fin n)) (BM BP : Finset (ZMod n))
    (hMm : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
      ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ≠ ((q.2.val : ZMod n) - (q.1.val : ZMod n)) ∧
      ((p.2.val : ZMod n) + (p.1.val : ZMod n)) ≠ ((q.2.val : ZMod n) + (q.1.val : ZMod n)))
    (hMR : M.image Prod.fst = BR) (hMC : M.image Prod.snd = BC)
    (hMM : M.image (fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)) = BM)
    (hMP : M.image (fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)) = BP) :
    (∑ m ∈ BM, m) = (∑ c ∈ BC, (c.val : ZMod n)) - (∑ r ∈ BR, (r.val : ZMod n)) ∧
    (∑ u ∈ BP, u) = (∑ c ∈ BC, (c.val : ZMod n)) + (∑ r ∈ BR, (r.val : ZMod n)) ∧
    (∑ m ∈ BM, m ^ 2) + (∑ u ∈ BP, u ^ 2) =
      2 * ((∑ r ∈ BR, (r.val : ZMod n) ^ 2) + (∑ c ∈ BC, (c.val : ZMod n) ^ 2)) := by
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  have hinjR : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := fun p hp q hq h ↦
    by_contra fun hne ↦ (hMm p hp q hq hne).1 h
  have hinjC : Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) := fun p hp q hq h ↦
    by_contra fun hne ↦ (hMm p hp q hq hne).2.1 h
  have hinjM : Set.InjOn (fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n))
      (M : Set (Fin n × Fin n)) := fun p hp q hq h ↦
    by_contra fun hne ↦ (hMm p hp q hq hne).2.2.1 h
  have hinjP : Set.InjOn (fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n))
      (M : Set (Fin n × Fin n)) := fun p hp q hq h ↦
    by_contra fun hne ↦ (hMm p hp q hq hne).2.2.2 h
  rw [← hMR, ← hMC, ← hMM, ← hMP]
  simp only [Finset.sum_image hinjR, Finset.sum_image hinjC,
    Finset.sum_image hinjM, Finset.sum_image hinjP]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
  · rw [← Finset.sum_add_distrib]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring

private lemma natLog_pow_eventually_le (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, b * (Nat.log 2 n) ^ a ≤ n := by
  have hpow : ∀ᶠ L : ℕ in atTop, b * L ^ a ≤ 2 ^ L := by
    have hlim : Tendsto (fun L : ℕ ↦ ((b : ℝ) * (L : ℝ) ^ a) / (2 : ℝ) ^ L) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ a / (2 : ℝ) ^ L) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1 : ℝ) < 2)
      have h2 := h1.const_mul (b : ℝ)
      simpa [mul_div_assoc] using h2
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL
    have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hle : (b : ℝ) * (L : ℝ) ^ a ≤ (2 : ℝ) ^ L := by
      have := (div_lt_one hpos).mp hL
      linarith
    exact_mod_cast hle
  rcases Filter.eventually_atTop.mp hpow with ⟨L0, hL0⟩
  refine Filter.eventually_atTop.mpr ⟨max 1 (2 ^ L0), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have h2L0 : 2 ^ L0 ≤ n := le_trans (le_max_right _ _) hn
  have hL_ge : L0 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h2L0
  have h2L : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact le_trans (hL0 _ hL_ge) h2L

private lemma div_natLog_pow_tendsto (a : ℕ) :
    Tendsto (fun n : ℕ ↦ n / (Nat.log 2 n) ^ a) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [natLog_pow_eventually_le a (M + 1), Filter.eventually_ge_atTop 2] with n hn hn2
  have hL_pos : 0 < (Nat.log 2 n) ^ a := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    positivity
  exact (Nat.le_div_iff_mul_le hL_pos).mpr (by nlinarith)

private lemma enum_finset_with_subset {α : Type*} [DecidableEq α]
    (V X0 : Finset α) (v : ℕ) (hV : V.card = v) (hX0 : X0.card = 2 * v) (hDisj : Disjoint V X0) :
    ∃ e : Fin (3 * v) ↪ α,
      (∀ i : Fin (3 * v), e i ∈ V ↔ i.val < v) ∧
      univ.image e = V ∪ X0 := by
  classical
  have eV : Fin v ≃ {x // x ∈ V} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hV])).symm
  have eX : Fin (2 * v) ≃ {x // x ∈ X0} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX0])).symm
  let f : Fin (3 * v) → α := fun i ↦
    if h : i.val < v then (eV ⟨i.val, h⟩).1
    else (eX ⟨i.val - v, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · have := eV.injective (Subtype.ext hij)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso
      exact Finset.disjoint_left.mp hDisj (eV ⟨i.val, hi⟩).2 (hij ▸ (eX ⟨j.val - v, by omega⟩).2)
    · exfalso
      exact Finset.disjoint_left.mp hDisj (hij.symm ▸ (eV ⟨j.val, hj⟩).2) (eX ⟨i.val - v, by omega⟩).2
    · have := eX.injective (Subtype.ext hij)
      have hval : i.val - v = j.val - v := by simpa using congrArg Fin.val this
      exact Fin.ext (by omega)
  refine ⟨⟨f, hf_inj⟩, ?_, ?_⟩
  · intro i
    dsimp only [Function.Embedding.coeFn_mk, f]
    split_ifs with hi
    · exact ⟨fun _ ↦ hi, fun _ ↦ (eV ⟨i.val, hi⟩).2⟩
    · refine ⟨fun hmem ↦ ?_, fun hlt ↦ absurd hlt hi⟩
      exact absurd (eX ⟨i.val - v, by omega⟩).2 (Finset.disjoint_left.mp hDisj hmem)
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Function.Embedding.coeFn_mk, f]
    constructor
    · rintro ⟨i, rfl⟩
      split_ifs with hi
      · left; exact (eV ⟨i.val, hi⟩).2
      · right; exact (eX ⟨i.val - v, by omega⟩).2
    · rintro (hxV | hxX)
      · let j := eV.symm ⟨x, hxV⟩
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp [j.isLt, j]
      · let j := eX.symm ⟨x, hxX⟩
        refine ⟨⟨v + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (v + j.val < v) := by omega
        simp [hnot, j]

private lemma enum_finset_grid {α : Type*} [DecidableEq α]
    (D : Finset α) (v : ℕ) (hD : D.card = 9 * v) :
    ∃ d : Fin 3 × Fin (3 * v) ↪ α, univ.image d = D := by
  classical
  let eq1 : Fin 3 × Fin (3 * v) ≃ Fin (9 * v) :=
    finProdFinEquiv.trans (finCongr (by ring : 3 * (3 * v) = 9 * v))
  let eq2 : Fin (9 * v) ≃ {x // x ∈ D} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hD])).symm
  let eq := eq1.trans eq2
  refine ⟨⟨fun p ↦ (eq p).1, fun a b h ↦ eq.injective (Subtype.ext h)⟩, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩; exact (eq p).2
  · intro hx; exact ⟨eq.symm ⟨x, hx⟩, congrArg Subtype.val (eq.apply_symm_apply ⟨x, hx⟩)⟩

private lemma part_proj_inj_and_im {α : Type*} [DecidableEq α]
    (v k t : ℕ) (ht : t ≤ 3 * k) (h3k : 3 * k ≤ 3 * v)
    (VX E D W S : Finset α)
    (hS_sub : S ⊆ VX) (hS_c : S.card = t)
    (hVX_c : VX.card = 3 * v) (hE_c : E.card = 3 * k) (hD_c : D.card = 9 * v) (hW_c : W.card = 3)
    (hDisj_VE : Disjoint VX E)
    (hDisj_D : Disjoint (VX ∪ E) D)
    (hDisj_W : Disjoint ((VX ∪ E) ∪ D) W)
    (e : Fin (3 * v) ↪ α) (he_img : univ.image e = VX)
    (ed : Fin (3 * k) ↪ α) (hed_img : univ.image ed = E)
    (d : Fin 3 × Fin (3 * v) ↪ α) (hd_img : univ.image d = D)
    (w : Fin 3 ↪ α) (hw_img : univ.image w = W)
    (tag : Fin 4) (pickD : {c : Fin 4 // c ≠ tag} ≃ Fin 3)
    (f : Fin (3 * v) → Fin (3 * v))
    (hf_inj : ∀ y₁ y₂ : Fin (3 * v), y₁.val < 3 * v - t → y₂.val < 3 * v - t →
      f y₁ = f y₂ → y₁ = y₂)
    (hf_notS : ∀ y : Fin (3 * v), y.val < 3 * v - t → e (f y) ∉ S) :
    let proj : (Fin 4 × Fin (3 * v)) ⊕ Fin 3 → α := fun idx ↦
      match idx with
      | Sum.inl (c, y) =>
        if hc : c = tag then
          if hy : y.val < 3 * v - t then e (f y)
          else ed ⟨y.val - (3 * v - 3 * k), by omega⟩
        else d (pickD ⟨c, hc⟩, y)
      | Sum.inr j => w j
    let Eact : Finset α := (univ.filter fun j : Fin (3 * k) ↦ j.val < 3 * k - t).image ed
    Function.Injective proj ∧
    univ.image proj = (((VX ∪ E) ∪ D) ∪ W) \ (S ∪ Eact) := by
  intro proj Eact
  have he_mem : ∀ x, e x ∈ VX := fun x ↦ he_img ▸ Finset.mem_image_of_mem e (Finset.mem_univ x)
  have hed_mem : ∀ j, ed j ∈ E := fun j ↦ hed_img ▸ Finset.mem_image_of_mem ed (Finset.mem_univ j)
  have hd_mem : ∀ p, d p ∈ D := fun p ↦ hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ p)
  have hw_mem : ∀ j, w j ∈ W := fun j ↦ hw_img ▸ Finset.mem_image_of_mem w (Finset.mem_univ j)
  have hproj_inj : Function.Injective proj := by
    intro a b hab
    cases a with
    | inr ja =>
      cases b with
      | inr jb => exact congrArg Sum.inr (w.injective hab)
      | inl pb =>
        rcases pb with ⟨cb, yb⟩
        exfalso
        dsimp only [proj] at hab
        split_ifs at hab with hcb hyb
        · exact Finset.disjoint_right.mp hDisj_W (hw_mem ja)
            (hab ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (he_mem _)))
        · exact Finset.disjoint_right.mp hDisj_W (hw_mem ja)
            (hab ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (hed_mem _)))
        · exact Finset.disjoint_right.mp hDisj_W (hw_mem ja)
            (hab ▸ Finset.mem_union_right _ (hd_mem _))
    | inl pa =>
      rcases pa with ⟨ca, ya⟩
      cases b with
      | inr jb =>
        exfalso
        dsimp only [proj] at hab
        split_ifs at hab with hca hya
        · exact Finset.disjoint_right.mp hDisj_W (hw_mem jb)
            (hab.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (he_mem _)))
        · exact Finset.disjoint_right.mp hDisj_W (hw_mem jb)
            (hab.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (hed_mem _)))
        · exact Finset.disjoint_right.mp hDisj_W (hw_mem jb)
            (hab.symm ▸ Finset.mem_union_right _ (hd_mem _))
      | inl pb =>
        rcases pb with ⟨cb, yb⟩
        dsimp only [proj] at hab
        by_cases hca : ca = tag <;> by_cases hcb : cb = tag
        · rw [dif_pos hca, dif_pos hcb] at hab
          split_ifs at hab with hya hyb hyb
          · have hy := hf_inj ya yb hya hyb (e.injective hab)
            subst hca; subst hcb; subst hy; rfl
          · exfalso
            exact Finset.disjoint_left.mp hDisj_VE (he_mem _) (hab ▸ hed_mem _)
          · exfalso
            exact Finset.disjoint_left.mp hDisj_VE (he_mem _) (hab.symm ▸ hed_mem _)
          · have hfin := ed.injective hab
            have hval := congrArg Fin.val hfin
            dsimp only at hval
            have hy : ya = yb := Fin.ext (by omega)
            subst hca; subst hcb; subst hy; rfl
        · exfalso
          rw [dif_pos hca, dif_neg hcb] at hab
          split_ifs at hab with hya
          · exact Finset.disjoint_left.mp hDisj_D (Finset.mem_union_left _ (he_mem _)) (hab ▸ hd_mem _)
          · exact Finset.disjoint_left.mp hDisj_D (Finset.mem_union_right _ (hed_mem _)) (hab ▸ hd_mem _)
        · exfalso
          rw [dif_neg hca, dif_pos hcb] at hab
          split_ifs at hab with hyb
          · exact Finset.disjoint_left.mp hDisj_D (Finset.mem_union_left _ (he_mem _)) (hab.symm ▸ hd_mem _)
          · exact Finset.disjoint_left.mp hDisj_D (Finset.mem_union_right _ (hed_mem _)) (hab.symm ▸ hd_mem _)
        · rw [dif_neg hca, dif_neg hcb] at hab
          have hp := d.injective hab
          have h1 := pickD.injective (congrArg Prod.fst hp)
          have hc : ca = cb := congrArg Subtype.val h1
          have hy : ya = yb := congrArg Prod.snd hp
          subst hc; subst hy; rfl
  refine ⟨hproj_inj, ?_⟩
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · cases idx with
      | inr j => exact Finset.mem_union_right _ (hw_mem j)
      | inl p =>
        rcases p with ⟨c, y⟩
        dsimp only [proj]
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (he_mem _)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hed_mem _)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hd_mem _))
    · simp only [Finset.mem_union, not_or]
      cases idx with
      | inr j =>
        refine ⟨fun hS ↦ Finset.disjoint_right.mp hDisj_W (hw_mem j)
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hS_sub hS))),
          fun hE ↦ ?_⟩
        rcases Finset.mem_image.mp hE with ⟨j', _, hj'⟩
        change ed j' = w j at hj'
        exact Finset.disjoint_right.mp hDisj_W (hw_mem j)
          (hj' ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (hed_mem j')))
      | inl p =>
        rcases p with ⟨c, y⟩
        dsimp only [proj]
        split_ifs with hc hy
        · refine ⟨hf_notS y hy, fun hE ↦ ?_⟩
          rcases Finset.mem_image.mp hE with ⟨j', _, hj'⟩
          exact Finset.disjoint_left.mp hDisj_VE (he_mem _) (hj' ▸ hed_mem j')
        · refine ⟨fun hS ↦ Finset.disjoint_left.mp hDisj_VE (hS_sub hS) (hed_mem _), fun hE ↦ ?_⟩
          rcases Finset.mem_image.mp hE with ⟨j', hj', hj'eq⟩
          have hj'lt := (Finset.mem_filter.mp hj').2
          have hfin := ed.injective hj'eq
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          omega
        · refine ⟨fun hS ↦ Finset.disjoint_right.mp hDisj_D (hd_mem _)
              (Finset.mem_union_left _ (hS_sub hS)), fun hE ↦ ?_⟩
          rcases Finset.mem_image.mp hE with ⟨j', _, hj'⟩
          exact Finset.disjoint_right.mp hDisj_D (hd_mem _)
            (hj' ▸ Finset.mem_union_right _ (hed_mem j'))
  · have hEact_sub : Eact ⊆ E := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hed_mem j
    have hEact_c : Eact.card = 3 * k - t := by
      rw [Finset.card_image_of_injective _ ed.injective]
      have hbij : (univ.filter fun j : Fin (3 * k) ↦ j.val < 3 * k - t) =
          (Finset.univ : Finset (Fin (3 * k - t))).image (fun a ↦ ⟨a.val, by omega⟩) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
    have hsub : S ∪ Eact ⊆ ((VX ∪ E) ∪ D) ∪ W :=
      Finset.union_subset
        (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hS_sub hx))))
        (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hEact_sub hx))))
    have hSE : Disjoint S Eact :=
      Disjoint.mono hS_sub hEact_sub hDisj_VE
    have hA_c : (((VX ∪ E) ∪ D) ∪ W).card = 12 * v + 3 * k + 3 := by
      rw [Finset.card_union_of_disjoint hDisj_W, Finset.card_union_of_disjoint hDisj_D,
        Finset.card_union_of_disjoint hDisj_VE, hVX_c, hE_c, hD_c, hW_c]
      omega
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      Finset.card_union_of_disjoint hSE, hS_c, hEact_c, hA_c,
      Finset.card_image_of_injective _ hproj_inj, Finset.card_univ,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega

private noncomputable def pickD_equiv (tag : Fin 4) : {c : Fin 4 // c ≠ tag} ≃ Fin 3 := by
  refine Fintype.equivFinOfCardEq ?_
  have h1 : Fintype.card {c : Fin 4 // c ≠ tag} = (univ.filter (fun c : Fin 4 ↦ c ≠ tag)).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  fin_cases tag <;> decide

private lemma combine_matching_sets {α : Type*} [DecidableEq α] (B A S E : Finset α)
    (hAB : A ⊆ B) (hSA : S ⊆ A) (hEA : E ⊆ A) (hSE : Disjoint S E) :
    ((B \ A) ∪ (A \ (S ∪ E))) ∪ E = B \ S ∧ Disjoint ((B \ A) ∪ (A \ (S ∪ E))) E := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((⟨hxB, hxA⟩ | ⟨hxA, hnot⟩) | hxE)
      · exact ⟨hxB, fun hS ↦ hxA (hSA hS)⟩
      · exact ⟨hAB hxA, fun hS ↦ hnot (Or.inl hS)⟩
      · exact ⟨hAB (hEA hxE), fun hS ↦ Finset.disjoint_left.mp hSE hS hxE⟩
    · rintro ⟨hxB, hxS⟩
      by_cases hxE : x ∈ E
      · right; exact hxE
      · left
        by_cases hxA : x ∈ A
        · right; exact ⟨hxA, by rintro (h | h) <;> contradiction⟩
        · left; exact ⟨hxB, hxA⟩
  · rw [Finset.disjoint_right]
    intro x hxE hxU
    rcases Finset.mem_union.mp hxU with hxBA | hxA
    · exact (Finset.mem_sdiff.mp hxBA).2 (hEA hxE)
    · exact (Finset.mem_sdiff.mp hxA).2 (Finset.mem_union_right _ hxE)

set_option maxHeartbeats 600000 in
private lemma slot_assembly {n s v k C : ℕ} [NeZero n] (hodd : Odd n)
    (h3k : 3 * k ≤ v / 100) (h100v : 100 * v + 100 < n) (hv100 : 100 ≤ v)
    (VR VC : Finset (Fin n)) (VM VP : Finset (ZMod n))
    (hVRc : VR.card = v) (hVCc : VC.card = v) (hVMc : VM.card = v) (hVPc : VP.card = v)
    (adj : Fin (3 * v) → Finset (Fin (3 * v))) (hadj_deg : ∀ y, (adj y).card ≤ C)
    (hadj_match : ∀ S : Finset (Fin (3 * v)), (∀ x ∈ S, x.val < v) → S.card ≤ 3 * k →
      ∃ f : Fin (3 * v) → Fin (3 * v),
        (∀ y₁ y₂ : Fin (3 * v), y₁.val < 3 * v - S.card → y₂.val < 3 * v - S.card →
          f y₁ = f y₂ → y₁ = y₂) ∧
        ∀ y : Fin (3 * v), y.val < 3 * v - S.card → f y ∈ adj y ∧ f y ∉ S)
    (h2n :
      let Q := Fin n × Fin n × ZMod n × ZMod n
      let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
      let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
      ∀ (m : ℕ) (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (opts : Fin m → Finset Q),
      m ≤ 13 * v → AR.card ≤ 13 * v → AR.card = AC.card → AR.card = AM.card → AR.card = AP.card →
      (∀ i, (opts i).card ≤ C + 1) →
      (∀ i, ∀ q ∈ opts i, q.1 ∈ AR ∧ q.2.1 ∈ AC ∧ q.2.2.1 ∈ AM ∧ q.2.2.2 ∈ AP) →
      ∃ (BR BC : Finset (Fin n)) (BM BP : Finset (ZMod n)),
        AR ⊆ BR ∧ AC ⊆ BC ∧ AM ⊆ BM ∧ AP ⊆ BP ∧
        BR.card = s ∧ BC.card = s ∧ BM.card = s ∧ BP.card = s ∧
        ∀ sel : Fin m → Q, (∀ i, sel i ∈ opts i) →
        (∀ i j, i ≠ j → (sel i).1 ≠ (sel j).1 ∧ (sel i).2.1 ≠ (sel j).2.1 ∧
          (sel i).2.2.1 ≠ (sel j).2.2.1 ∧ (sel i).2.2.2 ≠ (sel j).2.2.2) →
        (∑ i, (sel i).2.2.1) = (∑ i, ((sel i).2.1.val : ZMod n)) - (∑ i, ((sel i).1.val : ZMod n)) →
        (∑ i, (sel i).2.2.2) = (∑ i, ((sel i).2.1.val : ZMod n)) + (∑ i, ((sel i).1.val : ZMod n)) →
        (∑ i, (sel i).2.2.1 ^ 2) + (∑ i, (sel i).2.2.2 ^ 2) =
          2 * ((∑ i, ((sel i).1.val : ZMod n) ^ 2) + (∑ i, ((sel i).2.1.val : ZMod n) ^ 2)) →
        ∃ M : Finset (Fin n × Fin n),
        (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
        M.image Prod.fst = (BR \ AR) ∪ univ.image (fun i ↦ (sel i).1) ∧
        M.image Prod.snd = (BC \ AC) ∪ univ.image (fun i ↦ (sel i).2.1) ∧
        M.image dm = (BM \ AM) ∪ univ.image (fun i ↦ (sel i).2.2.1) ∧
        M.image dp = (BP \ AP) ∪ univ.image (fun i ↦ (sel i).2.2.2)) :
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∃ (BR BC : Finset (Fin n)) (BM BP : Finset (ZMod n)),
      VR ⊆ BR ∧ VC ⊆ BC ∧ VM ⊆ BM ∧ VP ⊆ BP ∧
      BR.card = s ∧ BC.card = s ∧ BM.card = s ∧ BP.card = s ∧
      (∑ m ∈ BM, m) = (∑ c ∈ BC, (c.val : ZMod n)) - (∑ r ∈ BR, (r.val : ZMod n)) ∧
      (∑ u ∈ BP, u) = (∑ c ∈ BC, (c.val : ZMod n)) + (∑ r ∈ BR, (r.val : ZMod n)) ∧
      (∑ m ∈ BM, m ^ 2) + (∑ u ∈ BP, u ^ 2) =
        2 * ((∑ r ∈ BR, (r.val : ZMod n) ^ 2) + (∑ c ∈ BC, (c.val : ZMod n) ^ 2)) ∧
      ∀ (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n)),
        SR ⊆ VR → SC ⊆ VC → SM ⊆ VM → SP ⊆ VP →
        SR.card ≤ 3 * k → SR.card = SC.card → SR.card = SM.card → SR.card = SP.card →
        (∃ φ : Fin n × Fin n → ℤ,
          (∀ r : Fin n, ∑ c : Fin n, φ (r, c) = if r ∈ SR then 1 else 0) ∧
          (∀ c : Fin n, ∑ r : Fin n, φ (r, c) = if c ∈ SC then 1 else 0) ∧
          (∀ m : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p =
            if m ∈ SM then 1 else 0) ∧
          (∀ u : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p =
            if u ∈ SP then 1 else 0) ∧
          ∑ p : Fin n × Fin n, (φ p).natAbs ≤ 256 * SR.card * (Nat.log 2 n + 1)) →
        ∃ M : Finset (Fin n × Fin n),
          (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
          M.image Prod.fst = BR \ SR ∧ M.image Prod.snd = BC \ SC ∧
          M.image dm = BM \ SM ∧ M.image dp = BP \ SP := by
  classical
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  -- Step 1: Allocate X0
  rcases exists_disjoint_card VR (2 * v) (by simp [Fintype.card_fin]; omega) with ⟨X0R, hVX0R, hX0Rc⟩
  rcases exists_disjoint_card VC (2 * v) (by simp [Fintype.card_fin]; omega) with ⟨X0C, hVX0C, hX0Cc⟩
  rcases exists_disjoint_card VM (2 * v) (by rw [ZMod.card]; omega) with ⟨X0M, hVX0M, hX0Mc⟩
  rcases exists_disjoint_card VP (2 * v) (by rw [ZMod.card]; omega) with ⟨X0P, hVX0P, hX0Pc⟩
  rcases enum_finset_with_subset VR X0R v hVRc hX0Rc hVX0R with ⟨eR, heR_V, heR_img⟩
  rcases enum_finset_with_subset VC X0C v hVCc hX0Cc hVX0C with ⟨eC, heC_V, heC_img⟩
  rcases enum_finset_with_subset VM X0M v hVMc hX0Mc hVX0M with ⟨eM, heM_V, heM_img⟩
  rcases enum_finset_with_subset VP X0P v hVPc hX0Pc hVX0P with ⟨eP, heP_V, heP_img⟩
  set VXR := VR ∪ X0R
  set VXC := VC ∪ X0C
  set VXM := VM ∪ X0M
  set VXP := VP ∪ X0P
  have hVXR_c : VXR.card = 3 * v := by rw [Finset.card_union_of_disjoint hVX0R, hVRc, hX0Rc]; omega
  have hVXC_c : VXC.card = 3 * v := by rw [Finset.card_union_of_disjoint hVX0C, hVCc, hX0Cc]; omega
  have hVXM_c : VXM.card = 3 * v := by rw [Finset.card_union_of_disjoint hVX0M, hVMc, hX0Mc]; omega
  have hVXP_c : VXP.card = 3 * v := by rw [Finset.card_union_of_disjoint hVX0P, hVPc, hX0Pc]; omega
  -- Step 2: Allocate 3*k disjoint real edges
  rcases exists_disjoint_edges hodd (3 * k) VXR VXC VXM VXP (by omega) (by omega) with
    ⟨ed, hed_disj, hed_av⟩
  let edR : Fin (3 * k) ↪ Fin n :=
    ⟨fun j ↦ (ed j).1, fun i j h ↦ by_contra fun hne ↦ (hed_disj i j hne).1 h⟩
  let edC : Fin (3 * k) ↪ Fin n :=
    ⟨fun j ↦ (ed j).2, fun i j h ↦ by_contra fun hne ↦ (hed_disj i j hne).2.1 h⟩
  let edM : Fin (3 * k) ↪ ZMod n :=
    ⟨fun j ↦ dm (ed j), fun i j h ↦ by_contra fun hne ↦ (hed_disj i j hne).2.2.1 h⟩
  let edP : Fin (3 * k) ↪ ZMod n :=
    ⟨fun j ↦ dp (ed j), fun i j h ↦ by_contra fun hne ↦ (hed_disj i j hne).2.2.2 h⟩
  set ER := univ.image edR
  set EC := univ.image edC
  set EM := univ.image edM
  set EP := univ.image edP
  have hER_c : ER.card = 3 * k := by rw [Finset.card_image_of_injective _ edR.injective, Finset.card_univ, Fintype.card_fin]
  have hEC_c : EC.card = 3 * k := by rw [Finset.card_image_of_injective _ edC.injective, Finset.card_univ, Fintype.card_fin]
  have hEM_c : EM.card = 3 * k := by rw [Finset.card_image_of_injective _ edM.injective, Finset.card_univ, Fintype.card_fin]
  have hEP_c : EP.card = 3 * k := by rw [Finset.card_image_of_injective _ edP.injective, Finset.card_univ, Fintype.card_fin]
  have hDisj_VE_R : Disjoint VXR ER := by
    rw [Finset.disjoint_right]; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hed_av j).1
  have hDisj_VE_C : Disjoint VXC EC := by
    rw [Finset.disjoint_right]; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hed_av j).2.1
  have hDisj_VE_M : Disjoint VXM EM := by
    rw [Finset.disjoint_right]; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hed_av j).2.2.1
  have hDisj_VE_P : Disjoint VXP EP := by
    rw [Finset.disjoint_right]; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hed_av j).2.2.2
  -- Step 3: Allocate 9*v dummy coordinates
  have hbR_c : (VXR ∪ ER).card = 3 * v + 3 * k := by rw [Finset.card_union_of_disjoint hDisj_VE_R, hVXR_c, hER_c]
  have hbC_c : (VXC ∪ EC).card = 3 * v + 3 * k := by rw [Finset.card_union_of_disjoint hDisj_VE_C, hVXC_c, hEC_c]
  have hbM_c : (VXM ∪ EM).card = 3 * v + 3 * k := by rw [Finset.card_union_of_disjoint hDisj_VE_M, hVXM_c, hEM_c]
  have hbP_c : (VXP ∪ EP).card = 3 * v + 3 * k := by rw [Finset.card_union_of_disjoint hDisj_VE_P, hVXP_c, hEP_c]
  rcases exists_disjoint_card (VXR ∪ ER) (9 * v) (by simp [Fintype.card_fin]; omega) with ⟨DR, hDR_disj, hDR_c⟩
  rcases exists_disjoint_card (VXC ∪ EC) (9 * v) (by simp [Fintype.card_fin]; omega) with ⟨DC, hDC_disj, hDC_c⟩
  rcases exists_disjoint_card (VXM ∪ EM) (9 * v) (by rw [ZMod.card]; omega) with ⟨DM, hDM_disj, hDM_c⟩
  rcases exists_disjoint_card (VXP ∪ EP) (9 * v) (by rw [ZMod.card]; omega) with ⟨DP, hDP_disj, hDP_c⟩
  rcases enum_finset_grid DR v hDR_c with ⟨dR, hdR_img⟩
  rcases enum_finset_grid DC v hDC_c with ⟨dC, hdC_img⟩
  rcases enum_finset_grid DM v hDM_c with ⟨dM, hdM_img⟩
  rcases enum_finset_grid DP v hDP_c with ⟨dP, hdP_img⟩
  -- Step 4: Allocate balancing 3-tuple W0
  set preR := (VXR ∪ ER) ∪ DR
  set preC := (VXC ∪ EC) ∪ DC
  set preM := (VXM ∪ EM) ∪ DM
  set preP := (VXP ∪ EP) ∪ DP
  have hpreR_c : preR.card = 12 * v + 3 * k := by rw [Finset.card_union_of_disjoint hDR_disj, hbR_c, hDR_c]; omega
  have hpreC_c : preC.card = 12 * v + 3 * k := by rw [Finset.card_union_of_disjoint hDC_disj, hbC_c, hDC_c]; omega
  have hpreM_c : preM.card = 12 * v + 3 * k := by rw [Finset.card_union_of_disjoint hDM_disj, hbM_c, hDM_c]; omega
  have hpreP_c : preP.card = 12 * v + 3 * k := by rw [Finset.card_union_of_disjoint hDP_disj, hbP_c, hDP_c]; omega
  let tgt : ZMod n × ZMod n × ZMod n :=
    (-((∑ m ∈ preM, m) - ((∑ c ∈ preC, (c.val : ZMod n)) - (∑ r ∈ preR, (r.val : ZMod n)))),
     -((∑ u ∈ preP, u) - ((∑ c ∈ preC, (c.val : ZMod n)) + (∑ r ∈ preR, (r.val : ZMod n)))),
     -((∑ m ∈ preM, m ^ 2) + (∑ u ∈ preP, u ^ 2) -
        2 * ((∑ r ∈ preR, (r.val : ZMod n) ^ 2) + (∑ c ∈ preC, (c.val : ZMod n) ^ 2))))
  rcases exists_phi_triple hodd preR preC preM preP tgt (by omega) with
    ⟨w0, hw0_disj, hw0_av, hw0_1, hw0_2, hw0_3⟩
  let wR : Fin 3 ↪ Fin n := ⟨fun j ↦ (w0 j).1, fun i j h ↦ by_contra fun hne ↦ (hw0_disj i j hne).1 h⟩
  let wC : Fin 3 ↪ Fin n := ⟨fun j ↦ (w0 j).2.1, fun i j h ↦ by_contra fun hne ↦ (hw0_disj i j hne).2.1 h⟩
  let wM : Fin 3 ↪ ZMod n := ⟨fun j ↦ (w0 j).2.2.1, fun i j h ↦ by_contra fun hne ↦ (hw0_disj i j hne).2.2.1 h⟩
  let wP : Fin 3 ↪ ZMod n := ⟨fun j ↦ (w0 j).2.2.2, fun i j h ↦ by_contra fun hne ↦ (hw0_disj i j hne).2.2.2 h⟩
  set W0R := univ.image wR
  set W0C := univ.image wC
  set W0M := univ.image wM
  set W0P := univ.image wP
  have hW0R_c : W0R.card = 3 := by rw [Finset.card_image_of_injective _ wR.injective, Finset.card_univ, Fintype.card_fin]
  have hW0C_c : W0C.card = 3 := by rw [Finset.card_image_of_injective _ wC.injective, Finset.card_univ, Fintype.card_fin]
  have hW0M_c : W0M.card = 3 := by rw [Finset.card_image_of_injective _ wM.injective, Finset.card_univ, Fintype.card_fin]
  have hW0P_c : W0P.card = 3 := by rw [Finset.card_image_of_injective _ wP.injective, Finset.card_univ, Fintype.card_fin]
  have hDisj_W0R : Disjoint preR W0R := by
    rw [Finset.disjoint_right]; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hw0_av j).1
  have hDisj_W0C : Disjoint preC W0C := by
    rw [Finset.disjoint_right]; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hw0_av j).2.1
  have hDisj_W0M : Disjoint preM W0M := by
    rw [Finset.disjoint_right]; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hw0_av j).2.2.1
  have hDisj_W0P : Disjoint preP W0P := by
    rw [Finset.disjoint_right]; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hw0_av j).2.2.2
  set AR := preR ∪ W0R
  set AC := preC ∪ W0C
  set AM := preM ∪ W0M
  set AP := preP ∪ W0P
  have hAR_c : AR.card = 12 * v + 3 * k + 3 := by rw [Finset.card_union_of_disjoint hDisj_W0R, hpreR_c, hW0R_c]
  have hAC_c : AC.card = 12 * v + 3 * k + 3 := by rw [Finset.card_union_of_disjoint hDisj_W0C, hpreC_c, hW0C_c]
  have hAM_c : AM.card = 12 * v + 3 * k + 3 := by rw [Finset.card_union_of_disjoint hDisj_W0M, hpreM_c, hW0M_c]
  have hAP_c : AP.card = 12 * v + 3 * k + 3 := by rw [Finset.card_union_of_disjoint hDisj_W0P, hpreP_c, hW0P_c]
  -- Step 5: Slot index equivalence Fin (12*v + 3) ≃ (Fin 4 × Fin (3*v)) ⊕ Fin 3
  let m_slots := 12 * v + 3
  let eSlot : Fin m_slots ≃ (Fin 4 × Fin (3 * v)) ⊕ Fin 3 :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      omega)).symm
  let pR := pickD_equiv 0
  let pC := pickD_equiv 1
  let pM := pickD_equiv 2
  let pP := pickD_equiv 3
  -- Build options indexed by (Fin 4 × Fin (3*v)) ⊕ Fin 3
  let optsIdx : (Fin 4 × Fin (3 * v)) ⊕ Fin 3 → Finset (Fin n × Fin n × ZMod n × ZMod n) := fun idx ↦
    match idx with
    | Sum.inl (c, y) =>
      if hc0 : c = 0 then
        let main := (adj y).image (fun x ↦ (eR x, dC (pC ⟨0, by decide⟩, y), dM (pM ⟨0, by decide⟩, y), dP (pP ⟨0, by decide⟩, y)))
        if hy : 3 * v - 3 * k ≤ y.val then
          insert (edR ⟨y.val - (3 * v - 3 * k), by omega⟩,
            dC (pC ⟨0, by decide⟩, y), dM (pM ⟨0, by decide⟩, y), dP (pP ⟨0, by decide⟩, y)) main
        else main
      else if hc1 : c = 1 then
        let main := (adj y).image (fun x ↦ (dR (pR ⟨1, by decide⟩, y), eC x, dM (pM ⟨1, by decide⟩, y), dP (pP ⟨1, by decide⟩, y)))
        if hy : 3 * v - 3 * k ≤ y.val then
          insert (dR (pR ⟨1, by decide⟩, y), edC ⟨y.val - (3 * v - 3 * k), by omega⟩,
            dM (pM ⟨1, by decide⟩, y), dP (pP ⟨1, by decide⟩, y)) main
        else main
      else if hc2 : c = 2 then
        let main := (adj y).image (fun x ↦ (dR (pR ⟨2, by decide⟩, y), dC (pC ⟨2, by decide⟩, y), eM x, dP (pP ⟨2, by decide⟩, y)))
        if hy : 3 * v - 3 * k ≤ y.val then
          insert (dR (pR ⟨2, by decide⟩, y), dC (pC ⟨2, by decide⟩, y),
            edM ⟨y.val - (3 * v - 3 * k), by omega⟩, dP (pP ⟨2, by decide⟩, y)) main
        else main
      else
        let main := (adj y).image (fun x ↦ (dR (pR ⟨3, by decide⟩, y), dC (pC ⟨3, by decide⟩, y), dM (pM ⟨3, by decide⟩, y), eP x))
        if hy : 3 * v - 3 * k ≤ y.val then
          insert (dR (pR ⟨3, by decide⟩, y), dC (pC ⟨3, by decide⟩, y),
            dM (pM ⟨3, by decide⟩, y), edP ⟨y.val - (3 * v - 3 * k), by omega⟩) main
        else main
    | Sum.inr j => {w0 j}
  let opts : Fin m_slots → Finset (Fin n × Fin n × ZMod n × ZMod n) := fun i ↦ optsIdx (eSlot i)
  have hcard_ins : ∀ {α : Type} [DecidableEq α] (a : α) (S : Finset (Fin (3 * v))) (g : Fin (3 * v) → α),
      S.card ≤ C → (insert a (S.image g)).card ≤ C + 1 := fun a S g hS ↦
    le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (le_trans Finset.card_image_le hS) 1)
  have hcard_img : ∀ {α : Type} [DecidableEq α] (S : Finset (Fin (3 * v))) (g : Fin (3 * v) → α),
      S.card ≤ C → (S.image g).card ≤ C + 1 := fun S g hS ↦
    le_trans Finset.card_image_le (le_trans hS (Nat.le_succ C))
  have hopts_card : ∀ i : Fin m_slots, (opts i).card ≤ C + 1 := by
    intro i
    dsimp only [opts]
    cases hidx : eSlot i with
    | inr j => simp only [optsIdx, Finset.card_singleton]; omega
    | inl p =>
      rcases p with ⟨c, y⟩
      dsimp only [optsIdx]
      by_cases hc0 : c = 0
      · rw [dif_pos hc0]
        by_cases hy : 3 * v - 3 * k ≤ y.val
        · rw [dif_pos hy]; exact hcard_ins _ _ _ (hadj_deg y)
        · rw [dif_neg hy]; exact hcard_img _ _ (hadj_deg y)
      · rw [dif_neg hc0]
        by_cases hc1 : c = 1
        · rw [dif_pos hc1]
          by_cases hy : 3 * v - 3 * k ≤ y.val
          · rw [dif_pos hy]; exact hcard_ins _ _ _ (hadj_deg y)
          · rw [dif_neg hy]; exact hcard_img _ _ (hadj_deg y)
        · rw [dif_neg hc1]
          by_cases hc2 : c = 2
          · rw [dif_pos hc2]
            by_cases hy : 3 * v - 3 * k ≤ y.val
            · rw [dif_pos hy]; exact hcard_ins _ _ _ (hadj_deg y)
            · rw [dif_neg hy]; exact hcard_img _ _ (hadj_deg y)
          · rw [dif_neg hc2]
            by_cases hy : 3 * v - 3 * k ≤ y.val
            · rw [dif_pos hy]; exact hcard_ins _ _ _ (hadj_deg y)
            · rw [dif_neg hy]; exact hcard_img _ _ (hadj_deg y)
  have heR_A : ∀ x, eR x ∈ AR := fun x ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (heR_img ▸ Finset.mem_image_of_mem eR (Finset.mem_univ x))))
  have heC_A : ∀ x, eC x ∈ AC := fun x ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (heC_img ▸ Finset.mem_image_of_mem eC (Finset.mem_univ x))))
  have heM_A : ∀ x, eM x ∈ AM := fun x ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (heM_img ▸ Finset.mem_image_of_mem eM (Finset.mem_univ x))))
  have heP_A : ∀ x, eP x ∈ AP := fun x ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (heP_img ▸ Finset.mem_image_of_mem eP (Finset.mem_univ x))))
  have hedR_A : ∀ j, edR j ∈ AR := fun j ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem edR (Finset.mem_univ j))))
  have hedC_A : ∀ j, edC j ∈ AC := fun j ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem edC (Finset.mem_univ j))))
  have hedM_A : ∀ j, edM j ∈ AM := fun j ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem edM (Finset.mem_univ j))))
  have hedP_A : ∀ j, edP j ∈ AP := fun j ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem edP (Finset.mem_univ j))))
  have hdR_A : ∀ p, dR p ∈ AR := fun p ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (hdR_img ▸ Finset.mem_image_of_mem dR (Finset.mem_univ p)))
  have hdC_A : ∀ p, dC p ∈ AC := fun p ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (hdC_img ▸ Finset.mem_image_of_mem dC (Finset.mem_univ p)))
  have hdM_A : ∀ p, dM p ∈ AM := fun p ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (hdM_img ▸ Finset.mem_image_of_mem dM (Finset.mem_univ p)))
  have hdP_A : ∀ p, dP p ∈ AP := fun p ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (hdP_img ▸ Finset.mem_image_of_mem dP (Finset.mem_univ p)))
  have hopts_in : ∀ i : Fin m_slots, ∀ q ∈ opts i, q.1 ∈ AR ∧ q.2.1 ∈ AC ∧ q.2.2.1 ∈ AM ∧ q.2.2.2 ∈ AP := by
    intro i q hq
    dsimp only [opts] at hq
    cases hidx : eSlot i with
    | inr j =>
      rw [hidx] at hq; simp only [optsIdx, Finset.mem_singleton] at hq; subst hq
      exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem wR (Finset.mem_univ j)),
        Finset.mem_union_right _ (Finset.mem_image_of_mem wC (Finset.mem_univ j)),
        Finset.mem_union_right _ (Finset.mem_image_of_mem wM (Finset.mem_univ j)),
        Finset.mem_union_right _ (Finset.mem_image_of_mem wP (Finset.mem_univ j))⟩
    | inl p =>
      rw [hidx] at hq
      rcases p with ⟨c, y⟩
      dsimp only [optsIdx] at hq
      by_cases hc0 : c = 0
      · rw [dif_pos hc0] at hq
        by_cases hy : 3 * v - 3 * k ≤ y.val
        · rw [dif_pos hy] at hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hedR_A _, hdC_A _, hdM_A _, hdP_A _⟩
          · rcases Finset.mem_image.mp hq' with ⟨x, _, rfl⟩; exact ⟨heR_A x, hdC_A _, hdM_A _, hdP_A _⟩
        · rw [dif_neg hy] at hq
          rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩; exact ⟨heR_A x, hdC_A _, hdM_A _, hdP_A _⟩
      · rw [dif_neg hc0] at hq
        by_cases hc1 : c = 1
        · rw [dif_pos hc1] at hq
          by_cases hy : 3 * v - 3 * k ≤ y.val
          · rw [dif_pos hy] at hq
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact ⟨hdR_A _, hedC_A _, hdM_A _, hdP_A _⟩
            · rcases Finset.mem_image.mp hq' with ⟨x, _, rfl⟩; exact ⟨hdR_A _, heC_A x, hdM_A _, hdP_A _⟩
          · rw [dif_neg hy] at hq
            rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩; exact ⟨hdR_A _, heC_A x, hdM_A _, hdP_A _⟩
        · rw [dif_neg hc1] at hq
          by_cases hc2 : c = 2
          · rw [dif_pos hc2] at hq
            by_cases hy : 3 * v - 3 * k ≤ y.val
            · rw [dif_pos hy] at hq
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · exact ⟨hdR_A _, hdC_A _, hedM_A _, hdP_A _⟩
              · rcases Finset.mem_image.mp hq' with ⟨x, _, rfl⟩; exact ⟨hdR_A _, hdC_A _, heM_A x, hdP_A _⟩
            · rw [dif_neg hy] at hq
              rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩; exact ⟨hdR_A _, hdC_A _, heM_A x, hdP_A _⟩
          · rw [dif_neg hc2] at hq
            by_cases hy : 3 * v - 3 * k ≤ y.val
            · rw [dif_pos hy] at hq
              rcases Finset.mem_insert.mp hq with rfl | hq'
              · exact ⟨hdR_A _, hdC_A _, hdM_A _, hedP_A _⟩
              · rcases Finset.mem_image.mp hq' with ⟨x, _, rfl⟩; exact ⟨hdR_A _, hdC_A _, hdM_A _, heP_A x⟩
            · rw [dif_neg hy] at hq
              rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩; exact ⟨hdR_A _, hdC_A _, hdM_A _, heP_A x⟩
  -- Step 6: Invoke H2
  rcases h2n m_slots AR AC AM AP opts (by omega) (by omega) (by omega) (by omega) (by omega)
    hopts_card hopts_in with
    ⟨BR, BC, BM, BP, hARB, hACB, hAMB, hAPB, hBRc, hBCc, hBMc, hBPc, hBslot⟩
  have hPhi_A :
      (∑ m ∈ AM, m) = (∑ c ∈ AC, (c.val : ZMod n)) - (∑ r ∈ AR, (r.val : ZMod n)) ∧
      (∑ u ∈ AP, u) = (∑ c ∈ AC, (c.val : ZMod n)) + (∑ r ∈ AR, (r.val : ZMod n)) ∧
      (∑ m ∈ AM, m ^ 2) + (∑ u ∈ AP, u ^ 2) =
        2 * ((∑ r ∈ AR, (r.val : ZMod n) ^ 2) + (∑ c ∈ AC, (c.val : ZMod n) ^ 2)) := by
    have hsWR : ∀ g : Fin n → ZMod n, ∑ r ∈ W0R, g r = ∑ j : Fin 3, g (w0 j).1 := fun g ↦
      Finset.sum_image (fun i _ j _ h ↦ wR.injective h)
    have hsWC : ∀ g : Fin n → ZMod n, ∑ c ∈ W0C, g c = ∑ j : Fin 3, g (w0 j).2.1 := fun g ↦
      Finset.sum_image (fun i _ j _ h ↦ wC.injective h)
    have hsWM : ∀ g : ZMod n → ZMod n, ∑ m ∈ W0M, g m = ∑ j : Fin 3, g (w0 j).2.2.1 := fun g ↦
      Finset.sum_image (fun i _ j _ h ↦ wM.injective h)
    have hsWP : ∀ g : ZMod n → ZMod n, ∑ u ∈ W0P, g u = ∑ j : Fin 3, g (w0 j).2.2.2 := fun g ↦
      Finset.sum_image (fun i _ j _ h ↦ wP.injective h)
    simp only [AR, AC, AM, AP, Finset.sum_union hDisj_W0R, Finset.sum_union hDisj_W0C,
      Finset.sum_union hDisj_W0M, Finset.sum_union hDisj_W0P, hsWR, hsWC, hsWM, hsWP]
    simp only [tgt] at hw0_1 hw0_2 hw0_3
    exact ⟨by linear_combination hw0_1, by linear_combination hw0_2, by linear_combination hw0_3⟩
  -- Universal absorber property for any zero-sum S <= V
  have hAbs :
      ∀ (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n)),
        SR ⊆ VR → SC ⊆ VC → SM ⊆ VM → SP ⊆ VP →
        SR.card ≤ 3 * k → SR.card = SC.card → SR.card = SM.card → SR.card = SP.card →
        ((∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)) ∧
         (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)) ∧
         (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
           2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2))) →
        ∃ M : Finset (Fin n × Fin n),
          (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
          M.image Prod.fst = BR \ SR ∧ M.image Prod.snd = BC \ SC ∧
          M.image dm = BM \ SM ∧ M.image dp = BP \ SP := by
    intro SR SC SM SP hSRV hSCV hSMV hSPV hSRle hSRSC hSRSM hSRSP hSphi
    set t := SR.card
    have pull : ∀ {α : Type} [DecidableEq α] (V X0 S : Finset α) (e : Fin (3 * v) ↪ α),
        univ.image e = V ∪ X0 → S ⊆ V → (univ.filter fun x : Fin (3 * v) ↦ e x ∈ S).image e = S := by
      intro α _ V X0 S e he hSV
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx, fun ha ↦ ?_⟩
      have hmem : a ∈ V ∪ X0 := Finset.mem_union_left _ (hSV ha)
      rw [← he] at hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, rfl⟩
      exact ⟨x, ha, rfl⟩
    let SRi := univ.filter fun x : Fin (3 * v) ↦ eR x ∈ SR
    let SCi := univ.filter fun x : Fin (3 * v) ↦ eC x ∈ SC
    let SMi := univ.filter fun x : Fin (3 * v) ↦ eM x ∈ SM
    let SPi := univ.filter fun x : Fin (3 * v) ↦ eP x ∈ SP
    have hSRi_c : SRi.card = t := by
      rw [← Finset.card_image_of_injective SRi eR.injective, pull VR X0R SR eR heR_img hSRV]
    have hSCi_c : SCi.card = t := by
      rw [← Finset.card_image_of_injective SCi eC.injective, pull VC X0C SC eC heC_img hSCV]; omega
    have hSMi_c : SMi.card = t := by
      rw [← Finset.card_image_of_injective SMi eM.injective, pull VM X0M SM eM heM_img hSMV]; omega
    have hSPi_c : SPi.card = t := by
      rw [← Finset.card_image_of_injective SPi eP.injective, pull VP X0P SP eP heP_img hSPV]; omega
    rcases hadj_match SRi (fun x hx ↦ (heR_V x).mp (hSRV (Finset.mem_filter.mp hx).2)) (by omega) with
      ⟨fR, hfR_inj, hfR_ok⟩
    rcases hadj_match SCi (fun x hx ↦ (heC_V x).mp (hSCV (Finset.mem_filter.mp hx).2)) (by omega) with
      ⟨fC, hfC_inj, hfC_ok⟩
    rcases hadj_match SMi (fun x hx ↦ (heM_V x).mp (hSMV (Finset.mem_filter.mp hx).2)) (by omega) with
      ⟨fM, hfM_inj, hfM_ok⟩
    rcases hadj_match SPi (fun x hx ↦ (heP_V x).mp (hSPV (Finset.mem_filter.mp hx).2)) (by omega) with
      ⟨fP, hfP_inj, hfP_ok⟩
    rw [hSRi_c] at hfR_inj hfR_ok
    rw [hSCi_c] at hfC_inj hfC_ok
    rw [hSMi_c] at hfM_inj hfM_ok
    rw [hSPi_c] at hfP_inj hfP_ok
    let selIdx : (Fin 4 × Fin (3 * v)) ⊕ Fin 3 → Fin n × Fin n × ZMod n × ZMod n := fun idx ↦
      match idx with
      | Sum.inl (c, y) =>
        if hc0 : c = 0 then
          if hy : y.val < 3 * v - t then
            (eR (fR y), dC (pC ⟨0, by decide⟩, y), dM (pM ⟨0, by decide⟩, y), dP (pP ⟨0, by decide⟩, y))
          else
            (edR ⟨y.val - (3 * v - 3 * k), by omega⟩, dC (pC ⟨0, by decide⟩, y), dM (pM ⟨0, by decide⟩, y), dP (pP ⟨0, by decide⟩, y))
        else if hc1 : c = 1 then
          if hy : y.val < 3 * v - t then
            (dR (pR ⟨1, by decide⟩, y), eC (fC y), dM (pM ⟨1, by decide⟩, y), dP (pP ⟨1, by decide⟩, y))
          else
            (dR (pR ⟨1, by decide⟩, y), edC ⟨y.val - (3 * v - 3 * k), by omega⟩, dM (pM ⟨1, by decide⟩, y), dP (pP ⟨1, by decide⟩, y))
        else if hc2 : c = 2 then
          if hy : y.val < 3 * v - t then
            (dR (pR ⟨2, by decide⟩, y), dC (pC ⟨2, by decide⟩, y), eM (fM y), dP (pP ⟨2, by decide⟩, y))
          else
            (dR (pR ⟨2, by decide⟩, y), dC (pC ⟨2, by decide⟩, y), edM ⟨y.val - (3 * v - 3 * k), by omega⟩, dP (pP ⟨2, by decide⟩, y))
        else
          if hy : y.val < 3 * v - t then
            (dR (pR ⟨3, by decide⟩, y), dC (pC ⟨3, by decide⟩, y), dM (pM ⟨3, by decide⟩, y), eP (fP y))
          else
            (dR (pR ⟨3, by decide⟩, y), dC (pC ⟨3, by decide⟩, y), dM (pM ⟨3, by decide⟩, y), edP ⟨y.val - (3 * v - 3 * k), by omega⟩)
      | Sum.inr j => w0 j
    let sel : Fin m_slots → Fin n × Fin n × ZMod n × ZMod n := fun i ↦ selIdx (eSlot i)
    have hsel_in : ∀ i : Fin m_slots, sel i ∈ opts i := by
      intro i
      dsimp only [sel, opts]
      cases hidx : eSlot i with
      | inr j => simp only [selIdx, optsIdx, Finset.mem_singleton]
      | inl p =>
        rcases p with ⟨c, y⟩
        dsimp only [selIdx, optsIdx]
        by_cases hc0 : c = 0
        · rw [dif_pos hc0, dif_pos hc0]
          by_cases hy1 : y.val < 3 * v - t
          · rw [dif_pos hy1]
            by_cases hy2 : 3 * v - 3 * k ≤ y.val
            · rw [dif_pos hy2]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hfR_ok y hy1).1)
            · rw [dif_neg hy2]; exact Finset.mem_image_of_mem _ (hfR_ok y hy1).1
          · rw [dif_neg hy1, dif_pos (by omega : 3 * v - 3 * k ≤ y.val)]
            exact Finset.mem_insert_self _ _
        · rw [dif_neg hc0, dif_neg hc0]
          by_cases hc1 : c = 1
          · rw [dif_pos hc1, dif_pos hc1]
            by_cases hy1 : y.val < 3 * v - t
            · rw [dif_pos hy1]
              by_cases hy2 : 3 * v - 3 * k ≤ y.val
              · rw [dif_pos hy2]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hfC_ok y hy1).1)
              · rw [dif_neg hy2]; exact Finset.mem_image_of_mem _ (hfC_ok y hy1).1
            · rw [dif_neg hy1, dif_pos (by omega : 3 * v - 3 * k ≤ y.val)]
              exact Finset.mem_insert_self _ _
          · rw [dif_neg hc1, dif_neg hc1]
            by_cases hc2 : c = 2
            · rw [dif_pos hc2, dif_pos hc2]
              by_cases hy1 : y.val < 3 * v - t
              · rw [dif_pos hy1]
                by_cases hy2 : 3 * v - 3 * k ≤ y.val
                · rw [dif_pos hy2]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hfM_ok y hy1).1)
                · rw [dif_neg hy2]; exact Finset.mem_image_of_mem _ (hfM_ok y hy1).1
              · rw [dif_neg hy1, dif_pos (by omega : 3 * v - 3 * k ≤ y.val)]
                exact Finset.mem_insert_self _ _
            · rw [dif_neg hc2, dif_neg hc2]
              by_cases hy1 : y.val < 3 * v - t
              · rw [dif_pos hy1]
                by_cases hy2 : 3 * v - 3 * k ≤ y.val
                · rw [dif_pos hy2]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hfP_ok y hy1).1)
                · rw [dif_neg hy2]; exact Finset.mem_image_of_mem _ (hfP_ok y hy1).1
              · rw [dif_neg hy1, dif_pos (by omega : 3 * v - 3 * k ≤ y.val)]
                exact Finset.mem_insert_self _ _
    -- Apply our single generic lemma part_proj_inj_and_im to all 4 parts!
    have hPR := part_proj_inj_and_im v k t hSRle (by omega) VXR ER DR W0R SR
      (Finset.Subset.trans hSRV Finset.subset_union_left) rfl hVXR_c hER_c hDR_c hW0R_c
      hDisj_VE_R hDR_disj hDisj_W0R eR heR_img edR rfl dR hdR_img wR rfl 0 pR fR hfR_inj
      (fun y hy hmem ↦ (hfR_ok y hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
    have hPC := part_proj_inj_and_im v k t hSRle (by omega) VXC EC DC W0C SC
      (Finset.Subset.trans hSCV Finset.subset_union_left) (by omega) hVXC_c hEC_c hDC_c hW0C_c
      hDisj_VE_C hDC_disj hDisj_W0C eC heC_img edC rfl dC hdC_img wC rfl 1 pC fC hfC_inj
      (fun y hy hmem ↦ (hfC_ok y hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
    have hPM := part_proj_inj_and_im v k t hSRle (by omega) VXM EM DM W0M SM
      (Finset.Subset.trans hSMV Finset.subset_union_left) (by omega) hVXM_c hEM_c hDM_c hW0M_c
      hDisj_VE_M hDM_disj hDisj_W0M eM heM_img edM rfl dM hdM_img wM rfl 2 pM fM hfM_inj
      (fun y hy hmem ↦ (hfM_ok y hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
    have hPP := part_proj_inj_and_im v k t hSRle (by omega) VXP EP DP W0P SP
      (Finset.Subset.trans hSPV Finset.subset_union_left) (by omega) hVXP_c hEP_c hDP_c hW0P_c
      hDisj_VE_P hDP_disj hDisj_W0P eP heP_img edP rfl dP hdP_img wP rfl 3 pP fP hfP_inj
      (fun y hy hmem ↦ (hfP_ok y hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
    have hproj1_eq : ∀ idx, (selIdx idx).1 = (match idx with
        | Sum.inl (c, y) => if hc : c = 0 then (if hy : y.val < 3 * v - t then eR (fR y) else edR ⟨y.val - (3 * v - 3 * k), by omega⟩) else dR (pR ⟨c, hc⟩, y)
        | Sum.inr j => wR j) := by
      intro idx; cases idx with
      | inr j => rfl
      | inl p =>
        rcases p with ⟨c, y⟩
        dsimp only [selIdx]
        by_cases hc0 : c = 0
        · rw [dif_pos hc0, dif_pos hc0]
          by_cases hy : y.val < 3 * v - t
          · rw [dif_pos hy, dif_pos hy]
          · rw [dif_neg hy, dif_neg hy]
        · rw [dif_neg hc0, dif_neg hc0]
          by_cases hc1 : c = 1
          · subst hc1; rw [dif_pos rfl]
            by_cases hy : y.val < 3 * v - t
            · rw [dif_pos hy]
            · rw [dif_neg hy]
          · rw [dif_neg hc1]
            by_cases hc2 : c = 2
            · subst hc2; rw [dif_pos rfl]
              by_cases hy : y.val < 3 * v - t
              · rw [dif_pos hy]
              · rw [dif_neg hy]
            · have hc3 : c = 3 := by revert hc0 hc1 hc2; fin_cases c <;> decide
              subst hc3; rw [dif_neg hc2]
              by_cases hy : y.val < 3 * v - t
              · rw [dif_pos hy]
              · rw [dif_neg hy]
    have hproj2_eq : ∀ idx, (selIdx idx).2.1 = (match idx with
        | Sum.inl (c, y) => if hc : c = 1 then (if hy : y.val < 3 * v - t then eC (fC y) else edC ⟨y.val - (3 * v - 3 * k), by omega⟩) else dC (pC ⟨c, hc⟩, y)
        | Sum.inr j => wC j) := by
      intro idx; cases idx with
      | inr j => rfl
      | inl p =>
        rcases p with ⟨c, y⟩
        dsimp only [selIdx]
        by_cases hc0 : c = 0
        · subst hc0; rw [dif_pos rfl, dif_neg (show (0 : Fin 4) ≠ 1 by decide)]
          by_cases hy : y.val < 3 * v - t
          · rw [dif_pos hy]
          · rw [dif_neg hy]
        · rw [dif_neg hc0]
          by_cases hc1 : c = 1
          · rw [dif_pos hc1, dif_pos hc1]
            by_cases hy : y.val < 3 * v - t
            · rw [dif_pos hy, dif_pos hy]
            · rw [dif_neg hy, dif_neg hy]
          · rw [dif_neg hc1, dif_neg hc1]
            by_cases hc2 : c = 2
            · subst hc2; rw [dif_pos rfl]
              by_cases hy : y.val < 3 * v - t
              · rw [dif_pos hy]
              · rw [dif_neg hy]
            · have hc3 : c = 3 := by revert hc0 hc1 hc2; fin_cases c <;> decide
              subst hc3; rw [dif_neg hc2]
              by_cases hy : y.val < 3 * v - t
              · rw [dif_pos hy]
              · rw [dif_neg hy]
    have hproj3_eq : ∀ idx, (selIdx idx).2.2.1 = (match idx with
        | Sum.inl (c, y) => if hc : c = 2 then (if hy : y.val < 3 * v - t then eM (fM y) else edM ⟨y.val - (3 * v - 3 * k), by omega⟩) else dM (pM ⟨c, hc⟩, y)
        | Sum.inr j => wM j) := by
      intro idx; cases idx with
      | inr j => rfl
      | inl p =>
        rcases p with ⟨c, y⟩
        dsimp only [selIdx]
        by_cases hc0 : c = 0
        · subst hc0; rw [dif_pos rfl, dif_neg (show (0 : Fin 4) ≠ 2 by decide)]
          by_cases hy : y.val < 3 * v - t
          · rw [dif_pos hy]
          · rw [dif_neg hy]
        · rw [dif_neg hc0]
          by_cases hc1 : c = 1
          · subst hc1; rw [dif_pos rfl, dif_neg (show (1 : Fin 4) ≠ 2 by decide)]
            by_cases hy : y.val < 3 * v - t
            · rw [dif_pos hy]
            · rw [dif_neg hy]
          · rw [dif_neg hc1]
            by_cases hc2 : c = 2
            · rw [dif_pos hc2, dif_pos hc2]
              by_cases hy : y.val < 3 * v - t
              · rw [dif_pos hy, dif_pos hy]
              · rw [dif_neg hy, dif_neg hy]
            · have hc3 : c = 3 := by revert hc0 hc1 hc2; fin_cases c <;> decide
              subst hc3; rw [dif_neg hc2, dif_neg hc2]
              by_cases hy : y.val < 3 * v - t
              · rw [dif_pos hy]
              · rw [dif_neg hy]
    have hproj4_eq : ∀ idx, (selIdx idx).2.2.2 = (match idx with
        | Sum.inl (c, y) => if hc : c = 3 then (if hy : y.val < 3 * v - t then eP (fP y) else edP ⟨y.val - (3 * v - 3 * k), by omega⟩) else dP (pP ⟨c, hc⟩, y)
        | Sum.inr j => wP j) := by
      intro idx; cases idx with
      | inr j => rfl
      | inl p =>
        rcases p with ⟨c, y⟩
        dsimp only [selIdx]
        by_cases hc0 : c = 0
        · subst hc0; rw [dif_pos rfl, dif_neg (show (0 : Fin 4) ≠ 3 by decide)]
          by_cases hy : y.val < 3 * v - t
          · rw [dif_pos hy]
          · rw [dif_neg hy]
        · rw [dif_neg hc0]
          by_cases hc1 : c = 1
          · subst hc1; rw [dif_pos rfl, dif_neg (show (1 : Fin 4) ≠ 3 by decide)]
            by_cases hy : y.val < 3 * v - t
            · rw [dif_pos hy]
            · rw [dif_neg hy]
          · rw [dif_neg hc1]
            by_cases hc2 : c = 2
            · subst hc2; rw [dif_pos rfl, dif_neg (show (2 : Fin 4) ≠ 3 by decide)]
              by_cases hy : y.val < 3 * v - t
              · rw [dif_pos hy]
              · rw [dif_neg hy]
            · have hc3 : c = 3 := by revert hc0 hc1 hc2; fin_cases c <;> decide
              subst hc3; rw [dif_neg hc2, dif_pos rfl]
              by_cases hy : y.val < 3 * v - t
              · rw [dif_pos hy, dif_pos hy]
              · rw [dif_neg hy, dif_neg hy]
    have hsel_inj1 : Function.Injective (fun i : Fin m_slots ↦ (sel i).1) := fun i j h ↦
      eSlot.injective (hPR.1 (by dsimp only [sel] at h; rwa [hproj1_eq, hproj1_eq] at h))
    have hsel_inj2 : Function.Injective (fun i : Fin m_slots ↦ (sel i).2.1) := fun i j h ↦
      eSlot.injective (hPC.1 (by dsimp only [sel] at h; rwa [hproj2_eq, hproj2_eq] at h))
    have hsel_inj3 : Function.Injective (fun i : Fin m_slots ↦ (sel i).2.2.1) := fun i j h ↦
      eSlot.injective (hPM.1 (by dsimp only [sel] at h; rwa [hproj3_eq, hproj3_eq] at h))
    have hsel_inj4 : Function.Injective (fun i : Fin m_slots ↦ (sel i).2.2.2) := fun i j h ↦
      eSlot.injective (hPP.1 (by dsimp only [sel] at h; rwa [hproj4_eq, hproj4_eq] at h))
    let Eact : Finset (Fin n × Fin n) :=
      (univ.filter fun j : Fin (3 * k) ↦ j.val < 3 * k - t).image ed
    have hEact_R : Eact.image Prod.fst = (univ.filter fun j : Fin (3 * k) ↦ j.val < 3 * k - t).image edR := by
      rw [Finset.image_image]; rfl
    have hEact_C : Eact.image Prod.snd = (univ.filter fun j : Fin (3 * k) ↦ j.val < 3 * k - t).image edC := by
      rw [Finset.image_image]; rfl
    have hEact_M : Eact.image dm = (univ.filter fun j : Fin (3 * k) ↦ j.val < 3 * k - t).image edM := by
      rw [Finset.image_image]; rfl
    have hEact_P : Eact.image dp = (univ.filter fun j : Fin (3 * k) ↦ j.val < 3 * k - t).image edP := by
      rw [Finset.image_image]; rfl
    have hImR : univ.image (fun i : Fin m_slots ↦ (sel i).1) = AR \ (SR ∪ Eact.image Prod.fst) := by
      rw [hEact_R, ← hPR.2]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, sel, hproj1_eq]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eSlot i, hi⟩, fun ⟨idx, hidx⟩ ↦ ⟨eSlot.symm idx, by rw [eSlot.apply_symm_apply, hidx]⟩⟩
    have hImC : univ.image (fun i : Fin m_slots ↦ (sel i).2.1) = AC \ (SC ∪ Eact.image Prod.snd) := by
      rw [hEact_C, ← hPC.2]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, sel, hproj2_eq]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eSlot i, hi⟩, fun ⟨idx, hidx⟩ ↦ ⟨eSlot.symm idx, by rw [eSlot.apply_symm_apply, hidx]⟩⟩
    have hImM : univ.image (fun i : Fin m_slots ↦ (sel i).2.2.1) = AM \ (SM ∪ Eact.image dm) := by
      rw [hEact_M, ← hPM.2]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, sel, hproj3_eq]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eSlot i, hi⟩, fun ⟨idx, hidx⟩ ↦ ⟨eSlot.symm idx, by rw [eSlot.apply_symm_apply, hidx]⟩⟩
    have hImP : univ.image (fun i : Fin m_slots ↦ (sel i).2.2.2) = AP \ (SP ∪ Eact.image dp) := by
      rw [hEact_P, ← hPP.2]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, sel, hproj4_eq]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨eSlot i, hi⟩, fun ⟨idx, hidx⟩ ↦ ⟨eSlot.symm idx, by rw [eSlot.apply_symm_apply, hidx]⟩⟩
    have hEact_match : ∀ p ∈ Eact, ∀ q ∈ Eact, p ≠ q →
        p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
      intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      exact hed_disj i j (fun h ↦ hpq (congrArg ed h))
    have hEphi := phi_zero_of_matching Eact (Eact.image Prod.fst) (Eact.image Prod.snd)
      (Eact.image dm) (Eact.image dp) hEact_match rfl rfl rfl rfl
    have hsubSR : SR ⊆ AR := fun r hr ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hSRV hr))))
    have hsubSC : SC ⊆ AC := fun c hc ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hSCV hc))))
    have hsubSM : SM ⊆ AM := fun m hm ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hSMV hm))))
    have hsubSP : SP ⊆ AP := fun u hu ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hSPV hu))))
    have hsubER : Eact.image Prod.fst ⊆ AR := by
      rw [hEact_R]; intro r hr; rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩; exact hedR_A j
    have hsubEC : Eact.image Prod.snd ⊆ AC := by
      rw [hEact_C]; intro c hc; rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩; exact hedC_A j
    have hsubEM : Eact.image dm ⊆ AM := by
      rw [hEact_M]; intro m hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; exact hedM_A j
    have hsubEP : Eact.image dp ⊆ AP := by
      rw [hEact_P]; intro u hu; rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; exact hedP_A j
    have hdSR : Disjoint SR (Eact.image Prod.fst) := by
      rw [hEact_R]; exact Disjoint.mono (Finset.Subset.trans hSRV Finset.subset_union_left)
        (Finset.image_subset_image (Finset.filter_subset _ _)) hDisj_VE_R
    have hdSC : Disjoint SC (Eact.image Prod.snd) := by
      rw [hEact_C]; exact Disjoint.mono (Finset.Subset.trans hSCV Finset.subset_union_left)
        (Finset.image_subset_image (Finset.filter_subset _ _)) hDisj_VE_C
    have hdSM : Disjoint SM (Eact.image dm) := by
      rw [hEact_M]; exact Disjoint.mono (Finset.Subset.trans hSMV Finset.subset_union_left)
        (Finset.image_subset_image (Finset.filter_subset _ _)) hDisj_VE_M
    have hdSP : Disjoint SP (Eact.image dp) := by
      rw [hEact_P]; exact Disjoint.mono (Finset.Subset.trans hSPV Finset.subset_union_left)
        (Finset.image_subset_image (Finset.filter_subset _ _)) hDisj_VE_P
    have hsum_sd : ∀ {α : Type} [DecidableEq α] (A X Y : Finset α) (g : α → ZMod n),
        X ⊆ A → Y ⊆ A → Disjoint X Y →
        ∑ a ∈ A \ (X ∪ Y), g a = (∑ a ∈ A, g a) - (∑ a ∈ X, g a) - ∑ a ∈ Y, g a := by
      intro α _ A X Y g hXA hYA hdisj
      have h1 := Finset.sum_sdiff (f := g) (Finset.union_subset hXA hYA)
      rw [Finset.sum_union hdisj] at h1
      linear_combination h1
    have hsR : ∀ g : Fin n → ZMod n, ∑ i : Fin m_slots, g (sel i).1 =
        (∑ r ∈ AR, g r) - (∑ r ∈ SR, g r) - ∑ r ∈ Eact.image Prod.fst, g r := fun g ↦ by
      rw [← Finset.sum_image (fun i _ j _ h ↦ hsel_inj1 h), hImR]
      exact hsum_sd AR SR (Eact.image Prod.fst) g hsubSR hsubER hdSR
    have hsC : ∀ g : Fin n → ZMod n, ∑ i : Fin m_slots, g (sel i).2.1 =
        (∑ c ∈ AC, g c) - (∑ c ∈ SC, g c) - ∑ c ∈ Eact.image Prod.snd, g c := fun g ↦ by
      rw [← Finset.sum_image (fun i _ j _ h ↦ hsel_inj2 h), hImC]
      exact hsum_sd AC SC (Eact.image Prod.snd) g hsubSC hsubEC hdSC
    have hsM : ∀ g : ZMod n → ZMod n, ∑ i : Fin m_slots, g (sel i).2.2.1 =
        (∑ m ∈ AM, g m) - (∑ m ∈ SM, g m) - ∑ m ∈ Eact.image dm, g m := fun g ↦ by
      rw [← Finset.sum_image (fun i _ j _ h ↦ hsel_inj3 h), hImM]
      exact hsum_sd AM SM (Eact.image dm) g hsubSM hsubEM hdSM
    have hsP : ∀ g : ZMod n → ZMod n, ∑ i : Fin m_slots, g (sel i).2.2.2 =
        (∑ u ∈ AP, g u) - (∑ u ∈ SP, g u) - ∑ u ∈ Eact.image dp, g u := fun g ↦ by
      rw [← Finset.sum_image (fun i _ j _ h ↦ hsel_inj4 h), hImP]
      exact hsum_sd AP SP (Eact.image dp) g hsubSP hsubEP hdSP
    rcases hBslot sel hsel_in (fun i j hne ↦ ⟨fun h ↦ hne (hsel_inj1 h),
        fun h ↦ hne (hsel_inj2 h), fun h ↦ hne (hsel_inj3 h), fun h ↦ hne (hsel_inj4 h)⟩)
      (by
        rw [hsM (fun x ↦ x), hsC (fun c ↦ (c.val : ZMod n)), hsR (fun r ↦ (r.val : ZMod n))]
        linear_combination hPhi_A.1 - hSphi.1 - hEphi.1)
      (by
        rw [hsP (fun x ↦ x), hsC (fun c ↦ (c.val : ZMod n)), hsR (fun r ↦ (r.val : ZMod n))]
        linear_combination hPhi_A.2.1 - hSphi.2.1 - hEphi.2.1)
      (by
        rw [hsM (fun x ↦ x ^ 2), hsP (fun x ↦ x ^ 2),
          hsR (fun r ↦ (r.val : ZMod n) ^ 2), hsC (fun c ↦ (c.val : ZMod n) ^ 2)]
        linear_combination hPhi_A.2.2 - hSphi.2.2 - hEphi.2.2) with
      ⟨M0, hM0m, hM0R, hM0C, hM0M, hM0P⟩
    rw [hImR] at hM0R; rw [hImC] at hM0C; rw [hImM] at hM0M; rw [hImP] at hM0P
    have hCR := combine_matching_sets BR AR SR (Eact.image Prod.fst) hARB hsubSR hsubER hdSR
    have hCC := combine_matching_sets BC AC SC (Eact.image Prod.snd) hACB hsubSC hsubEC hdSC
    have hCM := combine_matching_sets BM AM SM (Eact.image dm) hAMB hsubSM hsubEM hdSM
    have hCP := combine_matching_sets BP AP SP (Eact.image dp) hAPB hsubSP hsubEP hdSP
    refine ⟨M0 ∪ Eact, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp q hq hne
      rcases Finset.mem_union.mp hp with hp0 | hpE <;> rcases Finset.mem_union.mp hq with hq0 | hqE
      · exact hM0m p hp0 q hq0 hne
      · exact ⟨fun h ↦ Finset.disjoint_left.mp hCR.2 (hM0R ▸ Finset.mem_image_of_mem Prod.fst hp0) (h ▸ Finset.mem_image_of_mem Prod.fst hqE),
          fun h ↦ Finset.disjoint_left.mp hCC.2 (hM0C ▸ Finset.mem_image_of_mem Prod.snd hp0) (h ▸ Finset.mem_image_of_mem Prod.snd hqE),
          fun h ↦ Finset.disjoint_left.mp hCM.2 (hM0M ▸ Finset.mem_image_of_mem dm hp0) (h ▸ Finset.mem_image_of_mem dm hqE),
          fun h ↦ Finset.disjoint_left.mp hCP.2 (hM0P ▸ Finset.mem_image_of_mem dp hp0) (h ▸ Finset.mem_image_of_mem dp hqE)⟩
      · exact ⟨fun h ↦ Finset.disjoint_left.mp hCR.2 (hM0R ▸ Finset.mem_image_of_mem Prod.fst hq0) (h.symm ▸ Finset.mem_image_of_mem Prod.fst hpE),
          fun h ↦ Finset.disjoint_left.mp hCC.2 (hM0C ▸ Finset.mem_image_of_mem Prod.snd hq0) (h.symm ▸ Finset.mem_image_of_mem Prod.snd hpE),
          fun h ↦ Finset.disjoint_left.mp hCM.2 (hM0M ▸ Finset.mem_image_of_mem dm hq0) (h.symm ▸ Finset.mem_image_of_mem dm hpE),
          fun h ↦ Finset.disjoint_left.mp hCP.2 (hM0P ▸ Finset.mem_image_of_mem dp hq0) (h.symm ▸ Finset.mem_image_of_mem dp hpE)⟩
      · exact hEact_match p hpE q hqE hne
    · rw [Finset.image_union, hM0R, hCR.1]
    · rw [Finset.image_union, hM0C, hCC.1]
    · rw [Finset.image_union, hM0M, hCM.1]
    · rw [Finset.image_union, hM0P, hCP.1]
  rcases hAbs ∅ ∅ ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _)
    (Finset.empty_subset _) (Finset.empty_subset _) (by simp) rfl rfl rfl
    (by simp) with ⟨Mfull, hMfullm, hMfullR, hMfullC, hMfullM, hMfullP⟩
  simp only [Finset.sdiff_empty] at hMfullR hMfullC hMfullM hMfullP
  have hPhi_B := phi_zero_of_matching Mfull BR BC BM BP hMfullm hMfullR hMfullC hMfullM hMfullP
  refine ⟨BR, BC, BM, BP,
    fun r hr ↦ hARB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hr)))),
    fun c hc ↦ hACB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc)))),
    fun m hm ↦ hAMB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))),
    fun u hu ↦ hAPB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hu)))),
    hBRc, hBCc, hBMc, hBPc, hPhi_B.1, hPhi_B.2.1, hPhi_B.2.2, ?_⟩
  intro SR SC SM SP hSRV hSCV hSMV hSPV hSRle hSRSC hSRSM hSRSP hφ
  rcases hφ with ⟨φ, hφR, hφC, hφM, hφP, _⟩
  exact hAbs SR SC SM SP hSRV hSCV hSMV hSPV hSRle hSRSC hSRSM hSRSP
    (phi_zero_of_signed SR SC SM SP φ hφR hφC hφM hφP)

/-- Pure graph-theoretic robustly matchable bipartite graph of constant degree `<= C`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, ∀ k : ℕ, 3 * k ≤ v / 100 →
  ∃ adj : Fin (3 * v) → Finset (Fin (3 * v)), (∀ y, (adj y).card ≤ C) ∧
  ∀ S : Finset (Fin (3 * v)), (∀ x ∈ S, x.val < v) → S.card ≤ 3 * k →
  ∃ f : Fin (3 * v) → Fin (3 * v),
    (∀ y₁ y₂ : Fin (3 * v), y₁.val < 3 * v - S.card → y₂.val < 3 * v - S.card →
      f y₁ = f y₂ → y₁ = y₂) ∧
    ∀ y : Fin (3 * v), y.val < 3 * v - S.card → f y ∈ adj y ∧ f y ∉ S

/-- Bounded-choice zero-sum slot absorber extension of an equal-size universe `A` to size `s`. -/
def H2 : Prop :=
  ∀ D : ℕ, 0 < D → ∀ᶠ n : ℕ in toroidalDegrees,
  let L := Nat.log 2 n; let s := n / L ^ 50; let v := n / L ^ 60
  let F := Finset (Fin n); let G := Finset (ZMod n); let Q := Fin n × Fin n × ZMod n × ZMod n
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  ∀ (m : ℕ) (AR AC : F) (AM AP : G) (opts : Fin m → Finset Q),
  m ≤ 13 * v → AR.card ≤ 13 * v → AR.card = AC.card → AR.card = AM.card → AR.card = AP.card →
  (∀ i, (opts i).card ≤ D) →
  (∀ i, ∀ q ∈ opts i, q.1 ∈ AR ∧ q.2.1 ∈ AC ∧ q.2.2.1 ∈ AM ∧ q.2.2.2 ∈ AP) →
  ∃ (BR BC : F) (BM BP : G), AR ⊆ BR ∧ AC ⊆ BC ∧ AM ⊆ BM ∧ AP ⊆ BP ∧
  BR.card = s ∧ BC.card = s ∧ BM.card = s ∧ BP.card = s ∧
  ∀ sel : Fin m → Q, (∀ i, sel i ∈ opts i) →
  (∀ i j, i ≠ j → (sel i).1 ≠ (sel j).1 ∧ (sel i).2.1 ≠ (sel j).2.1 ∧
    (sel i).2.2.1 ≠ (sel j).2.2.1 ∧ (sel i).2.2.2 ≠ (sel j).2.2.2) →
  (∑ i, (sel i).2.2.1) = (∑ i, ((sel i).2.1.val : ZMod n)) - (∑ i, ((sel i).1.val : ZMod n)) →
  (∑ i, (sel i).2.2.2) = (∑ i, ((sel i).2.1.val : ZMod n)) + (∑ i, ((sel i).1.val : ZMod n)) →
  (∑ i, (sel i).2.2.1 ^ 2) + (∑ i, (sel i).2.2.2 ^ 2) =
    2 * ((∑ i, ((sel i).1.val : ZMod n) ^ 2) + (∑ i, ((sel i).2.1.val : ZMod n) ^ 2)) →
  ∃ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
  M.image Prod.fst = (BR \ AR) ∪ univ.image (fun i ↦ (sel i).1) ∧
  M.image Prod.snd = (BC \ AC) ∪ univ.image (fun i ↦ (sel i).2.1) ∧
  M.image dm = (BM \ AM) ∪ univ.image (fun i ↦ (sel i).2.2.1) ∧
  M.image dp = (BP \ AP) ∪ univ.image (fun i ↦ (sel i).2.2.2)

theorem main : H1 → H2 →
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  rcases h1 with ⟨C, _, h1_ev⟩
  have h2_ev := h2 (C + 1) (by omega)
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hv_ev : ∀ᶠ n : ℕ in toroidalDegrees,
      let v := n / (Nat.log 2 n) ^ 60
      ∀ k : ℕ, 3 * k ≤ v / 100 →
        ∃ adj : Fin (3 * v) → Finset (Fin (3 * v)), (∀ y, (adj y).card ≤ C) ∧
        ∀ S : Finset (Fin (3 * v)), (∀ x ∈ S, x.val < v) → S.card ≤ 3 * k →
        ∃ f : Fin (3 * v) → Fin (3 * v),
          (∀ y₁ y₂ : Fin (3 * v), y₁.val < 3 * v - S.card → y₂.val < 3 * v - S.card →
            f y₁ = f y₂ → y₁ = y₂) ∧
          ∀ y : Fin (3 * v), y.val < 3 * v - S.card → f y ∈ adj y ∧ f y ∉ S :=
    Filter.Eventually.filter_mono inf_le_left ((div_natLog_pow_tendsto 60).eventually h1_ev)
  have hbig : ∀ᶠ n : ℕ in toroidalDegrees,
      let L := Nat.log 2 n; let v := n / L ^ 60; let k := n / L ^ 200
      100 ≤ L ∧ 100 ≤ v ∧ 3 * k ≤ v / 100 ∧ 100 * v + 100 < n := by
    refine Filter.Eventually.filter_mono inf_le_left ?_
    filter_upwards [Filter.eventually_ge_atTop (2 ^ 100), natLog_pow_eventually_le 60 200] with n hn100 hn60
    dsimp only
    set L := Nat.log 2 n; set v := n / L ^ 60; set k := n / L ^ 200
    have hL100 : 100 ≤ L := Nat.le_log_of_pow_le (by norm_num) hn100
    have hLpos : 0 < L ^ 60 := by positivity
    have hv100 : 100 ≤ v := (Nat.le_div_iff_mul_le hLpos).mpr (by nlinarith)
    have h100v : 100 * v + 100 < n := by
      have hv_mul : v * L ^ 60 ≤ n := Nat.div_mul_le_self n (L ^ 60)
      have hL60_big : 200 ≤ L ^ 60 := le_trans (by norm_num) (Nat.pow_le_pow_left hL100 60)
      nlinarith
    have h3k : 3 * k ≤ v / 100 := by
      have hL140 : 1000 * L ^ 60 ≤ L ^ 200 := by
        rw [show L ^ 200 = L ^ 140 * L ^ 60 by rw [← pow_add]]
        exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hL100 140))
      have hk_mul : k * L ^ 200 ≤ n := Nat.div_mul_le_self n (L ^ 200)
      have hv_lt : n < (v + 1) * L ^ 60 := by
        calc n < v * L ^ 60 + L ^ 60 := Nat.lt_div_mul_add hLpos
          _ = (v + 1) * L ^ 60 := by ring
      have h1000k : 1000 * k < v + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
        (le_trans (by calc 1000 * k * L ^ 60 = k * (1000 * L ^ 60) := by ring
          _ ≤ k * L ^ 200 := Nat.mul_le_mul_left k hL140) hk_mul) hv_lt)
      omega
    exact ⟨hL100, hv100, h3k, h100v⟩
  filter_upwards [h2_ev, hmod, hv_ev, hbig] with n h2n hmodn hvn hbign
  dsimp only at h2n hvn hbign ⊢
  rcases hbign with ⟨hL100, hv100, h3k_le, h100v⟩
  have : NeZero n := ⟨by omega⟩
  have hodd : Odd n := by rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  rcases hvn (n / (Nat.log 2 n) ^ 200) h3k_le with ⟨adj, hadj_deg, hadj_match⟩
  intro VR VC VM VP hVRc hVCc hVMc hVPc
  exact slot_assembly hodd h3k_le h100v hv100 VR VC VM VP hVRc hVCc hVMc hVPc
    adj hadj_deg hadj_match h2n

end OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2
