import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2

open scoped BigOperators

private lemma ncard_eq_card_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {v : Fin n | p v}.ncard = (Finset.univ.filter p).card := by
  have h : {v : Fin n | p v} = ((Finset.univ.filter p : Finset (Fin n)) : Set (Fin n)) := by
    ext v
    simp
  rw [h, Set.ncard_coe_finset]

private lemma sum_ite_one_zero {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (∑ v : Fin n, if p v then (1 : ℤ) else 0) = ({v : Fin n | p v}.ncard : ℤ) := by
  rw [Finset.sum_boole, ncard_eq_card_filter]

private def a {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) : ℤ :=
  if G.Adj x y then 1 else 0

private def H {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) : ℤ :=
  1 - 2 * a G x y

private def T {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y z : Fin n) : ℤ :=
  ∑ w : Fin n, H G x w * H G y w * H G z w

private lemma a_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    a G x y = a G y x := by
  simp [a, G.adj_comm]

private lemma H_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    H G x y = H G y x := by
  simp [H, a_symm]

private lemma H_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :
    H G x x = 1 := by
  simp [H, a, G.loopless.irrefl x]

private lemma H_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    H G x y * H G x y = 1 := by
  unfold H a
  split_ifs <;> norm_num

private lemma H_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {x y : Fin n}
    (h : G.Adj x y) : H G x y = -1 := by
  simp [H, a, h]

private lemma H_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {x y : Fin n}
    (h : ¬ G.Adj x y) : H G x y = 1 := by
  simp [H, a, h]

private lemma sum_a {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :
    ∑ w : Fin n, a G x w = ({v : Fin n | G.Adj v x}.ncard : ℤ) := by
  have h : (fun w : Fin n => a G x w) = fun w => if G.Adj w x then (1 : ℤ) else 0 := by
    funext w
    simp [a, G.adj_comm]
  rw [h, sum_ite_one_zero]

private lemma sum_a_mul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    ∑ w : Fin n, a G x w * a G y w = ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) := by
  have h : (fun w : Fin n => a G x w * a G y w) =
      fun w => if G.Adj w x ∧ G.Adj w y then (1 : ℤ) else 0 := by
    funext w
    by_cases hx : G.Adj x w <;> by_cases hy : G.Adj y w <;>
      simp [a, G.adj_comm w x, G.adj_comm w y, hx, hy]
  rw [h, sum_ite_one_zero]

private lemma sum_a_mul₃ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y z : Fin n) :
    ∑ w : Fin n, a G x w * a G y w * a G z w =
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) := by
  have h : (fun w : Fin n => a G x w * a G y w * a G z w) =
      fun w => if G.Adj w x ∧ G.Adj w y ∧ G.Adj w z then (1 : ℤ) else 0 := by
    funext w
    by_cases hx : G.Adj x w <;> by_cases hy : G.Adj y w <;> by_cases hz : G.Adj z w <;>
      simp [a, G.adj_comm w x, G.adj_comm w y, G.adj_comm w z, hx, hy, hz]
  rw [h, sum_ite_one_zero]

private lemma sum_H {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (x : Fin n) :
    ∑ w : Fin n, H G x w = 4 * m := by
  have h1 : ∑ w : Fin n, H G x w = (n : ℤ) - 2 * ∑ w : Fin n, a G x w := by
    unfold H
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [h1, sum_a, hdeg x, hn]
  ring

private lemma sum_H_mul {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (hpair : ∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m)
    (x y : Fin n) :
    ∑ w : Fin n, H G x w * H G y w = if x = y then (n : ℤ) else 0 := by
  split_ifs with hxy
  · subst hxy
    simp [H_sq]
  · have hexp : ∀ w : Fin n, H G x w * H G y w =
        1 - 2 * a G x w - 2 * a G y w + 4 * (a G x w * a G y w) := by
      intro w
      unfold H
      ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [sum_a, sum_a, sum_a_mul, hdeg x, hdeg y, hpair x y hxy, hn]
    ring

private lemma T_eq_of_distinct {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (hpair : ∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m)
    {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    T G x y z = 16 * m ^ 2 - 12 * m -
      8 * ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) := by
  have hexp : ∀ w : Fin n, H G x w * H G y w * H G z w =
      1 - 2 * a G x w - 2 * a G y w - 2 * a G z w +
      4 * (a G x w * a G y w) + 4 * (a G y w * a G z w) + 4 * (a G x w * a G z w) -
      8 * (a G x w * a G y w * a G z w) := by
    intro w
    unfold H
    ring
  unfold T
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [sum_a, sum_a, sum_a, sum_a_mul, sum_a_mul, sum_a_mul, sum_a_mul₃,
    hdeg x, hdeg y, hdeg z, hpair x y hxy, hpair y z hyz, hpair x z hxz, hn]
  ring

private lemma T_comm_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y z : Fin n) :
    T G x y z = T G y x z := by
  unfold T
  exact Finset.sum_congr rfl fun w _ => by ring

private lemma T_comm_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y z : Fin n) :
    T G x y z = T G x z y := by
  unfold T
  exact Finset.sum_congr rfl fun w _ => by ring

private lemma T_self_left {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (x y : Fin n) :
    T G x y x = 4 * m := by
  unfold T
  have h1 : ∀ w : Fin n, H G x w * H G y w * H G x w = H G y w := by
    intro w
    calc H G x w * H G y w * H G x w = (H G x w * H G x w) * H G y w := by ring
      _ = 1 * H G y w := by rw [H_sq]
      _ = H G y w := one_mul _
  simp_rw [h1]
  exact sum_H G hn hdeg y

private lemma T_self_right {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (x y : Fin n) :
    T G x y y = 4 * m := by
  rw [T_comm_left]
  exact T_self_left G hn hdeg y x

private lemma sum_T {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (hpair : ∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m)
    {x y : Fin n} (hxy : x ≠ y) :
    ∑ z : Fin n, T G x y z = 0 := by
  unfold T
  rw [Finset.sum_comm]
  have h1 : ∀ w : Fin n, ∑ z : Fin n, H G x w * H G y w * H G z w =
      (H G x w * H G y w) * (4 * m) := by
    intro w
    rw [← Finset.mul_sum]
    congr 1
    simpa [H_symm] using sum_H G hn hdeg w
  simp_rw [h1, ← Finset.sum_mul]
  rw [sum_H_mul G hn hdeg hpair x y, if_neg hxy, zero_mul]

private lemma sum_T_sq {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (hpair : ∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m)
    (x y : Fin n) :
    ∑ z : Fin n, (T G x y z) ^ 2 = (n : ℤ) ^ 2 := by
  have hsq : ∀ z : Fin n, (T G x y z) ^ 2 =
      ∑ w : Fin n, ∑ u : Fin n,
        (H G x w * H G y w * H G x u * H G y u) * (H G w z * H G u z) := by
    intro z
    unfold T
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [H_symm G z w, H_symm G z u]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hmid : ∀ w : Fin n,
      ∑ z : Fin n, ∑ u : Fin n,
        (H G x w * H G y w * H G x u * H G y u) * (H G w z * H G u z) = (n : ℤ) := by
    intro w
    rw [Finset.sum_comm]
    have hin : ∀ u : Fin n,
        ∑ z : Fin n, (H G x w * H G y w * H G x u * H G y u) * (H G w z * H G u z) =
          if w = u then (n : ℤ) else 0 := by
      intro u
      rw [← Finset.mul_sum, sum_H_mul G hn hdeg hpair w u]
      split_ifs with hwu
      · subst hwu
        have h1 : H G x w * H G y w * H G x w * H G y w = 1 := by
          calc H G x w * H G y w * H G x w * H G y w
              = (H G x w * H G x w) * (H G y w * H G y w) := by ring
            _ = 1 * 1 := by rw [H_sq, H_sq]
            _ = 1 := by ring
        rw [h1, one_mul]
      · ring
    simp_rw [hin]
    simp
  simp_rw [hmid]
  simp [sq]

private lemma sum_target {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (hpair : ∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m)
    {x y : Fin n} (hxy : x ≠ y) :
    ∑ z : Fin n, (4 * m * H G x y * H G y z * H G z x) = 0 := by
  have h1 : ∀ z : Fin n,
      4 * m * H G x y * H G y z * H G z x = (4 * m * H G x y) * (H G y z * H G x z) := by
    intro z
    rw [H_symm G z x]
    ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [sum_H_mul G hn hdeg hpair y x, if_neg hxy.symm, mul_zero]

private lemma sum_target_sq {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2) (x y : Fin n) :
    ∑ z : Fin n, (4 * m * H G x y * H G y z * H G z x) ^ 2 = (n : ℤ) ^ 2 := by
  have h1 : ∀ z : Fin n, (4 * m * H G x y * H G y z * H G z x) ^ 2 = (n : ℤ) := by
    intro z
    calc (4 * m * H G x y * H G y z * H G z x) ^ 2
        = 16 * m ^ 2 * (H G x y * H G x y) * (H G y z * H G y z) * (H G z x * H G z x) := by ring
      _ = 16 * m ^ 2 * 1 * 1 * 1 := by rw [H_sq, H_sq, H_sq]
      _ = (n : ℤ) := by rw [hn]; ring
  simp_rw [h1]
  simp [sq]

private lemma eq_of_sum_and_sum_sq_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℤ) (S : Finset α) (c : ℤ)
    (hsum : ∑ z, f z = ∑ z, g z)
    (hsq : ∑ z, (f z) ^ 2 = ∑ z, (g z) ^ 2)
    (hout : ∀ z, z ∉ S → f z = g z)
    (hin : ∀ z ∈ S, g z = c) :
    ∀ z, f z = g z := by
  have hS_sum : ∑ z ∈ S, f z = ∑ z ∈ S, c := by
    have hcomp : ∑ z ∈ Sᶜ, f z = ∑ z ∈ Sᶜ, g z :=
      Finset.sum_congr rfl fun z hz => hout z (by simpa using hz)
    have hfg : ∑ z ∈ S, f z = ∑ z ∈ S, g z := by
      have hf := Finset.sum_add_sum_compl S f
      have hg := Finset.sum_add_sum_compl S g
      linarith
    rw [hfg]
    exact Finset.sum_congr rfl fun z hz => hin z hz
  have hS_sq : ∑ z ∈ S, (f z) ^ 2 = ∑ z ∈ S, c ^ 2 := by
    have hcomp : ∑ z ∈ Sᶜ, (f z) ^ 2 = ∑ z ∈ Sᶜ, (g z) ^ 2 :=
      Finset.sum_congr rfl fun z hz => by rw [hout z (by simpa using hz)]
    have hfg : ∑ z ∈ S, (f z) ^ 2 = ∑ z ∈ S, (g z) ^ 2 := by
      have hf := Finset.sum_add_sum_compl S (fun z => (f z) ^ 2)
      have hg := Finset.sum_add_sum_compl S (fun z => (g z) ^ 2)
      linarith
    rw [hfg]
    exact Finset.sum_congr rfl fun z hz => by rw [hin z hz]
  have hvar : ∑ z ∈ S, (f z - c) ^ 2 = 0 := by
    have hexp : ∀ z ∈ S, (f z - c) ^ 2 = (f z) ^ 2 - 2 * c * f z + c ^ 2 := by
      intro z _
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hS_sq, hS_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  intro z
  by_cases hz : z ∈ S
  · have hzero : (f z - c) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg (f w - c))).mp hvar z hz
    have hfc : f z = c := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    rw [hfc, hin z hz]
  · exact hout z hz

private lemma T_eq_of_adj {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (hpair : ∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m)
    (htri : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - m)
    (hcher : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → ¬ G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - 2 * m)
    {x y : Fin n} (hadj : G.Adj x y) :
    ∀ z : Fin n, T G x y z = 4 * m * H G x y * H G y z * H G z x := by
  have hxy : x ≠ y := G.ne_of_adj hadj
  let S : Finset (Fin n) :=
    Finset.univ.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z
  refine eq_of_sum_and_sum_sq_eq (fun z => T G x y z)
    (fun z => 4 * m * H G x y * H G y z * H G z x) S (-4 * m) ?_ ?_ ?_ ?_
  · rw [sum_T G hn hdeg hpair hxy, sum_target G hn hdeg hpair hxy]
  · rw [sum_T_sq G hn hdeg hpair x y, sum_target_sq G hn x y]
  · intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_cases hzx : z = x
    · subst z
      rw [T_self_left G hn hdeg x y, H_self, H_symm G y x]
      calc 4 * m = 4 * m * (H G x y * H G x y) * 1 := by rw [H_sq]; ring
        _ = 4 * m * H G x y * H G x y * 1 := by ring
    · by_cases hzy : z = y
      · subst z
        rw [T_self_right G hn hdeg x y, H_self, H_symm G y x]
        calc 4 * m = 4 * m * (H G x y * H G x y) := by rw [H_sq]; ring
          _ = 4 * m * H G x y * 1 * H G x y := by ring
      · have hxz : x ≠ z := Ne.symm hzx
        have hyz : y ≠ z := Ne.symm hzy
        by_cases haxz : G.Adj x z
        · by_cases hayz : G.Adj y z
          · rw [T_eq_of_distinct G hn hdeg hpair hxy hyz hxz,
              htri x y z hxy hyz hxz hadj hayz haxz,
              H_adj G hadj, H_adj G hayz, H_adj G haxz.symm]
            ring
          · have hc : ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) =
                2 * m ^ 2 - 2 * m := by
              have hset : {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z} =
                  {v : Fin n | G.Adj v y ∧ G.Adj v x ∧ G.Adj v z} := by
                ext v
                exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
              rw [hset]
              exact hcher y x z hxy.symm hxz hyz hadj.symm haxz hayz
            rw [T_eq_of_distinct G hn hdeg hpair hxy hyz hxz, hc,
              H_adj G hadj, H_not_adj G hayz, H_adj G haxz.symm]
            ring
        · have hayz : G.Adj y z := by tauto
          rw [T_eq_of_distinct G hn hdeg hpair hxy hyz hxz,
            hcher x y z hxy hyz hxz hadj hayz haxz,
            H_adj G hadj, H_adj G hayz, H_not_adj G (fun h => haxz h.symm)]
          ring
  · intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨_, _, haxz, hayz⟩
    rw [H_adj G hadj, H_not_adj G hayz, H_not_adj G (fun h => haxz h.symm)]
    ring

private lemma T_eq_of_ne {n : ℕ} {m : ℤ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : (n : ℤ) = 16 * m ^ 2)
    (hdeg : ∀ x : Fin n, ({v : Fin n | G.Adj v x}.ncard : ℤ) = 8 * m ^ 2 - 2 * m)
    (hpair : ∀ x y : Fin n, x ≠ y →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard : ℤ) = 4 * m ^ 2 - 2 * m)
    (htri : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - m)
    (hcher : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      G.Adj x y → G.Adj y z → ¬ G.Adj x z →
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) = 2 * m ^ 2 - 2 * m)
    {x y : Fin n} (hxy : x ≠ y) :
    ∀ z : Fin n, T G x y z = 4 * m * H G x y * H G y z * H G z x := by
  by_cases hadj : G.Adj x y
  · exact T_eq_of_adj G hn hdeg hpair htri hcher hadj
  · let S : Finset (Fin n) :=
      Finset.univ.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z
    refine eq_of_sum_and_sum_sq_eq (fun z => T G x y z)
      (fun z => 4 * m * H G x y * H G y z * H G z x) S (4 * m) ?_ ?_ ?_ ?_
    · rw [sum_T G hn hdeg hpair hxy, sum_target G hn hdeg hpair hxy]
    · rw [sum_T_sq G hn hdeg hpair x y, sum_target_sq G hn x y]
    · intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_cases hzx : z = x
      · subst z
        rw [T_self_left G hn hdeg x y, H_self, H_symm G y x]
        calc 4 * m = 4 * m * (H G x y * H G x y) * 1 := by rw [H_sq]; ring
          _ = 4 * m * H G x y * H G x y * 1 := by ring
      · by_cases hzy : z = y
        · subst z
          rw [T_self_right G hn hdeg x y, H_self, H_symm G y x]
          calc 4 * m = 4 * m * (H G x y * H G x y) := by rw [H_sq]; ring
            _ = 4 * m * H G x y * 1 * H G x y := by ring
        · by_cases haxz : G.Adj x z
          · rw [T_comm_right, T_eq_of_adj G hn hdeg hpair htri hcher haxz y,
              H_symm G x z, H_symm G z y, H_symm G y x]
            ring
          · have hayz : G.Adj y z := by tauto
            rw [T_comm_left, T_comm_right, T_eq_of_adj G hn hdeg hpair htri hcher hayz x]
            ring
    · intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨_, _, haxz, hayz⟩
      rw [H_not_adj G hadj, H_not_adj G hayz, H_not_adj G (fun h => haxz h.symm)]
      ring

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m G _hm hn hdeg hpair htri hcher x y z hxy hyz hxz
  classical
  have hT := OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.T_eq_of_ne G hn hdeg hpair htri hcher hxy z
  have hTd := OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.T_eq_of_distinct G hn hdeg hpair hxy hyz hxz
  have heq : 16 * m ^ 2 - 12 * m -
      8 * ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) =
      4 * m * OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H G x y *
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H G y z *
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H G z x := by
    linarith
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G h1,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G h2,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G (fun h => h3 h.symm)] at heq
      linarith
    · rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h1,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h2,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G (fun h => h3 h.symm)] at heq
      linarith
    · rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h1,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G h2,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h3.symm] at heq
      linarith
    · rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G h1,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h2,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h3.symm] at heq
      linarith
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h1,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G h2,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G (fun h => h3 h.symm)] at heq
      linarith
    · rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G h1,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h2,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G (fun h => h3 h.symm)] at heq
      linarith
    · rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G h1,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_not_adj G h2,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h3.symm] at heq
      linarith
    · rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h1,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h2,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H2.H_adj G h3.symm] at heq
      linarith
