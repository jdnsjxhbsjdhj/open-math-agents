import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1

private lemma card_filter_eq_ncard {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = {v : Fin n | p v}.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp

private noncomputable def adjInt {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : ℤ :=
  open Classical in if G.Adj x y then 1 else 0

private noncomputable def bMat {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) (x y : Fin n) : ℤ :=
  1 - ((q : ℤ) + 1) * adjInt G x y

private noncomputable def mMat {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) (x y : Fin n) : ℤ :=
  open Classical in
  if x = y then (q : ℤ) ^ 2 else if G.Adj x y then -(q : ℤ) else 1

private lemma adjInt_symm {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) :
    adjInt G x y = adjInt G y x := by
  unfold adjInt
  by_cases h : G.Adj x y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

private lemma adjInt_self {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    adjInt G x x = 0 := by
  unfold adjInt
  simp

private lemma adjInt_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) :
    0 ≤ adjInt G x y := by
  unfold adjInt
  split_ifs <;> norm_num

private lemma mMat_symm {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) (x y : Fin n) :
    mMat q G x y = mMat q G y x := by
  unfold mMat
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := Ne.symm hxy
    rw [if_neg hxy, if_neg hyx]
    by_cases hadj : G.Adj x y
    · rw [if_pos hadj, if_pos hadj.symm]
    · rw [if_neg hadj, if_neg (fun h => hadj h.symm)]

private lemma mMat_eq_bMat_of_ne {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) {x y : Fin n}
    (h : x ≠ y) : mMat q G x y = bMat q G x y := by
  unfold mMat bMat adjInt
  rw [if_neg h]
  by_cases hadj : G.Adj x y
  · rw [if_pos hadj, if_pos hadj]; ring
  · rw [if_neg hadj, if_neg hadj]; ring

private lemma mMat_self {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) (x : Fin n) :
    mMat q G x x = (q : ℤ) ^ 2 := by
  unfold mMat
  simp

private lemma bMat_self {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) (x : Fin n) :
    bMat q G x x = 1 := by
  unfold bMat
  rw [adjInt_self]
  ring

private lemma bMat_of_adj {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) {x y : Fin n}
    (h : G.Adj x y) : bMat q G x y = -(q : ℤ) := by
  unfold bMat adjInt
  rw [if_pos h]
  ring

private lemma bMat_of_not_adj {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) {x y : Fin n}
    (h : ¬ G.Adj x y) : bMat q G x y = 1 := by
  unfold bMat adjInt
  rw [if_neg h]
  ring

private lemma sum_adjInt {n q : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1)) (x : Fin n) :
    ∑ v : Fin n, adjInt G x v = (q : ℤ) * ((q : ℤ) ^ 2 + 1) := by
  have h1 : ∑ v : Fin n, adjInt G x v = ∑ v : Fin n, adjInt G v x :=
    Finset.sum_congr rfl (fun v _ => adjInt_symm G x v)
  rw [h1]
  unfold adjInt
  classical
  rw [Finset.sum_boole, card_filter_eq_ncard, hdeg x]
  push_cast
  ring

private lemma sum_adjInt_mul_self {n q : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1)) (x : Fin n) :
    ∑ v : Fin n, adjInt G x v * adjInt G x v = (q : ℤ) * ((q : ℤ) ^ 2 + 1) := by
  have hsq : ∀ v : Fin n, adjInt G x v * adjInt G x v = adjInt G x v := by
    intro v
    unfold adjInt
    split_ifs <;> ring
  simp_rw [hsq]
  exact sum_adjInt G hdeg x

private lemma sum_adjInt_mul_adj {n q : ℕ} (G : SimpleGraph (Fin n)) (hq : 2 ≤ q)
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    {x y : Fin n} (hadj : G.Adj x y) :
    ∑ v : Fin n, adjInt G x v * adjInt G y v = (q : ℤ) - 1 := by
  classical
  have hterm : ∀ v : Fin n,
      adjInt G x v * adjInt G y v = if (G.Adj v x ∧ G.Adj v y) then (1 : ℤ) else 0 := by
    intro v
    unfold adjInt
    by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y
    · rw [if_pos hx.symm, if_pos hy.symm, if_pos ⟨hx, hy⟩]; ring
    · rw [if_pos hx.symm, if_neg (fun h => hy h.symm), if_neg (fun h => hy h.2)]; ring
    · rw [if_neg (fun h => hx h.symm), if_pos hy.symm, if_neg (fun h => hx h.1)]; ring
    · rw [if_neg (fun h => hx h.symm), if_neg (fun h => hy h.symm), if_neg (fun h => hx h.1)]; ring
  simp_rw [hterm]
  rw [Finset.sum_boole, card_filter_eq_ncard, (hsrg x y hadj.ne).1 hadj]
  have h1 : 1 ≤ q := by omega
  rw [Nat.cast_sub h1]
  simp

private lemma sum_adjInt_mul_nonadj {n q : ℕ} (G : SimpleGraph (Fin n))
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    {x y : Fin n} (hne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    ∑ v : Fin n, adjInt G x v * adjInt G y v = (q : ℤ) ^ 2 + 1 := by
  classical
  have hterm : ∀ v : Fin n,
      adjInt G x v * adjInt G y v = if (G.Adj v x ∧ G.Adj v y) then (1 : ℤ) else 0 := by
    intro v
    unfold adjInt
    by_cases hx : G.Adj v x <;> by_cases hy : G.Adj v y
    · rw [if_pos hx.symm, if_pos hy.symm, if_pos ⟨hx, hy⟩]; ring
    · rw [if_pos hx.symm, if_neg (fun h => hy h.symm), if_neg (fun h => hy h.2)]; ring
    · rw [if_neg (fun h => hx h.symm), if_pos hy.symm, if_neg (fun h => hx h.1)]; ring
    · rw [if_neg (fun h => hx h.symm), if_neg (fun h => hy h.symm), if_neg (fun h => hx h.1)]; ring
  simp_rw [hterm]
  rw [Finset.sum_boole, card_filter_eq_ncard, (hsrg x y hne).2 hnadj]
  push_cast
  ring

private lemma sum_bMat_mul {n q : ℕ} (G : SimpleGraph (Fin n))
    (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (u v : Fin n) :
    ∑ w : Fin n, bMat q G u w * bMat q G v w =
      ((q : ℤ) + 1) * ((q : ℤ) ^ 3 + 1)
        - 2 * ((q : ℤ) + 1) * ((q : ℤ) * ((q : ℤ) ^ 2 + 1))
        + ((q : ℤ) + 1) ^ 2 * ∑ w : Fin n, adjInt G u w * adjInt G v w := by
  have hexp : ∀ w : Fin n,
      bMat q G u w * bMat q G v w =
        1 - ((q : ℤ) + 1) * adjInt G u w - ((q : ℤ) + 1) * adjInt G v w
          + ((q : ℤ) + 1) ^ 2 * (adjInt G u w * adjInt G v w) := by
    intro w
    unfold bMat
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hnZ : (n : ℤ) = ((q : ℤ) + 1) * ((q : ℤ) ^ 3 + 1) := by exact_mod_cast hn
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hnZ]
  rw [sum_adjInt G hdeg u, sum_adjInt G hdeg v]
  ring

private lemma sum_mMat_mul {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 2 ≤ q) (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    (u v : Fin n) :
    ∑ w : Fin n, mMat q G u w * mMat q G v w =
      (q : ℤ) * ((q : ℤ) + 1) ^ 2 * mMat q G u v := by
  classical
  have hsplit : ∑ w : Fin n, mMat q G u w * mMat q G v w =
      (∑ w : Fin n, bMat q G u w * bMat q G v w) +
      ∑ w : Fin n, (mMat q G u w * mMat q G v w - bMat q G u w * bMat q G v w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => by ring)
  rw [hsplit, sum_bMat_mul G hn hdeg u v]
  by_cases huv : u = v
  · subst huv
    have hdiff : ∑ w : Fin n, (mMat q G u w * mMat q G u w - bMat q G u w * bMat q G u w) =
        mMat q G u u * mMat q G u u - bMat q G u u * bMat q G u u := by
      refine Finset.sum_eq_single u ?_ (by simp)
      intro w _ hwu
      rw [mMat_eq_bMat_of_ne q G (Ne.symm hwu)]
      ring
    rw [hdiff, sum_adjInt_mul_self G hdeg u, mMat_self, bMat_self]
    ring
  · have hdiff : ∑ w : Fin n, (mMat q G u w * mMat q G v w - bMat q G u w * bMat q G v w) =
        (mMat q G u u * mMat q G v u - bMat q G u u * bMat q G v u) +
        (mMat q G u v * mMat q G v v - bMat q G u v * bMat q G v v) := by
      have hsub : ∑ w : Fin n, (mMat q G u w * mMat q G v w - bMat q G u w * bMat q G v w) =
          ∑ w ∈ ({u, v} : Finset (Fin n)),
            (mMat q G u w * mMat q G v w - bMat q G u w * bMat q G v w) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [mMat_eq_bMat_of_ne q G (Ne.symm hw.1), mMat_eq_bMat_of_ne q G (Ne.symm hw.2)]
        ring
      rw [hsub, Finset.sum_pair huv]
    rw [hdiff, mMat_self, mMat_self, bMat_self, bMat_self]
    rw [mMat_eq_bMat_of_ne q G (Ne.symm huv), mMat_eq_bMat_of_ne q G huv]
    by_cases hadj : G.Adj u v
    · rw [sum_adjInt_mul_adj G hq hsrg hadj]
      rw [bMat_of_adj q G hadj.symm, bMat_of_adj q G hadj]
      ring
    · rw [sum_adjInt_mul_nonadj G hsrg huv hadj]
      rw [bMat_of_not_adj q G (fun h => hadj h.symm), bMat_of_not_adj q G hadj]
      ring

private lemma sum_mMat_cube {n q : ℕ} (G : SimpleGraph (Fin n))
    (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (u : Fin n) :
    ∑ w : Fin n, mMat q G u w ^ 3 = 0 := by
  classical
  have hsplit : ∑ w : Fin n, mMat q G u w ^ 3 =
      (∑ w : Fin n, (1 + (-(q : ℤ) ^ 3 - 1) * adjInt G u w)) +
      ∑ w : Fin n, (mMat q G u w ^ 3 - (1 + (-(q : ℤ) ^ 3 - 1) * adjInt G u w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => by ring)
  rw [hsplit]
  have h1 : ∑ w : Fin n, (1 + (-(q : ℤ) ^ 3 - 1) * adjInt G u w) =
      ((q : ℤ) + 1) * ((q : ℤ) ^ 3 + 1) +
      (-(q : ℤ) ^ 3 - 1) * ((q : ℤ) * ((q : ℤ) ^ 2 + 1)) := by
    have hnZ : (n : ℤ) = ((q : ℤ) + 1) * ((q : ℤ) ^ 3 + 1) := by exact_mod_cast hn
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hnZ, sum_adjInt G hdeg u]
  have h2 : ∑ w : Fin n, (mMat q G u w ^ 3 - (1 + (-(q : ℤ) ^ 3 - 1) * adjInt G u w)) =
      (q : ℤ) ^ 6 - 1 := by
    rw [Finset.sum_eq_single u]
    · rw [mMat_self, adjInt_self]; ring
    · intro w _ hwu
      rw [mMat_eq_bMat_of_ne q G (Ne.symm hwu)]
      by_cases hadj : G.Adj u w
      · rw [bMat_of_adj q G hadj]; unfold adjInt; rw [if_pos hadj]; ring
      · rw [bMat_of_not_adj q G hadj]; unfold adjInt; rw [if_neg hadj]; ring
    · simp
  rw [h1, h2]
  ring

private lemma sum_mMat_triple_eq_zero {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 2 ≤ q) (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    (x y z : Fin n) :
    ∑ w : Fin n, mMat q G x w * mMat q G y w * mMat q G z w = 0 := by
  have htotal :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (∑ w : Fin n, mMat q G a w * mMat q G b w * mMat q G c w) ^ 2 = 0 := by
    have hsq : ∀ a b c : Fin n,
        (∑ w : Fin n, mMat q G a w * mMat q G b w * mMat q G c w) ^ 2 =
        ∑ u : Fin n, ∑ w : Fin n,
          (mMat q G u a * mMat q G w a) *
          (mMat q G u b * mMat q G w b) *
          (mMat q G u c * mMat q G w c) := by
      intro a b c
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mMat_symm q G a u, mMat_symm q G b u, mMat_symm q G c u,
          mMat_symm q G a w, mMat_symm q G b w, mMat_symm q G c w]
      ring
    simp_rw [hsq]
    have hswap :
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ u : Fin n, ∑ w : Fin n,
          (mMat q G u a * mMat q G w a) *
          (mMat q G u b * mMat q G w b) *
          (mMat q G u c * mMat q G w c) =
        ∑ u : Fin n, ∑ w : Fin n,
          (∑ a : Fin n, mMat q G u a * mMat q G w a) *
          (∑ b : Fin n, mMat q G u b * mMat q G w b) *
          (∑ c : Fin n, mMat q G u c * mMat q G w c) := by
      have hc : ∀ a b : Fin n,
          ∑ c : Fin n, ∑ u : Fin n, ∑ w : Fin n,
            (mMat q G u a * mMat q G w a) *
            (mMat q G u b * mMat q G w b) *
            (mMat q G u c * mMat q G w c) =
          ∑ u : Fin n, ∑ w : Fin n,
            (mMat q G u a * mMat q G w a) *
            (mMat q G u b * mMat q G w b) *
            (∑ c : Fin n, mMat q G u c * mMat q G w c) := by
        intro a b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [← Finset.mul_sum]
      simp_rw [hc]
      have hb : ∀ a : Fin n,
          ∑ b : Fin n, ∑ u : Fin n, ∑ w : Fin n,
            (mMat q G u a * mMat q G w a) *
            (mMat q G u b * mMat q G w b) *
            (∑ c : Fin n, mMat q G u c * mMat q G w c) =
          ∑ u : Fin n, ∑ w : Fin n,
            (mMat q G u a * mMat q G w a) *
            (∑ b : Fin n, mMat q G u b * mMat q G w b) *
            (∑ c : Fin n, mMat q G u c * mMat q G w c) := by
        intro a
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [hb]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    rw [hswap]
    have hprod : ∀ u w : Fin n,
        (∑ a : Fin n, mMat q G u a * mMat q G w a) *
        (∑ b : Fin n, mMat q G u b * mMat q G w b) *
        (∑ c : Fin n, mMat q G u c * mMat q G w c) =
        ((q : ℤ) * ((q : ℤ) + 1) ^ 2) ^ 3 * mMat q G u w ^ 3 := by
      intro u w
      rw [sum_mMat_mul G hq hn hdeg hsrg u w]
      ring
    simp_rw [hprod]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [← Finset.mul_sum, sum_mMat_cube G hn hdeg u, mul_zero]
  have h1 : ∀ a ∈ (Finset.univ : Finset (Fin n)),
      ∑ b : Fin n, ∑ c : Fin n,
        (∑ w : Fin n, mMat q G a w * mMat q G b w * mMat q G c w) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun c _ => sq_nonneg _)))).mp htotal
  have h2 : ∀ b ∈ (Finset.univ : Finset (Fin n)),
      ∑ c : Fin n,
        (∑ w : Fin n, mMat q G x w * mMat q G b w * mMat q G c w) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      Finset.sum_nonneg (fun c _ => sq_nonneg _))).mp (h1 x (Finset.mem_univ x))
  have h3 : ∀ c ∈ (Finset.univ : Finset (Fin n)),
      (∑ w : Fin n, mMat q G x w * mMat q G y w * mMat q G c w) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)).mp (h2 y (Finset.mem_univ y))
  exact sq_eq_zero_iff.mp (h3 z (Finset.mem_univ z))

private lemma no_common_nbr_of_two_edge_triple {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 2 ≤ q) (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    {x y z : Fin n} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz_ne : x ≠ z) (hxz : ¬ G.Adj x z) :
    ∀ w : Fin n, ¬ (G.Adj x w ∧ G.Adj y w ∧ G.Adj z w) := by
  classical
  have hxy_ne : x ≠ y := hxy.ne
  have hyz_ne : y ≠ z := hyz.ne
  have hzero := sum_mMat_triple_eq_zero G hq hn hdeg hsrg x y z
  have hsplit : ∑ w : Fin n, mMat q G x w * mMat q G y w * mMat q G z w =
      (∑ w : Fin n, bMat q G x w * bMat q G y w * bMat q G z w) +
      ∑ w : Fin n, (mMat q G x w * mMat q G y w * mMat q G z w -
                    bMat q G x w * bMat q G y w * bMat q G z w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => by ring)
  have hdiff : ∑ w : Fin n, (mMat q G x w * mMat q G y w * mMat q G z w -
                              bMat q G x w * bMat q G y w * bMat q G z w) =
      (mMat q G x x * mMat q G y x * mMat q G z x - bMat q G x x * bMat q G y x * bMat q G z x) +
      (mMat q G x y * mMat q G y y * mMat q G z y - bMat q G x y * bMat q G y y * bMat q G z y) +
      (mMat q G x z * mMat q G y z * mMat q G z z - bMat q G x z * bMat q G y z * bMat q G z z) := by
    have hsub : ∑ w : Fin n, (mMat q G x w * mMat q G y w * mMat q G z w -
                               bMat q G x w * bMat q G y w * bMat q G z w) =
        ∑ w ∈ ({x, y, z} : Finset (Fin n)),
          (mMat q G x w * mMat q G y w * mMat q G z w -
           bMat q G x w * bMat q G y w * bMat q G z w) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      rw [mMat_eq_bMat_of_ne q G (Ne.symm hw.1),
          mMat_eq_bMat_of_ne q G (Ne.symm hw.2.1),
          mMat_eq_bMat_of_ne q G (Ne.symm hw.2.2)]
      ring
    rw [hsub]
    have hx_not : x ∉ ({y, z} : Finset (Fin n)) := by
      simp [hxy_ne, hxz_ne]
    rw [Finset.sum_insert hx_not, Finset.sum_pair hyz_ne]
    ring
  have hdiff_val :
      ∑ w : Fin n, (mMat q G x w * mMat q G y w * mMat q G z w -
                    bMat q G x w * bMat q G y w * bMat q G z w) =
      (q : ℤ) ^ 4 - 2 * (q : ℤ) ^ 3 - (q : ℤ) ^ 2 + 2 * (q : ℤ) := by
    rw [hdiff]
    rw [mMat_self, mMat_self, mMat_self, bMat_self, bMat_self, bMat_self]
    rw [mMat_eq_bMat_of_ne q G (Ne.symm hxy_ne),
        mMat_eq_bMat_of_ne q G (Ne.symm hxz_ne),
        mMat_eq_bMat_of_ne q G hxy_ne,
        mMat_eq_bMat_of_ne q G (Ne.symm hyz_ne),
        mMat_eq_bMat_of_ne q G hxz_ne,
        mMat_eq_bMat_of_ne q G hyz_ne]
    rw [bMat_of_adj q G hxy.symm, bMat_of_not_adj q G (fun h => hxz h.symm),
        bMat_of_adj q G hxy, bMat_of_adj q G hyz.symm,
        bMat_of_not_adj q G hxz, bMat_of_adj q G hyz]
    ring
  have hb_val : ∑ w : Fin n, bMat q G x w * bMat q G y w * bMat q G z w =
      -((q : ℤ) ^ 4 - 2 * (q : ℤ) ^ 3 - (q : ℤ) ^ 2 + 2 * (q : ℤ)) -
      ((q : ℤ) + 1) ^ 3 * ∑ w : Fin n, adjInt G x w * adjInt G y w * adjInt G z w := by
    have hexp : ∀ w : Fin n,
        bMat q G x w * bMat q G y w * bMat q G z w =
          1
          - ((q : ℤ) + 1) * adjInt G x w
          - ((q : ℤ) + 1) * adjInt G y w
          - ((q : ℤ) + 1) * adjInt G z w
          + ((q : ℤ) + 1) ^ 2 * (adjInt G x w * adjInt G y w)
          + ((q : ℤ) + 1) ^ 2 * (adjInt G y w * adjInt G z w)
          + ((q : ℤ) + 1) ^ 2 * (adjInt G x w * adjInt G z w)
          - ((q : ℤ) + 1) ^ 3 * (adjInt G x w * adjInt G y w * adjInt G z w) := by
      intro w
      unfold bMat
      ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
    have hnZ : (n : ℤ) = ((q : ℤ) + 1) * ((q : ℤ) ^ 3 + 1) := by exact_mod_cast hn
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hnZ]
    rw [sum_adjInt G hdeg x, sum_adjInt G hdeg y, sum_adjInt G hdeg z]
    rw [sum_adjInt_mul_adj G hq hsrg hxy,
        sum_adjInt_mul_adj G hq hsrg hyz,
        sum_adjInt_mul_nonadj G hsrg hxz_ne hxz]
    ring
  have hsum_triple : ∑ w : Fin n, adjInt G x w * adjInt G y w * adjInt G z w = 0 := by
    have hcomb : -((q : ℤ) + 1) ^ 3 *
        ∑ w : Fin n, adjInt G x w * adjInt G y w * adjInt G z w = 0 := by
      linarith [hzero, hsplit, hdiff_val, hb_val]
    have hqpos : (0 : ℤ) < ((q : ℤ) + 1) ^ 3 := by positivity
    nlinarith
  have hterm0 : ∀ w ∈ (Finset.univ : Finset (Fin n)),
      adjInt G x w * adjInt G y w * adjInt G z w = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
      mul_nonneg (mul_nonneg (adjInt_nonneg G x w) (adjInt_nonneg G y w))
        (adjInt_nonneg G z w))).mp hsum_triple
  intro w ⟨hwx, hwy, hwz⟩
  have h0 := hterm0 w (Finset.mem_univ w)
  unfold adjInt at h0
  rw [if_pos hwx, if_pos hwy, if_pos hwz] at h0
  norm_num at h0

private def IsLine {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) : Prop :=
  L.card = q + 1 ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.Adj x y

private noncomputable def lineOf {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) :
    Finset (Fin n) :=
  open Classical in
  insert x (insert y (Finset.univ.filter (fun v => G.Adj v x ∧ G.Adj v y)))

private lemma isLine_lineOf {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 2 ≤ q) (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    {x y : Fin n} (hxy : G.Adj x y) :
    IsLine q G (lineOf G x y) := by
  classical
  have hxy_ne : x ≠ y := hxy.ne
  refine ⟨?_, ?_⟩
  · unfold lineOf
    have hx_not : x ∉ insert y (Finset.univ.filter (fun v => G.Adj v x ∧ G.Adj v y)) := by
      simp [hxy_ne]
    have hy_not : y ∉ Finset.univ.filter (fun v => G.Adj v x ∧ G.Adj v y) := by
      simp
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not]
    rw [card_filter_eq_ncard, (hsrg x y hxy_ne).1 hxy]
    omega
  · intro a ha b hb hab
    unfold lineOf at ha hb
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with rfl | rfl | ⟨hax, hay⟩
    · rcases hb with rfl | rfl | ⟨hbx, hby⟩
      · exact (hab rfl).elim
      · exact hxy
      · exact hbx.symm
    · rcases hb with rfl | rfl | ⟨hbx, hby⟩
      · exact hxy.symm
      · exact (hab rfl).elim
      · exact hby.symm
    · rcases hb with rfl | rfl | ⟨hbx, hby⟩
      · exact hax
      · exact hay
      · by_contra hnab
        exact no_common_nbr_of_two_edge_triple G hq hn hdeg hsrg hay hby.symm hab hnab x
          ⟨hax, hxy.symm, hbx⟩

private lemma line_eq_lineOf {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 2 ≤ q) (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    {L : Finset (Fin n)} (hL : IsLine q G L)
    {x y : Fin n} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    L = lineOf G x y := by
  classical
  have hadj : G.Adj x y := hL.2 x hx y hy hxy
  have hsub : L ⊆ lineOf G x y := by
    intro v hv
    unfold lineOf
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hvx : v = x
    · exact Or.inl hvx
    · by_cases hvy : v = y
      · exact Or.inr (Or.inl hvy)
      · exact Or.inr (Or.inr ⟨hL.2 v hv x hx hvx, hL.2 v hv y hy hvy⟩)
  have hcard : (lineOf G x y).card ≤ L.card := by
    rw [hL.1, (isLine_lineOf G hq hn hdeg hsrg hadj).1]
  exact Finset.eq_of_subset_of_card_le hsub hcard

private lemma lines_through_card {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 2 ≤ q) (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    (p : Fin n) [DecidablePred (fun L : Finset (Fin n) => IsLine q G L ∧ p ∈ L)] :
    (Finset.univ.filter (fun L : Finset (Fin n) => IsLine q G L ∧ p ∈ L)).card = q ^ 2 + 1 := by
  let LP : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun L : Finset (Fin n) => IsLine q G L ∧ p ∈ L)
  classical
  let Np : Finset (Fin n) := Finset.univ.filter (fun v => G.Adj v p)
  have hbi : LP.biUnion (fun L => L.erase p) = Np := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, LP, Np]
    constructor
    · rintro ⟨L, ⟨hL, hpL⟩, hvp, hvL⟩
      exact hL.2 v hvL p hpL hvp
    · intro hvp
      refine ⟨lineOf G p v, ⟨isLine_lineOf G hq hn hdeg hsrg hvp.symm, ?_⟩, hvp.ne, ?_⟩
      · unfold lineOf; simp
      · unfold lineOf; simp
  have hdisj : Set.PairwiseDisjoint (LP : Set (Finset (Fin n))) (fun L => L.erase p) := by
    intro L₁ hL₁ L₂ hL₂ hne
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, LP] at hL₁ hL₂
    change Disjoint (L₁.erase p) (L₂.erase p)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_erase] at hv₁ hv₂
    have heq1 := line_eq_lineOf G hq hn hdeg hsrg hL₁.1 hL₁.2 hv₁.2 (Ne.symm hv₁.1)
    have heq2 := line_eq_lineOf G hq hn hdeg hsrg hL₂.1 hL₂.2 hv₂.2 (Ne.symm hv₂.1)
    exact hne (heq1.trans heq2.symm)
  have hcard_Np : Np.card = LP.card * q := by
    rw [← hbi, Finset.card_biUnion hdisj]
    trans ∑ L ∈ LP, q
    · refine Finset.sum_congr rfl (fun L hL => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LP] at hL
      rw [Finset.card_erase_of_mem hL.2, hL.1.1]
      omega
    · rw [Finset.sum_const, smul_eq_mul]
  have hNp_val : Np.card = q * (q ^ 2 + 1) := by
    rw [card_filter_eq_ncard, hdeg p]
  have hq0 : 0 < q := by omega
  change LP.card = q ^ 2 + 1
  nlinarith

private lemma gq_unique_nbr {n q : ℕ} (G : SimpleGraph (Fin n))
    (hq : 2 ≤ q) (hn : n = (q + 1) * (q ^ 3 + 1))
    (hdeg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = q * (q ^ 2 + 1))
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q - 1) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = q ^ 2 + 1))
    {L : Finset (Fin n)} (hL : IsLine q G L) {p : Fin n} (hp : p ∉ L) :
    ∃! p' : Fin n, p' ∈ L ∧ G.Adj p p' := by
  classical
  have huniq : ∀ {u p₁ p₂ : Fin n}, u ∉ L → p₁ ∈ L → p₂ ∈ L →
      G.Adj u p₁ → G.Adj u p₂ → p₁ = p₂ := by
    intro u p₁ p₂ hu hp₁ hp₂ hup₁ hup₂
    by_contra hne
    have hEq := line_eq_lineOf G hq hn hdeg hsrg hL hp₁ hp₂ hne
    have huL : u ∈ lineOf G p₁ p₂ := by
      unfold lineOf
      simp [hup₁, hup₂]
    exact hu (hEq ▸ huL)
  let extNbr : Fin n → Finset (Fin n) :=
    fun p' => Finset.univ.filter (fun u => G.Adj u p' ∧ u ∉ L)
  have hdisj : Set.PairwiseDisjoint (L : Set (Fin n)) extNbr := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (extNbr p₁) (extNbr p₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extNbr] at hu₁ hu₂
    exact hne (huniq hu₁.2 hp₁ hp₂ hu₁.1 hu₂.1)
  have hext_card : ∀ p' ∈ L, (extNbr p').card = q ^ 3 := by
    intro p' hp'
    let Np' : Finset (Fin n) := Finset.univ.filter (fun u => G.Adj u p')
    have hunion : Np' = L.erase p' ∪ extNbr p' := by
      ext u
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, Np', extNbr]
      constructor
      · intro hup'
        by_cases huL : u ∈ L
        · exact Or.inl ⟨hup'.ne, huL⟩
        · exact Or.inr ⟨hup', huL⟩
      · rintro (⟨hup', huL⟩ | ⟨hup', _⟩)
        · exact hL.2 u huL p' hp' hup'
        · exact hup'
    have hdisj' : Disjoint (L.erase p') (extNbr p') := by
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_erase] at hu₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, extNbr] at hu₂
      exact hu₂.2 hu₁.2
    have hcard_eq : Np'.card = (L.erase p').card + (extNbr p').card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj']
    have hNp'_card : Np'.card = q * (q ^ 2 + 1) := by
      rw [card_filter_eq_ncard, hdeg p']
    have herase_card : (L.erase p').card = q := by
      rw [Finset.card_erase_of_mem hp', hL.1]
      omega
    nlinarith
  have hsub : L.biUnion extNbr ⊆ Finset.univ \ L := by
    intro u hu
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, extNbr] at hu
    rcases hu with ⟨p', _, _, huL⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huL⟩
  have hbi_card : (L.biUnion extNbr).card = (q + 1) * q ^ 3 := by
    rw [Finset.card_biUnion hdisj]
    trans ∑ _p' ∈ L, q ^ 3
    · exact Finset.sum_congr rfl (fun p' hp' => hext_card p' hp')
    · rw [Finset.sum_const, smul_eq_mul, hL.1]
  have hsdiff_card : (Finset.univ \ L).card = (q + 1) * q ^ 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hL.1, hn]
    have hmul : (q + 1) * (q ^ 3 + 1) = (q + 1) * q ^ 3 + (q + 1) := by ring
    omega
  have heq : L.biUnion extNbr = Finset.univ \ L :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hbi_card, hsdiff_card])
  have hp_mem : p ∈ L.biUnion extNbr := by
    rw [heq]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, extNbr] at hp_mem
  rcases hp_mem with ⟨p', hp'L, hpp', _⟩
  exact ⟨p', ⟨hp'L, hpp'⟩, fun p'' ⟨hp''L, hpp''⟩ => huniq hp hp''L hp'L hpp'' hpp'⟩

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n q G hq hn hasym hdeg hsrg
  classical
  let lines : Finset (Finset (Fin n)) :=
    Finset.univ.filter (OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.IsLine q G)
  let m : ℕ := lines.card
  let e : Fin m ≃ {L : Finset (Fin n) // L ∈ lines} :=
    (Fintype.equivFinOfCardEq (by simp [m])).symm
  let I : Fin n → Fin m → Prop := fun p l => p ∈ (e l).val
  have hAdj_iff : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ l : Fin m, I x l ∧ I y l := by
    intro x y
    constructor
    · intro hxy
      refine ⟨hxy.ne, ?_⟩
      have hL : OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.lineOf G x y ∈ lines := by
        simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and]
        exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.isLine_lineOf G hq hn hdeg hsrg hxy
      refine ⟨e.symm ⟨OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.lineOf G x y, hL⟩, ?_, ?_⟩
      · change x ∈ (e (e.symm _)).val
        rw [Equiv.apply_symm_apply]
        unfold OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.lineOf
        simp
      · change y ∈ (e (e.symm _)).val
        rw [Equiv.apply_symm_apply]
        unfold OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.lineOf
        simp
    · rintro ⟨hne, l, hx, hy⟩
      have hL : OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.IsLine q G (e l).val := by
        have hm := (e l).property
        simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm
      exact hL.2 x hx y hy hne
  refine ⟨m, I, ⟨hq, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
    nlinarith
  · intro l
    have hL : OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.IsLine q G (e l).val := by
      have hm := (e l).property
      simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    rw [← OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.card_filter_eq_ncard]
    have hfilt : Finset.univ.filter (fun p : Fin n => I p l) = (e l).val := by
      ext p
      simp [I]
    rw [hfilt, hL.1]
  · intro p
    rw [← OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.card_filter_eq_ncard]
    have hbij : (Finset.univ.filter (fun l : Fin m => I p l)).card =
        (Finset.univ.filter (fun L : Finset (Fin n) =>
          OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.IsLine q G L ∧ p ∈ L)).card := by
      refine Finset.card_bij (fun l _ => (e l).val) ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        have hm := (e l).property
        simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact ⟨hm, hl⟩
      · intro l₁ _ l₂ _ hval
        exact e.injective (Subtype.ext hval)
      · intro L hL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
        have hLmem : L ∈ lines := by
          simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hL.1
        refine ⟨e.symm ⟨L, hLmem⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change p ∈ (e (e.symm ⟨L, hLmem⟩)).val
          rw [Equiv.apply_symm_apply]
          exact hL.2
        · rw [Equiv.apply_symm_apply]
    rw [hbij]
    exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.lines_through_card G hq hn hdeg hsrg p
  · intro p₁ p₂ hne l₁ l₂ hp₁l₁ hp₂l₁ hp₁l₂ hp₂l₂
    have hL₁ : OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.IsLine q G (e l₁).val := by
      have hm := (e l₁).property
      simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    have hL₂ : OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.IsLine q G (e l₂).val := by
      have hm := (e l₂).property
      simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    have heq₁ := OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.line_eq_lineOf G hq hn hdeg hsrg
      hL₁ hp₁l₁ hp₂l₁ hne
    have heq₂ := OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.line_eq_lineOf G hq hn hdeg hsrg
      hL₂ hp₁l₂ hp₂l₂ hne
    exact e.injective (Subtype.ext (heq₁.trans heq₂.symm))
  · intro p l hpl
    have hL : OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.IsLine q G (e l).val := by
      have hm := (e l).property
      simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    rcases OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H1.gq_unique_nbr G hq hn hdeg hsrg hL hpl with
      ⟨p', ⟨hp'L, hpp'⟩, huniq⟩
    refine ⟨p', ⟨hp'L, ((hAdj_iff p p').mp hpp').2⟩, ?_⟩
    rintro p'' ⟨hp''L, l', hpl', hp''l'⟩
    have hne : p ≠ p'' := fun heq => hpl (heq ▸ hp''L)
    exact huniq p'' ⟨hp''L, (hAdj_iff p p'').mpr ⟨hne, l', hpl', hp''l'⟩⟩
  · intro f g hfg
    let fG : G ≃g G :=
      { toEquiv := f
        map_rel_iff' := by
          intro x y
          rw [hAdj_iff (f x) (f y), hAdj_iff x y, f.injective.ne_iff]
          constructor
          · rintro ⟨hne, l', hx', hy'⟩
            refine ⟨hne, g.symm l', ?_, ?_⟩
            · exact (hfg x (g.symm l')).mp (by simpa using hx')
            · exact (hfg y (g.symm l')).mp (by simpa using hy')
          · rintro ⟨hne, l, hx, hy⟩
            exact ⟨hne, g l, (hfg x l).mpr hx, (hfg y l).mpr hy⟩ }
    exact fun p => hasym fG p
