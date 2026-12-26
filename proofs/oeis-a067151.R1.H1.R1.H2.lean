import OMAReductions.R_oeis_a067151_R1_H1_R1

-- Step oeis-a067151.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a067151.R1.H1.R1
-- Credit: @Zac0dev

namespace OMA.Proof_oeis_a067151_R1_H1_R1_H2

open OMA.S_oeis_a067151 Filter Set Finset
open scoped Classical

private noncomputable def normSq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

private def cross (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private noncomputable def ang (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (n : ℝ)

private noncomputable def lineFn (n : ℕ) (i j : Fin n) (x : ℝ × ℝ) : ℝ :=
  cross (vertex n j - vertex n i) (x - vertex n i)

private def nextFin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private def next2Fin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 2) % n, Nat.mod_lt _ hn⟩

private lemma vertex_eq (n : ℕ) (i : Fin n) :
    vertex n i = (Real.cos (ang n i), Real.sin (ang n i)) := rfl

private lemma normSq_vertex (n : ℕ) (i : Fin n) : normSq (vertex n i) = 1 := by
  simp only [normSq, vertex_eq]
  rw [add_comm, Real.sin_sq_add_cos_sq]

private lemma normSq_convex_combo (x y : ℝ × ℝ) (t : ℝ) :
    normSq ((1 - t) • x + t • y) =
      (1 - t) * normSq x + t * normSq y - t * (1 - t) * normSq (x - y) := by
  simp only [normSq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

private lemma convex_unitDisk : Convex ℝ {x : ℝ × ℝ | normSq x ≤ 1} := by
  intro x hx y hy a b ha hb hab
  have h1 : b = 1 - a := by linarith
  subst h1
  have hsq : normSq (a • x + (1 - a) • y) =
      a * normSq x + (1 - a) * normSq y - (1 - a) * a * normSq (x - y) := by
    have := normSq_convex_combo x y (1 - a)
    simpa [sub_sub_cancel] using this
  have hdiff : 0 ≤ normSq (x - y) := by
    unfold normSq; positivity
  have hterm : 0 ≤ (1 - a) * a * normSq (x - y) := by positivity
  have hx' : normSq x ≤ 1 := hx
  have hy' : normSq y ≤ 1 := hy
  change normSq (a • x + (1 - a) • y) ≤ 1
  nlinarith

private lemma convexHull_subset_unitDisk (n : ℕ) :
    convexHull ℝ (Set.range (vertex n)) ⊆ {x : ℝ × ℝ | normSq x ≤ 1} := by
  refine convexHull_min ?_ convex_unitDisk
  rintro x ⟨i, rfl⟩
  exact le_of_eq (normSq_vertex n i)

private lemma isCompact_unitDisk : IsCompact {x : ℝ × ℝ | normSq x ≤ 1} := by
  have hsub : {x : ℝ × ℝ | normSq x ≤ 1} ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro x hx
    have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
    have h1 : x.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.2]
    have h2 : x.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x.1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hcl : IsClosed {x : ℝ × ℝ | normSq x ≤ 1} :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

private lemma normSq_lt_one_of_mem_interior {n : ℕ} {x : ℝ × ℝ}
    (hx : x ∈ interior (convexHull ℝ (Set.range (vertex n)))) :
    normSq x < 1 := by
  have hx_le : normSq x ≤ 1 := convexHull_subset_unitDisk n (interior_subset hx)
  by_contra hge
  have heq : normSq x = 1 := le_antisymm hx_le (not_lt.mp hge)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨r, hr, hball⟩ := hx
  have hpos : 0 < r / 2 := by positivity
  let y : ℝ × ℝ := (1 + r / 2) • x
  have hdist : dist y x < r := by
    rw [Prod.dist_eq]
    have hx1 : |x.1| ≤ 1 := by
      have : x.1 ^ 2 ≤ 1 := by unfold normSq at heq; nlinarith [sq_nonneg x.2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hx2 : |x.2| ≤ 1 := by
      have : x.2 ^ 2 ≤ 1 := by unfold normSq at heq; nlinarith [sq_nonneg x.1]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hd1 : dist y.1 x.1 < r := by
      rw [Real.dist_eq]
      have : y.1 - x.1 = (r / 2) * x.1 := by simp [y]; ring
      rw [this, abs_mul, abs_of_pos hpos]
      nlinarith
    have hd2 : dist y.2 x.2 < r := by
      rw [Real.dist_eq]
      have : y.2 - x.2 = (r / 2) * x.2 := by simp [y]; ring
      rw [this, abs_mul, abs_of_pos hpos]
      nlinarith
    exact max_lt hd1 hd2
  have hy_disk : normSq y ≤ 1 := convexHull_subset_unitDisk n (hball (Metric.mem_ball.mpr hdist))
  have hy_eq : normSq y = (1 + r / 2) ^ 2 * normSq x := by
    simp only [normSq, y, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hy_eq, heq, mul_one] at hy_disk
  nlinarith

private lemma vertex_injective {n : ℕ} (hn : 0 < n) : Function.Injective (vertex n) := by
  intro i j hij
  have hcos : Real.cos (ang n i) = Real.cos (ang n j) := congrArg Prod.fst hij
  have hsin : Real.sin (ang n i) = Real.sin (ang n j) := congrArg Prod.snd hij
  have hsub : Real.cos (ang n i - ang n j) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : -(2 * Real.pi) < ang n i - ang n j := by
    unfold ang
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    have : 2 * Real.pi * (i.val : ℝ) / n - 2 * Real.pi * (j.val : ℝ) / n =
        2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / n := by ring
    rw [this, lt_div_iff₀ hnR]
    nlinarith
  have h2 : ang n i - ang n j < 2 * Real.pi := by
    unfold ang
    have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    have : 2 * Real.pi * (i.val : ℝ) / n - 2 * Real.pi * (j.val : ℝ) / n =
        2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / n := by ring
    rw [this, div_lt_iff₀ hnR]
    nlinarith
  have hzero : ang n i - ang n j = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsin_ne : Real.sin ((ang n i - ang n j) / 2) < 0 := by
        have hneg : Real.sin (-((ang n i - ang n j) / 2)) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hneg; linarith
      have hcos2 : Real.cos (ang n i - ang n j) =
          1 - 2 * Real.sin ((ang n i - ang n j) / 2) ^ 2 := by
        have := Real.cos_two_mul ((ang n i - ang n j) / 2)
        have hsq := Real.sin_sq_add_cos_sq ((ang n i - ang n j) / 2)
        have he : 2 * ((ang n i - ang n j) / 2) = ang n i - ang n j := by ring
        rw [he] at this; linarith
      nlinarith [sq_pos_of_neg hsin_ne]
    · have hsin_pos : 0 < Real.sin ((ang n i - ang n j) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcos2 : Real.cos (ang n i - ang n j) =
          1 - 2 * Real.sin ((ang n i - ang n j) / 2) ^ 2 := by
        have := Real.cos_two_mul ((ang n i - ang n j) / 2)
        have hsq := Real.sin_sq_add_cos_sq ((ang n i - ang n j) / 2)
        have he : 2 * ((ang n i - ang n j) / 2) = ang n i - ang n j := by ring
        rw [he] at this; linarith
      nlinarith [sq_pos_of_pos hsin_pos]
  have heq : (i.val : ℝ) = (j.val : ℝ) := by
    unfold ang at hzero
    have : 2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / n = 0 := by rw [← hzero]; ring
    have hmul : 2 * Real.pi * ((i.val : ℝ) - (j.val : ℝ)) = 0 :=
      (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hnR)
    have hsub0 : (i.val : ℝ) - (j.val : ℝ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (by positivity)
    linarith
  exact Fin.ext (by exact_mod_cast heq)

private lemma cross_unit_triple (a b c : ℝ) :
    cross ((Real.cos b, Real.sin b) - (Real.cos a, Real.sin a))
          ((Real.cos c, Real.sin c) - (Real.cos a, Real.sin a)) =
      4 * Real.sin ((b - a) / 2) * Real.sin ((c - b) / 2) * Real.sin ((c - a) / 2) := by
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  have h1 : (Real.cos b - Real.cos a) * (Real.sin c - Real.sin a) -
      (Real.sin b - Real.sin a) * (Real.cos c - Real.cos a) =
      Real.sin (c - b) + Real.sin (b - a) - Real.sin (c - a) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  rw [h1]
  set u := (b - a) / 2
  set v := (c - b) / 2
  have hb : b - a = 2 * u := by ring
  have hc : c - b = 2 * v := by ring
  have hca : c - a = 2 * (u + v) := by ring
  rw [hb, hc, hca, show 2 * (u + v) / 2 = u + v by ring]
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_add, Real.cos_add]
  have hs1 := Real.sin_sq_add_cos_sq u
  have hs2 := Real.sin_sq_add_cos_sq v
  linear_combination -(2 * Real.sin v * Real.cos v) * hs1 - (2 * Real.sin u * Real.cos u) * hs2

private lemma cross_vertex_pos_of_lt {n : ℕ} (hn : 0 < n) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) :
    0 < lineFn n i j (vertex n k) := by
  unfold lineFn
  rw [vertex_eq, vertex_eq, vertex_eq, cross_unit_triple]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs1 : 0 < Real.sin ((ang n j - ang n i) / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold ang
      have : (i.val : ℝ) < j.val := by exact_mod_cast hij
      rw [show (2 * Real.pi * j.val / n - 2 * Real.pi * i.val / n) / 2 =
          Real.pi * ((j.val : ℝ) - i.val) / n by ring]
      exact div_pos (mul_pos hpi (by linarith)) hnR
    · unfold ang
      have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
      have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      rw [show (2 * Real.pi * j.val / n - 2 * Real.pi * i.val / n) / 2 =
          Real.pi * ((j.val : ℝ) - i.val) / n by ring, div_lt_iff₀ hnR]
      nlinarith
  have hs2 : 0 < Real.sin ((ang n k - ang n j) / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold ang
      have : (j.val : ℝ) < k.val := by exact_mod_cast hjk
      rw [show (2 * Real.pi * k.val / n - 2 * Real.pi * j.val / n) / 2 =
          Real.pi * ((k.val : ℝ) - j.val) / n by ring]
      exact div_pos (mul_pos hpi (by linarith)) hnR
    · unfold ang
      have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
      have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      rw [show (2 * Real.pi * k.val / n - 2 * Real.pi * j.val / n) / 2 =
          Real.pi * ((k.val : ℝ) - j.val) / n by ring, div_lt_iff₀ hnR]
      nlinarith
  have hs3 : 0 < Real.sin ((ang n k - ang n i) / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold ang
      have : (i.val : ℝ) < k.val := by exact_mod_cast lt_trans hij hjk
      rw [show (2 * Real.pi * k.val / n - 2 * Real.pi * i.val / n) / 2 =
          Real.pi * ((k.val : ℝ) - i.val) / n by ring]
      exact div_pos (mul_pos hpi (by linarith)) hnR
    · unfold ang
      have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
      have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      rw [show (2 * Real.pi * k.val / n - 2 * Real.pi * i.val / n) / 2 =
          Real.pi * ((k.val : ℝ) - i.val) / n by ring, div_lt_iff₀ hnR]
      nlinarith
  positivity

private lemma lineFn_swap (n : ℕ) (i j : Fin n) (x : ℝ × ℝ) :
    lineFn n j i x = -lineFn n i j x := by
  simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring

private lemma lineFn_cycle (n : ℕ) (i j k : Fin n) :
    lineFn n j k (vertex n i) = lineFn n i j (vertex n k) := by
  simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring

private lemma lineFn_vertex_ne_zero {n : ℕ} (hn : 0 < n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    lineFn n i j (vertex n k) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact ne_of_gt (cross_vertex_pos_of_lt hn h1 h2)
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · have hpos := cross_vertex_pos_of_lt hn h3 h2
        have : lineFn n i j (vertex n k) = -lineFn n i k (vertex n j) := by
          simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      · have hpos := cross_vertex_pos_of_lt hn h3 h1
        rw [← lineFn_cycle] at hpos
        exact ne_of_gt hpos
  · rw [lineFn_swap]
    rcases lt_or_gt_of_ne hik with h2 | h2
    · have hpos := cross_vertex_pos_of_lt hn h1 h2
      linarith
    · rcases lt_or_gt_of_ne hjk with h3 | h3
      · have hpos := cross_vertex_pos_of_lt hn h3 h2
        have : lineFn n j i (vertex n k) = -lineFn n j k (vertex n i) := by
          simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring
        linarith
      · have hpos := cross_vertex_pos_of_lt hn h3 h1
        rw [← lineFn_cycle] at hpos
        linarith

private lemma lineFn_next_nonneg {n : ℕ} (hn : 3 ≤ n) (i k : Fin n) :
    0 ≤ lineFn n i (nextFin (by omega) i) (vertex n k) := by
  have hn0 : 0 < n := by omega
  set i' := nextFin hn0 i
  by_cases hki : k = i
  · subst hki; simp [lineFn, cross]
  by_cases hki' : k = i'
  · subst hki'
    exact le_of_eq (by simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring)
  by_cases hlast : i.val + 1 < n
  · have hi' : i'.val = i.val + 1 := Nat.mod_eq_of_lt hlast
    have hii' : i < i' := by change i.val < i'.val; omega
    rcases lt_or_gt_of_ne hki' with hlt | hgt
    · have hki_lt : k < i := by
        change k.val < i.val
        have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
        have hlt' : k.val < i'.val := hlt
        omega
      have hpos := cross_vertex_pos_of_lt hn0 hki_lt hii'
      rw [← lineFn_cycle] at hpos
      exact le_of_lt hpos
    · exact le_of_lt (cross_vertex_pos_of_lt hn0 hii' hgt)
  · have hi_last : i.val = n - 1 := by omega
    have hi' : i'.val = 0 := by
      show (i.val + 1) % n = 0
      rw [show i.val + 1 = n by omega, Nat.mod_self]
    have h0k : i' < k := by
      change i'.val < k.val
      have hne : k.val ≠ 0 := fun h => hki' (Fin.ext (by omega))
      omega
    have hki_lt : k < i := by
      change k.val < i.val
      have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      omega
    have hpos := cross_vertex_pos_of_lt hn0 h0k hki_lt
    rw [lineFn_cycle] at hpos
    exact le_of_lt hpos

private lemma lineFn_next_pos_of_ne {n : ℕ} (hn : 3 ≤ n) (i k : Fin n)
    (h1 : k ≠ i) (h2 : k ≠ nextFin (by omega) i) :
    0 < lineFn n i (nextFin (by omega) i) (vertex n k) := by
  have hge := lineFn_next_nonneg hn i k
  have hii' : i ≠ nextFin (by omega) i := by
    intro h
    have hv := congrArg Fin.val h
    show False
    dsimp [nextFin] at hv
    by_cases hl : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hl] at hv; omega
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hne := lineFn_vertex_ne_zero (by omega) hii' (Ne.symm h1) (Ne.symm h2)
  exact lt_of_le_of_ne hge (Ne.symm hne)

private lemma lineFn_affine (n : ℕ) (i j : Fin n) (x y : ℝ × ℝ) (a b : ℝ) (hab : a + b = 1) :
    lineFn n i j (a • x + b • y) = a * lineFn n i j x + b * lineFn n i j y := by
  simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma lineFn_continuous (n : ℕ) (i j : Fin n) : Continuous (lineFn n i j) := by
  unfold lineFn cross
  fun_prop

private lemma zero_mem_convexHull_vertex {n : ℕ} (hn : 2 ≤ n) :
    (0 : ℝ × ℝ) ∈ convexHull ℝ (Set.range (vertex n)) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  let w : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i := fun _ _ => by positivity
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin n)), w i = 1 := by
    simp [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt hnR]
  have hmem : (Finset.univ : Finset (Fin n)).centerMass w (vertex n) ∈
      convexHull ℝ (Set.range (vertex n)) := by
    apply Convex.centerMass_mem (convex_convexHull ℝ _) hw0 (by linarith)
    intro i _
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hsumC : ∑ i : Fin n, Complex.exp (Complex.I * (ang n i : ℂ)) = 0 := by
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi / n : ℝ))
    have hpow : ∀ k : ℕ, ζ ^ k = Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) / n : ℝ) : ℂ)) := by
      intro k
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hζn : ζ ^ n = 1 := by
      rw [hpow n]
      have : (2 * Real.pi * (n : ℝ) / (n : ℝ)) = 2 * Real.pi := by field_simp [ne_of_gt hnR]
      rw [this]
      simpa [mul_comm] using Complex.exp_two_pi_mul_I
    have hζne : ζ ≠ 1 := by
      intro h1
      have hre := congrArg Complex.re h1
      rw [show ζ = Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) by
        dsimp only [ζ]; rw [mul_comm], Complex.exp_mul_I, Complex.add_re,
        Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re,
        Complex.sin_ofReal_im, Complex.I_im, Complex.one_re] at hre
      have hre' : Real.cos (2 * Real.pi / n) = 1 := by linarith
      have hsin_pos : 0 < Real.sin (Real.pi / n) :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hnR)
          (by rw [div_lt_iff₀ hnR]; nlinarith [Real.pi_pos, show (2 : ℝ) ≤ n by exact_mod_cast hn])
      have hcos2 : Real.cos (2 * Real.pi / n) = 1 - 2 * Real.sin (Real.pi / n) ^ 2 := by
        have := Real.cos_two_mul (Real.pi / n)
        have hsq := Real.sin_sq_add_cos_sq (Real.pi / n)
        have he : 2 * (Real.pi / n) = 2 * Real.pi / n := by ring
        rw [he] at this; linarith
      nlinarith [sq_pos_of_pos hsin_pos]
    have hgeom : (∑ i : Fin n, ζ ^ i.val) * (ζ - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k), geom_sum_mul, hζn, sub_self]
    have hzero : ∑ i : Fin n, ζ ^ i.val = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)
    convert hzero using 1
    apply Finset.sum_congr rfl
    intro i _
    exact (hpow i.val).symm
  have hre0 : ∑ i : Fin n, Real.cos (ang n i) = 0 := by
    have := congrArg Complex.re hsumC
    rw [Complex.re_sum, Complex.zero_re] at this
    convert this using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him0 : ∑ i : Fin n, Real.sin (ang n i) = 0 := by
    have := congrArg Complex.im hsumC
    rw [Complex.im_sum, Complex.zero_im] at this
    convert this using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hcm : (Finset.univ : Finset (Fin n)).centerMass w (vertex n) = 0 := by
    rw [Finset.centerMass, hw1, inv_one, one_smul]
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, vertex_eq, w, ← Finset.mul_sum,
        hre0, mul_zero, Prod.fst_zero]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, vertex_eq, w, ← Finset.mul_sum,
        him0, mul_zero, Prod.snd_zero]
  rwa [hcm] at hmem

private lemma mem_convexHull_iff_edges {n : ℕ} (hn : 3 ≤ n) (x : ℝ × ℝ) :
    x ∈ convexHull ℝ (Set.range (vertex n)) ↔
      ∀ i : Fin n, 0 ≤ lineFn n i (nextFin (by omega) i) x := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  constructor
  · intro hx i
    have hconv : Convex ℝ {y : ℝ × ℝ | 0 ≤ lineFn n i (nextFin hn0 i) y} := by
      intro y hy z hz a b ha hb hab
      change 0 ≤ lineFn n i (nextFin hn0 i) (a • y + b • z)
      rw [lineFn_affine n i (nextFin hn0 i) y z a b hab]
      have hy' : 0 ≤ lineFn n i (nextFin hn0 i) y := hy
      have hz' : 0 ≤ lineFn n i (nextFin hn0 i) z := hz
      nlinarith
    have hsub : convexHull ℝ (Set.range (vertex n)) ⊆
        {y : ℝ × ℝ | 0 ≤ lineFn n i (nextFin hn0 i) y} := by
      refine convexHull_min ?_ hconv
      rintro y ⟨k, rfl⟩
      exact lineFn_next_nonneg hn i k
    exact hsub hx
  · intro hle
    by_cases hx0 : x = 0
    · subst hx0; exact zero_mem_convexHull_vertex (by omega)
    let z : ℂ := ⟨x.1, x.2⟩
    have hz0 : z ≠ 0 := by
      intro h
      apply hx0
      exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
    set r : ℝ := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hz0
    set φ : ℝ := Complex.arg z
    set ψ : ℝ := if 0 ≤ φ then φ else φ + 2 * Real.pi
    have hψ0 : 0 ≤ ψ := by
      dsimp only [ψ]
      split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hψ2pi : ψ < 2 * Real.pi := by
      dsimp only [ψ]
      split_ifs with h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · linarith
    have hx_cos : x.1 = r * Real.cos ψ := by
      have hc := Complex.norm_mul_cos_arg z
      have hcz : z.re = x.1 := rfl
      rw [hcz] at hc
      dsimp only [ψ]
      split_ifs with h
      · exact hc.symm
      · rw [Real.cos_add_two_pi]; exact hc.symm
    have hx_sin : x.2 = r * Real.sin ψ := by
      have hs := Complex.norm_mul_sin_arg z
      have hsz : z.im = x.2 := rfl
      rw [hsz] at hs
      dsimp only [ψ]
      split_ifs with h
      · exact hs.symm
      · rw [Real.sin_add_two_pi]; exact hs.symm
    set m : ℕ := ⌊(n : ℝ) * ψ / (2 * Real.pi)⌋₊
    have hm_lt : m < n := by
      rw [Nat.floor_lt (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    let i : Fin n := ⟨m, hm_lt⟩
    let i' : Fin n := nextFin hn0 i
    set δ : ℝ := 2 * Real.pi / (n : ℝ)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_pi : δ < Real.pi := by
      dsimp only [δ]
      rw [div_lt_iff₀ hnR]
      nlinarith [Real.pi_pos, show (3 : ℝ) ≤ n by exact_mod_cast hn]
    have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
    have hθ_le : ang n i ≤ ψ := by
      have hfl := Nat.floor_le (show 0 ≤ (n : ℝ) * ψ / (2 * Real.pi) by positivity)
      dsimp only [ang, i, m]
      rw [div_le_iff₀ hnR]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hfl
      nlinarith
    have hψ_lt : ψ < ang n i + δ := by
      have hfl := Nat.lt_floor_add_one ((n : ℝ) * ψ / (2 * Real.pi))
      dsimp only [ang, δ, i, m]
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hfl
      have : 2 * Real.pi * (m : ℝ) / n + 2 * Real.pi / n = 2 * Real.pi * ((m : ℝ) + 1) / n := by ring
      rw [this, lt_div_iff₀ hnR]
      nlinarith
    have hi'_cos : Real.cos (ang n i') = Real.cos (ang n i + δ) := by
      dsimp only [ang, δ, i', nextFin, i]
      by_cases hl : m + 1 < n
      · rw [Nat.mod_eq_of_lt hl]; congr 1; push_cast; ring
      · have hm1 : m + 1 = n := by omega
        rw [hm1, Nat.mod_self]
        have heq : 2 * Real.pi * (m : ℝ) / n + 2 * Real.pi / n = 2 * Real.pi := by
          have : (m : ℝ) + 1 = n := by exact_mod_cast hm1
          field_simp [ne_of_gt hnR]; linarith
        rw [heq]; simp
    have hi'_sin : Real.sin (ang n i') = Real.sin (ang n i + δ) := by
      dsimp only [ang, δ, i', nextFin, i]
      by_cases hl : m + 1 < n
      · rw [Nat.mod_eq_of_lt hl]; congr 1; push_cast; ring
      · have hm1 : m + 1 = n := by omega
        rw [hm1, Nat.mod_self]
        have heq : 2 * Real.pi * (m : ℝ) / n + 2 * Real.pi / n = 2 * Real.pi := by
          have : (m : ℝ) + 1 = n := by exact_mod_cast hm1
          field_simp [ne_of_gt hnR]; linarith
        rw [heq]; simp
    set α : ℝ := ψ - ang n i
    set β : ℝ := ang n i + δ - ψ
    have hα0 : 0 ≤ α := by linarith
    have hβ0 : 0 < β := by linarith
    have hαβ : α + β = δ := by ring
    have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
    have hsinβ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hβ0) (by linarith)
    set a : ℝ := r * Real.sin β / Real.sin δ
    set b : ℝ := r * Real.sin α / Real.sin δ
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have hx_eq : x = a • vertex n i + b • vertex n i' := by
      have hψeq : ψ = ang n i + α := by ring
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, vertex_eq, hi'_cos]
        rw [hx_cos]
        dsimp only [a, b]
        have htrig : Real.cos ψ * Real.sin δ =
            Real.sin β * Real.cos (ang n i) + Real.sin α * Real.cos (ang n i + δ) := by
          rw [← hαβ, hψeq, Real.cos_add (ang n i) α, Real.sin_add α β,
            Real.cos_add (ang n i) (α + β), Real.cos_add α β, Real.sin_add α β]
          linear_combination (Real.cos (ang n i) * Real.sin β) * (Real.sin_sq_add_cos_sq α)
        rw [show r * Real.sin β / Real.sin δ * Real.cos (ang n i) +
              r * Real.sin α / Real.sin δ * Real.cos (ang n i + δ) =
            r * (Real.sin β * Real.cos (ang n i) + Real.sin α * Real.cos (ang n i + δ)) /
              Real.sin δ by ring]
        rw [← htrig, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hsinδ)]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, vertex_eq, hi'_sin]
        rw [hx_sin]
        dsimp only [a, b]
        have htrig : Real.sin ψ * Real.sin δ =
            Real.sin β * Real.sin (ang n i) + Real.sin α * Real.sin (ang n i + δ) := by
          rw [← hαβ, hψeq, Real.sin_add (ang n i) α, Real.sin_add α β,
            Real.sin_add (ang n i) (α + β), Real.cos_add α β, Real.sin_add α β]
          linear_combination (Real.sin (ang n i) * Real.sin β) * (Real.sin_sq_add_cos_sq α)
        rw [show r * Real.sin β / Real.sin δ * Real.sin (ang n i) +
              r * Real.sin α / Real.sin δ * Real.sin (ang n i + δ) =
            r * (Real.sin β * Real.sin (ang n i) + Real.sin α * Real.sin (ang n i + δ)) /
              Real.sin δ by ring]
        rw [← htrig, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hsinδ)]
    have hline_val : lineFn n i i' x = (1 - a - b) * Real.sin δ := by
      rw [hx_eq]
      simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, vertex_eq, hi'_cos, hi'_sin]
      have hcross : Real.cos (ang n i) * Real.sin (ang n i + δ) -
          Real.sin (ang n i) * Real.cos (ang n i + δ) = Real.sin δ := by
        rw [Real.sin_add, Real.cos_add]
        have := Real.sin_sq_add_cos_sq (ang n i)
        nlinarith
      nlinarith
    have hle_i := hle i
    have hab_le : a + b ≤ 1 := by
      rw [hline_val] at hle_i
      nlinarith
    have h0mem := zero_mem_convexHull_vertex (n := n) (by omega)
    have himem : vertex n i ∈ convexHull ℝ (Set.range (vertex n)) :=
      subset_convexHull ℝ _ ⟨i, rfl⟩
    have hi'mem : vertex n i' ∈ convexHull ℝ (Set.range (vertex n)) :=
      subset_convexHull ℝ _ ⟨i', rfl⟩
    by_cases hab0 : a + b = 0
    · have ha : a = 0 := by linarith
      have hb : b = 0 := by linarith
      rw [hx_eq, ha, hb]; simpa using h0mem
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab0)
      have hmid : (a / (a + b)) • vertex n i + (b / (a + b)) • vertex n i' ∈
          convexHull ℝ (Set.range (vertex n)) :=
        (convex_convexHull ℝ _) himem hi'mem (by positivity) (by positivity)
          (by field_simp [ne_of_gt hab_pos])
      have hcomb := (convex_convexHull ℝ _) hmid h0mem (le_of_lt hab_pos)
        (by linarith : 0 ≤ 1 - (a + b)) (by ring)
      convert hcomb using 1
      rw [hx_eq, smul_zero, add_zero, smul_add, smul_smul, smul_smul]
      have h1 : (a + b) * (a / (a + b)) = a := by field_simp [ne_of_gt hab_pos]
      have h2 : (a + b) * (b / (a + b)) = b := by field_simp [ne_of_gt hab_pos]
      rw [h1, h2]

private lemma mem_interior_convexHull_iff {n : ℕ} (hn : 3 ≤ n) (x : ℝ × ℝ) :
    x ∈ interior (convexHull ℝ (Set.range (vertex n))) ↔
      ∀ i : Fin n, 0 < lineFn n i (nextFin (by omega) i) x := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hx i
    have hge : 0 ≤ lineFn n i (nextFin hn0 i) x :=
      (mem_convexHull_iff_edges hn x).mp (interior_subset hx) i
    by_contra hnot
    have heq : lineFn n i (nextFin hn0 i) x = 0 := le_antisymm (not_lt.mp hnot) hge
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr, hball⟩ := hx
    let u := vertex n (nextFin hn0 i) - vertex n i
    have hu_ne : u ≠ 0 := by
      intro h
      have heqV : vertex n (nextFin hn0 i) = vertex n i := sub_eq_zero.mp h
      have hfin := vertex_injective hn0 heqV
      have hv := congrArg Fin.val hfin
      dsimp [nextFin] at hv
      by_cases hl : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hu2 : 0 < u.1 ^ 2 + u.2 ^ 2 := by
      by_contra h0
      have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      exact hu_ne (Prod.ext h1 h2)
    let v : ℝ × ℝ := (u.2, -u.1)
    let M : ℝ := max (|v.1|) (|v.2|) + 1
    have hM : 0 < M := by positivity
    let y : ℝ × ℝ := x + (r / (2 * M)) • v
    have hdist : dist y x < r := by
      rw [Prod.dist_eq]
      have h1 : dist y.1 x.1 < r := by
        rw [Real.dist_eq]
        have : y.1 - x.1 = r / (2 * M) * v.1 := by simp [y]
        rw [this, abs_mul, abs_of_pos (by positivity)]
        have hv1 : |v.1| < M := by dsimp only [M]; linarith [le_max_left |v.1| |v.2|]
        have : r / (2 * M) * |v.1| < r / (2 * M) * M :=
          mul_lt_mul_of_pos_left hv1 (by positivity)
        have hEq : r / (2 * M) * M = r / 2 := by field_simp [ne_of_gt hM]
        linarith
      have h2 : dist y.2 x.2 < r := by
        rw [Real.dist_eq]
        have : y.2 - x.2 = r / (2 * M) * v.2 := by simp [y]
        rw [this, abs_mul, abs_of_pos (by positivity)]
        have hv2 : |v.2| < M := by dsimp only [M]; linarith [le_max_right |v.1| |v.2|]
        have : r / (2 * M) * |v.2| < r / (2 * M) * M :=
          mul_lt_mul_of_pos_left hv2 (by positivity)
        have hEq : r / (2 * M) * M = r / 2 := by field_simp [ne_of_gt hM]
        linarith
      exact max_lt h1 h2
    have hy_ge : 0 ≤ lineFn n i (nextFin hn0 i) y :=
      (mem_convexHull_iff_edges hn y).mp (hball (Metric.mem_ball.mpr hdist)) i
    have hy_val : lineFn n i (nextFin hn0 i) y =
        lineFn n i (nextFin hn0 i) x - (r / (2 * M)) * (u.1 ^ 2 + u.2 ^ 2) := by
      simp only [lineFn, cross, y, v, u, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hy_val, heq, zero_sub] at hy_ge
    have : 0 < r / (2 * M) * (u.1 ^ 2 + u.2 ^ 2) := by positivity
    linarith
  · intro hpos
    let S : Set (ℝ × ℝ) := ⋂ i : Fin n, {y : ℝ × ℝ | 0 < lineFn n i (nextFin hn0 i) y}
    have hSopen : IsOpen S :=
      isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (lineFn_continuous n i _))
    have hSsub : S ⊆ convexHull ℝ (Set.range (vertex n)) := by
      intro y hy
      rw [mem_convexHull_iff_edges hn]
      intro i
      exact le_of_lt (Set.mem_iInter.mp hy i)
    exact interior_maximal hSsub hSopen (Set.mem_iInter.mpr hpos)

private lemma mem_segment_iff_lineFn_zero {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j)
    {x : ℝ × ℝ} (hx : normSq x < 1) :
    x ∈ segment ℝ (vertex n i) (vertex n j) ↔ lineFn n i j x = 0 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rw [lineFn_affine n i j _ _ a b hab]
    simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring
  · intro hline
    let u := vertex n j - vertex n i
    have hu_ne : u ≠ 0 := fun h => hij (vertex_injective hn (sub_eq_zero.mp h)).symm
    have hu2 : 0 < normSq u := by
      by_contra h0
      have h1 : u.1 = 0 := by unfold normSq at h0; nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have h2 : u.2 = 0 := by unfold normSq at h0; nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      exact hu_ne (Prod.ext h1 h2)
    let w := x - vertex n i
    let t : ℝ := (u.1 * w.1 + u.2 * w.2) / normSq u
    have hcross : u.1 * w.2 - u.2 * w.1 = 0 := hline
    have hx_eq : x = (1 - t) • vertex n i + t • vertex n j := by
      have hu2' : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := ne_of_gt hu2
      have hw1 : w.1 = t * u.1 := by
        dsimp only [t, normSq]
        rw [div_mul_eq_mul_div, eq_div_iff hu2']
        linear_combination -u.2 * hcross
      have hw2 : w.2 = t * u.2 := by
        dsimp only [t, normSq]
        rw [div_mul_eq_mul_div, eq_div_iff hu2']
        linear_combination u.1 * hcross
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have : x.1 - (vertex n i).1 = t * ((vertex n j).1 - (vertex n i).1) := hw1
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have : x.2 - (vertex n i).2 = t * ((vertex n j).2 - (vertex n i).2) := hw2
        linarith
    have hnorm := normSq_convex_combo (vertex n i) (vertex n j) t
    rw [← hx_eq, normSq_vertex, normSq_vertex] at hnorm
    have hu_sym : normSq (vertex n i - vertex n j) = normSq u := by
      simp only [normSq, u, Prod.fst_sub, Prod.snd_sub]; ring
    rw [hu_sym] at hnorm
    have hprod : 0 < t * (1 - t) := by
      have : t * (1 - t) * normSq u = 1 - normSq x := by linarith
      nlinarith
    have ht0 : 0 ≤ t := by nlinarith
    have ht1 : 0 ≤ 1 - t := by nlinarith
    exact ⟨1 - t, t, ht1, ht0, by ring, hx_eq.symm⟩

private lemma mem_remainingInterior_iff {n : ℕ} (hn : 0 < n) (x : ℝ × ℝ) :
    x ∈ remainingInterior n ↔
      x ∈ interior (convexHull ℝ (Set.range (vertex n))) ∧
      ∀ i j : Fin n, i ≠ j → lineFn n i j x ≠ 0 := by
  unfold remainingInterior
  constructor
  · rintro ⟨hxI, hnot⟩
    refine ⟨hxI, fun i j hij h0 => hnot ?_⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,
      (mem_segment_iff_lineFn_zero hn hij (normSq_lt_one_of_mem_interior hxI)).mpr h0⟩⟩
  · rintro ⟨hxI, hne⟩
    refine ⟨hxI, fun hmem => ?_⟩
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨j, hij_mem⟩
    by_cases hij : i = j
    · subst hij
      rw [segment_same, Set.mem_singleton_iff] at hij_mem
      subst hij_mem
      have := normSq_lt_one_of_mem_interior hxI
      rw [normSq_vertex] at this
      linarith
    · exact hne i j hij ((mem_segment_iff_lineFn_zero hn hij
        (normSq_lt_one_of_mem_interior hxI)).mp hij_mem)

private def chamber (n : ℕ) (σ : Fin n × Fin n → Bool) : Set (ℝ × ℝ) :=
  {x ∈ interior (convexHull ℝ (Set.range (vertex n))) |
    ∀ i j : Fin n, i ≠ j → if σ (i, j) then 0 < lineFn n i j x else lineFn n i j x < 0}

private noncomputable def sigOf (n : ℕ) (x : ℝ × ℝ) : Fin n × Fin n → Bool :=
  fun p => decide (0 < lineFn n p.1 p.2 x)

private lemma chamber_subset_remaining {n : ℕ} (hn : 0 < n) (σ : Fin n × Fin n → Bool) :
    chamber n σ ⊆ remainingInterior n := by
  intro x ⟨hxI, hσ⟩
  rw [mem_remainingInterior_iff hn]
  refine ⟨hxI, fun i j hij => ?_⟩
  have h := hσ i j hij
  cases hσij : σ (i, j) <;> simp only [hσij, Bool.false_eq_true, ↓reduceIte] at h
  · exact ne_of_lt h
  · exact ne_of_gt h

private lemma isOpen_chamber (n : ℕ) (σ : Fin n × Fin n → Bool) : IsOpen (chamber n σ) := by
  have heq : chamber n σ = interior (convexHull ℝ (Set.range (vertex n))) ∩
      ⋂ p : Fin n × Fin n,
        {x | p.1 ≠ p.2 → if σ p then 0 < lineFn n p.1 p.2 x else lineFn n p.1 p.2 x < 0} := by
    ext x
    simp only [chamber, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Prod.forall]
  rw [heq]
  refine isOpen_interior.inter (isOpen_iInter_of_finite fun p => ?_)
  by_cases hp : p.1 = p.2
  · simp [hp]
  · simp only [hp, ne_eq, not_false_eq_true, forall_const]
    cases σ p
    · exact isOpen_lt (lineFn_continuous n p.1 p.2) continuous_const
    · exact isOpen_lt continuous_const (lineFn_continuous n p.1 p.2)

private lemma convex_chamber (n : ℕ) (σ : Fin n × Fin n → Bool) : Convex ℝ (chamber n σ) := by
  intro x ⟨hxI, hxσ⟩ y ⟨hyI, hyσ⟩ a b ha hb hab
  refine ⟨(convex_convexHull ℝ _).interior hxI hyI ha hb hab, fun i j hij => ?_⟩
  rw [lineFn_affine n i j x y a b hab]
  have hx := hxσ i j hij
  have hy := hyσ i j hij
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    cases hσ : σ (i, j) <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢ <;> linarith
  · cases hσ : σ (i, j) <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢ <;> nlinarith

private lemma mem_chamber_sigOf {n : ℕ} (hn : 0 < n) {x : ℝ × ℝ} (hx : x ∈ remainingInterior n) :
    x ∈ chamber n (sigOf n x) := by
  rw [mem_remainingInterior_iff hn] at hx
  refine ⟨hx.1, fun i j hij => ?_⟩
  have hne := hx.2 i j hij
  dsimp only [sigOf]
  by_cases hp : 0 < lineFn n i j x
  · simp [hp]
  · simp [hp, lt_of_le_of_ne (not_lt.mp hp) hne]

private lemma chamber_disjoint {n : ℕ} {σ τ : Fin n × Fin n → Bool}
    {x : ℝ × ℝ} (hx1 : x ∈ chamber n σ) (hx2 : x ∈ chamber n τ) :
    ∀ i j : Fin n, i ≠ j → σ (i, j) = τ (i, j) := by
  intro i j hij
  have h1 := hx1.2 i j hij
  have h2 := hx2.2 i j hij
  cases hs : σ (i, j) <;> cases ht : τ (i, j) <;> simp_all <;> linarith

private lemma connectedComponentIn_eq_chamber {n : ℕ} (hn : 0 < n) {x : ℝ × ℝ}
    (hx : x ∈ remainingInterior n) :
    connectedComponentIn (remainingInterior n) x = chamber n (sigOf n x) := by
  apply Set.Subset.antisymm
  · let C := connectedComponentIn (remainingInterior n) x
    have hCconn : IsPreconnected C := isPreconnected_connectedComponentIn
    have hCsub : C ⊆ remainingInterior n := connectedComponentIn_subset _ _
    let O1 := chamber n (sigOf n x)
    let O2 := ⋃ (τ : Fin n × Fin n → Bool) (_ : ∃ i j, i ≠ j ∧ τ (i, j) ≠ sigOf n x (i, j)),
      chamber n τ
    have hO1 : IsOpen O1 := isOpen_chamber n _
    have hO2 : IsOpen O2 := isOpen_iUnion fun τ => isOpen_iUnion fun _ => isOpen_chamber n τ
    have hcov : C ⊆ O1 ∪ O2 := by
      intro y hy
      have hyU := hCsub hy
      by_cases hsame : ∀ i j : Fin n, i ≠ j → sigOf n y (i, j) = sigOf n x (i, j)
      · left
        have hmem := mem_chamber_sigOf hn hyU
        refine ⟨hmem.1, fun i j hij => ?_⟩
        rw [← hsame i j hij]
        exact hmem.2 i j hij
      · right
        push Not at hsame
        exact Set.mem_iUnion.mpr ⟨sigOf n y, Set.mem_iUnion.mpr ⟨hsame, mem_chamber_sigOf hn hyU⟩⟩
    have hdisj : Disjoint O1 O2 := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      rcases Set.mem_iUnion.mp hy2 with ⟨τ, hτ⟩
      rcases Set.mem_iUnion.mp hτ with ⟨⟨i, j, hij, hne⟩, hy2'⟩
      exact hne (chamber_disjoint hy2' hy1 i j hij)
    intro y hy
    rcases hcov hy with hy1 | hy2
    · exact hy1
    · exfalso
      have hne1 : (C ∩ O1).Nonempty :=
        ⟨x, mem_connectedComponentIn hx, mem_chamber_sigOf hn hx⟩
      have hne2 : (C ∩ O2).Nonempty := ⟨y, hy, hy2⟩
      have hmeet := hCconn O1 O2 hO1 hO2 hcov hne1 hne2
      rcases hmeet with ⟨z, _, hz1, hz2⟩
      exact Set.disjoint_left.mp hdisj hz1 hz2
  · exact (convex_chamber n (sigOf n x)).isPreconnected.subset_connectedComponentIn
      (mem_chamber_sigOf hn hx) (chamber_subset_remaining hn _)

private def closedChamber (n : ℕ) (σ : Fin n × Fin n → Bool) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | ∀ i j : Fin n, i ≠ j →
    if σ (i, j) then 0 ≤ lineFn n i j x else lineFn n i j x ≤ 0}

private lemma closure_chamber_eq {n : ℕ} (hn : 3 ≤ n) {σ : Fin n × Fin n → Bool}
    (hne : (chamber n σ).Nonempty) :
    closure (chamber n σ) = closedChamber n σ := by
  have hn0 : 0 < n := by omega
  obtain ⟨x₀, hx₀⟩ := hne
  have hσ_edge : ∀ i : Fin n, σ (i, nextFin hn0 i) = true := by
    intro i
    have hpos := (mem_interior_convexHull_iff hn x₀).mp hx₀.1 i
    have hii' : i ≠ nextFin hn0 i := by
      intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv
      by_cases hl : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
    have h := hx₀.2 i (nextFin hn0 i) hii'
    cases hval : σ (i, nextFin hn0 i)
    · simp only [hval, Bool.false_eq_true, ↓reduceIte] at h; linarith
    · rfl
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ?_
    · intro x hx i j hij
      have h := hx.2 i j hij
      cases hval : σ (i, j) <;> simp only [hval, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact le_of_lt h
      · exact le_of_lt h
    · have heq : closedChamber n σ =
          ⋂ p : Fin n × Fin n,
            {x | p.1 ≠ p.2 → if σ p then 0 ≤ lineFn n p.1 p.2 x else lineFn n p.1 p.2 x ≤ 0} := by
        ext x; simp [closedChamber, Prod.forall]
      rw [heq]
      refine isClosed_iInter fun p => ?_
      by_cases hp : p.1 = p.2
      · simp [hp]
      · simp only [hp, ne_eq, not_false_eq_true, forall_const]
        cases σ p
        · exact isClosed_le (lineFn_continuous n p.1 p.2) continuous_const
        · exact isClosed_le continuous_const (lineFn_continuous n p.1 p.2)
  · intro y hy
    rw [Metric.mem_closure_iff]
    intro ε hε
    let D := dist y x₀ + 1
    have hD : 0 < D := by positivity
    let t : ℝ := min (1 / 2) (ε / (2 * D))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z : ℝ × ℝ := (1 - t) • y + t • x₀
    have hz_mem : z ∈ chamber n σ := by
      have hz_ineq : ∀ i j : Fin n, i ≠ j →
          if σ (i, j) then 0 < lineFn n i j z else lineFn n i j z < 0 := by
        intro i j hij
        rw [lineFn_affine n i j y x₀ (1 - t) t (by ring)]
        have h1 := hy i j hij
        have h2 := hx₀.2 i j hij
        cases hval : σ (i, j) <;>
          simp only [hval, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        · nlinarith
        · nlinarith
      refine ⟨(mem_interior_convexHull_iff hn z).mpr fun i => ?_, hz_ineq⟩
      have hii' : i ≠ nextFin hn0 i := by
        intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv
        by_cases hl : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · have : i.val + 1 = n := by omega
          rw [this, Nat.mod_self] at hv; omega
      have h := hz_ineq i (nextFin hn0 i) hii'
      simpa [hσ_edge i] using h
    refine ⟨z, hz_mem, ?_⟩
    rw [Prod.dist_eq]
    have hdz1 : dist y.1 z.1 = t * dist y.1 x₀.1 := by
      rw [Real.dist_eq, Real.dist_eq]
      have : y.1 - z.1 = t * (y.1 - x₀.1) := by simp [z]; ring
      rw [this, abs_mul, abs_of_pos ht0]
    have hdz2 : dist y.2 z.2 = t * dist y.2 x₀.2 := by
      rw [Real.dist_eq, Real.dist_eq]
      have : y.2 - z.2 = t * (y.2 - x₀.2) := by simp [z]; ring
      rw [this, abs_mul, abs_of_pos ht0]
    have hleD : max (dist y.1 x₀.1) (dist y.2 x₀.2) < D := by
      rw [← Prod.dist_eq]; dsimp only [D]; linarith
    have htD : t * D ≤ ε / 2 := by
      calc t * D ≤ (ε / (2 * D)) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hD)
        _ = ε / 2 := by field_simp [ne_of_gt hD]
    rw [hdz1, hdz2, ← mul_max_of_nonneg _ _ (le_of_lt ht0)]
    have : t * max (dist y.1 x₀.1) (dist y.2 x₀.2) < t * D :=
      mul_lt_mul_of_pos_left hleD ht0
    linarith

private noncomputable def intersectLines (n : ℕ) (i₁ j₁ i₂ j₂ : Fin n) : ℝ × ℝ :=
  let u₁ := vertex n j₁ - vertex n i₁
  let u₂ := vertex n j₂ - vertex n i₂
  let det := cross u₁ u₂
  let c₁ := cross u₁ (vertex n i₁)
  let c₂ := cross u₂ (vertex n i₂)
  ((u₂.1 * c₁ - u₁.1 * c₂) / det, (u₂.2 * c₁ - u₁.2 * c₂) / det)

private lemma eq_intersectLines_of_lineFn_zero {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} {p : ℝ × ℝ}
    (hdet : cross (vertex n j₁ - vertex n i₁) (vertex n j₂ - vertex n i₂) ≠ 0)
    (h1 : lineFn n i₁ j₁ p = 0) (h2 : lineFn n i₂ j₂ p = 0) :
    p = intersectLines n i₁ j₁ i₂ j₂ := by
  dsimp only [intersectLines]
  set u₁ := vertex n j₁ - vertex n i₁
  set u₂ := vertex n j₂ - vertex n i₂
  have hc1 : cross u₁ (vertex n i₁) = u₁.1 * p.2 - u₁.2 * p.1 := by
    have : u₁.1 * (p.2 - (vertex n i₁).2) - u₁.2 * (p.1 - (vertex n i₁).1) = 0 := h1
    dsimp only [cross]; linarith
  have hc2 : cross u₂ (vertex n i₂) = u₂.1 * p.2 - u₂.2 * p.1 := by
    have : u₂.1 * (p.2 - (vertex n i₂).2) - u₂.2 * (p.1 - (vertex n i₂).1) = 0 := h2
    dsimp only [cross]; linarith
  have hdet' : cross u₁ u₂ ≠ 0 := hdet
  apply Prod.ext
  · symm; dsimp only; rw [div_eq_iff hdet', hc1, hc2]; dsimp only [cross]; ring
  · symm; dsimp only; rw [div_eq_iff hdet', hc1, hc2]; dsimp only [cross]; ring

private lemma extremePoint_mem_intersections {n : ℕ} (hn : 3 ≤ n) {σ : Fin n × Fin n → Bool}
    (hne : (chamber n σ).Nonempty) {p : ℝ × ℝ}
    (hp : p ∈ (closure (chamber n σ)).extremePoints ℝ) :
    p ∈ Set.range (fun q : Fin n × Fin n × Fin n × Fin n =>
      intersectLines n q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hn0 : 0 < n := by omega
  rw [closure_chamber_eq hn hne] at hp
  have hp_mem : p ∈ closedChamber n σ := hp.1
  let active : Set (Fin n × Fin n) := {q | q.1 ≠ q.2 ∧ lineFn n q.1 q.2 p = 0}
  -- Helper: if a nonzero vector d satisfies cross (V j - V i) d = 0 on all active (i, j), contradiction
  have no_dir : ∀ d : ℝ × ℝ, d ≠ 0 →
      ¬ (∀ q ∈ active, cross (vertex n q.2 - vertex n q.1) d = 0) := by
    intro d hd hall
    let inactive : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun q => q.1 ≠ q.2 ∧ lineFn n q.1 q.2 p ≠ 0
    have hpos_val : ∀ q ∈ inactive, 0 < |lineFn n q.1 q.2 p| := fun q hq =>
      abs_pos.mpr (Finset.mem_filter.mp hq).2.2
    let δ : ℝ :=
      if hne_in : inactive.Nonempty then
        (inactive.inf' hne_in fun q => |lineFn n q.1 q.2 p| /
          (|cross (vertex n q.2 - vertex n q.1) d| + 1)) / 2
      else 1
    have hδ : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne_in
      · have hinf : 0 < inactive.inf' hne_in fun q => |lineFn n q.1 q.2 p| /
            (|cross (vertex n q.2 - vertex n q.1) d| + 1) := by
          rw [Finset.lt_inf'_iff]
          intro q hq
          have := hpos_val q hq
          positivity
        linarith
      · norm_num
    have hstep : ∀ s : ℝ, |s| ≤ δ → p + s • d ∈ closedChamber n σ := by
      intro s hs i j hij
      have hlin : lineFn n i j (p + s • d) =
          lineFn n i j p + s * cross (vertex n j - vertex n i) d := by
        simp only [lineFn, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin]
      by_cases h0 : lineFn n i j p = 0
      · have hc0 := hall (i, j) ⟨hij, h0⟩
        rw [h0, hc0, mul_zero, add_zero]
        cases σ (i, j) <;> simp
      · have hq_in : (i, j) ∈ inactive := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h0⟩
        have hne_in : inactive.Nonempty := ⟨(i, j), hq_in⟩
        have hinf_le : 2 * δ ≤ |lineFn n i j p| / (|cross (vertex n j - vertex n i) d| + 1) := by
          dsimp only [δ]; rw [dif_pos hne_in]
          linarith [Finset.inf'_le (fun q => |lineFn n q.1 q.2 p| /
            (|cross (vertex n q.2 - vertex n q.1) d| + 1)) hq_in]
        have hden : 0 < |cross (vertex n j - vertex n i) d| + 1 := by positivity
        have hmul : 2 * δ * (|cross (vertex n j - vertex n i) d| + 1) ≤ |lineFn n i j p| :=
          (le_div_iff₀ hden).mp hinf_le
        have hbound : |s * cross (vertex n j - vertex n i) d| < |lineFn n i j p| := by
          rw [abs_mul]
          have h1 : |s| * |cross (vertex n j - vertex n i) d| ≤
              δ * |cross (vertex n j - vertex n i) d| :=
            mul_le_mul_of_nonneg_right hs (abs_nonneg _)
          nlinarith
        have hsign := hp_mem i j hij
        cases hσ : σ (i, j) <;>
          simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hsign ⊢
        · have hlt0 : lineFn n i j p < 0 := lt_of_le_of_ne hsign h0
          rw [abs_of_neg hlt0] at hbound
          linarith [le_abs_self (s * cross (vertex n j - vertex n i) d)]
        · have hgt0 : 0 < lineFn n i j p := lt_of_le_of_ne hsign (Ne.symm h0)
          rw [abs_of_pos hgt0] at hbound
          linarith [neg_abs_le (s * cross (vertex n j - vertex n i) d)]
    have hplus : p + δ • d ∈ closedChamber n σ := hstep δ (by rw [abs_of_pos hδ])
    have hminus : p + (-δ) • d ∈ closedChamber n σ := hstep (-δ) (by rw [abs_neg, abs_of_pos hδ])
    have hopen : p ∈ openSegment ℝ (p + δ • d) (p + (-δ) • d) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> simp <;> ring
    have heq := hp.2 hplus hminus hopen
    have h0 : δ • d = 0 := by simpa using heq
    exact hd ((smul_eq_zero.mp h0).resolve_left (ne_of_gt hδ))
  by_cases hemp : active.Nonempty
  · obtain ⟨q₁, hq₁⟩ := hemp
    have hu₁_ne : vertex n q₁.2 - vertex n q₁.1 ≠ 0 :=
      fun h => hq₁.1 (vertex_injective hn0 (sub_eq_zero.mp h)).symm
    have hnotall := no_dir (vertex n q₁.2 - vertex n q₁.1) hu₁_ne
    push Not at hnotall
    obtain ⟨q₂, hq₂, hdet⟩ := hnotall
    have hdet' : cross (vertex n q₁.2 - vertex n q₁.1) (vertex n q₂.2 - vertex n q₂.1) ≠ 0 := by
      intro h
      apply hdet
      simp only [cross] at h ⊢; linarith
    exact ⟨(q₁.1, q₁.2, q₂.1, q₂.2),
      (eq_intersectLines_of_lineFn_zero hdet' hq₁.2 hq₂.2).symm⟩
  · exfalso
    apply no_dir (1, 0) (fun h => one_ne_zero (congrArg Prod.fst h))
    intro q hq
    exact (hemp ⟨q, hq⟩).elim

private lemma three_le_ncard_extremePoints {n : ℕ} (hn : 3 ≤ n) {σ : Fin n × Fin n → Bool}
    (hne : (chamber n σ).Nonempty) :
    3 ≤ ((closure (chamber n σ)).extremePoints ℝ).ncard := by
  let K := closure (chamber n σ)
  let E := K.extremePoints ℝ
  have hEfin : E.Finite :=
    (Set.finite_range _).subset (fun p hp => extremePoint_mem_intersections hn hne hp)
  have hKsub : K ⊆ {x : ℝ × ℝ | normSq x ≤ 1} := by
    refine closure_minimal ?_ (isCompact_unitDisk.isClosed)
    intro x hx
    exact convexHull_subset_unitDisk n (interior_subset hx.1)
  have hKcomp : IsCompact K := isCompact_unitDisk.of_isClosed_subset isClosed_closure hKsub
  have hKconv : Convex ℝ K := (convex_chamber n σ).closure
  have hKM : closure (convexHull ℝ E) = K := closure_convexHull_extremePoints hKcomp hKconv
  by_contra hlt
  have hle2 : E.ncard ≤ 2 := by
    change ¬ 3 ≤ E.ncard at hlt; omega
  -- E is finite with at most 2 elements, so E ⊆ {a, b} for some a b : ℝ × ℝ
  have hex2 : ∃ a b : ℝ × ℝ, E ⊆ ({a, b} : Set (ℝ × ℝ)) := by
    have hcard : hEfin.toFinset.card ≤ 2 := by
      rwa [← Set.ncard_coe_finset, hEfin.coe_toFinset]
    by_cases h0 : hEfin.toFinset.card = 0
    · refine ⟨0, 0, fun p hp => ?_⟩
      have : p ∈ hEfin.toFinset := hEfin.mem_toFinset.mpr hp
      rw [Finset.card_eq_zero.mp h0] at this; exact absurd this (by simp)
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      by_cases h1 : (hEfin.toFinset.erase a).Nonempty
      · obtain ⟨b, hb⟩ := h1
        have hsub : hEfin.toFinset ⊆ {a, b} := by
          intro x hx
          by_cases hxa : x = a
          · simp [hxa]
          · have hx_er : x ∈ hEfin.toFinset.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
            have hcard_er : (hEfin.toFinset.erase a).card ≤ 1 := by
              rw [Finset.card_erase_of_mem ha]; omega
            have hxb : x = b := Finset.card_le_one.mp hcard_er x hx_er b hb
            simp [hxb]
        refine ⟨a, b, fun p hp => ?_⟩
        have := hsub (hEfin.mem_toFinset.mpr hp)
        simpa using this
      · refine ⟨a, a, fun p hp => ?_⟩
        have hx := hEfin.mem_toFinset.mpr hp
        by_contra hne_a
        have hne' : p ≠ a := by simpa using hne_a
        exact h1 ⟨p, Finset.mem_erase.mpr ⟨hne', hx⟩⟩
  obtain ⟨a, b, hEsub⟩ := hex2
  -- Find a nonzero normal vector v and constant c such that v·a = c and v·b = c
  have hline : ∃ (v : ℝ × ℝ) (c : ℝ), v ≠ 0 ∧ ∀ x ∈ ({a, b} : Set (ℝ × ℝ)),
      v.1 * x.1 + v.2 * x.2 = c := by
    by_cases hab : a = b
    · refine ⟨(1, 0), a.1, fun h => one_ne_zero (congrArg Prod.fst h), ?_⟩
      intro x hx
      rcases hx with rfl | rfl <;> simp [hab]
    · let v : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
      have hv : v ≠ 0 := by
        intro h
        apply hab
        have h1 : -(b.2 - a.2) = 0 := congrArg Prod.fst h
        have h2 : b.1 - a.1 = 0 := congrArg Prod.snd h
        exact Prod.ext (by linarith) (by linarith)
      refine ⟨v, v.1 * a.1 + v.2 * a.2, hv, ?_⟩
      intro x hx
      rcases hx with rfl | rfl
      · rfl
      · dsimp only [v]; ring
  obtain ⟨v, c, hv_ne, hv_eq⟩ := hline
  let H : Set (ℝ × ℝ) := {x | v.1 * x.1 + v.2 * x.2 = c}
  have hHconv : Convex ℝ H := by
    intro x hx y hy s t _ _ hst
    change v.1 * (s * x.1 + t * y.1) + v.2 * (s * x.2 + t * y.2) = c
    have hx' : v.1 * x.1 + v.2 * x.2 = c := hx
    have hy' : v.1 * y.1 + v.2 * y.2 = c := hy
    calc v.1 * (s * x.1 + t * y.1) + v.2 * (s * x.2 + t * y.2)
        = s * (v.1 * x.1 + v.2 * x.2) + t * (v.1 * y.1 + v.2 * y.2) := by ring
      _ = s * c + t * c := by rw [hx', hy']
      _ = (s + t) * c := by ring
      _ = c := by rw [hst, one_mul]
  have hHcl : IsClosed H :=
    isClosed_eq ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_const
  have hKsubH : K ⊆ H := by
    rw [← hKM]
    exact closure_minimal (convexHull_min (hEsub.trans hv_eq) hHconv) hHcl
  obtain ⟨x, hx⟩ := hne
  have hopen := isOpen_chamber n σ
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨r, hr, hball⟩ := hopen x hx
  let M : ℝ := max |v.1| |v.2| + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := r / (2 * M)
  have hε : 0 < ε := by positivity
  let y : ℝ × ℝ := x + ε • v
  have hdist : dist y x < r := by
    rw [Prod.dist_eq]
    have h1 : dist y.1 x.1 < r := by
      rw [Real.dist_eq]
      have : y.1 - x.1 = ε * v.1 := by simp [y]
      rw [this, abs_mul, abs_of_pos hε]
      have hv1 : |v.1| < M := by dsimp only [M]; linarith [le_max_left |v.1| |v.2|]
      have : ε * |v.1| < ε * M := mul_lt_mul_of_pos_left hv1 hε
      have hEq : ε * M = r / 2 := by dsimp only [ε]; field_simp [ne_of_gt hM]
      linarith
    have h2 : dist y.2 x.2 < r := by
      rw [Real.dist_eq]
      have : y.2 - x.2 = ε * v.2 := by simp [y]
      rw [this, abs_mul, abs_of_pos hε]
      have hv2 : |v.2| < M := by dsimp only [M]; linarith [le_max_right |v.1| |v.2|]
      have : ε * |v.2| < ε * M := mul_lt_mul_of_pos_left hv2 hε
      have hEq : ε * M = r / 2 := by dsimp only [ε]; field_simp [ne_of_gt hM]
      linarith
    exact max_lt h1 h2
  have hxH : v.1 * x.1 + v.2 * x.2 = c := hKsubH (subset_closure hx)
  have hyH : v.1 * y.1 + v.2 * y.2 = c := hKsubH (subset_closure (hball hdist))
  have hv2 : v.1 ^ 2 + v.2 ^ 2 = 0 := by
    have : v.1 * (x.1 + ε * v.1) + v.2 * (x.2 + ε * v.2) = c := hyH
    have : ε * (v.1 ^ 2 + v.2 ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hε)
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact hv_ne (Prod.ext h1 h2)

private lemma vertex_mem_extremePoints_of_closure {n : ℕ} {R : Set (ℝ × ℝ)}
    (hRsub : R ⊆ interior (convexHull ℝ (Set.range (vertex n))))
    {k : Fin n} (hk : vertex n k ∈ closure R) :
    vertex n k ∈ (closure R).extremePoints ℝ := by
  have hcl_disk : closure R ⊆ {x : ℝ × ℝ | normSq x ≤ 1} :=
    closure_minimal (hRsub.trans (interior_subset.trans (convexHull_subset_unitDisk n)))
      isCompact_unitDisk.isClosed
  refine ⟨hk, ?_⟩
  intro x hx y hy hopen
  rcases hopen with ⟨a, b, ha, hb, hab, heq⟩
  have hx_le : normSq x ≤ 1 := hcl_disk hx
  have hy_le : normSq y ≤ 1 := hcl_disk hy
  have h1 : a = 1 - b := by linarith
  subst h1
  have hns := normSq_convex_combo x y b
  rw [heq, normSq_vertex] at hns
  have hdiff : 0 ≤ normSq (x - y) := by unfold normSq; positivity
  have hb1 : 0 < b * (1 - b) := mul_pos hb ha
  have hprod_le : b * (1 - b) * normSq (x - y) ≤ 0 := by nlinarith
  have hzero : normSq (x - y) = 0 := by nlinarith
  have hxy : x = y := by
    have h1 : (x - y).1 = 0 := by unfold normSq at hzero; nlinarith [sq_nonneg (x - y).1, sq_nonneg (x - y).2]
    have h2 : (x - y).2 = 0 := by unfold normSq at hzero; nlinarith [sq_nonneg (x - y).1, sq_nonneg (x - y).2]
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  subst hxy
  have hxk : x = vertex n k := by
    rw [← heq]
    ext <;> simp <;> ring
  exact hxk

private lemma isClosed_convexHull_vertex {n : ℕ} (hn : 3 ≤ n) :
    IsClosed (convexHull ℝ (Set.range (vertex n))) := by
  have hn0 : 0 < n := by omega
  have heq : convexHull ℝ (Set.range (vertex n)) =
      ⋂ i : Fin n, {x : ℝ × ℝ | 0 ≤ lineFn n i (nextFin hn0 i) x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_convexHull_iff_edges hn x
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le continuous_const (lineFn_continuous n i _)

private lemma not_extremePoint_of_parallel_active {n : ℕ} {σ : Fin n × Fin n → Bool}
    {p d : ℝ × ℝ} (hp : p ∈ (closedChamber n σ).extremePoints ℝ) (hd : d ≠ 0)
    (hall : ∀ i j : Fin n, i ≠ j → lineFn n i j p = 0 →
      cross (vertex n j - vertex n i) d = 0) : False := by
  have hp_mem : p ∈ closedChamber n σ := hp.1
  let inactive : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun q => q.1 ≠ q.2 ∧ lineFn n q.1 q.2 p ≠ 0
  have hpos_val : ∀ q ∈ inactive, 0 < |lineFn n q.1 q.2 p| := fun q hq =>
    abs_pos.mpr (Finset.mem_filter.mp hq).2.2
  let δ : ℝ :=
    if hne_in : inactive.Nonempty then
      (inactive.inf' hne_in fun q => |lineFn n q.1 q.2 p| /
        (|cross (vertex n q.2 - vertex n q.1) d| + 1)) / 2
    else 1
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne_in
    · have hinf : 0 < inactive.inf' hne_in fun q => |lineFn n q.1 q.2 p| /
          (|cross (vertex n q.2 - vertex n q.1) d| + 1) := by
        rw [Finset.lt_inf'_iff]
        intro q hq
        have := hpos_val q hq
        positivity
      linarith
    · norm_num
  have hstep : ∀ s : ℝ, |s| ≤ δ → p + s • d ∈ closedChamber n σ := by
    intro s hs i j hij
    have hlin : lineFn n i j (p + s • d) =
        lineFn n i j p + s * cross (vertex n j - vertex n i) d := by
      simp only [lineFn, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hlin]
    by_cases h0 : lineFn n i j p = 0
    · have hc0 := hall i j hij h0
      rw [h0, hc0, mul_zero, add_zero]
      cases σ (i, j) <;> simp
    · have hq_in : (i, j) ∈ inactive := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h0⟩
      have hne_in : inactive.Nonempty := ⟨(i, j), hq_in⟩
      have hinf_le : 2 * δ ≤ |lineFn n i j p| / (|cross (vertex n j - vertex n i) d| + 1) := by
        dsimp only [δ]; rw [dif_pos hne_in]
        linarith [Finset.inf'_le (fun q => |lineFn n q.1 q.2 p| /
          (|cross (vertex n q.2 - vertex n q.1) d| + 1)) hq_in]
      have hden : 0 < |cross (vertex n j - vertex n i) d| + 1 := by positivity
      have hmul : 2 * δ * (|cross (vertex n j - vertex n i) d| + 1) ≤ |lineFn n i j p| :=
        (le_div_iff₀ hden).mp hinf_le
      have hbound : |s * cross (vertex n j - vertex n i) d| < |lineFn n i j p| := by
        rw [abs_mul]
        have h1 : |s| * |cross (vertex n j - vertex n i) d| ≤
            δ * |cross (vertex n j - vertex n i) d| :=
          mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        nlinarith
      have hsign := hp_mem i j hij
      cases hσ : σ (i, j) <;>
        simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hsign ⊢
      · have hlt0 : lineFn n i j p < 0 := lt_of_le_of_ne hsign h0
        rw [abs_of_neg hlt0] at hbound
        linarith [le_abs_self (s * cross (vertex n j - vertex n i) d)]
      · have hgt0 : 0 < lineFn n i j p := lt_of_le_of_ne hsign (Ne.symm h0)
        rw [abs_of_pos hgt0] at hbound
        linarith [neg_abs_le (s * cross (vertex n j - vertex n i) d)]
  have hplus : p + δ • d ∈ closedChamber n σ := hstep δ (by rw [abs_of_pos hδ])
  have hminus : p + (-δ) • d ∈ closedChamber n σ := hstep (-δ) (by rw [abs_neg, abs_of_pos hδ])
  have hopen : p ∈ openSegment ℝ (p + δ • d) (p + (-δ) • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp <;> ring
  have heq := hp.2 hplus hminus hopen
  have h0 : δ • d = 0 := by simpa using heq
  exact hd ((smul_eq_zero.mp h0).resolve_left (ne_of_gt hδ))

private lemma exists_two_nonparallel_active {n : ℕ} (hn : 3 ≤ n) {σ : Fin n × Fin n → Bool}
    (hne : (chamber n σ).Nonempty) {p : ℝ × ℝ}
    (hp : p ∈ (closure (chamber n σ)).extremePoints ℝ) :
    ∃ i₁ j₁ i₂ j₂ : Fin n, i₁ ≠ j₁ ∧ i₂ ≠ j₂ ∧
      cross (vertex n j₁ - vertex n i₁) (vertex n j₂ - vertex n i₂) ≠ 0 ∧
      lineFn n i₁ j₁ p = 0 ∧ lineFn n i₂ j₂ p = 0 := by
  have hn0 : 0 < n := by omega
  rw [closure_chamber_eq hn hne] at hp
  by_cases h1 : ∃ i₁ j₁ : Fin n, i₁ ≠ j₁ ∧ lineFn n i₁ j₁ p = 0
  · obtain ⟨i₁, j₁, hij₁, hz₁⟩ := h1
    have hu₁_ne : vertex n j₁ - vertex n i₁ ≠ 0 :=
      fun h => hij₁ (vertex_injective hn0 (sub_eq_zero.mp h)).symm
    have hnotall : ¬ ∀ i₂ j₂ : Fin n, i₂ ≠ j₂ → lineFn n i₂ j₂ p = 0 →
        cross (vertex n j₂ - vertex n i₂) (vertex n j₁ - vertex n i₁) = 0 :=
      not_extremePoint_of_parallel_active hp hu₁_ne
    push Not at hnotall
    obtain ⟨i₂, j₂, hij₂, hz₂, hdet⟩ := hnotall
    have hdet' : cross (vertex n j₁ - vertex n i₁) (vertex n j₂ - vertex n i₂) ≠ 0 := by
      intro h; apply hdet; simp only [cross] at h ⊢; linarith
    exact ⟨i₁, j₁, i₂, j₂, hij₁, hij₂, hdet', hz₁, hz₂⟩
  · exfalso
    push Not at h1
    exact not_extremePoint_of_parallel_active (d := (1, 0)) hp
      (fun h => one_ne_zero (congrArg Prod.fst h))
      (fun i j hij hz => absurd hz (h1 i j hij))

private lemma mem_extremePoints_of_mem_closure {n : ℕ} (hn : 3 ≤ n)
    {σ₀ σ : Fin n × Fin n → Bool}
    (hne₀ : (chamber n σ₀).Nonempty) (hp₀ : p ∈ (closure (chamber n σ₀)).extremePoints ℝ)
    (hne : (chamber n σ).Nonempty) (hpcl : p ∈ closure (chamber n σ)) :
    p ∈ (closure (chamber n σ)).extremePoints ℝ := by
  obtain ⟨i₁, j₁, i₂, j₂, h1ne, h2ne, hdet, hz1, hz2⟩ :=
    exists_two_nonparallel_active hn hne₀ hp₀
  rw [closure_chamber_eq hn hne] at hpcl ⊢
  refine ⟨hpcl, fun x hx y hy hopen => ?_⟩
  rcases hopen with ⟨a, b, ha, hb, hab, heq⟩
  have hzero : ∀ i j : Fin n, i ≠ j → lineFn n i j p = 0 → lineFn n i j x = 0 := by
    intro i j hij hz
    rw [← heq, lineFn_affine n i j x y a b hab] at hz
    have hxi := hx i j hij
    have hyi := hy i j hij
    cases hσ : σ (i, j) <;>
      simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxi hyi <;> nlinarith
  have hx1 : lineFn n i₁ j₁ x = 0 := hzero i₁ j₁ h1ne hz1
  have hx2 : lineFn n i₂ j₂ x = 0 := hzero i₂ j₂ h2ne hz2
  rw [eq_intersectLines_of_lineFn_zero hdet hx1 hx2,
    eq_intersectLines_of_lineFn_zero hdet hz1 hz2]

private lemma extremePoint_not_mem_remainingInterior {n : ℕ} (hn : 3 ≤ n)
    {σ : Fin n × Fin n → Bool} (hne : (chamber n σ).Nonempty) {p : ℝ × ℝ}
    (hp : p ∈ (closure (chamber n σ)).extremePoints ℝ) :
    p ∉ remainingInterior n := by
  have hn0 : 0 < n := by omega
  obtain ⟨i₁, j₁, _, _, h1ne, _, _, hz1, _⟩ := exists_two_nonparallel_active hn hne hp
  rw [mem_remainingInterior_iff hn0]
  intro hrem
  exact hrem.2 i₁ j₁ h1ne hz1

private lemma same_sign_nextFin {n : ℕ} (hn : 3 ≤ n) (i₀ a b : Fin n)
    (hab : a ≠ b) (ha0 : a ≠ i₀) (ha1 : a ≠ nextFin (by omega) i₀)
    (hb0 : b ≠ i₀) (hb1 : b ≠ nextFin (by omega) i₀) :
    (0 < lineFn n a b (vertex n i₀) ∧ 0 < lineFn n a b (vertex n (nextFin (by omega) i₀))) ∨
    (lineFn n a b (vertex n i₀) < 0 ∧ lineFn n a b (vertex n (nextFin (by omega) i₀)) < 0) := by
  have hn0 : 0 < n := by omega
  set i₁ := nextFin hn0 i₀
  have hpos_of_lt : ∀ u v k : Fin n, u < v → (k < u ∨ v < k) → 0 < lineFn n u v (vertex n k) := by
    intro u v k huv h
    rcases h with hku | hvk
    · have hpos := cross_vertex_pos_of_lt hn0 hku huv
      rw [← lineFn_cycle] at hpos; exact hpos
    · exact cross_vertex_pos_of_lt hn0 huv hvk
  have hneg_of_btwn : ∀ u v k : Fin n, u < k → k < v → lineFn n u v (vertex n k) < 0 := by
    intro u v k huk hkv
    have hpos := cross_vertex_pos_of_lt hn0 huk hkv
    have : lineFn n u v (vertex n k) = -lineFn n u k (vertex n v) := by
      simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have hordered : ∀ u v : Fin n, u < v →
      u ≠ i₀ → u ≠ i₁ → v ≠ i₀ → v ≠ i₁ →
      (0 < lineFn n u v (vertex n i₀) ∧ 0 < lineFn n u v (vertex n i₁)) ∨
      (lineFn n u v (vertex n i₀) < 0 ∧ lineFn n u v (vertex n i₁) < 0) := by
    intro u v huv hu0 hu1 hv0 hv1
    have hu0v : u.val ≠ i₀.val := fun h => hu0 (Fin.ext h)
    have hu1v : u.val ≠ i₁.val := fun h => hu1 (Fin.ext h)
    have hv0v : v.val ≠ i₀.val := fun h => hv0 (Fin.ext h)
    have hv1v : v.val ≠ i₁.val := fun h => hv1 (Fin.ext h)
    have huvv : u.val < v.val := huv
    have hi1v : i₁.val = (i₀.val + 1) % n := rfl
    by_cases hlt : i₀.val + 1 < n
    · have h1 : i₁.val = i₀.val + 1 := by rw [hi1v, Nat.mod_eq_of_lt hlt]
      by_cases hmid : u.val < i₀.val ∧ i₀.val < v.val
      · right
        exact ⟨hneg_of_btwn u v i₀ hmid.1 hmid.2,
          hneg_of_btwn u v i₁ (by show u.val < i₁.val; omega) (by show i₁.val < v.val; omega)⟩
      · left
        have hout0 : i₀ < u ∨ v < i₀ := by
          by_cases h : i₀.val < u.val
          · exact Or.inl h
          · exact Or.inr (by show v.val < i₀.val; omega)
        have hout1 : i₁ < u ∨ v < i₁ := by
          by_cases h : i₁.val < u.val
          · exact Or.inl h
          · exact Or.inr (by show v.val < i₁.val; omega)
        exact ⟨hpos_of_lt u v i₀ huv hout0, hpos_of_lt u v i₁ huv hout1⟩
    · have hk_last : i₀.val = n - 1 := by omega
      have h1 : i₁.val = 0 := by rw [hi1v, show i₀.val + 1 = n by omega, Nat.mod_self]
      left
      exact ⟨hpos_of_lt u v i₀ huv (Or.inr (by show v.val < i₀.val; omega)),
        hpos_of_lt u v i₁ huv (Or.inl (by show i₁.val < u.val; omega))⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hordered a b hlt ha0 ha1 hb0 hb1
  · rcases hordered b a hgt hb0 hb1 ha0 ha1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; rw [lineFn_swap n b a, lineFn_swap n b a]; exact ⟨by linarith, by linarith⟩
    · left; rw [lineFn_swap n b a, lineFn_swap n b a]; exact ⟨by linarith, by linarith⟩

private lemma extremePoint_mem_interior_or_vertex {n : ℕ} (hn : 3 ≤ n)
    {σ : Fin n × Fin n → Bool} (hne : (chamber n σ).Nonempty) {p : ℝ × ℝ}
    (hp : p ∈ (closure (chamber n σ)).extremePoints ℝ) :
    p ∈ interior (convexHull ℝ (Set.range (vertex n))) ∨ p ∈ Set.range (vertex n) := by
  have hn0 : 0 < n := by omega
  by_contra hnot
  push Not at hnot
  obtain ⟨hp_not_int, hp_not_v⟩ := hnot
  have hp_poly : p ∈ convexHull ℝ (Set.range (vertex n)) := by
    have hsub : closure (chamber n σ) ⊆ convexHull ℝ (Set.range (vertex n)) :=
      closure_minimal (fun x hx => interior_subset hx.1) (isClosed_convexHull_vertex hn)
    exact hsub hp.1
  have hge := (mem_convexHull_iff_edges hn p).mp hp_poly
  have hnotall : ¬ ∀ i : Fin n, 0 < lineFn n i (nextFin hn0 i) p := by
    intro hall; exact hp_not_int ((mem_interior_convexHull_iff hn p).mpr hall)
  push Not at hnotall
  obtain ⟨i₀, hi₀_le⟩ := hnotall
  set i₁ := nextFin hn0 i₀
  have hi₀_zero : lineFn n i₀ i₁ p = 0 := le_antisymm hi₀_le (hge i₀)
  have hi₀_ne : i₀ ≠ i₁ := by
    intro h; have hv := congrArg Fin.val h; dsimp [i₁, nextFin] at hv
    by_cases hl : i₀.val + 1 < n
    · rw [Nat.mod_eq_of_lt hl] at hv; omega
    · have : i₀.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  let u := vertex n i₁ - vertex n i₀
  have hu_ne : u ≠ 0 := fun h => hi₀_ne (vertex_injective hn0 (sub_eq_zero.mp h)).symm
  have hu2 : 0 < normSq u := by
    by_contra h0
    have h1 : u.1 = 0 := by unfold normSq at h0; nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by unfold normSq at h0; nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact hu_ne (Prod.ext h1 h2)
  let w := p - vertex n i₀
  let t : ℝ := (u.1 * w.1 + u.2 * w.2) / normSq u
  have hcross : u.1 * w.2 - u.2 * w.1 = 0 := hi₀_zero
  have hp_eq : p = (1 - t) • vertex n i₀ + t • vertex n i₁ := by
    have hu2' : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := ne_of_gt hu2
    have hw1 : w.1 = t * u.1 := by
      dsimp only [t, normSq]
      rw [div_mul_eq_mul_div, eq_div_iff hu2']
      linear_combination -u.2 * hcross
    have hw2 : w.2 = t * u.2 := by
      dsimp only [t, normSq]
      rw [div_mul_eq_mul_div, eq_div_iff hu2']
      linear_combination u.1 * hcross
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have : p.1 - (vertex n i₀).1 = t * ((vertex n i₁).1 - (vertex n i₀).1) := hw1
      linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have : p.2 - (vertex n i₀).2 = t * ((vertex n i₁).2 - (vertex n i₀).2) := hw2
      linarith
  have hnorm_le : normSq p ≤ 1 := convexHull_subset_unitDisk n hp_poly
  have hnorm := normSq_convex_combo (vertex n i₀) (vertex n i₁) t
  rw [← hp_eq, normSq_vertex, normSq_vertex] at hnorm
  have hu_sym : normSq (vertex n i₀ - vertex n i₁) = normSq u := by
    simp only [normSq, u, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hu_sym] at hnorm
  have hprod : 0 ≤ t * (1 - t) := by
    have : t * (1 - t) * normSq u = 1 - normSq p := by linarith
    nlinarith
  have ht0 : t ≠ 0 := by
    intro h0; apply hp_not_v; refine ⟨i₀, ?_⟩; rw [hp_eq, h0]; simp
  have ht1 : t ≠ 1 := by
    intro h1; apply hp_not_v; refine ⟨i₁, ?_⟩; rw [hp_eq, h1]; simp
  have ht_pos : 0 < t := by
    have : 0 ≤ t := by nlinarith
    exact lt_of_le_of_ne this (Ne.symm ht0)
  have ht_lt1 : t < 1 := by
    have : t ≤ 1 := by nlinarith
    exact lt_of_le_of_ne this ht1
  rw [closure_chamber_eq hn hne] at hp
  refine not_extremePoint_of_parallel_active hp hu_ne (fun a b hab hz => ?_)
  by_cases hpair : (a = i₀ ∧ b = i₁) ∨ (a = i₁ ∧ b = i₀)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [u, cross, Prod.fst_sub, Prod.snd_sub] <;> ring
  · exfalso
    rw [hp_eq, lineFn_affine n a b _ _ (1 - t) t (by ring)] at hz
    by_cases ha0 : a = i₀
    · subst ha0
      have hb1 : b ≠ i₁ := fun h => hpair (Or.inl ⟨rfl, h⟩)
      have hz0 : lineFn n a b (vertex n a) = 0 := by simp [lineFn, cross]
      have hne1 := lineFn_vertex_ne_zero hn0 hab hi₀_ne hb1
      rw [hz0, mul_zero, zero_add] at hz
      exact hne1 ((mul_eq_zero.mp hz).resolve_left (ne_of_gt ht_pos))
    by_cases hb0 : b = i₀
    · subst hb0
      have ha1 : a ≠ i₁ := fun h => hpair (Or.inr ⟨h, rfl⟩)
      have hz0 : lineFn n a b (vertex n b) = 0 := by
        simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring
      have hne1 := lineFn_vertex_ne_zero hn0 hab ha1 hi₀_ne
      rw [hz0, mul_zero, zero_add] at hz
      exact hne1 ((mul_eq_zero.mp hz).resolve_left (ne_of_gt ht_pos))
    by_cases ha1 : a = i₁
    · subst ha1
      have hz1 : lineFn n i₁ b (vertex n i₁) = 0 := by simp [lineFn, cross]
      have hne0 := lineFn_vertex_ne_zero hn0 hab hi₀_ne.symm hb0
      rw [hz1, mul_zero, add_zero] at hz
      exact hne0 ((mul_eq_zero.mp hz).resolve_left (by linarith))
    by_cases hb1 : b = i₁
    · subst hb1
      have hz1 : lineFn n a i₁ (vertex n i₁) = 0 := by
        simp only [lineFn, cross, Prod.fst_sub, Prod.snd_sub]; ring
      have hne0 := lineFn_vertex_ne_zero hn0 hab ha0 hi₀_ne.symm
      rw [hz1, mul_zero, add_zero] at hz
      exact hne0 ((mul_eq_zero.mp hz).resolve_left (by linarith))
    rcases same_sign_nextFin hn i₀ a b hab ha0 ha1 hb0 hb1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · nlinarith
    · nlinarith

private lemma exists_generic_slope (S : Finset (ℝ × ℝ)) :
    ∃ a : ℝ, Set.InjOn (fun x : ℝ × ℝ => a * x.1 + x.2) (S : Set (ℝ × ℝ)) := by
  let slopes : Finset ℝ :=
    insert 0 ((S ×ˢ S).image fun pq =>
      if pq.1.1 = pq.2.1 then 0 else -(pq.1.2 - pq.2.2) / (pq.1.1 - pq.2.1))
  let a : ℝ := slopes.max' (Finset.insert_nonempty _ _) + 1
  refine ⟨a, fun p hp q hq hL => ?_⟩
  by_cases h1 : p.1 = q.1
  · exact Prod.ext h1 (by dsimp only at hL; rw [h1] at hL; linarith)
  · exfalso
    have hsub : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h1
    have ha_eq : a = -(p.2 - q.2) / (p.1 - q.1) := by
      rw [eq_div_iff hsub]; dsimp only at hL; linarith
    have hmem : -(p.2 - q.2) / (p.1 - q.1) ∈ slopes :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, q),
        Finset.mem_product.mpr ⟨hp, hq⟩, by simp [h1]⟩)
    have hle := Finset.le_max' slopes _ hmem
    dsimp only [a] at ha_eq
    linarith

private lemma exists_min_max_pair {L : ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ)}
    (hTfin : T.Finite) (hTcard : 2 ≤ T.ncard) (hLinj : Set.InjOn L T) :
    ∃ p q : ℝ × ℝ, p ∈ T ∧ q ∈ T ∧ L p < L q ∧
      (∀ y ∈ T, L p ≤ L y) ∧ (∀ y ∈ T, L y ≤ L q) ∧
      ({p, q} : Set (ℝ × ℝ)) ⊆ T ∧ ({p, q} : Set (ℝ × ℝ)).ncard = 2 := by
  have hcard : 2 ≤ hTfin.toFinset.card := by
    rwa [← Set.ncard_coe_finset, hTfin.coe_toFinset]
  have hne : hTfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp_fs, hple⟩ := Finset.exists_min_image hTfin.toFinset L hne
  obtain ⟨q, hq_fs, hqge⟩ := Finset.exists_max_image hTfin.toFinset L hne
  have hp : p ∈ T := hTfin.mem_toFinset.mp hp_fs
  have hq : q ∈ T := hTfin.mem_toFinset.mp hq_fs
  have hp_all : ∀ y ∈ T, L p ≤ L y := fun y hy => hple y (hTfin.mem_toFinset.mpr hy)
  have hq_all : ∀ y ∈ T, L y ≤ L q := fun y hy => hqge y (hTfin.mem_toFinset.mpr hy)
  have hpq : p ≠ q := by
    intro heq
    obtain ⟨r, hr_fs, hr_ne⟩ := Finset.exists_mem_ne (by omega : 1 < hTfin.toFinset.card) p
    have hr : r ∈ T := hTfin.mem_toFinset.mp hr_fs
    have h1 := hp_all r hr
    have h2 := hq_all r hr
    rw [← heq] at h2
    exact hr_ne (hLinj hr hp (le_antisymm h2 h1))
  have hlt : L p < L q :=
    lt_of_le_of_ne (hp_all q hq) (fun h => hpq (hLinj hp hq h))
  have hsub : ({p, q} : Set (ℝ × ℝ)) ⊆ T := by
    intro y hy; rcases hy with rfl | rfl; exact hp; exact hq
  exact ⟨p, q, hp, hq, hlt, hp_all, hq_all, hsub, Set.ncard_pair hpq⟩

private lemma linear_bounds_convexHull {a lo hi : ℝ} {T : Set (ℝ × ℝ)}
    (hbound : ∀ y ∈ T, lo ≤ a * y.1 + y.2 ∧ a * y.1 + y.2 ≤ hi) :
    ∀ y ∈ convexHull ℝ T, lo ≤ a * y.1 + y.2 ∧ a * y.1 + y.2 ≤ hi := by
  let S : Set (ℝ × ℝ) := {y | lo ≤ a * y.1 + y.2 ∧ a * y.1 + y.2 ≤ hi}
  have hSconv : Convex ℝ S := by
    intro x hx y hy s t hs ht hst
    have hx' : lo ≤ a * x.1 + x.2 ∧ a * x.1 + x.2 ≤ hi := hx
    have hy' : lo ≤ a * y.1 + y.2 ∧ a * y.1 + y.2 ≤ hi := hy
    change lo ≤ a * (s * x.1 + t * y.1) + (s * x.2 + t * y.2) ∧
      a * (s * x.1 + t * y.1) + (s * x.2 + t * y.2) ≤ hi
    have hlin : a * (s * x.1 + t * y.1) + (s * x.2 + t * y.2) =
        s * (a * x.1 + x.2) + t * (a * y.1 + y.2) := by ring
    rw [hlin]
    constructor
    · calc lo = s * lo + t * lo := by rw [← add_mul, hst, one_mul]
        _ ≤ s * (a * x.1 + x.2) + t * (a * y.1 + y.2) :=
          add_le_add (mul_le_mul_of_nonneg_left hx'.1 hs) (mul_le_mul_of_nonneg_left hy'.1 ht)
    · calc s * (a * x.1 + x.2) + t * (a * y.1 + y.2)
          ≤ s * hi + t * hi :=
          add_le_add (mul_le_mul_of_nonneg_left hx'.2 hs) (mul_le_mul_of_nonneg_left hy'.2 ht)
        _ = hi := by rw [← add_mul, hst, one_mul]
  exact convexHull_min hbound hSconv

private lemma linear_bounds_closure_convexHull {a lo hi : ℝ} {T : Set (ℝ × ℝ)}
    (hbound : ∀ y ∈ T, lo ≤ a * y.1 + y.2 ∧ a * y.1 + y.2 ≤ hi) :
    ∀ y ∈ closure (convexHull ℝ T), lo ≤ a * y.1 + y.2 ∧ a * y.1 + y.2 ≤ hi := by
  let S : Set (ℝ × ℝ) := {y | lo ≤ a * y.1 + y.2 ∧ a * y.1 + y.2 ≤ hi}
  have hLcont : Continuous (fun y : ℝ × ℝ => a * y.1 + y.2) := by fun_prop
  have hScl : IsClosed S :=
    (isClosed_le continuous_const hLcont).inter (isClosed_le hLcont continuous_const)
  exact closure_minimal (linear_bounds_convexHull hbound) hScl

private lemma not_min_max_of_mem_open {a lo hi : ℝ} {U K : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUK : U ⊆ K) {x y : ℝ × ℝ}
    (hy : y ∈ U) (hLy : a * y.1 + y.2 = a * x.1 + x.2)
    (hK : ∀ z ∈ K, lo ≤ a * z.1 + z.2 ∧ a * z.1 + z.2 ≤ hi) :
    lo < a * x.1 + x.2 ∧ a * x.1 + x.2 < hi := by
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU y hy
  let v : ℝ × ℝ := (a, 1)
  let M : ℝ := max |a| 1 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := r / (2 * M)
  have hδ : 0 < δ := by positivity
  have hdist_step : ∀ s : ℝ, |s| = δ → dist (y + s • v) y < r := by
    intro s hs
    rw [Prod.dist_eq]
    have h1 : dist (y + s • v).1 y.1 < r := by
      rw [Real.dist_eq]
      have : (y + s • v).1 - y.1 = s * a := by simp [v]
      rw [this, abs_mul, hs]
      have hv1 : |a| < M := by dsimp only [M]; linarith [le_max_left |a| 1]
      have : δ * |a| < δ * M := mul_lt_mul_of_pos_left hv1 hδ
      have hEq : δ * M = r / 2 := by dsimp only [δ]; field_simp [ne_of_gt hM]
      linarith
    have h2 : dist (y + s • v).2 y.2 < r := by
      rw [Real.dist_eq]
      have : (y + s • v).2 - y.2 = s * 1 := by simp [v]
      rw [this, mul_one, hs]
      have hv2 : (1 : ℝ) < M := by dsimp only [M]; linarith [le_max_right |a| 1]
      have : δ * 1 < δ * M := mul_lt_mul_of_pos_left hv2 hδ
      have hEq : δ * M = r / 2 := by dsimp only [δ]; field_simp [ne_of_gt hM]
      linarith
    exact max_lt h1 h2
  have hplus := hK (y + δ • v) (hUK (hball (hdist_step δ (abs_of_pos hδ))))
  have hminus := hK (y + (-δ) • v) (hUK (hball (hdist_step (-δ) (by rw [abs_neg, abs_of_pos hδ]))))
  have hLp : a * (y + δ • v).1 + (y + δ • v).2 = (a * x.1 + x.2) + δ * (a ^ 2 + 1) := by
    simp only [v, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
  have hLm : a * (y + (-δ) • v).1 + (y + (-δ) • v).2 = (a * x.1 + x.2) - δ * (a ^ 2 + 1) := by
    simp only [v, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
  have hpos : 0 < δ * (a ^ 2 + 1) := by positivity
  exact ⟨by linarith [hminus.1], by linarith [hplus.2]⟩

private lemma chamber_eq_of_mem_both {n : ℕ} {σ₁ σ₂ : Fin n × Fin n → Bool}
    {y : ℝ × ℝ} (hy1 : y ∈ chamber n σ₁) (hy2 : y ∈ chamber n σ₂) :
    chamber n σ₁ = chamber n σ₂ := by
  have hsame := chamber_disjoint hy1 hy2
  ext z
  simp only [chamber, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzI, hz⟩; exact ⟨hzI, fun i j hij => by rw [← hsame i j hij]; exact hz i j hij⟩
  · rintro ⟨hzI, hz⟩; exact ⟨hzI, fun i j hij => by rw [hsame i j hij]; exact hz i j hij⟩

theorem main : OMA.R_oeis_a067151_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a067151_R1_H1_R1.H2
  refine Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn3 : 3 ≤ n := by omega
  let F : Set (Set (ℝ × ℝ)) := {R : Set (ℝ × ℝ) |
    ∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x}
  let P : Set (ℝ × ℝ) → Set (ℝ × ℝ) := fun R => (closure R).extremePoints ℝ
  -- Basic finiteness & chamber representation for every R ∈ F
  have hR_chamber : ∀ R ∈ F, ∃ σ : Fin n × Fin n → Bool,
      R = chamber n σ ∧ (chamber n σ).Nonempty := by
    rintro R ⟨x, hx, rfl⟩
    exact ⟨sigOf n x, connectedComponentIn_eq_chamber hn0 hx, ⟨x, mem_chamber_sigOf hn0 hx⟩⟩
  have hFfin : F.Finite := by
    have hsub : F ⊆ Set.range (chamber n) := by
      rintro R hR
      obtain ⟨σ, rfl, _⟩ := hR_chamber R hR
      exact ⟨σ, rfl⟩
    exact (Set.finite_range (chamber n)).subset hsub
  have hVfin : (⋃ R ∈ F, P R).Finite := by
    have hsub : (⋃ R ∈ F, P R) ⊆ Set.range (fun q : Fin n × Fin n × Fin n × Fin n =>
        intersectLines n q.1 q.2.1 q.2.2.1 q.2.2.2) := by
      rintro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨R, hR, hpR⟩
      obtain ⟨σ, rfl, hne⟩ := hR_chamber R hR
      exact extremePoint_mem_intersections hn3 hne hpR
    exact (Set.finite_range _).subset hsub
  have hPR_fin : ∀ R ∈ F, (P R).Finite := fun R hR =>
    hVfin.subset (Set.subset_biUnion_of_mem hR)
  have hPR_deg : ∀ R ∈ F, 3 ≤ (P R).ncard := by
    intro R hR
    obtain ⟨σ, rfl, hne⟩ := hR_chamber R hR
    exact three_le_ncard_extremePoints hn3 hne
  -- Choose a generic linear functional L(x) = a * x.1 + x.2
  let S_pts : Finset (ℝ × ℝ) := hVfin.toFinset ∪ Finset.univ.image (vertex n)
  obtain ⟨a, ha_inj⟩ := exists_generic_slope S_pts
  let L : ℝ × ℝ → ℝ := fun x => a * x.1 + x.2
  let d : ℝ × ℝ := (1, -a)
  have hV_sub_S : (⋃ R ∈ F, P R) ⊆ (S_pts : Set (ℝ × ℝ)) := by
    intro p hp
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hVfin.mem_toFinset.mpr hp))
  have hVtx_sub_S : Set.range (vertex n) ⊆ (S_pts : Set (ℝ × ℝ)) := by
    rintro _ ⟨k, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
  have hL_inj_V : Set.InjOn L (⋃ R ∈ F, P R) := ha_inj.mono hV_sub_S
  have hL_inj_Vtx : Set.InjOn L (Set.range (vertex n)) := ha_inj.mono hVtx_sub_S
  have hcross_d : ∀ i j : Fin n, i ≠ j → cross (vertex n j - vertex n i) d ≠ 0 := by
    intro i j hij h0
    have hLeq : L (vertex n i) = L (vertex n j) := by
      have : ((vertex n j).1 - (vertex n i).1) * (-a) - ((vertex n j).2 - (vertex n i).2) * 1 = 0 := h0
      dsimp only [L]; linarith
    exact hij (vertex_injective hn0 (hL_inj_Vtx ⟨i, rfl⟩ ⟨j, rfl⟩ hLeq))
  have hL_shift : ∀ (x : ℝ × ℝ) (t : ℝ), L (x + t • d) = L x := by
    intro x t
    simp only [L, d, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  -- Construct E = {e_min, e_max} on Set.range (vertex n)
  have hVtx_card : 2 ≤ (Set.range (vertex n)).ncard := by
    rw [Set.ncard_range_of_injective (vertex_injective hn0), Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega
  obtain ⟨e_min, e_max, hemin_mem, hemax_mem, he_lt, hemin_le, hemax_ge, hE_sub, hE_card⟩ :=
    exists_min_max_pair (Set.finite_range (vertex n)) hVtx_card hL_inj_Vtx
  let E : Set (ℝ × ℝ) := {e_min, e_max}
  have hPoly_bounds : ∀ y ∈ convexHull ℝ (Set.range (vertex n)),
      L e_min ≤ L y ∧ L y ≤ L e_max :=
    linear_bounds_convexHull (fun y hy => ⟨hemin_le y hy, hemax_ge y hy⟩)
  -- Construct M R = {m_min R, m_max R} for each R ∈ F
  have hM_ex : ∀ R ∈ F, ∃ p q : ℝ × ℝ, p ∈ P R ∧ q ∈ P R ∧ L p < L q ∧
      (∀ y ∈ P R, L p ≤ L y) ∧ (∀ y ∈ P R, L y ≤ L q) ∧
      ({p, q} : Set (ℝ × ℝ)) ⊆ P R ∧ ({p, q} : Set (ℝ × ℝ)).ncard = 2 := by
    intro R hR
    exact exists_min_max_pair (hPR_fin R hR) (by have := hPR_deg R hR; omega)
      (hL_inj_V.mono (Set.subset_biUnion_of_mem hR))
  let mMin : Set (ℝ × ℝ) → ℝ × ℝ := fun R =>
    if hR : R ∈ F then Classical.choose (hM_ex R hR) else 0
  let mMax : Set (ℝ × ℝ) → ℝ × ℝ := fun R =>
    if hR : R ∈ F then Classical.choose (Classical.choose_spec (hM_ex R hR)) else 0
  have hM_spec : ∀ R (hR : R ∈ F),
      mMin R ∈ P R ∧ mMax R ∈ P R ∧ L (mMin R) < L (mMax R) ∧
      (∀ y ∈ P R, L (mMin R) ≤ L y) ∧ (∀ y ∈ P R, L y ≤ L (mMax R)) ∧
      ({mMin R, mMax R} : Set (ℝ × ℝ)) ⊆ P R ∧ ({mMin R, mMax R} : Set (ℝ × ℝ)).ncard = 2 := by
    intro R hR
    have h := Classical.choose_spec (Classical.choose_spec (hM_ex R hR))
    simpa only [mMin, mMax, dif_pos hR] using h
  let M : Set (ℝ × ℝ) → Set (ℝ × ℝ) := fun R => {mMin R, mMax R}
  refine ⟨E, hE_sub, hE_card, M, ?_, ?_⟩
  · intro R hR
    have hs := hM_spec R hR
    exact ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  · -- Local count at every x ∈ ⋃ R ∈ F, P R
    intro x hxV
    obtain ⟨R₀, hR₀, hxR₀⟩ := Set.mem_iUnion₂.mp hxV
    obtain ⟨σ₀, rfl, hne₀⟩ := hR_chamber R₀ hR₀
    have hx_not_rem : x ∉ remainingInterior n :=
      extremePoint_not_mem_remainingInterior hn3 hne₀ hxR₀
    -- Choose ε > 0 preserving all nonzero lineFn signs along x + t • d
    let inactive : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun q => q.1 ≠ q.2 ∧ lineFn n q.1 q.2 x ≠ 0
    let ε : ℝ :=
      if hne_in : inactive.Nonempty then
        (inactive.inf' hne_in fun q => |lineFn n q.1 q.2 x| /
          (|cross (vertex n q.2 - vertex n q.1) d| + 1)) / 2
      else 1
    have hε : 0 < ε := by
      dsimp only [ε]
      split_ifs with hne_in
      · have hinf : 0 < inactive.inf' hne_in fun q => |lineFn n q.1 q.2 x| /
            (|cross (vertex n q.2 - vertex n q.1) d| + 1) := by
          rw [Finset.lt_inf'_iff]
          intro q hq
          have : 0 < |lineFn n q.1 q.2 x| := abs_pos.mpr (Finset.mem_filter.mp hq).2.2
          positivity
        linarith
      · norm_num
    have hline_shift : ∀ (i j : Fin n) (t : ℝ),
        lineFn n i j (x + t • d) = lineFn n i j x + t * cross (vertex n j - vertex n i) d := by
      intro i j t
      simp only [lineFn, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hsign_pres : ∀ (i j : Fin n) (t : ℝ), i ≠ j → |t| ≤ ε →
        (0 < lineFn n i j x → 0 < lineFn n i j (x + t • d)) ∧
        (lineFn n i j x < 0 → lineFn n i j (x + t • d) < 0) := by
      intro i j t hij ht
      have hbound : lineFn n i j x ≠ 0 →
          |t * cross (vertex n j - vertex n i) d| < |lineFn n i j x| := by
        intro h0
        have hq_in : (i, j) ∈ inactive := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h0⟩
        have hne_in : inactive.Nonempty := ⟨(i, j), hq_in⟩
        have hinf_le : 2 * ε ≤ |lineFn n i j x| / (|cross (vertex n j - vertex n i) d| + 1) := by
          dsimp only [ε]; rw [dif_pos hne_in]
          linarith [Finset.inf'_le (fun q => |lineFn n q.1 q.2 x| /
            (|cross (vertex n q.2 - vertex n q.1) d| + 1)) hq_in]
        have hden : 0 < |cross (vertex n j - vertex n i) d| + 1 := by positivity
        have hmul : 2 * ε * (|cross (vertex n j - vertex n i) d| + 1) ≤ |lineFn n i j x| :=
          (le_div_iff₀ hden).mp hinf_le
        rw [abs_mul]
        have h1 : |t| * |cross (vertex n j - vertex n i) d| ≤
            ε * |cross (vertex n j - vertex n i) d| :=
          mul_le_mul_of_nonneg_right ht (abs_nonneg _)
        nlinarith
      constructor
      · intro hpos
        rw [hline_shift]
        have hb := hbound (ne_of_gt hpos)
        rw [abs_of_pos hpos] at hb
        linarith [neg_abs_le (t * cross (vertex n j - vertex n i) d)]
      · intro hneg
        rw [hline_shift]
        have hb := hbound (ne_of_lt hneg)
        rw [abs_of_neg hneg] at hb
        linarith [le_abs_self (t * cross (vertex n j - vertex n i) d)]
    let x_plus : ℝ × ℝ := x + ε • d
    let x_minus : ℝ × ℝ := x + (-ε) • d
    have hx_step_ne : ∀ (t : ℝ), t ≠ 0 → |t| ≤ ε →
        ∀ i j : Fin n, i ≠ j → lineFn n i j (x + t • d) ≠ 0 := by
      intro t ht0 htε i j hij
      by_cases hz : lineFn n i j x = 0
      · rw [hline_shift, hz, zero_add]
        exact mul_ne_zero ht0 (hcross_d i j hij)
      · rcases lt_or_gt_of_ne hz with hlt | hgt
        · exact ne_of_lt ((hsign_pres i j t hij htε).2 hlt)
        · exact ne_of_gt ((hsign_pres i j t hij htε).1 hgt)
    have hxp_ne : ∀ i j : Fin n, i ≠ j → lineFn n i j x_plus ≠ 0 :=
      hx_step_ne ε (ne_of_gt hε) (by rw [abs_of_pos hε])
    have hxm_ne : ∀ i j : Fin n, i ≠ j → lineFn n i j x_minus ≠ 0 :=
      hx_step_ne (-ε) (neg_ne_zero.mpr (ne_of_gt hε)) (by rw [abs_neg, abs_of_pos hε])
    -- Bounds on L over closure R for every R ∈ F
    have hcl_bounds : ∀ R (hR : R ∈ F), ∀ y ∈ closure R, L (mMin R) ≤ L y ∧ L y ≤ L (mMax R) := by
      intro R hR y hy
      obtain ⟨σ, rfl, hne⟩ := hR_chamber R hR
      have hKsub : closure (chamber n σ) ⊆ {z : ℝ × ℝ | normSq z ≤ 1} :=
        closure_minimal (fun z hz => convexHull_subset_unitDisk n (interior_subset hz.1))
          isCompact_unitDisk.isClosed
      have hKcomp : IsCompact (closure (chamber n σ)) :=
        isCompact_unitDisk.of_isClosed_subset isClosed_closure hKsub
      have hKM : closure (convexHull ℝ (P (chamber n σ))) = closure (chamber n σ) :=
        closure_convexHull_extremePoints hKcomp (convex_chamber n σ).closure
      rw [← hKM] at hy
      have hs := hM_spec _ hR
      exact linear_bounds_closure_convexHull (fun z hz => ⟨hs.2.2.2.1 z hz, hs.2.2.2.2.1 z hz⟩) y hy
    -- Main equivalence: for R ∈ F, x ∈ P R \ M R ↔ x_plus ∈ R ∨ x_minus ∈ R
    have h_iff : ∀ R ∈ F, x ∈ P R \ M R ↔ x_plus ∈ R ∨ x_minus ∈ R := by
      intro R hR
      have hs := hM_spec R hR
      obtain ⟨σ, rfl, hne⟩ := hR_chamber R hR
      constructor
      · -- → direction
        rintro ⟨hxP, hxnotM⟩
        have hxmin_lt : L (mMin (chamber n σ)) < L x := by
          have hle := hs.2.2.2.1 x hxP
          have hne_min : x ≠ mMin (chamber n σ) := fun h => hxnotM (Or.inl h)
          exact lt_of_le_of_ne hle (fun h => hne_min (hL_inj_V (Set.mem_biUnion hR hxP)
            (Set.mem_biUnion hR hs.1) h.symm))
        have hxmax_gt : L x < L (mMax (chamber n σ)) := by
          have hle := hs.2.2.2.2.1 x hxP
          have hne_max : x ≠ mMax (chamber n σ) := fun h => hxnotM (Or.inr h)
          exact lt_of_le_of_ne hle (fun h => hne_max (hL_inj_V (Set.mem_biUnion hR hxP)
            (Set.mem_biUnion hR hs.2.1) h))
        let lam : ℝ := (L x - L (mMin (chamber n σ))) /
          (L (mMax (chamber n σ)) - L (mMin (chamber n σ)))
        have hden : 0 < L (mMax (chamber n σ)) - L (mMin (chamber n σ)) := by linarith
        have hlam0 : 0 < lam := div_pos (by linarith) hden
        have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
        let w : ℝ × ℝ := (1 - lam) • mMin (chamber n σ) + lam • mMax (chamber n σ)
        have hw_cl : w ∈ closure (chamber n σ) :=
          (convex_chamber n σ).closure hs.1.1 hs.2.1.1 (by linarith) (le_of_lt hlam0) (by ring)
        have hw_ne_x : w ≠ x := by
          intro hwx
          have hopen : x ∈ openSegment ℝ (mMin (chamber n σ)) (mMax (chamber n σ)) :=
            ⟨1 - lam, lam, by linarith, hlam0, by ring, hwx⟩
          have heq := hxP.2 hs.1.1 hs.2.1.1 hopen
          rw [heq] at hxmin_lt
          exact lt_irrefl _ hxmin_lt
        have hLw : L w = L x := by
          have : L w = (1 - lam) * L (mMin (chamber n σ)) + lam * L (mMax (chamber n σ)) := by
            simp only [L, w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [this]
          dsimp only [lam]
          field_simp [ne_of_gt hden]; ring
        let s : ℝ := w.1 - x.1
        have hw_shift : w = x + s • d := by
          apply Prod.ext
          · simp [s, d]
          · simp only [s, d, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            dsimp only [L] at hLw; linarith
        have hs_ne : s ≠ 0 := by
          intro hs0; apply hw_ne_x; rw [hw_shift, hs0, zero_smul, add_zero]
        have hσ_edge : ∀ i : Fin n, σ (i, nextFin hn0 i) = true := by
          intro i
          obtain ⟨z₀, hz₀⟩ := hne
          have hpos := (mem_interior_convexHull_iff hn3 z₀).mp hz₀.1 i
          have hii' : i ≠ nextFin hn0 i := by
            intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv
            by_cases hl : i.val + 1 < n
            · rw [Nat.mod_eq_of_lt hl] at hv; omega
            · have : i.val + 1 = n := by omega
              rw [this, Nat.mod_self] at hv; omega
          have h := hz₀.2 i (nextFin hn0 i) hii'
          cases hval : σ (i, nextFin hn0 i)
          · simp only [hval, Bool.false_eq_true, ↓reduceIte] at h; linarith
          · rfl
        have hx_cc : x ∈ closedChamber n σ := by
          rw [← closure_chamber_eq hn3 hne]; exact hxP.1
        have hw_cc : w ∈ closedChamber n σ := by
          rw [← closure_chamber_eq hn3 hne]; exact hw_cl
        have hdir_mem : ∀ (t : ℝ), |t| = ε → 0 < t * s → x + t • d ∈ chamber n σ := by
          intro t ht_abs hts
          have hineq : ∀ i j : Fin n, i ≠ j →
              if σ (i, j) then 0 < lineFn n i j (x + t • d) else lineFn n i j (x + t • d) < 0 := by
            intro i j hij
            by_cases hz : lineFn n i j x = 0
            · have hw_val : lineFn n i j w = s * cross (vertex n j - vertex n i) d := by
                rw [hw_shift, hline_shift, hz, zero_add]
              have ht_val : lineFn n i j (x + t • d) = t * cross (vertex n j - vertex n i) d := by
                rw [hline_shift, hz, zero_add]
              have hcd_ne := hcross_d i j hij
              have hw_s := hw_cc i j hij
              rw [hw_val] at hw_s
              rw [ht_val]
              have ht_ne : t ≠ 0 := by intro h; rw [h, zero_mul] at hts; linarith
              cases hσ : σ (i, j) <;>
                simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hw_s ⊢
              · have hlt : s * cross (vertex n j - vertex n i) d < 0 :=
                  lt_of_le_of_ne hw_s (mul_ne_zero hs_ne hcd_ne)
                have : (t * s) * (t * cross (vertex n j - vertex n i) d) =
                    t ^ 2 * (s * cross (vertex n j - vertex n i) d) := by ring
                have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
                nlinarith
              · have hgt : 0 < s * cross (vertex n j - vertex n i) d :=
                  lt_of_le_of_ne hw_s (Ne.symm (mul_ne_zero hs_ne hcd_ne))
                have : (t * s) * (t * cross (vertex n j - vertex n i) d) =
                    t ^ 2 * (s * cross (vertex n j - vertex n i) d) := by ring
                have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
                nlinarith
            · have hx_s := hx_cc i j hij
              cases hσ : σ (i, j) <;>
                simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hx_s ⊢
              · exact (hsign_pres i j t hij (le_of_eq ht_abs)).2 (lt_of_le_of_ne hx_s hz)
              · exact (hsign_pres i j t hij (le_of_eq ht_abs)).1 (lt_of_le_of_ne hx_s (Ne.symm hz))
          refine ⟨(mem_interior_convexHull_iff hn3 _).mpr fun i => ?_, hineq⟩
          have hii' : i ≠ nextFin hn0 i := by
            intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv
            by_cases hl : i.val + 1 < n
            · rw [Nat.mod_eq_of_lt hl] at hv; omega
            · have : i.val + 1 = n := by omega
              rw [this, Nat.mod_self] at hv; omega
          simpa [hσ_edge i] using hineq i (nextFin hn0 i) hii'
        rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
        · exact Or.inr (hdir_mem (-ε) (by rw [abs_neg, abs_of_pos hε]) (by nlinarith))
        · exact Or.inl (hdir_mem ε (abs_of_pos hε) (by nlinarith))
      · -- ← direction
        intro hmem
        have hfrom_step : ∀ (t : ℝ), |t| ≤ ε → x + t • d ∈ chamber n σ →
            x ∈ P (chamber n σ) \ M (chamber n σ) := by
          intro t htε hyt
          have hx_cl : x ∈ closure (chamber n σ) := by
            rw [closure_chamber_eq hn3 hne]
            intro i j hij
            by_cases hz : lineFn n i j x = 0
            · rw [hz]; cases σ (i, j) <;> simp
            · have hy_s := hyt.2 i j hij
              cases hσ : σ (i, j) <;>
                simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hy_s ⊢
              · by_contra hgt
                have hpos : 0 < lineFn n i j x := not_le.mp hgt
                have := (hsign_pres i j t hij htε).1 hpos
                linarith
              · by_contra hlt
                have hneg : lineFn n i j x < 0 := not_le.mp hlt
                have := (hsign_pres i j t hij htε).2 hneg
                linarith
          have hxP : x ∈ P (chamber n σ) :=
            mem_extremePoints_of_mem_closure hn3 hne₀ hxR₀ hne hx_cl
          have hstrict := not_min_max_of_mem_open (isOpen_chamber n σ) subset_closure
            hyt (hL_shift x t) (hcl_bounds (chamber n σ) hR)
          refine ⟨hxP, fun hxM => ?_⟩
          rcases hxM with rfl | rfl
          · exact lt_irrefl _ hstrict.1
          · exact lt_irrefl _ hstrict.2
        rcases hmem with hxp | hxm
        · exact hfrom_step ε (le_of_eq (abs_of_pos hε)) hxp
        · exact hfrom_step (-ε) (le_of_eq (by rw [abs_neg, abs_of_pos hε])) hxm
    -- Mutual exclusivity: no R ∈ F contains both x_plus and x_minus
    have h_disj : ∀ R ∈ F, ¬ (x_plus ∈ R ∧ x_minus ∈ R) := by
      rintro R hR ⟨hxp, hxm⟩
      obtain ⟨σ, rfl, _⟩ := hR_chamber R hR
      have hx_mid : (1 / 2 : ℝ) • x_plus + (1 / 2 : ℝ) • x_minus = x := by
        ext <;> simp [x_plus, x_minus] <;> ring
      have hx_in : x ∈ chamber n σ := by
        rw [← hx_mid]
        exact (convex_chamber n σ) hxp hxm (by norm_num) (by norm_num) (by norm_num)
      exact hx_not_rem (chamber_subset_remaining hn0 σ hx_in)
    -- Count how many R ∈ F contain a point y off all chord lines
    have h_count : ∀ y : ℝ × ℝ, (∀ i j : Fin n, i ≠ j → lineFn n i j y ≠ 0) →
        (∑ R ∈ hFfin.toFinset, if y ∈ R then (1 : ℝ) else 0) =
          if y ∈ interior (convexHull ℝ (Set.range (vertex n))) then 1 else 0 := by
      intro y hy_ne
      by_cases hyI : y ∈ interior (convexHull ℝ (Set.range (vertex n)))
      · simp only [hyI, ↓reduceIte]
        have hy_rem : y ∈ remainingInterior n := (mem_remainingInterior_iff hn0 y).mpr ⟨hyI, hy_ne⟩
        let Ry := connectedComponentIn (remainingInterior n) y
        have hRy_F : Ry ∈ F := ⟨y, hy_rem, rfl⟩
        have hRy_fs : Ry ∈ hFfin.toFinset := hFfin.mem_toFinset.mpr hRy_F
        have hy_in_Ry : y ∈ Ry := mem_connectedComponentIn hy_rem
        rw [Finset.sum_eq_single Ry]
        · simp [hy_in_Ry]
        · intro R hR_fs hR_ne
          have hR_F : R ∈ F := hFfin.mem_toFinset.mp hR_fs
          have hy_not : y ∉ R := by
            intro hyR
            apply hR_ne
            obtain ⟨σ1, h1, _⟩ := hR_chamber R hR_F
            obtain ⟨σ2, h2, _⟩ := hR_chamber Ry hRy_F
            rw [h1] at hyR ⊢
            rw [h2] at hy_in_Ry ⊢
            exact chamber_eq_of_mem_both hyR hy_in_Ry
          simp [hy_not]
        · intro hnot; exact absurd hRy_fs hnot
      · simp only [hyI, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro R hR_fs
        have hR_F : R ∈ F := hFfin.mem_toFinset.mp hR_fs
        have hy_not : y ∉ R := by
          intro hyR
          obtain ⟨σ, rfl, _⟩ := hR_chamber R hR_F
          exact hyI hyR.1
        simp [hy_not]
    -- Rewrite the finsum into the two indicators for x_plus and x_minus
    have hsum_eq : (∑ᶠ R ∈ F, if x ∈ P R \ M R then (1 : ℝ) else 0) =
        (if x_plus ∈ interior (convexHull ℝ (Set.range (vertex n))) then (1 : ℝ) else 0) +
        (if x_minus ∈ interior (convexHull ℝ (Set.range (vertex n))) then (1 : ℝ) else 0) := by
      erw [finsum_mem_eq_finite_toFinset_sum _ hFfin]
      have hsplit : (∑ R ∈ hFfin.toFinset, if x ∈ P R \ M R then (1 : ℝ) else 0) =
          (∑ R ∈ hFfin.toFinset, ((if x_plus ∈ R then (1 : ℝ) else 0) +
            (if x_minus ∈ R then (1 : ℝ) else 0))) := by
        apply Finset.sum_congr rfl
        intro R hR_fs
        have hR_F : R ∈ F := hFfin.mem_toFinset.mp hR_fs
        have hiff := h_iff R hR_F
        have hdj := h_disj R hR_F
        by_cases hp : x_plus ∈ R
        · have hm : x_minus ∉ R := fun h => hdj ⟨hp, h⟩
          have hx_in : x ∈ P R \ M R := hiff.mpr (Or.inl hp)
          simp [hx_in, hp, hm]
        · by_cases hm : x_minus ∈ R
          · have hx_in : x ∈ P R \ M R := hiff.mpr (Or.inr hm)
            simp [hx_in, hp, hm]
          · have hx_out : x ∉ P R \ M R := fun h => by
              rcases hiff.mp h with h1 | h2; exact hp h1; exact hm h2
            simp [hx_out, hp, hm]
      rw [hsplit, Finset.sum_add_distrib, h_count x_plus hxp_ne, h_count x_minus hxm_ne]
    suffices h : ((if x_plus ∈ interior (convexHull ℝ (Set.range (vertex n))) then (1 : ℝ) else 0) +
        (if x_minus ∈ interior (convexHull ℝ (Set.range (vertex n))) then (1 : ℝ) else 0)) +
        (if x ∈ Set.range (vertex n) then (1 : ℝ) else 0) +
        (if x ∈ E then (1 : ℝ) else 0) = 2 by
      rw [← h]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (by refine Eq.trans ?_ hsum_eq
              apply finsum_congr; intro R; apply finsum_congr; intro _
              split_ifs <;> rfl)
          (by split_ifs <;> rfl))
        (by split_ifs <;> rfl)
    -- Final 3-way case split using Step 1: x ∈ interior Poly ∨ x ∈ Set.range (vertex n)
    rcases extremePoint_mem_interior_or_vertex hn3 hne₀ hxR₀ with hxI | hxVtx
    · -- Case 1: x ∈ interior Poly
      have hx_not_v : x ∉ Set.range (vertex n) := by
        rintro ⟨k, rfl⟩
        have hlt := normSq_lt_one_of_mem_interior hxI
        rw [normSq_vertex] at hlt; linarith
      have hx_not_E : x ∉ E := fun h => hx_not_v (hE_sub h)
      have hxp_I : x_plus ∈ interior (convexHull ℝ (Set.range (vertex n))) := by
        rw [mem_interior_convexHull_iff hn3]
        intro i
        have hii' : i ≠ nextFin hn0 i := by
          intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv
          by_cases hl : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hl] at hv; omega
          · have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hv; omega
        exact (hsign_pres i (nextFin hn0 i) ε hii' (le_of_eq (abs_of_pos hε))).1
          ((mem_interior_convexHull_iff hn3 x).mp hxI i)
      have hxm_I : x_minus ∈ interior (convexHull ℝ (Set.range (vertex n))) := by
        rw [mem_interior_convexHull_iff hn3]
        intro i
        have hii' : i ≠ nextFin hn0 i := by
          intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv
          by_cases hl : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hl] at hv; omega
          · have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hv; omega
        exact (hsign_pres i (nextFin hn0 i) (-ε) hii'
          (le_of_eq (by rw [abs_neg, abs_of_pos hε]))).1
          ((mem_interior_convexHull_iff hn3 x).mp hxI i)
      simp [hxp_I, hxm_I, hx_not_v, hx_not_E]
      norm_num
    · -- x ∈ Set.range (vertex n)
      by_cases hxE : x ∈ E
      · -- Case 3: x ∈ E
        have hnot_int_of_L : ∀ y : ℝ × ℝ, L y = L x →
            y ∉ interior (convexHull ℝ (Set.range (vertex n))) := by
          intro y hLy hyI
          have hstrict := not_min_max_of_mem_open isOpen_interior interior_subset
            hyI hLy hPoly_bounds
          rcases hxE with rfl | rfl
          · exact lt_irrefl _ hstrict.1
          · exact lt_irrefl _ hstrict.2
        have hxp_not : x_plus ∉ interior (convexHull ℝ (Set.range (vertex n))) :=
          hnot_int_of_L x_plus (hL_shift x ε)
        have hxm_not : x_minus ∉ interior (convexHull ℝ (Set.range (vertex n))) :=
          hnot_int_of_L x_minus (hL_shift x (-ε))
        simp [hxp_not, hxm_not, hxVtx, hxE]
        norm_num
      · -- Case 2: x ∈ Set.range (vertex n) \ E
        have hnot_both : ¬ (x_plus ∈ interior (convexHull ℝ (Set.range (vertex n))) ∧
            x_minus ∈ interior (convexHull ℝ (Set.range (vertex n)))) := by
          rintro ⟨hxpI, hxmI⟩
          have hx_mid : (1 / 2 : ℝ) • x_plus + (1 / 2 : ℝ) • x_minus = x := by
            ext <;> simp [x_plus, x_minus] <;> ring
          have hxI : x ∈ interior (convexHull ℝ (Set.range (vertex n))) := by
            rw [← hx_mid]
            exact (convex_convexHull ℝ _).interior hxpI hxmI
              (by norm_num) (by norm_num) (by norm_num)
          rcases hxVtx with ⟨k, rfl⟩
          have hlt := normSq_lt_one_of_mem_interior hxI
          rw [normSq_vertex] at hlt; linarith
        have hmin_lt : L e_min < L x :=
          lt_of_le_of_ne (hemin_le x hxVtx)
            (fun h => hxE (Or.inl (hL_inj_Vtx hxVtx hemin_mem h.symm)))
        have hmax_gt : L x < L e_max :=
          lt_of_le_of_ne (hemax_ge x hxVtx)
            (fun h => hxE (Or.inr (hL_inj_Vtx hxVtx hemax_mem h)))
        let lam : ℝ := (L x - L e_min) / (L e_max - L e_min)
        have hden : 0 < L e_max - L e_min := by linarith
        have hlam0 : 0 < lam := div_pos (by linarith) hden
        have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
        let w : ℝ × ℝ := (1 - lam) • e_min + lam • e_max
        have hw_poly : w ∈ convexHull ℝ (Set.range (vertex n)) :=
          (convex_convexHull ℝ _) (subset_convexHull ℝ _ hemin_mem)
            (subset_convexHull ℝ _ hemax_mem) (by linarith) (le_of_lt hlam0) (by ring)
        have hw_ne_x : w ≠ x := by
          intro hwx
          rcases hxVtx with ⟨k, rfl⟩
          rcases hemin_mem with ⟨k1, hk1⟩
          rcases hemax_mem with ⟨k2, hk2⟩
          have he_ne : e_min ≠ e_max := fun h => by rw [h] at he_lt; exact lt_irrefl _ he_lt
          have hdiff_pos : 0 < normSq (e_min - e_max) := by
            by_contra h0
            have h1 : (e_min - e_max).1 = 0 := by
              unfold normSq at h0; nlinarith [sq_nonneg (e_min - e_max).1, sq_nonneg (e_min - e_max).2]
            have h2 : (e_min - e_max).2 = 0 := by
              unfold normSq at h0; nlinarith [sq_nonneg (e_min - e_max).1, sq_nonneg (e_min - e_max).2]
            exact he_ne (sub_eq_zero.mp (Prod.ext h1 h2))
          have hns := normSq_convex_combo e_min e_max lam
          rw [show (1 - lam) • e_min + lam • e_max = w from rfl, hwx, normSq_vertex,
            ← hk1, ← hk2, normSq_vertex, normSq_vertex, hk1, hk2] at hns
          have hprod : 0 < lam * (1 - lam) * normSq (e_min - e_max) :=
            mul_pos (mul_pos hlam0 (by linarith)) hdiff_pos
          linarith
        have hLw : L w = L x := by
          have : L w = (1 - lam) * L e_min + lam * L e_max := by
            simp only [L, w, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [this]; dsimp only [lam]; field_simp [ne_of_gt hden]; ring
        let s : ℝ := w.1 - x.1
        have hw_shift : w = x + s • d := by
          apply Prod.ext
          · simp [s, d]
          · simp only [s, d, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            dsimp only [L] at hLw; linarith
        have hs_ne : s ≠ 0 := by
          intro hs0; apply hw_ne_x; rw [hw_shift, hs0, zero_smul, add_zero]
        have hx_poly : x ∈ convexHull ℝ (Set.range (vertex n)) := subset_convexHull ℝ _ hxVtx
        have hdir_int : ∀ (t : ℝ), |t| = ε → 0 < t * s →
            x + t • d ∈ interior (convexHull ℝ (Set.range (vertex n))) := by
          intro t ht_abs hts
          rw [mem_interior_convexHull_iff hn3]
          intro i
          have hii' : i ≠ nextFin hn0 i := by
            intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv
            by_cases hl : i.val + 1 < n
            · rw [Nat.mod_eq_of_lt hl] at hv; omega
            · have : i.val + 1 = n := by omega
              rw [this, Nat.mod_self] at hv; omega
          have hx_ge := (mem_convexHull_iff_edges hn3 x).mp hx_poly i
          by_cases hz : lineFn n i (nextFin hn0 i) x = 0
          · have hw_ge := (mem_convexHull_iff_edges hn3 w).mp hw_poly i
            rw [hw_shift, hline_shift, hz, zero_add] at hw_ge
            rw [hline_shift, hz, zero_add]
            have hcd_ne := hcross_d i (nextFin hn0 i) hii'
            have hgt : 0 < s * cross (vertex n (nextFin hn0 i) - vertex n i) d :=
              lt_of_le_of_ne hw_ge (Ne.symm (mul_ne_zero hs_ne hcd_ne))
            have ht_ne : t ≠ 0 := by intro h; rw [h, zero_mul] at hts; linarith
            have : (t * s) * (t * cross (vertex n (nextFin hn0 i) - vertex n i) d) =
                t ^ 2 * (s * cross (vertex n (nextFin hn0 i) - vertex n i) d) := by ring
            have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
            nlinarith
          · exact (hsign_pres i (nextFin hn0 i) t hii' (le_of_eq ht_abs)).1
              (lt_of_le_of_ne hx_ge (Ne.symm hz))
        have hor : x_plus ∈ interior (convexHull ℝ (Set.range (vertex n))) ∨
            x_minus ∈ interior (convexHull ℝ (Set.range (vertex n))) := by
          rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
          · exact Or.inr (hdir_int (-ε) (by rw [abs_neg, abs_of_pos hε]) (by nlinarith))
          · exact Or.inl (hdir_int ε (abs_of_pos hε) (by nlinarith))
        rcases hor with hxpI | hxmI
        · have hxm_not : x_minus ∉ interior (convexHull ℝ (Set.range (vertex n))) :=
            fun h => hnot_both ⟨hxpI, h⟩
          simp [hxpI, hxm_not, hxVtx, hxE]; norm_num
        · have hxp_not : x_plus ∉ interior (convexHull ℝ (Set.range (vertex n))) :=
            fun h => hnot_both ⟨h, hxmI⟩
          simp [hxp_not, hxmI, hxVtx, hxE]; norm_num

end OMA.Proof_oeis_a067151_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a067151_R1_H1_R1.H2 :=
  OMA.Proof_oeis_a067151_R1_H1_R1_H2.main
