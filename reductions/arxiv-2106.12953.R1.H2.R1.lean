import OMAReductions.R_arxiv_2106_12953_R1

-- Credit: @kumagi
/-!
# Specialization at cubic roots

This treats the ten literal primed sums in Corollaries 1–3 of
https://arxiv.org/abs/2106.12953v1 (Conjecture 1), not the revised
inverse series in v2. At order 3 times a power of a prime p > 3,
specialize at a primitive cube root in characteristic p. Only the
first two or three terms survive. We can choose between two roots
to avoid both potentially vanishing linear factors.
-/

namespace OMA.R_arxiv_2106_12953_R1_H2_R1
open Polynomial

def H1 : Prop := ∀ (n : ℕ) (q : ℂ), Odd n → IsPrimitiveRoot q n → 1 < n →
  (¬ ∃ p a : ℕ, p.Prime ∧ n = p^(a+1)) →
  (¬ ∃ p a : ℕ, p.Prime ∧ 3 < p ∧ n = p^a * 3) →
  let Poch := fun (c b : ℂ) (k : ℕ) => ∏ j ∈ Finset.range k, (1 - c*b^j)
  let short := Finset.range ((n + 1) / 2)
  ∀ z ∈ [
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k),
      ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k + 1),
      ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 4)) (q ^ 4) k,
      ∑ k ∈ short, (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 4) k
    ], z ≠ 0

def H2 : Prop := ∀ (n : ℕ) (q : ℂ), Odd n → IsPrimitiveRoot q n → 1 < n →
  (¬ ∃ p a : ℕ, p.Prime ∧ n = p^(a+1)) →
  (¬ ∃ p a : ℕ, p.Prime ∧ 3 < p ∧ n = p^a * 3) →
  let Poch := fun (c b : ℂ) (k : ℕ) => ∏ j ∈ Finset.range k, (1 - c*b^j)
  let long := Finset.range n
  ∀ z ∈ [
      ∑ k ∈ long, (-1 : ℂ) ^ k * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ long, (-1 : ℂ) ^ k * q ^ (k + 1) * Poch q q k / Poch (-q) (q ^ 2) (k + 1)
    ], z ≠ 0

theorem select_root (F : Type) [Field F] [IsAlgClosed F] [NeZero ((3 : ℕ) : F)] :
    ∃ x : F, IsPrimitiveRoot x 3 ∧ x + 6 ≠ 0 ∧ 3*x+1 ≠ 0 := by
  obtain ⟨r, hr⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F 3
  have hr' := hr.pow_of_coprime 2 (by decide)
  have neq : r ≠ r^2 := by
    intro e
    have := hr.pow_inj (i := 1) (j := 2) (by decide) (by decide) (by simpa using e)
    omega
  have h3 : (3:F) ≠ 0 := by simpa using (NeZero.ne ((3:ℕ) : F))
  have mix (x y : F) (mul : x*y=1) (a : x+6=0) (b : 3*y+1=0) : False := by
    apply one_ne_zero (α := F)
    linear_combination mul - y * a + 2 * b
  by_cases a : r + 6 = 0
  · refine ⟨_, hr', fun c => neq ?_, mix r (r^2) (by rw [← pow_succ']; exact hr.pow_eq_one) a⟩
    linear_combination a - c
  by_cases b : 3*r+1 = 0
  · refine ⟨_, hr', fun c => mix (r^2) r (by rw [← pow_succ]; exact hr.pow_eq_one) c b,
      fun c => neq ?_⟩
    apply mul_left_cancel₀ h3
    linear_combination b - c
  exact ⟨_,hr,a,b⟩

theorem plus_ne {F : Type} [Field F] {x : F} (hc : x^3=1) (two : (2:F) ≠ 0) (i : ℕ) :
    1 + x^i ≠ 0 := by
  intro h
  have eq : x^i = -1 := by linear_combination h
  have e : (x^i)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
  rw [eq] at e
  apply two
  linear_combination -e

set_option maxHeartbeats 1000000 in
theorem residues {F : Type} [Field F] {x : F} (hx : IsPrimitiveRoot x 3)
    (two : (2:F) ≠ 0) (six : x+6 ≠ 0) (three : 3*x+1 ≠ 0) :
    let Poch := fun (c b : F) (k : ℕ) => ∏ j ∈ Finset.range k, (1 - c*b^j)
    (∑ k ∈ Finset.range 2, x ^ k * Poch x (x ^ 2) k / Poch (-x) x (2*k)) ≠ 0 ∧
    (∑ k ∈ Finset.range 2, x ^ (-((k - 1).choose 2 : ℤ)) * Poch x (x ^ 2) k / Poch (-x) x k) ≠ 0 ∧
    (∑ k ∈ Finset.range 3, (-1 : F) ^ k * Poch x x k / Poch (-x) (x ^ 2) (k + 1)) ≠ 0 ∧
    (∑ k ∈ Finset.range 2, x ^ k * Poch x (x ^ 2) k / Poch (-x) x (2*k + 1)) ≠ 0 ∧
    (∑ k ∈ Finset.range 2, x ^ (-(k.choose 2 : ℤ)) * Poch x (x ^ 2) k / Poch (-x) x k) ≠ 0 ∧
    (∑ k ∈ Finset.range 3, (-1 : F) ^ k * x ^ (k + 1) * Poch x x k / Poch (-x) (x ^ 2) (k + 1)) ≠ 0 ∧
    (∑ k ∈ Finset.range 2, (-1 : F) ^ k * (-x) ^ (k * (k + 1)) * Poch x (x ^ 2) k /
      Poch (-(x ^ 2)) (x ^ 2) k) ≠ 0 ∧
    (∑ k ∈ Finset.range 2, (-1 : F) ^ k * (-x) ^ (k * (k - 1)) * Poch x (x ^ 2) k /
      Poch (-(x ^ 2)) (x ^ 2) k) ≠ 0 ∧
    (∑ k ∈ Finset.range 2, (-1 : F) ^ k * (-x) ^ (2*k*(k + 1)) * Poch x (x ^ 2) k /
      Poch (-(x ^ 4)) (x ^ 4) k) ≠ 0 ∧
    (∑ k ∈ Finset.range 2, (-1 : F) ^ (k + 1) * (-x) ^ (2*k*(k + 1) + 1) * Poch x (x ^ 2) k /
      Poch (-(x ^ 2)) (x ^ 4) k) ≠ 0 := by
  have e := hx.geom_sum_eq_zero (by decide)
  simp [Finset.sum_range_succ] at e
  have t := hx.pow_eq_one
  have u := hx.ne_zero (by decide)
  have a : 1+x ≠ 0 := by simpa using plus_ne t two 1
  have b := plus_ne t two 2
  have g := plus_ne t two 3
  have j := plus_ne t two 5
  have c := plus_ne t two 4
  have d : 1+x*x^2 ≠ 0 := by rw [← pow_succ', t, one_add_one_eq_two]; exact two
  have f : 1+x*(x^2)^2 ≠ 0 := by rw [← pow_mul, ← pow_succ']; exact plus_ne t two _
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ne_of_eq_of_ne (b := (2*(1+x) : F)) ?_ (mul_ne_zero two a)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := (-2*x : F)) ?_ (mul_ne_zero (neg_ne_zero.mpr two) u)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := (2 : F)) ?_ (two)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := (1/2 : F)) ?_ (div_ne_zero one_ne_zero two)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := (-2*x : F)) ?_ (mul_ne_zero (neg_ne_zero.mpr two) u)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := ((x+6)/2 : F)) ?_ (div_ne_zero six two)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := (2*(1+x) : F)) ?_ (mul_ne_zero two a)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := (-(1+x) : F)) ?_ (neg_ne_zero.mpr a)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := (-(1+x) : F)) ?_ (neg_ne_zero.mpr a)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind
  · refine ne_of_eq_of_ne (b := (3*x+1 : F)) ?_ (three)
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose, sub_neg_eq_add]
    field_simp
    grind

-- Specialization calculus adapted from @Air-crypto's prime-power proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2106.12953.R1.lean
set_option maxHeartbeats 1400000 in
theorem cubic {p a : ℕ} [Fact p.Prime] (hp : 3 < p)
    (F : Type) [Field F] [CharP F p] [IsAlgClosed F]
    {q : ℂ} (hq : IsPrimitiveRoot q (p^a * 3)) :
  let n := p^a * 3
  let Poch := fun (c b : ℂ) (k : ℕ) => ∏ j ∈ Finset.range k, (1 - c*b^j)
  let short := Finset.range ((n + 1) / 2)
  let long := Finset.range n
  ∀ z ∈ [
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k),
      ∑ k ∈ short, q ^ (-((k - 1).choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-1 : ℂ) ^ k * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, q ^ k * Poch q (q ^ 2) k / Poch (-q) q (2*k + 1),
      ∑ k ∈ short, q ^ (-(k.choose 2 : ℤ)) * Poch q (q ^ 2) k / Poch (-q) q k,
      ∑ k ∈ long, (-1 : ℂ) ^ k * q ^ (k + 1) * Poch q q k / Poch (-q) (q ^ 2) (k + 1),
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 2) k,
      ∑ k ∈ short, (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1)) * Poch q (q ^ 2) k /
      Poch (-(q ^ 4)) (q ^ 4) k,
      ∑ k ∈ short, (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1) * Poch q (q ^ 2) k /
      Poch (-(q ^ 2)) (q ^ 4) k
    ], z ≠ 0 := by
  let n := p^a * 3
  have hnpos : 0 < p^a * 3 := by positivity
  have big : 3 ≤ n := by unfold n; omega
  have small (m : ℕ) (h : 0 < m) (u : m ≤ 3) : (m : F) ≠ 0 := by
    intro e
    have := Nat.le_of_dvd h ((CharP.cast_eq_zero_iff F p m).mp e)
    omega
  let _ : NeZero ((3:ℕ) : F) := ⟨small 3 (by decide) le_rfl⟩
  have two : (2:F) ≠ 0 := by simpa using small 2 (by decide) (by decide)
  obtain ⟨x,hx,six,three⟩ := select_root F
  let Good (z : ℂ) (r : F) : Prop :=
    ∃ P Q : ℤ[X],
      (eval₂RingHom (Int.castRingHom F) x) Q ≠ 0 ∧
      (aeval q) P = z * (aeval q) Q ∧
      (eval₂RingHom (Int.castRingHom F) x) P =
        r * (eval₂RingHom (Int.castRingHom F) x) Q


  have residue_zero (hq : IsPrimitiveRoot q (p^a * 3)) {P : ℤ[X]} (hz : aeval q P = 0) :
      eval₂RingHom (Int.castRingHom F) x P = 0 := by
    have hM : cyclotomic (p^a * 3) ℤ = minpoly ℤ q :=
      cyclotomic_eq_minpoly hq hnpos
    have hi : IsIntegral ℤ q := ⟨cyclotomic _ _, cyclotomic.monic _ _, by rw [hM]; exact minpoly.aeval ℤ q⟩
    have hd := minpoly.isIntegrallyClosed_dvd hi hz
    rw [←hM] at hd
    obtain ⟨Q,rfl⟩ := hd
    rw [map_mul]
    have he : (eval₂RingHom (Int.castRingHom F) x) (cyclotomic (p^a * 3) ℤ) = 0 := by
      change eval₂ (Int.castRingHom F) x (cyclotomic (p^a * 3) ℤ) = 0
      rw [← eval_map, map_cyclotomic_int, ← IsRoot.def]
      exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p := p) (k := a)).mpr hx
    rw [he,zero_mul]

  have good_ne (hq : IsPrimitiveRoot q (p^a * 3)) {z : ℂ} {r : F}
      (h : Good z r) (hr : r ≠ 0) : z ≠ 0 := by
    obtain ⟨P,Q,hQ,hz,hr'⟩ := h
    intro h0
    rw [h0,zero_mul] at hz
    exact mul_ne_zero hr hQ (hr' ▸ residue_zero hq hz)

  have good_C (z : ℤ) : Good z z := by
    refine ⟨C z, 1, ?_, ?_, ?_⟩ <;> simp [eval₂RingHom]

  have good_q : Good q x := by
    exact ⟨X,1,by simp,by simp,by simp⟩

  have good_add {z w : ℂ} {r s : F}
      (hz : Good z r) (hw : Good w s) : Good (z+w) (r+s) := by
    obtain ⟨P,Q,hQ,hz,hr⟩ := hz
    obtain ⟨R,S,hS,hw,hs⟩ := hw
    refine ⟨P*S+R*Q,Q*S,?_ ,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero hQ hS
    · simp only [map_add,map_mul,hz,hw]; ring
    · simp only [map_add,map_mul,hr,hs]; ring

  have good_mul {z w : ℂ} {r s : F}
      (hz : Good z r) (hw : Good w s) : Good (z*w) (r*s) := by
    obtain ⟨P,Q,hQ,hz,hr⟩ := hz
    obtain ⟨R,S,hS,hw,hs⟩ := hw
    refine ⟨P*R,Q*S,?_ ,?_,?_⟩
    · rw [map_mul]; exact mul_ne_zero hQ hS
    · simp only [map_mul,hz,hw]; ring
    · simp only [map_mul,hr,hs]; ring

  have good_zero : Good 0 0 := by simpa using good_C 0
  have good_one : Good 1 1 := by simpa using good_C 1
  have good_negOne : Good (-1) (-1) := by simpa using good_C (-1)

  have good_neg {z : ℂ} {r : F} (hz : Good z r) :
      Good (-z) (-r) := by simpa only [neg_mul, one_mul] using good_mul good_negOne hz

  have good_sub {z w : ℂ} {r s : F}
      (hz : Good z r) (hw : Good w s) : Good (z-w) (r-s) := by
    simpa [sub_eq_add_neg] using good_add hz (good_neg hw)

  have good_pow {z : ℂ} {r : F} (hz : Good z r) (n : ℕ) :
      Good (z^n) (r^n) := by
    induction n with
    | zero => simpa using good_one
    | succ n ih => simpa only [pow_succ] using good_mul ih hz

  have good_inv (hq : IsPrimitiveRoot q (p^a * 3)) {z : ℂ} {r : F}
      (hz : Good z r) (hr : r ≠ 0) : Good z⁻¹ r⁻¹ := by
    have hzz := good_ne hq hz hr
    obtain ⟨P,Q,hQ,hz,hr'⟩ := hz
    refine ⟨Q,P,by rw [hr']; exact mul_ne_zero hr hQ, ?_, ?_⟩
    · rw [hz, inv_mul_cancel_left₀ hzz]
    · rw [hr', inv_mul_cancel_left₀ hr]

  have good_div (hq : IsPrimitiveRoot q (p^a * 3)) {z w : ℂ} {r s : F}
      (hz : Good z r) (hw : Good w s) (hs : s≠0) :
      Good (z/w) (r/s) := by
    simpa only [div_eq_mul_inv] using good_mul hz (good_inv hq hw hs)

  have good_zpow (hq : IsPrimitiveRoot q (p^a * 3)) {z : ℂ} {r : F}
      (hz : Good z r) (hr : r≠0) (n : ℤ) : Good (z^n) (r^n) := by
    cases n with
    | ofNat n => simpa using good_pow hz n
    | negSucc n => simpa [zpow_negSucc] using good_inv hq (good_pow hz (n+1)) (pow_ne_zero _ hr)

  have good_sum {ι : Type} (s : Finset ι) {f : ι → ℂ} {g : ι → F}
      (h : ∀ i ∈ s, Good (f i) (g i)) : Good (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using good_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact good_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

  have good_prod {ι : Type} (s : Finset ι) {f : ι → ℂ} {g : ι → F}
      (h : ∀ i ∈ s, Good (f i) (g i)) : Good (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using good_one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact good_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))




  let Poch {R : Type} [CommRing R] (c b : R) (k : ℕ) : R :=
    ∏ j ∈ Finset.range k, (1 - c*b^j)

  have good_poch {c b : ℂ} {s t : F} (hc : Good c s) (hb : Good b t) (k : ℕ) :
      Good (Poch c b k) (Poch s t k) := by
    apply good_prod
    intro j _
    exact good_sub good_one (good_mul hc (good_pow hb j))


  have safe (i j k : ℕ) : Poch (-(x^i)) (x^j) k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_add]
    exact plus_ne hx.pow_eq_one two _
  have short_stop (k : ℕ) (h : 2 ≤ k) : Poch x (x^2) k = 0 := by
    apply Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr h)
    rw [pow_one, ← pow_succ', hx.pow_eq_one, sub_self]
  have long_stop (k : ℕ) (h : 3 ≤ k) : Poch x x k = 0 := by
    apply Finset.prod_eq_zero (i := 2) (Finset.mem_range.mpr h)
    rw [← pow_succ', hx.pow_eq_one, sub_self]
  have nonzero_sum (hq : IsPrimitiveRoot q (p^a * 3)) {n m : ℕ} (hn : m ≤ n)
      {b : ℂ} {t : F} (hb : Good b t)
      {u d : ℕ → ℂ} {v e : ℕ → F}
      (hu : ∀ k, Good (u k) (v k)) (hd : ∀ k, Good (d k) (e k))
      (he : ∀ k, e k ≠ 0)
      (stop : ∀ k, m ≤ k → Poch x t k = 0)
      (hv : (∑ k ∈ Finset.range m, v k * Poch x t k / e k) ≠ 0) :
      (∑ k ∈ Finset.range n, u k * Poch q b k / d k) ≠ 0 := by
    have hg : Good (∑ k ∈ Finset.range n, u k * Poch q b k / d k)
        (∑ k ∈ Finset.range n, v k * Poch x t k / e k) := by
      apply good_sum
      intro k _
      exact good_div hq (good_mul (hu k) (good_poch (good_q) hb k)) (hd k) (he k)
    apply good_ne hq hg
    rw [← Finset.sum_subset (Finset.range_mono hn) (fun k _ hk => by
      rw [stop k (by simpa using hk), mul_zero, zero_div])]
    exact hv
  have xn := hx.ne_zero (by decide)
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := residues hx two six three
  have sml : 2 ≤ (n+1)/2 := by omega
  dsimp only
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact nonzero_sum hq sml (good_pow good_q 2)
      (u := fun k => q ^ k) (v := fun k => x ^ k)
      (d := fun k => Poch (-q) q (2*k)) (e := fun k => Poch (-x) x (2*k))
      (fun k => good_pow good_q k)
      (fun k => good_poch (good_neg good_q) good_q _)
      (fun k => by simpa only [pow_one] using safe 1 1 (2*k)) short_stop v1
  · exact nonzero_sum hq sml (good_pow good_q 2)
      (u := fun k => q ^ (-((k - 1).choose 2 : ℤ))) (v := fun k => x ^ (-((k - 1).choose 2 : ℤ)))
      (d := fun k => Poch (-q) q k) (e := fun k => Poch (-x) x k)
      (fun k => good_zpow hq good_q xn _)
      (fun k => good_poch (good_neg good_q) good_q _)
      (fun k => by simpa only [pow_one] using safe 1 1 k) short_stop v2
  · exact nonzero_sum hq big good_q
      (u := fun k => (-1 : ℂ) ^ k) (v := fun k => (-1 : F) ^ k)
      (d := fun k => Poch (-q) (q ^ 2) (k + 1)) (e := fun k => Poch (-x) (x ^ 2) (k + 1))
      (fun k => good_pow good_negOne k)
      (fun k => good_poch (good_neg good_q) (good_pow good_q 2) _)
      (fun k => by simpa only [pow_one] using safe 1 2 (k + 1)) long_stop v3
  · exact nonzero_sum hq sml (good_pow good_q 2)
      (u := fun k => q ^ k) (v := fun k => x ^ k)
      (d := fun k => Poch (-q) q (2*k + 1)) (e := fun k => Poch (-x) x (2*k + 1))
      (fun k => good_pow good_q k)
      (fun k => good_poch (good_neg good_q) good_q _)
      (fun k => by simpa only [pow_one] using safe 1 1 (2*k + 1)) short_stop v4
  · exact nonzero_sum hq sml (good_pow good_q 2)
      (u := fun k => q ^ (-(k.choose 2 : ℤ))) (v := fun k => x ^ (-(k.choose 2 : ℤ)))
      (d := fun k => Poch (-q) q k) (e := fun k => Poch (-x) x k)
      (fun k => good_zpow hq good_q xn _)
      (fun k => good_poch (good_neg good_q) good_q _)
      (fun k => by simpa only [pow_one] using safe 1 1 k) short_stop v5
  · exact nonzero_sum hq big good_q
      (u := fun k => (-1 : ℂ) ^ k * q ^ (k + 1)) (v := fun k => (-1 : F) ^ k * x ^ (k + 1))
      (d := fun k => Poch (-q) (q ^ 2) (k + 1)) (e := fun k => Poch (-x) (x ^ 2) (k + 1))
      (fun k => good_mul (good_pow good_negOne k) (good_pow good_q (k+1)))
      (fun k => good_poch (good_neg good_q) (good_pow good_q 2) _)
      (fun k => by simpa only [pow_one] using safe 1 2 (k + 1)) long_stop v6
  · exact nonzero_sum hq sml (good_pow good_q 2)
      (u := fun k => (-1 : ℂ) ^ k * (-q) ^ (k * (k + 1))) (v := fun k => (-1 : F) ^ k * (-x) ^ (k * (k + 1)))
      (d := fun k => Poch (-(q ^ 2)) (q ^ 2) k) (e := fun k => Poch (-(x ^ 2)) (x ^ 2) k)
      (fun k => good_mul (good_pow good_negOne _) (good_pow (good_neg good_q) _))
      (fun k => good_poch (good_neg (good_pow good_q 2)) (good_pow good_q 2) _)
      (fun k => by simpa only [pow_one] using safe 2 2 k) short_stop v7
  · exact nonzero_sum hq sml (good_pow good_q 2)
      (u := fun k => (-1 : ℂ) ^ k * (-q) ^ (k * (k - 1))) (v := fun k => (-1 : F) ^ k * (-x) ^ (k * (k - 1)))
      (d := fun k => Poch (-(q ^ 2)) (q ^ 2) k) (e := fun k => Poch (-(x ^ 2)) (x ^ 2) k)
      (fun k => good_mul (good_pow good_negOne _) (good_pow (good_neg good_q) _))
      (fun k => good_poch (good_neg (good_pow good_q 2)) (good_pow good_q 2) _)
      (fun k => by simpa only [pow_one] using safe 2 2 k) short_stop v8
  · exact nonzero_sum hq sml (good_pow good_q 2)
      (u := fun k => (-1 : ℂ) ^ k * (-q) ^ (2*k*(k + 1))) (v := fun k => (-1 : F) ^ k * (-x) ^ (2*k*(k + 1)))
      (d := fun k => Poch (-(q ^ 4)) (q ^ 4) k) (e := fun k => Poch (-(x ^ 4)) (x ^ 4) k)
      (fun k => good_mul (good_pow good_negOne _) (good_pow (good_neg good_q) _))
      (fun k => good_poch (good_neg (good_pow good_q 4)) (good_pow good_q 4) _)
      (fun k => by simpa only [pow_one] using safe 4 4 k) short_stop v9
  · exact nonzero_sum hq sml (good_pow good_q 2)
      (u := fun k => (-1 : ℂ) ^ (k + 1) * (-q) ^ (2*k*(k + 1) + 1)) (v := fun k => (-1 : F) ^ (k + 1) * (-x) ^ (2*k*(k + 1) + 1))
      (d := fun k => Poch (-(q ^ 2)) (q ^ 4) k) (e := fun k => Poch (-(x ^ 2)) (x ^ 4) k)
      (fun k => good_mul (good_pow good_negOne _) (good_pow (good_neg good_q) _))
      (fun k => good_poch (good_neg (good_pow good_q 2)) (good_pow good_q 4) _)
      (fun k => by simpa only [pow_one] using safe 2 4 k) short_stop v10

theorem main : H1 → H2 → OMA.R_arxiv_2106_12953_R1.H2 := by
  intro short long n q hn hq hn' hnp
  by_cases h : ∃ p a : ℕ, p.Prime ∧ 3 < p ∧ n = p^a * 3
  · obtain ⟨p,a,prime,hp,rfl⟩ := h
    let _ : Fact p.Prime := ⟨prime⟩
    exact cubic hp (AlgebraicClosure (ZMod p)) hq
  dsimp only
  intro z hz
  have s := short n q hn hq hn' hnp h z
  have l := long n q hn hq hn' hnp h z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz s l
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact s (Or.inl hz)
  · exact s (Or.inr (Or.inl hz))
  · exact l (Or.inl hz)
  · exact s (Or.inr (Or.inr (Or.inl hz)))
  · exact s (Or.inr (Or.inr (Or.inr (Or.inl hz))))
  · exact l (Or.inr (hz))
  · exact s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))
  · exact s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))))
  · exact s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz)))))))
  · exact s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hz))))))))


end OMA.R_arxiv_2106_12953_R1_H2_R1
