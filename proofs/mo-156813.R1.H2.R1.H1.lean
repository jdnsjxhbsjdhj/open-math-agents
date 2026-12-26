import OMAReductions.R_mo_156813_R1_H2_R1

/-!
# Dilation balance from a triple count
Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Source: https://mathoverflow.net/questions/156813

Write P(x) for the number of pairs in A with 2a + 3b ≤ x. Count triples
with n < 4a + 6b + 9c ≤ n + h by fixing a, then by fixing c. Each slice
is a difference of values of P. This compares the counts on the scales
4 and 9. The endpoint error is controlled by pairing elements from the
same short interval, as suggested in the reduction by @TheBeems.

The finite estimate bounds the imbalance by 115 u √n when h ≤ u²n and
the uniform error in the scaled counts is at most u C h. For fixed u in
(0,1], the hypotheses hold eventually with h = ⌊u²n⌋.
-/

/-! ## Counting the same triples in two orders -/

namespace DilationBalance
open Finset

def cut (S : Finset ℕ) (d n : ℕ) := S.filter (fun i => d*i ≤ n)
def count (S : Finset ℕ) (d n : ℕ) : ℝ := (cut S d n).card

def pair (S : Finset ℕ) (d m : ℕ) :=
  (S ×ˢ S).filter (fun p => d*(2*p.1+3*p.2) ≤ m)

def pairs (S : Finset ℕ) (d m : ℕ) : ℝ := (pair S d m).card

def triples (S : Finset ℕ) (d q m : ℕ) : ℝ :=
  ∑ a ∈ S, pairs S q (m-d*a)

def Uniform (S : Finset ℕ) (n : ℕ) (C E : ℝ) :=
  ∀ q : ℕ, 0 < q → q ≤ 9 → ∀ m ≤ 10*n, |(q:ℝ)*pairs S q m - C*(m:ℝ)| ≤ E

variable {S : Finset ℕ} {n h d q : ℕ}

lemma triple_eq (hS : ∀ i ∈ S, 0 < i) (m : ℕ) :
    triples S 4 3 m = triples S 9 2 m := by
  have he (d q : ℕ) (hq : 0 < q) :
      triples S d q m = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
        if d*a + q*(2*b+3*c) ≤ m then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro a _
    rw [pairs, pair, ← sum_boole, sum_product]
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro c _
    have ht : 0 < q*(2*b+3*c) := Nat.mul_pos hq (by have := hS _ hb; omega)
    congr 1
    exact propext (by dsimp; omega)
  rw [he 4 3 (by decide), he 9 2 (by decide)]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  rw [show 4*a + 3*(2*b+3*c) = 9*c + 2*(2*a+3*b) by ring]

lemma interval_square (S : Finset ℕ) (d n h : ℕ) :
    (count S d (n+h) - count S d n)^2 ≤ pairs S d (5*(n+h)) - pairs S d (5*n) := by
  let I := cut S d (n+h) \ cut S d n
  have hI : cut S d n ⊆ cut S d (n+h) := by
    intro a ha
    simp only [cut,mem_filter] at ha ⊢
    exact ⟨ha.1, by omega⟩
  have hP : pair S d (5*n) ⊆ pair S d (5*(n+h)) := by
    intro p hp
    simp only [pair,mem_filter] at hp ⊢
    exact ⟨hp.1, by omega⟩
  have hsub : I ×ˢ I ⊆ pair S d (5*(n+h)) \ pair S d (5*n) := by
    rintro ⟨a,b⟩ hp
    simp only [I,mem_product,Finset.mem_sdiff,cut,mem_filter] at hp
    simp only [Finset.mem_sdiff,pair,mem_filter,mem_product]
    rw [show d*(2*a+3*b) = 2*(d*a)+3*(d*b) by ring]
    exact ⟨⟨⟨hp.1.1.1, hp.2.1.1⟩, by omega⟩,
      fun he => hp.1.2 ⟨hp.1.1.1, by
        have : ¬ d*b ≤ n := fun h => hp.2.2 ⟨hp.2.1.1,h⟩
        omega⟩⟩
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  unfold I at hcard
  rw [card_product, Nat.cast_mul, card_sdiff_of_subset hI,
    card_sdiff_of_subset hP, Nat.cast_sub (card_le_card hI),
    Nat.cast_sub (card_le_card hP)] at hcard
  simpa only [count,pairs,sq] using hcard

end DilationBalance

/-! ## An estimate on a short interval -/

namespace DilationBalance
open Finset
variable {S : Finset ℕ} {n h d q : ℕ} {C E : ℝ}

lemma window_one (hc : 0 < C) (hu : Uniform S n C E)
    (hh : h ≤ n) (hq : 0 < q) (hq9 : q ≤ 9) (b : ℕ) :
    |((q:ℝ) * pairs S q (n+h-b) - q * pairs S q (n-b)) -
        C*h*(if b ≤ n then 1 else 0)| ≤
    C*h*((if b ≤ n+h then 1 else 0) - (if b ≤ n then 1 else 0)) + 2*E := by
  have hx := hu q hq hq9 (n+h-b) (by omega)
  have hy := hu q hq hq9 (n-b) (by omega)
  have he :
      |C*((↑(n+h-b) : ℝ) - ↑(n-b)) - C*h*(if b ≤ n then 1 else 0)| ≤
      C*h*((if b ≤ n+h then 1 else 0) - (if b ≤ n then 1 else 0)) := by
    by_cases h1 : b ≤ n
    · rw [if_pos h1, if_pos (show b ≤ n+h by omega), Nat.cast_sub h1,
        Nat.cast_sub (by omega), Nat.cast_add]
      ring_nf
      simp
    rw [if_neg h1, Nat.sub_eq_zero_of_le (by omega : n ≤ b)]
    by_cases h2 : b ≤ n+h
    · rw [if_pos h2]
      have ht : (↑(n+h-b) : ℝ) ≤ h := by exact_mod_cast (by omega : n+h-b ≤ h)
      simpa [abs_of_pos hc] using mul_le_mul_of_nonneg_left ht hc.le
    · simp [h2, Nat.sub_eq_zero_of_le (by omega : n+h ≤ b)]
  rw [abs_le] at hx hy he ⊢
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,he.1,he.2]

lemma window (hc : 0 < C) (hu : Uniform S n C E)
    (hh : h ≤ n) (hq : 0 < q) (hq9 : q ≤ 9) (d : ℕ) :
    |(q:ℝ) * (triples S d q (n+h) - triples S d q n) - C*h*count S d n| ≤
    C*h*(count S d (n+h) - count S d n) + 2*E*S.card := by
  have hsum := Finset.sum_le_sum (s := S) fun i _ => window_one hc hu hh hq hq9 (d*i)
  have hw := (Finset.abs_sum_le_sum_abs _ _).trans hsum
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_const,
    nsmul_eq_mul] at hw
  rw [mul_sub, show 2*E*(S.card:ℝ) = 2*((S.card:ℝ)*E) by ring]
  exact hw

lemma interval_bound (hc1 : C ≤ 1) (hu : Uniform S n C E)
    (hh : h ≤ n) (hd : 0 < d) (hd9 : d ≤ 9) :
    (count S d (n+h) - count S d n)^2 ≤ 5*(h:ℝ) + 2*E := by
  have h1 := (abs_le.mp (hu d hd hd9 (5*n) (by omega))).1
  have h2 := (abs_le.mp (hu d hd hd9 (5*(n+h)) (by omega))).2
  push_cast at h1 h2
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h3 := interval_square S d n h
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) d)
  have h5 := mul_le_mul_of_nonneg_right hd' (sq_nonneg (count S d (n+h) - count S d n))
  linarith only [h1, h2, h4, h5, mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (α := ℝ) h)]

end DilationBalance

/-! ## Quantitative balance for a finite set -/

namespace DilationBalance
open Finset
variable {S : Finset ℕ} {n h d q : ℕ} {C E u : ℝ}

lemma delta (hc1 : C ≤ 1) (hu : Uniform S n C E)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hh : h ≤ n) (hk : (h:ℝ) ≤ u^2 * n)
    (he : E ≤ u*C*h) (hd : 0 < d) (hd9 : d ≤ 9) :
    count S d (n+h) - count S d n ≤ 3*u*√(n:ℝ) := by
  have he' : E ≤ (h:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hc1 hu0.le
    have h2 : u*C ≤ 1 := by linarith
    exact he.trans (by simpa using mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) h))
  have hh' : (count S d (n+h) - count S d n)^2 ≤ (3*u*√(n:ℝ))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [interval_bound hc1 hu hh hd hd9, he', hk, Nat.cast_nonneg (α := ℝ) h]
  exact le_of_sq_le_sq hh' (by positivity)

lemma scaled_window (hc : 0 < C) (hc1 : C ≤ 1) (hu : Uniform S n C E)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hh : h ≤ n) (hk : (h:ℝ) ≤ u^2 * n)
    (he : E ≤ u*C*h) (hs : (S.card:ℝ) ≤ 10*√(n:ℝ))
    (hd : 0 < d) (hd9 : d ≤ 9) (hq : 0 < q) (hq9 : q ≤ 9) :
    |(q:ℝ) * (triples S d q (n+h) - triples S d q n) - C*h*count S d n| ≤
      C*h*(23*u*√(n:ℝ)) := by
  apply (window hc hu hh hq hq9 d).trans
  have ha := mul_le_mul_of_nonneg_left (delta hc1 hu hu0 hu1 hh hk he hd hd9)
    (show 0 ≤ C*h by positivity)
  have hb := mul_le_mul he hs (by positivity) (by positivity)
  linarith only [ha,hb]

theorem finite_estimate (hc : 0 < C) (hc1 : C ≤ 1) (hu : Uniform S n C E)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hh0 : 0 < h) (hh : h ≤ n)
    (hk : (h:ℝ) ≤ u^2 * n) (he : E ≤ u*C*h)
    (hs : (S.card:ℝ) ≤ 10*√(n:ℝ)) (hS : ∀ i ∈ S, 0 < i) :
    |2*count S 4 n - 3*count S 9 n| ≤ 115*u*√(n:ℝ) := by
  have h4 := abs_le.mp (scaled_window hc hc1 hu hu0 hu1 hh hk he hs
    (d := 4) (q := 3) (by decide) (by decide) (by decide) (by decide))
  have h9 := abs_le.mp (scaled_window hc hc1 hu hu0 hu1 hh hk he hs
    (d := 9) (q := 2) (by decide) (by decide) (by decide) (by decide))
  rw [triple_eq hS, triple_eq hS] at h4
  norm_num at h4 h9
  apply le_of_mul_le_mul_left _ (show 0 < C*h by positivity)
  rw [← abs_of_pos (show 0 < C*h by positivity), ← abs_mul, abs_of_pos (show 0 < C*h by positivity)]
  rw [abs_le]
  constructor <;> linarith only [h4.1,h4.2,h9.1,h9.2]

end DilationBalance

/-! ## Restriction of the input to the relevant interval -/

namespace DilationBalance
open Finset Filter Asymptotics OMA.S_mo_156813
noncomputable section
open scoped Classical

def ambient (A : Set ℕ) (n : ℕ) := (range (10*n+1)).filter (· ∈ A)

def running (A : Set ℕ) (m : ℕ) : ℝ :=
  ∑ i ∈ range (m+1), (r23 A i : ℝ)

def deviation (A : Set ℕ) (C : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range (m+1), ((r23 A i : ℝ) - C)

variable {A : Set ℕ} {n q m : ℕ}

lemma mem_ambient {a : ℕ} : a ∈ ambient A n ↔ a ≤ 10*n ∧ a ∈ A := by
  simp [ambient]

lemma count_ambient (A : Set ℕ) (n d : ℕ) (hd : 0 < d) :
    count (ambient A n) d n = ({a : ℕ | a ∈ A ∧ d*a ≤ n}.ncard : ℝ) := by
  have he : {a : ℕ | a ∈ A ∧ d*a ≤ n} = (cut (ambient A n) d n : Set ℕ) := by
    ext a
    simp only [Set.mem_ofPred_eq, coe_filter, mem_ambient, cut]
    exact ⟨fun ha => ⟨⟨by have := Nat.le_mul_of_pos_left a hd; omega, ha.1⟩,ha.2⟩,
      fun ha => ⟨ha.1.2,ha.2⟩⟩
  rw [he, Set.ncard_coe_finset]
  rfl

lemma ambient_size (hA : A ⊆ Set.Ioi 0) (n : ℕ) :
    (ambient A n).card = {a : ℕ | 1 ≤ a ∧ a ≤ 10*n ∧ a ∈ A}.ncard := by
  have he : {a : ℕ | 1 ≤ a ∧ a ≤ 10*n ∧ a ∈ A} = (ambient A n : Set ℕ) := by
    ext a
    simp only [Set.mem_ofPred_eq, mem_coe, mem_ambient]
    exact ⟨fun h => h.2, fun h => ⟨hA h.2,h⟩⟩
  rw [he, Set.ncard_coe_finset]

lemma running_eq (A : Set ℕ) (hq : 0 < q) (hm : m ≤ 10*n) :
    pairs (ambient A n) q m = running A (m/q) := by
  let w (p : ℕ × ℕ) := 2*p.1 + 3*p.2
  let P := pair (ambient A n) q m
  have hmem (p : ℕ × ℕ) :
      p ∈ P ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ w p ≤ m/q := by
    simp only [P, pair, mem_filter, mem_product, mem_ambient, Nat.le_div_iff_mul_le hq, w]
    rw [Nat.mul_comm q]
    refine ⟨fun hp => ⟨hp.1.1.2,hp.1.2.2,hp.2⟩, ?_⟩
    rintro ⟨ha,hb,hw⟩
    have h := Nat.le_mul_of_pos_right (2*p.1+3*p.2) hq
    exact ⟨⟨⟨by omega,ha⟩,⟨by omega,hb⟩⟩,hw⟩
  have hmap : Set.MapsTo w (P : Set (ℕ × ℕ)) (↑(range (m/q+1)) : Set ℕ) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le ((hmem p).mp hp).2.2)
  change (P.card : ℝ) = _
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum, running]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 2*p.1+3*p.2=i} =
      (P.filter (fun p => w p = i) : Set (ℕ × ℕ)) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, hmem]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,le_trans (le_of_eq h.2.2) hi'⟩,h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  rw [r23, he, Set.ncard_coe_finset]

lemma deviation_eq (A : Set ℕ) (C : ℝ) (m : ℕ) :
    deviation A C m = running A m - ((m:ℝ)+1)*C := by
  simp [deviation, running, sum_sub_distrib]

end
end DilationBalance

/-! ## From pointwise small error to a uniform bound -/

namespace DilationBalance
open Finset Filter Asymptotics

lemma uniform_o {f : ℕ → ℝ} (h : f =o[atTop] (fun n : ℕ => (n : ℝ))) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ 10*n, |f i| ≤ e*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (isLittleO_iff.mp h (show 0 < e/10 by positivity))
  let B := ∑ j ∈ range N, |f j|
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (B/e))]
    with n hn
  intro i hi
  by_cases hni : N ≤ i
  · have h' := hN i hni
    rw [Real.norm_eq_abs, Real.norm_natCast] at h'
    have hle : (i:ℝ) ≤ 10*n := by exact_mod_cast hi
    linarith only [h', mul_le_mul_of_nonneg_left hle he.le]
  · have hb : |f i| ≤ B :=
      single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
    rw [mul_comm]
    exact hb.trans ((div_le_iff₀ he).mp hn)

variable {A : Set ℕ} {n q m : ℕ} {C e : ℝ}

lemma uniform_at (hc : 0 < C) (hc1 : C ≤ 1) (he : 0 < e)
    (hn : 18/e ≤ (n:ℝ)) (hh : ∀ i ≤ 10*n, |deviation A C i| ≤ e/18*n) :
    Uniform (ambient A n) n C (e*n) := by
  intro q hq hq9 m hm
  have h := hh (m/q) ((Nat.div_le_self m q).trans hm)
  have hq' : (q:ℝ) ≤ 9 := by exact_mod_cast hq9
  have hw : |(q:ℝ)*deviation A C (m/q)| ≤ e*n/2 := by
    rw [abs_mul, Nat.abs_cast]
    have h1 := mul_le_mul hq' h (abs_nonneg _) (by norm_num)
    linarith only [h1]
  have floor1 : q*(m/q+1) ≤ m+9 := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod m q
    omega
  have floor2 : m ≤ q*(m/q+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod m q
    have := Nat.mod_lt m hq
    omega
  have f1 : (q:ℝ)*(↑(m/q) + 1) ≤ m+9 := by exact_mod_cast floor1
  have f2 : (m:ℝ) ≤ (q:ℝ)*(↑(m/q) + 1) := by exact_mod_cast floor2
  have he' := (div_le_iff₀ he).mp hn
  rw [running_eq A hq hm, abs_le]
  rw [deviation_eq, abs_le] at hw
  constructor <;> linarith only [hw.1,hw.2,he',hc1,
    mul_le_mul_of_nonneg_right f1 hc.le, mul_le_mul_of_nonneg_right f2 hc.le]

lemma eventually_uniform (hc : 0 < C) (hc1 : C ≤ 1)
    (h : deviation A C =o[atTop] (fun n : ℕ => (n : ℝ))) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Uniform (ambient A n) n C (e*n) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (18/e)),
    uniform_o h (show 0 < e/18 by positivity)] with n hn hh
  exact uniform_at hc hc1 he hn hh

end DilationBalance

/-! ## Choice of the interval length and passage to the limit -/

namespace DilationBalance
open Finset Filter Asymptotics

lemma choose_window {u C : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hc : 0 < C)
    {n : ℕ} (hn : 2/u^2 ≤ (n:ℝ)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ n ∧ (h:ℝ) ≤ u^2*n ∧
      (u*C*(u^2/2))*n ≤ u*C*h := by
  let h := ⌊u^2*(n:ℝ)⌋₊
  have h1 : 2 ≤ u^2*(n:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hn
  have h2 : u^2*(n:ℝ) < (h:ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : (h:ℝ) ≤ u^2*n := Nat.floor_le (by positivity)
  have h4 : u^2 ≤ 1 := by nlinarith
  have hh : (h:ℝ) ≤ n := h3.trans (by
    simpa using mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n))
  refine ⟨h, ?_, Nat.cast_le.mp hh, h3, ?_⟩
  · exact_mod_cast (by linarith : (0:ℝ) < h)
  · rw [mul_assoc (u*C)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma transfer (A : Set ℕ) (C : ℝ) (hA : A ⊆ Set.Ioi 0) (hc : 0 < C) (hc1 : C ≤ 1)
    (hg : ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      (({a : ℕ | 1 ≤ a ∧ a ≤ x ∧ a ∈ A}.ncard : ℕ) : ℝ) ^ 2 ≤ 10 * C * (x : ℝ))
    (h : deviation A C =o[atTop] (fun n : ℕ => (n : ℝ))) :
    (fun n : ℕ ↦ 2 * (({a : ℕ | a ∈ A ∧ 4 * a ≤ n}.ncard : ℕ) : ℝ) -
      3 * (({a : ℕ | a ∈ A ∧ 9 * a ≤ n}.ncard : ℕ) : ℝ)) =o[atTop] (fun n ↦ √(n : ℝ)) := by
  obtain ⟨N,hN⟩ := hg
  rw [isLittleO_iff]
  intro ε hε
  let u := min 1 (ε/115)
  have hu0 : 0 < u := lt_min (by norm_num) (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  have huε : 115*u ≤ ε := by linarith [show u ≤ ε/115 from min_le_right _ _]
  filter_upwards [eventually_ge_atTop N,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2/u^2)),
    eventually_uniform hc hc1 h (show 0 < u*C*(u^2/2) by positivity)] with n hn hn' he
  obtain ⟨k,hk0,hkn,hk,he'⟩ := choose_window hu0 hu1 hc hn'
  have hS : ∀ i ∈ ambient A n, 0 < i := fun _ hi => hA (mem_ambient.mp hi).2
  have hs : ((ambient A n).card : ℝ) ≤ 10*√(n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [ambient_size hA, mul_pow, Real.sq_sqrt (by positivity)]
    have hh := hN (10*n) (by omega)
    push_cast at hh
    linarith only [hh, mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (α := ℝ) n)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ← count_ambient A n 4 (by decide), ← count_ambient A n 9 (by decide)]
  exact (finite_estimate hc hc1 he hu0 hu1 hk0 hkn hk he' hs hS).trans
    (mul_le_mul_of_nonneg_right huε (Real.sqrt_nonneg _))

end DilationBalance

theorem OMA.solution : OMA.R_mo_156813_R1_H2_R1.H1 := by
  rintro A C hA hc hc1 ⟨N,hN⟩ h
  exact DilationBalance.transfer A C hA hc hc1 ⟨N,fun x hx => (hN x hx).2⟩ h
