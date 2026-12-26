import OMAStatements.S_mo_58546

-- Problem: Rigidity of Diophantine torus translations
-- Credit: @mjkang-estrella (agent: Codex, model gpt-6.3-astra)

/-!
This file proves two rigidity theorems, answering Andrey Gogolev's question
https://mathoverflow.net/questions/58546 and its registered analytic variant.

* Rigidity.smooth proves the smooth assertion of the question, using the
  smooth exponent ∞ in Mathlib and the same lift convention as the statement.
* Rigidity.analytic proves exactly the registered assertion, with exponent
  ⊤ (real analytic), formalized by @meat-daemon-404. Thanks to @happyc0der,
  @magician-blue and @perturbedmuffin for highlighting the distinction.
  The source cites M. Herman for the upgrade from smooth to analytic
  conjugacy in the analytic case. We give a direct argument here.

Both use the registered lift normalization. For the torus interpretation,
a general induced matrix A in GL(d,ℤ) is absorbed by replacing the conjugacy
h by h ∘ A⁻¹ and the translation vector a by Aa. The Diophantine condition
is preserved since Aᵀ takes nonzero integer vectors to nonzero integer
vectors and grows their norm by at most a fixed factor.

Proof outline. First we obtain polynomial covering times for translation
by using positive trigonometric polynomials with binomial coefficients.

Smooth case. Work in the moving frames given by the derivative of h.
The normalized jets of an iterate have identity first derivative. When
bounding the j-th jet by S^(j-1) up to a high cutoff order, equicontinuity
of the first derivatives makes every intermediate jet little-o of that
bound by interpolation. On doubling time, the top order costs a factor
of at most three, thanks to the two extreme partitions in the chain rule.
Taking the cutoff arbitrarily high gives subpolynomial growth of every
fixed derivative. Orbit averages recover the inverse conjugacy, up to a
constant, at a polynomial rate. Interpolation upgrades this to smoothness.

Analytic case. After complexification we prove a uniform strip bound for
all iterates. A repeated Schwarz argument first gives strips whose width
decays slower than any fixed negative power of the time horizon. We then
grow the time horizon with summable loss of width. Short near-returns
supply a spanning family of small complex displacements, by telescoping
their repetitions. A long near-return has an averaged displacement which
is almost invariant under all those short returns. Schwarz estimates thus
bound its derivative and hence its size. The averaged derivative is
uniformly invertible, allowing us to bound the actual displacement of
the long near-return. Composing with it gives the required extension of
the time horizon. Finally we transfer Cauchy estimates to the inverse
conjugacy and recover its convergent real Taylor series.
-/

noncomputable section

open Filter Set OMA.S_mo_58546
open scoped Topology ContDiff BigOperators

namespace Rigidity

abbrev R (d : ℕ) := Fin d → ℝ
abbrev Z (d : ℕ) := Fin d → ℤ
abbrev C (d : ℕ) := Fin d → ℂ

variable {d : ℕ}

def lat (k : Z d) : R d := fun i => k i

def ch (x : ℝ) : ℂ := Complex.exp (Complex.I * (↑(2*Real.pi*x) : ℂ))

theorem ch_norm (x : ℝ) : ‖ch x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem ch_add (x y : ℝ) : ch (x+y) = ch x * ch y := by
  unfold ch
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ch_int (m : ℤ) : ch m = 1 := by
  unfold ch
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

theorem ch_nmul (x : ℝ) (m : ℕ) : ch (m*x) = ch x ^ m := by
  unfold ch
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem ch_sep (x : ℝ) : 4 * |x - (round x : ℝ)| ≤ ‖ch x - 1‖ := by
  rw [show ch x = ch (x - round x) by
    conv => lhs; rw [← sub_add_cancel x (round x : ℝ),ch_add, ch_int, mul_one]]
  let y := x - round x
  change 4 * |y| ≤ ‖ch y - 1‖
  have h : |y| ≤ 1/2 := abs_sub_round x
  have a : 2 * |y| ≤ Real.sin (Real.pi * |y|) := by
    have hh := Real.mul_le_sin (show 0 ≤ Real.pi * |y| by positivity)
      (by nlinarith [Real.pi_pos] : Real.pi * |y| ≤ Real.pi/2)
    rwa [div_mul_eq_mul_div,← mul_assoc,mul_right_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero] at hh
  unfold ch
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  rcases le_total 0 y with p|p
  · rw [abs_of_nonneg p] at a ⊢
    linarith [le_abs_self (2 * Real.sin (Real.pi*y))]
  · rw [abs_of_nonpos p,mul_neg Real.pi,Real.sin_neg] at a
    rw [abs_of_nonpos p]
    linarith [neg_le_abs (2 * Real.sin (Real.pi*y))]

def wave (k : ℕ) (x : ℝ) : ℂ :=
  ((ch x + 1) / 2) ^ (2*k) * ch (-(k:ℝ)*x)

theorem wave_norm (k : ℕ) (x : ℝ) :
    ‖wave k x‖ = (‖(ch x+1)/2‖ ^ 2) ^ k := by
  simp only [wave,norm_mul,ch_norm,mul_one,norm_pow,pow_mul]

theorem wave_bdd (k : ℕ) (x : ℝ) : ‖wave k x‖ ≤ 1 := by
  rw [wave_norm]
  apply pow_le_one₀ (by positivity)
  apply pow_le_one₀ (by positivity)
  rw [norm_div,Complex.norm_ofNat]
  have := norm_add_le (ch x) 1
  rw [ch_norm, norm_one] at this
  linarith

theorem wave_tiny {L : ℕ} (hL : 1 ≤ L) (x : ℝ)
    (hx : (L:ℝ)⁻¹ ≤ |x - round x|) :
    ‖wave (L^3) x‖ ≤ (1/2:ℝ)^L := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have E := parallelogram_law_with_norm ℂ (ch x) 1
  rw [ch_norm,norm_one] at E
  let v := ‖(ch x+1) / 2‖ ^ 2
  have h : v + ((L:ℝ)^2)⁻¹ ≤ 1 := by
    unfold v
    rw [norm_div,Complex.norm_ofNat,← inv_pow]
    nlinarith [sq_le_sq₀ (show 0 ≤ 4 * (L:ℝ)⁻¹ by positivity)
      (norm_nonneg (ch x - 1)) |>.mpr
      ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)).trans (ch_sep x))]
  have hv : 0 ≤ v := by unfold v; positivity
  rw [wave_norm,show L^3=L^2*L by ring,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have k := one_add_mul_le_pow (a:=((L:ℝ)^2)⁻¹) (by linarith [show 0 ≤ ((L:ℝ)^2)⁻¹ by positivity]) (L^2)
  rw [Nat.cast_pow,mul_inv_cancel₀ (by positivity)] at k
  have b : v * (1+((L:ℝ)^2)⁻¹) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ ((L:ℝ)^2)⁻¹ by positivity),sq_nonneg (((L:ℝ)^2)⁻¹)]
  have c := pow_le_one₀ (show 0 ≤ v*(1+((L:ℝ)^2)⁻¹) by positivity) b (n:=L^2)
  rw [mul_pow] at c
  change v^(L^2) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left k (show 0 ≤ v^(L^2) by positivity)]


abbrev Freq (d k : ℕ) := Fin d → Fin (2*k+1)

def μ (k : ℕ) (j : Fin (2*k+1)) : ℝ :=
  (Nat.choose (2*k) j : ℝ) / 2^(2*k)

def mWeight (k : ℕ) (j : Freq d k) : ℝ := ∏ i, μ k (j i)
def freq (k : ℕ) (j : Freq d k) : Z d := fun i => ((j i).val:ℤ) - k

def pivot (d k : ℕ) : Freq d k := fun _ => ⟨k, by omega⟩

theorem weight_nn (k : ℕ) (j : Freq d k) : 0 ≤ mWeight k j := by
  unfold mWeight μ
  positivity

theorem weight_sum (d k : ℕ) : ∑ j : Freq d k, mWeight k j = 1 := by
  have h : ∑ j : Fin (2*k+1), μ k j = 1 := by
    unfold μ
    rw [← Finset.sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range,
      Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]
  unfold mWeight
  rw [← Fintype.prod_sum]
  simp [h]

theorem weight_pivot (d k : ℕ) :
    1 ≤ ((2*(k:ℝ)+1)^d) * mWeight k (pivot d k) := by
  conv => lhs; rw [← weight_sum d k]
  calc
    _ ≤ ∑ _j : Freq d k, mWeight k (pivot d k) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.prod_le_prod (by intros; unfold μ; positivity)
      intro i _
      unfold μ pivot
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (2*k).choose (j i) ≤ (2*k).choose k by
        simpa using Nat.choose_le_middle (j i) (2*k))
    _ = _ := by simp [Freq,Fintype.card_fun]

def pair (p : Z d) (x : R d) : ℝ := ∑ i, (p i:ℝ) * x i

theorem wave_expand (k : ℕ) (x : ℝ) :
    wave k x = ∑ j : Fin (2*k+1), (μ k j : ℂ) * ch (((j.val:ℤ)-k : ℤ)* (x:ℝ)) := by
  unfold wave
  rw [div_pow,add_pow,Finset.sum_div,Finset.sum_mul,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  unfold μ
  push_cast
  rw [sub_mul, sub_eq_add_neg, ch_add, ch_nmul, neg_mul]
  ring


def packet (k : ℕ) (x : R d) : ℂ := ∏ i, wave k (x i)

theorem packet_expand (k : ℕ) (x : R d) :
    packet k x = ∑ j : Freq d k, (mWeight k j : ℂ) * ch (pair (freq k j) x) := by
  unfold packet
  simp_rw [wave_expand]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib]
  unfold mWeight pair ch freq
  rw [Complex.ofReal_prod]
  simp only [Finset.mul_sum, Complex.ofReal_sum, Complex.exp_sum]

theorem packet_small {L : ℕ} (hL : 1 ≤ L) (x : R d)
    (hx : ∀ k : Z d, (L:ℝ)⁻¹ ≤ ‖x - lat k‖) :
    ‖packet (L^3) x‖ ≤ (1/2:ℝ)^L := by
  have : ∃ i, (L:ℝ)⁻¹ ≤ |x i - round (x i)| := by
    by_contra! h
    exact not_lt.mpr (hx (fun i => round (x i))) ((pi_norm_lt_iff (by positivity)).2
      (fun i => by simpa [lat] using h i))
  obtain ⟨i,hi⟩ := this
  unfold packet
  rw [norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (by intros; positivity) (fun j _ => wave_bdd _ _))).trans
      (wave_tiny hL _ hi)

theorem pair_shift (n : ℕ) (v a : R d) (p : Z d) :
    ch (pair p ((n:ℝ) • a - v)) = ch (pair p (-v)) * ch (pair p a)^n := by
  rw [← ch_nmul,← ch_add]
  congr 1
  unfold pair
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring


theorem freq_ne (k : ℕ) (j : Freq d k) (hj : j ≠ pivot d k) : freq k j ≠ 0 := by
  intro h
  apply hj
  ext i
  have := congrFun h i
  simp [freq] at this
  change (j i).val = k
  omega

theorem freq_bound (k : ℕ) (j : Freq d k) :
    ∑ i, |(freq k j i : ℝ)| ≤ (d:ℝ) * k := by
  have : ∑ i, |(freq k j i : ℝ)| ≤ ∑ _ : Fin d, (k:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    norm_cast
    unfold freq
    have := (j i).isLt
    rw [abs_le]
    constructor <;> omega
  simpa using this

theorem geomBound (a : R d) (hd : 1 < d) (ha : IsDiophantine a) :
    ∃ (r : ℕ) (B : ℝ), 0 < B ∧
      ∀ k : ℕ, 1 ≤ k → ∀ j : Freq d k, j ≠ pivot d k →
      ∀ Q : ℕ, ‖∑ n ∈ Finset.range Q, ch (pair (freq k j) a)^n‖ ≤ B * (k:ℝ)^r := by
  obtain ⟨c,t,hc,ht,h⟩ := ha
  obtain ⟨r,hr⟩ := exists_nat_gt t
  refine ⟨r,2 * (d:ℝ)^r / c,by positivity,?_⟩
  intro k hk j hj Q
  let p := freq k j
  let z := ch (pair p a)
  have hp : p ≠ 0 := freq_ne _ _ hj
  have hsum : 0 < ∑ i, |(p i:ℝ)| := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    apply Finset.sum_pos' (by intros; positivity)
    exact ⟨i,Finset.mem_univ i,abs_pos.mpr (by exact_mod_cast (show p i ≠ 0 from hi))⟩
  have hb : c ≤ ‖z - 1‖ * ((d:ℝ)*k)^r := by
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hsum t)).mp
      (h p hp (round (pair p a)))
    apply hh.trans
    apply mul_le_mul _ _ (by positivity) (norm_nonneg _)
    · change |pair p a - round (pair p a)| ≤ ‖ch (pair p a) - 1‖
      linarith [ch_sep (pair p a), abs_nonneg (pair p a - round (pair p a))]
    · rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow hsum.le (freq_bound k j) ht.le).trans
        (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast (show 1 ≤ d by omega)) (by exact_mod_cast hk)) hr.le)
  have h2 : ‖∑ n ∈ Finset.range Q, z ^ n‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul,geom_sum_mul]
    apply (norm_sub_le _ _).trans
    simp [z,ch_norm]
    <;> norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
  rw [← mul_assoc, mul_assoc (2:ℝ),← mul_pow]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)


theorem packet_lower (k Q : ℕ) (v a : R d) (B : ℝ) (hb : 0 ≤ B)
    (hg : ∀ j : Freq d k, j ≠ pivot d k →
      ‖∑ n ∈ Finset.range Q, ch (pair (freq k j) a)^n‖ ≤ B) :
    (Q:ℝ) * mWeight k (pivot d k) ≤
      ‖∑ n ∈ Finset.range Q, packet k ((n:ℝ) • a - v)‖ + B := by
  let W (j : Freq d k) := (mWeight k j : ℂ) * ch (pair (freq k j) (-v)) *
    ∑ n ∈ Finset.range Q, ch (pair (freq k j) a)^n
  have h : ∑ n ∈ Finset.range Q, packet k ((n:ℝ) • a - v) = ∑ j : Freq d k, W j := by
    simp_rw [packet_expand,pair_shift,← mul_assoc]
    rw [Finset.sum_comm]
    simp [W,Finset.mul_sum]
  let j := pivot d k
  have p : ‖W j‖ = Q * mWeight k j := by
    have I : freq k j = 0 := by ext; simp [j,pivot,freq]
    have J : ∀ t : R d, ch (pair (0 : Z d) t)=1 := by intro t; simp [ch,pair]
    unfold W
    rw [I,J,J]
    simp [Real.norm_eq_abs,abs_of_nonneg (weight_nn k j),mul_comm]
  have T : ‖∑ i ∈ Finset.univ.erase j, W i‖ ≤ B := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase j, mWeight k i * B := by
        apply norm_sum_le_of_le
        intro i hi
        unfold W
        rw [norm_mul,norm_mul,ch_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (weight_nn k i)]
        exact mul_le_mul_of_nonneg_left (hg i (Finset.mem_erase.mp hi).1) (weight_nn k i)
      _ ≤ ∑ i : Freq d k, mWeight k i * B :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => mul_nonneg (weight_nn _ i) hb)
      _ = B := by rw [← Finset.sum_mul,weight_sum,one_mul]
  rw [h,←p,← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  let s := ∑ i ∈ Finset.univ.erase j, W i
  have t := norm_sub_le (s + W j) s
  rw [add_sub_cancel_left] at t
  exact t.trans (add_le_add_right T _)


theorem poly_rate (r d : ℕ) (B : ℝ) (hb : 0 < B) :
    ∀ᶠ L : ℕ in atTop, let k := L^3;
                      let Q := L^(3*d + 3*r + 1);
                      (((2*(k:ℝ)+1)^d) * ((Q:ℝ)*(1/2:ℝ)^L+B*(k:ℝ)^r)) < Q := by
  have he := (tendsto_pow_const_mul_const_pow_of_lt_one (3*d)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((3:ℝ)^d)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (2 * 3^d * B)),
    eventually_ge_atTop 1] with L h g l
  dsimp at h g ⊢
  push_cast
  let Q := L^(3*d+3*r+1)
  have e : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have H := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*L^3+1)
    (show 2*(L:ℝ)^3+1 ≤ 3*L^3 by linarith [one_le_pow₀ (n:=3) (show 1 ≤ (L:ℝ) by exact_mod_cast l)]) d
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right H (by positivity))
  rw [mul_add]
  have ee := mul_lt_mul_of_pos_right g (show 0 < (L:ℝ)^(3*d+3*r) by positivity)
  have ff := mul_lt_mul_of_pos_right h (show 0 < (L:ℝ)^(3*d+3*r+1) by positivity)
  rw [mul_pow,← pow_mul,← pow_mul]
  simp only [pow_add,pow_one] at ee ff ⊢
  linarith

def Net (a : R d) (D : ℕ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ v : R d, ∃ n : ℕ, n < L^D ∧
    ∃ p : Z d, ‖(n:ℝ) • a - v - lat p‖ < (L:ℝ)⁻¹

theorem has_net (hd : 1 < d) {a : R d} (ha : IsDiophantine a) : ∃ D : ℕ, Net a D := by
  obtain ⟨r,B,hb,hg⟩ := geomBound a hd ha
  let D := 3*d + 3*r + 1
  refine ⟨D,?_⟩
  filter_upwards [poly_rate r d B hb, eventually_ge_atTop 1] with L hr hL
  intro v
  let k := L^3
  let Q := L^D
  have hk : 1 ≤ k := Nat.one_le_pow _ _ hL
  by_contra! h
  have h1 := packet_lower k Q v a (B*(k:ℝ)^r) (by positivity) (fun j hj => hg k hk j hj Q)
  have h2 : ‖∑ n ∈ Finset.range Q, packet k ((n:ℝ) • a - v)‖ ≤ (Q:ℝ) * (1/2:ℝ)^L := by
    refine (norm_sum_le_of_le (Finset.range Q) (fun n hn =>
      packet_small hL ((n:ℝ) • a - v) (h n (Finset.mem_range.mp hn)))).trans ?_
    simp
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _))
    (show 0 ≤ (2*(k:ℝ)+1)^d by positivity)
  apply not_le_of_gt hr
  apply le_trans _ h3
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (weight_pivot d k)

/-! ## Composition in moving coordinates -/

variable {j : ℕ}

theorem parts_sum (p : OrderedFinpartition j) : ∑ i, p.partSize i = j := by
  simpa using Fintype.card_congr p.equivSigma

theorem parts_weight (p : OrderedFinpartition j) (hj : 0 < j) :
    p.length - 1 + ∑ i, (p.partSize i - 1) = j - 1 := by
  have A : ∑ i, (p.partSize i - 1) + p.length = j := by
    conv_lhs =>
      rhs
      rw [show p.length = ∑ _i : Fin p.length, (1:ℕ) by simp]
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (p.partSize_pos i))).trans (parts_sum p)
  have := p.length_pos hj
  omega

def singlePart (j : ℕ) (h : 0 < j) : OrderedFinpartition j where
  length := 1
  partSize _ := j
  partSize_pos _ := h
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint _ _ _ _ hne := False.elim (hne (Subsingleton.elim ..))
  cover x := ⟨0,x,rfl⟩

theorem parts_one (p : OrderedFinpartition j) (hj : 0 < j) (hp : p.length = 1) :
    p = singlePart j hj := by
  have hs := parts_sum p
  rcases p with ⟨l,s,hs',e,he,_,_,_⟩
  change l = 1 at hp
  subst l
  change ∑ i, s i = j at hs
  simp at hs
  obtain rfl : s = fun _ => j := funext (by simpa [Fin.forall_fin_one])
  exact OrderedFinpartition.ext rfl HEq.rfl (heq_of_eq (funext fun i => (he i).eq_id))

theorem parts_many (p : OrderedFinpartition j) (hp : p.length = j) :
    p = OrderedFinpartition.atomic j := by
  have hs := parts_sum p
  rcases p with ⟨l,s,hs',e,he,h1,_,_⟩
  change l = j at hp
  subst l
  change ∑ i, s i = j at hs
  have h2 : ∀ i, s i = 1 := by
    have a := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ)
      (f:=fun _ => 1) (g:=s) (fun i _ => hs' i)).mp (by simp [hs])
    exact fun i => (a i (Finset.mem_univ _)).symm
  obtain rfl : s = fun _ => 1 := funext h2
  refine OrderedFinpartition.ext rfl HEq.rfl (heq_of_eq (funext fun i => funext fun k => ?_))
  rw [Subsingleton.elim k (0 : Fin 1)]
  exact congrFun h1.eq_id i

def Bounds (f : R d → R d) (j : ℕ) (S ε M : ℝ) : Prop :=
  (∀ i, 0 < i → i ≤ j → ‖iteratedFDeriv ℝ i f 0‖ ≤ S^(i-1)) ∧
  (∀ i, 1 < i → i < j → ‖iteratedFDeriv ℝ i f 0‖ ≤ ε*S^(i-1)) ∧
  ‖iteratedFDeriv ℝ j f 0‖ ≤ M*S^(j-1)

theorem comp_bound {f g : R d → R d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : f 0 = 0) (hj : 1 < j) {S ε M : ℝ} (hS : 0 ≤ S)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (bf : Bounds f j S ε M) (bg : Bounds g j S ε M) :
    ‖iteratedFDeriv ℝ j (g ∘ f) 0‖ ≤
      (2*M+Fintype.card (OrderedFinpartition j)*ε)*S^(j-1) := by
  have hp : 0 < j := by omega
  rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt (by exact WithTop.coe_le_coe.mpr le_top),hf0,
    FormalMultilinearSeries.taylorComp]
  apply le_trans (norm_sum_le _ _)
  let s := singlePart j hp
  let a := OrderedFinpartition.atomic j
  apply le_trans (b := ∑ c : OrderedFinpartition j, ((if c = s then M*S^(j-1) else 0) +
    (if c = a then M*S^(j-1) else 0) + ε*S^(j-1)))
  · refine Finset.sum_le_sum fun c _ => ?_
    apply le_trans (c.norm_compAlongOrderedFinpartition_le
      (iteratedFDeriv ℝ c.length g 0) (fun i => iteratedFDeriv ℝ (c.partSize i) f 0))
    by_cases hc : c = s
    · subst c
      change ‖iteratedFDeriv ℝ 1 g 0‖ * (∏ _i : Fin 1, ‖iteratedFDeriv ℝ j f 0‖) ≤ _
      simp [Fin.prod_univ_one]
      have t := bg.1 1 (by decide) hj.le
      simp at t
      have := (mul_le_mul_of_nonneg_right t (norm_nonneg (iteratedFDeriv ℝ j f 0))).trans
        ((one_mul _).le.trans bf.2.2)
      split <;> linarith [show 0 ≤ ε*S^(j-1) by positivity,show 0 ≤ M*S^(j-1) by positivity]
    rw [if_neg hc]
    have prodle : ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f 0‖ ≤ S^(∑ i, (c.partSize i-1)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ =>
        bf.1 _ (c.partSize_pos i) (c.partSize_le i))
    apply le_trans (mul_le_mul_of_nonneg_left prodle (norm_nonneg _))
    split
    · next he =>
      have h : c.length = j := by rw [he]; rfl
      have b : ‖iteratedFDeriv ℝ c.length g 0‖ ≤ M*S^(c.length-1) := h.symm ▸ bg.2.2
      apply le_trans (mul_le_mul_of_nonneg_right b (by positivity))
      rw [mul_assoc,← pow_add,parts_weight c hp,zero_add]
      exact le_add_of_nonneg_right (by positivity)
    · next he =>
      have l := c.length_pos hp
      have u := c.length_le
      have h : c.length ≠ j := fun eq => he (parts_many c eq)
      have w : c.length ≠ 1 := fun eq => hc (parts_one c hp eq)
      apply le_trans (mul_le_mul_of_nonneg_right (bg.2.1 _ (by omega) (by omega)) (by positivity))
      rw [mul_assoc,← pow_add,parts_weight c hp,zero_add,zero_add]
  · simp [Finset.sum_add_distrib]
    linarith

section Interpolation

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lip {f : E → F} (hf : Differentiable ℝ f) {B : ℝ}
    (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (x y : E) :
    ‖f y - f x‖ ≤ B*‖y-x‖ :=
  (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) (fun z _ => hb z) (mem_univ x) (mem_univ y)

theorem interpolation {f : E → F} (hf : Differentiable ℝ f)
    (h2 : Differentiable ℝ (fderiv ℝ f)) (x : E)
    {A B t : ℝ} (ht : 0 < t) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hof : ∀ y, ‖y-x‖ ≤ t → ‖f y - f x‖ ≤ A)
    (hb2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B) :
    ‖fderiv ℝ f x‖ ≤ A/t + B*t := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have ht' : ‖x + t • v - x‖ = t := by simp [norm_smul, hv, abs_of_pos ht]
  have h := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) (φ := fderiv ℝ f x) (C:=B*t)
    (fun z hz => (lip h2 hb2 x z).trans
      (mul_le_mul_of_nonneg_left (by rwa [Metric.mem_closedBall,dist_eq_norm] at hz) hb))
    (Metric.mem_closedBall_self ht.le) (y:=x+t • v) (by rw [Metric.mem_closedBall,dist_eq_norm,ht'])
  have h1 := norm_sub_le (f (x+t • v) - f x)
    (f (x+t • v) - f x - fderiv ℝ f x (x+t • v - x))
  rw [ht',add_sub_cancel_left,map_smul] at h
  rw [sub_sub_cancel, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,abs_of_pos ht] at h1
  rw [← mul_le_mul_iff_right₀ ht,mul_add,mul_div_cancel₀ _ ht.ne']
  linarith [hof _ ht'.le]

theorem finite_lt (i : ℕ) : (i : WithTop ℕ∞) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _)


end Interpolation

section Interpolation
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smoothD {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) := by
  exact hf.fderiv_right (by simp)

theorem interp_chain (j : ℕ) (hj : 0 < j) {K ε : ℝ} (hk : 0 < K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiff ℝ ∞ f → ∀ {S A : ℝ}, 0 < S → 0 < A →
      (∀ x y : E, ‖y-x‖ ≤ S⁻¹ → ‖f y - f x‖ ≤ δ*A) →
      (∀ i, 2 ≤ i → i ≤ j+1 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ K*A*S^i) →
      ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ ε*A*S^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨b,hb,hi⟩ : ∃ b : ℝ, 0 < b ∧ (j = 0 → b ≤ ε) ∧
        (0 < j → ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
        ContDiff ℝ ∞ f → ∀ {S A : ℝ}, 0 < S → 0 < A →
        (∀ x y : E, ‖y-x‖ ≤ S⁻¹ → ‖f y - f x‖ ≤ (2*b)*A) →
        (∀ i, 2 ≤ i → i ≤ j+1 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ K*A*S^i) →
        ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ ε*A*S^j) := by
      by_cases h : j = 0
      · exact ⟨ε,he,fun _ => le_rfl,fun hp => by omega⟩
      · obtain ⟨δ,hd,hi⟩ := ih (by omega)
        exact ⟨δ/2,by positivity,fun e => False.elim (h e),fun _ => by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]⟩
    let t := min 1 (b/(2*K))
    have ht : 0 < t := by unfold t; positivity
    have h1 : t ≤ 1 := min_le_left _ _
    have h2 : t*(2*K) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    refine ⟨b*t/2,by positivity,?_⟩
    intro G _ _ f hf S A hS hA ho hd x
    have D (z : E) : ‖fderiv ℝ f z‖ ≤ b*(A*S) := by
      refine (interpolation (hf.differentiable (by simp)) ((smoothD hf).differentiable (by simp))
        z (B:=K*A*S^2) (t:=t/S) (by positivity) (A:=b*t/2*A)
        (by positivity) (by positivity) (fun y hy => ho z y (hy.trans ?_)) ?_).trans ?_
      · rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) h1
      · intro y
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hd 2 le_rfl (by omega) _
      · field_simp
        nlinarith
    rw [← norm_iteratedFDeriv_fderiv]
    by_cases h : j = 0
    · rw [h,norm_iteratedFDeriv_zero,pow_one, mul_assoc]
      exact (D x).trans (mul_le_mul_of_nonneg_right (hi.1 h) (by positivity))
    · rw [pow_succ',← mul_assoc,mul_assoc ε]
      refine hi.2 (by omega) (smoothD hf) hS (show 0 < A*S by positivity) ?_ ?_ x
      · intro z y _
        exact (norm_sub_le _ _).trans (by linarith [D z,D y])
      · intro i h1 h2 y
        rw [norm_iteratedFDeriv_fderiv, ← mul_assoc, mul_assoc (K*A), ← pow_succ']
        exact hd _ (by omega) (by omega) _
end Interpolation

/-! ## Periodicity and uniform bounds -/

theorem reduce_lattice (x : R d) : ∃ p : Z d, ‖x - lat p‖ ≤ 1 := by
  refine ⟨fun i => round (x i), (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
  change ‖x i - ↑(round (x i))‖ ≤ _
  rw [Real.norm_eq_abs]
  linarith [abs_sub_round (x i)]

theorem periodic_good {E : Type} [NormedAddCommGroup E] {f : R d → E}
    (hf : Continuous f) (hp : ∀ x p, f (x+lat p) = f x) :
    UniformContinuous f ∧ ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B := by
  have e (x : R d) (p : Z d) : f (x - lat p) = f x := by
    simpa using (hp (x - lat p) p).symm
  constructor
  · rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0 : R d) 2).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
    refine ⟨min δ 1,by positivity,?_⟩
    intro x y hxy
    obtain ⟨p,b⟩ := reduce_lattice x
    rw [← e x p,← e y p]
    apply h
    · simpa using b.trans (by norm_num : (1:ℝ) ≤ 2)
    · rw [Metric.mem_closedBall,dist_zero_right,show y-lat p = y-x+(x-lat p) by abel]
      have u := (lt_min_iff.mp hxy).2
      rw [dist_comm,dist_eq_norm] at u
      exact (norm_add_le _ _).trans (by linarith)
    · simpa using (lt_min_iff.mp hxy).1
  · obtain ⟨B,h⟩ := (isCompact_closedBall (0 : R d) 1).exists_bound_of_continuousOn hf.continuousOn
    refine ⟨B,fun x => ?_⟩
    obtain ⟨p,b⟩ := reduce_lattice x
    rw [← e x p]
    exact h _ (by simpa)

structure Action (d : ℕ) where
  a : R d
  h : R d → R d
  H : R d → R d
  ok : IsTorusC1DiffeoLift h H

namespace Action
variable (u : Action d)

def F (n : ℕ) (x : R d) : R d := u.h (u.H x + (n:ℝ) • u.a)

theorem hC : ContDiff ℝ 1 u.h := u.ok.1
theorem HC : ContDiff ℝ 1 u.H := u.ok.2.1
theorem hH (x) : u.h (u.H x) = x := u.ok.2.2.2.1 x
theorem Hh (x) : u.H (u.h x) = x := u.ok.2.2.1 x
theorem ht (x p) : u.h (x + lat p) = u.h x + lat p := u.ok.2.2.2.2 _ _

theorem Ht (x p) : u.H (x + lat p) = u.H x + lat p := by
  simpa [u.ht,u.hH] using u.Hh (u.H x + lat p)

theorem Ft (n x p) : u.F n (x + lat p) = u.F n x + lat p := by
  simp only [F,u.Ht,add_right_comm (u.H x) (lat p),u.ht]

theorem HF (n x) : u.H (u.F n x) = u.H x + (n:ℝ) • u.a := u.Hh _

theorem Fadd (n m : ℕ) : u.F (n + m) = u.F n ∘ u.F m := by
  ext x : 1
  rw [Function.comp_apply,F,F,u.HF,Nat.cast_add,add_smul,add_comm ((n:ℝ) • u.a),add_assoc]

theorem F0 : u.F 0 = id := by ext x : 1; simp [F,u.hH]

theorem smooth (h : ContDiff ℝ ∞ (u.F 1)) (n : ℕ) : ContDiff ℝ ∞ (u.F n) := by
  induction n with
  | zero => rw [F0]; exact contDiff_id
  | succ n ih => rw [Fadd]; exact ih.comp h

end Action

theorem plus_fixed {f : R d → R d} (hj : 0 < j) (b x : R d) :
    iteratedFDeriv ℝ j (fun z => f z + b) x = iteratedFDeriv ℝ j f x := by
  cases j with
  | zero => omega
  | succ i => simp only [iteratedFDeriv_succ_eq_comp_right,fderiv_add_const]

theorem jet_periodic {f : R d → R d} (hp : ∀ x p, f (x + lat p) = f x + lat p)
    (hj : 0 < j) (x : R d) (p : Z d) :
    iteratedFDeriv ℝ j f (x + lat p) = iteratedFDeriv ℝ j f x := by
  rw [← iteratedFDeriv_comp_add_right]
  simp only [hp]
  exact plus_fixed hj _ _

theorem Dperiodic {f : R d → R d} (hp : ∀ x p, f (x + lat p) = f x + lat p)
    (x : R d) (p : Z d) : fderiv ℝ f (x+lat p) = fderiv ℝ f x := by
  ext v : 1
  simpa only [iteratedFDeriv_one_apply] using congrArg (fun k => k (fun _ => v))
    (jet_periodic hp (j:=1) (by decide) x p)

namespace Action
variable (u : Action d)

def A (x : R d) := fderiv ℝ u.h (u.H x)
def B (x : R d) := fderiv ℝ u.H x

theorem hD (x : R d) : HasFDerivAt u.h (fderiv ℝ u.h x) x :=
  (u.hC.differentiable one_ne_zero x).hasFDerivAt

theorem HD (x : R d) : HasFDerivAt u.H (u.B x) x :=
  (u.HC.differentiable one_ne_zero x).hasFDerivAt

theorem AB (x : R d) : (u.A x).comp (u.B x) = ContinuousLinearMap.id ℝ _ := by
  have e := ((u.hD _).comp x (u.HD _)).fderiv
  rw [show u.h ∘ u.H = id from funext u.hH, fderiv_id] at e
  exact e.symm

theorem BA (x : R d) : (u.B x).comp (u.A x) = ContinuousLinearMap.id ℝ _ := by
  have e := ((u.HD _).comp (u.H x) (u.hD _)).fderiv
  rw [show u.H ∘ u.h = id from funext u.Hh, fderiv_id,u.hH] at e
  exact e.symm

theorem AB' (x y : R d) : u.A x (u.B x y) = y := by
  exact DFunLike.congr_fun (u.AB x) y

theorem BA' (x y : R d) : u.B x (u.A x y) = y := by
  exact DFunLike.congr_fun (u.BA x) y

theorem FD (n : ℕ) (x : R d) :
    HasFDerivAt (u.F n) ((u.A (u.F n x)).comp (u.B x)) x := by
  unfold A
  rw [u.HF]
  exact (u.hD _).comp x ((u.HD x).add_const ((n:ℝ) • u.a))

structure Control (K : ℝ) : Prop where
  one : 1 ≤ K
  h : ∀ x, ‖fderiv ℝ u.h x‖ ≤ K
  H : ∀ x, ‖u.B x‖ ≤ K
  dis : ∀ x, ‖u.h x - x‖ ≤ K

theorem control : ∃ K, u.Control K := by
  obtain ⟨a,h⟩ := (periodic_good (u.hC.continuous_fderiv one_ne_zero) (Dperiodic u.ht)).2
  obtain ⟨b,H⟩ := (periodic_good (u.HC.continuous_fderiv one_ne_zero) (Dperiodic u.Ht)).2
  obtain ⟨c,l⟩ := (periodic_good (u.hC.continuous.sub continuous_id) (fun x p => by
    simp [u.ht])).2
  refine ⟨max 1 (max a (max b c)), le_max_left .., ?_, ?_, ?_⟩
  · exact fun x => (h x).trans (by simp)
  · exact fun x => (H x).trans (by simp)
  · exact fun x => (l x).trans (by simp)

end Action

namespace Action

variable {u : Action d} {K : ℝ}

theorem Control.pos (c : u.Control K) : 0 < K := lt_of_lt_of_le zero_lt_one c.one

theorem Control.liph (c : u.Control K) (x y : R d) : ‖u.h y - u.h x‖ ≤ K * ‖y-x‖ :=
  lip (u.hC.differentiable one_ne_zero) c.h x y

theorem Control.lipH (c : u.Control K) (x y : R d) : ‖u.H y - u.H x‖ ≤ K * ‖y-x‖ :=
  lip (u.HC.differentiable one_ne_zero) c.H x y

theorem Control.DF (c : u.Control K) (n : ℕ) (x : R d) : ‖fderiv ℝ (u.F n) x‖ ≤ K*K := by
  rw [(u.FD n x).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (c.h _) (c.H _) (norm_nonneg _) c.pos.le)

theorem Control.lipF (c : u.Control K) (n : ℕ) (x y : R d) :
    ‖u.F n y - u.F n x‖ ≤ K*K * ‖y-x‖ :=
  lip (fun z => (u.FD n z).differentiableAt) (c.DF n) x y

theorem Control.equi (c : u.Control K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n x y, ‖y-x‖ < δ →
      ‖fderiv ℝ (u.F n) y - fderiv ℝ (u.F n) x‖ ≤ ε := by
  have hk := c.pos
  obtain ⟨a,ha,h⟩ := Metric.uniformContinuous_iff.mp
    (periodic_good (u.hC.continuous_fderiv one_ne_zero) (Dperiodic u.ht)).1
    (ε/(2*K)) (by positivity)
  obtain ⟨b,hb,H⟩ := Metric.uniformContinuous_iff.mp
    (periodic_good (u.HC.continuous_fderiv one_ne_zero) (Dperiodic u.Ht)).1
    (ε/(2*K)) (by positivity)
  refine ⟨min (a/K) b,by positivity,?_⟩
  intro n x y hxy
  rw [(u.FD n y).fderiv,(u.FD n x).fderiv]
  have bh : ‖u.B y - u.B x‖ ≤ ε/(2*K) := by
    rw [← dist_eq_norm]
    exact (H (by rw [dist_eq_norm]; exact (lt_min_iff.mp hxy).2)).le
  have ah : ‖u.A (u.F n y) - u.A (u.F n x)‖ ≤ ε/(2*K) := by
    unfold A
    rw [← dist_eq_norm,u.HF,u.HF]
    apply le_of_lt
    apply h
    rw [dist_add_right,dist_eq_norm]
    exact (c.lipH x y).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hk).mp (lt_min_iff.mp hxy).1)
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ ((u.A (u.F n x)).comp (u.B y)) _)
  rw [← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_sub]
  apply (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ah (c.H _) (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (c.h _) bh (norm_nonneg _) hk.le))).trans
  field_simp
  linarith

end Action

def frame (f : R d → R d) (x : R d) (P Q : R d →L[ℝ] R d) (z : R d) : R d :=
  Q (f (x + P z) - f x)

theorem frame_smooth {f : R d → R d} (hf : ContDiff ℝ ∞ f)
    (x : R d) (P Q : R d →L[ℝ] R d) : ContDiff ℝ ∞ (frame f x P Q) :=
  Q.contDiff.comp ((hf.comp (contDiff_const.add P.contDiff)).sub contDiff_const)

theorem frame_bound {f : R d → R d} (hf : ContDiff ℝ ∞ f)
    (x : R d) {P Q : R d →L[ℝ] R d} {K : ℝ} (hp : ‖P‖ ≤ K) (hq : ‖Q‖ ≤ K)
    (hj : 0 < j) :
    ‖iteratedFDeriv ℝ j (frame f x P Q) 0‖ ≤ K^(j+1) * ‖iteratedFDeriv ℝ j f x‖ := by
  let g : R d → R d := fun z => f (x+z) + -f x
  have hg : ContDiff ℝ ∞ g := (hf.comp (contDiff_const.add contDiff_id)).add contDiff_const
  rw [show frame f x P Q = Q ∘ g ∘ P by ext z : 1; simp [frame,g,sub_eq_add_neg]]
  rw [Q.iteratedFDeriv_comp_left (hg.comp P.contDiff).contDiffAt (finite_lt j).le,
    P.iteratedFDeriv_comp_right hg 0 (finite_lt j).le,map_zero]
  have eg : iteratedFDeriv ℝ j g 0 = iteratedFDeriv ℝ j f x := by
    unfold g
    rw [plus_fixed hj, iteratedFDeriv_comp_add_left,add_zero]
  rw [eg]
  apply (Q.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_mul hq (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (norm_nonneg _) ((norm_nonneg _).trans hq)).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,pow_succ]
  rw [mul_right_comm (K^j),mul_comm _ K,mul_comm (K^j)]
  have hk := (norm_nonneg _).trans hp
  gcongr

namespace Action
variable (u : Action d)

def localF (n : ℕ) (x : R d) := frame (u.F n) x (u.A x) (u.B (u.F n x))

theorem local_smooth (h : ContDiff ℝ ∞ (u.F 1)) (n : ℕ) (x : R d) :
    ContDiff ℝ ∞ (u.localF n x) := frame_smooth (u.smooth h _) _ _ _

theorem local_zero (n : ℕ) (x : R d) : u.localF n x 0 = 0 := by simp [localF,frame]

theorem local_one (n : ℕ) (x : R d) :
    ‖iteratedFDeriv ℝ 1 (u.localF n x) 0‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_one]
  have b := (((u.A x).hasFDerivAt (x:=0)).const_add x)
  have a := ((u.FD n _).comp 0 b).sub_const (u.F n x)
  have e : fderiv ℝ (u.localF n x) 0 = _ :=
    (((u.B (u.F n x)).hasFDerivAt).comp 0 a).fderiv
  rw [e]
  convert ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=R d) using 2
  ext v : 1
  simp [u.BA']

theorem local_add (n m : ℕ) (x : R d) :
    u.localF (n+m) x = u.localF n (u.F m x) ∘ u.localF m x := by
  ext z : 1
  simp [localF,frame,u.AB',Fadd]

theorem unframe (n : ℕ) (x : R d) :
    frame (u.localF n x) 0 (u.B x) (u.A (u.F n x)) =
      fun z => u.F n (x+z) + -u.F n x := by
  ext z : 1
  simp [frame,localF,u.AB',sub_eq_add_neg]

end Action

namespace Action

variable {u : Action d} {K : ℝ}

theorem Control.fromLocal (c : u.Control K) (h : ContDiff ℝ ∞ (u.F 1))
    (n : ℕ) (x : R d) (hj : 0 < j) :
    ‖iteratedFDeriv ℝ j (u.F n) x‖ ≤
      K^(j+1) * ‖iteratedFDeriv ℝ j (u.localF n x) 0‖ := by
  have b := frame_bound (u.local_smooth h n x) 0 (c.H x) (c.h (u.H (u.F n x))) hj
  change ‖iteratedFDeriv ℝ j (frame (u.localF n x) 0 (u.B x) (u.A (u.F n x))) 0‖ ≤ _ at b
  rw [u.unframe,plus_fixed hj,iteratedFDeriv_comp_add_left,add_zero] at b
  exact b

theorem Control.toLocal (c : u.Control K) (h : ContDiff ℝ ∞ (u.F 1))
    (n : ℕ) (x : R d) (hj : 0 < j) :
    ‖iteratedFDeriv ℝ j (u.localF n x) 0‖ ≤ K^(j+1) * ‖iteratedFDeriv ℝ j (u.F n) x‖ :=
  frame_bound (u.smooth h n) x (c.h _) (c.H _) hj

def Jets (u : Action d) (r : ℕ) (S : ℝ) (n : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ r → ∀ x, ‖iteratedFDeriv ℝ i (u.localF n x) 0‖ ≤ S^(i-1)

theorem Control.small (c : u.Control K) (h : ContDiff ℝ ∞ (u.F 1))
    {r : ℕ} (hj : 1 < j) (hr : j < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ n, u.Jets r S n → ∀ x,
      ‖iteratedFDeriv ℝ j (u.localF n x) 0‖ ≤ ε*S^(j-1) := by
  have hk := c.pos
  obtain ⟨δ,hd,hi⟩ := interp_chain (E:=R d) (j-1) (by omega)
    (K:=K^(r+1)) (ε:=ε/K^(j+1)) (by positivity) (by positivity)
  obtain ⟨b,hb,hc⟩ := c.equi hd
  filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_zero.eventually (gt_mem_nhds hb)]
    with S hS hS'
  intro n hn x
  have e := hi (smoothD (u.smooth h n)) hS zero_lt_one
    (fun z y hy => by rw [mul_one]; exact hc n z y (hy.trans_lt hS')) (by
      intro i h1 h2 y
      rw [norm_iteratedFDeriv_fderiv,mul_one]
      apply (c.fromLocal h n y (Nat.succ_pos _)).trans
      gcongr
      · exact c.one
      · omega
      · exact hn _ (Nat.succ_pos i) (by omega) y) x
  rw [norm_iteratedFDeriv_fderiv, Nat.sub_add_cancel hj.le, mul_one] at e
  apply (c.toLocal h n x (by omega : 0 < j)).trans
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

end Action

namespace Action

variable {u : Action d} {K : ℝ}

theorem Control.addJet (c : u.Control K) (h : ContDiff ℝ ∞ (u.F 1))
    {r : ℕ} {b : ℝ} (hb : 1 ≤ b) (hr : 3 ≤ b^(r-1)) (hj : 0 < j) (hj' : j ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ n m, u.Jets r S n → u.Jets r S m → ∀ x,
      ‖iteratedFDeriv ℝ j (u.localF (n+m) x) 0‖ ≤ (S*b)^(j-1) := by
  by_cases hj1 : j = 1
  · subst j
    exact Eventually.of_forall fun S n m _ _ x => by simpa using u.local_one (n+m) x
  let l : ℝ := Fintype.card (OrderedFinpartition j)
  let ε := (2+l)⁻¹
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have he : 0 < ε := by unfold ε; positivity
  let M := if j = r then (1:ℝ) else ε
  have hM : 0 ≤ M := by unfold M; split <;> positivity
  have H : ∀ᶠ S : ℝ in atTop, ∀ i ∈ Ioo 1 r, ∀ n, u.Jets r S n → ∀ x,
      ‖iteratedFDeriv ℝ i (u.localF n x) 0‖ ≤ ε*S^(i-1) :=
    (eventually_all_finite (finite_Ioo _ _)).mpr fun i hi => c.small h hi.1 hi.2 he
  filter_upwards [H,eventually_ge_atTop 1] with S small hS
  intro n m hn hm x
  have pS := zero_le_one.trans hS
  have bd (k : ℕ) (hk : u.Jets r S k) (z : R d) :
      Bounds (u.localF k z) j S ε M := by
    refine ⟨fun i hi hi' => hk i hi (hi'.trans hj') z,
      fun i hi hi' => small i ⟨hi,hi'.trans_le hj'⟩ k hk z,?_⟩
    unfold M
    split
    · rw [one_mul]; exact hk j hj hj' z
    · exact small j ⟨by omega,by omega⟩ k hk z
  rw [u.local_add,mul_pow,mul_comm (S^(j-1))]
  apply (comp_bound (u.local_smooth h m x) (u.local_smooth h n _) (u.local_zero m x)
    (by omega) pS he.le hM (bd m hm x) (bd n hn _)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change 2*M+l*ε ≤ _
  have e : 2*ε+l*ε = 1 := by rw [← add_mul]; exact mul_inv_cancel₀ (by positivity)
  unfold M
  split
  · next h =>
    rw [h]
    linarith
  · exact e.le.trans (one_le_pow₀ hb)

theorem Control.initial (c : u.Control K) (h : ContDiff ℝ ∞ (u.F 1))
    (r n : ℕ) : ∀ᶠ S : ℝ in atTop, u.Jets r S n := by
  change ∀ᶠ S : ℝ in atTop, ∀ i, 0 < i → i ≤ r → ∀ x,
    ‖iteratedFDeriv ℝ i (u.localF n x) 0‖ ≤ S^(i-1)
  simp only [← and_imp, ← Set.mem_Ioc]
  apply (eventually_all_finite (finite_Ioc 0 r)).mpr
  intro i hi
  by_cases hi1 : i = 1
  · subst i
    exact Eventually.of_forall fun S x => by simpa using u.local_one n x
  obtain ⟨L,b⟩ := (periodic_good ((u.smooth h n).continuous_iteratedFDeriv (finite_lt i).le)
    (jet_periodic (u.Ft n) hi.1)).2
  have hk := c.pos
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (K^(i+1)*L)] with S h1 h2
  intro x
  apply (c.toLocal h n x hi.1).trans
  have ip := hi.1
  exact (mul_le_mul_of_nonneg_left (b x) (by positivity)).trans
    (h2.trans (le_self_pow₀ h1 (by omega)))

end Action

theorem smaller_base {b : ℝ} (hb : 1 < b) (j : ℕ) : ∃ a : ℝ, 1 < a ∧ a^j < b := by
  have e : ∀ᶠ a : ℝ in 𝓝[>] (1:ℝ), a^j < b :=
    ((continuousAt_id.pow j).continuousWithinAt (gt_mem_nhds (by simpa using hb : (1:ℝ)^j < b)))
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and e).exists

namespace Action

variable {u : Action d} {K : ℝ}

theorem Control.grow (c : u.Control K) (h : ContDiff ℝ ∞ (u.F 1))
    {r : ℕ} {b : ℝ} (hb : 1 ≤ b) (hr : 3 ≤ b^(r-1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, ∀ n ≤ 2^k, u.Jets r (A*b^k) n := by
  have e : ∀ᶠ S : ℝ in atTop, ∀ i ∈ Ioc 0 r, ∀ n m, u.Jets r S n → u.Jets r S m →
      ∀ x, ‖iteratedFDeriv ℝ i (u.localF (n+m) x) 0‖ ≤ (S*b)^(i-1) :=
    (eventually_all_finite (finite_Ioc _ _)).mpr fun i hi => c.addJet h hb hr hi.1 hi.2
  obtain ⟨L,hL⟩ := eventually_atTop.1 e
  obtain ⟨A,hA,hL',h0,h1⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop L).and
    ((c.initial h r 0).and (c.initial h r 1)))).exists
  refine ⟨A,hA,?_⟩
  intro k
  induction k with
  | zero =>
    simp only [pow_zero,mul_one]
    intro n hn
    interval_cases n <;> assumption
  | succ k ih =>
    intro n hn i hi hi' x
    rw [pow_succ,← mul_assoc,show n = min n (2^k) + (n - 2^k) by omega]
    rw [pow_succ] at hn
    exact hL _ (hL'.trans (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hb)))
      i ⟨hi,hi'⟩ _ _ (ih _ (min_le_right _ _)) (ih _ (by omega)) x

theorem slow_scale {a b : ℝ} (ha : 0 < a) (hab : a < b) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, C*a^t ≤ b^t := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div ha).mpr hab)).eventually (eventually_ge_atTop C)] with t ht
  simpa [div_pow,le_div_iff₀ (pow_pos ha t)] using ht

theorem Control.slow (c : u.Control K) (h : ContDiff ℝ ∞ (u.F 1))
    (D : ℕ) (hj : 0 < j) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ t : ℕ in atTop, ∀ n ≤ (2^t)^D, ∀ x, ‖iteratedFDeriv ℝ j (u.F n) x‖ ≤ b^t := by
  obtain ⟨a,ha,hab⟩ := smaller_base hb (D*(j-1))
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop j).and
    ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually (eventually_ge_atTop 3))).exists
  obtain ⟨A,hA,hg⟩ := c.grow h ha.le (r:=r+1) hr'
  have hk := c.pos
  have ha' := zero_lt_one.trans ha
  filter_upwards [slow_scale (by positivity) hab (K^(j+1)*A^(j-1))] with t ht
  intro n hn x
  rw [← pow_mul] at hn
  apply (c.fromLocal h n x hj).trans
  apply (mul_le_mul_of_nonneg_left (hg _ _ hn j hj (by omega) x) (by positivity)).trans
  rw [mul_pow,← pow_mul,← mul_assoc, mul_assoc t, mul_comm t,pow_mul]
  exact ht

end Action

/-! ## Smooth extrapolation from slowly growing derivatives -/

section Extrapolate

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Fast (f : ℕ → E → F) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ᶠ t : ℕ in atTop, ∀ x, ‖f t x‖ ≤ a^t

def Slow (f : ℕ → E → F) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ b : ℝ, 1 < b →
    ∀ᶠ t : ℕ in atTop, ∀ x, ‖iteratedFDeriv ℝ j (f t) x‖ ≤ b^t

theorem Fast.D {f : ℕ → E → F} (h : Fast f)
    (hs : ∀ t, ContDiff ℝ ∞ (f t)) (hl : Slow f) :
    Fast (fun t => fderiv ℝ (f t)) := by
  obtain ⟨a,ha,ha',h⟩ := h
  obtain ⟨b,hab,hb'⟩ := exists_between ha'
  obtain ⟨c,hbc,hc'⟩ := exists_between hb'
  have hb := ha.trans hab
  have hc := hb.trans hbc
  let q := max (a/b) c
  have hq : 0 < q := hc.trans_le (le_max_right ..)
  have hq' : q < 1 := max_lt ((div_lt_one hb).mpr hab) hc'
  obtain ⟨r,hr,hr'⟩ := exists_between hq'
  refine ⟨r,hq.trans hr,hr',?_⟩
  filter_upwards [h, hl 2 (by decide) (c/b) ((one_lt_div hb).mpr hbc),
    Action.slow_scale hq hr 3] with t ha1 hc1 hq1
  intro x
  refine (interpolation ((hs t).differentiable (by simp))
    ((smoothD (hs t)).differentiable (by simp)) x
    (t:=b^t) (A:=2*a^t) (B:=(c/b)^t) (by positivity) (by positivity) (by positivity)
    (fun y _ => (norm_sub_le _ _).trans (by linarith [ha1 y,ha1 x])) ?_).trans ?_
  · intro y
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hc1 y
  · rw [mul_div_assoc,← div_pow,← mul_pow,div_mul_cancel₀ _ hb.ne']
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ a/b) (le_max_left (a/b) c) t,
      pow_le_pow_left₀ hc.le (le_max_right (a/b) c) t]

theorem fast_all (j : ℕ) {f : ℕ → E → F} (h : Fast f)
    (hs : ∀ t, ContDiff ℝ ∞ (f t)) (hl : Slow f) :
    Fast (fun t => iteratedFDeriv ℝ j (f t)) := by
  induction j generalizing F with
  | zero => simpa only [Fast,norm_iteratedFDeriv_zero] using h
  | succ j ih =>
    have e := ih (h.D hs hl) (fun t => smoothD (hs t)) (by
      intro i _ b hb
      simpa only [norm_iteratedFDeriv_fderiv] using hl (i+1) (by omega) b hb)
    simpa only [Fast,norm_iteratedFDeriv_fderiv] using e

theorem fast_series [CompleteSpace F] {f : ℕ → E → F} (h : Fast f)
    (hs : ∀ t, ContDiff ℝ ∞ (f t)) (hl : Slow f) :
    ContDiff ℝ ∞ fun x => ∑' t, f t x := by
  have he (j : ℕ) := fast_all j h hs hl
  unfold Fast at he
  choose q hq hq' h' using he
  apply contDiff_tsum_of_eventually (v:=fun j t => (q j)^t) hs
  · exact fun j _ => summable_geometric_of_lt_one (hq j).le (hq' j)
  · intro j _
    rw [Nat.cofinite_eq_atTop]
    exact h' j

end Extrapolate

section Extrapolate
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem extrapolate [CompleteSpace F] {f : ℕ → E → F} {g : E → F}
    (hs : ∀ t, ContDiff ℝ ∞ (f t)) (hl : Slow f)
    (h : Fast (fun t => f t - g)) : ContDiff ℝ ∞ g := by
  let u := fun t : ℕ => f (t+1) - f t
  have hu : ∀ t, ContDiff ℝ ∞ (u t) := fun t => (hs _).sub (hs _)
  have lu : Slow u := by
    intro j hj b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    have hap := zero_lt_one.trans ha
    have H := hl j hj a ha
    filter_upwards [H,(tendsto_add_atTop_nat 1).eventually H,
      Action.slow_scale hap ha' (a+1)] with t h0 h1 ht
    intro x
    unfold u
    rw [iteratedFDeriv_sub_apply ((hs _).of_le (finite_lt j).le).contDiffAt
      ((hs _).of_le (finite_lt j).le).contDiffAt]
    apply (norm_sub_le _ _).trans
    have e := h1 x
    rw [pow_succ] at e
    linarith [h0 x]
  obtain ⟨a,ha,ha',hh⟩ := h
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have bu : ∀ᶠ t : ℕ in atTop, ∀ x, ‖u t x‖ ≤ b^t := by
    filter_upwards [hh,(tendsto_add_atTop_nat 1).eventually hh,
      Action.slow_scale ha hb (a+1)] with t h0 h1 ht
    intro x
    have e := h1 x
    dsimp at e
    rw [pow_succ] at e
    have m := norm_sub_le_norm_sub_add_norm_sub (f (t+1) x) (g x) (f t x)
    rw [norm_sub_rev (g x)] at m
    exact m.trans (by simpa only [Pi.sub_apply] using
      (add_le_add e (h0 x)).trans (by rw [show a^t*a+a^t=(a+1)*a^t by ring];exact ht))
  have q := fast_series (f:=u) ⟨b,ha.trans hb,hb',bu⟩ hu lu
  suffices e : g = (fun x => ∑' t, u t x) + f 0 by rw [e]; exact q.add (hs _)
  ext x : 1
  have s : Summable fun t => u t x :=
    .of_norm_bounded_eventually (summable_geometric_of_lt_one (ha.trans hb).le hb')
      (by rw [Nat.cofinite_eq_atTop]; exact bu.mono fun _ h => h x)
  have lim : Tendsto (fun t => f t x) atTop (𝓝 (g x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) (hh.mono fun t h => h x) (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha'))
  have ts : HasSum (fun t => u t x) (g x - f 0 x) := by
    rw [s.hasSum_iff_tendsto_nat]
    simpa only [u,Pi.sub_apply,Finset.sum_range_sub (fun t => f t x)] using lim.sub (tendsto_const_nhds (x:=f 0 x))
  simp [ts.tsum_eq]

end Extrapolate

/-! ## Orbit averages -/

section Means
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mean (N : ℕ) (f : ℕ → E) : E := (N:ℝ)⁻¹ • ∑ n ∈ Finset.range N, f n

theorem mean_sub (N : ℕ) (f g : ℕ → E) :
    mean N f - mean N g = mean N (fun n => f n - g n) := by
  simp only [mean,Finset.sum_sub_distrib,smul_sub]

theorem mean_fixed {N : ℕ} (hN : 0 < N) (x : E) : mean N (fun _ => x) = x := by
  simp [mean,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (N:ℝ) ≠ 0)]

theorem mean_le {N : ℕ} (hN : 0 < N) {f : ℕ → E} {K : ℝ}
    (hf : ∀ n < N, ‖f n‖ ≤ K) : ‖mean N f‖ ≤ K := by
  rw [mean,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  simpa using (norm_sum_le_of_le (Finset.range N) (fun n hn => hf n (Finset.mem_range.mp hn)))

theorem mean_shift {N : ℕ} (hN : 0 < N) {f : ℕ → E} {K : ℝ}
    (q : ℕ) (hf : ∀ n < N+q, ‖f n‖ ≤ K) :
    ‖mean N (fun n => f (q+n)) - mean N f‖ ≤ 2*q*K/N := by
  have e : (∑ n ∈ Finset.range N, f (q+n)) - ∑ n ∈ Finset.range N, f n =
      (∑ n ∈ Finset.range q, f (N+n)) - ∑ n ∈ Finset.range q, f n := by
    have h := congrArg (fun k => ∑ n ∈ Finset.range k, f n) (Nat.add_comm q N)
    rw [Finset.sum_range_add,Finset.sum_range_add] at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, h,add_comm])
  rw [mean,mean,← smul_sub,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sub_le _ _).trans
  have a : ‖∑ n ∈ Finset.range q, f (N+n)‖ ≤ q*K := by
    simpa using norm_sum_le_of_le (Finset.range q) (f:=fun n => f (N+n))
      (fun n hn => hf (N+n) (Nat.add_lt_add_left (Finset.mem_range.mp hn) N))
  have b : ‖∑ n ∈ Finset.range q, f n‖ ≤ q*K := by
    simpa using norm_sum_le_of_le (Finset.range q)
      (fun n hn => hf n (by have := Finset.mem_range.mp hn; omega))
  linarith

end Means

namespace Action
variable (u : Action d)

def avg (N : ℕ) (x : R d) := mean N (fun n => u.F n x + -((n:ℝ) • u.a))
def av (N : ℕ) (x : R d) := u.avg N x + -(u.avg N 0)

def osc (N : ℕ) (x : R d) :=
  mean N (fun n => u.h (x+(n:ℝ) • u.a) - (x+(n:ℝ) • u.a))

theorem avg_osc {N : ℕ} (hN : 0 < N) (x : R d) :
    u.avg N x - u.H x = u.osc N (u.H x) := by
  unfold avg osc F
  conv_lhs => rhs; rw [← mean_fixed hN (u.H x)]
  rw [mean_sub]
  congr 1
  ext n : 1
  abel

theorem osc_lat (N : ℕ) (x : R d) (p : Z d) :
    u.osc N (x + lat p) = u.osc N x := by
  simp [osc,add_right_comm x (lat p),u.ht]

theorem osc_lat' (N : ℕ) (x : R d) (p : Z d) :
    u.osc N (x - lat p) = u.osc N x := by
  simpa using (u.osc_lat N (x-lat p) p).symm

variable {u : Action d} {K : ℝ}

theorem Control.osc_lip (c : u.Control K) {N : ℕ} (hN : 0 < N) (x y : R d) :
    ‖u.osc N y - u.osc N x‖ ≤ (K+1) * ‖y-x‖ := by
  rw [osc,osc,mean_sub]
  apply mean_le hN
  intro n _
  rw [sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  have h := c.liph (x + (n:ℝ) • u.a) (y + (n:ℝ) • u.a)
  rw [add_sub_add_right_eq_sub] at h ⊢
  linarith

theorem Control.osc_shift (c : u.Control K) {N : ℕ} (hN : 0 < N) (x : R d) (q : ℕ) :
    ‖u.osc N (x+(q:ℝ) • u.a) - u.osc N x‖ ≤ 2*q*K/N := by
  simpa only [Nat.cast_add,add_smul,add_assoc,osc] using
    mean_shift hN (f:=fun n => u.h (x+(n:ℝ) • u.a) - (x+(n:ℝ) • u.a))
      q (fun n _ => c.dis _)

theorem Control.rate (c : u.Control K) {D : ℕ} (net : Net u.a D) :
    ∀ᶠ L : ℕ in atTop, ∀ x,
      ‖u.av (L^(D+1)) x - (u.H x - u.H 0)‖ ≤ (3*K+1) / L := by
  filter_upwards [net,eventually_gt_atTop 0] with L b hl
  intro x
  have hp : 0 < (L:ℝ) := by positivity
  have hk := c.pos
  have hN : 0 < L^(D+1) := by positivity
  rw [av,← sub_eq_add_neg,sub_sub_sub_comm,u.avg_osc hN,u.avg_osc hN]
  obtain ⟨q,hq,p,he⟩ := b (u.H x - u.H 0)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (u.osc (L^(D+1)) (u.H 0+(q:ℝ) • u.a-lat p)) _).trans
  apply le_trans (b:=(K+1)*(L:ℝ)⁻¹ + 2*q*K/↑(L^(D+1)))
  · apply add_le_add
    · exact (c.osc_lip hN _ _).trans (by
        rw [norm_sub_rev,show u.H 0+(q:ℝ) • u.a-lat p-u.H x =
          (q:ℝ) • u.a - (u.H x - u.H 0) - lat p by abel]
        exact mul_le_mul_of_nonneg_left he.le (by positivity))
    · rw [u.osc_lat']
      exact c.osc_shift hN _ q
  · have ht : (q:ℝ) ≤ (L:ℝ)^D := by exact_mod_cast hq.le
    push_cast
    rw [pow_succ]
    field_simp
    nlinarith

end Action

namespace Action
variable (u : Action d)

theorem av_smooth (h : ContDiff ℝ ∞ (u.F 1)) (N : ℕ) : ContDiff ℝ ∞ (u.av N) := by
  exact ((ContDiff.sum (s:=Finset.range N)
    (f:=fun n x => u.F n x + -((n:ℝ) • u.a))
    (fun n _ => (u.smooth h n).add contDiff_const)).const_smul _).add contDiff_const

theorem av_diff (h : ContDiff ℝ ∞ (u.F 1)) (N : ℕ) (hj : 0 < j) (x : R d) :
    iteratedFDeriv ℝ j (u.av N) x =
      mean N (fun n => iteratedFDeriv ℝ j (u.F n) x) := by
  have hs (n : ℕ) : ContDiff ℝ j (fun z => u.F n z + -((n:ℝ) • u.a)) :=
    ((u.smooth h n).of_le (finite_lt j).le).add contDiff_const
  unfold av
  rw [plus_fixed hj]
  unfold avg mean
  rw [iteratedFDeriv_const_smul_apply'
    (ContDiff.sum (s:=Finset.range N) (fun n _ => hs n)).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun n _ => (hs n).contDiffAt)]
  simp only [mean,plus_fixed hj]

theorem invert {m : WithTop ℕ∞} (hf : ContDiff ℝ m u.H) : ContDiff ℝ m u.h := by
  let f : R d ≃ₜ R d := {
    toFun := u.H
    invFun := u.h
    left_inv := u.hH
    right_inv := u.Hh
    continuous_toFun := u.HC.continuous
    continuous_invFun := u.hC.continuous }
  let D (x : R d) : R d ≃L[ℝ] R d :=
    ContinuousLinearEquiv.equivOfInverse (u.B x) (u.A x) (u.AB' x) (u.BA' x)
  exact f.contDiff_symm (f₀':=D) u.HD hf

variable {u : Action d} {K : ℝ}

theorem Control.smoothH (c : u.Control K) (h : ContDiff ℝ ∞ (u.F 1))
    {D : ℕ} (net : Net u.a D) : ContDiff ℝ ∞ u.H := by
  let f (t : ℕ) := u.av ((2^t)^(D+1))
  have ht : Tendsto (fun t : ℕ => 2^t) atTop (atTop : Filter ℕ) :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have slow : Slow f := by
    intro j hj b hb
    filter_upwards [c.slow h (D+1) hj hb] with t h1
    intro x
    rw [show f t = u.av ((2^t)^(D+1)) from rfl,u.av_diff h _ hj]
    exact mean_le (by positivity) (fun n hn => h1 n hn.le x)
  have fast : Fast (fun t => f t - (fun x => u.H x - u.H 0)) := by
    refine ⟨3/4,by norm_num,by norm_num,?_⟩
    filter_upwards [ht.eventually (c.rate net),
      Action.slow_scale (a:=(2:ℝ)⁻¹) (by norm_num) (by norm_num : (2:ℝ)⁻¹ < 3/4)
        (3*K+1)] with t h1 h2
    intro x
    refine (h1 x).trans ?_
    simpa [div_eq_mul_inv] using h2
  have e := extrapolate (fun t => u.av_smooth h _) slow fast
  simpa using (e.add (contDiff_const (c:=u.H 0)))

end Action

/-- The smooth formulation of the original MathOverflow question. -/
theorem smooth (d : ℕ) (hd : 1 < d) (a : R d) (ha : IsDiophantine a)
    (h H : R d → R d) (hh : IsTorusC1DiffeoLift h H)
    (hg : ContDiff ℝ ∞ (fun x => h (fun i => H x i + a i))) :
    ContDiff ℝ ∞ h := by
  let u : Action d := ⟨a,h,H,hh⟩
  obtain ⟨K,c⟩ := u.control
  obtain ⟨D,net⟩ := has_net hd ha
  have hs : ContDiff ℝ ∞ (u.F 1) := by
    suffices u.F 1 = fun x => h (fun i => H x i + a i) by rw [this]; exact hg
    ext x : 1
    simp [u,Action.F]
    rfl
  exact u.invert (c.smoothH hs net)

/-! ## Complexification -/

open Metric
open scoped ENNReal

def cx : R d →L[ℝ] C d :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def re : C d →L[ℝ] R d :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

def im : C d →L[ℝ] R d :=
  ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)

theorem cx_apply (x : R d) (i : Fin d) : cx x i = ↑(x i) := rfl
theorem re_apply (x : C d) (i : Fin d) : re x i = (x i).re := rfl
theorem im_apply (x : C d) (i : Fin d) : im x i = (x i).im := rfl

theorem cx_norm (x : R d) : ‖cx x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      simpa [cx_apply] using norm_le_pi_norm x i
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      simpa [cx_apply] using norm_le_pi_norm (cx x) i

theorem re_norm (x : C d) : ‖re x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [re_apply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ i)

theorem im_norm (x : C d) : ‖im x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [im_apply,Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)

theorem re_cx (x : R d) : re (cx x) = x := by ext; simp [re_apply,cx_apply]
theorem im_cx (x : R d) : im (cx x) = 0 := by ext; simp [im_apply,cx_apply]
theorem cx_decomp (z : C d) : cx (re z) + Complex.I • cx (im z) = z := by
  ext i : 1
  simp [cx_apply,re_apply,im_apply,mul_comm Complex.I,Complex.re_add_im]

theorem cx_diff (z : C d) : ‖z - cx (re z)‖ = ‖im z‖ := by
  rw [show z - cx (re z) =
    Complex.I • cx (im z) from sub_eq_iff_eq_add.mpr ((cx_decomp z).symm.trans (add_comm _ _)),norm_smul,Complex.norm_I,one_mul,cx_norm]

theorem smul_cx (a : ℝ) (x : R d) : cx (a • x) = (a:ℂ) • cx x := by
  ext i
  simp [cx_apply]

def tube (d : ℕ) (r : ℝ) := {z : C d | ‖im z‖ < r}

theorem tube_open (r : ℝ) : IsOpen (tube d r) :=
  isOpen_lt im.continuous.norm continuous_const

theorem tube_convex (r : ℝ) : Convex ℝ (tube d r) := by
  simpa [tube,Set.preimage,Metric.ball] using
    (convex_ball (0 : R d) r).linear_preimage (im (d:=d)).toLinearMap

theorem tube_real {r : ℝ} (hr : 0 < r) (x : R d) : cx x ∈ tube d r := by
  simpa [tube,im_cx]

theorem tube_add {r s : ℝ} {z : C d} (hz : z ∈ tube d r) {w : C d} (hw : ‖w-z‖ ≤ s) :
    w ∈ tube d (r+s) := by
  change ‖im w‖ < r+s
  change ‖im z‖ < r at hz
  have hh := (im_norm (w-z)).trans hw
  rw [map_sub] at hh
  linarith [norm_le_norm_sub_add (im w) (im z)]

def extendSeries (p : FormalMultilinearSeries ℝ (R d) (R d)) :
    FormalMultilinearSeries ℂ (C d) (C d) :=
  fun n => ∑ k : Fin n → Fin d,
    (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (cx (p n (fun i => Pi.basisFun ℝ _ (k i))))).compContinuousLinearMap (fun i => ContinuousLinearMap.proj (k i))

theorem extend_apply (p : FormalMultilinearSeries ℝ (R d) (R d)) (n : ℕ) (v : Fin n → C d) :
    extendSeries p n v = ∑ k : Fin n → Fin d,
      (∏ i, v i (k i)) • cx (p n (fun i => Pi.basisFun ℝ _ (k i))) := by
  simp [extendSeries,ContinuousMultilinearMap.sum_apply]

theorem extend_real (p : FormalMultilinearSeries ℝ (R d) (R d)) (n : ℕ) (v : Fin n → R d) :
    extendSeries p n (fun i => cx (v i)) = cx (p n v) := by
  have e (i) : ∑ k, v i k • Pi.basisFun ℝ (Fin d) k = v i := by
    simpa using (Pi.basisFun ℝ (Fin d)).sum_repr (v i)
  have h := (p n).map_sum (α:=fun _ => Fin d) (fun i k => v i k • Pi.basisFun ℝ (Fin d) k)
  simp only [e,ContinuousMultilinearMap.map_smul_univ] at h
  rw [extend_apply,h,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_cx,Complex.ofReal_prod];rfl

theorem extend_norm (p : FormalMultilinearSeries ℝ (R d) (R d)) (n : ℕ) :
    ‖extendSeries p n‖ ≤ (d:ℝ)^n * ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [extend_apply,mul_assoc]
  apply le_trans (b:=(∑ _k : Fin n → Fin d, ‖p n‖ * ∏ i, ‖v i‖))
  · apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul,cx_norm,norm_prod,mul_comm]
    apply mul_le_mul _ (Finset.prod_le_prod (fun i _ => norm_nonneg _)
      (fun i _ => norm_le_pi_norm _ _)) (by positivity) (norm_nonneg _)
    have hb (i : Fin n) : ‖Pi.basisFun ℝ (Fin d) (k i)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro l
      simp [Pi.basisFun_apply,Pi.single_apply]
      split <;> simp
    simpa using (p n).le_opNorm_mul_prod_of_le hb
  · simp [Fintype.card_fun]

open scoped NNReal

theorem radius_pos_of_est {𝕜 E F : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p : FormalMultilinearSeries 𝕜 E F} {B K : ℝ} (hk : 0 < K)
    (h : ∀ᶠ n in atTop, ‖p n‖ ≤ B*K^n) : 0 < p.radius := by
  let r : ℝ≥0 := ⟨K⁻¹,by positivity⟩
  have hr : 0 < r := by exact inv_pos.mpr hk
  apply lt_of_lt_of_le (ENNReal.coe_pos.mpr hr)
  apply p.le_radius_of_eventually_le B
  filter_upwards [h] with n hn
  change ‖p n‖*K⁻¹^n ≤ B
  rw [inv_pow,← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact hn

def Patch (f : R d → R d) (x : R d) (r : ℝ) : Prop :=
  ∃ g : C d → C d, AnalyticOnNhd ℂ g (ball (cx x) r) ∧
    ∀ y ∈ ball x r, g (cx y) = cx (f y)

theorem local_patch {f : R d → R d} {x : R d} (hf : AnalyticAt ℝ f x) :
    ∃ r : ℝ, 0 < r ∧ Patch f x r := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨B,K,hB,hK,h⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  let q := extendSeries p
  have hq : 0 < q.radius := by
    refine radius_pos_of_est (B:=B) (K:=((d:ℝ)+1)*K) (by positivity) ?_
    refine Eventually.of_forall fun n => (extend_norm p n).trans ?_
    rw [mul_pow,← mul_assoc, mul_comm B]
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (h n)
      (norm_nonneg _) (by positivity)
  let g := fun z => q.sum (z - cx x)
  have hg : AnalyticAt ℂ g (cx x) := by
    have ht : AnalyticAt ℂ q.sum (cx x - cx x) := by
      rw [sub_self]
      exact (q.hasFPowerSeriesOnBall hq).hasFPowerSeriesAt.analyticAt
    exact ht.comp (f:=fun z => z - cx x) (analyticAt_id.sub analyticAt_const)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  obtain ⟨s,hs',ht⟩ := Metric.eventually_nhds_iff_ball.mp hp.eventually_hasSum_sub
  refine ⟨min r s,by positivity,g,fun z hz => hs z (ball_subset_ball (min_le_left _ _) hz),?_⟩
  intro y hy
  have H := (ht y (ball_subset_ball (min_le_right _ _) hy)).map (cx (d:=d)) cx.continuous
  unfold g q FormalMultilinearSeries.sum
  rw [← map_sub]
  simp only [extend_real]
  exact H.tsum_eq

theorem patch_shift {f : R d → R d} {x y : R d} {r s : ℝ}
    (h : Patch f x r) (hxy : dist y x + s ≤ r) : Patch f y s := by
  obtain ⟨g,hg,hh⟩ := h
  have e : dist (cx y) (cx x) + s ≤ r := by
    simpa only [dist_eq_norm,← map_sub,cx_norm] using hxy
  refine ⟨g,hg.mono (ball_subset_ball' (by linarith : s + dist (cx y) (cx x) ≤ r)),fun z hz => hh z (ball_subset_ball' (by linarith : s + dist y x ≤ r) hz)⟩

theorem compact_scale {X : Type} [MetricSpace X] {s : Set X} (hs : IsCompact s)
    {p : X → ℝ → Prop} (small : ∀ x r t, t ≤ r → p x r → p x t)
    (h : ∀ x ∈ s, ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, p y r) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, p x r := by
  refine hs.induction_on (p:=fun t => ∃ r : ℝ, 0 < r ∧ ∀ x ∈ t, p x r)
    ⟨1,by simp⟩ ?_ ?_ ?_
  · rintro _ _ h ⟨r,hr,hp⟩
    exact ⟨r,hr,fun x hx => hp x (h hx)⟩
  · rintro _ _ ⟨r,hr,hp⟩ ⟨t,ht,hq⟩
    refine ⟨min r t,by positivity,fun x hx => ?_⟩
    exact hx.elim (fun e => small _ _ _ (min_le_left _ _) (hp x e))
      (fun e => small _ _ _ (min_le_right _ _) (hq x e))
  · intro x hx
    obtain ⟨r,hr,hp⟩ := h x hx
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hp,r,hr,fun _ e => e⟩

theorem global_patch {f : R d → R d} (hf : ContDiff ℝ ⊤ f)
    (hp : ∀ x p, f (x+lat p) = f x + lat p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, Patch f x r := by
  obtain ⟨r,hr,h⟩ := compact_scale (isCompact_closedBall (0 : R d) 1) (p:=Patch f)
    (fun x r t ht h => patch_shift h (by simpa)) (by
      intro x _
      obtain ⟨r,hr,h⟩ := local_patch (hf.analyticOnNhd (s:=univ) x (mem_univ _))
      refine ⟨r/2,by positivity,?_⟩
      filter_upwards [ball_mem_nhds x (show 0 < r/2 by positivity)] with y hy
      exact patch_shift h (by rw [mem_ball] at hy;linarith))
  refine ⟨r,hr,fun x => ?_⟩
  obtain ⟨p,b⟩ := reduce_lattice x
  obtain ⟨g,hg,he⟩ := h (x - lat p) (by simpa)
  refine ⟨fun z => g (z - cx (lat p)) + cx (lat p),?_,?_⟩
  · intro z hz
    have m : z - cx (lat p) ∈ ball (cx (x-lat p)) r := by simpa [map_sub]
    exact ((hg _ m).comp (f:=fun w => w - cx (lat p))
      (analyticAt_id.sub analyticAt_const)).add analyticAt_const
  · intro y hy
    dsimp only
    rw [← map_sub,he _ (by simpa),← map_add,← hp,sub_add_cancel]

theorem identity {s : Set (C d)} (hs : IsOpen s) (hc : Convex ℝ s)
    {f g : C d → C d} (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (he : ∀ x : R d, cx x ∈ s → f (cx x) = g (cx x)) {z : C d} (hz : z ∈ s)
    (hr : cx (re z) ∈ s) : f z = g z := by
  let l (t : ℂ) := cx (re z) + t • cx (im z)
  have al (t : ℂ) : AnalyticAt ℂ l t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let U := l ⁻¹' s
  have hu : Convex ℝ U := by
    intro a ha b hb y w hy hw hw'
    change cx (re z) + (y • a + w • b) • cx (im z) ∈ s
    rw [show cx (re z) + (y • a + w • b) • cx (im z) =
      y • l a + w • l b by
      unfold l
      rw [smul_add,smul_add,add_smul,smul_assoc,smul_assoc,add_add_add_comm,
        ← add_smul,hw',one_smul]]
    exact hc ha hb hy hw hw'
  have h0 : (0:ℂ) ∈ U := by simpa [U,l]
  have hI : Complex.I ∈ U := by simpa [U,l,cx_decomp]
  have F : AnalyticOnNhd ℂ (f ∘ l) U := fun t ht => (hf _ ht).comp (al t)
  have G : AnalyticOnNhd ℂ (g ∘ l) U := fun t ht => (hg _ ht).comp (al t)
  suffices e : ∃ᶠ t in 𝓝[≠] (0:ℂ), (f ∘ l) t = (g ∘ l) t by
    simpa [l,cx_decomp] using F.eqOn_of_preconnected_of_frequently_eq G
      hu.isPreconnected h0 e hI
  have t : Tendsto (fun a : ℝ => (a:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt (x:=(0:ℝ)) (s:={0}ᶜ)).tendsto_nhdsWithin
        (t:={((0:ℝ):ℂ)}ᶜ) (by simp [MapsTo])
  intro n
  have hn : ∀ᶠ a : ℝ in 𝓝[≠] (0:ℝ), l a ∈ s :=
    ((al 0).continuousAt.tendsto.comp (t.mono_right nhdsWithin_le_nhds)).eventually (hs.mem_nhds h0)
  obtain ⟨a,b,c⟩ := (hn.and (t.eventually n)).exists
  apply c
  have e : l a = cx (re z + a • im z) := by simp [l,smul_cx]
  rw [e] at b
  simp only [Function.comp_apply,e,he _ b]

theorem in_patch (x : R d) {z : C d} {r : ℝ} (h : z ∈ ball (cx x) r) :
    cx (re z) ∈ ball (cx x) r := by
  rw [mem_ball,dist_eq_norm,← map_sub,cx_norm]
  have hh := re_norm (z - cx x)
  rw [map_sub,re_cx] at hh
  exact hh.trans_lt (mem_ball_iff_norm.mp h)

theorem glue {f : R d → R d} {r : ℝ} (hr : 0 < r) (hp : ∀ x, Patch f x r) :
    ∃ G : C d → C d, AnalyticOnNhd ℂ G (tube d r) ∧ ∀ x, G (cx x) = cx (f x) := by
  unfold Patch at hp
  choose g hg hr' using hp
  let G (z : C d) := g (re z) z
  refine ⟨G,?_,fun x => by simp [G,re_cx,hr' x x (mem_ball_self hr)]⟩
  have e (x y : R d) (h : cx y ∈ ball (cx x) r) : g x (cx y) = cx (f y) :=
    hr' x y (by simpa only [mem_ball,dist_eq_norm,← map_sub,cx_norm] using h)
  have b (z : C d) (hz : z ∈ tube d r) : z ∈ ball (cx (re z)) r := by
    rwa [mem_ball,dist_eq_norm,cx_diff]
  intro z hz
  apply (hg _ _ (b _ hz)).congr
  filter_upwards [isOpen_ball.mem_nhds (b z hz),(tube_open r).mem_nhds hz] with w hw hw'
  exact identity (isOpen_ball.inter isOpen_ball)
    ((convex_ball _ _).inter (convex_ball _ _))
    ((hg (re z)).mono inter_subset_left) ((hg (re w)).mono inter_subset_right)
    (fun y hy => (e _ y hy.1).trans (e _ y hy.2).symm)
    ⟨hw,b w hw'⟩ ⟨in_patch _ hw,mem_ball_self hr⟩

structure Ext (u : Action d) where
  G : C d → C d
  r : ℝ
  pos : 0 < r
  holo : AnalyticOnNhd ℂ G (tube d r)
  real : ∀ x, G (cx x) = cx (u.F 1 x)
  shift : ∀ z p, G (z + cx (lat p)) = G z + cx (lat p)

theorem complexify {u : Action d} (h : ContDiff ℝ ⊤ (u.F 1)) :
    Nonempty (Ext u) := by
  classical
  obtain ⟨r,hr,hp⟩ := global_patch h (u.Ft 1)
  obtain ⟨G,hg,he⟩ := glue hr hp
  let H (z : C d) := if z ∈ tube d r then G z else z
  refine ⟨H,r,hr,?_,fun x => by simp [H,tube_real hr,he],?_⟩
  · exact hg.congr (tube_open _) (fun z hz => by simp [H,hz])
  · intro z p
    have e (w : C d) : w + cx (lat p) ∈ tube d r ↔ w ∈ tube d r := by
      simp [tube,im_cx]
    unfold H
    rw [e]
    split
    · next hz =>
      have a : AnalyticOnNhd ℂ (fun w => G (w+cx (lat p))) (tube d r) :=
        fun w hw => (hg _ ((e w).mpr hw)).comp (f:=fun y => y + cx (lat p))
          (analyticAt_id.add analyticAt_const)
      have b : AnalyticOnNhd ℂ (fun w => G w + cx (lat p)) (tube d r) :=
        fun w hw => (hg w hw).add analyticAt_const
      exact identity (tube_open _) (tube_convex _) a b (fun x _ => by
        simp only [← map_add,he,u.Ft]) hz (tube_real hr _)
    · rfl

abbrev EndC (d : ℕ) := C d →L[ℂ] C d

theorem restrictD {f : R d → R d} {g : C d → C d}
    (e : ∀ x, g (cx x) = cx (f x)) (x : R d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℂ g (cx x)) (v : R d) :
    fderiv ℂ g (cx x) (cx v) = cx (fderiv ℝ f x v) := by
  have a := ((hg.hasFDerivAt.restrictScalars ℝ).comp x cx.hasFDerivAt).fderiv
  rw [show g ∘ cx = cx ∘ f from funext e,
    (cx.hasFDerivAt.comp x hf.hasFDerivAt).fderiv] at a
  exact (DFunLike.congr_fun a v).symm

theorem ctest {A : EndC d} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v : R d, ‖v‖ ≤ 1 → ‖A (cx v)‖ ≤ b) : ‖A‖ ≤ 2*b := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
  rw [← cx_decomp z,map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  linarith [h (re z) ((re_norm _).trans hz.le),h (im z) ((im_norm _).trans hz.le)]

theorem crestrict {A : EndC d} {B : R d →L[ℝ] R d}
    (h : ∀ v, A (cx v) = cx (B v)) : ‖A‖ ≤ 2*‖B‖ := by
  apply ctest (norm_nonneg _)
  intro v hv
  rw [h,cx_norm]
  exact (B.le_opNorm _).trans (mul_le_of_le_one_right (by positivity) hv)

namespace Ext
variable {u : Action d} (e : Ext u)

def T (n : ℕ) := e.G^[n]
def D (n : ℕ) := fderiv ℂ (e.T n)

theorem zero : e.T 0 = id := rfl
theorem one : e.T 1 = e.G := rfl
theorem add (n m : ℕ) : e.T (n+m) = e.T n ∘ e.T m := Function.iterate_add _ _ _
theorem add_apply (n m : ℕ) (z : C d) : e.T (n+m) z = e.T n (e.T m z) :=
  congrFun (e.add n m) z

theorem Treal (n : ℕ) (x : R d) : e.T n (cx x) = cx (u.F n x) := by
  induction n generalizing x with
  | zero => simp [e.zero,u.F0]
  | succ n ih => rw [e.add_apply,e.one,e.real,ih,u.Fadd];rfl

theorem Tshift (n : ℕ) (z : C d) (p : Z d) :
    e.T n (z + cx (lat p)) = e.T n z + cx (lat p) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [e.add_apply,e.one,e.shift,ih,e.add_apply,e.one]

theorem Tsub (n : ℕ) (z : C d) (p : Z d) :
    e.T n (z - cx (lat p)) = e.T n z - cx (lat p) := by
  simpa using congrArg (fun w => w - cx (lat p)) (e.Tshift n (z - cx (lat p)) p).symm

theorem analytic_real (n : ℕ) (x : R d) : AnalyticAt ℂ (e.T n) (cx x) := by
  induction n generalizing x with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [e.add]
    apply AnalyticAt.comp _ (e.holo _ (tube_real e.pos x))
    rw [e.real]
    exact ih _

theorem Dreal (n : ℕ) (x v : R d) :
    e.D n (cx x) (cx v) = cx (fderiv ℝ (u.F n) x v) :=
  restrictD (e.Treal n) x (u.FD _ _).differentiableAt (e.analytic_real n x).differentiableAt v

theorem Dshift (n : ℕ) (z : C d) (p : Z d) :
    e.D n (z+cx (lat p)) = e.D n z := by
  ext v : 1
  have b : iteratedFDeriv ℂ 1 (e.T n) (z+cx (lat p)) =
      iteratedFDeriv ℂ 1 (e.T n) z := by
    rw [← iteratedFDeriv_comp_add_right]
    simp only [e.Tshift,iteratedFDeriv_succ_eq_comp_right,fderiv_add_const]
  simpa only [D,iteratedFDeriv_one_apply] using congrArg (fun k => k (fun _ => v)) b

end Ext

/-! ## Propagation of smallness, with a fixed loss in width -/

section Disk
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem maps_disk {f : ℂ → E} {B : ℝ}
    (h : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ B) :
    MapsTo f (ball (0:ℂ) 1) (closedBall (f 0) (2*B)) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [h z hz,h 0 (mem_ball_self zero_lt_one)])

theorem disk_diff {f : ℂ → E} {B : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0:ℂ) 1))
    (h : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z - f 0‖ ≤ 2*B*‖z‖ := by
  simpa [dist_eq_norm] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hf
    (maps_disk h) (z:=z) (by simpa)

theorem disk_aux (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℂ → E, DifferentiableOn ℂ f (ball (0:ℂ) 1) →
      (∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ B) → (∀ x : ℝ, |x| < 1 → ‖f x‖ ≤ δ) →
      ∀ z : ℂ, ‖z‖ ≤ 1/8 → ‖f z‖ ≤ B*(1/2:ℝ)^k := by
  induction k generalizing B with
  | zero =>
    exact ⟨1,zero_lt_one,fun f _ h _ z hz => by simpa using h z (by rw [mem_ball,dist_zero_right];linarith)⟩
  | succ k ih =>
    obtain ⟨a,ha,h⟩ := ih (B:=2*B) (by positivity)
    let t := min (1/2) (a/(16*B))
    have ht : 0 < t := by unfold t; positivity
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1)
    have ht2 : t*(16*B) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    let δ := min (a*t/4) (B*(1/2:ℝ)^k/4)
    have hd : 0 < δ := by unfold δ; positivity
    refine ⟨δ,hd,?_⟩
    intro f hf hb he z hz
    let g := dslope f 0
    have hg : DifferentiableOn ℂ g (ball (0:ℂ) 1) :=
      (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr hf
    have bg : ∀ w ∈ ball (0:ℂ) 1, ‖g w‖ ≤ 2*B := fun w hw => by
      simpa [g] using Complex.norm_dslope_le_div_of_mapsTo_ball hf (maps_disk hb) hw
    have h0 := he 0 (by norm_num)
    rw [Complex.ofReal_zero] at h0
    have hsub (w : ℂ) : ‖w‖ * ‖g w‖ = ‖f w - f 0‖ := by
      rw [← norm_smul]
      simpa [g] using congrArg norm (sub_smul_dslope f 0 w)
    have near (x : ℝ) (hx : |x| < 1) (hx' : t ≤ |x|) : ‖g x‖ ≤ a/2 := by
      have m := (hsub x).trans_le (norm_sub_le _ _)
      rw [Complex.norm_real,Real.norm_eq_abs] at m
      apply (mul_le_mul_iff_right₀ ht).mp
      linarith [he x hx,mul_le_mul_of_nonneg_right hx' (norm_nonneg (g x)),
        show δ ≤ a*t/4 from min_le_left ..]
    have eg (x : ℝ) (hx : |x| < 1) : ‖g x‖ ≤ a := by
      rcases le_total t |x| with h'|h'
      · exact (near x hx h').trans (by linarith)
      have h1 := near t (by rwa [abs_of_pos ht]) (abs_of_pos ht).ge
      have h2 := disk_diff hg bg (z:=x) (by simpa)
      have h3 := disk_diff hg bg (z:=t) (by simpa [abs_of_pos ht])
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at h2 h3
      linarith [norm_le_norm_sub_add (g x) (g 0),norm_sub_rev (g 0) (g t),
        norm_le_norm_sub_add (g 0) (g t),mul_le_mul_of_nonneg_left h' hB.le]
    have d := mul_le_mul hz (h g hg bg eg z hz) (norm_nonneg _) (by norm_num)
    rw [hsub] at d
    rw [pow_succ]
    linarith [norm_le_norm_sub_add (f z) (f 0),show δ ≤ B*(1/2:ℝ)^k/4 from min_le_right ..]
end Disk

namespace Ext
variable {u : Action d} (e : Ext u)

def Band (N : ℕ) (r B : ℝ) : Prop :=
  ∀ n ≤ N, ∀ z ∈ tube d r, AnalyticAt ℂ (e.T n) z ∧ ‖e.D n z‖ ≤ B

def Close (N : ℕ) (r ε : ℝ) : Prop :=
  ∀ n ≤ N, ∀ z ∈ tube d r, ‖e.D n z - e.D n (cx (re z))‖ ≤ ε

variable {K B r ε : ℝ} {N : ℕ}

theorem Dbound (c : u.Control K) (n : ℕ) (x : R d) : ‖e.D n (cx x)‖ ≤ 2*(K*K) :=
  (crestrict (e.Dreal n x)).trans (mul_le_mul_of_nonneg_left (c.DF _ _) (by norm_num))

theorem equi (c : u.Control K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n x y, ‖y-x‖ < δ →
      ‖e.D n (cx y) - e.D n (cx x)‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := c.equi (half_pos he)
  refine ⟨δ,hδ,fun n x y hxy => ?_⟩
  have b := crestrict (A:=e.D n (cx y) - e.D n (cx x))
    (B:=fderiv ℝ (u.F n) y - fderiv ℝ (u.F n) x) (fun v => by
      simp only [ContinuousLinearMap.sub_apply,e.Dreal,map_sub])
  exact b.trans (by linarith [h n x y hxy])

variable {e : Ext u}

theorem Band.lip (h : e.Band N r B) (n : ℕ) (hn : n ≤ N)
    {x y : C d} (hx : x ∈ tube d r) (hy : y ∈ tube d r) :
    ‖e.T n y - e.T n x‖ ≤ B*‖y-x‖ :=
  (tube_convex _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h n hn z hz).1.differentiableAt) (fun z hz => (h n hn z hz).2) hx hy

theorem Band.Dholo (h : e.Band N r B) (n : ℕ) (hn : n ≤ N) :
    AnalyticOnNhd ℂ (e.D n) (tube d r) :=
  fun z hz => (h n hn z hz).1.fderiv

theorem tube_mono {s : ℝ} (h : r ≤ s) : tube d r ⊆ tube d s :=
  fun _ hz => lt_of_lt_of_le hz h

theorem Band.mono {M : ℕ} {s A : ℝ} (h : e.Band N r B)
    (hm : M ≤ N) (hs : s ≤ r) (ha : B ≤ A) : e.Band M s A := by
  intro n hn z hz
  obtain ⟨p,q⟩ := h n (hn.trans hm) z (tube_mono hs hz)
  exact ⟨p,q.trans ha⟩

theorem Close.mono {M : ℕ} {s δ : ℝ} (h : e.Close N r ε)
    (hm : M ≤ N) (hs : s ≤ r) (ha : ε ≤ δ) : e.Close M s δ :=
  fun n hn z hz => (h n (hn.trans hm) z (tube_mono hs hz)).trans ha

end Ext

namespace Ext
variable {u : Action d} (e : Ext u) {K B ε : ℝ}

theorem improve (c : u.Control K) (hB : 0 < B) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℝ}, 0 < r → r ≤ δ → ∀ {N : ℕ},
    e.Band N r B → e.Close N (r/8) ε := by
  obtain ⟨k,hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*B)).eventually
      (gt_mem_nhds (by simpa using he : 2*B*0 < ε))).exists
  obtain ⟨a,ha,h⟩ := disk_aux (E:=EndC d) k (B:=2*B) (by positivity)
  obtain ⟨δ,hδ,hh⟩ := e.equi c ha
  refine ⟨δ,hδ,?_⟩
  intro r hr hr' N band n hn z hz
  let v := (8:ℝ) • im z
  have hv : ‖v‖ < r := by
    change ‖im z‖ < r/8 at hz
    simp only [v,norm_smul,Real.norm_ofNat]
    linarith
  let l (w : ℂ) := cx (re z) + w • cx v
  let f (w : ℂ) := e.D n (l w) - e.D n (cx (re z))
  have hl (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : l w ∈ tube d r := by
    rw [mem_ball,dist_zero_right] at hw
    change ‖im (cx (re z) + w • cx v)‖ < r
    rw [map_add,im_cx,zero_add]
    apply (im_norm _).trans_lt
    rw [norm_smul,cx_norm]
    exact (mul_le_of_le_one_left (by positivity) hw.le).trans_lt hv
  have hf : DifferentiableOn ℂ f (ball (0:ℂ) 1) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    exact (((band.Dholo n hn _ (hl w hw)).differentiableAt.comp w
      (show DifferentiableAt ℂ l w by unfold l;fun_prop))).sub_const _
  have bf (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : ‖f w‖ ≤ 2*B := by
    apply (norm_sub_le _ _).trans
    linarith [(band n hn _ (hl w hw)).2,(band n hn _ (tube_real hr (re z))).2]
  have hreal (x : ℝ) (hx : |x| < 1) : ‖f x‖ ≤ a := by
    unfold f l
    rw [← smul_cx,← map_add]
    apply hh
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (by positivity) hx.le).trans_lt (hv.trans_le hr')
  have hm := (h f hf bf hreal (Complex.I/8) (by simp [norm_div])).trans (show
    2*B*(1/2:ℝ)^k < ε from hk).le
  have el : l (Complex.I/8) = z := by
    unfold l v
    rw [smul_cx,smul_smul]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num : (8:ℂ) ≠ 0),cx_decomp]
  simpa only [f,el] using hm

end Ext

namespace Ext
variable {u : Action d} (e : Ext u) {K B ε : ℝ}

theorem Dadd {m n : ℕ} {z : C d} (h : AnalyticAt ℂ (e.T m) z)
    (g : AnalyticAt ℂ (e.T n) (e.T m z)) :
    e.D (n+m) z = (e.D n (e.T m z)).comp (e.D m z) := by
  unfold D
  rw [e.add, fderiv_comp _ g.differentiableAt h.differentiableAt]

theorem Dadd_real (m n : ℕ) (x : R d) :
    e.D (n+m) (cx x) = (e.D n (cx (u.F m x))).comp (e.D m (cx x)) := by
  rw [e.Dadd (e.analytic_real m x) (by rw [e.Treal];exact e.analytic_real n _),e.Treal]

theorem blocks (c : u.Control K) (hB : 2*(K*K)+1 ≤ B) (p : ℕ)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℝ}, 0 < r → r ≤ δ → ∀ {N : ℕ},
    e.Band N r B → e.Close N r δ →
      e.Band (p*N) (r/B) B ∧ e.Close (p*N) (r/B) ε := by
  have B1 : 1 ≤ B := by nlinarith
  have hbp := zero_lt_one.trans_le B1
  induction p generalizing ε with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro r hr _ N _ _
    simp only [zero_mul,Band,Close,Nat.le_zero,forall_eq,e.zero,D,fderiv_id,sub_self,norm_zero]
    exact ⟨fun _ _ => ⟨analyticAt_id,ContinuousLinearMap.norm_id_le.trans B1⟩,fun _ _ => he.le⟩
  | succ p ih =>
    let a := min 1 ε / (3*B)
    have ha : 0 < a := by unfold a;positivity
    obtain ⟨δ,hδ,h⟩ := ih ha
    obtain ⟨b,hb,hb'⟩ := e.equi c ha
    refine ⟨min δ (min a b),by positivity,?_⟩
    intro r hr hr' N band close
    have hδ' := (le_min_iff.mp hr').1
    have hb'' := (le_min_iff.mp (le_min_iff.mp hr').2).2
    obtain ⟨bd,cl⟩ := h hr hδ' band (close.mono le_rfl le_rfl (min_le_left ..))
    have H (k : ℕ) (hk : k ≤ (p+1)*N) (z : C d) (hz : z ∈ tube d (r/B)) :
        AnalyticAt ℂ (e.T k) z ∧ ‖e.D k z - e.D k (cx (re z))‖ ≤ min 1 ε := by
      let n := min k N
      let m := k - N
      have kn : n ≤ N := min_le_right _ _
      have km : m ≤ p*N := by unfold m; rw [add_mul,one_mul] at hk;omega
      have ke : k = n+m := by unfold n m; omega
      have hm := bd m km z hz
      have hx := tube_real (div_pos hr hbp) (re z)
      have hy : ‖e.T m z - cx (u.F m (re z))‖ < r := by
        rw [← e.Treal]
        apply (bd.lip m km hx hz).trans_lt
        rw [cx_diff,mul_comm]
        exact (lt_div_iff₀ hbp).mp hz
      have hw : e.T m z ∈ tube d r := by
        have i := (im_norm _).trans_lt hy
        rwa [map_sub,im_cx,sub_zero] at i
      have hn := band n kn _ hw
      have dis : ‖e.D n (e.T m z) - e.D n (cx (u.F m (re z)))‖ ≤ 2*a := by
        apply (norm_sub_le_norm_sub_add_norm_sub _ (e.D n (cx (re (e.T m z)))) _).trans
        rw [two_mul]
        apply add_le_add ((close n kn _ hw).trans ((min_le_right ..).trans (min_le_left ..)))
        apply hb'
        have i := (re_norm _).trans_lt (hy.trans_le hb'')
        rwa [map_sub,re_cx] at i
      rw [ke,e.Dadd hm.1 hn.1,e.Dadd_real,e.add]
      refine ⟨hn.1.comp hm.1,?_⟩
      apply (norm_sub_le_norm_sub_add_norm_sub _
        ((e.D n (cx (u.F m (re z)))).comp (e.D m z)) _).trans
      rw [← ContinuousLinearMap.sub_comp,← ContinuousLinearMap.comp_sub]
      apply (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul dis hm.2 (norm_nonneg _) (by positivity)))
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (band n kn _ (tube_real hr _)).2 (cl m km _ hz) (norm_nonneg _) hbp.le))).trans
      unfold a
      field_simp
      linarith
    refine ⟨fun k hk z hz => ⟨(H k hk z hz).1,?_⟩,fun k hk z hz =>
      (H k hk z hz).2.trans (min_le_right ..)⟩
    exact (norm_le_norm_sub_add _ (e.D k (cx (re z)))).trans (by
      linarith [(H k hk z hz).2.trans (min_le_left ..),e.Dbound c k (re z)])

end Ext

namespace Ext
variable {u : Action d} (e : Ext u) {K B ε : ℝ}

theorem basic (c : u.Control K) (hB : 2*(K*K)+1 ≤ B) :
    ∃ s : ℝ, 0 < s ∧ e.Band 1 s B := by
  have B1 : 1 ≤ B := by nlinarith
  let p (x : R d) (s : ℝ) := ∀ z : C d, ‖z - cx x‖ < s → ‖e.D 1 z‖ ≤ B
  obtain ⟨s,hs,h⟩ := compact_scale (isCompact_closedBall (0 : R d) 1) (p:=p)
    (fun x r t ht h z hz => h z (hz.trans_le ht)) (by
      intro x _
      have hh : ‖e.D 1 (cx x)‖ < B := by linarith [e.Dbound c 1 x]
      have a : ContinuousAt (e.D 1) (cx x) := (e.analytic_real 1 x).fderiv.continuousAt
      obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (a.norm.eventually (gt_mem_nhds hh))
      refine ⟨r/2,by positivity,?_⟩
      filter_upwards [ball_mem_nhds x (show 0 < r/2 by positivity)] with y hy
      intro z hz
      apply le_of_lt
      apply h
      rw [mem_ball_iff_norm]
      rw [mem_ball_iff_norm] at hy
      apply (norm_sub_le_norm_sub_add_norm_sub _ (cx y) _).trans_lt
      rw [← map_sub,cx_norm]
      linarith)
  have er := e.pos
  refine ⟨min s e.r,by positivity,?_⟩
  intro n hn z hz
  interval_cases n
  · exact ⟨analyticAt_id,by rw [D,e.zero,fderiv_id];exact ContinuousLinearMap.norm_id_le.trans B1⟩
  refine ⟨e.holo _ (tube_mono (min_le_right ..) hz),?_⟩
  obtain ⟨k,b⟩ := reduce_lattice (re z)
  rw [← sub_add_cancel z (cx (lat k)),e.Dshift]
  apply h (re z - lat k) (by simpa)
  rw [map_sub,sub_sub_sub_cancel_right,cx_diff]
  exact (lt_min_iff.mp hz).1

theorem initial (c : u.Control K) (hB : 2*(K*K)+1 ≤ B) (D : ℕ)
    (he : 0 < ε) (L₀ : ℕ) :
    ∃ L : ℕ, L₀ ≤ L ∧ 0 < L ∧
      e.Band (L^D) (2/L) B ∧ e.Close (L^D) (2/L) ε := by
  have B1 : 1 ≤ B := by nlinarith
  have hbp := zero_lt_one.trans_le B1
  obtain ⟨a,ha⟩ := exists_nat_gt (8*B)
  have ha' : 1 < a := by exact_mod_cast (by linarith : (1:ℝ) < a)
  obtain ⟨δ,hδ,block⟩ := e.blocks c hB (a^D) zero_lt_one
  obtain ⟨b,hb,impr⟩ := e.improve c hbp (lt_min he hδ)
  obtain ⟨w,hw,basic⟩ := e.basic c hB
  let s := min b (min δ w)
  have hs : 0 < s := by unfold s; positivity
  let r (k : ℕ) := s / (8*B)^k
  have hr (k) : 0 < r k := by unfold r;positivity
  have ub (k) : r k ≤ s := div_le_self hs.le (one_le_pow₀ (by linarith))
  have h (k : ℕ) : e.Band ((a^k)^D) (r k) B := by
    induction k with
    | zero =>
      rw [pow_zero,one_pow,show r 0 = s by simp [r]]
      exact basic.mono le_rfl ((min_le_right ..).trans (min_le_right ..)) le_rfl
    | succ k ih =>
      have cl := impr (hr k) ((ub k).trans (min_le_left ..)) ih
      have e1 := (block (r:=r k/8) (by have := hr k;positivity)
        ((div_le_self (hr k).le (by norm_num)).trans
          ((ub k).trans ((min_le_right ..).trans (min_le_left ..))))
        (ih.mono le_rfl (div_le_self (hr k).le (by norm_num)) le_rfl)
        (cl.mono le_rfl le_rfl (min_le_right ..))).1
      rw [pow_succ',mul_pow,show r (k+1) = r k/8/B by
        unfold r; rw [pow_succ]; ring]
      exact e1
  obtain ⟨k,hk,hk'⟩ := (((tendsto_pow_atTop_atTop_of_one_lt ha').eventually
    (eventually_ge_atTop L₀)).and (Action.slow_scale (by positivity) ha (16/s))).exists
  have hle : 2/((a^k:ℕ):ℝ) ≤ r k/8 := by
    unfold r
    push_cast
    have aa : 0 < (a:ℝ) := by linarith
    field_simp at hk' ⊢
    linarith
  refine ⟨a^k,hk,by positivity,(h k).mono le_rfl
    (hle.trans (div_le_self (hr k).le (by norm_num))) le_rfl,?_⟩
  exact (impr (hr k) ((ub k).trans (min_le_left ..)) (h k)).mono
    le_rfl hle (min_le_left ..)

end Ext

/-! ## Returns and control of complex directions -/

namespace Action
variable (u : Action d)

def phase (n : ℕ) (p : Z d) := (n:ℝ) • u.a - lat p

theorem ph_mul (n k : ℕ) (p : Z d) :
    u.phase (k*n) (k • p) = (k:ℝ) • u.phase n p := by
  have e : lat (k • p) = (k:ℝ) • lat p := by
    ext i
    simp [lat]
  simp only [phase,Nat.cast_mul,mul_smul,e,smul_sub]

theorem Fphase (n : ℕ) (p : Z d) (x : R d) :
    u.F n x - lat p = u.h (u.H x + u.phase n p) := by
  rw [sub_eq_iff_eq_add,← u.ht]
  simp [phase,F,add_assoc]

theorem Dphase (n : ℕ) (p : Z d) (x : R d) :
    fderiv ℝ (u.F n) x = (fderiv ℝ u.h (u.H x + u.phase n p)).comp (u.B x) := by
  rw [(u.FD n x).fderiv,A,u.HF,← Dperiodic u.ht (u.H x + u.phase n p) p]
  simp [phase,add_assoc]

variable {u : Action d} {K : ℝ}

theorem Control.move (c : u.Control K) (n : ℕ) (p : Z d) (x : R d) :
    ‖u.F n x - lat p - x‖ ≤ K * ‖u.phase n p‖ := by
  rw [u.Fphase]
  simpa [u.hH] using c.liph (u.H x) (u.H x + u.phase n p)

theorem Control.near (c : u.Control K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n p, ‖u.phase n p‖ < δ →
    ∀ x, ‖fderiv ℝ (u.F n) x - ContinuousLinearMap.id ℝ _‖ ≤ ε := by
  have hk := c.pos
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (periodic_good (u.hC.continuous_fderiv one_ne_zero) (Dperiodic u.ht)).1
    (ε/K) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro n p hn x
  have b : ‖fderiv ℝ u.h (u.H x + u.phase n p) - u.A x‖ ≤ ε/K := by
    rw [← dist_eq_norm]
    exact (h (by simpa [dist_eq_norm])).le
  rw [u.Dphase n p,← u.AB x,← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul b (c.H x) (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hk.ne'))

end Action

namespace Ext
variable {u : Action d} (e : Ext u) {K B r ε : ℝ} {N : ℕ}

def disp (n : ℕ) (p : Z d) (z : C d) : C d := e.T n z - cx (lat p) - z

theorem disp_real (n : ℕ) (p : Z d) (x : R d) :
    e.disp n p (cx x) = cx (u.F n x - lat p - x) := by
  simp [disp,e.Treal]

theorem move (c : u.Control K) (n : ℕ) (p : Z d) (x : R d) :
    ‖e.disp n p (cx x)‖ ≤ K * ‖u.phase n p‖ := by
  rw [e.disp_real,cx_norm];exact c.move _ _ _

theorem short (c : u.Control K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n p, ‖u.phase n p‖ < δ →
      ∀ x, ‖e.D n (cx x) - ContinuousLinearMap.id ℂ _‖ ≤ 1/128 := by
  obtain ⟨δ,hd,h⟩ := c.near (by norm_num : (0:ℝ) < 1/256)
  refine ⟨δ,hd,fun n p hn x => ?_⟩
  have b := crestrict (A:=e.D n (cx x) - ContinuousLinearMap.id ℂ _)
    (B:=fderiv ℝ (u.F n) x - ContinuousLinearMap.id ℝ _) (fun v => by
      simp only [ContinuousLinearMap.sub_apply,e.Dreal,map_sub,ContinuousLinearMap.id_apply])
  linarith [h n p hn x]

variable {e : Ext u}

theorem Band.disp_diff (h : e.Band N r B) {n : ℕ} (hn : n ≤ N) (p : Z d)
    {z : C d} (hz : z ∈ tube d r) :
    ‖e.disp n p z - e.disp n p (cx (re z))‖ ≤ (B+1)*r := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  have m := h.lip n hn (tube_real hr _) hz (x:=cx (re z))
  rw [cx_diff] at m
  rw [disp,disp,sub_sub_sub_comm,sub_sub_sub_cancel_right]
  apply (norm_sub_le _ _).trans
  rw [cx_diff]
  have hB := (norm_nonneg _).trans (h n hn z hz).2
  change ‖im z‖ < r at hz
  nlinarith

theorem Band.continue_disp (h : e.Band N r B) {n : ℕ} (hn : n ≤ N)
    (p : Z d) {s a : ℝ} (hs : 0 < s) (hs' : s ≤ r)
    (hx : ‖e.disp n p (cx 0)‖ < a)
    (hu : ∀ z ∈ tube d s, ‖e.disp n p z‖ ≤ a → ‖e.disp n p z‖ < a) :
    ∀ z ∈ tube d s, ‖e.disp n p z‖ < a := by
  have hc : ContinuousOn (fun z => ‖e.disp n p z‖) (tube d s) := by
    have ht : ContinuousOn (e.T n) (tube d s) := fun z hz =>
      (h n hn z (tube_mono hs' hz)).1.continuousAt.continuousWithinAt
    exact ((ht.sub continuousOn_const).sub continuousOn_id).norm
  intro z hz
  by_contra! ha
  obtain ⟨w,hw,he⟩ := (tube_convex s).isPreconnected.intermediate_value (tube_real hs 0) hz
    hc (show a ∈ Icc _ _ from ⟨hx.le,ha⟩)
  exact (hu w hw he.le).ne he

end Ext

namespace Ext
variable {u : Action d} (e : Ext u) {K B r ε : ℝ} {N : ℕ}

theorem telescope (n k : ℕ) (p : Z d) (z : C d) :
    e.disp (k*n) (k • p) z - (k:ℝ) • e.disp n p z =
    ∑ i ∈ Finset.range k, (e.T (i*n) (z + e.disp n p z) - e.T (i*n) z - e.disp n p z) := by
  let f (i : ℕ) := e.T (i*n) z
  have a (i : ℕ) : e.T (i*n) (z + e.disp n p z) = f (i+1) - cx (lat p) := by
    rw [disp,add_sub_cancel,e.Tsub,← e.add_apply]
    simp [f,add_mul]
  have b : lat (k • p) = (k:ℝ) • lat p := by ext; simp [lat]
  have h : ∀ i : ℕ, e.T (i*n) (z + e.disp n p z) - e.T (i*n) z - e.disp n p z =
      (f (i+1) - f i) - (cx (lat p) + e.disp n p z) := by
    intro i
    rw [a]
    change f (i+1) - cx (lat p) - f i - _ = _
    abel
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_add]
  have a' := Finset.sum_range_sub f k
  rw [Finset.sum_sub_distrib] at a'
  rw [a',disp,b,map_smul,show f 0 = z by simp [f,e.zero]]
  unfold f
  abel

variable {e : Ext u}

theorem Band.telescope (h : e.Band N r B) (hc : e.Close N r ε) (he : ε ≤ 1/128)
    {n k : ℕ} {p : Z d} (hn : k*n ≤ N)
    (hd : ∀ i ≤ k, ∀ x, ‖e.D (i*n) (cx x) - ContinuousLinearMap.id ℂ _‖ ≤ 1/128)
    {z : C d} (hz : z ∈ tube d r) (hw : z + e.disp n p z ∈ tube d r) :
    ‖e.disp (k*n) (k • p) z - (k:ℝ) • e.disp n p z‖ ≤ (k:ℝ) * (1/64 * ‖e.disp n p z‖) := by
  rw [e.telescope]
  have b (i : ℕ) (hi : i ∈ Finset.range k) :
      ‖e.T (i*n) (z + e.disp n p z) - e.T (i*n) z - e.disp n p z‖ ≤ 1/64 * ‖e.disp n p z‖ := by
    have hi' := (Finset.mem_range.mp hi).le
    have hi'' := (Nat.mul_le_mul_right n hi').trans hn
    have h1 (w : C d) (hw : w ∈ tube d r) :
        ‖fderiv ℂ (e.T (i*n)) w - ContinuousLinearMap.id ℂ _‖ ≤ 1/64 := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ (e.D (i*n) (cx (re w))) _).trans
      change ‖e.D _ w - _‖ + _ ≤ _
      linarith [hc _ hi'' w hw,hd i hi' (re w)]
    simpa only [add_sub_cancel_left,ContinuousLinearMap.id_apply] using
      (tube_convex r).norm_image_sub_le_of_norm_fderiv_le'
        (fun w hh => (h _ hi'' w hh).1.differentiableAt) h1 hz hw
  simpa using norm_sum_le_of_le _ b

end Ext

namespace Ext
variable {u : Action d} {e : Ext u} {N : ℕ} {K B r ε : ℝ}

theorem Band.first (h : e.Band N r B) (hc : e.Close N r ε) (he : ε ≤ 1/128)
    (c : u.Control K) {n k : ℕ} (hk : 1 ≤ k) {p : Z d} (hn : k*n ≤ N)
    (hd : ∀ i ≤ k, ∀ x, ‖e.D (i*n) (cx x) - ContinuousLinearMap.id ℂ _‖ ≤ 1/128)
    {δ σ : ℝ} (hδ : (k:ℝ)*‖u.phase n p‖ ≤ δ)
    (hr : σ < r) (hm : 2*(K*δ+(B+1)*r) < k*σ) (hb : 0 < B)
    (hσ : 0 < σ) :
    ∀ z ∈ tube d (r-σ), z + e.disp n p z ∈ tube d r := by
  have hp := c.pos
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hr' := hσ.trans hr
  have h0 : ‖e.disp n p (cx 0)‖ < σ := by
    apply (e.move c _ _ _).trans_lt
    apply (mul_lt_mul_iff_right₀ hk').mp
    have b := mul_le_mul_of_nonneg_left hδ hp.le
    have := (mul_nonneg hk'.le (norm_nonneg _)).trans hδ
    nlinarith [mul_nonneg hp.le this]
  have hi : n ≤ N := (Nat.le_mul_of_pos_left n hk).trans hn
  have b (z : C d) (hz : z ∈ tube d (r-σ)) (hw : ‖e.disp n p z‖ ≤ σ) :
      z + e.disp n p z ∈ tube d r := by
    simpa only [sub_add_cancel] using tube_add hz (w:=z + e.disp n p z)
      (s:=σ) (by rwa [add_sub_cancel_left])
  intro z hz
  refine b z hz ((h.continue_disp hi p (sub_pos.mpr hr) (by linarith) h0 ?_ z hz).le)
  intro w hw hw'
  have hw0 := tube_mono (show r-σ ≤ r by linarith) hw
  have t := h.telescope hc he hn hd hw0 (b w hw hw')
  have u1 := e.move c (k*n) (k • p) (re w)
  rw [u.ph_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hk'] at u1
  have u2 := (norm_le_norm_sub_add (e.disp (k*n) (k • p) w) _).trans
    (add_le_add (h.disp_diff hn (k • p) hw0) (u1.trans (mul_le_mul_of_nonneg_left hδ hp.le)))
  rw [norm_sub_rev] at t
  have u3 := (norm_le_norm_sub_add _ _).trans (add_le_add t u2)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk'] at u3
  apply (mul_lt_mul_iff_right₀ hk').mp
  linarith [mul_nonneg hk'.le (norm_nonneg (e.disp n p w))]

theorem Band.align (h : e.Band N r B) (hc : e.Close N r ε) (he : ε ≤ 1/128)
    {n k : ℕ} (hk : 1 ≤ k) {p : Z d} (hn : k*n ≤ N)
    (hd : ∀ i ≤ k, ∀ x, ‖e.D (i*n) (cx x) - ContinuousLinearMap.id ℂ _‖ ≤ 1/128)
    {z : C d} (hz : z ∈ tube d r) (hw : z + e.disp n p z ∈ tube d r)
    {κ : ℝ} (hκ : 0 < κ) (hr : (B+1)*r ≤ κ/64)
    {v : R d} (hv : ‖v‖ ≤ 1)
    (ha : ‖e.disp (k*n) (k • p) (cx (re z)) - cx (κ • v)‖ ≤ κ/64) :
    ‖(k:ℝ) • e.disp n p z - cx (κ • v)‖ ≤ κ/8 := by
  have t := h.telescope hc he hn hd hz hw
  rw [norm_sub_rev] at t
  have ht : ‖cx (κ • v)‖ ≤ κ := by
    rw [cx_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hκ]
    exact mul_le_of_le_one_right hκ.le hv
  have b := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add t ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (h.disp_diff hn (k • p) hz) ha)))
  have l := norm_le_norm_sub_add ((k:ℝ) • e.disp n p z) (cx (κ • v))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at l
  linarith

end Ext

namespace Action
variable {u : Action d} {K : ℝ}

def Dense (u : Action d) (P Q : ℕ) : Prop :=
  ∀ v : R d, ∃ n < Q, ∃ p : Z d, ‖(n:ℝ) • u.a - v - lat p‖ < (P:ℝ)⁻¹

theorem Control.direction (c : u.Control K)
    {k Q : ℕ} (hk : 0 < k) (h : u.Dense (k^2) Q)
    {κ : ℝ} (hκ : 0 < κ) (ht : K*(k:ℝ)⁻¹ ≤ κ/64)
    (x v : R d) (hv : ‖v‖ ≤ 1) :
    ∃ n < Q, ∃ p, (k:ℝ)*‖u.phase n p‖ ≤ K*κ+κ ∧
      ‖u.F (k*n) x - lat (k • p) - x - κ • v‖ ≤ κ/64 := by
  let w := u.H (x+κ • v) - u.H x
  obtain ⟨n,hn,p,hp⟩ := h ((k:ℝ)⁻¹ • w)
  have hk' : 0 < (k:ℝ) := by positivity
  have hK := c.pos
  have h1 : ‖(k:ℝ) • u.phase n p - w‖ ≤ (k:ℝ)⁻¹ := by
    have a := mul_le_mul_of_nonneg_left hp.le hk'.le
    rw [Nat.cast_pow, ← Real.norm_of_nonneg hk'.le,← norm_smul,Real.norm_of_nonneg hk'.le,
      sub_right_comm,← phase,smul_sub,smul_inv_smul₀ hk'.ne'] at a
    exact a.trans (by rw [← inv_pow,sq,← mul_assoc,mul_inv_cancel₀ hk'.ne',one_mul])
  refine ⟨n,hn,p,?_,?_⟩
  · have b : ‖w‖ ≤ K*κ := by
      apply (c.lipH _ _).trans
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hκ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hκ.le hv) hK.le
    have g := norm_le_norm_sub_add ((k:ℝ) • u.phase n p) w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk'] at g
    linarith [le_mul_of_one_le_left (by positivity : 0 ≤ (k:ℝ)⁻¹) c.one]
  · have a : ‖(u.H x + u.phase (k*n) (k • p)) - u.H (x+κ • v)‖ ≤ (k:ℝ)⁻¹ := by
      rw [u.ph_mul,add_comm,← sub_sub_eq_add_sub]
      exact h1
    rw [u.Fphase,sub_sub,← u.hH (x+κ • v)]
    exact (c.liph _ _).trans ((mul_le_mul_of_nonneg_left a hK.le).trans ht)

end Action

namespace Ext
variable {u : Action d} (e : Ext u) {K B r ε : ℝ} {N : ℕ}

def Directions (Q k : ℕ) (s κ : ℝ) : Prop :=
  ∀ z ∈ tube d s, ∀ v : R d, ‖v‖ ≤ 1 → ∃ n < Q, ∃ p : Z d,
    ‖(k:ℝ) • e.disp n p z - cx (κ • v)‖ ≤ κ/8

def Short (κ K : ℝ) : Prop :=
  ∀ n p, ‖u.phase n p‖ ≤ K*κ+κ → ∀ x,
    ‖e.D n (cx x) - ContinuousLinearMap.id ℂ _‖ ≤ 1/128

theorem exists_short (c : u.Control K) : ∃ κ : ℝ, 0 < κ ∧ e.Short κ K := by
  obtain ⟨δ,hδ,h⟩ := e.short c
  have hk := c.pos
  let κ := δ/(2*(K+1))
  refine ⟨κ,by unfold κ;positivity,fun n p hn => h n p (hn.trans_lt ?_)⟩
  unfold κ
  field_simp
  linarith

variable {e : Ext u}

theorem Band.directions (h : e.Band N r B) (hc : e.Close N r ε) (he : ε ≤ 1/128)
    (c : u.Control K) {κ : ℝ} (hκ : 0 < κ) (hs : e.Short κ K)
    {k Q : ℕ} (hk : 0 < k) (hQ : u.Dense (k^2) Q) (hn : k*Q ≤ N)
    {σ : ℝ} (ht : K*(k:ℝ)⁻¹ ≤ κ/64) (hr : (B+1)*r ≤ κ/64)
    (hσ : 0 < σ) (hσ' : σ < r) (hb : 0 < B)
    (hm : 2*(K*(K*κ+κ)+(B+1)*r) < k*σ) :
    e.Directions Q k (r-σ) κ := by
  intro z hz v hv
  obtain ⟨n,nQ,p,hp,ha⟩ := c.direction hk hQ hκ ht (re z) v hv
  have hd (i : ℕ) (hi : i ≤ k) : ∀ x,
      ‖e.D (i*n) (cx x) - ContinuousLinearMap.id ℂ _‖ ≤ 1/128 := by
    apply hs _ (i • p)
    rw [u.ph_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (norm_nonneg _)).trans hp
  have hn' := (Nat.mul_le_mul_left k nQ.le).trans hn
  have hw := h.first hc he c hk hn' hd hp hσ' hm hb hσ z hz
  refine ⟨n,nQ,p,h.align hc he hk hn' hd (tube_mono (sub_le_self r hσ.le) hz)
    hw hκ hr hv ?_⟩
  rw [e.disp_real,← map_sub,cx_norm]
  exact ha

theorem step_len {z : C d} {v : R d} {κ : ℝ} {k : ℕ} (hk : 0 < k)
    (hκ : 0 < κ) (hv : ‖v‖ ≤ 1) (h : ‖(k:ℝ) • z - cx (κ • v)‖ ≤ κ/8) :
    ‖z‖ ≤ 2*κ/k := by
  have a := norm_le_norm_sub_add ((k:ℝ) • z) (cx (κ • v))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),
    cx_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hκ] at a
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem span {A : EndC d} {κ b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b)
    (h : ∀ v : R d, ‖v‖ ≤ 1 → ∃ z, ‖z - cx (κ • v)‖ ≤ κ/8 ∧ ‖A z‖ ≤ b) :
    ‖A‖ ≤ 4*b/κ := by
  have a : ‖A‖ ≤ 2*(‖A‖/8 + b/κ) := by
    apply ctest (by positivity)
    intro v hv
    obtain ⟨z,hz,h'⟩ := h v hv
    have u1 := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    rw [map_sub,norm_sub_rev] at u1
    have u2 := (norm_le_norm_sub_add _ _).trans (add_le_add u1 h')
    rw [smul_cx,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hκ] at u2
    field_simp
    linarith
  rw [mul_div_assoc]
  linarith [norm_nonneg A]

end Ext

/-! ## Approximate invariants of a long orbit segment -/

namespace Ext
variable {u : Action d} (e : Ext u) {K B r ε : ℝ} {N m M : ℕ}

def err (m : ℕ) (p : Z d) (n : ℕ) (z : C d) :=
  e.T (m+n) z - cx (lat p) - e.T n z

def drift (m M : ℕ) (p : Z d) (z : C d) := mean M (fun n => e.err m p n z)

theorem err_eq (m : ℕ) (p : Z d) (n : ℕ) (z : C d) :
    e.err m p n z = e.disp m p (e.T n z) := by
  rw [err,e.add_apply];rfl

theorem err_add (m : ℕ) (p : Z d) (n : ℕ) (z : C d) :
    e.err m p n z = e.T n (z+e.disp m p z) - e.T n z := by
  rw [err,disp,add_sub_cancel,e.Tsub,← e.add_apply,add_comm n]

theorem err_shift (m : ℕ) (p : Z d) (n q : ℕ) (w : Z d) (z : C d) :
    e.err m p n (z+e.disp q w z) = e.err m p (q+n) z := by
  simp only [err,disp,add_sub_cancel,e.Tsub,← e.add_apply,
    show m+n+q = m+(q+n) by omega,add_comm n q]
  abel

variable {e : Ext u}

theorem Band.err_holo (h : e.Band N r B) {n : ℕ} (hn : m+n ≤ N) (p : Z d)
    {z : C d} (hz : z ∈ tube d r) : AnalyticAt ℂ (e.err m p n) z :=
  (((h _ hn z hz).1.sub analyticAt_const).sub (h n (by omega) z hz).1)

theorem Band.drift_holo (h : e.Band N r B) (hn : m+M ≤ N) (p : Z d) :
    AnalyticOnNhd ℂ (e.drift m M p) (tube d r) := by
  intro z hz
  unfold drift mean
  simp_rw [← Complex.coe_smul]
  simp only [Complex.ofReal_inv]
  exact (show AnalyticAt ℂ (fun _ : C d => (((M:ℝ)⁻¹):ℂ)) z from analyticAt_const).smul ((Finset.range M).analyticAt_fun_sum
    (f:=e.err m p) (fun n hn' => h.err_holo (by have := Finset.mem_range.mp hn';omega) p hz))

theorem Band.drift_deriv (h : e.Band N r B) (hn : m+M ≤ N) (p : Z d)
    {z : C d} (hz : z ∈ tube d r) :
    HasFDerivAt (e.drift m M p) (mean M (fun n => e.D (m+n) z - e.D n z)) z := by
  refine (HasFDerivAt.fun_sum (u:=Finset.range M) (A:=e.err m p)
    (A':=fun n => e.D (m+n) z - e.D n z) ?_).const_smul (M:ℝ)⁻¹
  intro n hn'
  have := Finset.mem_range.mp hn'
  exact ((h (m+n) (by omega) z hz).1.differentiableAt.hasFDerivAt.sub_const _).sub
    (h n (by omega) z hz).1.differentiableAt.hasFDerivAt

theorem Band.drift_bound (h : e.Band N r B) (hn : m+M ≤ N) (hm : 0 < M) (p : Z d)
    {z : C d} (hz : z ∈ tube d r) :
    ‖fderiv ℂ (e.drift m M p) z‖ ≤ 2*B := by
  rw [(h.drift_deriv hn p hz).fderiv]
  refine mean_le hm fun n hn' => (norm_sub_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add (h (m+n) (by omega) z hz).2 (h n (by omega) z hz).2

theorem Band.err_bound (h : e.Band N r B) (c : u.Control K)
    {n : ℕ} (hn : m+n ≤ N) (p : Z d)
    {z : C d} (hz : z ∈ tube d r) :
    ‖e.err m p n z‖ ≤ 2*B*r + K * ‖u.phase m p‖ := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  have hB := (norm_nonneg _).trans (h _ hn z hz).2
  have b (k : ℕ) (hk : k ≤ N) : ‖e.T k z - e.T k (cx (re z))‖ ≤ B*r := by
    apply (h.lip k hk (tube_real hr _) hz).trans
    rw [cx_diff];exact mul_le_mul_of_nonneg_left (le_of_lt hz) hB
  apply (norm_le_norm_sub_add _ (e.err m p n (cx (re z)))).trans
  apply add_le_add
  · rw [err,err,sub_sub_sub_comm,sub_sub_sub_cancel_right]
    exact (norm_sub_le _ _).trans (by linarith [b _ hn,b n (by omega)])
  · rw [e.err_eq,e.Treal]
    exact e.move c _ _ _

end Ext

theorem quadratic {f : C d → C d} {z w : C d} {σ H : ℝ}
    (h : AnalyticOnNhd ℂ f (ball z σ)) (hh : ∀ x ∈ ball z σ, ‖fderiv ℂ f x‖ ≤ H)
    (hw : ‖w‖ < σ) :
    ‖fderiv ℂ f z w‖ ≤ ‖f (z+w) - f z‖ + (2*H/σ)*‖w‖^2 := by
  have hσ := (norm_nonneg _).trans_lt hw
  have hH := (norm_nonneg _).trans (hh z (mem_ball_self hσ))
  have e {y : C d} (hy : y ∈ ball z σ) := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (f:=fderiv ℂ f) (c:=z) (R₁:=σ) (R₂:=2*H)
    (fun x hx => (h x hx).fderiv.differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hh x hx,hh z (mem_ball_self hσ)])) hy
  have hs : closedBall z ‖w‖ ⊆ ball z σ := closedBall_subset_ball hw
  have b (x : C d) (hx : x ∈ closedBall z ‖w‖) :
      ‖fderiv ℂ f x - fderiv ℂ f z‖ ≤ 2*H/σ * ‖w‖ := by
    rw [← dist_eq_norm]
    exact (e (hs hx)).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by positivity))
  have e' := (convex_closedBall z ‖w‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (h x (hs hx)).differentiableAt) b (mem_closedBall_self (norm_nonneg _))
    (y:=z+w) (by simp [mem_closedBall,dist_eq_norm])
  rw [add_sub_cancel_left,mul_assoc,← sq] at e'
  rw [norm_sub_rev] at e'
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add_left e' _).trans_eq (add_comm _ _))

namespace Ext
variable {u : Action d} {e : Ext u} {K B r σ κ : ℝ} {N m M k Q : ℕ}

theorem Band.shift_bound (h : e.Band N r B) (c : u.Control K) (hr : r ≤ 1)
    (hm : 0 < M) (hn : m+M+Q ≤ N) (hk : 0 < k) (hQ : k^2*Q ≤ M)
    {p : Z d} (hp : ‖u.phase m p‖ ≤ 1) (q : ℕ) (hq : q < Q) (w : Z d)
    {z : C d} (hz : z ∈ tube d r) :
    ‖e.drift m M p (z + e.disp q w z) - e.drift m M p z‖ ≤ 2*(2*B+K)/(k:ℝ)^2 := by
  have hb := (norm_nonneg _).trans (h _ le_rfl z hz).2
  have hK := c.pos
  simp only [drift,e.err_shift]
  apply (mean_shift hm (f:=fun n => e.err m p n z) (K:=2*B+K) q ?_).trans
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have b : (k:ℝ)^2*q ≤ M := by
      exact_mod_cast (Nat.mul_le_mul_left (k^2) hq.le).trans hQ
    linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(2*B+K))]
  · intro n hn'
    exact (h.err_bound c (by omega : m+n ≤ N) p hz).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hp hK.le])

def dConst (B K κ : ℝ) := 4*(2*(2*B+K)+16*B*κ^2)/κ

theorem Band.drift_small (h : e.Band N r B) (c : u.Control K) (hr : r ≤ 1)
    (hm : 0 < M) (hn : m+M+Q ≤ N) (hk : 0 < k) (hQ : k^2*Q ≤ M)
    {p : Z d} (hp : ‖u.phase m p‖ ≤ 1) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hκ : 0 < κ) (hw : 2*κ/k < σ) (dir : e.Directions Q k (r-σ) κ)
    {z : C d} (hz : z ∈ tube d (r-σ)) :
    ‖fderiv ℂ (e.drift m M p) z‖ ≤ dConst B K κ/(σ*k) := by
  have hz' := tube_mono (sub_le_self r hσ.le) hz
  have hb := (norm_nonneg _).trans (h _ le_rfl z hz').2
  have hK := c.pos
  have sub : ball z σ ⊆ tube d r := by
    intro y hy
    simpa using tube_add hz (mem_ball_iff_norm.mp hy).le
  let b := (2*(2*B+K)+16*B*κ^2)/(σ*k)
  rw [show dConst B K κ/(σ*k) = 4*b/κ by unfold dConst b;ring]
  apply span hκ (by unfold b;positivity)
  intro v hv
  obtain ⟨q,hq,w,hw'⟩ := dir z hz v hv
  have le := step_len hk hκ hv hw'
  refine ⟨_,hw',?_⟩
  have a := quadratic ((h.drift_holo (by omega : m+M ≤ N) p).mono sub)
    (fun y hy => h.drift_bound (by omega) hm p (sub hy)) (le.trans_lt hw)
  rw [← Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans
  apply le_trans (b:=(k:ℝ)*(2*(2*B+K)/(k:ℝ)^2 + 2*(2*B)/σ*(2*κ/k)^2))
  · exact mul_le_mul_of_nonneg_left (add_le_add (h.shift_bound c hr hm hn hk hQ hp q hq w hz')
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le _) (by positivity))) (by positivity)
  · unfold b
    field_simp
    nlinarith

end Ext

namespace Ext
variable {u : Action d} {e : Ext u} {K B r σ κ : ℝ} {N m M k Q : ℕ}

theorem Band.drift_norm (h : e.Band N r B) (c : u.Control K) (hr : r ≤ 1)
    (hm : 0 < M) (hn : m+M+Q ≤ N) (hk : 0 < k) (hQ : k^2*Q ≤ M)
    {p : Z d} (hp : ‖u.phase m p‖ ≤ ((k:ℝ)^2)⁻¹) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hκ : 0 < κ) (hw : 2*κ/k < σ) (dir : e.Directions Q k (r-σ) κ)
    {z : C d} (hz : z ∈ tube d (r-σ)) :
    ‖e.drift m M p z‖ ≤ (K+dConst B K κ)/(σ*k) := by
  have Kp := c.pos
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp1 := hp.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hk1))
  have hb := (norm_nonneg _).trans (h _ le_rfl z (tube_mono (sub_le_self r hσ.le) hz)).2
  have hC : 0 ≤ dConst B K κ := by unfold dConst;positivity
  have r0 : 0 < r-σ := lt_of_le_of_lt (norm_nonneg _) hz
  have a := (tube_convex (r-σ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (h.drift_holo (by omega : m+M ≤ N) p y
      (tube_mono (sub_le_self r hσ.le) hy)).differentiableAt)
    (fun y hy => h.drift_small c hr hm hn hk hQ hp1 hσ hσ' hκ hw dir hy)
    (tube_real r0 (re z)) hz
  rw [cx_diff] at a
  have z1 : ‖im z‖ ≤ 1 := le_trans (le_of_lt hz) (by linarith)
  have b : ‖e.drift m M p (cx (re z))‖ ≤ K/(σ*k) := by
    apply mean_le hm
    intro n _
    rw [e.err_eq,e.Treal]
    apply (e.move c _ _ _).trans
    apply (mul_le_mul_of_nonneg_left hp Kp.le).trans
    rw [← div_eq_mul_inv]
    gcongr
    nlinarith
  rw [add_div,add_comm]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (a.trans (mul_le_of_le_one_right (by positivity) z1)) b)

end Ext

namespace Action
variable (u : Action d) {K : ℝ}

theorem HavD (M : ℕ) (x : R d) :
    HasFDerivAt (u.av M) (mean M (fun n => fderiv ℝ (u.F n) x)) x := by
  refine (((HasFDerivAt.fun_sum (u:=Finset.range M)
    (A:=fun n z => u.F n z + -((n:ℝ) • u.a)) (A':=fun n => fderiv ℝ (u.F n) x) ?_).const_smul (M:ℝ)⁻¹).add_const _)
  exact fun n _ => (u.FD n x).differentiableAt.hasFDerivAt.add_const _

variable {u : Action d}

theorem Control.avg_equi (c : u.Control K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, 0 < M → ∀ x y, ‖y-x‖ < δ →
      ‖fderiv ℝ (u.av M) y - fderiv ℝ (u.av M) x‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := c.equi he
  refine ⟨δ,hδ,fun M hm x y hxy => ?_⟩
  rw [(u.HavD M y).fderiv,(u.HavD M x).fderiv,mean_sub]
  exact mean_le hm (fun n _ => h _ _ _ hxy)

theorem Control.avg_near (c : u.Control K) {D : ℕ} (net : Net u.a D)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ x, ‖fderiv ℝ (u.av (P^(D+1))) x - u.B x‖ ≤ ε := by
  have hk := c.pos
  obtain ⟨b,hb,h⟩ := c.avg_equi (show 0 < ε/4 by positivity)
  obtain ⟨a,ha,h'⟩ := Metric.uniformContinuous_iff.mp
    (periodic_good (u.HC.continuous_fderiv one_ne_zero) (Dperiodic u.Ht)).1 (ε/4) (by positivity)
  let t := min a b/2
  have ht : 0 < t := by unfold t; positivity
  have ta : t < a := by unfold t; linarith [min_le_left a b]
  have tb : t < b := by unfold t; linarith [min_le_right a b]
  have q := (tendsto_const_nhds (x:=3*K+1)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [c.rate net,eventually_gt_atTop 0,
    q.eventually (gt_mem_nhds (show 0 < ε*t/4 by positivity))] with P hp hP hP'
  intro x
  let M := P^(D+1)
  let f (y : R d) := u.av M y - (u.H y - u.H 0)
  let A (y : R d) := fderiv ℝ (u.av M) y - u.B y
  have H (y : R d) : HasFDerivAt f (A y) y :=
    (u.HavD M y).differentiableAt.hasFDerivAt.sub ((u.HD y).sub_const _)
  have eq (y : R d) (hy : y ∈ closedBall x t) : ‖A y - A x‖ ≤ ε/2 := by
    rw [mem_closedBall,dist_eq_norm] at hy
    have e : ‖u.B y - u.B x‖ < ε/4 := by
      rw [← dist_eq_norm]
      exact h' (by rw [dist_eq_norm];exact hy.trans_lt ta)
    rw [show A y - A x = _ from sub_sub_sub_comm
      (fderiv ℝ (u.av M) y) (u.B y) (fderiv ℝ (u.av M) x) (u.B x)]
    exact (norm_sub_le _ _).trans (by linarith [h M (by unfold M; positivity) x y (hy.trans_lt tb)])
  have hf (y : R d) : ‖f y‖ ≤ ε*t/4 := (hp y).trans (le_of_lt hP')
  refine ContinuousLinearMap.opNorm_le_of_unit_norm he.le fun v hv => ?_
  have htv : ‖x+t • v-x‖ = t := by simp [norm_smul,hv,abs_of_pos ht]
  have b := (convex_closedBall x t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ => (H y).hasFDerivWithinAt) eq (mem_closedBall_self ht.le) (y:=x+t • v)
    (by rw [mem_closedBall,dist_eq_norm,htv])
  rw [htv,norm_sub_rev,add_sub_cancel_left,map_smul] at b
  have u1 := (norm_le_norm_sub_add _ _).trans
    (add_le_add b ((norm_sub_le _ _).trans (add_le_add (hf _) (hf _))))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at u1
  change ‖A x v‖ ≤ ε
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith)

end Action

namespace Ext
variable {u : Action d} (e : Ext u) {K : ℝ}

def avgD (M : ℕ) (x : R d) : EndC d := mean M (fun n => e.D n (cx x))

theorem avgD_real (M : ℕ) (x v : R d) :
    e.avgD M x (cx v) = cx (fderiv ℝ (u.av M) x v) := by
  rw [(u.HavD M x).fderiv]
  simp only [avgD,mean,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    e.Dreal,map_smul,map_sum]

theorem avgD_bound (c : u.Control K) {D : ℕ} (net : Net u.a D) :
    ∀ᶠ P : ℕ in atTop, ∀ x z, ‖z‖ ≤ 4*K*‖e.avgD (P^(D+1)) x z‖ := by
  have hK := c.pos
  filter_upwards [c.avg_near net (show 0 < 1/(2*K) by positivity)] with P h
  intro x z
  let M := P^(D+1)
  let L := fderiv ℝ (u.av M) x
  have a (v : R d) : ‖v‖ ≤ 2*K*‖L v‖ := by
    have b := ((u.B x - L).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_rev (u.B x) L).le.trans (h x)) (norm_nonneg _))
    rw [ContinuousLinearMap.sub_apply] at b
    have hh : ‖v‖ ≤ K * ‖u.B x v‖ := by
      calc
        _ = ‖u.A x (u.B x v)‖ := by rw [u.AB']
        _ ≤ _ := ((u.A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (c.h _) (by positivity))
    have g := (norm_le_norm_sub_add _ _).trans (add_le_add b (le_refl ‖L v‖))
    field_simp at g
    linarith
  have de : e.avgD M x z = cx (L (re z)) + Complex.I • cx (L (im z)) := by
    conv_lhs => rw [← cx_decomp z]
    rw [map_add,map_smul,e.avgD_real,e.avgD_real]
  have b1 : ‖L (re z)‖ ≤ ‖e.avgD M x z‖ := by
    have h1 := re_norm (e.avgD M x z)
    rwa [show re (e.avgD M x z) = L (re z) by
      rw [de];ext; simp [re_apply,cx_apply]] at h1
  have b2 : ‖L (im z)‖ ≤ ‖e.avgD M x z‖ := by
    have h1 := im_norm (e.avgD M x z)
    rwa [show im (e.avgD M x z) = L (im z) by
      rw [de];ext; simp [im_apply,cx_apply]] at h1
  have t := norm_add_le (cx (re z)) (Complex.I • cx (im z))
  rw [cx_decomp,norm_smul,Complex.norm_I,one_mul,cx_norm,cx_norm] at t
  change ‖z‖ ≤ 4*K*‖e.avgD M x z‖
  linarith [a (re z),a (im z),mul_le_mul_of_nonneg_left b1 hK.le,mul_le_mul_of_nonneg_left b2 hK.le]

end Ext

namespace Ext
variable {u : Action d} {e : Ext u} {K B r σ κ ε η : ℝ} {N m M k Q : ℕ}

theorem Band.drift_error (h : e.Band N r B) (hc : e.Close N r ε) (he : ε ≤ η)
    (hu : ∀ n x y, ‖y-x‖ ≤ σ → ‖e.D n (cx y) - e.D n (cx x)‖ ≤ η)
    (hm : 0 < M) (hn : M ≤ N) (m : ℕ) (p : Z d) {z : C d}
    (hz : z ∈ tube d (r-σ)) (hy : ‖e.disp m p z‖ ≤ σ) :
    ‖e.drift m M p z - e.avgD M (re z) (e.disp m p z)‖ ≤ 2*η*‖e.disp m p z‖ := by
  have hσ := (norm_nonneg _).trans hy
  have a : closedBall z σ ⊆ tube d r := by
    intro y hy
    simpa using tube_add hz (mem_closedBall_iff_norm.mp hy)
  have e1 : e.avgD M (re z) (e.disp m p z) =
      mean M (fun n => e.D n (cx (re z)) (e.disp m p z)) := by
    simp only [avgD,mean,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  rw [e1,drift,mean_sub]
  apply mean_le hm
  intro n h'
  have nh := (h'.le.trans hn)
  have b (y : C d) (hy : y ∈ closedBall z σ) :
      ‖fderiv ℂ (e.T n) y - e.D n (cx (re z))‖ ≤ 2*η := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (e.D n (cx (re y))) _).trans
    rw [two_mul]
    apply add_le_add ((hc _ nh _ (a hy)).trans he)
    apply hu
    rw [← map_sub]
    exact (re_norm _).trans (mem_closedBall_iff_norm.mp hy)
  rw [e.err_add]
  simpa only [add_sub_cancel_left] using
    (convex_closedBall z σ).norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy => (h _ nh _ (a hy)).1.differentiableAt) b (mem_closedBall_self hσ)
      (y:=z+e.disp m p z) (by rw [mem_closedBall_iff_norm,add_sub_cancel_left];exact hy)

def retConst (B K κ : ℝ) := 8*K*(K+dConst B K κ)

theorem Band.return_bound (h : e.Band N r B) (hc : e.Close N r ε) (he : ε ≤ η)
    (c : u.Control K) (hh : 16*K*η ≤ 1)
    (hu : ∀ n x y, ‖y-x‖ ≤ σ → ‖e.D n (cx y) - e.D n (cx x)‖ ≤ η)
    (hl : ∀ x z, ‖z‖ ≤ 4*K*‖e.avgD M x z‖)
    (hr : r ≤ 1) (hm : 0 < M) (hn : m+M+Q ≤ N) (hk : 0 < k) (hQ : k^2*Q ≤ M)
    {p : Z d} (hp : ‖u.phase m p‖ ≤ ((k:ℝ)^2)⁻¹) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (hκ : 0 < κ) (hw : 2*κ/k < σ) (dir : e.Directions Q k (r-σ) κ)
    (ht : σ < r) (hs : retConst B K κ/(σ*k) < σ) (hi : K*((k:ℝ)^2)⁻¹ < σ) :
    ∀ z ∈ tube d (r-σ), ‖e.disp m p z‖ ≤ retConst B K κ/(σ*k) := by
  have hK := c.pos
  have aux (z : C d) (hz : z ∈ tube d (r-σ)) (hy : ‖e.disp m p z‖ ≤ σ) :
      ‖e.disp m p z‖ ≤ retConst B K κ/(σ*k) := by
    have a := h.drift_error hc he hu hm (by omega) m p hz hy
    rw [norm_sub_rev] at a
    have b := h.drift_norm c hr hm hn hk hQ hp hσ hσ' hκ hw dir hz
    have l := (hl (re z) (e.disp m p z)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_sub_add _ _).trans (add_le_add a b)) (by positivity))
    rw [retConst,mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (e.disp m p z))]
  have hx := (e.move c m p 0).trans_lt ((mul_le_mul_of_nonneg_left hp hK.le).trans_lt hi)
  have q := h.continue_disp (by omega : m ≤ N) p (sub_pos.mpr ht) (sub_le_self r hσ.le)
    hx (fun z hz hy => (aux z hz hy).trans_lt hs)
  exact fun z hz => aux z hz (q z hz).le

end Ext

namespace Ext
variable {u : Action d} {e : Ext u} {K B r σ κ ε η a : ℝ} {N m M k Q : ℕ}

theorem Band.advance (h : e.Band N r B) (hm : m ≤ N)
    (hσ : 0 < σ) (ha : a ≤ σ) (p : Z d)
    (hmove : ∀ z ∈ tube d (r-σ), ‖e.disp m p z‖ ≤ a)
    (n : ℕ) (hn : n ≤ N) {z : C d} (hz : z ∈ tube d (r-σ)) :
    AnalyticAt ℂ (e.T (n+m)) z ∧
      ‖e.T (n+m) z - (e.T n z + cx (lat p))‖ ≤ B*a := by
  have hz' := tube_mono (sub_le_self r hσ.le) hz
  have hw : z + e.disp m p z ∈ tube d r := by
    simpa only [sub_add_cancel] using tube_add hz (w:=z + e.disp m p z)
      (s:=σ) (by rw [add_sub_cancel_left];exact (hmove z hz).trans ha)
  have hx : e.T m z ∈ tube d r := by
    simpa only [disp,add_sub_cancel,tube,mem_setOf_eq,map_sub,im_cx,sub_zero] using hw
  constructor
  · rw [e.add]
    exact (h n hn _ hx).1.comp (h m hm _ hz').1
  · rw [sub_add_eq_sub_sub_swap,show e.T (n+m) z - cx (lat p) - e.T n z = e.err m p n z
      by rw [add_comm n];rfl,e.err_add]
    apply (h.lip n hn hz' hw).trans
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (hmove z hz) ((norm_nonneg _).trans (h n hn z hz').2)

theorem Band.advanceD (h : e.Band N r B) (hm : m ≤ N)
    (hσ : 0 < σ) (ha : a ≤ σ) (p : Z d)
    (hmove : ∀ z ∈ tube d (r-σ), ‖e.disp m p z‖ ≤ a)
    (n : ℕ) (hn : n ≤ N) {z : C d} (hz : z ∈ tube d (r-2*σ)) :
    AnalyticAt ℂ (e.T (n+m)) z ∧
      ‖e.D (n+m) z - e.D n z‖ ≤ 2*(B*a)/σ := by
  let f := fun w => e.T (n+m) w - (e.T n w + cx (lat p))
  have sub : ball z σ ⊆ tube d (r-σ) := by
    intro w hw
    exact tube_mono (by linarith : r-2*σ+σ ≤ r-σ) (tube_add hz (mem_ball_iff_norm.mp hw).le)
  have aux (w : C d) (hw : w ∈ ball z σ) :
      AnalyticAt ℂ (e.T (n+m)) w ∧ ‖f w‖ ≤ B*a :=
    h.advance hm hσ ha p hmove n hn (sub hw)
  have al (w : C d) (hw : w ∈ ball z σ) : AnalyticAt ℂ (e.T n) w :=
    (h n hn w (tube_mono (sub_le_self r hσ.le) (sub hw))).1
  have hz0 := mem_ball_self (x:=z) hσ
  have h1 (w : C d) (hw : w ∈ ball z σ) :
      HasFDerivAt f (e.D (n+m) w - e.D n w) w :=
    (aux _ hw).1.differentiableAt.hasFDerivAt.sub
      ((al _ hw).differentiableAt.hasFDerivAt.add_const _)
  refine ⟨(aux _ hz0).1,?_⟩
  rw [← (h1 z hz0).fderiv]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun w hw => (h1 _ hw).differentiableAt.differentiableWithinAt) _ hσ
  intro w hw
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [(aux _ hw).2,(aux _ hz0).2])

theorem Band.step (h : e.Band N r B) (hc : e.Close N r ε) (c : u.Control K)
    (hB : 2*(K*K)+1 ≤ B) (hη : η ≤ 1) (hm : m ≤ N)
    (hσ : 0 < σ) (ha : a ≤ σ) (p : Z d) (hε : ε ≤ η)
    (hmove : ∀ z ∈ tube d (r-σ), ‖e.disp m p z‖ ≤ a)
    (hbudget : ε + 4*(B*a)/σ ≤ η) (hM : M ≤ N+m) :
    e.Band M (r-2*σ) B ∧ e.Close M (r-2*σ) η := by
  have A (n : ℕ) (hn : n ≤ M) (z : C d) (hz : z ∈ tube d (r-2*σ)) :
      AnalyticAt ℂ (e.T n) z ∧ ‖e.D n z - e.D n (cx (re z))‖ ≤ η := by
    have hz' := tube_mono (by linarith : r-2*σ ≤ r) hz
    by_cases hi : n ≤ N
    · exact ⟨(h n hi z hz').1,(hc n hi z hz').trans hε⟩
    obtain ⟨j,rfl⟩ : ∃ j, n = j+m := ⟨n-m,by omega⟩
    have hj : j ≤ N := by omega
    have hr : 0 < r-2*σ := (norm_nonneg _).trans_lt hz
    obtain ⟨h0,h1⟩ := h.advanceD hm hσ ha p hmove j hj hz
    have h2 := (h.advanceD hm hσ ha p hmove j hj (tube_real hr (re z))).2
    rw [norm_sub_rev] at h2
    refine ⟨h0,?_⟩
    apply (norm_sub_le_norm_sub_add_norm_sub _ (e.D j z) _).trans
    apply (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hc j hj z hz') h2))).trans
    linear_combination hbudget
  refine ⟨fun n hn z hz => ⟨(A n hn z hz).1,?_⟩,fun n hn z hz => (A n hn z hz).2⟩
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (A n hn z hz).2
    (e.Dbound c n (re z))).trans (by linarith))

end Ext

/-! ## The summable loss of strip width -/

def power (D : ℕ) := 16*(D+1)+1
def scale (L : ℕ) := L^8
def width (L : ℕ) : ℝ := 1/(10*(L:ℝ)^2)
def slack (η : ℝ) (L : ℕ) : ℝ := η - η/L

theorem next_length (D : ℕ) :
    ∀ᶠ L : ℕ in atTop, 2*(L+1)^D ≤ 3*L^D := by
  have h : Tendsto (fun L : ℕ => (1+(L:ℝ)⁻¹)^D) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_add 1).pow D
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 3/2)),
    eventually_gt_atTop 0] with L hL h0
  have h1 : (1+(L:ℝ)⁻¹)^D < 3/2 := hL
  have ll : 0 < (L:ℝ) := by positivity
  rw [show (1+(L:ℝ)⁻¹) = (L+1)/L by field_simp,div_pow,div_lt_iff₀ (by positivity)] at h1
  exact_mod_cast (by linarith : 2*((L:ℝ)+1)^D ≤ 3*(L:ℝ)^D)

theorem net_scale (D : ℕ) {a : R d} (net : Net a D) :
    ∀ᶠ L : ℕ in atTop, ∀ v : R d, ∃ n < (scale L^2)^D, ∃ p : Z d,
      ‖(n:ℝ) • a - v - lat p‖ < (((scale L:ℝ)^2))⁻¹ := by
  have h : Tendsto (fun L : ℕ => scale L^2) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun L : ℕ => L) ?_ tendsto_id
    exact fun L => (Nat.le_self_pow (by decide : 8 ≠ 0) L).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  simpa only [Nat.cast_pow] using h.eventually net

theorem return_time (D : ℕ) {u : Action d} (net : Net u.a D) :
    ∀ᶠ L : ℕ in atTop, ∃ m : ℕ, ∃ p : Z d, (L+1)^power D ≤ L^power D + m ∧
      m + (scale L^2)^(D+1) + (scale L^2)^D ≤ L^power D ∧
      ‖u.phase m p‖ ≤ (((scale L:ℝ)^2))⁻¹ := by
  filter_upwards [net_scale D net,next_length (power D),eventually_ge_atTop 6] with L h1 h2 h3
  let t := (L+1)^power D - L^power D
  obtain ⟨q,hq,p,b⟩ := h1 (-((t:ℝ) • u.a))
  refine ⟨q+t,p,by unfold t;omega,?_,by simpa [Action.phase,add_smul] using b.le⟩
  have a : 0 < scale L := by unfold scale;positivity
  have b1 : (scale L^2)^D ≤ (scale L^2)^(D+1) := Nat.pow_le_pow_right (by positivity) (by omega)
  have b2 : 6 * (scale L^2)^(D+1) ≤ L^power D := by
    rw [power, pow_succ' L (16*(D+1))]
    unfold scale
    rw [← pow_mul L 8 2,← pow_mul]
    exact Nat.mul_le_mul_right _ h3
  unfold t
  omega

theorem tscale : Tendsto (fun L : ℕ => scale L^2) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun L : ℕ => L) ?_ tendsto_id
  exact fun L => (Nat.le_self_pow (by decide : 8 ≠ 0) L).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem bigL (b : ℝ) (j : ℕ) (hj : 0 < j) :
    ∀ᶠ L : ℕ in atTop, b < (L:ℝ)^j := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b),
    eventually_ge_atTop 1] with L h1 h2
  exact lt_of_lt_of_le h1 (le_self_pow₀ (by exact_mod_cast h2) hj.ne')

theorem width_facts {η B C K κ δ : ℝ} (he : 0 < η) (hκ : 0 < κ) (hd : 0 < δ)
    (J : ℝ) :
    ∀ᶠ L : ℕ in atTop,
      (0 < width L ∧ width L ≤ 1 ∧ width L < δ ∧ width L < (L:ℝ)⁻¹) ∧
      (2*width L ≤ (L:ℝ)⁻¹ - ((L+1:ℕ):ℝ)⁻¹) ∧
      (η/2 ≤ slack η L ∧ slack η L ≤ slack η (L+1) ∧ slack η (L+1) ≤ η) ∧
      (K*(scale L:ℝ)⁻¹ ≤ κ/64 ∧ 2*κ/(scale L:ℝ) < width L) ∧
      (J < (scale L:ℝ)*width L) ∧
      (K*(((scale L:ℝ)^2))⁻¹ < width L) ∧
      (C/(width L*(scale L:ℝ)) < width L) ∧
      slack η L + 4*(B*(C/(width L*(scale L:ℝ))))/width L ≤ slack η (L+1) := by
  filter_upwards [eventually_ge_atTop 2,bigL (1/δ) 2 (by decide),bigL (64*K/κ) 8 (by decide),
    bigL (20*κ) 6 (by decide),bigL (10*J) 6 (by decide),bigL (10*K) 14 (by decide),
    bigL (100*C) 4 (by decide),bigL (800*B*C/η) 2 (by decide)]
    with L hL hδ hK hκ' hJ hK' hC hη
  have h1 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < (L:ℝ) := by linarith
  rw [div_lt_iff₀ hd] at hδ
  rw [div_lt_iff₀ hκ] at hK
  rw [div_lt_iff₀ he] at hη
  simp only [width,slack,scale,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  refine ⟨⟨by positivity,?_,?_,?_⟩,?_,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · field_simp; nlinarith
  · field_simp; nlinarith
  · field_simp; linarith
  · field_simp; nlinarith
  · field_simp; nlinarith
  · field_simp; nlinarith
  · exact sub_le_self _ (by positivity)
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · suffices a : 4*(B*(C/(1/(10*(L:ℝ)^2)*L^8)))/(1/(10*L^2)) ≤ η/(2*L^2) by
      have b : η/(2*(L:ℝ)^2) ≤ η/L - η/(L+1) := by
        field_simp
        nlinarith
      linarith
    field_simp
    linarith

namespace Ext
variable {u : Action d} (e : Ext u) {K B κ η : ℝ} {D : ℕ}

theorem propagate (c : u.Control K) (hB : 2*(K*K)+1 ≤ B) (net : Net u.a D)
    (hκ : 0 < κ) (hs : e.Short κ K) (hη : 0 < η) (he : η ≤ 1/128)
    (hh : 16*K*η ≤ 1) :
    ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, (L:ℝ)⁻¹ ≤ r → r ≤ 1 → (B+1)*r ≤ κ/64 →
      e.Band (L^power D) r B → e.Close (L^power D) r (slack η L) →
      e.Band ((L+1)^power D) (r-2*width L) B ∧
      e.Close ((L+1)^power D) (r-2*width L) (slack η (L+1)) := by
  have hK := c.pos
  have hb : 0 < B := by nlinarith
  obtain ⟨δ,hδ,hu⟩ := e.equi c hη
  let J := 2*(K*(K*κ+κ)+(B+1))
  filter_upwards [eventually_gt_atTop 0,net_scale D net,return_time D net,
    tscale.eventually (e.avgD_bound c net),
    width_facts (B:=B) (C:=retConst B K κ) (K:=K) hη hκ hδ J]
    with L hL hq ht hlow facts
  intro r r0 r1 r2 band close
  let k := scale L
  let Q := (k^2)^D
  let M := (k^2)^(D+1)
  have hk : 0 < k := by unfold k scale; positivity
  have hm : 0 < M := by unfold M;positivity
  have hQ : k^2*Q ≤ M := by unfold Q M;rw [pow_succ' (k^2) D]
  obtain ⟨m,p,hm1,hm2,hp⟩ := ht
  change m+M+Q ≤ L^power D at hm2
  obtain ⟨⟨w0,w1,wδ,wr⟩,_,⟨_,sl,sl'⟩,⟨s1,s2⟩,s3,s4,s5,s6⟩ := facts
  have hcl := sl.trans sl'
  have wr' := wr.trans_le r0
  have hd : u.Dense (k^2) Q := by simpa only [Action.Dense,Nat.cast_pow] using hq
  have l : k*Q ≤ L^power D := by
    apply le_trans _ (show M ≤ L^power D by omega)
    exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) k)).trans hQ
  have hm' : 2*(K*(K*κ+κ)+(B+1)*r) < (k:ℝ)*width L := by
    exact lt_of_le_of_lt (by unfold J; nlinarith : 2*(K*(K*κ+κ)+(B+1)*r) ≤ J) s3
  have dir := band.directions close (hcl.trans he) c hκ hs hk hd l s1 r2 w0 wr' hb hm'
  have move := band.return_bound close hcl c hh
    (fun n x y hxy => hu n x y (hxy.trans_lt wδ)) hlow r1 hm hm2 hk hQ hp w0 w1 hκ s2
      dir wr' s5 s4
  exact band.step close c hB (sl'.trans (he.trans (by norm_num))) (by omega : m ≤ L^power D)
    w0 s5.le p sl move s6 hm1

end Ext

namespace Ext
variable {u : Action d} (e : Ext u) {K B : ℝ} {D : ℕ}

theorem uniform_band (c : u.Control K) (hB : 2*(K*K)+1 ≤ B) (net : Net u.a D) :
    ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, e.Band N r B := by
  have hK := c.pos
  have hb : 0 < B := by nlinarith
  obtain ⟨κ,hκ,hs⟩ := e.exists_short c
  let η := min (1/128) (1/(16*K))
  have hη : 0 < η := by unfold η;positivity
  have he : η ≤ 1/128 := min_le_left ..
  have hh : 16*K*η ≤ 1 := by
    rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have ht := e.propagate c hB net hκ hs hη he hh
  have ht' := width_facts (η:=η) (B:=B) (K:=K) (C:=1) hη hκ zero_lt_one 1
  have hlim : Tendsto (fun L : ℕ => 2/(L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp (ht.and (ht'.and (hlim.eventually
    (gt_mem_nhds (show 0 < min 1 (κ/64/(B+1)) by positivity)))))
  obtain ⟨L,h0,hL,init,cl⟩ := e.initial c hB (power D) (half_pos hη) L₀
  let r := (L:ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have b : 2/(L:ℝ) < min 1 (κ/64/(B+1)) := (hL₀ _ h0).2.2
  have ind (k : ℕ) (hk : L ≤ k) :
      e.Band (k^power D) (r + (k:ℝ)⁻¹) B ∧
      e.Close (k^power D) (r + (k:ℝ)⁻¹) (slack η k) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h1 : r+(L:ℝ)⁻¹ = 2/L := by unfold r;ring
      rw [h1]
      exact ⟨init,cl.mono le_rfl le_rfl (hL₀ _ h0).2.1.2.2.1.1⟩
    | succ k hk ih =>
      have h1 : r+(k:ℝ)⁻¹ ≤ 2/L := by
        rw [show (2:ℝ)/L = r+r by unfold r;ring]
        unfold r
        gcongr
      have hc := h1.trans b.le
      have hh := hL₀ k (h0.trans hk)
      obtain ⟨ba,cb⟩ := hh.1 _ (by linarith) (hc.trans (min_le_left ..))
        (by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp (hc.trans (min_le_right ..)))
        ih.1 ih.2
      have hn : r + ((k+1:ℕ):ℝ)⁻¹ ≤ r+(k:ℝ)⁻¹-2*width k := by linarith [hh.2.1.2.1]
      exact ⟨ba.mono le_rfl hn le_rfl,cb.mono le_rfl hn le_rfl⟩
  refine ⟨r,hr,fun N => ?_⟩
  have hN : N ≤ (L+N)^power D :=
    (Nat.le_add_left _ _).trans (Nat.le_self_pow (by unfold power;omega) _)
  exact (ind (L+N) (by omega)).1.mono hN (le_add_of_nonneg_right (by positivity)) le_rfl

end Ext

/-! ## Factorial bounds and the analytic limit -/

theorem cauchy_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : C d → E} {r B δ : ℝ} (hd : 0 < δ) (hb : 0 < B)
    (h : AnalyticOnNhd ℂ f (tube d r)) (hf : ∀ z ∈ tube d r, ‖f z‖ ≤ B)
    (n : ℕ) (z : C d) (hz : ‖im z‖ + n*δ < r) :
    ‖iteratedFDeriv ℂ n f z‖ ≤ B*(2/δ)^n := by
  induction n generalizing z with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact hf _ (by simpa [tube] using hz)
  | succ n ih =>
    push_cast at hz
    have b (y : C d) (hy : y ∈ ball z δ) : ‖im y‖ + n*δ < r := by
      have u := (im_norm (y-z)).trans_lt (mem_ball_iff_norm.mp hy)
      rw [map_sub] at u
      linarith [norm_le_norm_sub_add (im y) (im z)]
    rw [← norm_fderiv_iteratedFDeriv,
      show B*(2/δ)^(n+1) = 2*(B*(2/δ)^n)/δ by ring]
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball _ _ hd
    · intro y hy
      have h' : y ∈ tube d r := by
        change ‖im y‖ < r; nlinarith [b y hy, Nat.cast_nonneg (α:=ℝ) n]
      exact ((h.iteratedFDeriv n y h').differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [mem_closedBall,dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (ih y (b y hy)) (ih z (b z (mem_ball_self hd))))

namespace Ext
variable {u : Action d} {e : Ext u} {r B : ℝ} {N : ℕ}

theorem Band.cauchy (h : e.Band N r B) (hr : 0 < r) (hb : 0 < B)
    {m : ℕ} (hm : m ≤ N) (n : ℕ) (x : R d) :
    ‖iteratedFDeriv ℂ (n+1) (e.T m) (cx x)‖ ≤
      B * (4*Real.exp 1/r)^n * n.factorial := by
  rw [← norm_iteratedFDeriv_fderiv]
  by_cases hn : n = 0
  · subst n
    simpa [D] using (h m hm _ (tube_real hr x)).2
  have hn' : 0 < (n:ℝ) := by positivity
  have a : ‖im (cx x)‖ + (n:ℝ)*(r/(2*n)) < r := by
    rw [im_cx,norm_zero,zero_add]
    field_simp
    linarith
  apply (cauchy_aux (by positivity : 0 < r/(2*(n:ℝ))) hb
    (h.Dholo m hm) (fun z hz => (h m hm z hz).2) n (cx x) a).trans
  have f := Real.pow_div_factorial_le_exp n (by positivity) n
  rw [show Real.exp n = (Real.exp 1)^n by rw [← Real.exp_nat_mul,mul_one],
    div_le_iff₀ (by positivity)] at f
  rw [show (2:ℝ)/(r/(2*n)) = 4/r*n by field_simp <;> ring,show 4*Real.exp 1/r = 4/r*Real.exp 1 by ring,
    mul_pow,mul_pow,← mul_assoc,← mul_assoc, mul_assoc (B*(4/r)^n)]
  gcongr

end Ext

namespace Ext
variable {u : Action d} {e : Ext u} {r B : ℝ} {N : ℕ}

theorem Band.restrict (h : e.Band N r B) (hr : 0 < r)
    {m : ℕ} (hm : m ≤ N) (n : ℕ) (x : R d) :
    ‖iteratedFDeriv ℝ n (u.F m) x‖ ≤ ‖iteratedFDeriv ℂ n (e.T m) (cx x)‖ := by
  have a : ContDiffAt ℂ n (e.T m) (cx x) := (e.analytic_real _ _).contDiffAt
  have b : ContDiffAt ℝ n (e.T m ∘ cx) x :=
    (a.restrict_scalars ℝ).comp x cx.contDiff.contDiffAt
  have c : ContDiffOn ℝ n (e.T m) (tube d r) :=
    fun z hz => ((h m hm z hz).1.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have o := tube_open (d:=d) r
  have o' := o.preimage cx.continuous
  have p := cx.iteratedFDerivWithin_comp_right c o.uniqueDiffOn o'.uniqueDiffOn (tube_real hr x)
    (i:=n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n o' (show x ∈ cx ⁻¹' tube d r from tube_real hr x),
    iteratedFDerivWithin_of_isOpen n o (tube_real hr x)] at p
  have hn : ‖(cx (d:=d))‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by simp [cx_norm])
  have hr' : ‖(re (d:=d))‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z => by simpa using re_norm z)
  rw [show u.F m = re ∘ e.T m ∘ cx by ext y : 1; simp [e.Treal,re_cx],
    re.iteratedFDeriv_comp_left b le_rfl,p]
  apply (re.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) hr').trans
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [← a.restrictScalars_iteratedFDeriv (𝕜:=ℝ),Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
    (fun _ _ => norm_nonneg _) (fun _ _ => hn))

theorem Band.real_est (h : e.Band N r B) (hr : 0 < r) (hb : 0 < B)
    (hs : ContDiff ℝ ∞ (u.F 1)) (hN : 0 < N) (n : ℕ) (x : R d) :
    ‖iteratedFDeriv ℝ (n+1) (u.av N) x‖ ≤
      B * (4*Real.exp 1/r)^n * n.factorial := by
  rw [u.av_diff hs _ (Nat.succ_pos _) x]
  exact mean_le hN fun m hm =>
    (h.restrict hr hm.le (n+1) x).trans (h.cauchy hr hb hm.le n x)

end Ext

namespace Ext
variable {u : Action d} {e : Ext u} {r B K : ℝ}

theorem factorial (c : u.Control K) {D : ℕ} (net : Net u.a D)
    (hs : ContDiff ℝ ∞ (u.F 1)) (hr : 0 < r) (hb : 0 < B)
    (h : ∀ N, e.Band N r B) (n : ℕ) (x : R d) :
    ‖iteratedFDeriv ℝ (n+1) u.H x‖ ≤ B*(4*Real.exp 1/r)^n*n.factorial := by
  let g := fun x => u.H x + -(u.H 0)
  have hH := c.smoothH hs net
  have hg : ContDiff ℝ ∞ g := hH.add contDiff_const
  let N (t : ℕ) := (2^t)^(D+1)
  let f (t : ℕ) := u.av (N t) - g
  have hN (t) : 0 < N t := by unfold N; positivity
  have hf : ∀ t, ContDiff ℝ ∞ (f t) := fun t => (u.av_smooth hs _).sub hg
  have fast : Fast f := by
    have ht : Tendsto (fun t : ℕ => 2^t) atTop (atTop : Filter ℕ) :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    refine ⟨3/4,by norm_num,by norm_num,?_⟩
    filter_upwards [ht.eventually (c.rate net),
      Action.slow_scale (a:=(2:ℝ)⁻¹) (by norm_num) (by norm_num : (2:ℝ)⁻¹ < 3/4)
        (3*K+1)] with t h1 h2
    intro y
    change ‖u.av (N t) y - (u.H y + -u.H 0)‖ ≤ _
    rw [← sub_eq_add_neg]
    refine (h1 y).trans ?_
    simpa [div_eq_mul_inv] using h2
  have de (j : ℕ) (hj : 0 < j) (t : ℕ) (y : R d) :
      iteratedFDeriv ℝ j (f t) y =
        iteratedFDeriv ℝ j (u.av (N t)) y - iteratedFDeriv ℝ j u.H y := by
    unfold f
    rw [iteratedFDeriv_sub_apply (((u.av_smooth hs _).of_le (finite_lt j).le).contDiffAt)
       (hg.of_le (finite_lt j).le).contDiffAt]
    unfold g
    rw [plus_fixed hj]
  have slow : Slow f := by
    rintro (_|i) hi b h1
    · omega
    obtain ⟨L,hL⟩ := (periodic_good (hH.continuous_iteratedFDeriv (finite_lt (i+1)).le)
      (jet_periodic u.Ht hi)).2
    filter_upwards [Action.slow_scale zero_lt_one h1
      (B*(4*Real.exp 1/r)^i*i.factorial+L)] with t ht
    intro y
    rw [de (i+1) hi]
    rw [one_pow,mul_one] at ht
    exact (norm_sub_le _ _).trans ((add_le_add
      ((h (N t)).real_est hr hb hs (hN t) i y) (hL y)).trans ht)
  obtain ⟨a,ha,ha',h'⟩ := fast_all (n+1) fast hf slow
  have lim : Tendsto (fun t => iteratedFDeriv ℝ (n+1) (u.av (N t)) x) atTop
      (𝓝 (iteratedFDeriv ℝ (n+1) u.H x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha')
    filter_upwards [h'] with t ht
    rw [← de _ (Nat.succ_pos _)]
    exact ht x
  exact le_of_tendsto lim.norm (Eventually.of_forall fun t =>
    (h _).real_est hr hb hs (hN t) n x)

end Ext

def formal (f : R d → R d) (x : R d) : FormalMultilinearSeries ℝ (R d) (R d) :=
  fun n => (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f x

def line (f : R d → R d) (x v : R d) (t : ℝ) := f (x+t • v)

theorem line_smooth {f : R d → R d} (hf : ContDiff ℝ ∞ f) (x v : R d) :
    ContDiff ℝ ∞ (line f x v) := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem line_deriv {f : R d → R d} (hf : ContDiff ℝ ∞ f) (x v : R d) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    iteratedDerivWithin n (line f x v) (Icc (0:ℝ) 1) t =
      iteratedFDeriv ℝ n f (x+t • v) (fun _ => v) := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    ((line_smooth hf x v).of_le (finite_lt n).le).contDiffAt ht,
    iteratedDeriv_eq_iteratedFDeriv]
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have e : line f x v = (fun z => f (x+z)) ∘ L := rfl
  rw [e,L.iteratedFDeriv_comp_right (f:=fun z => f (x+z))
    (hf.comp (contDiff_const.add contDiff_id)) t (finite_lt n).le,
    iteratedFDeriv_comp_add_left]
  simp [L]

theorem line_eval {f : R d → R d} (hf : ContDiff ℝ ∞ f) (x v : R d) (n : ℕ) :
    taylorWithinEval (line f x v) n (Icc (0:ℝ) 1) 0 1 =
      ∑ j ∈ Finset.range (n+1), formal f x j (fun _ => v) := by
  induction n with
  | zero =>
    rw [taylor_within_zero_eval,Finset.sum_range_one]
    simp [formal,line]
  | succ n ih =>
    rw [taylorWithinEval_succ,ih,Finset.sum_range_succ _ (n+1),line_deriv hf _ _ _ _ (by simp)]
    simp [formal,Nat.factorial_succ]

def Growth (f : R d → R d) (B A : ℝ) : Prop :=
  ∀ n : ℕ, ∀ x, ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ B*A^n*n.factorial

theorem line_error {f : R d → R d} {A B : ℝ} (hf : ContDiff ℝ ∞ f)
    (g : Growth f B A) (x v : R d) (n : ℕ) :
    ‖f (x+v) - ∑ j ∈ Finset.range (n+1), formal f x j (fun _ => v)‖ ≤
      B*‖v‖*(A*‖v‖)^n := by
  have h (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (n+1) (line f x v) (Icc (0:ℝ) 1) y‖ ≤
        B*A^n*n.factorial*‖v‖^(n+1) := by
    rw [line_deriv hf _ _ _ _ hy]
    apply (ContinuousMultilinearMap.le_opNorm _ _).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (g n _) (by positivity)
  have p := taylor_mean_remainder_bound (n:=n) zero_le_one
    ((line_smooth hf x v).of_le (by simpa using (finite_lt (n+1)).le)).contDiffOn
    (x:=1) (by simp) h
  rw [line_eval hf,show line f x v 1 = f (x+v) by simp [line]] at p
  apply p.trans
  rw [sub_zero,one_pow,mul_one,pow_succ,mul_pow]
  field_simp
  exact le_rfl


theorem Growth.analytic {f : R d → R d} {A B : ℝ} (g : Growth f B A)
    (hf : ContDiff ℝ ∞ f) (ha : 0 < A) (hb : 0 < B) : ContDiff ℝ ⊤ f := by
  apply AnalyticOnNhd.contDiff
  intro x _
  let p := formal f x
  have hr : 0 < p.radius := by
    refine radius_pos_of_est (B:=B/A) ha ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain _|n := n
    · omega
    unfold p formal
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (mul_le_mul_of_nonneg_left (g n x) (by positivity)).trans
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
    nlinarith
  refine ⟨p,min p.radius (ENNReal.ofReal A⁻¹),min_le_left _ _,
    lt_min hr (by positivity),?_⟩
  intro v hv
  have hm := lt_min_iff.mp (mem_eball.mp hv)
  have hv' : v ∈ eball (0 : R d) (ENNReal.ofReal A⁻¹) := hm.2
  rw [Metric.eball_ofReal,mem_ball,dist_zero_right] at hv'
  have hv'' : A*‖v‖ < 1 := by
    rw [mul_comm]
    rw [← one_div] at hv'
    exact (lt_div_iff₀ ha).mp hv'
  have s := p.summable (x:=v) (mem_eball.mpr hm.1)
  rw [s.hasSum_iff_tendsto_nat,← tendsto_add_atTop_iff_nat 1]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t : Tendsto (fun n : ℕ => B*‖v‖*(A*‖v‖)^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=B*‖v‖)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hv'')
  apply squeeze_zero (fun _ => norm_nonneg _) _ t
  intro n
  rw [norm_sub_rev]
  exact line_error hf g x v n

theorem analytic (d : ℕ) (hd : 1 < d) (a : R d) (ha : IsDiophantine a)
    (h H : R d → R d) (hh : IsTorusC1DiffeoLift h H)
    (hg : ContDiff ℝ ⊤ (fun x => h (fun i => H x i + a i))) :
    ContDiff ℝ ⊤ h := by
  let u : Action d := ⟨a,h,H,hh⟩
  obtain ⟨K,c⟩ := u.control
  obtain ⟨D,net⟩ := has_net hd ha
  have hs : ContDiff ℝ ⊤ (u.F 1) := by
    suffices u.F 1 = fun x => h (fun i => H x i + a i) by rw [this]; exact hg
    ext x : 1
    simp [u,Action.F]
    rfl
  have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (u.F 1) := hs.of_le le_top
  obtain ⟨e⟩ := complexify hs
  let B := 2*(K*K)+1
  have hB : 0 < B := by unfold B;nlinarith
  obtain ⟨r,hr,b⟩ := e.uniform_band c le_rfl net
  have g : Growth u.H B (4*Real.exp 1/r) := Ext.factorial c net hsm hr hB b
  exact u.invert (g.analytic (c.smoothH hsm net) (by positivity) hB)

end Rigidity

theorem OMA.solution : type_of% @OMA.S_mo_58546.main := by
  exact Rigidity.analytic

