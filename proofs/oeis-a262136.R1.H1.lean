import OMAReductions.R_oeis_a262136_R1

-- Problem: oeis-a262136.R1.H1, Zhi-Wei Sun's alternating harmonic segment conjecture (i)
-- Upstream: reductions/oeis-a262136.R1.lean
-- Credit: @huangxp12
-- Source: https://oeis.org/A262136
-- uses note #2734498
-- uses note #2735262
-- @Cameron-Lyons proposed the paired arctangent transform and reported a local
-- classification here. The proof below was written independently from those ideas.
-- We use a dyadic separation, a derivative bound for the last unpaired term, and
-- a sharper odd-block rational bound, including the case of a singleton.

namespace Alt262136
open OMA.S_oeis_a262136

noncomputable def A (j k : ℕ) : ℝ :=
  (((-1 : ℚ)^j * S j k : ℚ) : ℝ)

def Q (j L : ℕ) : ℕ := j*(j-1) + 1 + (2*j-1)*L
def O (s h : ℕ) : ℕ := s*(s+2*h)-h-1

def Endpoint (s t b c : ℕ) : Prop :=
  (∃ u : ℕ, 1 ≤ u ∧ t+1 = s+2*u ∧ b = u ∧ c = Q s u) ∨
  (∃ h : ℕ, t = s+2*h ∧ b = s+h ∧ c = O s h)

noncomputable def F (x : ℝ) : ℝ := Real.arctan (Real.sqrt 3 * x) / Real.sqrt 3
noncomputable def G (x : ℝ) : ℝ := x - F x

def DisjointClaim : Prop :=
  ∀ j k s t : ℕ, 2 ≤ j → j ≤ k → k < s → s ≤ t →
  A j k = A s t → k = j+1 ∧ s = j*(j+1) ∧ t = s

private lemma ent_split {j m k : ℕ} (hj : j ≤ m) (hm : m ≤ k) :
    S j k = S j m + S (m+1) k := by
  unfold S
  have he : Finset.Icc j k = Finset.Icc j m ∪ Finset.Icc (m+1) k := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc j m) (Finset.Icc (m+1) k) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc]
    omega
  rw [he, Finset.sum_union hd]

private def entB (j k : ℕ) : ℚ := (-1:ℚ)^j * S j k

private lemma ent_bounds {j k : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) :
    0 < entB j k ∧ entB j k ≤ 1 / (j : ℚ) := by
  have h0 : (0:ℚ) < j := by positivity
  have sq : (-1:ℚ)^j * (-1:ℚ)^j = 1 := by rw [← mul_pow]; norm_num
  have he : (-1:ℚ)^j * S j j = 1 / (j:ℚ) := by
    simp only [S, Finset.Icc_self, Finset.sum_singleton]
    rw [← mul_div_assoc, sq]
  by_cases hs : j = k
  · subst k
    unfold entB
    rw [he]
    exact ⟨by positivity, le_rfl⟩
  have pred := ent_bounds (j:=j+1) (k:=k) (by omega) (by omega)
  have hlt : 1 / ((j+1:ℕ):ℚ) < 1 / (j:ℚ) :=
    one_div_lt_one_div_of_lt h0 (by push_cast; linarith)
  have recB : entB j k = 1 / (j : ℚ) - entB (j+1) k := by
    unfold entB
    rw [ent_split (m:=j) le_rfl hk, mul_add, he, pow_succ]
    ring
  rw [recB]
  constructor <;> linarith
termination_by k-j
decreasing_by omega

private lemma ent_pos {j k : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) (hp : Even j) :
    0 < S j k := by
  have hb := (ent_bounds hj hk).1
  simpa only [entB,hp.neg_one_pow,one_mul] using hb

private lemma ent_neg {j k : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) (hp : Odd j) :
    S j k < 0 := by
  have hb := (ent_bounds hj hk).1
  simpa [entB,hp.neg_one_pow] using hb

private lemma ent_ne {j k : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) : S j k ≠ 0 := by
  rcases Nat.even_or_odd j with he | ho
  · exact ne_of_gt (ent_pos hj hk he)
  · exact ne_of_lt (ent_neg hj hk ho)

private lemma ent_abs {j k : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) :
    A j k = ((|S j k| : ℚ):ℝ) := by
  rcases Nat.even_or_odd j with he | ho
  · rw [A, he.neg_one_pow, one_mul, abs_of_pos (ent_pos hj hk he)]
  · rw [A, ho.neg_one_pow, neg_one_mul, abs_of_neg (ent_neg hj hk ho)]

private lemma ent_range {j k : ℕ} (hj : 2 ≤ j) (hk : j ≤ k) :
    -(1/2:ℚ) < S j k ∧ S j k ≤ 1/2 := by
  have hb := (ent_bounds hj hk).2
  rcases Nat.even_or_odd j with he | ho
  · rw [entB, he.neg_one_pow, one_mul] at hb
    exact ⟨by linarith [ent_pos hj hk he], hb.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj))⟩
  · have hj' : 2 < j := by
      rcases ho with ⟨m,hm⟩
      omega
    have hlt : 1 / (j : ℚ) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hj')
    rw [entB, ho.neg_one_pow, neg_one_mul] at hb
    constructor <;> linarith [ent_neg hj hk ho]

private lemma ent_fract {x y : ℚ} (hx : -(1/2:ℚ) < x ∧ x ≤ 1/2)
    (hy : -(1/2:ℚ) < y ∧ y ≤ 1/2) (he : Int.fract x = Int.fract y) : x = y := by
  unfold Int.fract at he
  have dl : ((-1:ℤ) : ℚ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) := by push_cast; linarith
  have du : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) < ((1:ℤ) : ℚ) := by push_cast; linarith
  norm_cast at dl du
  have h : ⌊x⌋ = ⌊y⌋ := by omega
  rw [h] at he
  exact sub_left_inj.mp he

private lemma ent_disjoint (h : DisjointClaim) {j k s t : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (hks : k < s) (hst : s ≤ t) (he : |S j k| = |S s t|) :
    k = j+1 ∧ s = j*(j+1) ∧ t = s ∧ 0 < S s t := by
  have hs : 2 ≤ s := by omega
  have ha : A j k = A s t := by rw [ent_abs hj hjk, ent_abs hs hst, he]
  obtain ⟨hk,hsq,ht⟩ := h j k s t hj hjk hks hst ha
  have hev : Even s := by
    rw [hsq]
    rcases Nat.even_or_odd j with h1|h1
    · exact h1.mul_right _
    · exact h1.add_one.mul_left _
  exact ⟨hk,hsq,ht,ent_pos hs hst hev⟩

private lemma ent_strict {j k t : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (hkt : k < t) :
    S j k ≠ S j t := by
  rw [ent_split hjk hkt.le]
  exact fun e => ent_ne (j:=k+1) (k:=t) (by omega) (by omega) (by linarith)

lemma main_of_disjoint (h : DisjointClaim) : OMA.R_oeis_a262136_R1.H1 := by
  intro j k s t aj as' hjs hd hfr
  unfold Adm at aj as'
  have hjk : j ≤ k := aj.2.2
  have hst : s ≤ t := as'.2.2
  have hj : 2 ≤ j := by
    by_contra hc
    have hj' : j=1 := by omega
    have hk' : k=1 := by omega
    have hs' : 2 ≤ s := by
      by_contra hc'
      exact hd (Prod.ext (by omega) (by omega))
    have hf : Int.fract (0:ℚ) = Int.fract (S s t) := by
      rw [hj', hk', show S 1 1 = (-1:ℚ) by norm_num [S]] at hfr
      rw [← hfr]
      norm_num [Int.fract]
    exact ent_ne hs' hst (ent_fract (by norm_num) (ent_range hs' hst) hf).symm
  have hs : 2 ≤ s := by omega
  have he := ent_fract (ent_range hj hjk) (ent_range hs hst) hfr
  refine ⟨he, ?_⟩
  have hls : j < s := by
    by_contra hn
    have hjs' : s = j := by omega
    subst s
    rcases lt_trichotomy k t with hk|hk|hk
    · exact ent_strict hj hjk hk he
    · exact hd (Prod.ext rfl hk)
    · exact ent_strict hj hst hk he.symm
  by_cases hks : k < s
  · obtain ⟨hk,hsq,ht,hpos⟩ := ent_disjoint h hj hjk hks hst (congrArg abs he)
    constructor
    · intro ho
      exact False.elim (by linarith [ent_neg hj hjk ho])
    · intro _
      exact Or.inl ⟨hk,hsq,ht.trans hsq⟩
  have hpre : S j k = S j (s-1) + S s k := by
    rw [ent_split (m:=s-1) (by omega) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hne := ent_ne (j:=j) (k:=s-1) hj (by omega)
  rcases lt_trichotomy k t with hkt|hkt|hkt
  · have e : S j (s-1) = S (k+1) t := by
      have hu := ent_split (j:=s) (m:=k) (k:=t) (by omega) hkt.le
      linarith
    obtain ⟨hk,hsq,ht,hpos⟩ := ent_disjoint h hj (by omega) (by omega) (by omega) (congrArg abs e)
    constructor
    · intro ho
      exact False.elim (by linarith [ent_neg hj (show j ≤ s-1 by omega) ho])
    · intro _
      exact Or.inr ⟨by omega,by omega,by omega⟩
  · subst t
    exact False.elim (hne (by linarith))
  · have e : S j (s-1) = - S (t+1) k := by
      have hu := ent_split (j:=s) (m:=t) (k:=k) hst hkt.le
      linarith
    have ea : |S j (s-1)| = |S (t+1) k| := by rw [e, abs_neg]
    obtain ⟨hk,hsq,ht,hpos⟩ := ent_disjoint h hj (by omega) (by omega) (by omega) ea
    constructor
    · intro _
      exact ⟨by omega,by omega,by omega,by omega⟩
    · intro hev
      exact False.elim (by linarith [ent_pos hj (show j ≤ s-1 by omega) hev])

private lemma dyadic_sign (i : ℕ) : padicNorm 2 ((-1 : ℚ)^i) = 1 := by
  induction i with
  | zero => rw [pow_zero, padicNorm.one]
  | succ i ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.neg, padicNorm.one, one_mul]

-- Scaling by the highest power of two turns every other term into
-- an element of the open unit ball for the 2-adic norm.
private lemma dyadic_small {i n : ℕ} (hi : 0 < i) (hi' : i < 2*(2^n))
    (hne : i ≠ 2^n) :
    padicNorm 2 ((↑(2^n : ℕ) : ℚ) * ((-1 : ℚ)^i / i)) < 1 := by
  have nd : ¬ (2^n : ℕ) ∣ i := by
    rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; omega
    have hu1 : u ≠ 1 := by rintro rfl; simp at hu; contradiction
    have lo := Nat.mul_le_mul_left (2^n) (show 2 ≤ u by omega)
    rw [← hu, Nat.mul_comm _ 2] at lo
    omega
  have self := (@padicNorm.dvd_iff_norm_le 2 _ n (↑(2^n : ℕ))).mp dvd_rfl
  have other := mt (@padicNorm.dvd_iff_norm_le 2 _ n i).mpr
    (show ¬ (↑(2^n : ℕ) : ℤ) ∣ (i : ℤ) by exact_mod_cast nd)
  rw [Int.cast_natCast] at self other
  have lt := lt_of_le_of_lt self (lt_of_not_ge other)
  rw [padicNorm.mul, padicNorm.div, dyadic_sign, ← mul_div_assoc, mul_one]
  exact (div_lt_one (lt_of_le_of_lt (padicNorm.nonneg _) lt)).mpr lt

lemma dyadic_bound {j k s t : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (hks : k < s) (hst : s ≤ t) (eq : A j k = A s t) : t < 2*s := by
  by_contra! hu
  let n := Nat.log 2 t
  let x := 2^n
  have hx : x ≤ t := Nat.pow_log_le_self 2 (by
    have := lt_of_lt_of_le (show 0 < s by omega) hst
    omega)
  have ht : t < 2*x := by
    dsimp [x, n]
    rw [Nat.mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hm : x ∈ Finset.Icc s t := Finset.mem_Icc.mpr ⟨by omega,hx⟩
  let f (i : ℕ) : ℚ := (x : ℚ) * ((-1 : ℚ)^i / i)
  have hlo : padicNorm 2 ((x : ℚ) * S j k) < 1 := by
    rw [S, Finset.mul_sum]
    refine padicNorm.sum_lt' (fun i hi => ?_) one_pos
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hi
    exact dyadic_small (n:=n) (i:=i) (by omega) (show i < 2*x by omega) (show i ≠ x by omega)
  have hrest : padicNorm 2 (∑ i ∈ (Finset.Icc s t).erase x, f i) < 1 := by
    refine padicNorm.sum_lt' (fun i hi => ?_) one_pos
    obtain ⟨c,h⟩ := Finset.mem_erase.mp hi
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp h
    exact dyadic_small (n:=n) (i:=i) (by omega) (show i < 2*x by omega) c
  have hunit : padicNorm 2 (f x) = 1 := by
    have hn : (x : ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    rw [show f x = (-1 : ℚ)^x by unfold f; field_simp, dyadic_sign]
  have hhi : padicNorm 2 ((x : ℚ) * S s t) = 1 := by
    rw [S, Finset.mul_sum]
    change padicNorm 2 (∑ i ∈ Finset.Icc s t, f i) = 1
    rw [← Finset.add_sum_erase _ f hm, padicNorm.add_eq_max_of_ne (hrest.trans_eq hunit.symm).ne']
    rw [hunit, max_eq_left hrest.le]
  have he : (-1 : ℚ)^j * S j k = (-1 : ℚ)^s * S s t := by
    unfold A at eq
    exact_mod_cast eq
  have he' := congrArg (fun y : ℚ => padicNorm 2 ((x : ℚ)*y)) he
  rw [mul_left_comm, mul_left_comm (x : ℚ), padicNorm.mul, padicNorm.mul (p:=2) ((-1 : ℚ)^s),
    dyadic_sign, dyadic_sign, one_mul, one_mul, hhi] at he'
  exact hlo.ne he'

private lemma calcMvt (f d : ℝ → ℝ) {x y : ℝ} (hxy : x < y)
    (hd : ∀ t ∈ Set.Icc x y, HasDerivAt f (d t) t) :
    ∃ t ∈ Set.Ioo x y, d t = (f y - f x) / (y - x) :=
  exists_hasDerivAt_eq_slope f d hxy
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)

private lemma calcPositive (f d : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (hz : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (d t) t)
    (hp : ∀ t ∈ Set.Ioo 0 x, 0 < d t) : 0 < f x := by
  obtain ⟨t,ht,he⟩ := calcMvt f d hx hd
  rw [hz, sub_zero, sub_zero] at he
  exact (lt_div_iff₀ hx).mp ((hp t ht).trans_eq he) |>.trans_eq' (zero_mul x)

private lemma calcF (x : ℝ) : HasDerivAt F (1 / (1 + 3*x^2)) x := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  refine (((hasDerivAt_id' x).const_mul (Real.sqrt 3)).arctan.div_const
    (Real.sqrt 3)).congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), mul_one, mul_div_cancel_right₀ _ hs]

private lemma calcG (x : ℝ) : HasDerivAt G (3*x^2/(1+3*x^2)) x := by
  refine ((hasDerivAt_id' x).sub (calcF x)).congr_deriv ?_
  have hd : 0 < 1+3*x^2 := by positivity
  field_simp
  ring

private lemma calcGPos {x : ℝ} (hx : 0 < x) : 0 < G x := by
  apply calcPositive G (fun t => 3*t^2/(1+3*t^2)) hx (by simp [G,F]) (fun t _ => calcG t)
  intro t ht
  have : 0 < t := ht.1
  positivity

lemma G_bounds {x : ℝ} (hx : 0 < x) :
    0 < G x ∧ G x < x^3 ∧ x^3/(1+3*x^2) ≤ G x := by
  refine ⟨calcGPos hx, ?_, ?_⟩
  · apply sub_pos.mp
    apply calcPositive (fun t => t^3 - G t) (fun t => 9*t^4/(1+3*t^2)) hx (by simp [G,F])
    · intro t _
      refine (((hasDerivAt_id' t).pow 3).sub (calcG t)).congr_deriv ?_
      norm_num
      have hd : 0 < 1+3*t^2 := by positivity
      field_simp
      ring
    · intro t ht
      have : 0 < t := ht.1
      positivity
  · apply (div_le_iff₀ (by positivity : 0 < 1+3*x^2)).mpr
    apply le_of_lt
    apply sub_pos.mp
    apply calcPositive (fun t => G t * (1+3*t^2) - t^3)
      (fun t => 6*t*G t) hx (by simp [G,F])
    · intro t _
      have hg := (((hasDerivAt_id' t).pow 2).const_mul 3).const_add 1
      refine (((calcG t).mul hg).sub ((hasDerivAt_id' t).pow 3)).congr_deriv ?_
      norm_num
      have hd : 0 < 1+3*t^2 := by positivity
      field_simp
      ring
    · intro t ht
      exact mul_pos (mul_pos (by norm_num) ht.1) (calcGPos ht.1)

lemma G_mono {x y : ℝ} (hx : 0 < x) (hxy : x < y) : G x / x < G y / y := by
  obtain ⟨a,ha,he⟩ := calcMvt G (fun t => 3*t^2/(1+3*t^2)) hx (fun t _ => calcG t)
  obtain ⟨b,hb,hf⟩ := calcMvt G (fun t => 3*t^2/(1+3*t^2)) hxy (fun t _ => calcG t)
  rw [show G 0 = 0 by simp [G,F], sub_zero, sub_zero] at he
  have hlt : 3*a^2/(1+3*a^2) < 3*b^2/(1+3*b^2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ha.1, ha.2, hb.1]
  rw [he,hf,div_lt_div_iff₀ hx (sub_pos.mpr hxy)] at hlt
  rw [div_lt_div_iff₀ hx (hx.trans hxy)]
  linarith

lemma F_grow {x y : ℝ} (hx : 0 ≤ x) (hv : F x < F y) :
    x < y ∧ y - x ≤ (1+3*y^2)*(F y-F x) := by
  have hxy : x < y := by
    have h3 : 0 < Real.sqrt 3 := by positivity
    exact (mul_lt_mul_iff_right₀ h3).mp
      (Real.arctan_lt_arctan_iff.mp ((div_lt_div_iff_of_pos_right h3).mp hv))
  obtain ⟨t,ht,he⟩ := calcMvt F (fun z => 1/(1+3*z^2)) hxy (fun t _ => calcF t)
  have h := one_div_le_one_div_of_le (by positivity : 0 < 1+3*t^2)
    (show 1+3*t^2 ≤ 1+3*y^2 by nlinarith [ht.1,ht.2])
  rw [he,div_le_div_iff₀ (by positivity) (sub_pos.mpr hxy),one_mul,mul_comm] at h
  exact ⟨hxy,h⟩


private lemma calcSingle {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt (fun t => t - F (t/(1-t^2))) (x^4/(1+x^2+x^4)) x := by
  have hd : 0 < 1-x^2 := by nlinarith
  have hq := (hasDerivAt_id' x).fun_div (((hasDerivAt_id' x).pow 2).const_sub 1) hd.ne'
  refine ((hasDerivAt_id' x).sub ((calcF (x/(1-x^2))).comp x hq)).congr_deriv ?_
  norm_num
  have ha : 0 < 1 + 3 * (x / (1-x^2))^2 := by positivity
  have hb : 0 < 1+x^2+x^4 := by positivity
  field_simp
  ring

lemma G_single {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    0 < x - F (x/(1-x^2)) ∧ x - F (x/(1-x^2)) ≤ x^5/5 := by
  constructor
  · apply calcPositive (fun t => t - F (t/(1-t^2))) (fun t => t^4/(1+t^2+t^4))
      hx (by simp [F]) (fun _ ht => calcSingle ht.1 (ht.2.trans_lt hu))
    intro t ht
    have : 0 < t := ht.1
    positivity
  · apply le_of_lt
    apply sub_pos.mp
    apply calcPositive (fun t => t^5/5 - (t - F (t/(1-t^2))))
      (fun t => t^4 - t^4/(1+t^2+t^4)) hx (by simp [F])
    · intro t ht
      refine ((((hasDerivAt_id' t).pow 5).div_const 5).sub
        (calcSingle ht.1 (ht.2.trans_lt hu))).congr_deriv ?_
      norm_num
    · intro t ht
      have hp : 0 < t := ht.1
      rw [sub_pos, div_lt_iff₀ (by positivity)]
      exact lt_mul_of_one_lt_right (by positivity) (by linarith [pow_pos hp 2, pow_pos hp 4])

private lemma series_sign (s : ℕ) : (-1:ℝ)^s * (-1:ℝ)^s = 1 := by
  rw [← mul_pow]
  norm_num

private lemma series_peel {s t : ℕ} (ht : s < t) :
    A s t = 1 / (s : ℝ) - A (s+1) t := by
  have hS : S s t = (-1:ℚ)^s / (s:ℚ) + S (s+1) t := by
    have hI : Finset.Icc s t = insert s (Finset.Icc (s+1) t) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    unfold S
    rw [hI, Finset.sum_insert (by simp)]
  unfold A
  rw [hS]
  push_cast
  rw [mul_add, ← mul_div_assoc, series_sign, pow_succ]
  ring

lemma A_one {s : ℕ} (_hs : 2 ≤ s) : A s s = 1 / (s : ℝ) := by
  unfold A S
  rw [Finset.Icc_self, Finset.sum_singleton]
  push_cast
  rw [← mul_div_assoc, series_sign]

private lemma series_diff {s : ℕ} (hs : 2 ≤ s) :
    1 / (s : ℝ) - 1 / ((s:ℝ)+1) = 1 / ((s:ℝ)*(s+1)) := by
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  field_simp
  ring

lemma A_pair {s t : ℕ} (hs : 2 ≤ s) (ht : s+2 ≤ t) :
    A s t = 1 / ((s : ℝ)*(s+1)) + A (s+2) t := by
  rw [series_peel (s:=s) (t:=t) (by omega), series_peel (s:=s+1) (t:=t) (by omega)]
  push_cast
  rw [← series_diff hs]
  ring

lemma A_two {s : ℕ} (hs : 2 ≤ s) : A s (s+1) = 1 / ((s : ℝ)*(s+1)) := by
  rw [series_peel (by omega), A_one (by omega)]
  push_cast
  exact series_diff hs

lemma A_range {s t : ℕ} (hs : 2 ≤ s) (ht : s ≤ t) :
    0 < A s t ∧ A s t ≤ 1 / (s : ℝ) := by
  induction ht using Nat.decreasingInduction with
  | self =>
    rw [A_one hs]
    have : 0 < t := by omega
    exact ⟨by positivity, le_rfl⟩
  | of_succ i hi ih =>
    obtain ⟨hp,hu⟩ := ih (by omega)
    have hlt : 1 / ((i+1:ℕ):ℝ) < 1 / (i:ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast (show 0 < i by omega))
        (by exact_mod_cast Nat.lt_succ_self i)
    rw [series_peel hi]
    exact ⟨sub_pos.mpr (hu.trans_lt hlt), sub_le_self _ hp.le⟩

private lemma series_odd_lower {j : ℕ} (hj : 2 ≤ j) (h : ℕ) :
    1 / ((j+2*h : ℕ) : ℝ) ≤ A j (j+2*h) := by
  induction h generalizing j with
  | zero => simp [A_one hj]
  | succ h ih =>
    rw [A_pair hj (by omega), show j + 2*(h+1) = j+2+2*h by omega]
    exact (ih (j:=j+2) (by omega)).trans (le_add_of_nonneg_left (by positivity))

lemma cut_even {j k s t : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (hks : k < s) (hst : s ≤ t) (eq : A j k = A s t) :
    ∃ L : ℕ, 1 ≤ L ∧ k+1=j+2*L := by
  by_cases odd : (k-j) % 2 = 0
  · have hl := series_odd_lower hj ((k-j)/2)
    rw [show j+2*((k-j)/2) = k by omega, eq] at hl
    have hu := (A_range (s:=s) (by omega) hst).2
    have hv : 1 / (s:ℝ) < 1 / (k:ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hks)
    exact False.elim ((not_le_of_gt hv) (hl.trans hu))
  · exact ⟨(k+1-j)/2, by omega, by omega⟩

private noncomputable def seriesQ (x y : ℝ) := x*(x-1) + 1 + (2*x-1)*y

private lemma series_Q_cast {j : ℕ} (hj : 2 ≤ j) (L : ℕ) :
    (Q j L : ℝ) = seriesQ j L := by
  unfold Q seriesQ
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ j by omega),
    Nat.cast_sub (show 1 ≤ 2*j by omega), Nat.cast_one, Nat.cast_ofNat]

private lemma series_Q_pos {x y : ℝ} (hx : 2 ≤ x) (hy : 0 ≤ y) :
    0 < seriesQ x y := by
  have hp : 0 < x := by linarith
  have ha : 0 < x-1 := by linarith
  have hb : 0 < 2*x-1 := by linarith
  unfold seriesQ
  positivity

private lemma series_lower_step {x y : ℝ} (hx : 2 ≤ x) (hy : 0 ≤ y) :
    (y+1) / (x*(x+2*y+1)) ≤ 1 / (x*(x+1)) + y / ((x+2)*(x+2*y+1)) := by
  have hp : 0 < x := by linarith
  rw [← sub_nonneg, show 1 / (x*(x+1)) + y / ((x+2)*(x+2*y+1)) -
      (y+1) / (x*(x+2*y+1)) =
      (2*y) / (x*(x+1)*(x+2)*(x+2*y+1)) by
    field_simp
    ring]
  positivity

private lemma series_upper_step {x y : ℝ} (hx : 2 ≤ x) (hy : 0 ≤ y) :
    1 / (x*(x+1)) + y / seriesQ (x+2) y ≤ (y+1) / seriesQ x (y+1) := by
  have hp : 0 < x := by linarith
  have ha : 0 < seriesQ x (y+1) := series_Q_pos hx (by linarith)
  have hb : 0 < seriesQ (x+2) y := series_Q_pos (by linarith) hy
  rw [← sub_nonneg, show (y+1) / seriesQ x (y+1) -
      (1 / (x*(x+1)) + y / seriesQ (x+2) y) =
      3*y*(y+1) / (x*(x+1)*seriesQ x (y+1)*seriesQ (x+2) y) by
    field_simp
    unfold seriesQ
    ring]
  positivity

private noncomputable def seriesD (x y : ℝ) := x*(x+2*y)-y

private lemma series_O_cast {s : ℕ} (hs : 2 ≤ s) (h : ℕ) :
    (O s h : ℝ)+1 = seriesD s h := by
  have more : h+1 ≤ s*(s+2*h) := by nlinarith
  unfold O seriesD
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega)]
  push_cast
  rfl

private lemma series_D_pos {x y : ℝ} (hx : 2 ≤ x) (hy : 0 ≤ y) :
    0 < seriesD x y := by
  unfold seriesD
  nlinarith

private lemma series_odd_step {x y : ℝ} (hx : 2 ≤ x) (hy : 0 ≤ y) :
    1 / (x*(x+1)) + (x+2+y)/seriesD (x+2) y < (x+(y+1))/seriesD x (y+1) := by
  have hp : 0 < x := by linarith
  have ha : 0 < seriesD x (y+1) := series_D_pos hx (by linarith)
  have hb : 0 < seriesD (x+2) y := series_D_pos (by linarith) hy
  rw [← sub_pos, show (x+(y+1))/seriesD x (y+1) -
      (1 / (x*(x+1)) + (x+2+y)/seriesD (x+2) y) =
      (y+1)*(2*x+3*y+4) / (x*(x+1)*seriesD x (y+1)*seriesD (x+2) y) by
    field_simp
    unfold seriesD
    ring]
  positivity

lemma even_squeeze {j L k : ℕ} (hj : 2 ≤ j) (hL : 1 ≤ L) (hk : k+1=j+2*L) :
    (L : ℝ) / ((j : ℝ)*k) ≤ A j k ∧ A j k ≤ (L : ℝ) / Q j L := by
  induction L generalizing j k with
  | zero => omega
  | succ L ih =>
    by_cases h0 : L = 0
    · subst L
      have h : k = j+1 := by omega
      subst k
      rw [A_two hj, series_Q_cast hj]
      push_cast
      have hq : seriesQ j 1 = (j:ℝ)*(j+1) := by unfold seriesQ; ring
      rw [hq]
      exact ⟨le_rfl, le_rfl⟩
    have h2 : 2 ≤ j+2 := by omega
    obtain ⟨lo,hi⟩ := ih h2 (by omega) (k:=k) (by omega)
    have ke : (k:ℝ) = (j:ℝ)+2*L+1 := by
      exact_mod_cast (show k = j+2*L+1 by omega)
    rw [A_pair hj (by omega), series_Q_cast hj]
    rw [series_Q_cast h2] at hi
    push_cast at lo hi ⊢
    rw [ke] at lo ⊢
    have hreal : (2:ℝ) ≤ j := by exact_mod_cast hj
    exact ⟨(series_lower_step hreal (Nat.cast_nonneg L)).trans (add_le_add_right lo _),
      (add_le_add_right hi _).trans (series_upper_step hreal (Nat.cast_nonneg L))⟩

private lemma series_odd_bounds {s : ℕ} (hs : 2 ≤ s) (h : ℕ) :
    A s (s+2*h) ≤ ((s:ℝ)+h) / seriesD s h ∧
    (1 ≤ h → A s (s+2*h) < ((s:ℝ)+h) / seriesD s h) := by
  induction h generalizing s with
  | zero =>
    have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    constructor
    · simp only [mul_zero, add_zero, Nat.cast_zero, A_one hs, seriesD, sub_zero]
      field_simp
      exact le_rfl
    · omega
  | succ h ih =>
    have hl := (ih (s:=s+2) (by omega)).1
    have hreal : (2:ℝ) ≤ s := by exact_mod_cast hs
    rw [A_pair hs (by omega), show s+2*(h+1) = s+2+2*h by omega]
    push_cast at hl ⊢
    have x := lt_of_le_of_lt (add_le_add_right hl _) (series_odd_step hreal (Nat.cast_nonneg h))
    exact ⟨x.le, fun _ => x⟩

lemma odd_squeeze {s h : ℕ} (hs : 2 ≤ s) (hh : 1 ≤ h) :
    A s (s+2*h) < ((s : ℝ) + h) / ((O s h : ℝ)+1) := by
  rw [series_O_cast hs]
  exact (series_odd_bounds hs h).2 hh

-- Only the six rows 2 ≤ j < 8 remain.  The lists enumerate
-- 1 ≤ L < j, j+2L ≤ s ≤ j(j+2L-1)/L, and 0 ≤ t-s < s.
private def gapSmallTest (j L s t b c : ℕ) : Bool :=
  decide (b * Q j L ≤ L * c) ||
  decide (L * (c^2 + 3*b^2) ≤ (b*Q j L - L*c) * (j*(j+1))^2 * c) ||
  decide (L = 1 ∧ s < t ∧ (t-s)%2 = 0 ∧ b * Q j L ≤ L*c+1) ||
  decide (L = 1 ∧ t = s)

private def gapSmallCheck (j L s i : ℕ) : Bool :=
  if i % 2 = 0 then
    gapSmallTest j L s (s+i) (s+i/2) (O s (i/2))
  else
    gapSmallTest j L s (s+i) ((i+1)/2) (Q s ((i+1)/2))

private def gapSmallRow (j : ℕ) : Bool :=
  (List.range' 1 (j-1)).all fun L =>
    (List.range' (j+2*L) (j*(j+2*L-1)/L + 1 - (j+2*L))).all fun s =>
      (List.range s).all (gapSmallCheck j L s)

private lemma gapSmallTable : (List.range' 2 6).all gapSmallRow = true := by
  decide +kernel

lemma gap_small {j L s t b c : ℕ} (hj : 2 ≤ j) (hjt : j < 8)
    (hL : 1 ≤ L) (hLj : L < j)
    (hjs : j+2*L ≤ s) (hst : s ≤ t) (hts : t < 2*s)
    (hep : Endpoint s t b c) (hsb : L*s ≤ j*(j+2*L-1))
    (_hfrac : L*c < j*(j+2*L-1)*b)
    (hgap : L*c < b*Q j L)
    (hodd : L = 1 → (∃ h : ℕ, 1 ≤ h ∧ t = s+2*h) → L*c+1 < b*Q j L)
    (hsmall : (b*Q j L-L*c)*(j*(j+1))^2*c < L*(c^2+3*b^2)) :
    L = 1 ∧ t = s := by
  have hdiv : s ≤ j*(j+2*L-1)/L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    exact (Nat.mul_comm s L).trans_le hsb
  have a := List.all_eq_true.mp gapSmallTable j
    (List.mem_range'.mpr ⟨j-2, by omega, by simp only [one_mul]; omega⟩)
  unfold gapSmallRow at a
  have a' := List.all_eq_true.mp a L
    (List.mem_range'.mpr ⟨L-1, by omega, by simp only [one_mul]; omega⟩)
  have a'' := List.all_eq_true.mp a' s
    (List.mem_range'.mpr ⟨s-(j+2*L), by omega, by simp only [one_mul]; omega⟩)
  have a''' := List.all_eq_true.mp a'' (t-s) (List.mem_range.mpr (by omega))
  have z : gapSmallTest j L s t b c = true := by
    unfold gapSmallCheck at a'''
    rw [Nat.add_sub_of_le hst] at a'''
    rcases hep with ⟨u, hu, e, hb, hc⟩ | ⟨h, e, hb, hc⟩
    · rw [if_neg (by omega), show (t-s+1)/2 = u by omega] at a'''
      rw [hb, hc]
      exact a'''
    · rw [if_pos (by omega), show (t-s)/2 = h by omega] at a'''
      rw [hb, hc]
      exact a'''
  simp only [gapSmallTest, Bool.or_eq_true, decide_eq_true_eq] at z
  rcases z with ((h|h)|⟨h, hst', he, hc⟩)|h
  · exact (not_le_of_gt hgap h).elim
  · exact (not_le_of_gt hsmall h).elim
  · exact (not_le_of_gt (hodd h ⟨(t-s)/2, by omega, by omega⟩) hc).elim
  · exact h

-- The polynomial is concave in L. Check its values at L = 2 and L = j - 1.
private def gapPoly (j L : ℤ) : ℤ :=
  4*L*(j*(j+1))^2 - 5*((j*(j+2*L-1))^2 + 3*L^2)

private lemma gapPoly_nonneg (j L : ℤ) (hj : 8 ≤ j) (hL : 2 ≤ L) (hle : L < j) :
    0 ≤ gapPoly j L := by
  have hd : 0 ≤ j-8 := by omega
  have h2 : 0 ≤ gapPoly j 2 := by
    rw [show gapPoly j 2 =
      2692 + 2864*(j-8) + 779*(j-8)^2 + 82*(j-8)^3 + 3*(j-8)^4 by
        unfold gapPoly; ring]
    positivity
  have he : 0 ≤ gapPoly j (j-1) := by
    rw [show gapPoly j (j-1) =
      3297 + 13470*(j-8) + 6736*(j-8)^2 + 1334*(j-8)^3 + 119*(j-8)^4 + 4*(j-8)^5 by
        unfold gapPoly; ring]
    positivity
  have ha : 0 ≤ j-1-L := by omega
  have hb : 0 ≤ L-2 := by omega
  have hc : 0 < j-3 := by omega
  have h : 0 ≤ gapPoly j L * (j-3) := by
    rw [show gapPoly j L * (j-3) = gapPoly j 2 * (j-1-L) + gapPoly j (j-1) * (L-2) +
          5 * (4*j^2+3) * (j-3) * (j-1-L) * (L-2) by unfold gapPoly; ring]
    positivity
  exact nonneg_of_mul_nonneg_left h hc

private lemma gapPoly_nat {j L : ℕ} (hj : 8 ≤ j) (hL : 2 ≤ L) (hle : L < j) :
    5*((j*(j+2*L-1))^2 + 3*L^2) ≤ 4*L*(j*(j+1))^2 := by
  have h := gapPoly_nonneg (j : ℤ) (L : ℤ) (by omega) (by omega) (by omega)
  unfold gapPoly at h
  zify [show 1 ≤ j + 2*L by omega]
  exact sub_nonneg.mp h

private lemma gapForce {P D S K L c b : ℕ} (hL : 1 ≤ L)
    (hfrac : L*c < P*b) (hsmall : D*S^2*c < L*(c^2+3*b^2)) (hb : 4*b^2 ≤ K*c) :
    4*D*L*S^2 < K*(P^2+3*L^2) := by
  have hw : D*S^2*c*L < (P^2+3*L^2)*b^2 := calc
    _ < L*(c^2+3*b^2)*L := Nat.mul_lt_mul_of_pos_right hsmall hL
    _ ≤ _ := by nlinarith only [Nat.pow_le_pow_left hfrac.le 2]
  have hv : 4*D*L*S^2*c < K*(P^2+3*L^2)*c := calc
    _ = 4*(D*S^2*c*L) := by ring
    _ < 4*((P^2+3*L^2)*b^2) := Nat.mul_lt_mul_of_pos_left hw (by decide)
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (P^2+3*L^2) hb]
  exact Nat.lt_of_mul_lt_mul_right hv

private lemma gapEven {s u : ℕ} (hu : 1 ≤ u) (ht : 2*u ≤ s) :
    4*u^2 ≤ 1*Q s u := by
  have h4 : 4*u^2 ≤ s^2 := by nlinarith only [Nat.pow_le_pow_left ht 2]
  have hq : s ≤ (2*s-1)*u := le_trans (by omega) (Nat.le_mul_of_pos_right _ hu)
  have he : s*(s-1)+s = s^2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ s by omega), sq]
  unfold Q
  omega

private lemma gapOdd {s h : ℕ} (hs : 5 ≤ s) (ht : 2*h < s) :
    4*(s+h)^2 ≤ 5*O s h := by
  have hcs : h+1 ≤ s*(s+2*h) :=
    le_trans (show h+1 ≤ s by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hO : O s h + h + 1 = s*(s+2*h) := by unfold O; omega
  have h52 : 5*(h+1) ≤ s^2 := by rw [sq]; exact Nat.mul_le_mul hs (by omega)
  nlinarith only [hO, h52, Nat.mul_le_mul_left h ht.le]

lemma gap_large {j L s t b c : ℕ} (_hj : 2 ≤ j) (hjt : 8 ≤ j) (hL : 1 ≤ L) (hLj : L < j)
    (hjs : j+2*L ≤ s) (_hst : s ≤ t) (hts : t < 2*s)
    (hep : Endpoint s t b c) (_hsb : L*s ≤ j*(j+2*L-1))
    (hfrac : L*c < j*(j+2*L-1)*b)
    (hgap : L*c < b*Q j L)
    (hodd : L = 1 → (∃ h : ℕ, 1 ≤ h ∧ t = s+2*h) → L*c+1 < b*Q j L)
    (hsmall : (b*Q j L-L*c)*(j*(j+1))^2*c < L*(c^2+3*b^2)) :
    L = 1 ∧ t = s := by
  have hd : 1 ≤ b * Q j L - L * c := by omega
  have hl : L = 1 := by
    by_contra hn
    have hc : 4*b^2 ≤ 5*c := by
      rcases hep with ⟨u,hu,he,hu1,hu2⟩ | ⟨h,he,rfl,rfl⟩
      · rw [hu1,hu2]
        have hi := gapEven hu (show 2*u ≤ s by omega)
        omega
      · exact gapOdd (by omega) (by omega)
    have hm := gapForce hL hfrac hsmall hc
    have hp := gapPoly_nat hjt (show 2 ≤ L by omega) hLj
    have hw : 4*L*(j*(j+1))^2 ≤ 4*(b*Q j L-L*c)*L*(j*(j+1))^2 := by
      gcongr; exact Nat.le_mul_of_pos_right _ hd
    exact (not_lt_of_ge (hp.trans hw)) hm
  subst L
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hs : 5 ≤ (j*(j+1))^2 := by
    have h1 : 5 ≤ j*(j+1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    exact le_trans h1 (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  have hq : j + 2*1 - 1 = j+1 := by omega
  rcases hep with ⟨u,hu,he,hu1,hu2⟩ | ⟨h,he,rfl,rfl⟩
  · subst b; subst c
    have hm := gapForce (show 1 ≤ 1 by decide) hfrac hsmall (gapEven hu (show 2*u ≤ s by omega))
    rw [hq] at hm
    have hbound := Nat.mul_le_mul_right ((j*(j+1))^2) hd
    nlinarith only [hm, hs, hbound]
  · have hm := gapForce (show 1 ≤ 1 by decide) hfrac hsmall (gapOdd (s:=s) (h:=h) (by omega) (by omega))
    rw [hq] at hm
    have htwo : 2 ≤ (s+h)*Q j 1 - 1*O s h := by
      have := hodd rfl ⟨h, by omega, he⟩
      omega
    nlinarith only [hm, hs, Nat.mul_le_mul_right ((j*(j+1))^2) htwo]

lemma gap_bound {j L s t b c : ℕ} (hj : 2 ≤ j) (hL : 1 ≤ L) (hLj : L < j)
    (hjs : j+2*L ≤ s) (hst : s ≤ t) (hts : t < 2*s)
    (hep : Endpoint s t b c) (hsb : L*s ≤ j*(j+2*L-1))
    (hfrac : L*c < j*(j+2*L-1)*b)
    (hgap : L*c < b*Q j L)
    (hodd : L = 1 → (∃ h : ℕ, 1 ≤ h ∧ t = s+2*h) → L*c+1 < b*Q j L)
    (hsmall : (b*Q j L-L*c)*(j*(j+1))^2*c < L*(c^2+3*b^2)) :
    L = 1 ∧ t = s := by
  by_cases hjt : j < 8
  · exact gap_small hj hjt hL hLj hjs hst hts hep hsb hfrac hgap hodd hsmall
  · exact gap_large hj (by omega) hL hLj hjs hst hts hep hsb hfrac hgap hodd hsmall

/-- Rational denominators chosen so that arctangent addition uses its principal branch. -/
private lemma angle_add {a b u v : ℝ} (hu : 0 < u) (hv : v ≠ 0) (hb : b ≠ 0)
    (h3 : 3 / (u*v) < 1) (hab : a*(u*v-3)=b*(u+v)) :
    F (a/b) = F (1/u) + F (1/v) := by
  have e : Real.sqrt 3 * (1/u) * (Real.sqrt 3 * (1/v)) = 3 / (u*v) := by
    calc
      _ = (Real.sqrt 3)^2 / (u*v) := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold F
  rw [← add_div, Real.arctan_add (e.trans_lt h3), e]
  congr 2
  apply (eq_div_iff (by linarith : 1 - 3/(u*v) ≠ 0)).2
  field_simp
  linear_combination hab

private lemma posQ_angle {j L : ℕ} (_hj : 2 ≤ j) : 0 < Q j L := by unfold Q; omega

private lemma posO_angle {s h : ℕ} (hs : 2 ≤ s) : 0 < O s h := by
  have e : h + 1 < s * (s+2*h) := by nlinarith
  unfold O; omega

lemma F_even {j L k : ℕ} (hj : 2 ≤ j) (_hL : 1 ≤ L) (hk : k+1=j+2*L) :
    F ((L : ℝ) / Q j L) = F (1 / (2*(j : ℝ)-1)) - F (1 / (2*(k : ℝ)+1)) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hu : 0 < 2 * (j : ℝ) - 1 := by linarith
  have hv : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hq : 0 < (Q j L : ℝ) := by exact_mod_cast posQ_angle (L:=L) hj
  rw [sub_eq_add_neg, show -F (1/(2*(k:ℝ)+1)) = F (1 / -(2*(k:ℝ)+1)) by
    unfold F; rw [div_neg, mul_neg, Real.arctan_neg, neg_div]]
  apply angle_add hu (neg_ne_zero.mpr hv.ne') hq.ne'
  · apply lt_trans _ (by norm_num : (0:ℝ) < 1)
    exact div_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg hu (neg_lt_zero.mpr hv))
  · have hk' : (k : ℝ)+1 = j+2*(L:ℝ) := by exact_mod_cast hk
    unfold Q
    push_cast [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ 2*j)]
    rw [show (k : ℝ) = j+2*(L:ℝ)-1 by linarith]
    ring

lemma F_odd {s h : ℕ} (hs : 2 ≤ s) :
    F (((s : ℝ) + h) / (O s h : ℝ)) = F (1 / (2*(s : ℝ)-1)) + F (1 / (2*((s+2*h : ℕ) : ℝ)+1)) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hu : 0 < 2*(s:ℝ)-1 := by linarith
  have hv : 0 < 2*((s+2*h:ℕ):ℝ)+1 := by positivity
  have ho : 0 < (O s h : ℝ) := by exact_mod_cast posO_angle (h:=h) hs
  apply angle_add hu hv.ne' ho.ne'
  · rw [div_lt_iff₀ (mul_pos hu hv)]
    push_cast
    nlinarith
  · have e : h + 1 < s * (s+2*h) := by nlinarith
    unfold O
    push_cast [Nat.cast_sub (by omega : 1 ≤ s * (s+2*h)-h),
      Nat.cast_sub (by omega : h ≤ s * (s+2*h))]
    ring

/-- The error of a pair of consecutive reciprocal terms per unit of its mass. -/
private noncomputable def atom (j : ℕ) : ℝ := 1 / ((j:ℝ) * (j+1))
private noncomputable def loss (j : ℕ) : ℝ := G (atom j) / atom j

private lemma atom_pos {j : ℕ} (hj : 2 ≤ j) : 0 < atom j := by
  have : 0 < j := by omega
  unfold atom
  positivity

private lemma loss_pos {j : ℕ} (hj : 2 ≤ j) : 0 < loss j :=
  div_pos (G_bounds (atom_pos hj)).1 (atom_pos hj)

private lemma loss_lt_sq {j : ℕ} (hj : 2 ≤ j) : loss j < (atom j)^2 := by
  rw [loss, div_lt_iff₀ (atom_pos hj)]
  exact (G_bounds (atom_pos hj)).2.1.trans_eq (by ring)

private lemma loss_decreases {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) :
    loss j < loss i := by
  apply G_mono (atom_pos (by omega : 2 ≤ j))
  unfold atom
  have h : (i:ℝ) < j := by exact_mod_cast hij
  have h' : (2:ℝ) ≤ i := by exact_mod_cast hi
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

private lemma atom_loss (j : ℕ) (hj : 2 ≤ j) : atom j * loss j = atom j - F (atom j) := by
  unfold loss G
  rw [mul_div_cancel₀ _ (atom_pos hj).ne']

private lemma Q_one (j : ℕ) (hj : 2 ≤ j) : Q j 1 = j*(j+1) := by
  unfold Q
  rw [Nat.mul_sub, Nat.mul_one]
  have : j ≤ j*j := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_add, Nat.mul_one]
  omega

private lemma F_atom (j : ℕ) (hj : 2 ≤ j) :
    F (atom j) = F (1 / (2*(j : ℝ)-1)) - F (1 / (2*((j+1:ℕ):ℝ)+1)) := by
  have h := F_even (j:=j) (k:=j+1) (L:=1) hj le_rfl (by omega)
  rw [Q_one j hj] at h
  simpa only [atom,Nat.cast_one,Nat.cast_mul,Nat.cast_add] using h

/-- The final unpaired reciprocal costs less, relative to its mass, than a pair at that position. -/
private lemma singleton_error {s : ℕ} (hs : 2 ≤ s) :
    0 < A s s - F (((s+0:ℕ):ℝ) / O s 0) ∧
    A s s - F (((s+0:ℕ):ℝ) / O s 0) ≤ A s s * loss s := by
  have hp : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hp0 : (0:ℝ) < s := by linarith
  have h1 : 1 / (s:ℝ) < 1 := by rw [div_lt_iff₀ hp0]; linarith
  have eq : (((s+0:ℕ):ℝ) / O s 0) = (1/(s:ℝ))/(1-(1/(s:ℝ))^2) := by
    simp only [O, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
    rw [Nat.cast_sub (by nlinarith : 1 ≤ s*s), Nat.cast_one, Nat.cast_mul]
    have h2 : 0 < (s:ℝ)*s-1 := by nlinarith
    have h3 : 0 < 1 - (1/(s:ℝ))^2 := by nlinarith [show 0 < 1/(s:ℝ) by positivity]
    field_simp
  rw [eq, A_one hs]
  have h := G_single (by positivity) h1
  refine ⟨h.1,h.2.trans ?_⟩
  have hq := atom_pos hs
  have base : (atom s)^3 / (1+3*(atom s)^2) ≤ G (atom s) := (G_bounds hq).2.2
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right base hq.le) (by positivity : 0 ≤ 1/(s:ℝ)))
  unfold atom
  have h4 : 3 + (s:ℝ)^2*(s+1)^2 ≤ 5*(s:ℝ)^4 := by
    nlinarith [show 0 ≤ ((s:ℝ) - 2) * ((s:ℝ)^3 + (s:ℝ)^2 + s + 1) by
      exact mul_nonneg (by linarith) (by positivity)]
  field_simp
  nlinarith

private lemma F_even_split {j k r : ℕ} (hj : 2 ≤ j) (hr : 1 ≤ r)
    (hk : k+1 = j+2*(r+1)) :
    F (((r+1:ℕ):ℝ) / Q j (r+1)) = F (atom j) + F ((r:ℝ) / Q (j+2) r) := by
  rw [F_even hj (by omega) hk, F_atom j hj, F_even (j:=j+2) (k:=k) (by omega) hr (by omega)]
  have ep : 2*((j+1:ℕ):ℝ) + 1 = 2*((j+2:ℕ):ℝ)-1 := by push_cast; ring
  rw [ep]
  ring

private lemma F_odd_split {s h : ℕ} (hs : 2 ≤ s) :
    F (((s+(h+1):ℕ):ℝ) / O s (h+1)) =
      F (atom s) + F (((s+2+h:ℕ):ℝ) / O (s+2) h) := by
  rw [Nat.cast_add (m:=s) (n:=h+1), Nat.cast_add (m:=s+2) (n:=h), F_odd hs, F_atom s hs,
    F_odd (s:=s+2) (h:=h) (by omega)]
  have ep : 2*((s+1:ℕ):ℝ) + 1 = 2*((s+2:ℕ):ℝ)-1 := by push_cast; ring
  rw [ep,show s+2+2*h = s+2*(h+1) by omega]
  ring

private lemma even_loss {j L k : ℕ} (hj : 2 ≤ j)
    (hL : 1 ≤ L) (hk : k+1 = j+2*L) :
    A j k * loss (k-1) ≤ A j k - F ((L:ℝ) / Q j L) ∧
    A j k - F ((L:ℝ) / Q j L) ≤ A j k * loss j := by
  induction L generalizing j with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      have hkj : k = j+1 := by omega
      rw [hkj, Nat.add_sub_cancel, A_two hj, Q_one j hj]
      push_cast
      change atom j * loss j ≤ atom j - F (atom j) ∧ atom j - F (atom j) ≤ atom j * loss j
      rw [atom_loss j hj]
      exact ⟨le_rfl,le_rfl⟩
    · have st := ih (j:=j+2) (by omega) (by omega) (by omega)
      have pos := (A_range (s:=j+2) (t:=k) (by omega) (by omega)).1
      have hi := mul_le_mul_of_nonneg_left (loss_decreases hj (by omega : j < j+2)).le pos.le
      have lo := mul_le_mul_of_nonneg_left
        (loss_decreases hj (by omega : j < k-1)).le (atom_pos hj).le
      have e := atom_loss j hj
      have y : A j k = atom j + A (j+2) k := A_pair hj (by omega)
      rw [y, F_even_split (k:=k) hj (by omega) hk]
      constructor <;> linarith

private lemma odd_loss {s h : ℕ} (hs : 2 ≤ s) :
    0 < A s (s+2*h) - F (((s+h:ℕ):ℝ) / O s h) ∧
    A s (s+2*h) - F (((s+h:ℕ):ℝ) / O s h) ≤ A s (s+2*h) * loss s := by
  induction h generalizing s with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using singleton_error hs
  | succ h ih =>
    have st := ih (s:=s+2) (by omega)
    have e := atom_loss s hs
    have y : A s (s+2*(h+1)) = atom s + A (s+2) (s+2+2*h) := by
      rw [show s+2+2*h = s+2*(h+1) by omega]
      exact A_pair hs (by omega)
    have pos := (A_range (s:=s+2) (t:=s+2+2*h) (by omega) (by omega)).1
    have hi := mul_le_mul_of_nonneg_left (loss_decreases hs (by omega : s < s+2)).le pos.le
    have lo : 0 < atom s * loss s := mul_pos (atom_pos hs) (loss_pos hs)
    rw [y, F_odd_split hs]
    constructor <;> linarith

private lemma second_angle {s t : ℕ} (hs : 2 ≤ s) (ht : s ≤ t) :
    ∃ b c : ℕ, Endpoint s t b c ∧ 0 < c ∧
      0 < A s t - F ((b:ℝ) / c) ∧ A s t - F ((b:ℝ) / c) ≤ A s t * loss s := by
  by_cases even : (t-s)%2 = 0
  · let h := (t-s)/2
    have e : t = s+2*h := by unfold h; omega
    refine ⟨s+h, O s h, .inr ⟨h,e,rfl,rfl⟩,posO_angle hs,?_⟩
    rw [e]
    exact odd_loss hs
  · let u := (t+1-s)/2
    have hu : 1 ≤ u := by unfold u; omega
    have e : t+1 = s+2*u := by unfold u; omega
    obtain ⟨lo,hi⟩ := even_loss hs hu e
    exact ⟨u, Q s u, .inl ⟨u,hu,e,rfl,rfl⟩,posQ_angle hs,
      lt_of_lt_of_le (mul_pos (A_range hs ht).1 (loss_pos (by omega))) lo,hi⟩

/-- F separates the endpoint fractions strictly. A bound for the loss in the first block
then gives a strict upper bound for their integer cross-difference. -/
private lemma angle_gap {j L k s t b c : ℕ} (hj : 2 ≤ j) (hL : 1 ≤ L)
    (hk : k+1 = j+2*L) (hks : k < s) (hc : 0 < c) (eq : A j k = A s t)
    (lo : 0 < A s t - F ((b:ℝ) / c))
    (hi : A s t - F ((b:ℝ) / c) ≤ A s t * loss s) :
    L*c < b*Q j L ∧ (b*Q j L-L*c)*(j*(j+1))^2*c < L*(c^2+3*b^2) := by
  obtain ⟨early,late⟩ := even_loss hj hL hk
  have pos := (A_range (t:=k) hj (by omega)).1
  have upper := (even_squeeze hj hL hk).2
  rw [← eq] at lo hi
  have loss_lt := mul_lt_mul_of_pos_left
    (loss_decreases (i:=k-1) (j:=s) (by omega) (by omega)) pos
  have ord : F ((L:ℝ) / Q j L) < F ((b:ℝ) / c) := by linarith
  have hq : (0:ℝ) < Q j L := by exact_mod_cast posQ_angle (L:=L) hj
  have hc' : (0:ℝ) < c := by positivity
  obtain ⟨lt,slope⟩ := F_grow (by positivity) ord
  have gap : L*c < b*Q j L := by
    exact_mod_cast (div_lt_div_iff₀ hq hc').mp lt
  refine ⟨gap, ?_⟩
  have er : F ((b:ℝ) / c) - F ((L:ℝ) / Q j L) < (L:ℝ) / Q j L * (atom j)^2 := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right upper (sq_nonneg (atom j)))
    have := mul_lt_mul_of_pos_left (loss_lt_sq hj) pos
    linarith
  have st := slope.trans_lt (mul_lt_mul_of_pos_left er (by positivity))
  have hj0 : 0 < j := by omega
  have hsmall : (((b*Q j L-L*c)*(j*(j+1))^2*c:ℕ):ℝ) < ((L*(c^2+3*b^2):ℕ):ℝ) := by
    push_cast [Nat.cast_sub gap.le]
    unfold atom at st
    field_simp at st
    linarith only [st]
  exact_mod_cast hsmall

private lemma odd_integer_gap {j L k s t b c : ℕ} (hj : 2 ≤ j)
    (hk : k+1 = j+2*L) (hks : k < s) (eq : A j k = A s t) (ep : Endpoint s t b c)
    (hL : L = 1) (ht : ∃ h : ℕ, 1 ≤ h ∧ t = s+2*h) : L*c+1 < b*Q j L := by
  subst L
  obtain ⟨h,hh,rfl⟩ := ht
  rcases ep with ⟨u,_,_,_,_⟩ | ⟨m,hm,rfl,rfl⟩
  · omega
  have hm' : m = h := by omega
  subst m
  have hs : 2 ≤ s := by omega
  have hp := odd_squeeze hs hh
  rw [← eq,show k = j+1 by omega, A_two hj] at hp
  have hj0 : 0 < j := by omega
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hp
  rw [Nat.one_mul, Q_one j hj]
  exact_mod_cast hp

private theorem disjoint_blocks : DisjointClaim := by
  intro j k s t hj hjk hks hst eq
  obtain ⟨L,hL,hk⟩ := cut_even hj hjk hks hst eq
  have hts := dyadic_bound hj hjk hks hst eq
  have hs : 2 ≤ s := by omega
  obtain ⟨b,c,ep,hc,lo,hi⟩ := second_angle hs hst
  obtain ⟨gap,small⟩ := angle_gap hj hL hk hks hc eq lo hi
  have odd := odd_integer_gap hj hk hks eq ep
  obtain ⟨lb,ub⟩ := even_squeeze hj hL hk
  have hq : (0:ℝ) < Q j L := by exact_mod_cast posQ_angle (L:=L) hj
  have hj0 : 0 < j := by omega
  have hk0 : 0 < k := by omega
  have hs0 : 0 < s := by omega
  have hsb : L*s ≤ j*k := by
    have t₁ := lb.trans (eq.le.trans (A_range hs hst).2)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul] at t₁
    exact_mod_cast t₁
  have hLj : L < j := by nlinarith
  have hfrac : L*c < j*k*b := by
    have ord : (L:ℝ) / Q j L < (b:ℝ) / c := by
      apply (div_lt_div_iff₀ hq (by positivity)).mpr
      exact_mod_cast gap
    have t₂ := lt_of_le_of_lt (lb.trans ub) ord
    rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (b:ℝ)] at t₂
    exact_mod_cast t₂
  rw [show k = j + 2*L - 1 by omega] at hsb hfrac
  obtain ⟨one,last⟩ := gap_bound hj hL hLj (by omega) hst hts ep hsb hfrac gap odd small
  have jk : k = j+1 := by omega
  rw [jk,last,A_two hj,A_one hs] at eq
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,one_mul] at eq
  exact ⟨jk,by exact_mod_cast eq,last⟩

end Alt262136

theorem OMA.solution : OMA.R_oeis_a262136_R1.H1 :=
  Alt262136.main_of_disjoint Alt262136.disjoint_blocks
