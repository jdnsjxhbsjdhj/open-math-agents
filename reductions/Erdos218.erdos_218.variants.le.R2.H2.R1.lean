import OMAReductions.R_Erdos218_erdos_218_variants_le_R2

/-!
Bisect the gap window until all remaining squares lie in a narrow strip
around the diagonal. Each split costs only the discrepancy between two
transposed rectangles. The strip is charged once, including all ties.
-/

namespace OMA.R_Erdos218_erdos_218_variants_le_R2_H2_R1

open Filter Finset
/-- A counting upper bound for triples of consecutive primes with nearly
equal spacings. Only arbitrarily small density bounds are needed. -/
def H1 : Prop :=
  let g (n : ℕ) : ℝ := primeGap n
  let t (N : ℕ) : ℝ :=
    1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  let strip (d a b x y : ℝ) : ℝ :=
    if a < min x y ∧ max x y ≤ b ∧ |x-y| ≤ d then 1 else 0
  let total (N : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
    ∑ n ∈ range N, f (g n) (g (n+1))
  ∀ K : ℝ, 1 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ᶠ N : ℕ in atTop, total N (strip (d*t N) (t N) (K*t N)) < ε*N

/-- Exchange symmetry for two adjacent intervals of equal width. -/
def H2 : Prop :=
  let g (n : ℕ) : ℝ := primeGap n
  let t (N : ℕ) : ℝ :=
    1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  let rect (a c b x y : ℝ) : ℝ :=
    if a < x ∧ x ≤ c ∧ c < y ∧ y ≤ b then 1 else 0
  let total (N : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
    ∑ n ∈ range N, f (g n) (g (n+1))
  ∀ a b : ℝ, 1 ≤ a → a < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let r := rect (a*t N) ((a+b)/2*t N) (b*t N)
    |total N r - total N (fun x y => r y x)| < ε*N

lemma split_square (a c b x y : ℝ) (ha : a ≤ c) (hb : c ≤ b) :
  let square (a b x y : ℝ) : ℝ :=
    if a < min x y ∧ max x y ≤ b then (if x ≤ y then 1 else -1) else 0
  let rect (a c b x y : ℝ) : ℝ :=
    if a < x ∧ x ≤ c ∧ c < y ∧ y ≤ b then 1 else 0
  square a b x y = square a c x y + square c b x y +
      (rect a c b x y - rect a c b y x) := by
  intro square rect
  dsimp only [square, rect]
  simp only [lt_min_iff, max_le_iff]
  rcases le_or_gt x c with hx | hx <;> rcases le_or_gt y c with hy | hy
  · simp [hx, hy, hx.trans hb, hy.trans hb, not_lt.mpr hx, not_lt.mpr hy]
  · simp [hx, hy, hx.trans hb, ha.trans_lt hy, hx.trans hy.le, not_lt.mpr hx, not_le.mpr hy]
  · simp [hx, hy, hy.trans hb, ha.trans_lt hx, not_le.mpr (hy.trans_lt hx),
      not_lt.mpr hy, not_le.mpr hx, and_comm]
    split <;> simp
  · simp [hx, hy, ha.trans_lt hx, ha.trans_lt hy, not_le.mpr hx, not_le.mpr hy]

lemma strip_bound (d a c b x y : ℝ) (ha : a ≤ c) (hb : c ≤ b) :
  let strip (d a b x y : ℝ) : ℝ :=
    if a < min x y ∧ max x y ≤ b ∧ |x-y| ≤ d then 1 else 0
  strip d a c x y + strip d c b x y ≤ strip d a b x y := by
  intro strip
  dsimp only [strip]
  have h := (min_le_max : min x y ≤ max x y)
  split_ifs <;> grind

lemma estimate (h : H2) (d : ℝ) (m : ℕ) (a b : ℝ)
    (ha : 1 ≤ a) (hab : a < b) (hw : b-a ≤ 2^m*d) (ε : ℝ) (he : 0 < ε) :
  let g (n : ℕ) : ℝ := primeGap n
  let t (N : ℕ) : ℝ :=
    1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  let square (a b x y : ℝ) : ℝ :=
    if a < min x y ∧ max x y ≤ b then (if x ≤ y then 1 else -1) else 0
  let rect (a c b x y : ℝ) : ℝ :=
    if a < x ∧ x ≤ c ∧ c < y ∧ y ≤ b then 1 else 0
  let strip (d a b x y : ℝ) : ℝ :=
    if a < min x y ∧ max x y ≤ b ∧ |x-y| ≤ d then 1 else 0
  let total (N : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
    ∑ n ∈ range N, f (g n) (g (n+1))
  ∀ᶠ N : ℕ in atTop, |total N (square (a*t N) (b*t N))| ≤
      total N (strip (d*t N) (a*t N) (b*t N)) + ε*N := by
  intro g t square rect strip total
  induction m generalizing a b ε with
  | zero =>
    simp only [pow_zero, one_mul] at hw
    filter_upwards with N
    have ht : 0 ≤ t N := by dsimp [t, g]; positivity
    apply le_add_of_le_of_nonneg _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro n _
    have hw' := mul_le_mul_of_nonneg_right hw ht
    rw [sub_mul] at hw'
    dsimp only [square, strip]
    split
    · next hp =>
        obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (and_congr lt_min_iff max_le_iff).mp hp
        have hh : |g n - g (n+1)| ≤ d*t N := abs_le.mpr ⟨by linarith, by linarith⟩
        simp only [if_pos (And.intro hp.1 (And.intro hp.2 hh))]
        split <;> simp
    · split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ] at hw
    let c := (a+b)/2
    have hac : a < c := by unfold c; linarith
    have hcb : c < b := by unfold c; linarith
    have ep : 0 < ε/3 := by positivity
    filter_upwards [ih a c ha hac (by unfold c; linarith) _ ep,
      ih c b (ha.trans hac.le) hcb (by unfold c; linarith) _ ep,
      h a b ha hab _ ep] with N hl hr hx
    have ht : 0 ≤ t N := by dsimp [t, g]; positivity
    have hl' := mul_le_mul_of_nonneg_right hac.le ht
    have hr' := mul_le_mul_of_nonneg_right hcb.le ht
    let r := rect (a*t N) (c*t N) (b*t N)
    have eq : total N (square (a*t N) (b*t N)) =
        total N (square (a*t N) (c*t N)) + total N (square (c*t N) (b*t N)) +
        (total N r - total N (fun x y => r y x)) := by
      dsimp only [total]
      rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => split_square _ _ _ _ _ hl' hr'
    have hs : total N (strip (d*t N) (a*t N) (c*t N)) +
        total N (strip (d*t N) (c*t N) (b*t N)) ≤
        total N (strip (d*t N) (a*t N) (b*t N)) := by
      dsimp only [total]
      rw [← sum_add_distrib]
      exact sum_le_sum fun n _ => strip_bound _ _ _ _ _ _ hl' hr'
    rw [eq]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add hl hr)) hx.le).trans ?_)
    linarith only [hs]

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_le_R2.H2 := by
  let g (n : ℕ) : ℝ := primeGap n
  let t (N : ℕ) : ℝ :=
    1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  let square (a b x y : ℝ) : ℝ :=
    if a < min x y ∧ max x y ≤ b then (if x ≤ y then 1 else -1) else 0
  let rect (a c b x y : ℝ) : ℝ :=
    if a < x ∧ x ≤ c ∧ c < y ∧ y ≤ b then 1 else 0
  let strip (d a b x y : ℝ) : ℝ :=
    if a < min x y ∧ max x y ≤ b ∧ |x-y| ≤ d then 1 else 0
  let total (N : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
    ∑ n ∈ range N, f (g n) (g (n+1))
  intro h₁ h₂ K hK ε he
  rcases hK.eq_or_lt with hk | hk
  · subst K
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
    change |total N (square (t N) (1*t N))| < ε*N
    have hz (x y : ℝ) : square (t N) (t N) x y = 0 :=
      if_neg fun hp => (not_lt.mpr (((min_le_max : min x y ≤ max x y)).trans hp.2)) hp.1
    simp only [one_mul, total, hz, sum_const_zero, abs_zero]
    positivity
  have ep : 0 < ε/2 := by positivity
  obtain ⟨d,hd,hs⟩ := h₁ K hK _ ep
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((K-1)/d) (by norm_num : (1:ℝ) < 2)
  filter_upwards [hs, estimate h₂ d m 1 K le_rfl hk ((div_lt_iff₀ hd).mp hm).le _ ep]
    with N hs' hb
  rw [one_mul] at hb
  change |total N (square (t N) (K*t N))| < ε*N
  linarith only [hs', hb]

end OMA.R_Erdos218_erdos_218_variants_le_R2_H2_R1
