import OMAReductions.R_oeis_a399145_R1

-- Credit: @mattdax (AI-assisted).
/-!
# Pairwise proper crossings for OEIS A399145

For an aligned pair of regular polygons of orders `3 ≤ m < k`, each vertex of
the m-gon that is not also a k-gon vertex lies inside one fine circular arc.
Its two incident m-sides each cross the corresponding k-side exactly once.
Conversely every proper crossing is obtained this way, and distinct labels
give distinct points. There are `m - gcd m k` unshared vertices.

This proves step H2 of the catalog reduction. It makes no claim about triple
intersections of sides from three different polygons (step H1). Counts are of
complex points on open segments, not merely labeled pairs of crossing sides.
-/

namespace A399145Pairwise
open OMA.S_oeis_a399145 Finset Real

noncomputable def circ (t : ℝ) : ℂ := ⟨cos t, sin t⟩

-- A signed affine coordinate for the chord joining angles a and b.
noncomputable def ell (a b : ℝ) (z : ℂ) : ℝ :=
  cos ((a+b)/2)*z.re + sin ((a+b)/2)*z.im - cos ((b-a)/2)

theorem ell_cosine (a b t : ℝ) : ell a b (circ t) = cos (t-(a+b)/2)-cos ((b-a)/2) := by
  unfold ell circ; rw [cos_sub]; ring

theorem ell_circle (a b t : ℝ) : ell a b (circ t) = -2* sin ((t-a)/2) * sin ((t-b)/2) := by
  rw [ell_cosine, cos_sub_cos]; ring_nf

@[simp] theorem ell_left (a b : ℝ) : ell a b (circ a) = 0 := by simp [ell_circle]
@[simp] theorem ell_right (a b : ℝ) : ell a b (circ b) = 0 := by simp [ell_circle]

theorem ell_positive {a b t : ℝ} (hat : a < t) (htb : t < b) (hlen : b < a + 2*π) :
    0 < ell a b (circ t) := by
  rw [ell_circle]
  exact mul_pos_of_neg_of_neg
    (by linarith [sin_pos_of_pos_of_lt_pi (x := (t-a)/2) (by linarith) (by linarith)])
    (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

theorem ell_negative {a b t : ℝ} (hab : a < b) (hbt : b < t) (hlen : t < a + 2*π) :
    ell a b (circ t) < 0 := by
  rw [ell_circle]
  exact mul_neg_of_neg_of_pos
    (by linarith [sin_pos_of_pos_of_lt_pi (x := (t-a)/2) (by linarith) (by linarith)])
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem ell_nonpos {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) (hlen : t ≤ a + 2*π) :
    ell a b (circ t) ≤ 0 := by
  rw [ell_circle]
  exact mul_nonpos_of_nonpos_of_nonneg
    (by linarith [sin_nonneg_of_nonneg_of_le_pi (x := (t-a)/2) (by linarith) (by linarith)])
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem ell_interp {a b u v : ℝ} {x y : ℂ} (h : u + v = 1) :
    ell a b (u • x + v • y) = u * ell a b x + v * ell a b y := by
  simp [ell]; linear_combination cos ((b-a)/2) * h

theorem circ_period (a : ℝ) : circ (a+2*π) = circ a := by simp [circ]

theorem segment_line {a b : ℝ} {p : ℂ} (h : p ∈ openSegment ℝ (circ a) (circ b)) :
    ell a b p = 0 := by
  obtain ⟨u, v, -, -, h, rfl⟩ := h
  rw [ell_interp h]; simp

theorem line_cut {a b : ℝ} {x y : ℂ} (hx : 0 < ell a b x) (hy : ell a b y < 0) :
    ∃ z ∈ openSegment ℝ x y, ell a b z = 0 := by
  have h : 0 < ell a b x - ell a b y := by linarith
  have e := div_mul_cancel₀ (ell a b x) h.ne'
  refine ⟨_, ⟨1 - ell a b x / (ell a b x - ell a b y), _, by nlinarith, div_pos hx h,
    sub_add_cancel _ _, rfl⟩, ?_⟩
  rw [ell_interp (sub_add_cancel _ _)]
  linear_combination -e

-- Intersecting chord lines are independent: determinant = sin(mid2-mid1)>0.
theorem simultaneous_unique {a b c d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hda : d < a+2*π)
    {p q : ℂ} (hp : ell a b p = 0) (hq : ell a b q = 0)
    (hp' : ell c d p = 0) (hq' : ell c d q = 0) : p=q := by
  have hd := sin_pos_of_pos_of_lt_pi (x := (c+d)/2-(a+b)/2) (by linarith) (by linarith)
  rw [sin_sub] at hd
  unfold ell at *
  apply Complex.ext <;> apply mul_left_cancel₀ hd.ne'
  · linear_combination sin ((c+d)/2) * (hp - hq) - sin ((a+b)/2) * (hp' - hq')
  · linear_combination cos ((a+b)/2) * (hp' - hq') - cos ((c+d)/2) * (hp - hq)

theorem alternating_unique {a b c d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hda : d < a+2*π) :
    ∃! p : ℂ, p ∈ openSegment ℝ (circ a) (circ b) ∧ p ∈ openSegment ℝ (circ c) (circ d) := by
  have h := ell_negative (hcb.trans hbd) hda (by linarith)
  rw [circ_period] at h
  obtain ⟨p, hp, hpf⟩ :=
    line_cut (ell_positive hac hcb (by linarith)) (ell_negative (by linarith) hbd hda)
  obtain ⟨q, hq, hqg⟩ := line_cut (ell_positive hcb hbd (by linarith)) h
  rw [openSegment_symm] at hq
  have := simultaneous_unique hac hcb hbd hda hpf (segment_line hq) (segment_line hp) hqg
  subst q
  exact ⟨p, ⟨hq, hp⟩, fun r h => simultaneous_unique hac hcb hbd hda (segment_line h.1) hpf
    (segment_line h.2) hqg⟩

-- If both endpoints are outside/on the coarse chord and at least one is
-- strictly outside, no point of their open side lies on the coarse chord.
theorem no_cut {a b : ℝ} {x y p : ℂ} (hx : ell a b x ≤ 0) (hy : ell a b y ≤ 0)
    (h : ell a b x < 0 ∨ ell a b y < 0) (hp : p ∈ openSegment ℝ (circ a) (circ b))
    (hq : p ∈ openSegment ℝ x y) : False := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hq
  have := segment_line hp
  rw [ell_interp huv] at this
  rcases h with h | h <;> nlinarith

-- A longer coarse chord meeting the fine chord has an endpoint beyond the fine chord line.
theorem positive_endpoint_of_cross {a b c d : ℝ}
    (hab : a < b) (hdiff : b-a < d-c) (hwidth : d-c ≤ π) {p : ℂ}
    (hf : p ∈ openSegment ℝ (circ a) (circ b)) (hc : p ∈ openSegment ℝ (circ c) (circ d)) :
    0 < ell a b (circ c) ∨ 0 < ell a b (circ d) := by
  by_contra! hh
  refine no_cut hh.1 hh.2 ?_ hf hc
  by_contra! e
  rw [ell_cosine, ell_cosine] at e
  nlinarith [e.1, e.2, cos_add_cos (d-(a+b)/2) (c-(a+b)/2),
    cos_le_one ((d-(a+b)/2+(c-(a+b)/2))/2),
    cos_lt_cos_of_nonneg_of_le_pi (x := (b-a)/2) (y := (d-(a+b)/2-(c-(a+b)/2))/2)
      (by linarith) (by linarith [pi_pos]) (by linarith),
    cos_nonneg_of_mem_Icc (x := (d-(a+b)/2-(c-(a+b)/2))/2) ⟨by linarith [pi_pos], by linarith⟩]

theorem interior_of_positive {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2*π)
    (ht : 0 ≤ t) (ht' : t ≤ 2*π) (h : 0 < ell a b (circ t)) : a < t ∧ t < b := by
  constructor <;> by_contra! q
  · have := ell_nonpos hab.le (by linarith) (show t + 2*π ≤ a + 2*π by linarith)
    rw [circ_period] at this
    linarith
  · linarith [ell_nonpos hab.le q (by linarith)]

noncomputable def angle (r i : ℕ) : ℝ := 2*π*((i:ℝ)/(r:ℝ))

theorem vertex_circ (r i : ℕ) : vertex 1 r i = circ (angle r i) := by
  simp only [vertex, root, one_mul, marker, show ¬(1:ℕ)=2 by decide, if_false,
    ← Complex.exp_nat_mul]
  have e : (i:ℂ) * (2 * π * Complex.I / r) = (angle r i : ℝ) * Complex.I := by
    simp [angle, div_eq_mul_inv]; ring
  rw [e]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

-- Linear endpoint convention: at the last edge use angle 2π rather than angle 0.
theorem side_lift (r i : ℕ) (hr : 0 < r) (hi : i < r) (p : ℂ) :
    side 1 r i p ↔ p ∈ openSegment ℝ (circ (angle r i)) (circ (angle r (i+1))) := by
  simp only [side, vertex_circ, nextV]
  split_ifs
  · rfl
  · rw [show i+1 = r by omega]
    simp [angle, hr.ne', circ]

theorem angle_lt_iff {m k i j : ℕ} (hm : 0 < m) (hk : 0 < k) :
    angle m i < angle k j ↔ i*k < j*m := by
  rw [angle, angle, mul_lt_mul_iff_right₀ (show 0 < 2*π by positivity),
    div_lt_div_iff₀ (Nat.cast_pos.2 hm : (0:ℝ) < m) (Nat.cast_pos.2 hk : (0:ℝ) < k)]
  norm_cast

theorem angle_mono {r i j : ℕ} (hr : 0 < r) (h : i < j) : angle r i < angle r j :=
  (angle_lt_iff hr hr).mpr (Nat.mul_lt_mul_of_pos_right h hr)

theorem angle_nn (r i : ℕ) : 0 ≤ angle r i := by unfold angle; positivity

theorem angle_le_turn {r i : ℕ} (hi : i ≤ r) : angle r i ≤ 2*π :=
  mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity))

theorem angle_two_lt_turn (m n : ℕ) (hm : 3 ≤ m) :
    angle m (n+2)< angle m n + 2*π := by
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs : (2:ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  unfold angle
  push_cast
  field_simp [hpos.ne']
  linarith

theorem step_width (r i : ℕ) : angle r (i+1) - angle r i = 2*π/(r:ℝ) := by
  unfold angle; push_cast; ring

-- No point of a polygon lies on two of its distinct open sides.
theorem side_disjoint_of_lt {r i j : ℕ} {p : ℂ} (hr : 3 ≤ r) (hij : i < j) (hj : j < r)
    (hpi : side 1 r i p) (hpj : side 1 r j p) : False := by
  have r0 : 0 < r := by omega
  rw [side_lift r i r0 (by omega)] at hpi
  rw [side_lift r j r0 hj] at hpj
  have A := angle_mono r0 i.lt_add_one
  have B := angle_nn r i
  have C := angle_le_turn (show j+1 ≤ r by omega)
  have D := angle_mono r0 j.lt_add_one
  rcases (show j = i+1 ∨ i+1 < j by omega) with rfl | h
  · have := ell_negative A D (angle_two_lt_turn r i hr)
    exact no_cut (by simp) this.le (Or.inr this) hpi hpj
  · have := ell_negative A (angle_mono r0 h) (by linarith)
    exact no_cut this.le (ell_nonpos A.le (by linarith [angle_mono r0 h]) (by linarith))
      (Or.inl this) hpi hpj

theorem side_index_unique {r i j : ℕ} {p : ℂ} (hr : 3 ≤ r) (hi : i < r) (hj : j < r)
    (hpi : side 1 r i p) (hpj : side 1 r j p) : i=j :=
  le_antisymm (not_lt.1 fun h => side_disjoint_of_lt hr h hi hpj hpi)
    (not_lt.1 fun h => side_disjoint_of_lt hr h hj hpi hpj)

-- We index the m coarse cyclic vertices by 1,...,m (the last represents angle 0).
-- The vertex at i/m is shared with the k-grid exactly when m divides i*k.
theorem shared_iff (m k t : ℕ) (hm : 0 < m) : m ∣ t*k ↔ m / m.gcd k ∣ t := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left m k) (Nat.gcd_pos_of_pos_left k hm),
    Nat.mul_comm (m.gcd k) t]
  exact (dvd_mul_gcd_iff_dvd_mul (k := m) (m := t) (n := k)).symm

theorem card_nonshared (m k : ℕ) (hm : 0 < m) :
    ((range m).filter fun i => ¬ m ∣ (i+1)*k).card = m - m.gcd k := by
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_range]
  congr 1
  simpa only [shared_iff m k _ hm, Nat.div_div_self (Nat.gcd_dvd_left m k) hm.ne']
    using Nat.card_multiples m (m / m.gcd k)

abbrev Ix (m k : ℕ) := {i : ℕ // i ∈ (range m).filter fun x => ¬m ∣ (x+1)*k}

theorem ix_order {m k : ℕ} (i : Ix m k) : i.val+1 < m ∧ ¬m ∣ (i.val+1)*k := by
  obtain ⟨h, hn⟩ := mem_filter.mp i.2
  exact ⟨Nat.lt_of_le_of_ne (mem_range.mp h) fun e => hn (by rw [e]; exact dvd_mul_right m k), hn⟩

def fineIx {m k : ℕ} (i : Ix m k) : ℕ := ((i.val+1)*k)/m

theorem fine_spec {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) (i : Ix m k) :
    fineIx i < k ∧ fineIx i * m < (i.val+1)*k ∧ (i.val+1)*k < (fineIx i+1)*m := by
  obtain ⟨a, b⟩ := ix_order i
  exact ⟨Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right a (by omega)),
    (Nat.div_mul_le_self _ _).lt_of_ne fun h => b (Dvd.intro_left _ h),
    by rw [Nat.add_one_mul (fineIx i)]; exact Nat.lt_div_mul_add (by omega)⟩

-- No fine open arc contains two distinct coarse vertices.
theorem fine_injective {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) :
    Function.Injective (@fineIx m k) := by
  intro i i' e
  obtain ⟨_, lo, hi⟩ := fine_spec hm hmk i
  obtain ⟨_, lo', hi'⟩ := fine_spec hm hmk i'
  rw [← e] at lo' hi'
  refine Subtype.ext (le_antisymm ?_ ?_) <;> by_contra! h <;>
    linarith [Nat.mul_le_mul_right k h]

def coarseIx {m k : ℕ} (i : Ix m k) : Bool → ℕ
  | true => i.val+1
  | false => i.val

theorem coarse_lt {m k : ℕ} (i : Ix m k) : ∀ b, coarseIx i b < m
  | true => (ix_order i).1
  | false => Nat.lt_of_succ_lt (ix_order i).1

-- Each unshared inner grid index has two distinct labeled coarse sides; each of them
-- crosses the fine side around that vertex at exactly one point.
theorem sample {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) (i : Ix m k) (b : Bool) :
    ∃! p : ℂ, side 1 m (coarseIx i b) p ∧ side 1 k (fineIx i) p := by
  have h0 : 0 < m := by omega
  have k0 : 0 < k := by omega
  obtain ⟨hj, lo, hi⟩ := fine_spec hm hmk i
  have hi1 := (ix_order i).1
  have A := (angle_lt_iff h0 k0).2 (show i.val*k < fineIx i*m by linarith)
  have B := (angle_lt_iff k0 h0).2 lo
  have C := (angle_lt_iff h0 k0).2 hi
  have D := (angle_lt_iff k0 h0).2 (show (fineIx i+1)*m < (i.val+1+1)*k by linarith)
  have E : angle m (i.val+1+1) < _ := angle_two_lt_turn m i.val hm
  cases b <;> simp only [coarseIx, side_lift k _ k0 hj, side_lift m _ h0 hi1,
    side_lift m i.val h0 (by omega)]
  · exact alternating_unique A B C (by linarith)
  · simpa only [and_comm] using alternating_unique B C D (by linarith)

noncomputable def crossingSample {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) (v : Ix m k × Bool) : ℂ :=
  (sample hm hmk v.1 v.2).exists.choose

theorem crossingSample_inj {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) :
    Function.Injective (crossingSample hm hmk) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ e
  obtain ⟨u, u'⟩ := (sample hm hmk i b).exists.choose_spec
  obtain ⟨v, v'⟩ := (sample hm hmk i' b').exists.choose_spec
  unfold crossingSample at e
  rw [← e] at v v'
  have := fine_injective hm hmk
    (side_index_unique (by omega) (fine_spec hm hmk i).1 (fine_spec hm hmk i').1 u' v')
  subst i'
  have := side_index_unique hm (coarse_lt i b) (coarse_lt i b') u v
  cases b <;> cases b' <;> simp_all [coarseIx]

abbrev crosses (m k : ℕ) : Set ℂ := {p | ∃ i j, i < m ∧ j < k ∧ side 1 m i p ∧ side 1 k j p}

-- A fine side that meets a coarse side has one of that coarse side's endpoints
-- strictly inside its arc. Endpoints shared by the two polygons do not count.
theorem coarse_endpoint_inside {m k l j : ℕ} (hm : 3 ≤ m) (hmk : m < k) (hl : l < m)
    (hj : j < k) {p : ℂ} (hc : side 1 m l p) (hf : side 1 k j p) :
    ∃ n, (n=l ∨ n=l+1) ∧ j*m < n*k ∧ n*k < (j+1)*m := by
  have m0 : 0 < m := by omega
  have k0 : 0 < k := by omega
  have mr : (0:ℝ) < m := Nat.cast_pos.2 m0
  rw [side_lift k j k0 hj] at hf
  rw [side_lift m l m0 hl] at hc
  have inc := angle_mono k0 j.lt_add_one
  have inside : ∀ n, n ≤ m → 0 < ell (angle k j) (angle k (j+1)) (circ (angle m n)) →
      j*m < n*k ∧ n*k < (j+1)*m := fun n hn h => by
    have e := interior_of_positive (angle_nn k j) inc (angle_le_turn hj) (angle_nn m n)
      (angle_le_turn hn) h
    exact ⟨(angle_lt_iff k0 m0).1 e.1, (angle_lt_iff m0 k0).1 e.2⟩
  rcases positive_endpoint_of_cross inc
    (by rw [step_width, step_width]
        exact div_lt_div_of_pos_left (by positivity) mr (by exact_mod_cast hmk))
    (by rw [step_width, div_le_iff₀ mr]
        linarith [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ m by exact_mod_cast hm) pi_pos.le, pi_pos])
    hf hc with h | h
  · exact ⟨l, Or.inl rfl, inside _ hl.le h⟩
  · exact ⟨l+1, Or.inr rfl, inside _ hl h⟩

theorem range_sample {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) :
    Set.range (crossingSample hm hmk) = crosses m k := by
  ext p
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    obtain ⟨u, v⟩ := (sample hm hmk i b).exists.choose_spec
    exact ⟨_, _, coarse_lt i b, (fine_spec hm hmk i).1, u, v⟩
  · rintro ⟨l, j, hl, hj, hpc, hpf⟩
    obtain ⟨n, e, lo, hi⟩ := coarse_endpoint_inside hm hmk hl hj hpc hpf
    rcases n with _ | i
    · simp at lo
    have hi' : i < m := by omega
    let i' : Ix m k := ⟨i, mem_filter.2 ⟨mem_range.2 hi',
      Nat.not_dvd_of_lt_of_lt_mul_succ (k := j) (by linarith) (by linarith)⟩⟩
    have fj : fineIx i' = j := Nat.div_eq_of_lt_le lo.le hi
    obtain ⟨b, hb⟩ : ∃ b, coarseIx i' b = l := by
      rcases e with e | e
      exacts [⟨true, e⟩, ⟨false, Nat.add_right_cancel e⟩]
    rw [← hb] at hpc
    rw [← fj] at hpf
    exact ⟨(i', b), (sample hm hmk i' b).unique (sample hm hmk i' b).exists.choose_spec
      ⟨hpc, hpf⟩⟩

theorem count_all (m k : ℕ) (hm : 3 ≤ m) (hmk : m < k) :
    (crosses m k).Finite ∧ (crosses m k).ncard = 2*(m-m.gcd k) := by
  rw [← range_sample hm hmk, Set.ncard_range_of_injective (crossingSample_inj hm hmk)]
  exact ⟨Set.finite_range _, by simp [card_nonshared m k (by omega), Nat.mul_comm 2]⟩

end A399145Pairwise

theorem OMA.solution : OMA.R_oeis_a399145_R1.H2 := by
  exact A399145Pairwise.count_all
