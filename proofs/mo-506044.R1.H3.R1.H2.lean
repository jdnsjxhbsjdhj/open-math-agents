import OMAReductions.R_mo_506044_R1_H3_R1

-- Credit: @ArcaneSgtPepper
-- Brendan McKay's fourth moment problem, MathOverflow 506044.
-- We solve the slices (7,3), (7,4), (8,3), (8,5) by a reproducing
-- kernel and strict concavity away from a single largest coordinate.
-- The first variation in @snowmanonice's reduction is sufficient.

open Finset OMA.S_mo_506044
namespace McKaySlices

variable {v k : ℕ}
abbrev Block (v : ℕ) := Finset (Fin v)
abbrev Weight (v : ℕ) := Block v → ℝ

noncomputable def score (w : Weight v) (T : Block v) := ∑ e ∈ T.powersetCard 2, w e
def slice (v k : ℕ) := (univ : Finset (Fin v)).powersetCard k
lemma in_slice {T : Block v} : T ∈ slice v k ↔ T.card = k := by simp [slice]

-- Count the s-subsets of U constrained to contain D.
def contain (U D : Block v) (s : ℕ) := (U.powersetCard s).filter (D ⊆ ·)

def pick (m d i : ℕ) := if d ≤ i then (m-d).choose (i-d) else 0

lemma contain_count {U D : Block v} (h : D ⊆ U) (s : ℕ) :
    (contain U D s).card = pick U.card D.card s := by
  unfold pick contain
  split_ifs with hh
  · exact card_filter_powersetCard_subset _ _ _ h hh
  rw [filter_eq_empty_iff.mpr fun T ht sub => hh
    ((card_le_card sub).trans_eq (mem_powersetCard.mp ht).2), card_empty]

-- Split a subset between the two sides of A. This one count will
-- handle edge weights, columns of the kernel, and all their moments.
def ways (m a d b n i : ℕ) :=
  pick a b i * pick (m-a) (d-b) (n-i)

lemma part_size (D A : Block v) : (D \ A).card = D.card - (D ∩ A).card := by
  have := card_sdiff_add_card_inter D A
  omega

lemma part_count {U D : Block v} (h : D ⊆ U) (A : Block v) {n i : ℕ} (hi : i ≤ n) :
    ((contain U D n).filter fun T => (T ∩ A).card = i).card =
      ways U.card (U ∩ A).card D.card (D ∩ A).card n i := by
  have h₁ : D ∩ A ⊆ U ∩ A := inter_subset_inter h (Subset.refl _)
  have h₂ : D \ A ⊆ U \ A := fun x hx =>
    mem_sdiff.mpr ⟨h (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  unfold ways
  rw [← part_size U A, ← part_size D A, ← contain_count h₁, ← contain_count h₂, ← card_product]
  refine card_bij' (fun T _ => (T ∩ A, T \ A)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T ht
    simp only [contain, mem_filter, mem_powersetCard] at ht
    simp only [mem_product, contain, mem_filter, mem_powersetCard, part_size,
      ht.1.1.2, ht.2]
    have ts := ht.1.1.1
    have dt := ht.1.2
    grind
  · rintro ⟨P,Q⟩ hp
    simp only [mem_product, contain, mem_filter, mem_powersetCard] at hp
    have hP : P ⊆ A := hp.1.1.1.trans inter_subset_right
    have hQ : Disjoint Q A := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hp.2.1.1 hx)).2
    have di : Disjoint P Q := (hQ.mono_right hP).symm
    have ix : (P ∪ Q) ∩ A = P := by ext x; simp; grind [disjoint_left]
    simp only [contain, mem_filter, mem_powersetCard, card_union_of_disjoint di, hp.1.1.2,
      hp.2.1.2, ix, Nat.add_sub_of_le hi]
    grind
  · intro T _
    ext x
    simp
    tauto
  · rintro ⟨P,Q⟩ hp
    simp only [mem_product, contain, mem_filter, mem_powersetCard] at hp
    apply Prod.ext <;> ext x <;> simp <;> grind

noncomputable def profile (m a d b n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), (ways m a d b n i : ℝ) * g i

lemma radial_sum {U D : Block v} (h : D ⊆ U) (A : Block v) (n : ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ contain U D n, g (T ∩ A).card =
      profile U.card (U ∩ A).card D.card (D ∩ A).card n g := by
  have bound (T) (ht : T ∈ contain U D n) : (T ∩ A).card ∈ range (n+1) := by
    rw [mem_range, Nat.lt_succ_iff]
    exact (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp (mem_filter.mp ht).1).2
  rw [← sum_fiberwise_of_maps_to bound (fun T => g (T ∩ A).card)]
  apply sum_congr rfl
  intro i hi
  rw [← part_count h A (Nat.le_of_lt_succ (mem_range.mp hi)), ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun T ht => congrArg g (mem_filter.mp ht).2

lemma all_radial (U A : Block v) (n : ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ U.powersetCard n, g (T ∩ A).card =
      profile U.card (U ∩ A).card 0 0 n g := by
  simpa [contain] using radial_sum (empty_subset U) A n g

lemma on_slice {A : Block v} (ha : A ∈ slice v k) (g : ℕ → ℝ) :
    ∑ T ∈ slice v k, g (T ∩ A).card = profile v k 0 0 k g := by
  simpa [slice,in_slice.mp ha] using all_radial univ A k g

lemma over_edge {A e : Block v} (ha : A ∈ slice v k) (he : e ∈ slice v 2) (g : ℕ → ℝ) :
    ∑ T ∈ slice v k with e ⊆ T, g (T ∩ A).card = profile v k 2 (e ∩ A).card k g := by
  simpa [slice,contain,in_slice.mp ha,in_slice.mp he] using radial_sum (subset_univ e) A k g


lemma swap (k : ℕ) (w f : Weight v) :
    ∑ T ∈ slice v k, score w T * f T =
      ∑ e ∈ slice v 2, w e * ∑ T ∈ slice v k with e ⊆ T, f T := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro T _
  have hh : (slice v 2).filter (· ⊆ T) = T.powersetCard 2 := by
    ext e
    simp [slice, and_comm]
  rw [score, sum_mul, ← sum_filter, hh]

def critical (k : ℕ) (w : Weight v) (L : ℝ) : Prop :=
  ∀ e ∈ slice v 2, (∑ T ∈ slice v k with e ⊆ T, (score w T)^3) =
    L * ∑ T ∈ slice v k with e ⊆ T, score w T

lemma test {w : Weight v} {L : ℝ} (hw : critical k w L) (z : Weight v) :
    (∑ T ∈ slice v k, score z T * (score w T)^3) =
      L * ∑ T ∈ slice v k, score z T * score w T := by
  rw [swap k z (fun T => (score w T)^3), swap, mul_sum]
  exact sum_congr rfl fun e he => by rw [hw e he, mul_left_comm]

noncomputable def rad (A : Block v) (b : ℕ → ℝ) : Weight v := fun e => b (e ∩ A).card

noncomputable def fn (k : ℕ) (b : ℕ → ℝ) (i : ℕ) := profile k i 0 0 2 b

lemma eval_rad {T : Block v} (ht : T ∈ slice v k) (A : Block v) (b : ℕ → ℝ) :
    score (rad A b) T = fn k b (T ∩ A).card := by
  simpa [fn, score, rad, in_slice.mp ht] using all_radial T A 2 b

lemma inter_full {T A : Block v} {d : ℕ} (ht : T ∈ slice v d) :
    (T ∩ A).card = d ↔ T ⊆ A := by
  rw [← in_slice.mp ht]
  exact ⟨fun h => (eq_of_subset_of_card_le inter_subset_left h.ge) ▸ inter_subset_right,
    fun h => by rw [inter_eq_left.mpr h]⟩

lemma inter_same {T A : Block v} (ht : T ∈ slice v k) (ha : A ∈ slice v k) :
    (T ∩ A).card = k ↔ T = A := by
  rw [inter_full ht]
  exact ⟨fun h => eq_of_subset_of_card_le h (by rw [in_slice.mp ha, in_slice.mp ht]),
    fun h => h.le⟩

lemma promote {A : Block v} {b : ℕ → ℝ} {L : ℝ}
    (hp : score (rad A b) A ≠ 0)
    (hn : 0 < moment k 2 (rad A b))
    (hm : L * (moment k 2 (rad A b))^2 ≤ moment k 4 (rad A b)) :
    ∃ (D : Block v) (α β : ℝ), 0 < moment k 2 (twoClass D α β) ∧
      L ≤ moment k 4 (twoClass D α β) / (moment k 2 (twoClass D α β)) ^ 2 := by
  have hb : b 2 ≠ 0 := by
    intro h
    apply hp
    apply sum_eq_zero
    intro e he
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
    rw [rad, inter_eq_left.mpr hs, hc, h]
  let z := twoClass A (b 1 / b 2) (b 0 / b 2)
  have hedge (e : Block v) (he : e.card = 2) : rad A b e = b 2 * z e := by
    unfold rad z twoClass
    split_ifs with hs hd
    · rw [inter_eq_left.mpr hs, he, mul_one]
    · rw [disjoint_iff_inter_eq_empty.mp hd, card_empty, mul_div_cancel₀ _ hb]
    have h2 := mt (inter_full (A := A) (in_slice.mpr he)).mp hs
    have h0 : (e ∩ A).card ≠ 0 := fun h =>
      hd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
    have hle := card_le_card (inter_subset_left (s₁ := e) (s₂ := A))
    rw [show (e ∩ A).card = 1 by omega, mul_div_cancel₀ _ hb]
  have hscale (p : ℕ) : moment k p (rad A b) = b 2 ^ p * moment k p z := by
    unfold moment
    rw [mul_sum]
    apply sum_congr rfl
    intro T _
    rw [← mul_pow, mul_sum]
    exact congrArg (· ^ p) (sum_congr rfl fun e he => hedge e (mem_powersetCard.mp he).2)
  rw [hscale 2] at hn
  have hz : 0 < moment k 2 z := pos_of_mul_pos_right hn (sq_nonneg _)
  refine ⟨A, b 1 / b 2, b 0 / b 2, hz, (le_div_iff₀ (sq_pos_of_pos hz)).mpr ?_⟩
  rw [hscale 2, hscale 4] at hm
  apply le_of_mul_le_mul_left _ (show 0 < b 2 ^ 4 by positivity)
  change b 2 ^ 4 * (L * (moment k 2 z)^2) ≤ b 2 ^ 4 * moment k 4 z
  rwa [show b 2 ^ 4 * (L * (moment k 2 z)^2) = L * (b 2 ^ 2 * moment k 2 z)^2 by ring]

-- Average pair weights over edges with the same intersection size.
-- The resulting scores are exactly the averages over the corresponding
-- classes of k-sets, as can be seen by testing against any radial function.
def bin (A : Block v) (j : ℕ) := (slice v 2).filter fun e => (e ∩ A).card = j

noncomputable def mean (A : Block v) (w : Weight v) (j : ℕ) : ℝ :=
  (∑ e ∈ bin A j, w e) / (bin A j).card

lemma mean_eq (A : Block v) (w : Weight v) (j : ℕ) :
    (∑ e ∈ bin A j, w e) = (bin A j).card * mean A w j := by
  by_cases hb : (bin A j).card = 0
  · rw [card_eq_zero.mp hb, sum_empty, card_empty, Nat.cast_zero, zero_mul]
  rw [mean, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb)]

lemma mean_test {A : Block v} (ha : A ∈ slice v k) (w : Weight v) (g : ℕ → ℝ) :
    (∑ T ∈ slice v k, score w T * g (T ∩ A).card) =
      ∑ T ∈ slice v k, score (rad A (mean A w)) T * g (T ∩ A).card := by
  have hf (e : Block v) (he : e ∈ slice v 2) : (e ∩ A).card ∈ range 3 := by
    rw [mem_range, Nat.lt_succ_iff]
    exact (card_le_card inter_subset_left).trans_eq (in_slice.mp he)
  have sumrule (w' : Weight v) :
      (∑ T ∈ slice v k, score w' T * g (T ∩ A).card) =
      ∑ j ∈ range 3, (∑ e ∈ bin A j, w' e) * profile v k 2 j k g := by
    rw [swap k w' (fun T => g (T ∩ A).card), ← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
    apply sum_congr rfl
    intro e he
    obtain ⟨hs,hj⟩ := mem_filter.mp he
    rw [over_edge ha hs, hj]
  rw [sumrule, sumrule]
  apply sum_congr rfl
  intro j _
  congr 1
  rw [mean_eq A w j, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro e he
  rw [rad, (mem_filter.mp he).2]

lemma mean_bin {A : Block v} (ha : A ∈ slice v k) (w : Weight v) (j : ℕ) :
    (∑ T ∈ slice v k with (T ∩ A).card = j, score w T) =
      ∑ T ∈ slice v k with (T ∩ A).card = j, score (rad A (mean A w)) T := by
  simpa only [sum_filter, mul_ite, mul_one, mul_zero] using
    mean_test ha w (fun i => if i = j then 1 else 0)

lemma at_peak {A : Block v} (ha : A ∈ slice v k) (w : Weight v) :
    score w A = score (rad A (mean A w)) A := by
  have h : (slice v k).filter (fun T => (T ∩ A).card = k) = {A} := by
    ext T
    rw [mem_filter, mem_singleton]
    exact ⟨fun ht => (inter_same ht.1 ha).mp ht.2,
      fun he => he.symm ▸ ⟨ha,(inter_same ha ha).mpr rfl⟩⟩
  simpa only [h, sum_singleton] using mean_bin ha w k

lemma bound_mean {A : Block v} (ha : A ∈ slice v k) {w : Weight v} {L : ℝ}
    (hoff : ∀ T ∈ slice v k, T ≠ A → 3 * score w T ^ 2 < L)
    {T : Block v} (ht : T ∈ slice v k) (hne : T ≠ A) :
    3 * score (rad A (mean A w)) T ^ 2 < L := by
  let D := (slice v k).filter (fun U => (U ∩ A).card = (T ∩ A).card)
  let x := score (rad A (mean A w)) T
  have htotal : (∑ U ∈ D, score w U) = D.card * x := by
    refine (mean_bin ha w _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro U hu
    obtain ⟨hs,hi⟩ := mem_filter.mp hu
    unfold x
    rw [eval_rad hs, eval_rad ht, hi]
  have hsum : 0 < ∑ U ∈ D, (L + 3*x^2 - 6*x*score w U) := by
    refine sum_pos ?_ (show D.Nonempty from ⟨T,mem_filter.mpr ⟨ht,rfl⟩⟩)
    intro U hu
    obtain ⟨hs,hi⟩ := mem_filter.mp hu
    have hne' : U ≠ A := by
      intro he
      exact hne ((inter_same ht ha).mp (hi.symm.trans ((inter_same hs ha).mpr he)))
    linarith only [hoff U hs hne', sq_nonneg (x - score w U)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, htotal] at hsum
  by_contra! h
  change L ≤ 3*x^2 at h
  linarith only [hsum, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) D.card)]

noncomputable def grad (L x : ℝ) := L*x - x^3

lemma zero_test {w : Weight v} {L : ℝ} (hw : critical k w L) (z : Weight v) :
    (∑ T ∈ slice v k, score z T * grad L (score w T)) = 0 := by
  simp only [grad,mul_sub, sum_sub_distrib]
  simp_rw [mul_left_comm (score z _) L, ← mul_sum, test hw, sub_self]

-- Equality by strict monotonicity of the cubic off the peak. Only the
-- first variation is needed, even for non-strict local maxima.
lemma rigid {A : Block v} (ha : A ∈ slice v k) {w : Weight v} {L : ℝ}
    (hw : critical k w L)
    (hoff : ∀ T ∈ slice v k, T ≠ A → 3 * score w T ^ 2 < L) :
    ∀ T ∈ slice v k, score w T = score (rad A (mean A w)) T := by
  let z := rad A (mean A w)
  let g (T : Block v) := (score w T - score z T) *
    (grad L (score w T) - grad L (score z T))
  have havg : (∑ T ∈ slice v k, score w T * grad L (score z T)) =
      ∑ T ∈ slice v k, score z T * grad L (score z T) := by
    let f := fun i => grad L (fn k (mean A w) i)
    have shift (u : Weight v) : (∑ T ∈ slice v k, score u T * grad L (score z T)) =
        ∑ T ∈ slice v k, score u T * f (T ∩ A).card :=
      sum_congr rfl fun T ht => by unfold z f; rw [eval_rad ht]
    rw [shift, shift]
    exact mean_test ha w f
  have hsum : (∑ T ∈ slice v k, g T) = 0 := by
    simp only [g, sub_mul, mul_sub, sum_sub_distrib, zero_test hw, havg, sub_self]
  have hp (T : Block v) (ht : T ∈ slice v k) (hne : score w T ≠ score z T) :
      0 < g T := by
    have hd : T ≠ A := by
      rintro rfl
      exact hne (at_peak ha w)
    have hz : 3 * score z T ^ 2 < L := bound_mean ha hoff ht hd
    have hp' : 0 < L - (score w T ^ 2 + score w T * score z T + score z T ^ 2) := by
      linarith only [hoff T ht hd, hz, sq_nonneg (score w T - score z T)]
    refine (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hp').trans_eq ?_
    unfold g grad
    ring
  have hnn : ∀ T ∈ slice v k, 0 ≤ g T := by
    intro T ht
    by_cases hh : score w T = score z T
    · simp [g, hh]
    exact (hp T ht hh).le
  intro T ht
  by_contra hne
  exact (hp T ht hne).ne' ((sum_eq_zero_iff_of_nonneg hnn).mp hsum T ht)

-- The peak-square inequality from stationarity forces almost the
-- entire projection norm into the direction of its evaluation vector.
def concentration (r l : ℝ) : Prop :=
  ∀ L u : ℝ, l < L → L ≤ u → u ≤ r →
    u * (L - r*u)^2 ≤ (1-u) * (L-u^2)/100 →
    3 * (2*r^2*(r-u) + 2*u/100) < r^2 * L

lemma small_peak {r l c L u : ℝ} (hl : l < L) (hu : L ≤ u) (hr : 0 < r)
    (hm : 0 ≤ l) (hc : u ≤ c)
    (hd : (1-l)/100 ≤ 2*l*(l-r*c)) (hf : 0 ≤ l-r*c)
    (h : u * (L - r*u)^2 ≤ (1-u) * (L-u^2)/100) :
    u * (l - r*u)^2 ≤ (1-u) * (l-u^2)/100 := by
  have h1 := hl.le.trans hu
  have h2 := mul_le_mul_of_nonneg_left hc hr.le
  have h3 := mul_le_mul h1 (show l-r*c ≤ l-r*u by linarith only [h2]) hf (hm.trans h1)
  have h4 : 0 ≤ 2*u*(l-r*u) - (1-u)/100 := by linarith only [h3,h1,hd]
  linarith only [h, mul_nonneg (hm.trans h1) (sq_nonneg (L-l)), mul_nonneg (sub_nonneg.mpr hl.le) h4]

lemma concentration7 : concentration (3/5) (9/25) := by
  intro L u hl hu hr h
  have hb := hl.le.trans hu
  have hc : 14/25 < u := by
    by_contra! hs
    have hx := small_peak hl hu (by norm_num : (0:ℝ) < 3/5) (by norm_num) hs
      (by norm_num) (by norm_num) h
    have hn := sq_nonneg (14/25-u)
    linarith only [hx, hs, hn, mul_nonneg hn (sub_nonneg.mpr hb)]
  linarith only [hc,hl]

lemma concentration8 : concentration (1/2) (257/1000) := by
  intro L u hl hu hr h
  have hb := hl.le.trans hu
  have hc : 479/1000 < u := by
    by_contra! hs
    have hx := small_peak hl hu (by norm_num : (0:ℝ) < 1/2) (by norm_num) hs
      (by norm_num) (by norm_num) h
    have hn := sq_nonneg (479/1000-u)
    linarith only [hx, hs, hn, mul_nonneg hn (sub_nonneg.mpr hb)]
  linarith only [hc,hl]

-- The columns of the orthogonal projection onto pair scores.
-- All identities required of a column are finite rational checks.
structure Kernel (v k : ℕ) (b : ℕ → ℝ) (r l : ℝ) : Prop where
  pos : 0 < r
  lower : 0 < l
  diag : fn k b k = r
  off : ∀ j < k, k + k ≤ v + j → (fn k b j)^2 ≤ 1/100
  dual : ∀ j ≤ 2, profile v k 2 j k (fn k b) = if j = 2 then 1 else 0
  fourth : l*r^2 ≤ profile v k 0 0 k (fun i => (fn k b i)^4)
  force : concentration r l

noncomputable def coeff (a b c : ℝ) (i : ℕ) := if i = 0 then a else if i = 1 then b else c

set_option maxHeartbeats 2000000 in
lemma kernel73 : Kernel 7 3 (coeff (1/30) (-1/20) (1/5)) (3/5) (9/25) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, concentration7⟩
  · norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]
  · intro j hj hv
    interval_cases j <;> norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose] at *
  · intro j hj
    interval_cases j <;> norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]
  · norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]

set_option maxHeartbeats 2000000 in
lemma kernel74 : Kernel 7 4 (coeff (1/10) (-1/15) (1/10)) (3/5) (9/25) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, concentration7⟩
  · norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]
  · intro j hj hv
    interval_cases j <;> norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose] at *
  · intro j hj
    interval_cases j <;> norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]
  · norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]

set_option maxHeartbeats 2000000 in
lemma kernel83 : Kernel 8 3 (coeff (1/60) (-1/30) (1/6)) (1/2) (257/1000) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, concentration8⟩
  · norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]
  · intro j hj hv
    interval_cases j <;> norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose] at *
  · intro j hj
    interval_cases j <;> norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]
  · norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]

set_option maxHeartbeats 2000000 in
lemma kernel85 : Kernel 8 5 (coeff (1/10) (-1/20) (1/20)) (1/2) (257/1000) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, concentration8⟩
  · norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]
  · intro j hj hv
    interval_cases j <;> norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose] at *
  · intro j hj
    interval_cases j <;> norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]
  · norm_num [fn, profile, ways, pick, coeff, sum_range_succ, Nat.choose]

section


variable {b : ℕ → ℝ} {r l : ℝ}

lemma reproduce (hb : Kernel v k b r l) {A : Block v} (ha : A ∈ slice v k) (w : Weight v) :
    (∑ T ∈ slice v k, score w T * score (rad A b) T) = score w A := by
  have hed (e : Block v) (he : e ∈ slice v 2) :
      (∑ T ∈ slice v k with e ⊆ T, score (rad A b) T) = if e ⊆ A then 1 else 0 := by
    have hle : (e ∩ A).card ≤ 2 := (card_le_card inter_subset_left).trans_eq (in_slice.mp he)
    conv_rhs => simp only [← inter_full he]
    rw [← hb.dual _ hle, ← over_edge ha he]
    exact sum_congr rfl fun T ht => eval_rad (mem_filter.mp ht).1 A b
  rw [swap]
  have hh : (slice v 2).filter (· ⊆ A) = A.powersetCard 2 := by
    ext e
    simp [slice, and_comm]
  rw [score, ← hh, sum_filter]
  exact sum_congr rfl fun e he => by rw [hed e he, mul_ite, mul_one, mul_zero]

lemma peak_val (hb : Kernel v k b r l) {A : Block v} (ha : A ∈ slice v k) :
    score (rad A b) A = r := by
  rw [eval_rad ha, inter_self, in_slice.mp ha, hb.diag]

lemma norm_col (hb : Kernel v k b r l) {A : Block v} (ha : A ∈ slice v k) :
    (∑ T ∈ slice v k, score (rad A b) T ^ 2) = r := by
  simp only [sq, reproduce hb ha, peak_val hb ha]

lemma off_col (hb : Kernel v k b r l) {A T : Block v} (ha : A ∈ slice v k)
    (ht : T ∈ slice v k) (hne : T ≠ A) : score (rad A b) T ^ 2 ≤ 1/100 := by
  rw [eval_rad ht]
  apply hb.off
  · exact lt_of_le_of_ne ((card_le_card inter_subset_left).trans_eq (in_slice.mp ht))
      (mt (inter_same ht ha).mp hne)
  · have h := card_union_add_card_inter T A
    have hu := card_le_univ (T ∪ A)
    rw [Fintype.card_fin] at hu
    rw [in_slice.mp ht, in_slice.mp ha] at h
    omega

lemma fourth_col (hb : Kernel v k b r l) {A : Block v} (ha : A ∈ slice v k) :
    l*r^2 ≤ moment k 4 (rad A b) := by
  have h := hb.fourth
  rw [← on_slice ha] at h
  exact h.trans_eq (sum_congr rfl fun T ht => congrArg (· ^ 4) (eval_rad ht A b).symm)


end

-- Apply Cauchy-Schwarz on the complement of the largest coordinate.
lemma peak_ineq {ι : Type} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∈ s)
    {x y : ι → ℝ} {L r : ℝ} (hy : (∑ i ∈ s, y i ^ 2) = 1)
    (hl : (∑ i ∈ s, y i ^ 4) = L)
    (ht : (∑ i ∈ s, x i * y i ^ 3) = L * y a)
    (hr : x a = r) (ho : ∀ i ∈ s, i ≠ a → x i ^ 2 ≤ 1/100) :
    y a ^ 2 * (L - r*y a ^ 2)^2 ≤ (1-y a ^ 2) * (L-(y a ^ 2)^2)/100 := by
  let t := s.erase a
  have e2 : (∑ i ∈ t, y i ^ 2) = 1 - y a ^ 2 :=
    eq_sub_of_add_eq ((sum_erase_add _ _ ha).trans hy)
  have e4 : (∑ i ∈ t, y i ^ 4) = L - (y a ^ 2)^2 := by
    rw [← pow_mul]
    exact eq_sub_of_add_eq ((sum_erase_add _ _ ha).trans hl)
  have et : (∑ i ∈ t, y i * (x i * y i ^ 2)) = y a * (L - r * y a ^ 2) := by
    have hh : (∑ i ∈ t, x i * y i ^ 3) + x a * y a ^ 3 = L * y a :=
      (sum_erase_add _ _ ha).trans ht
    rw [hr] at hh
    calc
      _ = ∑ i ∈ t, x i * y i ^ 3 := sum_congr rfl fun i _ => by ring
      _ = _ := by linarith only [hh]
  have ee : (∑ i ∈ t, (x i * y i ^ 2)^2) ≤ (∑ i ∈ t, y i ^ 4)/100 := by
    rw [sum_div]
    apply sum_le_sum
    intro i hi
    obtain ⟨hne,hs⟩ := mem_erase.mp hi
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right (ho i hs hne) (show 0 ≤ y i ^ (2*2) by rw [pow_mul]; exact sq_nonneg _)).trans_eq (by ring)
  have h := sum_mul_sq_le_sq_mul_sq t y (fun i => x i * y i ^ 2)
  rw [et, mul_pow] at h
  refine (h.trans (mul_le_mul_of_nonneg_left ee (sum_nonneg fun i _ => sq_nonneg _))).trans_eq ?_
  rw [e2, e4, mul_div_assoc]

-- Project the score vector away from the column at a and apply
-- Cauchy-Schwarz against a second column.
lemma residual {ι : Type} {s : Finset ι} {x y z : ι → ℝ} {r : ℝ} {a b : ι}
    (hn : (∑ i ∈ s, y i ^ 2) = 1)
    (hx : (∑ i ∈ s, x i ^ 2) = r)
    (hz : (∑ i ∈ s, z i ^ 2) = r)
    (ha : (∑ i ∈ s, y i * x i) = y a)
    (hb : (∑ i ∈ s, y i * z i) = y b)
    (hc : (∑ i ∈ s, x i * z i) = x b) :
    (r * y b - y a * x b)^2 ≤ r^2 * (r - y a ^ 2) := by
  have h1 : (∑ i ∈ s, (r * y i - y a * x i) * z i) = r * y b - y a * x b := by
    simp only [sub_mul,mul_assoc, sum_sub_distrib, ← mul_sum, hb, hc]
  have h2 : (∑ i ∈ s, (r * y i - y a * x i)^2) = r * (r - y a ^ 2) := by
    calc
      _ = ∑ i ∈ s, (r^2 * y i ^ 2 - (2*r*y a) * (y i * x i) + y a ^ 2 * x i ^ 2) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hn, ha, hx]
        ring
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => r * y i - y a * x i) z
  rw [h1, h2, hz] at h
  exact h.trans_eq (by ring)

lemma max_sq {w : Weight v} (hn : moment k 2 w = 1) :
    ∃ A ∈ slice v k, moment k 4 w ≤ score w A ^ 2 := by
  change ∑ T ∈ slice v k, score w T ^ 2 = 1 at hn
  have h : (slice v k).Nonempty := by
    by_contra! he
    rw [he, sum_empty] at hn
    exact zero_ne_one hn
  obtain ⟨A,ha,hm⟩ := exists_max_image _ (fun T => score w T ^ 2) h
  refine ⟨A, ha, ?_⟩
  calc
    _ ≤ ∑ T ∈ slice v k, score w T ^ 2 * score w A ^ 2 := by
      apply sum_le_sum
      intro T ht
      exact (show score w T ^ 4 = score w T ^ 2 * score w T ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_left (hm T ht) (sq_nonneg _))
    _ = _ := by rw [← sum_mul, hn, one_mul]

lemma cutoff {b : ℕ → ℝ} {r l : ℝ} (hb : Kernel v k b r l)
    {w : Weight v} {A : Block v} (ha : A ∈ slice v k)
    (hn : moment k 2 w = 1) (hw : critical k w (moment k 4 w))
    (hl : l < moment k 4 w) (hm : moment k 4 w ≤ score w A ^ 2) :
    ∀ T ∈ slice v k, T ≠ A → 3 * score w T ^ 2 < moment k 4 w := by
  change ∑ T ∈ slice v k, score w T ^ 2 = 1 at hn
  have hr := sum_mul_sq_le_sq_mul_sq (slice v k) (score w) (score (rad A b))
  rw [reproduce hb ha, hn, norm_col hb ha, one_mul] at hr
  have htest := test hw (rad A b)
  conv_rhs at htest =>
    arg 2
    enter [2, T]
    rw [mul_comm]
  rw [reproduce hb ha] at htest
  have h := peak_ineq ha hn (show (∑ T ∈ slice v k, score w T ^ 4) = moment k 4 w from rfl)
    htest (peak_val hb ha) (fun _ ht hne => off_col hb ha ht hne)
  have hs := hb.force _ _ hl hm hr h
  intro T ht hne
  have h1 := residual hn (norm_col hb ha) (norm_col hb ht) (reproduce hb ha w)
    (reproduce hb ht w) (reproduce hb ht (rad A b))
  have h2 := mul_le_mul_of_nonneg_left (off_col hb ha ht hne) (sq_nonneg (score w A))
  apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
  linarith only [h1, h2, hs, sq_nonneg (r * score w T - 2*score w A*score (rad A b) T)]

lemma solve {b : ℕ → ℝ} {r l : ℝ} (hb : Kernel v k b r l)
    {w : Weight v} (hn : moment k 2 w = 1) (hw : critical k w (moment k 4 w)) :
    ∃ (A : Block v) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      moment k 4 w ≤ moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2 := by
  obtain ⟨A,ha,hm⟩ := max_sq hn
  rcases le_or_gt (moment k 4 w) l with hl | hl
  · have hnorm : moment k 2 (rad A b) = r := norm_col hb ha
    refine promote ((peak_val hb ha).trans_ne hb.pos.ne') (hnorm.symm ▸ hb.pos) ?_
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (fourth_col hb ha)
  have he := rigid ha hw (cutoff hb ha hn hw hl hm)
  have hmoment (p : ℕ) : moment k p (rad A (mean A w)) = moment k p w :=
    sum_congr rfl fun T ht => congrArg (· ^ p) (he T ht).symm
  have hp : score (rad A (mean A w)) A ≠ 0 := by
    rw [← he A ha]
    exact fun hz => by rw [hz, zero_pow (by decide)] at hm; exact (hb.lower.trans hl).not_ge hm
  apply promote hp
  · rw [hmoment, hn]; exact zero_lt_one
  rw [hmoment, hmoment, hn, one_pow, mul_one]

end McKaySlices

open McKaySlices

theorem OMA.solution : OMA.R_mo_506044_R1_H3_R1.H2 := by
  intro v k hv hvk hk hk' h6 S F w hn _ ht _
  have hh : critical k w (moment k 4 w) := by
    intro e he
    have hs (f : Block v → ℝ) : (∑ T ∈ slice v k, f T) = ∑ T : S, f T.val :=
      sum_subtype _ (fun T => by simp [in_slice]) _
    rw [sum_filter, sum_filter, hs, hs]
    exact ht e (in_slice.mp he)
  simp only [ne_eq, Prod.mk.injEq] at hvk h6
  have hc : (v = 7 ∧ k = 3) ∨ (v = 7 ∧ k = 4) ∨
      (v = 8 ∧ k = 3) ∨ (v = 8 ∧ k = 5) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact solve kernel73 hn hh
  · exact solve kernel74 hn hh
  · exact solve kernel83 hn hh
  · exact solve kernel85 hn hh
