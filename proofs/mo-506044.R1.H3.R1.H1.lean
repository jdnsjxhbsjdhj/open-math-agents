import OMAReductions.R_mo_506044_R1_H3_R1

-- Credit: @ArcaneSgtPepper
-- Brendan McKay, https://mathoverflow.net/questions/506044
-- Sharp upper bound in the central eight-vertex case. At a maximum
-- a set and its complement concentrate the quartic. First variations
-- then force full symmetry, and an explicit quartic gives the constant.
-- Uses the optimizer of @holoiii and the parametrization of
-- @snowmanonice. Intersection counts and averaging are shared with
-- our proof for the four nearby slices in PR 374676.

open Finset OMA.S_mo_506044
namespace McKayCenter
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

lemma max_sq {w : Weight v} (hn : moment k 2 w = 1) :
    ∃ A ∈ slice v k, moment k 4 w ≤ score w A ^ 2 ∧
      ∀ T ∈ slice v k, score w T ^ 2 ≤ score w A ^ 2 := by
  change ∑ T ∈ slice v k, score w T ^ 2 = 1 at hn
  have h : (slice v k).Nonempty := by
    by_contra! he
    rw [he, sum_empty] at hn
    exact zero_ne_one hn
  obtain ⟨A,ha,hm⟩ := exists_max_image _ (fun T => score w T ^ 2) h
  refine ⟨A, ha, ?_,hm⟩
  calc
    _ ≤ ∑ T ∈ slice v k, score w T ^ 2 * score w A ^ 2 := by
      apply sum_le_sum
      intro T ht
      exact (show score w T ^ 4 = score w T ^ 2 * score w T ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_left (hm T ht) (sq_nonneg _))
    _ = _ := by rw [← sum_mul, hn, one_mul]


abbrev Vtx := Block 8
abbrev Wts := Weight 8
abbrev S := slice 8 4

structure Opt (w : Wts) (L : ℝ) : Prop where
  norm : (∑ T ∈ S, score w T ^ 2) = 1
  val : (∑ T ∈ S, score w T ^ 4) = L
  bound : ∀ f : Wts, moment 4 4 f ≤ L * (moment 4 2 f)^2
  test : ∀ f : Wts, (∑ T ∈ S, score f T * score w T ^ 3) =
    L * ∑ T ∈ S, score f T * score w T

-- Numerical part of the two tests. The lower bound 369/2000 is
-- supplied by a simple rational choice of the three edge weights.
-- Each cubic certificate expands about its right endpoint.
lemma forced (L u : ℝ) (hl : 369/2000 ≤ L)
    (hu : 369/2000 ≤ u) (hr : u ≤ 2/5) :
    (1-u)*(L-u^2)/100 < u*(4/5*L-3/10*u)^2 ∧
    (1-29/25*u)*(L-641/625*u^2)/100 < u*(3/4*L-3/10*u)^2 := by
  have h1 := sub_nonneg.mpr hu
  have h2 := sub_nonneg.mpr hr
  have h3 := sub_nonneg.mpr hl
  have h4 := mul_nonneg h1 h2
  have q := sq_nonneg (2/5-u)
  have c := mul_nonneg q h1
  have z := mul_nonneg (show 0 ≤ u by linarith only [hu]) (sq_nonneg (L-369/2000))
  constructor
  · have e : 0 ≤ 2*u*(4/5)*(4/5*(369/2000)-3/10*u) - (1-u)/100 := by
      linarith only [h1,h2,h4]
    linarith only [z, h2, q, c, mul_nonneg h3 e]
  · have e : 0 ≤ 2*u*(3/4)*(3/4*(369/2000)-3/10*u) - (1-29/25*u)/100 := by
      linarith only [h1,h2,h4]
    linarith only [z,h2,q,c,mul_nonneg h3 e,sq_nonneg (2/5-u-7/100)]

lemma forced_sum (L a : ℝ) (hl : 369/2000 ≤ L)
    (ha : 27/200 ≤ a) (hr : a ≤ 7/25) :
    (1-5/3*a)*(L-17/9*a^2)/100 < 3*a*(L-3/5*a)^2 := by
  have h1 := sub_nonneg.mpr ha
  have h2 := sub_nonneg.mpr hr
  have h3 := sub_nonneg.mpr hl
  have q := sq_nonneg (7/25-a)
  have c := mul_nonneg q h1
  have z := mul_nonneg (show 0 ≤ a by linarith only [ha]) (sq_nonneg (L-369/2000))
  have e : 0 ≤ 6*a*(369/2000-3/5*a) - (1-5/3*a)/100 := by
    linarith only [h1,h2,mul_nonneg h1 h2]
  linarith only [z,h2,q,c,mul_nonneg h3 e]

lemma squeeze {p q L : ℝ}
    (hl : 369/2000 ≤ L) (hu : L ≤ p^2) (hr : p^2 ≤ 2/5) (hq : q^2 ≤ p^2)
    (hs : p^2+q^2 ≤ 1) (hv : p^4+q^4 ≤ L)
    (hminus : ((p-q/2)*L - 3/10*p^3)^2 ≤ (1-(p^2+q^2))*(L-(p^4+q^4))/100)
    (hplus : ((p+q)*L - 3/5*(p^3+q^3))^2 ≤ (1-(p^2+q^2))*(L-(p^4+q^4))/100) :
    7/25 < p^2-p*q+q^2 ∧ 7/15 < p^2+q^2 := by
  have l0 : 0 ≤ L := by linarith only [hl]
  have h0 := forced L (p^2) hl (hl.trans hu) hr
  have hstep (x : ℝ) (hx : p*q ≤ (2-2*x)*p^2) (hb : 0 ≤ x*L-3/10*p^2) :
      p^2*(x*L-3/10*p^2)^2 ≤ (1-(p^2+q^2))*(L-(p^4+q^4))/100 := by
    let t := (p-q/2)*L - 3/10*p^3
    have h : 0 ≤ p*t - p^2*(x*L-3/10*p^2) := by
      unfold t
      linarith only [mul_le_mul_of_nonneg_left hx l0]
    change t^2 ≤ _ at hminus
    linarith only [hminus, sq_nonneg (t-p*(x*L-3/10*p^2)), mul_nonneg h hb]
  have liftProd (a b : ℝ) (ha : a ≤ p^2+q^2) (hb : b ≤ p^4+q^4) :
      (1-(p^2+q^2))*(L-(p^4+q^4))/100 ≤ (1-a)*(L-b)/100 :=
    div_le_div_of_nonneg_right
      (mul_le_mul (sub_le_sub_left ha _) (sub_le_sub_left hb _) (sub_nonneg.mpr hv)
        (sub_nonneg.mpr (ha.trans hs))) (by norm_num)
  have h1 : 2/5*p^2 < p*q := by
    by_contra! hn
    apply h0.1.not_ge
    apply (hstep (4/5) (by linarith only [hn]) (by linarith only [hr,hl])).trans
    exact liftProd _ _ (by linarith only [sq_nonneg q]) (by linarith only [pow_nonneg (sq_nonneg q) 2])
  have h2 : 1/2*p^2 < p*q := by
    by_contra! hn
    have hy : 4/25*p^2 ≤ q^2 := by linarith only [h1, sq_nonneg (q-2/5*p)]
    apply h0.2.not_ge
    apply (hstep (3/4) (by linarith only [hn]) (by linarith only [hr,hl])).trans
    exact liftProd _ _ (by linarith only [hy])
      (by linarith only [pow_le_pow_left₀ (by positivity) hy 2])
  have h3 : 2*(p^2+q^2) ≤ 5*p*q := by
    have hle : p*q ≤ p^2 := by linarith only [hq, sq_nonneg (p-q)]
    apply le_of_mul_le_mul_left _ (show 0 < p^2 by linarith only [hl, hu])
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h2.le),
      mul_le_mul_of_nonneg_left h2.le (sq_nonneg p)]
  let a := p^2-p*q+q^2
  have ha : 27/200 ≤ a := by
    unfold a
    linarith only [hu,hl,sq_nonneg (q-p/2)]
  have had : 5/3*a ≤ p^2+q^2 := by unfold a; linarith only [h3]
  have he : 7/25 < a := by
    by_contra! hn
    apply (forced_sum L a hl ha hn).not_ge
    have h4 : 3*a ≤ (p+q)^2 := by unfold a; linarith only [h3]
    have h5 : 17/9*a^2 ≤ p^4+q^4 := by
      have h6 : 0 ≤ 4*a - (p^2+q^2) - 5/3*a := by
        unfold a
        linarith only [sq_nonneg (p-q), sq_nonneg p, sq_nonneg q]
      have hh := mul_nonneg (sub_nonneg.mpr had) h6
      unfold a at *
      linarith only [hh]
    apply (mul_le_mul_of_nonneg_right h4 (sq_nonneg (L-3/5*a))).trans
    rw [← mul_pow, show (p+q)*(L-3/5*a) = (p+q)*L - 3/5*(p^3+q^3) by unfold a; ring]
    exact hplus.trans (liftProd _ _ had h5)
  exact ⟨he, by linarith only [he,had]⟩

lemma mem_complS {A : Vtx} (ha : A ∈ S) : Aᶜ ∈ S := by
  rw [in_slice, card_compl, Fintype.card_fin, in_slice.mp ha]

lemma compl_ne {A : Vtx} (ha : A ∈ S) : Aᶜ ≠ A := by
  intro h
  have h1 : (Aᶜ ∩ A).card = 0 := by rw [card_eq_zero]; ext i; simp
  rw [h, inter_self, in_slice.mp ha] at h1
  contradiction

lemma inter_none {A T : Vtx} (ha : A ∈ S) (ht : T ∈ S) :
    (T ∩ A).card = 0 ↔ T = Aᶜ := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, ← subset_compl_iff_disjoint_right]
  exact ⟨fun h => eq_of_subset_of_card_le h (by
    rw [in_slice.mp (mem_complS ha),in_slice.mp ht]), fun h => h.le⟩

lemma mid_inter {A T : Vtx} (ha : A ∈ S) (ht : T ∈ S)
    (ht1 : T ≠ A) (ht2 : T ≠ Aᶜ) : 1 ≤ (T ∩ A).card ∧ (T ∩ A).card ≤ 3 := by
  have h1 := mt (inter_same ht ha).mp ht1
  have h2 := mt (inter_none ha ht).mp ht2
  have h3 : (T ∩ A).card ≤ 4 := (card_le_card inter_subset_left).trans_eq (in_slice.mp ht)
  omega

lemma ends {A : Vtx} (ha : A ∈ S) (w : Wts) :
    score w A = score (rad A (mean A w)) A ∧
    score w Aᶜ = score (rad A (mean A w)) Aᶜ := by
  have h1 : S.filter (fun T => (T ∩ A).card = 4) = {A} := by
    ext T
    rw [mem_filter, mem_singleton]
    exact ⟨fun ht => (inter_same ht.1 ha).mp ht.2,
      fun he => he.symm ▸ ⟨ha,(inter_same ha ha).mpr rfl⟩⟩
  have h2 : S.filter (fun T => (T ∩ A).card = 0) = {Aᶜ} := by
    ext T
    rw [mem_filter, mem_singleton]
    exact ⟨fun ht => (inter_none ha ht.1).mp ht.2,
      fun he => he.symm ▸ ⟨mem_complS ha,(inter_none ha (mem_complS ha)).mpr rfl⟩⟩
  constructor
  · simpa only [h1, sum_singleton] using mean_bin ha w 4
  simpa only [h2, sum_singleton] using mean_bin ha w 0

lemma erase_two {ι : Type} [DecidableEq ι] {D : Finset ι} {a b : ι}
    (ha : a ∈ D) (hb : b ∈ D) (hne : b ≠ a) (f : ι → ℝ) :
    (∑ T ∈ (D.erase a).erase b, f T) = (∑ T ∈ D, f T) - (f a + f b) := by
  have h := sum_erase_add _ f (mem_erase.mpr ⟨hne,hb⟩)
  linarith only [h, sum_erase_add _ f ha]

-- Testing the cubic identity after subtracting the two large coordinates.
lemma test_two {w z : Wts} {L : ℝ} (hw : Opt w L)
    {A : Vtx} (ha : A ∈ S)
    (hsmall : ∀ T ∈ S, T ≠ A → T ≠ Aᶜ → score z T ^ 2 ≤ 1/100) :
    ((∑ T ∈ S, score z T * score w T)*L -
      (score z A * score w A ^ 3 + score z Aᶜ * score w Aᶜ ^ 3))^2 ≤
    (1-(score w A ^ 2 + score w Aᶜ ^ 2)) * (L-(score w A ^ 4 + score w Aᶜ ^ 4))/100 := by
  let D := (S.erase A).erase Aᶜ
  have e := erase_two ha (mem_complS ha) (compl_ne ha)
  have e2 : (∑ T ∈ D, score w T ^ 2) = 1 - (score w A ^ 2 + score w Aᶜ ^ 2) := by
    rw [e, hw.norm]
  have e4 : (∑ T ∈ D, score w T ^ 4) = L - (score w A ^ 4 + score w Aᶜ ^ 4) := by
    rw [e, hw.val]
  have ee : (∑ T ∈ D, (score z T * score w T ^ 2)^2) ≤ (∑ T ∈ D, score w T ^ 4)/100 := by
    rw [div_eq_mul_one_div, sum_mul]
    apply sum_le_sum
    intro T ht
    obtain ⟨hne2,hm⟩ := mem_erase.mp ht
    obtain ⟨hne1,hs⟩ := mem_erase.mp hm
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right (hsmall _ hs hne1 hne2)
      (show 0 ≤ score w T ^ (2*2) by rw [pow_mul]; exact sq_nonneg _)).trans_eq (by ring)
  have h := sum_mul_sq_le_sq_mul_sq D (score w) (fun T => score z T * score w T ^ 2)
  have et : (∑ T ∈ D, score w T * (score z T * score w T ^ 2)) =
      (∑ T ∈ D, score z T * score w T ^ 3) := sum_congr rfl fun i _ => by ring
  rw [et, e, hw.test, mul_comm L] at h
  refine (h.trans (mul_le_mul_of_nonneg_left ee (sum_nonneg fun i _ => sq_nonneg _))).trans_eq ?_
  rw [e2, e4, mul_div_assoc]

-- The two columns for A and its complement are combined with a
-- parameter c. The cases c = -1/2 and c = 1 give different tests.
noncomputable def weights (c : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (1+2*c)/30 else if j = 1 then -(1+c)/30 else (2+c)/30
noncomputable def col (A : Vtx) (c : ℝ) := rad A (weights c)

set_option maxHeartbeats 1500000 in
lemma dual (c : ℝ) (j : ℕ) (hj : j ≤ 2) :
    profile 8 4 2 j 4 (fn 4 (weights c)) =
      (if j = 2 then 1 else 0) + (if j = 0 then c else 0) := by
  interval_cases j <;>
    norm_num [fn, profile, ways, pick, weights, sum_range_succ, Nat.choose] <;> ring

lemma eval_col {A : Vtx} (ha : A ∈ S) (c : ℝ) (w : Wts) :
    (∑ T ∈ S, score (col A c) T * score w T) = score w A + c * score w Aᶜ := by
  have hed (e : Vtx) (he : e ∈ slice 8 2) :
      (∑ T ∈ S with e ⊆ T, score (col A c) T) =
        (if e ⊆ A then 1 else 0) + (if e ⊆ Aᶜ then c else 0) := by
    have hle : (e ∩ A).card ≤ 2 := (card_le_card inter_subset_left).trans_eq (in_slice.mp he)
    have hi : (e ∩ A).card = 0 ↔ e ⊆ Aᶜ := by
      rw [card_eq_zero, ← disjoint_iff_inter_eq_empty, ← subset_compl_iff_disjoint_right]
    conv_rhs => simp only [← inter_full (A := A) he, ← hi]
    rw [← dual _ _ hle, ← over_edge ha he]
    exact sum_congr rfl fun T ht => eval_rad (mem_filter.mp ht).1 A _
  have hh (B : Vtx) : (slice 8 2).filter (· ⊆ B) = B.powersetCard 2 := by
    ext e
    simp [slice, and_comm]
  conv_lhs => enter [2,T]; rw [mul_comm]
  rw [swap, score, score, ← hh, ← hh, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun e he => by
    rw [hed e he, mul_add, mul_ite, mul_one, mul_zero, mul_ite, mul_zero, mul_ite, mul_zero,
      mul_comm (w e) c]

lemma col_diag {A : Vtx} (ha : A ∈ S) (c : ℝ) :
    score (col A c) A = (2+c)/5 ∧ score (col A c) Aᶜ = (1+2*c)/5 := by
  have hi := (inter_none ha (mem_complS ha)).mpr rfl
  unfold col
  rw [eval_rad ha, eval_rad (mem_complS ha), inter_self, in_slice.mp ha, hi]
  constructor <;> norm_num [fn, profile, ways, pick, weights, sum_range_succ, Nat.choose] <;> ring

lemma col_off {A T : Vtx} (ha : A ∈ S) (ht : T ∈ S) (h1 : T ≠ A) (h2 : T ≠ Aᶜ)
    {c : ℝ} (hc : c = -1/2 ∨ c = 1) : score (col A c) T ^ 2 ≤ 1/100 := by
  unfold col
  rw [eval_rad ht]
  obtain ⟨hx,hy⟩ := mid_inter ha ht h1 h2
  generalize (T ∩ A).card = i at *
  rcases hc with rfl | rfl <;> interval_cases i <;>
    norm_num [fn, profile, ways, pick, weights, sum_range_succ, Nat.choose]

lemma pointwise {w : Wts} {L : ℝ} (hw : Opt w L) {A : Vtx} (ha : A ∈ S) :
    score w A ^ 2 ≤ 2/5 := by
  have h := sum_mul_sq_le_sq_mul_sq S (score (col A 0)) (score w)
  have hh : (∑ T ∈ S, score (col A 0) T ^ 2) = 2/5 := by
    simp only [sq, eval_col ha, zero_mul, add_zero, (col_diag ha 0).1]
  simpa only [eval_col ha, zero_mul, add_zero, hw.norm, hh, mul_one] using h

lemma capture {w : Wts} {L : ℝ} (hw : Opt w L) (hl : 369/2000 ≤ L) :
    ∃ A ∈ S, 7/25 < score w A ^ 2 - score w A * score w Aᶜ + score w Aᶜ ^ 2 ∧
             7/15 < score w A ^ 2 + score w Aᶜ ^ 2 := by
  obtain ⟨A,ha,he,hm⟩ := max_sq (k := 4) (w := w) hw.norm
  let p := score w A
  let q := score w Aᶜ
  have hv : moment 4 4 w = L := hw.val
  rw [hv] at he
  have pair (n : ℕ) (hn : Even n) : p^n + q^n ≤ ∑ T ∈ S, score w T ^ n := by
    apply sub_nonneg.mp
    rw [← erase_two ha (mem_complS ha) (compl_ne ha) (fun T => score w T ^ n)]
    exact sum_nonneg fun T _ => hn.pow_nonneg _
  have test (c : ℝ) (hc : c = -1/2 ∨ c = 1) :
      ((p+c*q)*L - ((2+c)/5*p^3+(1+2*c)/5*q^3))^2 ≤
        (1-(p^2+q^2))*(L-(p^4+q^4))/100 := by
    have ht := test_two (z := col A c) hw ha (fun _ ht h1 h2 => col_off ha ht h1 h2 hc)
    rw [eval_col ha, (col_diag ha c).1, (col_diag ha c).2] at ht
    exact ht
  refine ⟨A,ha,squeeze hl he (pointwise hw ha) (hm _ (mem_complS ha))
    ((pair 2 (by decide)).trans_eq hw.norm) ((pair 4 (by decide)).trans_eq hw.val) ?_ ?_⟩
  · exact le_trans (le_of_eq (by change ((p-q/2)*L-3/10*p^3)^2 =
        ((p+(-1/2)*q)*L-((2+(-1/2))/5*p^3+(1+2*(-1/2))/5*q^3))^2; ring))
      (test (-1/2) (.inl rfl))
  exact le_trans (le_of_eq (by change ((p+q)*L-3/5*(p^3+q^3))^2 =
      ((p+1*q)*L-((2+1)/5*p^3+(1+2*1)/5*q^3))^2; ring)) (test 1 (.inr rfl))

-- Reparametrize a radial score by its even quadratic part (x,y)
-- and the coefficient z of its odd linear part.
noncomputable def value (x y z : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then x-2*z else if i = 1 then y-z else if i = 2 then (4*y-x)/3
  else if i = 3 then y+z else x+2*z

noncomputable def U (x y : ℝ) := 2*x^4 + 32*y^4 + 4/9*(4*y-x)^4
noncomputable def V (x y : ℝ) := 6*x^2 - 32*x*y + 96*y^2
noncomputable def W (x y : ℝ) := 48*x^2 + 192*y^2

lemma three (b : ℕ → ℝ) : ∃ x y z : ℝ, ∀ i ≤ 4, fn 4 b i = value x y z i := by
  refine ⟨3*(b 2+b 0), 3/2*(b 2+b 0)+3*b 1, 3/2*(b 2-b 0), ?_⟩
  intro i hi
  interval_cases i <;> norm_num [fn, profile, ways, pick, sum_range_succ, Nat.choose, value] <;> ring

lemma radial_form {A : Vtx} (ha : A ∈ S) (b : ℕ → ℝ) :
    ∃ x y z : ℝ, (∀ T ∈ S, score (rad A b) T = value x y z (T ∩ A).card) ∧
      moment 4 2 (rad A b) = V x y + 40*z^2 ∧
      moment 4 4 (rad A b) = U x y + W x y*z^2 + 64*z^4 := by
  obtain ⟨x,y,z,h⟩ := three b
  have he (T : Vtx) (ht : T ∈ S) : score (rad A b) T = value x y z (T ∩ A).card :=
    (eval_rad ht _ _).trans (h _ ((card_le_card inter_subset_left).trans_eq (in_slice.mp ht)))
  have hp (p : ℕ) : moment 4 p (rad A b) =
      profile 8 4 0 0 4 (fun i => (value x y z i)^p) := by
    rw [← on_slice ha]
    exact sum_congr rfl fun T ht => congrArg (· ^ p) (he T ht)
  refine ⟨x,y,z,he,?_,?_⟩ <;> rw [hp] <;>
    norm_num [profile, ways, pick, sum_range_succ, Nat.choose, value, U, V, W] <;> ring

lemma lower {w : Wts} {L : ℝ} (hw : Opt w L) : 369/2000 ≤ L := by
  let A : Vtx := {0,1,2,3}
  have ha : A ∈ S := by rw [in_slice]; decide
  let b (j : ℕ) : ℝ := if j = 0 then 2/3 else if j = 1 then -11/20 else 1
  have h := hw.bound (rad A b)
  have hp (p : ℕ) : moment 4 p (rad A b) =
      profile 8 4 0 0 4 (fun i => (fn 4 b i)^p) := by
    rw [← on_slice ha]
    exact sum_congr rfl fun T ht => congrArg (· ^ p) (eval_rad ht A b)
  rw [hp,hp] at h
  norm_num [fn, profile, ways, pick, sum_range_succ, Nat.choose, b] at h
  linarith only [h]

lemma score_sub (w z : Wts) (T : Vtx) : score (w-z) T = score w T - score z T := by
  simp only [score, Pi.sub_apply, sum_sub_distrib]

lemma orthogonal {A : Vtx} (ha : A ∈ S) (w : Wts) (p : ℕ) :
    let z := rad A (mean A w)
    (∑ T ∈ S, score (w-z) T * score z T ^ p) = 0 := by
  intro z
  let f (i : ℕ) := (fn 4 (mean A w) i)^p
  have eq (u : Wts) : (∑ T ∈ S, score u T * score z T ^ p) =
      ∑ T ∈ S, score u T * f (T ∩ A).card :=
    sum_congr rfl fun T ht => by unfold z f; rw [eval_rad ht]
  simp only [score_sub, sub_mul, sum_sub_distrib]
  rw [eq,eq]
  exact sub_eq_zero.mpr (mean_test ha w f)

lemma variance {w z : Wts} {L : ℝ} (hw : Opt w L)
    (ho : (∑ T ∈ S, score (w-z) T * score z T) = 0) :
    moment 4 2 z + moment 4 2 (w-z) = 1 := by
  change (∑ T ∈ S, score z T ^ 2) + ∑ T ∈ S, score (w-z) T ^ 2 = 1
  calc
    _ = (∑ T ∈ S, score w T ^ 2) - 2 * ∑ T ∈ S, score (w-z) T * score z T := by
      rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by rw [score_sub]; ring
    _ = _ := by rw [ho, hw.norm, mul_zero, sub_zero]

-- Almost all the squared norm is accounted for by the radial part.
lemma radial_norm {A : Vtx} (ha : A ∈ S) {b : ℕ → ℝ}
    (h1 : 7/25 < score (rad A b) A ^ 2 - score (rad A b) A * score (rad A b) Aᶜ +
      score (rad A b) Aᶜ ^ 2) (h2 : 7/15 < score (rad A b) A ^ 2 + score (rad A b) Aᶜ ^ 2)
    (hn : moment 4 2 (rad A b) ≤ 1) :
    14/15 < moment 4 2 (rad A b) ∧
      ∀ T ∈ S, T ≠ A → T ≠ Aᶜ → score (rad A b) T ^ 2 ≤ 1/30 := by
  obtain ⟨x,y,z,h,hq,_⟩ := radial_form ha b
  rw [h A ha, h Aᶜ (mem_complS ha), inter_self, in_slice.mp ha,
    (inter_none ha (mem_complS ha)).mpr rfl] at h1 h2
  norm_num [value] at h1 h2
  rw [hq] at hn ⊢
  unfold V at hn ⊢
  constructor
  · linarith only [h1, sq_nonneg (6*y-x)]
  intro T ht hne hne'
  rw [h T ht]
  obtain ⟨hle,hge⟩ := mid_inter ha ht hne hne'
  generalize (T ∩ A).card = i at *
  interval_cases i <;> norm_num [value] <;>
    linarith only [h2,hn,sq_nonneg (y-z),sq_nonneg (y+z),sq_nonneg (4*y-x)]

lemma contract {w z : Wts} {L : ℝ} (hw : Opt w L) (hl : 369/2000 ≤ L)
    (ho : (∑ T ∈ S, score (w-z) T * score z T) = 0)
    (ho3 : (∑ T ∈ S, score (w-z) T * score z T ^ 3) = 0)
    (he : moment 4 2 (w-z) < 1/15)
    (hoff : ∀ T ∈ S, score w T = score z T ∨ score z T ^ 2 ≤ 1/30) :
    ∀ T ∈ S, score w T = score z T := by
  let d := w-z
  let E := moment 4 2 d
  have h1 : (∑ T ∈ S, score d T * score w T) = E := by
    change (∑ T ∈ S, score d T * score w T) = (∑ T ∈ S, score d T ^ 2)
    calc
      _ = (∑ T ∈ S, score d T ^ 2) + ∑ T ∈ S, score (w-z) T * score z T := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun T _ => by unfold d; rw [score_sub]; ring
      _ = _ := by rw [ho, add_zero]
  have ht : L*E ≤ 1/8*E + 4*(L*E^2) := by
    calc
      _ = ∑ T ∈ S, score d T * (score w T ^ 3 - score z T ^ 3) := by
        simp only [mul_sub, sum_sub_distrib, hw.test, h1]
        rw [ho3, sub_zero]
      _ ≤ ∑ T ∈ S, (1/8 * score d T ^ 2 + 4 * score d T ^ 4) := by
        apply sum_le_sum
        intro T hT
        rcases hoff T hT with h | h
        · simp [d, score_sub, h]
        have hbound : score w T ^ 2 + score w T * score z T + score z T ^ 2 ≤
            1/8 + 4 * score d T ^ 2 := by
          unfold d
          rw [score_sub]
          linarith only [h, sq_nonneg (3 * score z T - 2 * score w T)]
        have hmul := mul_le_mul_of_nonneg_left hbound (sq_nonneg (score d T))
        unfold d at *
        rw [score_sub] at hmul ⊢
        linarith only [hmul]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hw.bound d) (by norm_num))
  have hh : E = 0 := by
    have hnn : 0 ≤ E := sum_nonneg fun T _ => sq_nonneg _
    rcases hnn.eq_or_lt with h|h
    · exact h.symm
    have hL : 0 < L := by linarith only [hl]
    have hd : 1/8+4*L*E < L := by
      change E < 1/15 at he
      linarith only [hl,mul_lt_mul_of_pos_left he hL]
    linarith only [ht, mul_lt_mul_of_pos_right hd h]
  intro T ht'
  change (∑ T ∈ S, score (w-z) T ^ 2) = 0 at hh
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hh T ht'
  rw [score_sub] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

lemma shape {w : Wts} {L : ℝ} (hw : Opt w L) :
    ∃ x y t : ℝ, V x y + 40*t^2 = 1 ∧ U x y + W x y*t^2 + 64*t^4 = L := by
  have hl := lower hw
  obtain ⟨A,ha,h1,h2⟩ := capture hw hl
  let z := rad A (mean A w)
  have ho : (∑ T ∈ S, score (w-z) T * score z T) = 0 := by
    simpa only [pow_one] using orthogonal ha w 1
  have hq := variance hw ho
  have hn : 0 ≤ moment 4 2 (w-z) := sum_nonneg fun T _ => sq_nonneg _
  have hz : moment 4 2 z ≤ 1 := by linarith only [hq,hn]
  obtain ⟨hp,hp'⟩ := ends ha w
  rw [hp,hp'] at h1 h2
  obtain ⟨hgt,hoff⟩ := radial_norm ha h1 h2 hz
  have hsmall : moment 4 2 (w-z) < 1/15 := by
    change 14/15 < moment 4 2 z at hgt
    linarith only [hgt,hq]
  have he : ∀ T ∈ S, score w T = score z T := by
    apply contract hw hl ho (orthogonal ha w 3) hsmall
    intro T ht
    by_cases h : T = A
    · exact Or.inl (h.symm ▸ hp)
    by_cases h' : T = Aᶜ
    · exact Or.inl (h'.symm ▸ hp')
    exact Or.inr (hoff T ht h h')
  have eq (p : ℕ) : moment 4 p z = ∑ T ∈ S, score w T ^ p :=
    sum_congr rfl fun T ht => congrArg (· ^ p) (he T ht).symm
  obtain ⟨x,y,t,_,hV,hU⟩ := radial_form ha (mean A w)
  exact ⟨x,y,t,hV.symm.trans ((eq 2).trans hw.norm), hU.symm.trans ((eq 4).trans hw.val)⟩

-- Exact optimization of the remaining three variables. First
-- eliminate the square of the odd parameter by completing a square.
noncomputable def G (r : ℝ) :=
  746 - 3584*r + 3216*r^2 + 46336*r^3 - 12064*r^4
noncomputable def H (r : ℝ) :=
  -59 - 64*r - 264*r^2 - 1024*r^3 + 16*r^4
noncomputable def dG (r : ℝ) :=
  -3584 + 2*3216*r + 3*46336*r^2 - 4*12064*r^3
noncomputable def dH (r : ℝ) :=
  -64 - 2*264*r - 3*1024*r^2 + 4*16*r^3

lemma quotient {r : ℝ} (hr : 1/6 ≤ r) (hr' : r ≤ 7/40)
    (he : 112*r^4 + 160*r^3 + 108*r^2 + 35*r - 10 = 0) :
    let K := -H r / G r
    18/100 ≤ K ∧ K ≤ 19/100 ∧ H r + K * G r = 0 ∧ dH r + K * dG r = 0 := by
  intro K
  have ha := sub_nonneg.mpr hr
  have hb : r-1/6 ≤ 1/120 := by linarith only [hr']
  have h2 := pow_le_pow_left₀ ha hb 2
  have h3 := pow_le_pow_left₀ ha hb 3
  have h4 := pow_le_pow_left₀ ha hb 4
  have hP : 0 < G r := by
    unfold G
    linarith only [ha,sq_nonneg (r-1/6),pow_nonneg ha 3,h4]
  have hk : H r + K * G r = 0 := by
    unfold K
    rw [div_mul_cancel₀ _ hP.ne', add_neg_cancel]
  refine ⟨(le_div_iff₀ hP).mpr ?_,(div_le_iff₀ hP).mpr ?_,hk,?_⟩
  · unfold H G
    linarith only [ha,h2,h3,pow_nonneg ha 4]
  · unfold H G
    linarith only [hb,sq_nonneg (r-1/6),pow_nonneg ha 3,h4]
  apply (mul_eq_zero.mp (show G r * (dH r + K * dG r) = 0 from ?_)).resolve_left hP.ne'
  have ident : G r * (dH r + K * dG r) =
      (25920 + 92160*r - 103680*r^2) * (112*r^4 + 160*r^3 + 108*r^2 + 35*r - 10)
        + dG r * (H r + K * G r) := by
    unfold G H dG dH
    ring
  rw [ident, he, hk, mul_zero, mul_zero, add_zero]

-- The eliminated quartic has a double root at y = r*x.
lemma factored {r K : ℝ} (he : H r + K * G r = 0) (hd : dH r + K * dG r = 0)
    (x y : ℝ) :
    let a := 16-12064*K
    let b := 46336*K-1024
    let c := 3216*K-264
    (9/256) * (4*(1600*K-64)*(K*V x y ^ 2 - U x y) - (80*K*V x y - W x y)^2) =
      (y-r*x)^2 * (a*y^2 + (b+2*a*r)*x*y + (c+2*b*r+3*a*r^2)*x^2) := by
  dsimp only [H, G, dH, dG, V, U, W] at *
  linear_combination x^4 * he + (y-r*x)*x^3 * hd

lemma positive_factor {r K x y : ℝ} (hl : 18/100 ≤ K) (hu : K ≤ 19/100)
    (hr : 1/6 ≤ r) (hr' : r ≤ 7/40) (hxy : y^2 ≤ x*y) :
    let a := 16-12064*K
    let b := 46336*K-1024
    let c := 3216*K-264
    0 ≤ a*y^2 + (b+2*a*r)*x*y + (c+2*b*r+3*a*r^2)*x^2 := by
  intro a b c
  have ha : -2300 ≤ a := by unfold a; linarith only [hu]
  have hb : 7300 ≤ b := by unfold b; linarith only [hl]
  have hc : 300 ≤ c := by unfold c; linarith only [hl]
  have h0 : 0 ≤ r := by linarith only [hr]
  have h1 : 6000 ≤ b+2*a*r := by
    linarith only [hb,hr',mul_le_mul_of_nonneg_right ha h0]
  have h2 : 0 ≤ c+2*b*r+3*a*r^2 := by
    linarith only [hc,hr, mul_le_mul_of_nonneg_right hb h0, mul_le_mul_of_nonneg_right ha
      (sq_nonneg r), pow_le_pow_left₀ h0 hr' 2]
  linarith only [mul_nonneg h2 (sq_nonneg x), mul_nonneg (by linarith only [h1] :
    0 ≤ b+2*a*r) (sub_nonneg.mpr hxy), mul_nonneg (by linarith only [h1,ha] :
    0 ≤ a+(b+2*a*r)) (sq_nonneg y)]

lemma outside {K x y t : ℝ} (hl : 18/100 ≤ K) (hxy : x*y ≤ y^2) :
    U x y + W x y*t^2 + 64*t^4 ≤ K*(V x y+40*t^2)^2 := by
  have hv : 6*x^2+64*y^2 ≤ V x y := by unfold V; linarith only [hxy]
  have hh : (4*y-x)^2 ≤ 3*x^2+24*y^2 := by
    linarith only [sq_nonneg (x+2*y)]
  have h4 := pow_le_pow_left₀ (sq_nonneg _) hh 2
  have h5 := pow_le_pow_left₀ (by positivity : 0 ≤ 6*x^2+64*y^2) hv 2
  have h6 := mul_le_mul_of_nonneg_right hv (sq_nonneg t)
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  unfold W U
  linarith only [h4, h5, h6, sq_nonneg (x*y), sq_nonneg (x*t), sq_nonneg (y*t),
    pow_nonneg (sq_nonneg x) 2, pow_nonneg (sq_nonneg y) 2, pow_nonneg (sq_nonneg t) 2]

lemma sharp {r : ℝ} (hr : 1/6 ≤ r) (hr' : r ≤ 7/40)
    (he : 112*r^4 + 160*r^3 + 108*r^2 + 35*r - 10 = 0)
    (x y t : ℝ) :
    U x y + W x y*t^2 + 64*t^4 ≤ (-H r / G r)*(V x y+40*t^2)^2 := by
  let K := -H r / G r
  obtain ⟨hl,hu,hp,hd⟩ := quotient hr hr' he
  rcases le_total (x*y) (y^2) with hout|hin
  · exact outside hl hout
  change 18/100 ≤ K at hl
  have hdisc : 0 ≤ 4*(1600*K-64)*(K*V x y ^ 2 - U x y) - (80*K*V x y - W x y)^2 := by
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 9/256)
    rw [factored (r := r) hp hd]
    exact mul_nonneg (sq_nonneg _) (positive_factor hl hu hr hr' hin)
  change _ ≤ K*(V x y + 40*t^2)^2
  apply le_of_mul_le_mul_left _ (show 0 < 4*(1600*K-64) by linarith only [hl])
  linarith only [hdisc, sq_nonneg (2*(1600*K-64)*t^2 + (80*K*V x y - W x y))]

theorem opt_bound {w : Wts} {L r : ℝ} (hw : Opt w L)
    (hr : 1/6 ≤ r) (hr' : r ≤ 7/40)
    (he : 112*r^4 + 160*r^3 + 108*r^2 + 35*r - 10 = 0) :
    L ≤ (16*r^4-1024*r^3-264*r^2-64*r-59) /
      (2*(6032*r^4-23168*r^3-1608*r^2+1792*r-373)) := by
  obtain ⟨x,y,t,hq,hv⟩ := shape hw
  have h := sharp hr hr' he x y t
  rw [hv,hq,one_pow,mul_one, neg_div, ← div_neg] at h
  rw [show 16*r^4-1024*r^3-264*r^2-64*r-59 = H r by unfold H; ring,
    show 2*(6032*r^4-23168*r^3-1608*r^2+1792*r-373) = -G r by unfold G; ring]
  exact h

-- The parent proves existence and the first-variation identity
-- on any nonzero finite-dimensional space of scores.
lemma extremum : ∃ (w : Wts) (L : ℝ), Opt w L := by
  let M : Wts →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun w T => score w T.val
      map_add' := by intro a b; ext T; simp [score, sum_add_distrib]
      map_smul' := by intro c a; ext T; simp [score, mul_sum] }
  have nonzero : ∃ u ∈ LinearMap.range M, u ≠ 0 := by
    let A : Vtx := {0,1,2,3}
    have ha : A ∈ S := by rw [in_slice]; decide
    refine ⟨M (fun _ => 1), ⟨_,rfl⟩, ?_⟩
    intro he
    have h0 := congrFun he ⟨A,ha⟩
    change (∑ e ∈ A.powersetCard 2, (1:ℝ)) = 0 at h0
    rw [sum_const, card_powersetCard, in_slice.mp ha] at h0
    norm_num [Nat.choose] at h0
  obtain ⟨_,⟨w,rfl⟩,hn,hb,ht⟩ := QuarticVariation.exists_optimizer _ nonzero
  have eq (f : Wts) (p : ℕ) : moment 4 p f = ∑ T : ↥S, (M f T)^p :=
    (sum_attach S (fun T => score f T ^ p)).symm
  refine ⟨w, moment 4 4 w, ⟨(eq w 2).trans hn,rfl,?_,?_⟩⟩
  · intro f
    rw [eq,eq,eq]
    exact hb (M f) ⟨_,rfl⟩
  intro f
  have h := ht (M f) ⟨_,rfl⟩
  have shift (g : Vtx → ℝ) : (∑ T ∈ S, g T) = ∑ T : ↥S, g T.val :=
    (sum_attach _ _).symm
  rw [shift, shift, eq]
  conv_lhs => enter [2,T]; rw [mul_comm]
  conv_rhs => arg 2; enter [2,T]; rw [mul_comm]
  exact h

end McKayCenter

open McKayCenter

theorem OMA.solution : OMA.R_mo_506044_R1_H3_R1.H1 := by
  intro r hr hr' he w
  obtain ⟨u,L,hu⟩ := extremum
  exact (hu.bound w).trans
    (mul_le_mul_of_nonneg_right (opt_bound hu hr hr' he) (sq_nonneg _))
