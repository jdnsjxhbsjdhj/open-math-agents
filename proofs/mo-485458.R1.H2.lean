import OMAReductions.R_mo_485458_R1
import Mathlib

-- Credit: @longvvy

noncomputable section
namespace GraphThreshold

open Finset

variable {α : Type} [DecidableEq α] {s : Finset α} {i : α} {p : ℝ}

def avg (s : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ x ∈ s.powerset, p ^ x.card * (1-p) ^ (s.card-x.card) * f x

def yes (i : α) (f : Finset α → ℝ) (x : Finset α) := f (insert i x)
def dif (i : α) (f : Finset α → ℝ) (x : Finset α) := yes i f x - f x
def mix (p : ℝ) (i : α) (f : Finset α → ℝ) (x : Finset α) :=
  p * yes i f x + (1-p) * f x

section
omit [DecidableEq α]

theorem avg_empty (p : ℝ) (f : Finset α → ℝ) : avg ∅ p f = f ∅ := by
  simp [avg]

theorem avg_add (s : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    avg s p (fun x => f x + g x) = avg s p f + avg s p g := by
  simp [avg, mul_add, sum_add_distrib]

theorem avg_sub (s : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    avg s p (fun x => f x - g x) = avg s p f - avg s p g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (s : Finset α) (p r : ℝ) (f : Finset α → ℝ) :
    avg s p (fun x => r * f x) = r * avg s p f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum {β : Type} (s : Finset α) (p : ℝ) (t : Finset β)
    (f : β → Finset α → ℝ) :
    avg s p (fun x => ∑ j ∈ t, f j x) = ∑ j ∈ t, avg s p (f j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_mono (hp : p ∈ Set.Icc (0 : ℝ) 1) {f g : Finset α → ℝ}
    (h : ∀ x ⊆ s, f x ≤ g x) : avg s p f ≤ avg s p g := by
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x (mem_powerset.mp hx)) ?_
  exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)


end

theorem avg_insert (hi : i ∉ s) (p : ℝ) (f : Finset α → ℝ) :
    avg (insert i s) p f = (1-p) * avg s p f + p * avg s p (yes i f) := by
  unfold avg
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    have h := card_le_card (mem_powerset.mp hx)
    rw [card_insert_of_notMem hi, show s.card + 1 - x.card = s.card - x.card + 1 by omega,
      pow_succ]
    ring
  · refine sum_congr rfl fun x hx => ?_
    rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono (mem_powerset.mp hx) hi),
      Nat.add_sub_add_right, pow_succ]
    unfold yes
    ring

omit [DecidableEq α] in
theorem avg_const (s : Finset α) (p c : ℝ) : avg s p (fun _ => c) = c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [avg_empty]
  | @insert i s hi ih =>
    rw [avg_insert hi]
    unfold yes
    rw [ih]
    ring

omit [DecidableEq α] in
theorem avg_nonneg (hp : p ∈ Set.Icc (0 : ℝ) 1) {f : Finset α → ℝ}
    (h : ∀ x ⊆ s, 0 ≤ f x) : 0 ≤ avg s p f := by
  simpa only [avg_const] using avg_mono (f := fun _ => 0) hp h

def infl (s : Finset α) (p : ℝ) (f : Finset α → ℝ) :=
  ∑ j ∈ s, avg (s.erase j) p (dif j f)

theorem yes_dif (i j : α) (f : Finset α → ℝ) :
    yes i (dif j f) = dif j (yes i f) := by
  funext x
  simp only [yes, dif, insert_comm i j]

theorem infl_insert (hi : i ∉ s) (p : ℝ) (f : Finset α → ℝ) :
    infl (insert i s) p f = avg s p (dif i f) + ((1-p) * infl s p f +
      p * infl s p (yes i f)) := by
  unfold infl
  rw [sum_insert hi, erase_insert hi, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
    avg_insert (notMem_mono (erase_subset _ _) hi), yes_dif]

theorem russo (s : Finset α) (p : ℝ) (f : Finset α → ℝ) :
    HasDerivAt (fun q => avg s q f) (infl s p f) p := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa only [avg_empty, infl, sum_empty] using hasDerivAt_const p (f ∅)
  | @insert i s hi ih =>
    have hd : avg s p (dif i f) = avg s p (yes i f) - avg s p f := avg_sub _ _ _ _
    simp only [avg_insert hi, infl_insert hi, hd]
    convert (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p)).mul (ih f)).add
      ((hasDerivAt_id' p).mul (ih (yes i f))) using 1
    all_goals first | rfl | (simp only [Pi.sub_apply]; ring)


theorem rising {f : Finset α → ℝ} (hf : Monotone f) (s : Finset α) :
    MonotoneOn (fun q => avg s q f) (Set.Icc (0 : ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (russo s x f).continuousAt.continuousWithinAt)
    (fun x _ => (russo s x f).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(russo s x f).deriv]
  exact sum_nonneg fun j _ => avg_nonneg (interior_subset hx)
    fun t _ => sub_nonneg.mpr (hf (subset_insert j t))

theorem pick_bias {a b δ ε : ℝ} (ha : 0 < a) (hb : b < 1)
    (he : 0 < ε) (hab : (1+ε)*a ≤ b)
    {f : Finset α → ℝ} (hf : Monotone f)
    (ha' : δ ≤ avg s a f) (hb' : avg s b f ≤ 1-δ) (hd : 0 < δ) :
    ∃ q ∈ Set.Ioo a b, δ ≤ avg s q f ∧ avg s q f ≤ 1-δ ∧
      q * infl s q f ≤ (1+ε)/ε := by
  have h : a < b := by nlinarith
  obtain ⟨q, hq, hq'⟩ := exists_hasDerivAt_eq_slope (fun t => avg s t f)
    (fun t => infl s t f) h (fun t _ => (russo s t f).continuousAt.continuousWithinAt)
    (fun t _ => russo s t f)
  have ha0 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le, (h.trans hb).le⟩
  have hb0 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha.trans h).le, hb.le⟩
  have hq0 : q ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha.trans hq.1).le, (hq.2.trans hb).le⟩
  refine ⟨q, hq, ha'.trans (rising hf s ha0 hq0 hq.1.le),
    (rising hf s hq0 hb0 hq.2.le).trans hb', ?_⟩
  rw [hq', ← mul_div_assoc, div_le_div_iff₀ (sub_pos.mpr h) he]
  have hl : q * (avg s b f - avg s a f) ≤ b := by
    apply le_trans _ hq.2.le
    exact mul_le_of_le_one_right hq0.1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hl he.le]

def v (p : ℝ) := p * (1-p)

def chi (p : ℝ) (t x : Finset α) : ℝ :=
  ∏ i ∈ t, ((if i ∈ x then 1 else 0) - p)

def coeff (s : Finset α) (p : ℝ) (f : Finset α → ℝ) (t : Finset α) :=
  avg s p (fun x => f x * chi p t x) / v p ^ t.card

theorem chi_insert (p : ℝ) {t : Finset α} (hit : i ∉ t) (x : Finset α) :
    chi p (insert i t) x = ((if i ∈ x then 1 else 0) - p) * chi p t x :=
  prod_insert hit

theorem chi_yes (p : ℝ) {t : Finset α} (hit : i ∉ t) (x : Finset α) :
    chi p t (insert i x) = chi p t x := by
  refine prod_congr rfl fun j hj => ?_
  simp [ne_of_mem_of_not_mem hj hit]

omit [DecidableEq α] in
theorem avg_congr {f g : Finset α → ℝ} (h : ∀ x ⊆ s, f x = g x) (p : ℝ) :
    avg s p f = avg s p g :=
  sum_congr rfl fun x hx => congrArg (_ * ·) (h x (mem_powerset.mp hx))

theorem coeff_out (hi : i ∉ s) (p : ℝ) (f : Finset α → ℝ)
    {t : Finset α} (ht : t ⊆ s) :
    coeff (insert i s) p f t = coeff s p (mix p i f) t := by
  unfold coeff
  rw [avg_insert hi]
  congr 1
  rw [← avg_mul, ← avg_mul, ← avg_add]
  refine avg_congr (fun x _ => ?_) _
  simp only [yes, chi_yes p (notMem_mono ht hi), mix]
  ring

theorem vp (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < v p :=
  mul_pos hp.1 (sub_pos.mpr hp.2)

theorem coeff_in (hi : i ∉ s) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (f : Finset α → ℝ)
    {t : Finset α} (ht : t ⊆ s) :
    coeff (insert i s) p f (insert i t) = coeff s p (dif i f) t := by
  have hit := notMem_mono ht hi
  unfold coeff
  rw [avg_insert hi, card_insert_of_notMem hit, pow_succ, ← avg_mul, ← avg_mul, ← avg_add]
  have heq : ∀ x ⊆ s, (1-p) * (f x * chi p (insert i t) x) +
      p * yes i (fun y => f y * chi p (insert i t) y) x =
      v p * (dif i f x * chi p t x) := by
    intro x hx
    simp only [yes, chi_insert p hit, if_neg (notMem_mono hx hi), mem_insert_self,
      ↓reduceIte, v, dif]
    rw [show chi p t (insert i x) = chi p t x from chi_yes p hit x]
    ring
  rw [avg_congr heq p, avg_mul]
  have hv := vp hp
  field_simp


def energy (p : ℝ) (c : Finset α → ℝ) (t : Finset α) := v p ^ t.card * c t ^ 2

theorem parseval (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (f : Finset α → ℝ) :
    ∑ t ∈ s.powerset, energy p (coeff s p f) t = avg s p (fun x => f x ^ 2) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [energy, coeff, chi, avg_empty]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have h₁ : ∀ t ∈ s.powerset, energy p (coeff (insert i s) p f) t =
        energy p (coeff s p (mix p i f)) t := by
      intro t ht
      rw [energy, coeff_out hi p f (mem_powerset.mp ht)]
      rfl
    have h₂ : ∀ t ∈ s.powerset, energy p (coeff (insert i s) p f) (insert i t) =
        v p * energy p (coeff s p (dif i f)) t := by
      intro t ht
      have ht' := mem_powerset.mp ht
      rw [energy, coeff_in hi hp f ht', card_insert_of_notMem (notMem_mono ht' hi), pow_succ,
        energy]
      ring
    rw [sum_congr rfl h₁, sum_congr rfl h₂, ← mul_sum, ih, ih, avg_insert hi,
      ← avg_mul, ← avg_add, ← avg_mul, ← avg_mul, ← avg_add]
    refine avg_congr (fun x _ => ?_) _
    simp only [mix, dif, yes, v]
    ring

def boundary (s : Finset α) (p : ℝ) (f : Finset α → ℝ) :=
  ∑ i ∈ s, v p * avg (s.erase i) p (fun x => dif i f x ^ 2)

theorem spectral_boundary (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : Finset α → ℝ) :
    (∑ t ∈ s.powerset, (t.card : ℝ) * energy p (coeff s p f) t) = boundary s p f := by
  let w := energy p (coeff s p f)
  have hr : ∀ t ∈ s.powerset, (t.card : ℝ) * w t =
      ∑ i ∈ s, if i ∈ t then w t else 0 := by
    intro t ht
    rw [← sum_filter, show s.filter (· ∈ t) = t by
      ext j
      exact mem_filter.trans ⟨And.right, fun h => ⟨mem_powerset.mp ht h, h⟩⟩]
    simp
  rw [sum_congr rfl hr, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← parseval _ hp, mul_sum]
  conv_lhs =>
    rw [← insert_erase hi, sum_powerset_insert (notMem_erase i s)]
  have hz : ∀ t ∈ (s.erase i).powerset, (if i ∈ t then w t else 0) = 0 :=
    fun t ht => if_neg (notMem_mono (mem_powerset.mp ht) (notMem_erase _ _))
  rw [sum_eq_zero hz, zero_add]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_powerset.mp ht
  have hc := coeff_in (notMem_erase i s) hp f ht'
  rw [insert_erase hi] at hc
  rw [if_pos (mem_insert_self _ _)]
  unfold w energy
  rw [hc, card_insert_of_notMem (notMem_mono ht' (notMem_erase _ _)), pow_succ]
  ring

theorem boundary_eq (s : Finset α) (p : ℝ) {f : Finset α → ℝ}
    (hf : Monotone f) (hb : ∀ x, f x = 0 ∨ f x = 1) :
    boundary s p f = v p * infl s p f := by
  unfold boundary infl
  rw [mul_sum]
  refine sum_congr rfl fun i _ => congrArg (v p * ·) (avg_congr (fun x _ => ?_) p)
  have h : f x ≤ f (insert i x) := hf (subset_insert _ _)
  unfold dif yes
  rcases hb x with h₀ | h₀ <;> rcases hb (insert i x) with h₁ | h₁ <;>
    rw [h₀, h₁] at h ⊢ <;> norm_num at *

theorem tail_bound (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {f : Finset α → ℝ} (hf : Monotone f) (hb : ∀ x, f x = 0 ∨ f x = 1) (d : ℕ) :
    ((d : ℝ) + 1) * ∑ t ∈ s.powerset with d < t.card, energy p (coeff s p f) t ≤
      (1-p) * (p * infl s p f) := by
  rw [show (1-p) * (p * infl s p f) = v p * infl s p f by unfold v; ring,
    ← boundary_eq s p hf hb, ← spectral_boundary s hp, mul_sum]
  have he : ∀ t, 0 ≤ energy p (coeff s p f) t :=
    fun t => mul_nonneg (pow_nonneg (vp hp).le _) (sq_nonneg _)
  refine le_trans (sum_le_sum (g := fun t => (t.card : ℝ) * energy p (coeff s p f) t)
    (fun t ht => mul_le_mul_of_nonneg_right ?_ (he t)))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun t _ _ => mul_nonneg (Nat.cast_nonneg _) (he t)))
  exact_mod_cast (mem_filter.mp ht).2


/- Fourth moments for the centred biased basis. Each pair of supports pays
   one variance factor per coordinate of its union, including overlaps. -/

def series (s : Finset α) (p : ℝ) (c : Finset α → ℝ) (x : Finset α) :=
  ∑ t ∈ s.powerset, c t * chi p t x

theorem series_insert (hi : i ∉ s) (p : ℝ) (c : Finset α → ℝ) {x : Finset α}
    (hx : x ⊆ s) (b : Bool) :
    series (insert i s) p c (if b then insert i x else x) =
      series s p c x + ((if b then 1 else 0)-p) * series s p (yes i c) x := by
  unfold series
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    cases b
    · rfl
    · simp only [↓reduceIte, chi_yes p (notMem_mono (mem_powerset.mp ht) hi)]
  · refine sum_congr rfl fun t ht => ?_
    have hit := notMem_mono (mem_powerset.mp ht) hi
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, chi_insert p hit, mem_insert_self,
      notMem_mono hx hi, chi_yes p hit, yes] <;> ring

theorem fourth_scalar (hp : p ∈ Set.Ioo (0 : ℝ) 1) (a b : ℝ) :
    (1-p) * (a-p*b)^4 + p * (a+(1-p)*b)^4 ≤ a^4 + v p * (8*(a*b)^2 + 3*b^4) := by
  have h : (1-2*p)^2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have h' : 1-3*p+3*p^2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have hx : 6*(a*b)^2+4*(1-2*p)*a*b^3+(1-3*p+3*p^2)*b^4 ≤ 8*(a*b)^2+3*b^4 := by
    nlinarith only [sq_nonneg (a*b-(1-2*p)*b^2),
      mul_le_mul_of_nonneg_right h (show 0 ≤ b^4 by positivity),
      mul_le_mul_of_nonneg_right h' (show 0 ≤ b^4 by positivity)]
  have hy := mul_le_mul_of_nonneg_left hx (vp hp).le
  unfold v at *
  linarith only [hy]

theorem pair_scalar (hp : p ∈ Set.Ioo (0 : ℝ) 1) (a b c d : ℝ) :
    (1-p) * ((a-p*b)^2 * (c-p*d)^2) + p * ((a+(1-p)*b)^2 * (c+(1-p)*d)^2) ≤
    a^2*c^2 + 8*v p*(a^2*d^2+b^2*c^2) + 64*v p*b^2*d^2 := by
  have h : (1-2*p)^2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have h' : 1-3*p+3*p^2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have hx : (a*d+b*c)^2 + 2*(a*d)*(b*c) + 2*(1-2*p)*(a*d+b*c)*(b*d) +
      (1-3*p+3*p^2)*(b*d)^2 ≤ 8*(a^2*d^2+b^2*c^2)+64*b^2*d^2 := by
    nlinarith only [sq_nonneg (a*d-b*c), sq_nonneg (a*d+b*c-(1-2*p)*(b*d)),
      mul_le_mul_of_nonneg_right h (sq_nonneg (b*d)),
      mul_le_mul_of_nonneg_right h' (sq_nonneg (b*d)), sq_nonneg (a*d), sq_nonneg (b*c),
      sq_nonneg (b*d)]
  have hy := mul_le_mul_of_nonneg_left hx (vp hp).le
  unfold v at *
  linarith only [hy]

def pairW (p : ℝ) (t u : Finset α) :=
  (8:ℝ)^t.card * 8^u.card * v p ^ (t ∪ u).card

def moment (s : Finset α) (p : ℝ) (c : Finset α → ℝ) :=
  ∑ t ∈ s.powerset, ∑ u ∈ s.powerset, pairW p t u * (c t ^ 2 * c u ^ 2)

theorem moment_split (hi : i ∉ s) (p : ℝ) (c : Finset α → ℝ) :
    moment (insert i s) p c =
      ∑ t ∈ s.powerset, ∑ u ∈ s.powerset, pairW p t u *
        (c t ^ 2 * c u ^ 2 + 8*v p*(c t ^ 2 * yes i c u ^ 2 + yes i c t ^ 2 * c u ^ 2)
          + 64*v p * yes i c t ^ 2 * yes i c u ^ 2) := by
  unfold moment
  simp only [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => sum_congr rfl fun u hu => ?_
  have ht' := notMem_mono (mem_powerset.mp ht) hi
  have hu' := notMem_mono (mem_powerset.mp hu) hi
  have htu : i ∉ t ∪ u := by simp [ht',hu']
  simp only [pairW, yes, insert_union, union_insert, insert_idem,
    card_insert_of_notMem ht', card_insert_of_notMem hu', card_insert_of_notMem htu, pow_succ]
  ring

theorem hypercontractive (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (c : Finset α → ℝ) :
    avg s p (fun x => series s p c x ^ 4) ≤ moment s p c := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    simp [moment, pairW, series, chi, avg_empty]
    ring_nf
    exact le_rfl
  | @insert i s hi ih =>
    let a := fun t => c t - p * yes i c t
    let b := fun t => c t + (1-p)* yes i c t
    have ha : avg s p (fun x => series (insert i s) p c x ^ 4) =
        avg s p (fun x => series s p a x ^ 4) := by
      refine avg_congr (fun x hx => ?_) _
      rw [show series (insert i s) p c x = _ from series_insert hi p c hx false]
      simp only [a, series, mul_sum, ← sum_add_distrib, Bool.false_eq_true, ↓reduceIte]
      congr 1
      exact sum_congr rfl fun t _ => by ring
    have hb : avg s p (yes i (fun x => series (insert i s) p c x ^ 4)) =
        avg s p (fun x => series s p b x ^ 4) := by
      refine avg_congr (fun x hx => ?_) _
      change series (insert i s) p c (insert i x) ^ 4 = _
      rw [show series (insert i s) p c (insert i x) = _ from series_insert hi p c hx true]
      simp only [b, series, add_mul, sum_add_distrib, mul_assoc, mul_sum, ↓reduceIte]
    rw [avg_insert hi, ha, hb]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih a) (sub_pos.mpr hp.2).le)
      (mul_le_mul_of_nonneg_left (ih b) hp.1.le)) ?_
    rw [moment_split hi]
    simp only [moment, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => sum_le_sum fun u _ => ?_
    rw [mul_left_comm (1-p) (pairW p t u), mul_left_comm p (pairW p t u), ← mul_add]
    apply mul_le_mul_of_nonneg_left (pair_scalar hp _ _ _ _)
    unfold pairW
    have := vp hp
    positivity


theorem pairing (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f c : Finset α → ℝ) :
    avg s p (fun x => f x * series s p c x) =
      ∑ t ∈ s.powerset, c t * (v p ^ t.card * coeff s p f t) := by
  simp only [series, mul_sum]
  rw [avg_sum s p s.powerset (fun t x => f x * (c t * chi p t x))]
  refine sum_congr rfl fun t _ => ?_
  rw [coeff, mul_div_cancel₀ _ (pow_ne_zero _ (vp hp).ne'), ← avg_mul]
  exact avg_congr (fun x _ => mul_left_comm _ _ _) p

theorem series_sq (s : Finset α) (p : ℝ) (c : Finset α → ℝ) :
    avg s p (fun x => series s p c x ^ 2) = ∑ t ∈ s.powerset, energy p c t := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp [series, chi, energy, avg_empty]
  | @insert i s hi ih =>
    have hw : ∀ t ∈ s.powerset, energy p c (insert i t) = v p * energy p (yes i c) t := by
      intro t ht
      simp only [energy, yes, card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hi),
        pow_succ]
      ring
    rw [sum_powerset_insert hi, sum_congr rfl hw, ← mul_sum, ← ih, ← ih, avg_insert hi,
      ← avg_mul, ← avg_mul, ← avg_add, ← avg_mul, ← avg_add]
    refine avg_congr (fun x hx => ?_) _
    change (1-p) * series (insert i s) p c x ^ 2 +
      p * series (insert i s) p c (insert i x) ^ 2 = _
    rw [show series (insert i s) p c x = _ from series_insert hi p c hx false,
      show series (insert i s) p c (insert i x) = _ from series_insert hi p c hx true]
    simp only [Bool.false_eq_true, ↓reduceIte, v]
    ring

theorem series_dist (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f c : Finset α → ℝ) :
    avg s p (fun x => (f x - series s p c x)^2) =
      ∑ t ∈ s.powerset, energy p (fun u => coeff s p f u - c u) t := by
  have h : ∀ a b : ℝ, (a-b)^2 = a^2 - 2*(a*b) + b^2 := by intros; ring
  simp only [h, avg_add, avg_sub]
  rw [avg_mul, pairing s hp, series_sq, ← parseval s hp, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by unfold energy; ring

def bit (f : Finset α → ℝ) := ∀ x, f x = 0 ∨ f x = 1

theorem small_slice (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : Finset α → ℝ) (hf : bit f) (c : Finset α → ℝ)
    (hc : ∀ t ⊆ s, c t = 0 ∨ c t = coeff s p f t) {r : ℝ} (hr : 0 < r) :
    r ^ 3 * ∑ t ∈ s.powerset, energy p c t ≤
      r ^ 4 * avg s p f + moment s p c := by
  have he : ∑ t ∈ s.powerset, energy p c t = avg s p (fun x => f x * series s p c x) := by
    rw [pairing s hp]
    refine sum_congr rfl fun t ht => ?_
    unfold energy
    rcases hc t (mem_powerset.mp ht) with h | h <;> rw [h] <;> ring
  rw [he]
  apply le_trans _ (add_le_add le_rfl (hypercontractive s hp c))
  rw [← avg_mul, ← avg_mul, ← avg_add]
  refine avg_mono ⟨hp.1.le,hp.2.le⟩ fun x _ => ?_
  rcases hf x with h | h
  · simp only [h,zero_mul,mul_zero,zero_add]
    positivity
  · rw [h, one_mul, mul_one]
    by_cases ht : series s p c x ≤ r
    · nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ r ^ 3 by positivity),
        show 0 ≤ series s p c x ^ 4 by positivity]
    · have hu := pow_le_pow_left₀ hr.le (le_of_not_ge ht) 3
      nlinarith only [mul_le_mul_of_nonneg_right hu (hr.le.trans (le_of_not_ge ht)),
        show 0 ≤ r ^ 4 by positivity]

theorem delta_bit {f : Finset α → ℝ} (hf : Monotone f) (hb : bit f) (i : α) :
    bit (dif i f) := by
  intro x
  have h : f x ≤ f (insert i x) := hf (subset_insert _ _)
  unfold dif yes
  rcases hb x with h₀ | h₀ <;> rcases hb (insert i x) with h₁ | h₁ <;>
    rw [h₀, h₁] at h ⊢ <;> norm_num at *

def truncated (s : Finset α) (p : ℝ) (f : Finset α → ℝ) (d : ℕ) (t : Finset α) :=
  if t.card ≤ d then coeff s p f t else 0

def load (s : Finset α) (p : ℝ) (c : Finset α → ℝ) (t : Finset α) :=
  ∑ u ∈ s.powerset, v p ^ (u \ t).card * c u ^ 2

def localLoad (s : Finset α) (p : ℝ) (c : Finset α → ℝ) (t : Finset α) (i : α) :=
  ∑ u ∈ s.powerset, if i ∈ u then v p ^ (u \ t).card * c u ^ 2 else 0

theorem load_bound (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (f : Finset α → ℝ)
    {a : ℝ} (ha : ∀ x, |f x| ≤ a) (t : Finset α) (ht : t ⊆ s) :
    load s p (coeff s p f) t ≤ 5 ^ t.card * a^2 := by
  induction t using Finset.induction_on generalizing s a f with
  | empty =>
    simp only [load, sdiff_empty, card_empty, pow_zero, one_mul]
    change (∑ u ∈ s.powerset, energy p (coeff s p f) u) ≤ _
    rw [parseval s hp]
    apply le_trans (avg_mono (g := fun _ => a^2) ⟨hp.1.le,hp.2.le⟩ (fun x _ => ?_))
    · rw [avg_const]
    · exact sq_le_sq.mpr ((ha x).trans (le_abs_self _))
  | @insert i t hi ih =>
    obtain ⟨his,hts⟩ := insert_subset_iff.mp ht
    let z := s.erase i
    have hz : i ∉ z := notMem_erase _ _
    have htz : t ⊆ z := subset_erase.mpr ⟨hts, hi⟩
    have h₁ : ∀ x, |mix p i f x| ≤ a := by
      intro x
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos hp.1, abs_of_pos (sub_pos.mpr hp.2)]
      unfold yes
      nlinarith only [mul_le_mul_of_nonneg_left (ha (insert i x)) hp.1.le,
        mul_le_mul_of_nonneg_left (ha x) (sub_pos.mpr hp.2).le]
    have h₂ : ∀ x, |dif i f x| ≤ 2*a := fun x =>
      (abs_sub _ _).trans ((add_le_add (ha (insert i x)) (ha x)).trans (two_mul a).ge)
    have he : load s p (coeff s p f) (insert i t) =
        load z p (coeff z p (mix p i f)) t + load z p (coeff z p (dif i f)) t := by
      have es : s = insert i z := (insert_erase his).symm
      unfold load
      conv_lhs => rw [es, sum_powerset_insert hz]
      congr 1
      · refine sum_congr rfl fun u hu => ?_
        have h := mem_powerset.mp hu
        have he : u \ insert i t = u \ t := by
          ext j
          by_cases hji : j = i
          · simp [hji,notMem_mono h hz]
          · simp [hji]
        rw [he, coeff_out hz p f h]
      · refine sum_congr rfl fun u hu => ?_
        have h := mem_powerset.mp hu
        have he : insert i u \ insert i t = u \ t := by
          ext j
          by_cases hji : j = i
          · simp [hji,notMem_mono h hz]
          · simp [hji]
        rw [he, coeff_in hz hp f h]
    rw [he, card_insert_of_notMem hi, pow_succ]
    apply le_trans (add_le_add (ih z _ h₁ htz) (ih z _ h₂ htz))
    exact le_of_eq (by ring)


theorem small_moment (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (c : Finset α → ℝ) (d : ℕ) {b : ℝ}
    (hc : ∀ t ⊆ s, c t ≠ 0 → t.card ≤ d ∧ load s p c t ≤ b) :
    moment s p c ≤ ((8:ℝ)^d * 8^d * b) * ∑ t ∈ s.powerset, energy p c t := by
  rw [moment, mul_sum]
  refine sum_le_sum fun t ht => ?_
  by_cases hct : c t = 0
  · simp [energy,hct]
  obtain ⟨htd,hload⟩ := hc t (mem_powerset.mp ht) hct
  have hv := vp hp
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hload
    (show 0 ≤ (8:ℝ)^d*8^d by positivity)) (show 0 ≤ energy p c t by unfold energy; positivity))
  rw [load, mul_sum, sum_mul]
  refine sum_le_sum fun u hu => ?_
  by_cases hcu : c u = 0
  · simp [hcu]
  have hud := (hc u (mem_powerset.mp hu) hcu).1
  have hcard : (t ∪ u).card = t.card + (u \ t).card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_self_right : Disjoint t (u \ t))]
    simp
  rw [pairW, hcard, pow_add, energy]
  have h8 : (8:ℝ)^t.card * 8^u.card ≤ 8^d * 8^d :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) htd) (pow_le_pow_right₀ (by norm_num) hud)
      (by positivity) (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h8 (by positivity)) (by positivity)) (by apply le_of_eq; ring)

theorem mass_zero (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : Finset α) (c : Finset α → ℝ)
    (d : ℕ) (r b : ℝ) (hr : 0 < r) (hb : 8^d * 8^d * b ≤ r^3/2)
    (f : Finset α → ℝ) (hf : bit f) (hc : ∀ t ⊆ s, c t = 0 ∨ c t = coeff s p f t)
    (hl : ∀ t ⊆ s, c t ≠ 0 → t.card ≤ d ∧ load s p c t ≤ b) :
    ∑ t ∈ s.powerset, energy p c t ≤ 2*r * avg s p f := by
  have hv := vp hp
  have he : 0 ≤ ∑ t ∈ s.powerset, energy p c t :=
    sum_nonneg fun _ _ => by unfold energy; positivity
  have h := (small_slice s hp f hf c hc hr).trans
    (add_le_add le_rfl ((small_moment s hp c d hl).trans (mul_le_mul_of_nonneg_right hb he)))
  apply le_of_mul_le_mul_left _ (show 0 < r ^ 3 by positivity)
  linarith only [h]


def thin (s : Finset α) (p : ℝ) (c : Finset α → ℝ) (b : ℝ) (i : α) (t : Finset α) :=
  if localLoad s p c t i < b then c t else 0

theorem sparse_direction (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hi : i ∈ s)
    (f : Finset α → ℝ) (hf : Monotone f) (hb : bit f)
    (d : ℕ) (r b : ℝ) (hr : 0 < r) (hbr : 8^d * 8^d * b ≤ r^3/2) :
    (∑ t ∈ s.powerset, if i ∈ t then energy p (thin s p (truncated s p f d) b i) t else 0) ≤
      2*r * (v p * avg (s.erase i) p (dif i f)) := by
  let c := truncated s p f d
  let a := thin s p c b i
  let z := s.erase i
  have hz : i ∉ z := notMem_erase _ _
  have hzi : insert i z = s := insert_erase hi
  have hz0 : ∀ u ∈ z.powerset, i ∉ u := fun u hu => notMem_mono (mem_powerset.mp hu) hz
  have he : ∀ t ⊆ z, yes i a t ≠ 0 →
      (insert i t).card ≤ d ∧ localLoad s p c (insert i t) i < b ∧
      yes i a t = coeff z p (dif i f) t := by
    intro t ht hn
    have h₁ : localLoad s p c (insert i t) i < b := by
      by_contra h
      exact hn (if_neg h)
    have h₂ : (insert i t).card ≤ d := by
      by_contra h
      exact hn ((if_pos h₁).trans (if_neg h))
    refine ⟨h₂,h₁,?_⟩
    have hh := coeff_in hz hp f ht
    rw [hzi] at hh
    rw [yes, show a = thin s p c b i from rfl, thin, if_pos h₁]
    exact (if_pos h₂).trans hh
  have h := mass_zero hp z (yes i a) d r b hr hbr (dif i f) (delta_bit hf hb i)
    (fun t ht => or_iff_not_imp_left.mpr fun hn => (he t ht hn).2.2)
  have hl : ∀ t ⊆ z, yes i a t ≠ 0 → t.card ≤ d ∧ load z p (yes i a) t ≤ b := by
    intro t ht hn
    obtain ⟨hd,hw,_⟩ := he t ht hn
    rw [card_insert_of_notMem (notMem_mono ht hz)] at hd
    refine ⟨by omega, le_trans ?_ hw.le⟩
    unfold localLoad
    conv_rhs => lhs; rw [← hzi]
    rw [sum_powerset_insert hz]
    have hzero : ∀ u ∈ z.powerset,
        (if i ∈ u then v p ^ (u \ insert i t).card * c u ^ 2 else 0) = 0 :=
      fun u hu => if_neg (hz0 u hu)
    rw [sum_eq_zero hzero, zero_add]
    refine sum_le_sum fun u hu => ?_
    have hsd : insert i u \ insert i t = u \ t := by
      ext j
      by_cases hj : j = i
      · simp [hj,hz0 u hu]
      · simp [hj]
    rw [if_pos (mem_insert_self _ _), hsd]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (vp hp).le _)
    unfold yes a thin
    split
    · exact le_rfl
    · simpa using sq_nonneg (c (insert i u))
  have hbound := mul_le_mul_of_nonneg_left (h hl) (vp hp).le
  change (∑ t ∈ s.powerset, if i ∈ t then energy p a t else 0) ≤ _
  conv_lhs => rw [← hzi, sum_powerset_insert hz]
  have hzero : ∀ u ∈ z.powerset, (if i ∈ u then energy p a u else 0) = 0 :=
    fun u hu => if_neg (hz0 u hu)
  rw [sum_eq_zero hzero, zero_add, mul_left_comm (2*r)]
  apply le_trans _ hbound
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [if_pos (mem_insert_self _ _), energy, card_insert_of_notMem (hz0 u hu), pow_succ,
    energy, yes]
  exact le_of_eq (by ring)


def keep (s : Finset α) (p : ℝ) (c : Finset α → ℝ) (b : ℝ) (t : Finset α) :=
  if ∀ i ∈ t, b ≤ localLoad s p c t i then c t else 0

theorem sparse_error (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : Finset α)
    (f : Finset α → ℝ) (hf : Monotone f) (hb : bit f)
    (d : ℕ) (r b : ℝ) (hr : 0 < r) (hbr : 8^d * 8^d * b ≤ r^3/2) :
    let c := truncated s p f d
    avg s p (fun x => (f x - series s p (keep s p c b) x)^2) ≤
      (1 / ((d:ℝ)+1) + 2*r) * boundary s p f := by
  intro c
  have hv := vp hp
  have htail := tail_bound s hp hf hb d
  rw [show (1-p) * (p * infl s p f) = v p * infl s p f by unfold v; ring,
    ← boundary_eq s p hf hb] at htail
  have h₁ : (∑ t ∈ s.powerset with d < t.card, energy p (coeff s p f) t) ≤
      1 / ((d:ℝ)+1) * boundary s p f := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact htail
  let W := fun (i : α) (t : Finset α) => if i ∈ t then energy p (thin s p c b i) t else 0
  have h₂ : (∑ t ∈ s.powerset, ∑ i ∈ s, W i t) ≤ 2*r * boundary s p f := by
    rw [sum_comm, boundary_eq s p hf hb, infl, mul_sum, mul_sum]
    exact sum_le_sum fun i hi => sparse_direction hp hi f hf hb d r b hr hbr
  rw [series_dist s hp, add_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hn : ∀ i ∈ s, 0 ≤ W i t := by
    intro i _
    unfold W energy
    split <;> positivity
  by_cases hd : d < t.card
  · have hz : c t = 0 := if_neg (not_le.mpr hd)
    rw [if_pos hd]
    have hk : keep s p c b t = 0 := by simp [keep,hz]
    simp only [energy,hk,sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg hn)
  rw [if_neg hd, zero_add]
  have hc : c t = coeff s p f t := if_pos (le_of_not_gt hd)
  by_cases hy : ∀ i ∈ t, b ≤ localLoad s p c t i
  · simp only [energy, keep, if_pos hy,hc,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero]
    exact sum_nonneg hn
  have hk : keep s p c b t = 0 := if_neg hy
  push Not at hy
  obtain ⟨i,hi,hlt⟩ := hy
  apply le_trans _ (single_le_sum hn (mem_powerset.mp ht hi))
  simp only [energy,hk,sub_zero,W,if_pos hi,thin,if_pos hlt,hc,le_refl]


/- Count the surviving supports by exposing one previously uncovered
   coordinate at a time. The bound also works with a prescribed root. -/

theorem union_cost (w : ℝ) (a t u : Finset α) :
    w ^ (t \ a).card * w ^ (u \ t).card =
      w ^ (u \ a).card * w ^ (t \ (a ∪ u)).card * w ^ ((u ∩ a) \ t).card := by
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  have h₁ : (u \ a).card + (t \ (a ∪ u)).card = ((u ∪ t) \ a).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext
      simp
      tauto
    · rw [disjoint_left]
      simp only [mem_sdiff,mem_union]
      tauto
  have h₂ : (t \ a).card + (u \ t).card =
      ((u ∪ t) \ a).card + ((u ∩ a) \ t).card := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1
      ext
      simp
      tauto
    · rw [disjoint_left]
      simp only [mem_sdiff,mem_inter,mem_union]
      tauto
    · rw [disjoint_left]
      simp only [mem_sdiff]
      tauto
  omega

theorem count_active (hv : 0 < p) (hv1 : p ≤ 1) (s : Finset α)
    (w : Finset α → ℝ) (hw₀ : ∀ u, 0 ≤ w u) (d : ℕ) (hw₁ : ∀ u : Finset α, d < u.card → w u = 0)
    (b : ℝ) (hb0 : 0 < b) (m : ℕ) (M : ℝ) (hM : 0 < M) (F : Finset (Finset α))
    (hF : ∀ t ∈ F, ∀ i ∈ t, b ≤ ∑ u ∈ s.powerset, if i ∈ u then p^(u \ t).card * w u else 0)
    (hl : ∀ a ⊆ s, a.card ≤ m → (∑ u ∈ s.powerset, p^(u \ a).card * w u) ≤ M) :
    ∀ k : ℕ, ∀ a ⊆ s, a.card + k*d ≤ m →
      (∑ t ∈ F with (t \ a).card ≤ k, p ^ (t \ a).card) ≤
        2^m * (1 + M / b)^k := by
  have hbase (a : Finset α) (ha : a.card ≤ m) (G : Finset (Finset α))
      (hg : ∀ t ∈ G, t ⊆ a) : (∑ t ∈ G, p ^ (t \ a).card) ≤ (2:ℝ)^m := by
    apply le_trans (sum_le_sum (g := fun _ => (1:ℝ))
      (fun t _ => pow_le_one₀ hv.le hv1))
    simp only [sum_const,nsmul_eq_mul,mul_one]
    have h := card_le_card (show G ⊆ a.powerset from fun t ht => mem_powerset.mpr (hg t ht))
    rw [card_powerset] at h
    exact_mod_cast (h.trans (Nat.pow_le_pow_right (by decide) ha))
  intro k
  induction k with
  | zero =>
    intro a _ hm
    rw [pow_zero,mul_one]
    exact hbase a (by omega) _ (fun t ht => sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp ht).2)))
  | succ k ih =>
    intro a ha hm
    let G := F.filter fun t => (t \ a).card ≤ k+1
    let V := G.filter fun t => ¬ t ⊆ a
    let W := fun (u : Finset α) => p ^ (u \ a).card * w u
    let R := (2:ℝ)^m * (1+M/b)^k
    have hm' : a.card ≤ m := by omega
    have hle : b * (∑ t ∈ V, p ^ (t \ a).card) ≤ (∑ u ∈ s.powerset, W u) * R := by
      let J := fun (u : Finset α) => F.filter fun t => (t \ (a ∪ u)).card ≤ k
      let D := fun (t u : Finset α) => if t ∈ J u then W u * p ^ (t \ (a ∪ u)).card else 0
      rw [mul_sum]
      apply le_trans (b := ∑ t ∈ V, ∑ u ∈ s.powerset, D t u)
      · refine sum_le_sum fun t ht => ?_
        obtain ⟨htg,hta⟩ := mem_filter.mp ht
        obtain ⟨htf,htk⟩ := mem_filter.mp htg
        obtain ⟨i,hit,hia⟩ := not_subset.mp hta
        apply le_trans (mul_le_mul_of_nonneg_right (hF t htf i hit) (pow_nonneg hv.le _))
        rw [sum_mul]
        refine sum_le_sum fun u _ => ?_
        by_cases hiu : i ∈ u
        · have hs : t \ (a ∪ u) ⊂ t \ a := by
            refine ⟨fun j hj => ?_, fun h => ?_⟩
            · simp only [mem_sdiff,mem_union] at hj ⊢
              tauto
            · exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hit,hia⟩))).2 (mem_union_right _ hiu)
          have hlt := card_lt_card hs
          have htJ : t ∈ J u := mem_filter.mpr ⟨htf,by omega⟩
          unfold D W
          rw [if_pos hiu, if_pos htJ]
          have hh := mul_le_of_le_one_right
            (show 0 ≤ p ^ (u \ a).card * p ^ (t \ (a ∪ u)).card by positivity)
            (pow_le_one₀ hv.le hv1 (n := ((u ∩ a) \ t).card))
          rw [← union_cost] at hh
          linarith only [mul_le_mul_of_nonneg_right hh (hw₀ u)]
        · rw [if_neg hiu,zero_mul]
          unfold D W
          have := hw₀ u
          split <;> positivity
      · rw [sum_comm,sum_mul]
        refine sum_le_sum fun u hu => ?_
        by_cases hu0 : w u = 0
        · simp [D,W,hu0]
        have hud : u.card ≤ d := by
          by_contra hn
          exact hu0 (hw₁ u (not_le.mp hn))
        have hau := union_subset ha (mem_powerset.mp hu)
        have hm2 : (a ∪ u).card + k*d ≤ m := by
          rw [Nat.succ_mul] at hm
          have := card_union_le a u
          omega
        have hw : 0 ≤ W u := mul_nonneg (pow_nonneg hv.le _) (hw₀ _)
        apply le_trans _ (mul_le_mul_of_nonneg_left (ih (a ∪ u) hau hm2) hw)
        unfold D
        rw [← sum_filter,mul_sum]
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun t ht => (mem_filter.mp ht).2
        · exact fun t _ _ => mul_nonneg hw (pow_nonneg hv.le _)
    have hbound : (∑ t ∈ V, p ^ (t \ a).card) ≤ M / b * R := by
      apply le_of_mul_le_mul_left _ hb0
      apply hle.trans
      rw [← mul_assoc b,mul_div_cancel₀ _ hb0.ne']
      exact mul_le_mul_of_nonneg_right (hl a ha hm') (by unfold R; positivity)
    have hR : 2^m ≤ R := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    change (∑ t ∈ G, p ^ (t \ a).card) ≤ _
    rw [← sum_filter_add_sum_filter_not G (fun t => t ⊆ a)]
    apply le_trans (add_le_add ((hbase a hm' _ (fun t ht => (mem_filter.mp ht).2)).trans hR) hbound)
    unfold R
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem support_cost (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : Finset α)
    (f : Finset α → ℝ) (hb : bit f) (d : ℕ) (b : ℝ) (hb0 : 0 < b) (m : ℕ) :
    let c := truncated s p f d
    let F := s.powerset.filter fun t => keep s p c b t ≠ 0
    ∀ k : ℕ, ∀ a ⊆ s, a.card + k*d ≤ m →
      (∑ t ∈ F with (t \ a).card ≤ k, v p ^ (t \ a).card) ≤
        2^m * (1 + 5^m / b)^k := by
  intro c F
  have hv := vp hp
  have hv1 : v p ≤ 1 := by unfold v; nlinarith [hp.1, hp.2]
  have hF (t) (ht : t ∈ F) : ∀ i ∈ t, b ≤ localLoad s p c t i := by
    by_contra hn
    exact (mem_filter.mp ht).2 (if_neg hn)
  have hl (a) (ha : a ⊆ s) (hm : a.card ≤ m) : load s p c a ≤ 5^m := by
    have h := load_bound s hp f (a := 1) (fun x => by rcases hb x with e|e <;> simp [e]) a ha
    rw [one_pow,mul_one] at h
    apply le_trans _ (le_trans h (pow_le_pow_right₀ (by norm_num) hm))
    refine sum_le_sum fun u _ => ?_
    unfold c truncated
    split
    · exact le_rfl
    · simpa using mul_nonneg (pow_nonneg hv.le (u \ a).card) (sq_nonneg (coeff s p f u))
  apply count_active hv hv1 s (fun t => c t ^ 2) (fun _ => sq_nonneg _) d _ b hb0 m
    (5^m) (by positivity) F hF hl
  intro u hu
  simp [c,truncated,not_le.mpr hu]


/- A coordinate projection for the biased cube. The mean on a decreasing
   two-point fibre is used at both endpoints. -/

def lo (p a b : ℝ) := min a ((1-p)*a+p*b)
def hiV (p a b : ℝ) := max b ((1-p)*a+p*b)

theorem pool_loss (hp : p ∈ Set.Ioo (0 : ℝ) 1) {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    (1-p) * (a-lo p x y)^2 + p * (b-hiV p x y)^2 ≤
      (1-p)*(a-x)^2 + p*(b-y)^2 := by
  unfold lo hiV
  by_cases h : x ≤ y
  · rw [min_eq_left (by nlinarith [hp.1]), max_eq_left (by nlinarith [hp.2])]
  · have h' := (not_le.mp h).le
    rw [min_eq_right (by nlinarith [hp.1]),max_eq_right (by nlinarith [hp.2])]
    have hv := vp hp
    unfold v at hv
    have ht := mul_nonneg hv.le (mul_nonneg (sub_nonneg.mpr h')
      (show 0 ≤ x-y+2*(b-a) by linarith))
    linarith only [ht]

def pool (p : ℝ) (i : α) (g : Finset α → ℝ) (x : Finset α) :=
  if i ∈ x then hiV p (g (x.erase i)) (g (insert i x))
  else lo p (g (x.erase i)) (g (insert i x))

theorem pool_error (hp : p ∈ Set.Ioo (0 : ℝ) 1) (his : i ∈ s)
    {f : Finset α → ℝ} (hf : Monotone f) (g : Finset α → ℝ) :
    avg s p (fun x => (f x - pool p i g x)^2) ≤ avg s p (fun x => (f x - g x)^2) := by
  rw [← insert_erase his, avg_insert (notMem_erase _ _), avg_insert (notMem_erase _ _),
    ← avg_mul, ← avg_mul, ← avg_add, ← avg_mul, ← avg_mul, ← avg_add]
  refine avg_mono ⟨hp.1.le,hp.2.le⟩ fun x hx => ?_
  have hi := notMem_mono hx (notMem_erase i s)
  simpa only [yes,pool,if_neg hi,erase_eq_of_notMem hi,mem_insert_self,↓reduceIte,
    erase_insert hi,insert_idem] using pool_loss hp (hf (subset_insert i x)) (g x) (g (insert i x))

def ordered (a : Finset α) (g : Finset α → ℝ) :=
  ∀ x y : Finset α, x ⊆ y → y \ x ⊆ a → g x ≤ g y

theorem pool_ordered (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (g : Finset α → ℝ) (a : Finset α) (i : α) (ho : ordered a g) :
    ordered (insert i a) (pool p i g) := by
  intro x y hxy hd
  have he : g (x.erase i) ≤ g (y.erase i) := by
    apply ho _ _ (erase_subset_erase i hxy)
    intro j hj
    simp only [mem_sdiff,mem_erase] at hj
    exact (mem_insert.mp (hd (mem_sdiff.mpr ⟨hj.1.2,fun h => hj.2 ⟨hj.1.1,h⟩⟩))).resolve_left hj.1.1
  have hu : g (insert i x) ≤ g (insert i y) := by
    apply ho _ _ (insert_subset_insert i hxy)
    intro j hj
    simp only [mem_sdiff,mem_insert,not_or] at hj
    exact (mem_insert.mp (hd (mem_sdiff.mpr ⟨hj.1.resolve_left hj.2.1,hj.2.2⟩))).resolve_left hj.2.1
  have hm := add_le_add (mul_le_mul_of_nonneg_left he (sub_pos.mpr hp.2).le)
    (mul_le_mul_of_nonneg_left hu hp.1.le)
  unfold pool hiV lo
  split_ifs with h₁ h₂ h₃
  · exact max_le_max hu hm
  · exact False.elim (h₂ (hxy h₁))
  · exact le_trans (min_le_right _ _) (hm.trans (le_max_right _ _))
  · exact min_le_min he hm

def dom (g B : Finset α → ℝ) := ∀ x y : Finset α, x ⊆ y → g y - g x ≤ B y - B x

theorem pool_dom (hp : p ∈ Set.Ioo (0 : ℝ) 1) (i : α)
    {g B C : Finset α → ℝ} (h : dom g B)
    (hC : ∀ x y : Finset α, x ⊆ y → i ∉ x → i ∉ y →
      B y - B x ≤ C y - C x ∧ B (insert i y) - B (insert i x) ≤ C (insert i y) - C (insert i x) ∧
      (1-p)*(B y-B x)+p*(B (insert i y)-B (insert i x)) ≤ C y-C x ∧
      (1-p)*(B y-B x)+p*(B (insert i y)-B (insert i x)) ≤ C (insert i y)-C (insert i x))
    (hstep : ∀ x : Finset α, i ∉ x → 0 ≤ C (insert i x)-C x ∧
      B (insert i x)-B x ≤ C (insert i x)-C x) :
    dom (pool p i g) C := by
  have hpair : ∀ x y : Finset α, x ⊆ y → i ∉ x → i ∉ y →
      pool p i g y - pool p i g x ≤ C y-C x ∧
      pool p i g (insert i y) - pool p i g (insert i x) ≤ C (insert i y)-C (insert i x) := by
    intro x y hxy hx hy
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hC x y hxy hx hy
    have he := h x y hxy
    have hf := h _ _ (insert_subset_insert (a := i) hxy)
    have hm := add_le_add (mul_le_mul_of_nonneg_left he (sub_pos.mpr hp.2).le)
      (mul_le_mul_of_nonneg_left hf hp.1.le)
    simp only [pool,if_neg hx,if_neg hy,erase_eq_of_notMem hx,erase_eq_of_notMem hy,
      mem_insert_self,↓reduceIte,erase_insert hx,erase_insert hy,insert_idem,lo,hiV]
    constructor
    · rw [sub_le_iff_le_add, add_min]
      exact le_min (le_trans (min_le_left _ _) (by linarith only [he,h₁]))
        (le_trans (min_le_right _ _) (by linarith only [hm,h₃]))
    · rw [sub_le_iff_le_add, add_max]
      exact max_le_max (by linarith only [hf,h₂]) (by linarith only [hm,h₄])
  intro x y hxy
  by_cases hx : i ∈ x
  · simpa only [insert_erase hx, insert_erase (hxy hx)] using
      (hpair _ _ (erase_subset_erase i hxy) (notMem_erase i x) (notMem_erase i y)).2
  by_cases hy : i ∈ y
  · have hz := (hpair _ _ (subset_erase.mpr ⟨hxy,hx⟩) hx (notMem_erase i y)).2
    rw [insert_erase hy] at hz
    suffices hh : pool p i g (insert i x) - pool p i g x ≤ C (insert i x) - C x by
      linarith only [hh,hz]
    simp only [pool,if_neg hx,erase_eq_of_notMem hx,mem_insert_self,↓reduceIte,
      erase_insert hx,insert_idem,lo,hiV]
    have hh := (h x _ (subset_insert i x)).trans (hstep x hx).2
    have hn := (hstep x hx).1
    rw [sub_le_iff_le_add,add_min]
    have h₁ := mul_le_mul_of_nonneg_left hh hp.1.le
    have h₂ := mul_le_mul_of_nonneg_left hh (sub_pos.mpr hp.2).le
    exact max_le (le_min (by linarith only [hh]) (by nlinarith only [h₂, mul_nonneg hp.1.le hn]))
      (le_min (by nlinarith only [h₁,mul_nonneg (sub_pos.mpr hp.2).le hn]) (by linarith only [hn]))
  exact (hpair x y hxy hx hy).1


def atom (t x : Finset α) : ℝ := if t ⊆ x then 1 else 0

def cap (p : ℝ) (a t x : Finset α) :=
  ∏ j ∈ t, ((if j ∈ x then 1 else 0) + (if j ∈ a then 2*p else p))

theorem atom_prod (t x : Finset α) :
    (∏ j ∈ t, (if j ∈ x then (1:ℝ) else 0)) = atom t x := by
  unfold atom
  split
  next h => exact prod_eq_one fun j hj => if_pos (h hj)
  next h =>
    obtain ⟨j,hj,hx⟩ := not_subset.mp h
    exact prod_eq_zero hj (if_neg hx)

theorem chi_exp (p : ℝ) (t x : Finset α) :
    chi p t x = ∑ u ∈ t.powerset, atom u x * (-p)^(t \ u).card := by
  unfold chi
  simp only [sub_eq_add_neg]
  rw [prod_add (fun j => if j ∈ x then (1:ℝ) else 0) (fun _ => -p)]
  simp only [atom_prod,prod_const]

theorem cap_exp (p : ℝ) (a t x : Finset α) :
    cap p a t x = ∑ u ∈ t.powerset, atom u x * ∏ j ∈ t \ u, (if j ∈ a then 2*p else p) := by
  unfold cap
  rw [prod_add (fun j => if j ∈ x then (1:ℝ) else 0) (fun j => if j ∈ a then 2*p else p)]
  simp only [atom_prod]

def envelope (s : Finset α) (p : ℝ) (c : Finset α → ℝ) (a x : Finset α) :=
  ∑ t ∈ s.powerset, |c t| * cap p a t x

theorem dom_series (s : Finset α) (hp : 0 < p) (c : Finset α → ℝ) :
    dom (series s p c) (envelope s p c ∅) := by
  intro x y hxy
  unfold series envelope
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  simp only [chi_exp,cap_exp,notMem_empty,↓reduceIte,prod_const,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun u _ => ?_
  have he : c t * (-p)^(t \ u).card ≤ |c t| * p^(t \ u).card := by
    simpa [abs_mul,abs_pow,abs_of_pos hp] using le_abs_self (c t * (-p)^(t \ u).card)
  by_cases hx : u ⊆ x
  · simp [atom,hx,hx.trans hxy]
  by_cases hy : u ⊆ y
  · simpa [atom,hx,hy] using he
  · simp [atom,hx,hy]

theorem cap_step (p : ℝ) {a : Finset α} (hi : i ∉ a) (t x : Finset α) (hx : i ∉ x) :
    let r := if i ∈ t then cap p a (t.erase i) x else 0
    cap p (insert i a) t x = cap p a t x + p*r := by
  intro r
  by_cases h : i ∈ t
  · have he : ∀ b : Finset α, cap p b t x =
        (if i ∈ b then 2*p else p) * cap p b (t.erase i) x := by
      intro b
      unfold cap
      rw [← mul_prod_erase _ _ h, if_neg hx,zero_add]
    have eq : cap p (insert i a) (t.erase i) x = cap p a (t.erase i) x := by
      refine prod_congr rfl fun j hj => ?_
      simp [ne_of_mem_erase hj]
    simp only [he,mem_insert_self,↓reduceIte,hi,eq,r,h]
    ring
  · have eq : cap p (insert i a) t x = cap p a t x := by
      refine prod_congr rfl fun j hj => ?_
      simp [ne_of_mem_of_not_mem hj h]
    simp [eq,r,h]

theorem cap_jump (p : ℝ) (a t x : Finset α) (hx : i ∉ x) :
    cap p a t (insert i x) - cap p a t x =
      if i ∈ t then cap p a (t.erase i) x else 0 := by
  by_cases h : i ∈ t
  · have eq : cap p a (t.erase i) (insert i x) = cap p a (t.erase i) x := by
      refine prod_congr rfl fun j hj => ?_
      simp [ne_of_mem_erase hj]
    rw [if_pos h]
    unfold cap at *
    rw [← mul_prod_erase t _ h, ← mul_prod_erase t (fun j => (if j ∈ x then (1:ℝ) else 0)
      + if j ∈ a then 2*p else p) h,eq,if_pos (mem_insert_self _ _),if_neg hx]
    ring
  · have eq : cap p a t (insert i x) = cap p a t x := by
      refine prod_congr rfl fun j hj => ?_
      simp [ne_of_mem_of_not_mem hj h]
    simp [eq,h]

theorem env_step (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (c : Finset α → ℝ)
    {a : Finset α} (hi : i ∉ a) {g : Finset α → ℝ} (hd : dom g (envelope s p c a)) :
    dom (pool p i g) (envelope s p c (insert i a)) := by
  let B := envelope s p c a
  let C := envelope s p c (insert i a)
  let D := fun x => ∑ t ∈ s.powerset, |c t| * (if i ∈ t then cap p a (t.erase i) x else 0)
  have hd₀ : ∀ x, 0 ≤ D x := by
    intro x
    refine sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) ?_
    split
    · refine prod_nonneg fun j _ => ?_
      have := hp.1
      split_ifs <;> positivity
    · exact le_rfl
  have hd₁ : Monotone D := by
    intro x y hxy
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split
    · apply prod_le_prod
      · intro j _
        have := hp.1
        split_ifs <;> positivity
      · intro j _
        apply add_le_add_left
        by_cases h : j ∈ x
        · simp [h,hxy h]
        · simp only [if_neg h]
          split <;> norm_num
    · exact le_rfl
  have hB (x : Finset α) (hx : i ∉ x) : B (insert i x) = B x + D x := by
    rw [← sub_eq_iff_eq_add']
    unfold B envelope D
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sub,cap_jump p a t x hx]
  have hC (x : Finset α) (hx : i ∉ x) : C x = B x + p*D x := by
    unfold C B envelope D
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [cap_step p hi t x hx]
    ring
  have hI (x : Finset α) (hx : i ∉ x) : C (insert i x) = C x + D x := by
    rw [← sub_eq_iff_eq_add']
    unfold C envelope D
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sub,cap_jump p (insert i a) t x hx]
    split
    · congr 1
      exact prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
    · rfl
  apply pool_dom (B := B) (C := C) hp i hd
  · intro x y hxy hx hy
    rw [hI x hx,hI y hy,hC x hx,hC y hy,hB x hx,hB y hy]
    have h₃ := hd₁ hxy
    have h₄ := mul_le_mul_of_nonneg_left h₃ hp.1.le
    repeat' apply And.intro
    all_goals linarith only [h₃,h₄]
  · intro x hx
    rw [hI x hx,hB x hx]
    constructor <;> linarith only [hd₀ x]


theorem monotonize (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (c : Finset α → ℝ) (f : Finset α → ℝ) (hf : Monotone f) (a : Finset α) (ha : a ⊆ s) :
    ∃ g, ordered a g ∧ dom g (envelope s p c a) ∧
      avg s p (fun x => (f x - g x)^2) ≤ avg s p (fun x => (f x - series s p c x)^2) := by
  induction a using Finset.induction_on with
  | empty =>
    refine ⟨_, ?_, dom_series s hp.1 c, le_rfl⟩
    intro x y hxy h
    have hh : y ⊆ x := sdiff_eq_empty_iff_subset.mp (subset_empty.mp h)
    rw [Subset.antisymm hxy hh]
  | @insert i a hi ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp ha
    obtain ⟨g,hg,hd,he⟩ := ih h₂
    exact ⟨_,pool_ordered hp g a i hg,env_step s hp c hi hd,(pool_error hp h₁ hf g).trans he⟩

def poly (s : Finset α) (w : Finset α → ℝ) (x : Finset α) :=
  ∑ t ∈ s.powerset, w t * atom t x

def raw (s : Finset α) (p : ℝ) (c : Finset α → ℝ) (u : Finset α) :=
  ∑ t ∈ s.powerset, if u ⊆ t then |c t| * (2*p)^(t \ u).card else 0

theorem raw_sum (s : Finset α) (p : ℝ) (c g : Finset α → ℝ) :
    (∑ u ∈ s.powerset, raw s p c u * g u) =
      ∑ t ∈ s.powerset, |c t| * ∑ u ∈ t.powerset, (2*p)^(t \ u).card * g u := by
  simp only [raw,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hs : s.powerset.filter (fun u => u ⊆ t) = t.powerset := by
    ext u
    simp only [mem_filter, mem_powerset]
    exact ⟨And.right,fun hu => ⟨hu.trans (mem_powerset.mp ht),hu⟩⟩
  simp only [ite_mul,zero_mul,← sum_filter,hs,mul_sum,mul_assoc]

theorem raw_eq (s : Finset α) (p : ℝ) (c : Finset α → ℝ) :
    envelope s p c s = poly s (raw s p c) := by
  funext x
  unfold envelope poly
  rw [raw_sum s p c (fun u => atom u x)]
  refine sum_congr rfl fun t ht => congrArg (|c t| * ·) ?_
  rw [cap_exp]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_congr rfl (g := fun _ => 2*p)
    (fun j hj => if_pos (mem_powerset.mp ht (mem_sdiff.mp hj).1)),prod_const,mul_comm]

def cost (s : Finset α) (p : ℝ) (w : Finset α → ℝ) (a : Finset α) :=
  ∑ t ∈ s.powerset, w t * p^(t \ a).card

theorem raw_term (hp : p ∈ Set.Ioo (0 : ℝ) 1) (t a : Finset α) :
    (∑ u ∈ t.powerset, (2*p)^(t \ u).card * p^(u \ a).card) ≤
      4^t.card * p^(t \ a).card := by
  apply le_trans (sum_le_sum (g := fun _ => (2:ℝ)^t.card * p^(t \ a).card) ?_)
  · simp only [sum_const, card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_assoc,← mul_pow]
    norm_num
  intro u _
  have hs : t \ a ⊆ (t \ u) ∪ (u \ a) := by
    intro j hj
    simp only [mem_sdiff,mem_union] at hj ⊢
    tauto
  have he := (card_le_card hs).trans (card_union_le _ _)
  rw [mul_pow,mul_assoc,← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset))
    (pow_le_pow_of_le_one hp.1.le hp.2.le he) (pow_nonneg hp.1.le _) (by positivity)

def budget (d : ℕ) (b L : ℝ) (k : ℕ) :=
  let m := k + d*d
  (5:ℝ)^d * 4^d * L^d * (2^m * (1+5^m/b)^d)

theorem raw_cost (hp : p ∈ Set.Ioo (0 : ℝ) 1) (s : Finset α)
    (f : Finset α → ℝ) (hb : bit f) (d : ℕ) (b L : ℝ)
    (hb0 : 0 < b) (hL : 1 ≤ L) (hLp : p ≤ L * v p)
    (a : Finset α) (ha : a ⊆ s) (k : ℕ) (hak : a.card ≤ k) :
    let c := keep s p (truncated s p f d) b
    cost s p (raw s p c) a ≤ budget d b L k := by
  intro c
  let F := s.powerset.filter fun t => c t ≠ 0
  have hF (t) (ht : t ∈ F) : t.card ≤ d ∧ c t = coeff s p f t := by
    have h : c t ≠ 0 := (mem_filter.mp ht).2
    unfold c keep truncated at h ⊢
    split at h
    next h' =>
      split at h
      next h'' => exact ⟨h'', (if_pos h').trans (if_pos h'')⟩
      contradiction
    contradiction
  have h₁ : (∑ t ∈ F, v p ^ (t \ a).card) ≤
      (2:ℝ)^(k+d*d) * (1+5^(k+d*d)/b)^d := by
    have h := support_cost hp s f hb d b hb0 (k+d*d) d a ha (by omega)
    have h' : F.filter (fun t => (t \ a).card ≤ d) = F := filter_true_of_mem
      (fun t ht => (card_le_card sdiff_subset).trans (hF t ht).1)
    rw [← h'] 
    exact h
  rw [cost, raw_sum s p c (fun t => p ^ (t \ a).card)]
  have h₂ : ∀ t ∈ s.powerset, t ∉ F →
      |c t| * (∑ u ∈ t.powerset, (2*p)^(t \ u).card * p^(u \ a).card) = 0 := by
    intro t ht hn
    have hz : c t = 0 := by by_contra hc; exact hn (mem_filter.mpr ⟨ht,hc⟩)
    simp [hz]
  rw [← sum_subset (show F ⊆ s.powerset from filter_subset _ _) h₂]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (5:ℝ)^d * 4^d * L^d by positivity))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hd,hc⟩ := hF t ht
  have hv := vp hp
  have hts := (mem_filter.mp ht).1
  have hh := load_bound s hp f (a := 1) (fun x => by rcases hb x with e|e <;> simp [e]) t
    (mem_powerset.mp hts)
  have hh' := (single_le_sum (f := fun u : Finset α => v p ^ (u \ t).card * coeff s p f u ^ 2)
    (fun _ _ => by positivity) hts).trans hh
  simp only [sdiff_self,bot_eq_empty,card_empty,pow_zero,one_mul,one_pow,mul_one] at hh'
  have h₃ : |c t| ≤ 5^d := by
    rw [hc]
    have h5 : (1:ℝ) ≤ 5^d := one_le_pow₀ (by norm_num)
    have h5' : (5:ℝ)^t.card ≤ 5^d := pow_le_pow_right₀ (by norm_num) hd
    rw [abs_le]
    constructor <;> nlinarith
  have h₄ : p^(t \ a).card ≤ L^d * v p^(t \ a).card := by
    apply le_trans (pow_le_pow_left₀ hp.1.le hLp _)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL
      ((card_le_card sdiff_subset).trans hd)) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (raw_term hp t a) (abs_nonneg (c t)))
  rw [← mul_assoc, mul_assoc (_ * _ : ℝ) (L^d)]
  exact mul_le_mul (mul_le_mul h₃ (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
    (by positivity)) h₄ (pow_nonneg hp.1.le _) (by positivity)


/- Conditional estimates on the cube. -/

theorem force_avg (p : ℝ) {a : Finset α} (ha : a ⊆ s) (g : Finset α → ℝ) :
    avg s p (fun x => atom a x * g x) =
      p ^ a.card * avg s p (fun x => g (x ∪ a)) := by
  induction a using Finset.induction_on generalizing s g with
  | empty => simp [atom]
  | @insert i a hi ih =>
    obtain ⟨his,has⟩ := insert_subset_iff.mp ha
    have h := ih (subset_erase.mpr ⟨has,hi⟩) (yes i g)
    rw [← insert_erase his,avg_insert (notMem_erase _ _),avg_insert (notMem_erase _ _)]
    have h₁ : avg (s.erase i) p (fun x => atom (insert i a) x * g x) = 0 := by
      apply Eq.trans _ (avg_const (s.erase i) p 0)
      exact avg_congr (fun x hx => by simp [atom,insert_subset_iff,notMem_mono hx
        (notMem_erase i s)]) p
    have h₂ : yes i (fun x => atom (insert i a) x * g x) = fun x => atom a x * yes i g x := by
      funext x
      have h' : insert i a ⊆ insert i x ↔ a ⊆ x := by
        exact ⟨fun h₃ j hj => (mem_insert.mp (h₃ (mem_insert_of_mem hj))).resolve_left
          (ne_of_mem_of_not_mem hj hi), insert_subset_insert i⟩
      simp only [yes,atom,h']
    rw [h₁,h₂,h,card_insert_of_notMem hi,pow_succ]
    have hu : yes i (fun x => g (x ∪ insert i a)) = fun x => g (x ∪ insert i a) := by
      funext x
      simp [yes,insert_union,union_insert]
    rw [hu]
    simp only [yes,union_insert]
    ring

theorem sdiff_subset_iff {t x a : Finset α} : t \ a ⊆ x ↔ t ⊆ x ∪ a := by
  constructor
  · intro h j hj
    by_cases hja : j ∈ a
    · exact mem_union_right _ hja
    · exact mem_union_left _ (h (mem_sdiff.mpr ⟨hj,hja⟩))
  · intro h j hj
    exact (mem_union.mp (h (mem_sdiff.mp hj).1)).resolve_right (mem_sdiff.mp hj).2

theorem atom_mean (p : ℝ) {t : Finset α} (ht : t ⊆ s) (a : Finset α) :
    avg s p (fun x => atom t (x ∪ a)) = p^(t \ a).card := by
  have h : (fun x => atom t (x ∪ a)) = fun x => atom (t \ a) x * 1 := by
    funext x
    simp only [atom, mul_one, sdiff_subset_iff]
  rw [h, force_avg p (sdiff_subset.trans ht),avg_const,mul_one]

theorem mean_poly (s : Finset α) (p : ℝ) (w : Finset α → ℝ) (a : Finset α) :
    avg s p (fun x => poly s w (x ∪ a)) = cost s p w a := by
  unfold poly
  rw [avg_sum s p s.powerset (fun t x => w t * atom t (x ∪ a))]
  exact sum_congr rfl fun t ht => by rw [avg_mul,atom_mean p (mem_powerset.mp ht)]

theorem harris (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1) {f g : Finset α → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    avg s p f * avg s p g ≤ avg s p (fun x => f x * g x) := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simp only [avg_empty,le_refl]
  | @insert i s hi ih =>
    have hf' : Monotone (yes i f) := fun _ _ h => hf (insert_subset_insert _ h)
    have hg' : Monotone (yes i g) := fun _ _ h => hg (insert_subset_insert _ h)
    have h₁ := mul_le_mul_of_nonneg_left (ih hf hg) (sub_pos.mpr hp.2).le
    have h₂ := mul_le_mul_of_nonneg_left (ih hf' hg') hp.1.le
    rw [avg_insert hi,avg_insert hi,avg_insert hi]
    apply le_trans _ (add_le_add h₁ h₂)
    have h₃ : avg s p f ≤ avg s p (yes i f) :=
      avg_mono ⟨hp.1.le,hp.2.le⟩ fun x _ => hf (subset_insert _ _)
    have h₄ : avg s p g ≤ avg s p (yes i g) :=
      avg_mono ⟨hp.1.le,hp.2.le⟩ fun x _ => hg (subset_insert _ _)
    have h₅ := mul_nonneg (vp hp).le (mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄))
    unfold v at h₅
    linarith only [h₅]

def variance (s : Finset α) (p : ℝ) (f : Finset α → ℝ) :=
  avg s p (fun x => f x ^ 2) - avg s p f ^ 2

theorem var_dom (s : Finset α) (hp : p ∈ Set.Ioo (0 : ℝ) 1) {g B : Finset α → ℝ}
    (hg : Monotone g) (hd : dom g B) :
    variance s p g ≤ variance s p B := by
  have h₁ : Monotone (fun x => B x - g x) := by
    intro x y h
    dsimp
    linarith only [hd x y h]
  have h₂ : Monotone (fun x => B x + g x) := by
    intro x y h
    dsimp
    linarith only [hd x y h,hg h]
  have h := harris s hp h₁ h₂
  have he (a b : ℝ) : (a-b)*(a+b) = a^2-b^2 := by ring
  simp only [avg_add, avg_sub, he] at h
  unfold variance
  linarith only [h]

omit [DecidableEq α] in
theorem var_sq (s : Finset α) (p : ℝ) (f : Finset α → ℝ) :
    avg s p (fun x => (avg s p f - f x)^2) = variance s p f := by
  have he (x : Finset α) :
      (avg s p f - f x)^2 = (avg s p f)^2 - (2 * avg s p f)*f x + f x ^ 2 := by ring
  simp only [he,avg_add,avg_sub,avg_const,avg_mul,variance]
  ring

theorem poly_pair (s : Finset α) (p : ℝ) (w : Finset α → ℝ) (a : Finset α) :
    avg s p (fun x => poly s w (x ∪ a)^2) =
      ∑ t ∈ s.powerset, w t * p^(t \ a).card * cost s p w (a ∪ t) := by
  have he (x : Finset α) : poly s w (x ∪ a)^2 =
      ∑ t ∈ s.powerset, w t * (atom (t \ a) x * poly s w (x ∪ a)) := by
    rw [sq,poly,sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [atom,sdiff_subset_iff,mul_assoc]
  simp only [he]
  rw [avg_sum s p s.powerset (fun t x => w t * (atom (t \ a) x * poly s w (x ∪ a)))]
  refine sum_congr rfl fun t ht => ?_
  rw [avg_mul, force_avg p (sdiff_subset.trans (mem_powerset.mp ht)), mul_assoc,
    ← mean_poly]
  have heq (x : Finset α) : x ∪ (t \ a) ∪ a = x ∪ (a ∪ t) := by
    ext
    simp
    tauto
  simp only [heq]


section Finite
variable [Fintype α]

def heat (p : ℝ) (w : Finset α → ℝ) (u : Finset α) :=
  ∑ t ∈ (univ : Finset α).powerset, if u ⊆ t then w t * p^(t \ u).card else 0

def light (p : ℝ) (w : Finset α → ℝ) (a : Finset α) (b : ℝ) (t : Finset α) :=
  ∀ u ⊆ t, b ≤ heat p w u → u ⊆ a

def cut (p : ℝ) (w : Finset α → ℝ) (a : Finset α) (b : ℝ) (t : Finset α) := by
  classical
  exact if light p w a b t then w t else 0

theorem cut_le (p : ℝ) {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    (a : Finset α) (b : ℝ) (t : Finset α) :
    0 ≤ cut p w a b t ∧ cut p w a b t ≤ w t := by
  unfold cut
  split <;> exact ⟨by first | exact hw t | exact le_rfl,by first | exact hw t | exact le_rfl⟩

def rootCost (p : ℝ) (w : Finset α → ℝ) (a : Finset α) :=
  cost univ p w a

theorem heat_nn (hp : 0 < p) {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    (a : Finset α) : 0 ≤ heat p w a := by
  exact sum_nonneg fun t _ => by split; exact mul_nonneg (hw t) (pow_nonneg hp.le _); exact le_rfl

theorem cut_gain (hp : p ∈ Set.Ioo (0 : ℝ) 1) {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    (a t : Finset α) {b : ℝ} (hb : 0 < b) :
    rootCost p (cut p w a b) (a ∪ t) ≤ rootCost p (cut p w a b) a +
      2^(a ∪ t).card * b := by
  classical
  let J := (a ∪ t).powerset
  let F := fun (u r : Finset α) => if heat p w r < b ∧ r ⊆ u then
      w u * p^(u \ r).card else 0
  have hn (u r) : 0 ≤ F u r := by
    unfold F
    split
    · exact mul_nonneg (hw _) (pow_nonneg hp.1.le _)
    · exact le_rfl
  have he : (∑ u ∈ (univ : Finset α).powerset, ∑ r ∈ J, F u r) ≤ 2^(a ∪ t).card * b := by
    rw [sum_comm]
    apply le_trans (sum_le_sum (g := fun _ => b) ?_)
    · simp only [J,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,le_refl]
    intro r _
    by_cases hr : heat p w r < b
    · simp only [F,hr,true_and]
      exact hr.le
    · simp [F,hr,hb.le]
  apply le_trans _ (add_le_add le_rfl he)
  unfold rootCost cost
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  let r := u ∩ (a ∪ t)
  have hr : r ∈ J := mem_powerset.mpr inter_subset_right
  have hru : r ⊆ u := inter_subset_left
  have hz := cut_le p hw a b u
  by_cases h : r ⊆ a
  · have e : u \ (a ∪ t) = u \ a := by
      ext j
      simp only [mem_sdiff,mem_union]
      have h' : j ∈ u → j ∈ t → j ∈ a :=
        fun hj hjt => h (mem_inter.mpr ⟨hj,mem_union_right _ hjt⟩)
      tauto
    rw [e]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => hn u j)
  have hL : 0 ≤ cut p w a b u * p^(u \ a).card := mul_nonneg hz.1 (pow_nonneg hp.1.le _)
  apply le_trans _ (le_add_of_nonneg_left hL)
  apply le_trans _ (single_le_sum (f := F u) (fun j _ => hn u j) hr)
  by_cases hu : light p w a b u
  · have hh : heat p w r < b := lt_of_not_ge fun e => h (hu r hru e)
    have er : u \ r = u \ (a ∪ t) := by ext; simp [r]
    unfold F
    rw [if_pos ⟨hh,hru⟩,er]
    exact mul_le_mul_of_nonneg_right hz.2 (pow_nonneg hp.1.le _)
  · have hz' : cut p w a b u = 0 := by simp [cut,hu]
    rw [hz',zero_mul]
    exact hn u r

theorem cut_variance (hp : p ∈ Set.Ioo (0 : ℝ) 1) {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    (a : Finset α) {b : ℝ} (hb : 0 < b) {d k : ℕ} (hk : a.card ≤ k)
    (hd : ∀ t : Finset α, d < t.card → w t = 0) {M : ℝ}
    (hM : rootCost p w a ≤ M) :
    variance univ p (fun x => poly univ (cut p w a b) (x ∪ a)) ≤ M * (2^(k+d)*b) := by
  let z := cut p w a b
  have hz := cut_le p hw a b
  have hh : cost univ p z a ≤ M := by
    apply le_trans _ hM
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hz t).2 (pow_nonneg hp.1.le _)
  have h : avg univ p (fun x => poly univ z (x ∪ a)^2) ≤
      cost univ p z a * (cost univ p z a + 2^(k+d)*b) := by
    rw [poly_pair]
    conv_rhs => lhs; unfold cost
    rw [sum_mul]
    refine sum_le_sum fun t _ => ?_
    by_cases ht : z t = 0
    · simp [ht]
    have htd : t.card ≤ d := le_of_not_gt fun h => ht (by simp [z,cut,hd t h])
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hz t).1 (pow_nonneg hp.1.le _))
    apply le_trans (cut_gain hp hw a t hb)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      ((card_union_le a t).trans (Nat.add_le_add hk htd))) hb.le)
  rw [variance,mean_poly]
  change avg univ p (fun x => poly univ z (x ∪ a)^2) - cost univ p z a ^ 2 ≤ _
  linarith only [h,mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^(k+d)*b by positivity)]


def probe (p : ℝ) (w g : Finset α → ℝ) (b : ℝ) (a x : Finset α) :=
  let P := poly univ (cut p w a b)
  ((x ∪ a).powerset.filter fun z => a ⊆ z).inf'
    ⟨a,mem_filter.mpr ⟨mem_powerset.mpr subset_union_right,Subset.rfl⟩⟩
    (fun z => g z + (P (x ∪ a) - P z))

theorem probe_le (p : ℝ) (w g : Finset α → ℝ) (b : ℝ) (a x z : Finset α)
    (ha : a ⊆ z) (hz : z ⊆ x ∪ a) :
    probe p w g b a x ≤ g z + (poly univ (cut p w a b) (x ∪ a) - poly univ (cut p w a b) z) :=
  inf'_le _ (mem_filter.mpr ⟨mem_powerset.mpr hz,ha⟩)

theorem probe_eq (p : ℝ) (w g : Finset α → ℝ) (b : ℝ) (a x : Finset α) :
    ∃ z, a ⊆ z ∧ z ⊆ x ∪ a ∧
      probe p w g b a x = g z + (poly univ (cut p w a b) (x ∪ a) - poly univ (cut p w a b) z) := by
  let J := (x ∪ a).powerset.filter fun z => a ⊆ z
  have hJ : J.Nonempty := ⟨a,mem_filter.mpr ⟨mem_powerset.mpr subset_union_right,Subset.rfl⟩⟩
  obtain ⟨z,hz,he⟩ := exists_mem_eq_inf' hJ
    (fun z => g z + (poly univ (cut p w a b) (x ∪ a) - poly univ (cut p w a b) z))
  exact ⟨z,(mem_filter.mp hz).2,mem_powerset.mp (mem_filter.mp hz).1,he⟩

theorem probe_top (p : ℝ) (w g : Finset α → ℝ) (b : ℝ) (a x : Finset α) :
    probe p w g b a x ≤ g (x ∪ a) := by
  simpa only [sub_self,add_zero] using probe_le p w g b a x (x ∪ a) subset_union_right Subset.rfl

theorem probe_dom (p : ℝ) (w g : Finset α → ℝ) (b : ℝ) (a : Finset α) :
    dom (probe p w g b a) (fun x => poly univ (cut p w a b) (x ∪ a)) := by
  intro x y hxy
  obtain ⟨z,ha,hz,he⟩ := probe_eq p w g b a x
  have hu : x ∪ a ⊆ y ∪ a := union_subset_union hxy Subset.rfl
  linarith only [he,probe_le p w g b a y z ha (hz.trans hu)]

theorem probe_mono (p : ℝ) {w g : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hg : Monotone g) (b : ℝ) (a : Finset α) : Monotone (probe p w g b a) := by
  intro x y h
  obtain ⟨z,ha,hz,he⟩ := probe_eq p w g b a y
  let u := z ∩ (x ∪ a)
  have hau : a ⊆ u := subset_inter ha subset_union_right
  rw [he]
  apply le_trans (probe_le p w g b a x u hau inter_subset_right)
  apply add_le_add (hg inter_subset_left)
  unfold poly
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sub,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (cut_le p hw a b t).1
  have hu : t ⊆ u ↔ t ⊆ z ∧ t ⊆ x ∪ a := subset_inter_iff
  by_cases hx : t ⊆ x ∪ a
  · have hy : t ⊆ y ∪ a := hx.trans (union_subset_union h Subset.rfl)
    simp [atom,hu,hx,hy]
  by_cases ht : t ⊆ z
  · simp [atom,hu,hx,ht,ht.trans hz]
  by_cases hy : t ⊆ y ∪ a <;> simp [atom,hu,hx,ht,hy]


def mark (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (t : Finset α) :=
  ∑ u ∈ t.powerset, if r ≤ heat p w u then (1:ℝ) else 0

def level (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (t : Finset α) :=
  w t * mark p w r t

def batch (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (x : Finset α) :=
  x.powerset.filter fun u => r ≤ heat p w u

def core (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (x : Finset α) :=
  (batch p w r x).biUnion id

theorem core_sub (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (x : Finset α) :
    core p w r x ⊆ x :=
  biUnion_subset.mpr fun _ hu => mem_powerset.mp (mem_filter.mp hu).1

def active (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (a : Finset α) :=
  ∀ i ∈ a, ∃ u ⊆ a, i ∈ u ∧ r ≤ heat p w u

theorem core_active (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (x : Finset α) :
    active p w r (core p w r x) := by
  intro i hi
  obtain ⟨u,hu,hiu⟩ := mem_biUnion.mp hi
  exact ⟨u,fun _ hj => mem_biUnion.mpr ⟨u,hu,hj⟩,hiu,(mem_filter.mp hu).2⟩

theorem level_mono {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    {b r : ℝ} (hbr : b ≤ r) (t : Finset α) :
    level p w r t ≤ level p w b t := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (hw t)
  split_ifs with h h' h''
  · exact le_rfl
  · exact False.elim (h' (hbr.trans h))
  · norm_num
  · exact le_rfl

theorem level_gap {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    {b r : ℝ} (hbr : b ≤ r) {t x : Finset α} (ht : t ⊆ x)
    (h : ¬ light p w (core p w r x) b t) :
    w t ≤ level p w b t - level p w r t := by
  unfold light at h
  push Not at h
  obtain ⟨u,hu,hb,hn⟩ := h
  have hr : ¬ r ≤ heat p w u := by
    intro e
    have hux : u ∈ batch p w r x := mem_filter.mpr ⟨mem_powerset.mpr (hu.trans ht),e⟩
    exact hn fun i hi => mem_biUnion.mpr ⟨u,hux,hi⟩
  unfold level mark
  rw [← mul_sub,← sum_sub_distrib]
  apply le_mul_of_one_le_right (hw t)
  apply le_trans _ (single_le_sum (a := u) (fun j _ => ?_) (mem_powerset.mpr hu))
  · simp [hr,hb]
  · apply sub_nonneg.mpr
    split_ifs with h h' h'' <;> first | exact False.elim (h' (hbr.trans h)) | norm_num

theorem probe_error {w g : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hd : dom g (poly univ w)) {b r : ℝ} (hbr : b ≤ r) (x : Finset α) :
    g x - probe p w g b (core p w r x) x ≤
      poly univ (level p w b) x - poly univ (level p w r) x := by
  let a := core p w r x
  obtain ⟨z,_,hz,he⟩ := probe_eq p w g b (core p w r x) x
  rw [union_eq_left.mpr (core_sub p w r x)] at hz he
  rw [he]
  have h := hd z x hz
  suffices hu : (poly univ w x - poly univ w z) -
      (poly univ (cut p w a b) x - poly univ (cut p w a b) z) ≤
        poly univ (level p w b) x - poly univ (level p w r) x by
    change g x - (g z + (poly univ (cut p w a b) x - poly univ (cut p w a b) z)) ≤ _
    linarith only [hu,h]
  unfold poly
  simp only [← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  have h₀ := level_mono (p := p) hw hbr t
  by_cases ht : t ⊆ x
  · by_cases htz : t ⊆ z
    · simpa [atom,ht,htz] using sub_nonneg.mpr h₀
    by_cases hl : light p w a b t
    · simpa [atom,ht,htz,cut,hl] using sub_nonneg.mpr h₀
    simpa [atom,ht,htz,cut,hl] using level_gap hw hbr ht hl
  · have hn : ¬ t ⊆ z := fun e => ht (e.trans hz)
    simp [atom,ht,hn]


theorem core_card (hp : p ∈ Set.Ioo (0 : ℝ) 1) {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    {d : ℕ} (hd : ∀ t : Finset α, d < t.card → w t = 0)
    {r : ℝ} (hr : 0 < r) (x : Finset α) :
    r * (core p w r x).card ≤ (d:ℝ) * ∑ u ∈ (univ : Finset α).powerset, heat p w u * atom u x := by
  let J := batch p w r x
  have hu (u) (h : u ∈ J) : u.card ≤ d := by
    by_contra hn
    have he : heat p w u = 0 := by
      refine sum_eq_zero fun t _ => ?_
      split
      next e => rw [hd t (lt_of_lt_of_le (not_le.mp hn) (card_le_card e)),zero_mul]
      rfl
    exact hr.not_ge (he ▸ (mem_filter.mp h).2)
  have h₁ : (core p w r x).card ≤ J.card*d := by
    apply le_trans (card_biUnion_le)
    simpa using sum_le_sum (s := J) (f := fun u => u.card) (g := fun _ => d) hu
  have h₂ : (J.card:ℝ)*r ≤ ∑ u ∈ (univ : Finset α).powerset, heat p w u * atom u x := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show J ⊆ (univ : Finset α).powerset from fun u _ => mem_powerset.mpr (subset_univ _))
      (fun t _ _ => mul_nonneg (heat_nn hp.1 hw _) (by unfold atom; split <;> norm_num)))
    refine sum_le_sum fun u h => ?_
    rw [atom,if_pos (mem_powerset.mp (mem_filter.mp h).1),mul_one]
    exact (mem_filter.mp h).2
  have h₃ : ((core p w r x).card : ℝ) ≤ (J.card:ℝ)*d := by exact_mod_cast h₁
  linarith only [mul_le_mul_of_nonneg_left h₃ hr.le,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg d)]

theorem heat_mean (hp : p ∈ Set.Ioo (0 : ℝ) 1) {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    {d : ℕ} (hd : ∀ t : Finset α, d < t.card → w t = 0) :
    avg univ p (poly univ (heat p w)) ≤ 2^d * rootCost p w ∅ := by
  have he : avg univ p (poly univ (heat p w)) = cost univ p (heat p w) ∅ := by
    simpa using mean_poly univ p (heat p w) ∅
  rw [he]
  unfold rootCost cost heat
  simp only [sdiff_empty,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun t _ => ?_
  have h (u : Finset α) :
      (if u ⊆ t then w t * p^(t \ u).card else 0) * p^u.card =
        if u ⊆ t then w t * p^t.card else 0 := by
    split
    next e => rw [mul_assoc,← pow_add,card_sdiff_add_card_eq_card e]
    exact zero_mul _
  simp only [h,← sum_filter]
  have heq : (univ : Finset α).powerset.filter (fun u => u ⊆ t) = t.powerset := by ext; simp
  rw [heq,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  by_cases ht : t.card ≤ d
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht)
      (mul_nonneg (hw t) (pow_nonneg hp.1.le _))
  · simp [hd t (not_le.mp ht)]


def roots (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (k : ℕ) := by
  classical
  exact (univ : Finset (Finset α)).filter fun a => a.card ≤ k ∧ active p w r a

theorem mem_roots (p : ℝ) (w : Finset α → ℝ) (r : ℝ) (k : ℕ) (a : Finset α) :
    a ∈ roots p w r k ↔ a.card ≤ k ∧ active p w r a := by
  classical
  simp [roots]

def tally (d k : ℕ) (r : ℝ) (M : ℕ → ℝ) :=
  (2:ℝ)^(k*d) * (1 + M (k*d) / r)^k

theorem root_count (hp : p ∈ Set.Ioo (0 : ℝ) 1) {w : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    {d : ℕ} (hd : ∀ t : Finset α, d < t.card → w t = 0)
    (M : ℕ → ℝ) (hM : ∀ k, 0 < M k)
    (hc : ∀ k, ∀ a : Finset α, a.card ≤ k → rootCost p w a ≤ M k)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∑ a ∈ roots p w r k, p^a.card) ≤ tally d k r M := by
  have hF : ∀ t ∈ roots p w r k, ∀ i ∈ t,
      r ≤ ∑ u ∈ (univ : Finset α).powerset, if i ∈ u then p^(u \ t).card * w u else 0 := by
    intro t ht i hi
    obtain ⟨a,ha,hia,hra⟩ := ((mem_roots _ _ _ _ _).mp ht).2 i hi
    apply le_trans hra
    refine sum_le_sum fun u _ => ?_
    by_cases e : a ⊆ u
    · rw [if_pos e,if_pos (e hia),mul_comm]
      have hh : u \ t ⊆ u \ a := fun j hj =>
        mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun h => (mem_sdiff.mp hj).2 (ha h)⟩
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.1.le hp.2.le (card_le_card hh))
        (hw u)
    · rw [if_neg e]
      split
      · exact mul_nonneg (pow_nonneg hp.1.le _) (hw _)
      · exact le_rfl
  have hl : ∀ a ⊆ (univ : Finset α), a.card ≤ k*d →
      (∑ u ∈ (univ : Finset α).powerset, p^(u \ a).card * w u) ≤ M (k*d) := by
    intro a _ ha
    apply le_trans _ (hc _ a ha)
    exact sum_le_sum fun u _ => (mul_comm _ _).le
  have h := count_active hp.1 hp.2.le univ w hw d hd r hr (k*d) (M (k*d)) (hM _) _
    hF hl k ∅ (empty_subset _) (by simp)
  simp only [sdiff_empty] at h
  rw [filter_true_of_mem (fun t ht => ((mem_roots p w r k t).mp ht).1)] at h
  exact h

def score (p : ℝ) (w g : Finset α → ℝ) (b : ℝ) (a : Finset α) :=
  avg univ p (probe p w g b a)

def dev (p : ℝ) (w g : Finset α → ℝ) (b r : ℝ) (k : ℕ) (x : Finset α) :=
  ∑ a ∈ roots p w r k, atom a x * (score p w g b a - probe p w g b a x)^2

omit [Fintype α] in
theorem atom_nn (a x : Finset α) : 0 ≤ atom a x := by unfold atom; split <;> norm_num

theorem dev_bound (hp : p ∈ Set.Ioo (0 : ℝ) 1) {w g : Finset α → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hg : Monotone g)
    {d : ℕ} (hd : ∀ t : Finset α, d < t.card → w t = 0)
    (M : ℕ → ℝ) (hM : ∀ k, 0 < M k)
    (hc : ∀ k, ∀ a : Finset α, a.card ≤ k → rootCost p w a ≤ M k)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (k : ℕ) :
    avg univ p (dev p w g b r k) ≤ tally d k r M * (M k * (2^(k+d)*b)) := by
  have hm := hM k
  apply le_trans _ (mul_le_mul_of_nonneg_right (root_count hp hw hd M hM hc hr k)
    (show 0 ≤ M k * (2^(k+d)*b) by positivity))
  unfold dev
  rw [avg_sum univ p (roots p w r k)
    (fun a x => atom a x * (score p w g b a - probe p w g b a x)^2), sum_mul]
  refine sum_le_sum fun a ha => ?_
  have hk := ((mem_roots _ _ _ _ _).mp ha).1
  have hprobe (x : Finset α) : probe p w g b a (x ∪ a) = probe p w g b a x := by
    simp only [probe,union_idempotent,union_assoc]
  rw [force_avg p (subset_univ _)]
  simp only [hprobe,score,var_sq]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.1.le _)
  exact (var_dom _ hp (probe_mono p hw hg b a) (probe_dom p w g b a)).trans
    (cut_variance hp hw a hb hk hd (hc k a hk))


def fires (p : ℝ) (w g : Finset α → ℝ) (b r : ℝ) (k : ℕ) (x : Finset α) :=
  ∃ a ∈ roots p w r k, a ⊆ x ∧ 1/2 ≤ score p w g b a

def truth (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem compare_local (p : ℝ) {f w g : Finset α → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hf : bit f) (hd : dom g (poly univ w)) {b r : ℝ} (hbr : b ≤ r)
    (k : ℕ) (x : Finset α) :
    truth ((f x = 1) ≠ fires p w g b r k x) ≤
      64 * ((f x-g x)^2 + dev p w g b r k x) +
      4 * (poly univ (level p w b) x - poly univ (level p w r) x) +
      1 / ((k:ℝ)+1) * (core p w r x).card := by
  have hn : ∀ a ∈ roots p w r k, 0 ≤ atom a x * (score p w g b a - probe p w g b a x)^2 :=
    fun a _ => mul_nonneg (atom_nn _ _) (sq_nonneg _)
  have hD : 0 ≤ dev p w g b r k x := sum_nonneg hn
  have hE (a) (ha : a ∈ roots p w r k) (hs : a ⊆ x) :
      (score p w g b a - probe p w g b a x)^2 ≤ dev p w g b r k x := by
    simpa only [dev,atom,if_pos hs,one_mul] using single_le_sum hn ha
  have hP : 0 ≤ poly univ (level p w b) x - poly univ (level p w r) x :=
    sub_nonneg.mpr (sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_right (level_mono hw hbr _) (atom_nn _ _))
  have hK : 0 ≤ 1 / ((k:ℝ)+1) * (core p w r x).card := by positivity
  have hL := sq_nonneg (f x-g x)
  unfold truth
  split
  next h =>
    by_contra! h'
    have hg' : |f x-g x| < 1/8 := by
      rw [abs_lt]
      constructor <;> nlinarith
    have h₁ (a) (ha : a ∈ roots p w r k) (hs : a ⊆ x) :
        |score p w g b a - probe p w g b a x| < 1/8 := by
      have ht := hE a ha hs
      rw [abs_lt]
      constructor <;> nlinarith
    apply h
    apply propext
    constructor
    · intro e
      have hk : (core p w r x).card ≤ k := by
        by_contra! ht
        have hc : (k:ℝ)+1 ≤ (core p w r x).card := by exact_mod_cast ht
        have hge : 1 ≤ 1 / ((k:ℝ)+1) * (core p w r x).card := by
          rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
          exact hc
        linarith only [h',hge,hP,hL,hD]
      have ha := (mem_roots p w r k _).mpr ⟨hk,core_active p w r x⟩
      have hs := core_sub p w r x
      refine ⟨_,ha,hs,?_⟩
      linarith only [h',hK,hL,hD,probe_error (p := p) hw hd hbr x,e,
        (abs_lt.mp hg').2,(abs_lt.mp (h₁ _ ha hs)).1]
    · rintro ⟨a,ha,hs,he⟩
      have hh := probe_top p w g b a x
      rw [union_eq_left.mpr hs] at hh
      exact (hf x).resolve_left (by
        intro e
        linarith only [hh,he,e,(abs_lt.mp hg').1,(abs_lt.mp (h₁ a ha hs)).2])
  next => linarith only [hP,hK,hL,hD]


theorem poly_mean (p : ℝ) (w : Finset α → ℝ) :
    avg univ p (poly univ w) = rootCost p w ∅ := by
  simpa only [rootCost,union_empty] using mean_poly univ p w ∅

theorem level_bound (hp : p ∈ Set.Ioo (0 : ℝ) 1) {w : Finset α → ℝ}
    (hw : ∀ t, 0 ≤ w t) {d : ℕ} (hd : ∀ t : Finset α, d < t.card → w t = 0)
    (r : ℝ) : 0 ≤ avg univ p (poly univ (level p w r)) ∧
      avg univ p (poly univ (level p w r)) ≤ 2^d * rootCost p w ∅ := by
  rw [poly_mean]
  unfold rootCost cost
  constructor
  · refine sum_nonneg fun t _ => mul_nonneg (mul_nonneg (hw t) ?_) (pow_nonneg hp.1.le _)
    exact sum_nonneg fun _ _ => by split <;> norm_num
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : t.card ≤ d
  · have h : mark p w r t ≤ 2^d := by
      apply le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => ?_))
      · simp only [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) ht
      split <;> norm_num
    rw [level,← mul_assoc ((2:ℝ)^d),mul_comm ((2:ℝ)^d)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hw t)) (pow_nonneg hp.1.le _)
  · simp [level,hd t (not_le.mp ht)]

theorem mean_size (hp : p ∈ Set.Ioo (0 : ℝ) 1) {w : Finset α → ℝ}
    (hw : ∀ t, 0 ≤ w t) {d : ℕ} (hd : ∀ t : Finset α, d < t.card → w t = 0)
    {r : ℝ} (hr : 0 < r) :
    avg univ p (fun x => ((core p w r x).card:ℝ)) ≤
      d * (2^d * rootCost p w ∅) / r := by
  rw [le_div_iff₀ hr, mul_comm, ← avg_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (heat_mean hp hw hd) (Nat.cast_nonneg d))
  rw [← avg_mul]
  exact avg_mono ⟨hp.1.le,hp.2.le⟩ fun x _ => core_card hp hw hd hr x

end Finite

theorem scales (d : ℕ) (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) {e : ℝ} (he : 0 < e) :
    ∃ K : ℕ, ∀ A : ℝ → ℝ, (∀ r, 0 ≤ A r ∧ A r ≤ 2^d * M 0) →
      ∃ k ≤ K, ∃ b r : ℝ, 0 < b ∧ b ≤ r ∧ A b - A r ≤ e ∧
        tally d k r M * (M k * (2^(k+d)*b)) ≤ e ∧
        1 / ((k:ℝ)+1) * (d * (2^d * M 0) / r) ≤ e := by
  let P : ℕ → ℝ → Prop := fun n r =>
    ∃ K : ℕ, ∀ A : ℝ → ℝ, (∀ r, 0 ≤ A r ∧ A r ≤ 2^d * M 0) →
      2^d*M 0 < A r + (n:ℝ)*e →
      ∃ k ≤ K, ∃ b r : ℝ, 0 < b ∧ b ≤ r ∧ A b - A r ≤ e ∧
        tally d k r M * (M k * (2^(k+d)*b)) ≤ e ∧
        1 / ((k:ℝ)+1) * (d * (2^d * M 0) / r) ≤ e
  have h : ∀ n, ∀ r : ℝ, 0 < r → P n r := by
    intro n
    induction n with
    | zero =>
      intro r _
      refine ⟨0,fun A ha hA => ?_⟩
      norm_num at hA
      exact False.elim ((ha r).2.not_gt hA)
    | succ n ih =>
      intro r hr
      obtain ⟨k,hk⟩ := exists_nat_gt (d * (2^d * M 0) / r / e)
      have hk' : 1 / ((k:ℝ)+1) * (d * (2^d * M 0) / r) ≤ e := by
        rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ he).mp hk]
      let C := tally d k r M * M k * 2^(k+d)
      have hC : 0 < C := by
        have := hM (k*d)
        have := hM k
        unfold C tally
        positivity
      let b := min r (e/C)
      have hb : 0 < b := lt_min hr (div_pos he hC)
      obtain ⟨K,hK⟩ := ih b hb
      refine ⟨max k K,?_⟩
      intro A ha hA
      by_cases hh : A b - A r ≤ e
      · refine ⟨k,le_max_left _ _,b,r,hb,min_le_left _ _,hh,?_,hk'⟩
        have hc := (le_div_iff₀ hC).mp (show b ≤ e/C from min_le_right _ _)
        unfold C at hc
        linarith only [hc]
      · rw [Nat.cast_succ] at hA
        obtain ⟨j,hj,H⟩ := hK A ha (by linarith)
        exact ⟨j,hj.trans (le_max_right _ _),H⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2^d * M 0 / e)
  obtain ⟨K,hK⟩ := h n 1 one_pos
  exact ⟨K,fun A ha => hK A ha (by linarith [(ha 1).1,(div_lt_iff₀ he).mp hn])⟩


/- Symmetrize the pair consisting of the approximant and its positive
   majorant. All averages here are finite. -/
section Symmetry
section
omit [DecidableEq α]

def act (e : Equiv.Perm α) (x : Finset α) := x.map e.toEmbedding

theorem act_sub (e : Equiv.Perm α) {x y : Finset α} :
    act e x ⊆ act e y ↔ x ⊆ y := map_subset_map

theorem act_inv (e : Equiv.Perm α) (x : Finset α) : act e⁻¹ (act e x) = x :=
  e.finsetCongr.symm_apply_apply x

theorem act_mul (e h : Equiv.Perm α) (x : Finset α) :
    act (e*h) x = act e (act h x) := by
  rw [act,act,act,map_map]
  rfl

theorem act_card (e : Equiv.Perm α) (x : Finset α) : (act e x).card = x.card := card_map _

end

theorem act_union (e : Equiv.Perm α) (x y : Finset α) :
    act e (x ∪ y) = act e x ∪ act e y := map_union _ _

theorem act_diff (e : Equiv.Perm α) (x y : Finset α) :
    act e (x \ y) = act e x \ act e y := map_sdiff _ _

variable [Fintype α]

omit [DecidableEq α] in
theorem sum_perm (e : Equiv.Perm α) (f : Finset α → ℝ) :
    (∑ x ∈ (univ : Finset α).powerset, f (act e x)) =
      ∑ x ∈ (univ : Finset α).powerset, f x := by
  rw [powerset_univ]
  exact Equiv.sum_comp e.finsetCongr f

omit [DecidableEq α] in
theorem avg_perm (e : Equiv.Perm α) (p : ℝ) (f : Finset α → ℝ) :
    avg univ p (fun x => f (act e x)) = avg univ p f := by
  unfold avg
  rw [← sum_perm e (fun x => p^x.card * (1-p)^((univ : Finset α).card-x.card) * f x)]
  simp only [act_card]

omit [DecidableEq α] [Fintype α] in
theorem act_one (x : Finset α) : act 1 x = x := by
  change (Equiv.refl α).finsetCongr x = x
  rw [Equiv.finsetCongr_refl]
  rfl

def groupOf (f : Finset α → ℝ) : Subgroup (Equiv.Perm α) where
  carrier := {e | ∀ x, f (act e x) = f x}
  one_mem' := fun x => by rw [act_one]
  mul_mem' := by
    intro e h he hh x
    rw [act_mul,he _,hh _]
  inv_mem' := by
    intro e he x
    have h := he (act e⁻¹ x)
    rw [← act_mul,mul_inv_cancel] at h
    simpa only [act_one] using h.symm

def fixed (f g : Finset α → ℝ) :=
  ∀ e ∈ groupOf f, ∀ x, g (act e x) = g x

def mean {β : Type} [Fintype β] (v : β → ℝ) :=
  (Fintype.card β : ℝ)⁻¹ * ∑ j, v j

theorem mean_mono {β : Type} [Fintype β] {u v : β → ℝ} (h : ∀ j, u j ≤ v j) :
    mean u ≤ mean v :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h j) (by positivity)

theorem mean_const {β : Type} [Fintype β] [Nonempty β] (a : ℝ) :
    mean (fun _ : β => a) = a := by
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  have hc : 0 < (Fintype.card β : ℝ) := by positivity
  field_simp

theorem mean_sq {β : Type} [Fintype β] [Nonempty β] (a : ℝ) (u : β → ℝ) :
    (a - mean u)^2 ≤ mean (fun j => (a - u j)^2) := by
  let m := mean u
  have h := mean_mono (u := fun j => (a-m)^2 + (2*(a-m))*(m-u j))
    (v := fun j => (a-u j)^2) (fun j => by nlinarith [sq_nonneg (m-u j)])
  have hc : 0 < (Fintype.card β : ℝ) := by positivity
  suffices he : mean (fun j => (a-m)^2 + (2*(a-m))*(m-u j)) = (a-mean u)^2 by
    rw [he] at h
    exact h
  have hu : (Fintype.card β:ℝ)*m = ∑ j, u j := mul_inv_cancel_left₀ hc.ne' _
  rw [mean,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,hu,sub_self,mul_zero,add_zero,inv_mul_cancel_left₀ hc.ne']


def symm (f g : Finset α → ℝ) : Finset α → ℝ := by
  classical
  exact fun x => mean (fun e : groupOf f => g (act e.val x))

theorem symm_fixed (f g : Finset α → ℝ) : fixed f (symm f g) := by
  classical
  intro h hh x
  unfold symm mean
  congr 1
  let a : groupOf f := ⟨h,hh⟩
  exact Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun e => (congrArg g (act_mul e.val h x)).symm)

theorem symm_poly (f w : Finset α → ℝ) (x : Finset α) :
    poly univ (symm f w) x = symm f (poly univ w) x := by
  classical
  unfold poly symm mean
  simp only [mul_assoc,sum_mul]
  rw [← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_perm e.val (fun t => w t * atom t (act e.val x))]
  simp only [atom, act_sub]

theorem symm_dom (f : Finset α → ℝ) {g w : Finset α → ℝ} (hd : dom g (poly univ w)) :
    dom (symm f g) (poly univ (symm f w)) := by
  classical
  intro x y h
  rw [symm_poly,symm_poly]
  unfold symm mean
  rw [← mul_sub,← mul_sub,← sum_sub_distrib,← sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => hd _ _ ((act_sub e.val).mpr h))
    (by positivity)

theorem symm_cost (p : ℝ) (f w : Finset α → ℝ) (a : Finset α) (C : ℝ)
    (h : ∀ u : Finset α, u.card ≤ a.card → rootCost p w u ≤ C) :
    rootCost p (symm f w) a ≤ C := by
  classical
  have he : rootCost p (symm f w) a =
      mean (fun e : groupOf f => rootCost p w (act e.val a)) := by
    unfold rootCost cost symm mean
    simp only [mul_assoc,sum_mul]
    rw [← mul_sum,sum_comm]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_perm e.val (fun t => w t * p^(t \ act e.val a).card)]
    simp only [← act_diff,act_card]
  rw [he]
  exact (mean_mono (v := fun _ : groupOf f => C) (fun e => h _ (act_card e.val a).le)).trans
    (mean_const C).le

theorem symm_error (hp : p ∈ Set.Ioo (0 : ℝ) 1) (f g : Finset α → ℝ) :
    avg univ p (fun x => (f x - symm f g x)^2) ≤ avg univ p (fun x => (f x - g x)^2) := by
  classical
  unfold symm
  apply le_trans (avg_mono ⟨hp.1.le,hp.2.le⟩ (g := fun x => mean
    (fun e : groupOf f => (f x - g (act e.val x))^2)) (fun x _ => mean_sq _ _))
  have he (e : groupOf f) :
      avg univ p (fun x => (f x - g (act e.val x))^2) = avg univ p (fun x => (f x-g x)^2) := by
    have h : ∀ x, f (act e.val x) = f x := e.property
    simpa only [h] using avg_perm e.val p (fun x => (f x - g x)^2)
  unfold mean
  rw [avg_mul,avg_sum univ p univ (fun (e : groupOf f) x => (f x-g (act e.val x))^2)]
  simp only [he]
  exact (mean_const (β := groupOf f) _).le


theorem heat_fixed {f w : Finset α → ℝ} (hw : fixed f w) (p : ℝ) :
    fixed f (heat p w) := by
  intro e he x
  unfold heat
  conv_lhs => rw [← sum_perm e]
  simp only [act_sub,hw e he,← act_diff,act_card]

theorem light_iff {f w : Finset α → ℝ} (hw : fixed f w) (p b : ℝ) (a t : Finset α)
    {e : Equiv.Perm α} (he : e ∈ groupOf f) :
    light p w (act e a) b (act e t) ↔ light p w a b t := by
  constructor
  · intro h u hu hr
    apply (act_sub e).mp
    apply h _ ((act_sub e).mpr hu)
    rw [heat_fixed hw p e he]
    exact hr
  · intro h u
    obtain ⟨v,rfl⟩ := (show Function.Surjective (act e) from e.finsetCongr.surjective) u
    rw [act_sub,act_sub,heat_fixed hw p e he]
    exact h v

theorem cut_fixed {f w : Finset α → ℝ} (hw : fixed f w) (p b : ℝ) (a x : Finset α)
    {e : Equiv.Perm α} (he : e ∈ groupOf f) :
    poly univ (cut p w (act e a) b) (act e x) = poly univ (cut p w a b) x := by
  classical
  unfold poly
  conv_lhs => rw [← sum_perm e]
  refine sum_congr rfl fun t _ => ?_
  simp only [cut, light_iff hw p b a t he, hw e he,atom,act_sub]

theorem probe_fixed {f w g : Finset α → ℝ} (hw : fixed f w) (hg : fixed f g)
    (p b : ℝ) (a x : Finset α) {e : Equiv.Perm α} (he : e ∈ groupOf f) :
    probe p w g b (act e a) (act e x) = probe p w g b a x := by
  apply le_antisymm
  · obtain ⟨z,ha,hz,heq⟩ := probe_eq p w g b a x
    have h := (act_sub e).mpr hz
    rw [act_union] at h
    have hh := probe_le p w g b (act e a) (act e x) (act e z) ((act_sub e).mpr ha) h
    rw [hg e he,← act_union,cut_fixed hw p b _ _ he,cut_fixed hw p b _ _ he] at hh
    exact hh.trans heq.ge
  · obtain ⟨z,ha,hz,heq⟩ := probe_eq p w g b (act e a) (act e x)
    obtain ⟨v,rfl⟩ := (show Function.Surjective (act e) from e.finsetCongr.surjective) z
    rw [hg e he,← act_union,cut_fixed hw p b _ _ he,cut_fixed hw p b _ _ he] at heq
    rw [← act_union,act_sub] at hz
    exact (probe_le p w g b a x v ((act_sub e).mp ha) hz).trans heq.ge

theorem score_fixed {f w g : Finset α → ℝ} (hw : fixed f w) (hg : fixed f g)
    (p b : ℝ) : fixed f (score p w g b) := by
  intro e he a
  unfold score
  rw [← avg_perm e p (probe p w g b (act e a))]
  simp only [probe_fixed hw hg p b _ _ he]

theorem root_fixed {f w : Finset α → ℝ} (hw : fixed f w)
    {p r : ℝ} {k : ℕ} {a : Finset α} (ha : a ∈ roots p w r k)
    {e : Equiv.Perm α} (he : e ∈ groupOf f) :
    act e a ∈ roots p w r k := by
  rw [mem_roots] at ha ⊢
  rw [act_card]
  refine ⟨ha.1,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  obtain ⟨u,hu,hju,hr⟩ := ha.2 j hj
  refine ⟨act e u,(act_sub _).mpr hu,mem_map.mpr ⟨j,hju,rfl⟩,?_⟩
  rw [heat_fixed hw p e he]
  exact hr
end Symmetry


/- Uniform approximation on arbitrary finite cubes. -/
section Cube
variable [Fintype α]

def Narrow (f : Finset α → ℝ) (p η : ℝ) (K : ℕ) :=
  ∃ J : Set (Finset α), (∀ t ∈ J, t.card ≤ K) ∧
    (∀ e ∈ groupOf f, ∀ t ∈ J, act e t ∈ J) ∧
    avg univ p (fun x => truth ((f x = 1) ≠ (∃ t ∈ J, t ⊆ x))) ≤ η

theorem sparse_pair (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : Finset α → ℝ) (hf : Monotone f) (hb : bit f)
    (d : ℕ) (r b L : ℝ) (hr : 0 < r) (hb0 : 0 < b)
    (hbr : 8^d * 8^d * b ≤ r^3/2) (hL : 1 ≤ L) (hLp : p ≤ L*v p) :
    ∃ w g : Finset α → ℝ, fixed f w ∧ fixed f g ∧
      (∀ t, 0 ≤ w t) ∧ (∀ t : Finset α, d < t.card → w t = 0) ∧
      (∀ k, ∀ a : Finset α, a.card ≤ k → rootCost p w a ≤ budget d b L k) ∧
      Monotone g ∧ dom g (poly univ w) ∧
      avg univ p (fun x => (f x - g x)^2) ≤
        (1 / ((d:ℝ)+1) + 2*r) * boundary univ p f := by
  classical
  let c := keep univ p (truncated univ p f d) b
  let z := raw univ p c
  obtain ⟨g,hg,hd,he⟩ := monotonize univ hp c f hf univ Subset.rfl
  rw [raw_eq] at hd
  refine ⟨symm f z,symm f g,symm_fixed _ _,symm_fixed _ _,?_,?_,?_,?_,symm_dom f hd,
    (symm_error hp f g).trans (he.trans (sparse_error hp _ f hf hb d r b hr hbr))⟩
  · intro t
    have := hp.1
    unfold symm mean z raw
    refine mul_nonneg (by positivity) (sum_nonneg fun e _ => sum_nonneg fun u _ => ?_)
    split <;> positivity
  · have hz (t : Finset α) (ht : d < t.card) : z t = 0 := by
      refine sum_eq_zero fun u _ => ?_
      split
      next htu =>
        have hu := ht.trans_le (card_le_card htu)
        simp [c,keep,truncated,not_le.mpr hu]
      rfl
    intro t ht
    have h₀ : ∀ e : groupOf f, z (act e.val t) = 0 := fun e =>
      hz _ (by rw [act_card]; exact ht)
    unfold symm
    simp only [h₀,mean_const]
  · intro k a ha
    exact symm_cost p f z a _ fun u hu => raw_cost hp univ f hb d b L hb0 hL hLp u
      (subset_univ _) k (hu.trans ha)
  · intro x y hxy
    exact mean_mono (fun e : groupOf f => hg _ _ ((act_sub e.val).mpr hxy) (subset_univ _))

theorem local_bound {M : ℕ → ℝ} (hM : ∀ k, 0 < M k)
    {d K : ℕ} {e : ℝ}
    (hs : ∀ A : ℝ → ℝ, (∀ r, 0 ≤ A r ∧ A r ≤ 2^d * M 0) →
      ∃ k ≤ K, ∃ b r : ℝ, 0 < b ∧ b ≤ r ∧ A b - A r ≤ e ∧
        tally d k r M * (M k * (2^(k+d)*b)) ≤ e ∧
        1 / ((k:ℝ)+1) * (d * (2^d * M 0) / r) ≤ e)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {f w g : Finset α → ℝ} (hf : bit f)
    (hwf : fixed f w) (hgf : fixed f g) (hw : ∀ t, 0 ≤ w t)
    (hd : ∀ t : Finset α, d < t.card → w t = 0)
    (hc : ∀ k, ∀ a : Finset α, a.card ≤ k → rootCost p w a ≤ M k)
    (hg : Monotone g) (hdom : dom g (poly univ w))
    (he : avg univ p (fun x => (f x-g x)^2) ≤ e) : Narrow f p (133*e) K := by
  have hc₀ := hc 0 ∅ (by simp)
  let A := fun r => avg univ p (poly univ (level p w r))
  obtain ⟨k,hk,b,r,hb,hbr,hgap,hv,hk'⟩ := hs A fun r =>
    ⟨(level_bound hp hw hd r).1,(level_bound hp hw hd r).2.trans
      (mul_le_mul_of_nonneg_left hc₀ (by positivity))⟩
  have hr := hb.trans_le hbr
  let J := {a | a ∈ roots p w r k ∧ 1/2 ≤ score p w g b a}
  refine ⟨J,fun t ht => ((mem_roots _ _ _ _ _).mp ht.1).1.trans hk,?_,?_⟩
  · intro permV hpermV a ha
    exact ⟨root_fixed hwf ha.1 hpermV,by rw [score_fixed hwf hgf p b permV hpermV]; exact ha.2⟩
  have hiff (x : Finset α) : (∃ t ∈ J, t ⊆ x) = fires p w g b r k x := by
    apply propext
    exact ⟨fun ⟨a,⟨ha,hs'⟩,hx⟩ => ⟨a,ha,hx,hs'⟩,fun ⟨a,ha,hx,hs'⟩ => ⟨a,⟨ha,hs'⟩,hx⟩⟩
  simp_rw [hiff]
  apply le_trans (avg_mono ⟨hp.1.le,hp.2.le⟩
    (fun x (_ : x ⊆ (univ : Finset α)) => compare_local p hw hf hdom hbr k x))
  rw [avg_add,avg_add,avg_mul,avg_add,avg_mul,avg_sub,avg_mul]
  have h₁ := (dev_bound hp hw hg hd M hM hc hb hr k).trans hv
  have h₂ := mean_size hp hw hd hr
  have h₃ := h₂.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc₀ (by positivity))
      (Nat.cast_nonneg d)) hr.le)
  have h₄ := (mul_le_mul_of_nonneg_left h₃
    (show (0:ℝ) ≤ 1/((k:ℝ)+1) by positivity)).trans hk'
  unfold A at hgap
  linarith only [hgap,he,h₁,h₄]

end Cube


theorem uniform_cube {δ ε η : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ K : ℕ, ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (f : Finset ι → ℝ),
      Monotone f → bit f → ∀ a z : ℝ, 0 < a → z < 1 → (1+ε)*a ≤ z →
        δ ≤ avg univ a f → avg univ z f ≤ 1-δ →
        ∃ q ∈ Set.Ioo a z, δ ≤ avg univ q f ∧ avg univ q f ≤ 1-δ ∧ Narrow f q η K := by
  let e := η / 133
  have he : 0 < e := by unfold e; positivity
  let C := (1 + ε/2)/(ε/2)
  have hC : 0 < C := by unfold C; positivity
  let L := (1+ε)/(ε/2)
  have hL : 1 ≤ L := by
    unfold L
    rw [le_div_iff₀ (by positivity)]
    linarith
  let r := e / (4*C)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨d,hd⟩ := exists_nat_gt (2*C/e)
  let b := r^3/2/(8^d*8^d)
  have hb : 0 < b := by unfold b; positivity
  have hbr : 8^d*8^d*b ≤ r^3/2 := (mul_div_cancel₀ _ (by positivity)).le
  let M := budget d b L
  have hM (k) : 0 < M k := by unfold M budget; positivity
  obtain ⟨K,hK⟩ := scales d M hM he
  refine ⟨K,?_⟩
  intro ι _ _ f hf hbit a z ha hz haz ha' hz'
  let y := (1+ε/2)*a
  have hy : 0 < y := by unfold y; positivity
  have hyz : y < z := by unfold y; nlinarith
  have hy' : avg univ y f ≤ 1-δ :=
    (rising hf univ ⟨hy.le,(hyz.trans hz).le⟩ ⟨(hy.trans hyz).le,hz.le⟩ hyz.le).trans hz'
  obtain ⟨q,hq,hq₁,hq₂,hI⟩ := pick_bias ha (hyz.trans hz) (half_pos hε) (le_refl y)
    hf ha' hy' hδ
  have hq' : q ∈ Set.Ioo (0:ℝ) 1 := ⟨ha.trans hq.1,hq.2.trans (hyz.trans hz)⟩
  refine ⟨q,⟨hq.1,hq.2.trans hyz⟩,hq₁,hq₂,?_⟩
  have hqL : q ≤ L * v q := by
    have h₁ : 1 ≤ L*(1-q) := by
      unfold L
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have h₂ := mul_lt_mul_of_pos_left hq.2 (show 0 < 1+ε by positivity)
      have h₃ := mul_le_mul_of_nonneg_left haz (show 0 ≤ 1+ε/2 by positivity)
      have h₄ := mul_lt_mul_of_pos_left hz (show 0 < 1+ε/2 by positivity)
      unfold y at h₂
      linarith only [h₂,h₃,h₄]
    unfold v
    rw [mul_left_comm L]
    exact le_mul_of_one_le_right hq'.1.le h₁
  obtain ⟨w,g,hwf,hgf,hw,hdw,hc,hg,hdom,herr⟩ :=
    sparse_pair hq' f hf hbit d r b L hr hb hbr hL hqL
  have hbd : boundary univ q f ≤ C := by
    rw [boundary_eq univ q hf hbit, v, mul_comm q, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hI (sub_pos.mpr hq'.2).le).trans
      (mul_le_of_le_one_left hC.le (sub_le_self _ hq'.1.le))
  have hfinal : (1/((d:ℝ)+1) + 2*r) * boundary univ q f ≤ e := by
    apply le_trans (mul_le_mul_of_nonneg_left hbd (by positivity))
    have h₁ : 1/((d:ℝ)+1) * C ≤ e/2 := by
      rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ he).mp hd]
    have h₂ : r * (4*C) = e := div_mul_cancel₀ _ (by positivity)
    linarith
  have hη' : 133 * e = η := by unfold e; ring
  rw [← hη']
  exact local_bound hM hK hq' hbit hwf hgf hw hdw hc hg hdom (herr.trans hfinal)


/- The binomial graph measure, in edge-set coordinates. The finite
   singleton decomposition follows the companion proof of R1.H1. -/
open MeasureTheory SimpleGraph unitInterval
open scoped ENNReal

private lemma measurableSet_singleton_simpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
  have h1 : ({G} : Set (SimpleGraph (Fin n))) =
      ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
    ext H; simp [SimpleGraph.ext_iff, funext_iff]
  rw [h1]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have h2 : {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} =
      (fun H : SimpleGraph (Fin n) => H.Adj u v) ⁻¹' {G.Adj u v} := by
    ext H; simp [eq_iff_iff]
  rw [h2]
  exact MeasurableSet.of_discrete.preimage (by fun_prop)

private abbrev EdgeIdx (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private lemma card_edgeIdx (n : ℕ) : Fintype.card (EdgeIdx n) = n.choose 2 := by
  have h : Fintype.card (↑(Sym2.diagSet (α := Fin n))ᶜ) = (Fintype.card (Fin n)).choose 2 :=
    Sym2.card_diagSet_compl
  rw [Fintype.card_fin] at h
  exact h


variable {n : ℕ}

def graph (x : Finset (EdgeIdx n)) : SimpleGraph (Fin n) :=
  fromEdgeSet (Subtype.val '' (x : Set (EdgeIdx n)))

theorem graph_edges (x : Finset (EdgeIdx n)) :
    (graph x).edgeSet = Subtype.val '' (x : Set (EdgeIdx n)) := by
  rw [graph,edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun h => h.1,fun h => ⟨h,by obtain ⟨i,_,rfl⟩ := h; exact i.2⟩⟩

theorem graph_mem (x : Finset (EdgeIdx n)) (i : EdgeIdx n) :
    i.val ∈ (graph x).edgeSet ↔ i ∈ x := by
  rw [graph_edges]
  exact ⟨fun ⟨j,hj,e⟩ => (Subtype.val_injective e : j = i) ▸ hj,fun h => ⟨i,h,rfl⟩⟩

theorem graph_le {x y : Finset (EdgeIdx n)} : graph x ≤ graph y ↔ x ⊆ y := by
  rw [← edgeSet_subset_edgeSet]
  constructor
  · exact fun h i hi => (graph_mem y i).mp (h ((graph_mem x i).mpr hi))
  · rw [graph_edges,graph_edges]
    exact fun h => Set.image_mono h

def gequiv (n : ℕ) : Finset (EdgeIdx n) ≃ SimpleGraph (Fin n) := by
  classical
  refine ⟨graph,fun G => univ.filter fun i : EdgeIdx n => i.val ∈ G.edgeSet,?_,?_⟩
  · intro x
    ext i
    simp [graph_mem]
  · intro G
    apply edgeSet_injective
    rw [graph_edges]
    ext e
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro he
      exact ⟨⟨e,not_isDiag_of_mem_edgeSet G he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

def event (A : Set (SimpleGraph (Fin n))) (x : Finset (EdgeIdx n)) :=
  truth (graph x ∈ A)

theorem event_avg (n : ℕ) (p : Set.Icc (0 : ℝ) 1) (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p A).toReal = avg univ p.val (event A) := by
  classical
  have hA : A = ⋃ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A), ({G} : Set (SimpleGraph (Fin n))) := by
    ext G; simp
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A)))
      (fun G : SimpleGraph (Fin n) => ({G} : Set (SimpleGraph (Fin n)))) := by
    intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  have hmeas : ∀ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A),
      MeasurableSet ({G} : Set (SimpleGraph (Fin n))) :=
    fun G _ => measurableSet_singleton_simpleGraph G
  have hsum_enn : SimpleGraph.binomialRandom (Fin n) p A =
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A),
        SimpleGraph.binomialRandom (Fin n) p {G} := by
    conv_lhs => rw [hA]
    exact measure_biUnion_finset hdisj hmeas
  rw [hsum_enn, ENNReal.toReal_sum (fun G _ => measure_ne_top _ _)]
  have hterm : ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) p {G}).toReal =
        (p : ℝ) ^ G.edgeSet.ncard * (1 - (p : ℝ)) ^ (n.choose 2 - G.edgeSet.ncard) := by
    intro G
    rw [SimpleGraph.binomialRandom_singleton (p := (p : I)) G]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
    simp [Nat.card_eq_fintype_card, Fintype.card_fin, unitInterval.coe_symm_eq]
  simp_rw [hterm]
  rw [Finset.sum_filter]
  rw [avg,powerset_univ,card_univ,card_edgeIdx]
  symm
  refine Fintype.sum_equiv (gequiv n) _ _ fun x => ?_
  have hx : (graph x).edgeSet.ncard = x.card := by
    rw [graph_edges,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
  change _ = if graph x ∈ A then _ else _
  simp only [show gequiv n x = graph x from rfl, hx, event, truth]
  split <;> simp

def relabel (permV : Equiv.Perm (Fin n)) : Equiv.Perm (EdgeIdx n) where
  toFun i := ⟨i.val.map permV,fun h => i.2 ((Sym2.isDiag_map permV.injective).mp h)⟩
  invFun i := ⟨i.val.map permV.symm,fun h => i.2 ((Sym2.isDiag_map permV.symm.injective).mp h)⟩
  left_inv i := by
    apply Subtype.ext
    simp [Sym2.map_map]
  right_inv i := by
    apply Subtype.ext
    simp [Sym2.map_map]

theorem move_graph (permV : Equiv.Perm (Fin n)) (x : Finset (EdgeIdx n)) (u v : Fin n) :
    (graph (act (relabel permV) x)).Adj (permV u) (permV v) ↔ (graph x).Adj u v := by
  by_cases h : u = v
  · simp [h]
  let i : EdgeIdx n := ⟨s(u,v),mt Sym2.mk_isDiag_iff.mp h⟩
  change (relabel permV i).val ∈ (graph (act (relabel permV) x)).edgeSet ↔ i.val ∈ (graph x).edgeSet
  rw [graph_mem,graph_mem]
  exact ⟨fun h' => by
    obtain ⟨j,hj,he⟩ := mem_map.mp h'
    exact (relabel permV).injective he ▸ hj,fun h' => mem_map.mpr ⟨i,h',rfl⟩⟩

theorem relabel_mem {A : Set (SimpleGraph (Fin n))}
    (hs : ∀ (e : Fin n ≃ Fin n) (G : SimpleGraph (Fin n)), G ∈ A → G.comap e ∈ A)
    (permV : Equiv.Perm (Fin n)) : relabel permV ∈ groupOf (event A) := by
  intro x
  have he : graph (act (relabel permV) x) = (graph x).comap permV.symm := by
    ext u v
    simpa [comap_adj] using move_graph permV x (permV.symm u) (permV.symm v)
  have hr : graph x = (graph (act (relabel permV) x)).comap permV := by
    ext u v
    exact (move_graph permV x u v).symm
  apply congrArg truth
  apply propext
  exact ⟨fun h => hr.symm ▸ hs permV _ h, fun h => he.symm ▸ hs permV.symm _ h⟩


def verts (x : Finset (EdgeIdx n)) := x.biUnion fun i => i.val.toFinset

theorem verts_card (x : Finset (EdgeIdx n)) : (verts x).card ≤ 2*x.card := by
  apply le_trans (card_biUnion_le)
  rw [mul_comm]
  simpa using sum_le_sum (s := x) (f := fun i => i.val.toFinset.card) (g := fun _ => 2)
    (fun i _ => (Sym2.card_toFinset_of_not_isDiag i.val i.property).le)

theorem verts_mem {x : Finset (EdgeIdx n)} {u v : Fin n} (h : (graph x).Adj u v) :
    u ∈ verts x := by
  let i : EdgeIdx n := ⟨s(u,v),not_isDiag_of_mem_edgeSet (graph x) h⟩
  refine mem_biUnion.mpr ⟨i,(graph_mem x i).mp h,?_⟩
  change u ∈ s(u,v).toFinset
  simp [Sym2.toFinset_mk_eq]

def patterns (K : ℕ) (J : Set (Finset (EdgeIdx n))) :
    Set (Σ k : Fin (2*K+1), SimpleGraph (Fin k.val)) :=
  {h | ∃ a ∈ J, ∃ φ : Fin h.1.val ↪ Fin n,
    (∀ u ∈ verts a, u ∈ Set.range φ) ∧ h.2 = (graph a).comap φ}

def contains {m : ℕ} (F : Set (Σ k : Fin (m+1), SimpleGraph (Fin k.val))) :
    Set (SimpleGraph (Fin n)) :=
  {G | ∃ h ∈ F, ∃ φ : Fin h.1.val ↪ Fin n, ∀ u v, h.2.Adj u v → G.Adj (φ u) (φ v)}

theorem pattern_iff {K : ℕ} {J : Set (Finset (EdgeIdx n))}
    (hK : ∀ t ∈ J, t.card ≤ K) (hJ : ∀ permV : Equiv.Perm (Fin n), ∀ t ∈ J, act (relabel permV) t ∈ J)
    (x : Finset (EdgeIdx n)) :
    graph x ∈ contains (patterns K J) ↔ ∃ t ∈ J, t ⊆ x := by
  constructor
  · rintro ⟨h,⟨a,ha,φ,hφ,he⟩,ψ,hψ⟩
    obtain ⟨permV,hpermV⟩ := Equiv.Perm.exists_extending_pair φ ψ φ.injective ψ.injective
    refine ⟨_,hJ permV a ha,graph_le.mp ?_⟩
    intro u v huv
    obtain ⟨u,rfl⟩ := permV.surjective u
    obtain ⟨v,rfl⟩ := permV.surjective v
    have hav := (move_graph permV a u v).mp huv
    obtain ⟨u,rfl⟩ := hφ u (verts_mem hav)
    obtain ⟨v,rfl⟩ := hφ v (verts_mem hav.symm)
    rw [hpermV,hpermV]
    apply hψ
    rw [he]
    exact hav
  · rintro ⟨a,ha,hax⟩
    have hk := (verts_card a).trans (Nat.mul_le_mul_left 2 (hK a ha))
    let k : Fin (2*K+1) := ⟨(verts a).card,Nat.lt_succ_of_le hk⟩
    let φ : Fin k.val ↪ Fin n := (verts a).equivFin.symm.toEmbedding.trans
      (Function.Embedding.subtype _)
    have hφ : ∀ u ∈ verts a, u ∈ Set.range φ := by
      intro u hu
      refine ⟨(verts a).equivFin ⟨u,hu⟩,?_⟩
      simp [φ]
    exact ⟨⟨k,(graph a).comap φ⟩,⟨a,ha,φ,hφ,rfl⟩,φ,fun _ _ h => graph_le.mpr hax h⟩

theorem to_graph {A : Set (SimpleGraph (Fin n))}
    (hs : ∀ (e : Fin n ≃ Fin n) (G : SimpleGraph (Fin n)), G ∈ A → G.comap e ∈ A)
    {q : Set.Icc (0:ℝ) 1} {η : ℝ} {K : ℕ} (hn : Narrow (event A) q.val η K) :
    ∃ F : Set (Σ k : Fin (2*K+1), SimpleGraph (Fin k.val)),
      (binomialRandom (Fin n) q ((A \ contains F) ∪ (contains F \ A))).toReal ≤ η := by
  classical
  obtain ⟨J,hK,hJ,he⟩ := hn
  refine ⟨patterns K J,?_⟩
  rw [event_avg]
  apply le_trans _ he
  refine le_of_eq (avg_congr (fun x _ => ?_) _)
  have hiff := pattern_iff hK (fun permV => hJ _ (relabel_mem hs permV)) x
  have h₁ : event A x = 1 ↔ graph x ∈ A := by
    unfold event truth
    by_cases h : graph x ∈ A <;> simp [h]
  change truth _ = truth _
  apply congrArg truth
  apply propext
  simp only [Set.mem_union,Set.mem_sdiff,hiff,ne_eq,eq_iff_iff,h₁]
  have hlogic (P Q : Prop) : (P ∧ ¬Q) ∨ (Q ∧ ¬P) ↔ ¬(P ↔ Q) := by
    by_cases h : P <;> simp [h]
  exact hlogic _ _

theorem monotone_event {A : Set (SimpleGraph (Fin n))}
    (hm : ∀ ⦃G H : SimpleGraph (Fin n)⦄, G ≤ H → G ∈ A → H ∈ A) :
    Monotone (event A) ∧ bit (event A) := by
  classical
  constructor
  · intro x y h
    unfold event truth
    split_ifs with hx hy
    · exact le_rfl
    · exact False.elim (hy (hm (graph_le.mpr h) hx))
    · norm_num
    · exact le_rfl
  · intro x
    unfold event truth
    split <;> simp

end GraphThreshold

open GraphThreshold

theorem OMA.solution : OMA.R_mo_485458_R1.H2 := by
  intro δ hδ _ ε hε η hη
  obtain ⟨K,hK⟩ := uniform_cube hδ hε hη
  refine ⟨2*K,0,?_⟩
  intro n _ A hm hs a z ha hz haz ha' hz'
  rw [event_avg] at ha' hz'
  obtain ⟨hf,hb⟩ := monotone_event hm
  obtain ⟨q,hq,hq₁,hq₂,hN⟩ := hK (event A) hf hb a.val z.val ha hz haz ha' hz'
  let q' : Set.Icc (0:ℝ) 1 := ⟨q,(ha.trans hq.1).le,(hq.2.trans hz).le⟩
  refine ⟨q',?_,?_,to_graph hs (q := q') hN⟩
  · rw [event_avg]; exact hq₁
  · rw [event_avg]; exact hq₂

