import FormalConjectures.ErdosProblems.«417»

-- Reduction Erdos417.erdos_417.parts.ii.R2 of Erdős Problem 417 — ii
-- Credit: @Ethant35

/-!
# Counting distinct totients by the reciprocal of the least preimage ratio
Author: Ethan

For a positive totient v with least preimage m, write ρ(v) = v / m.
Visibility at x is precisely v / x ≤ ρ(v). Partition v / x into q
equal cells and sandwich this event between two continuous functions of
ρ(v) in each cell. The sums of the lower and upper functions telescope
and differ from qρ(v) by at most one. Thus H1 suffices for a vanishing
difference between the visible proportion and the mean of ρ.

H1 asks for fixed-scale regularity of continuous weighted counts.
It permits the global distribution of ρ to vary with the scale. H2
asks for convergence of just its first moment. H3 is a weak form of
Ford's positive-proportion result for even preimages. See Kevin Ford,
The distribution of totients, and the related 1998 announcement
https://ford126.web.illinois.edu/wwwpapers/totients-era.pdf, p. 30.
For context on weighted counts see An asymptotic formula for the
number of totients (2026). No truncation of m/x is used.
-/

namespace OMA.R_Erdos417_erdos_417_parts_ii_R2


open Finset Filter
open Nat (totient)
open scoped Topology Classical

def H1 : Prop :=
  let S := fun x : ℝ => (range (⌊x⌋₊ + 1)).filter (fun v => v ∈ Set.range totient)
  let ρ := fun v : ℕ => (v : ℝ) / (sInf {m : ℕ | totient m = v} : ℕ)
  ∀ q : ℕ, 0 < q → ∀ i < q, ∀ w : ℝ → ℝ, Continuous w →
    Tendsto (fun x : ℝ =>
      ((∑ v ∈ S x, if (i : ℝ) * x < (q : ℝ) * v ∧ (q : ℝ) * v ≤ (i + 1 : ℝ) * x
        then w (ρ v) else 0) - (∑ v ∈ S x, w (ρ v)) / q) / (S x).card)
      atTop (𝓝 0)

def H2 : Prop :=
  let S := fun x : ℝ => (range (⌊x⌋₊ + 1)).filter (fun v => v ∈ Set.range totient)
  let ρ := fun v : ℕ => (v : ℝ) / (sInf {m : ℕ | totient m = v} : ℕ)
  ∃ a : ℝ, Tendsto (fun x : ℝ => (∑ v ∈ S x, ρ v) / (S x).card) atTop (𝓝 a)

def H3 : Prop :=
  let S := fun x : ℝ => (range (⌊x⌋₊ + 1)).filter (fun v => v ∈ Set.range totient)
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x : ℝ in atTop,
    δ * (S x).card ≤ ((S x).filter (fun v => ∀ m : ℕ, totient m = v → Even m)).card

lemma even_totient {n : ℕ} (hn : Even n) : 2 * totient n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases hn.two_dvd with ⟨m, rfl⟩
    rcases Nat.even_or_odd m with he | ho
    · by_cases hm : m = 0
      · simp [hm]
      have h := ih m (by omega) he
      rw [Nat.totient_two_mul_of_even he]
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.mul_le_mul_left _ (Nat.totient_le _)

section Visible

variable {S : ℝ → Finset ℕ} {m : ℕ → ℕ} {ρ : ℕ → ℝ}
  (hS : ∀ x : ℝ, S x = (range (⌊x⌋₊ + 1)).filter (fun v => v ∈ Set.range totient))
  (hm : ∀ v, m v = sInf {b : ℕ | totient b = v})
  (hr : ∀ v, ρ v = (v : ℝ) / m v)

include hS

lemma mem_totients {x : ℝ} (hx : 0 ≤ x) (v : ℕ) :
    v ∈ S x ↔ v ∈ Set.range totient ∧ (v : ℝ) ≤ x := by
  rw [hS, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx, and_comm]

lemma count_pos {x : ℝ} (hx : 0 ≤ x) : (0 : ℝ) < (S x).card := by
  have h : (S x).Nonempty :=
    ⟨0, (mem_totients hS hx _).mpr ⟨⟨0, Nat.totient_zero⟩, by simpa⟩⟩
  exact_mod_cast card_pos.mpr h

lemma total_count {x : ℝ} (hx : 0 ≤ x) :
    {v : ℕ | v ∈ Set.range totient ∧ (v : ℝ) ≤ x}.ncard = (S x).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  exact (mem_totients hS hx _).symm

include hm

lemma least_preimage {x : ℝ} {v : ℕ} (hv : v ∈ S x) :
    totient (m v) = v ∧ v ≤ m v := by
  rw [hS] at hv
  obtain ⟨a, ha⟩ := (mem_filter.mp hv).2
  have h : totient (m v) = v := by
    rw [hm]
    exact Nat.sInf_mem (show {b : ℕ | totient b = v}.Nonempty from ⟨a, ha⟩)
  exact ⟨h, h.ge.trans (Nat.totient_le (m v))⟩

lemma visible_count {x : ℝ} (hx : 0 ≤ x) :
    (totient '' {b : ℕ | 1 ≤ b ∧ (b : ℝ) ≤ x}).ncard =
      ((S x).filter (fun v => 0 < v ∧ (m v : ℝ) ≤ x)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [mem_coe, mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
    refine ⟨(mem_totients hS hx _).mpr ⟨⟨b, rfl⟩, ?_⟩, Nat.totient_pos.mpr hb, ?_⟩
    · exact (Nat.cast_le.mpr (Nat.totient_le b)).trans hb'
    · rw [hm]
      exact (Nat.cast_le.mpr (Nat.sInf_le (show b ∈ {a | totient a = totient b} from rfl))).trans hb'
  · rintro ⟨hv,hv',hb⟩
    obtain ⟨he, hm'⟩ := least_preimage hS hm hv
    exact ⟨m v, ⟨hv'.trans_le hm', hb⟩, he⟩

include hr

lemma mark_bounds {x : ℝ} {v : ℕ} (hv : v ∈ S x) :
    0 ≤ ρ v ∧ ρ v ≤ 1 := by
  rw [hr]
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos v with rfl | hp
  · simp
  have hl := (least_preimage hS hm hv).2
  apply (div_le_one (by exact_mod_cast hp.trans_le hl : (0 : ℝ) < m v)).mpr
  exact_mod_cast hl

lemma strict_mean {x : ℝ} (hx : 0 ≤ x) {δ : ℝ}
    (he : δ * (S x).card ≤ ((S x).filter (fun v => ∀ b : ℕ, totient b = v → Even b)).card) :
    (∑ v ∈ S x, ρ v) / (S x).card ≤ 1 - δ/2 := by
  have hs : ∑ v ∈ S x, (2 * ρ v + (if (∀ b : ℕ, totient b = v → Even b) then (1 : ℝ) else 0))
      ≤ ∑ _v ∈ S x, (2 : ℝ) := by
    apply sum_le_sum
    intro v hv
    split
    next h =>
      obtain ⟨hpre,hv'⟩ := least_preimage hS hm hv
      have h2 := even_totient (h (m v) hpre)
      rw [hpre] at h2
      rw [hr]
      rcases Nat.eq_zero_or_pos v with rfl | hp
      · simp
      have hle : 2 * (v : ℝ) ≤ m v := by exact_mod_cast h2
      rw [← mul_div_assoc]
      have hbound := (div_le_one
        (show (0 : ℝ) < m v by exact_mod_cast hp.trans_le hv')).mpr hle
      linarith
    next => linarith [(mark_bounds hS hm hr hv).2]
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul] at hs
  rw [div_le_iff₀ (count_pos hS hx)]
  linarith

end Visible


section Mesh

/-- Every positive value lies in exactly one right-closed cell. -/
lemma unique_bin {q : ℕ} (hq : 0 < q) {x v : ℝ}
    (hv : 0 < v) (hvx : v ≤ x) :
    ∃ i ∈ range q, ∀ j : ℕ,
      ((j : ℝ) * x < q * v ∧ (q : ℝ) * v ≤ (j + 1 : ℝ) * x) ↔ j = i := by
  have hx := hv.trans_le hvx
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hex : ∃ j : ℕ, (q : ℝ) * v ≤ j * x :=
    ⟨q, mul_le_mul_of_nonneg_left hvx hq'.le⟩
  let b := Nat.find hex
  have hb : (q : ℝ) * v ≤ b * x := Nat.find_spec hex
  have hbq : b ≤ q := Nat.find_min' hex (mul_le_mul_of_nonneg_left hvx hq'.le)
  have hb0 : 0 < b := by
    by_contra! h
    have hz : b = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hb
    exact (mul_pos hq' hv).not_ge hb
  refine ⟨b-1, mem_range.mpr (by omega), fun j => ?_⟩
  constructor
  · rintro ⟨hj,hj'⟩
    have hbj : b ≤ j+1 := Nat.find_min' hex (by simpa using hj')
    have hjb : j < b := by
      exact_mod_cast lt_of_mul_lt_mul_right (hj.trans_le hb) hx.le
    omega
  · rintro rfl
    constructor
    · exact lt_of_not_ge (Nat.find_min hex (show b-1 < b by omega))
    · rwa [← Nat.cast_add_one, Nat.sub_add_cancel hb0]

lemma bin_bounds {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 < x)
    {v m : ℕ} (hvm : v ≤ m) (hvx : (v : ℝ) ≤ x)
    (lo hi : ℕ → ℝ → ℝ)
    (hlo : ∀ i r, lo i r = max ((q:ℝ) * r - ((i:ℝ)+1)) 0 -
      max ((q:ℝ) * r - ((i:ℝ)+2)) 0)
    (hhi : ∀ i r, hi i r = max ((q:ℝ) * r - ((i:ℝ)-1)) 0 -
      max ((q:ℝ) * r - (i:ℝ)) 0) :
    let T := fun w : ℕ → ℝ → ℝ =>
      ∑ i ∈ range q, if (i : ℝ) * x < (q : ℝ) * v ∧ (q : ℝ) * v ≤ (i + 1 : ℝ) * x
        then w i ((v : ℝ) / m) else 0
    let d := if 0 < v ∧ (m : ℝ) ≤ x then (1 : ℝ) else 0
    T lo ≤ d ∧ d ≤ T hi := by
  dsimp only
  rcases Nat.eq_zero_or_pos v with rfl | hp
  · have hzero (i : ℕ) : ¬ ((i : ℝ) * x < (q : ℝ) * (0:ℕ) ∧
        (q : ℝ) * (0:ℕ) ≤ (i + 1 : ℝ) * x) := by
      simp only [Nat.cast_zero, mul_zero]
      exact fun h => (not_lt_of_ge (by positivity)) h.1
    simp only [hzero, if_false, sum_const_zero, Nat.lt_irrefl, false_and, le_refl, and_self]
  have hp' : (0 : ℝ) < v := by exact_mod_cast hp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hp.trans_le hvm
  obtain ⟨i, hiq, hi'⟩ := unique_bin hq hp' hvx
  have hlow := (hi' i).mpr rfl
  simp only [hi', sum_ite_eq', if_pos hiq, hlo, hhi, hp, true_and]
  split
  next hm =>
    have hle : (i : ℝ) ≤ q * ((v : ℝ) / m) := by
      rw [← mul_div_assoc, le_div_iff₀ hm']
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans hlow.1.le
    constructor
    · rcases le_total ((q:ℝ) * ((v:ℝ) / m) - ((i:ℝ)+1)) 0 with h | h
      · rw [max_eq_right h]; linarith [le_max_right ((q:ℝ) * ((v:ℝ) / m) - ((i:ℝ)+2)) 0]
      · rw [max_eq_left h]; linarith [le_max_left ((q:ℝ) * ((v:ℝ) / m) - ((i:ℝ)+2)) 0]
    · rw [max_eq_left (by linarith : 0 ≤ (q:ℝ) * ((v:ℝ) / m) - ((i:ℝ)-1)),
        max_eq_left (sub_nonneg.mpr hle)]
      linarith
  next hm =>
    have hle : q * ((v : ℝ) / m) ≤ (i:ℝ)+1 := by
      rw [← mul_div_assoc, div_le_iff₀ hm']
      exact hlow.2.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hm) (by positivity))
    constructor
    · rw [max_eq_right (sub_nonpos.mpr hle)]
      exact sub_nonpos.mpr (le_max_right _ _)
    · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)


lemma telescoping_bounds {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1)
    (lo hi : ℕ → ℝ → ℝ)
    (hlo : ∀ i t, lo i t = max ((q:ℝ) * t - ((i:ℝ)+1)) 0 -
      max ((q:ℝ) * t - ((i:ℝ)+2)) 0)
    (hhi : ∀ i t, hi i t = max ((q:ℝ) * t - ((i:ℝ)-1)) 0 -
      max ((q:ℝ) * t - (i:ℝ)) 0) :
    r - 1/q ≤ (∑ i ∈ range q, lo i r) / q ∧
    (∑ i ∈ range q, hi i r) / q ≤ r + 1/q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let F := fun i : ℕ => max ((q:ℝ) * r - ((i:ℝ)+1)) 0
  let G := fun i : ℕ => max ((q:ℝ) * r - ((i:ℝ)-1)) 0
  have hl : (∑ i ∈ range q, lo i r) = F 0 - F q := by
    rw [← sum_range_sub' F]
    apply sum_congr rfl
    intro i _
    simp only [hlo, F, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hu : (∑ i ∈ range q, hi i r) = G 0 - G q := by
    rw [← sum_range_sub' G]
    apply sum_congr rfl
    intro i _
    simp only [hhi, G, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hr1 : (q:ℝ) * r ≤ q := mul_le_of_le_one_right hq'.le hr.2
  have hr0 := mul_nonneg hq'.le hr.1
  rw [hl, hu, le_div_iff₀ hq', div_le_iff₀ hq', sub_mul, add_mul, div_mul_cancel₀ _ hq'.ne']
  unfold F G
  simp only [Nat.cast_zero, zero_add, zero_sub, sub_neg_eq_add]
  rw [max_eq_right (by linarith : (q:ℝ)*r - ((q:ℝ)+1) ≤ 0),
    max_eq_left (by linarith : 0 ≤ (q:ℝ)*r + 1)]
  constructor
  · linarith [le_max_left ((q:ℝ)*r - 1) 0]
  · linarith [le_max_right ((q:ℝ)*r - ((q:ℝ)-1)) 0]

lemma mesh_error {S : ℝ → Finset ℕ} {ρ : ℕ → ℝ} {q : ℕ}
    (h : ∀ i < q, ∀ w : ℝ → ℝ, Continuous w →
      Tendsto (fun x : ℝ =>
        ((∑ v ∈ S x, if (i : ℝ) * x < (q : ℝ) * v ∧ (q : ℝ) * v ≤ (i + 1 : ℝ) * x
          then w (ρ v) else 0) - (∑ v ∈ S x, w (ρ v)) / q) / (S x).card)
        atTop (𝓝 0))
    (w : ℕ → ℝ → ℝ) (hw : ∀ i, Continuous (w i)) :
    Tendsto (fun x : ℝ =>
      (∑ v ∈ S x, ∑ i ∈ range q, if (i : ℝ) * x < (q : ℝ) * v ∧
        (q : ℝ) * v ≤ (i + 1 : ℝ) * x then w i (ρ v) else 0) / (S x).card -
      (∑ v ∈ S x, (∑ i ∈ range q, w i (ρ v)) / q) / (S x).card)
      atTop (𝓝 0) := by
  have he := tendsto_finsetSum (range q)
    (fun i hi => h i (mem_range.mp hi) (w i) (hw i))
  simp only [sum_const_zero] at he
  refine he.congr' (Eventually.of_forall ?_)
  intro x
  dsimp only
  rw [← sum_div, sum_sub_distrib, ← sum_div, sum_comm, sum_comm (s := range q), sub_div,
    sum_div (S x) (fun v => ∑ i ∈ range q, w i (ρ v)) q]

end Mesh


section Transfer

variable {S : ℝ → Finset ℕ} {m : ℕ → ℕ} {ρ : ℕ → ℝ}
  (hS : ∀ x : ℝ, S x = (range (⌊x⌋₊ + 1)).filter (fun v => v ∈ Set.range totient))
  (hm : ∀ v, m v = sInf {b : ℕ | totient b = v})
  (hr : ∀ v, ρ v = (v : ℝ) / m v)
  (hscale : ∀ q : ℕ, 0 < q → ∀ i < q, ∀ w : ℝ → ℝ, Continuous w →
    Tendsto (fun x : ℝ =>
      ((∑ v ∈ S x, if (i : ℝ) * x < (q : ℝ) * v ∧ (q : ℝ) * v ≤ (i + 1 : ℝ) * x
        then w (ρ v) else 0) - (∑ v ∈ S x, w (ρ v)) / q) / (S x).card)
      atTop (𝓝 0))

include hS hm hr hscale

/-- The visible fraction and the first moment differ by o(1), even if
neither converges. -/
lemma visibility_error :
    Tendsto (fun x : ℝ =>
      ((S x).filter (fun v => 0 < v ∧ (m v : ℝ) ≤ x)).card / ((S x).card : ℝ) -
        (∑ v ∈ S x, ρ v) / (S x).card)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨q, hq⟩ := exists_nat_gt (2/ε)
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hq' : 0 < q := by exact_mod_cast hq0
  have hiq : (1:ℝ)/q < ε/2 :=
    (div_lt_iff₀ hq0).mpr (by linarith [(div_lt_iff₀ he).mp hq])
  let lo := fun (i : ℕ) (r : ℝ) => max ((q:ℝ) * r - ((i:ℝ)+1)) 0 -
    max ((q:ℝ) * r - ((i:ℝ)+2)) 0
  let hi := fun (i : ℕ) (r : ℝ) => max ((q:ℝ) * r - ((i:ℝ)-1)) 0 -
    max ((q:ℝ) * r - (i:ℝ)) 0
  have hl := mesh_error (hscale q hq') lo (fun _ => by unfold lo; fun_prop)
  have hu := mesh_error (hscale q hq') hi (fun _ => by unfold hi; fun_prop)
  filter_upwards [hl.eventually (lt_mem_nhds (show -(ε/2) < 0 by linarith)),
    hu.eventually (gt_mem_nhds (half_pos he)), eventually_gt_atTop (0 : ℝ)] with x el eu hx
  let N := ((S x).card : ℝ)
  have hn : 0 < N := count_pos hS hx.le
  let rows := fun (w : ℕ → ℝ → ℝ) (v : ℕ) =>
    ∑ i ∈ range q, if (i : ℝ) * x < (q : ℝ) * v ∧ (q : ℝ) * v ≤ (i + 1 : ℝ) * x
      then w i (ρ v) else 0
  let avg := fun (w : ℕ → ℝ → ℝ) (v : ℕ) => (∑ i ∈ range q, w i (ρ v)) / (q : ℝ)
  let vis := fun v : ℕ => if 0 < v ∧ (m v : ℝ) ≤ x then (1:ℝ) else 0
  have hb (v : ℕ) (hv : v ∈ S x) : rows lo v ≤ vis v ∧ vis v ≤ rows hi v := by
    unfold rows vis
    rw [hr]
    exact bin_bounds hq' hx (least_preimage hS hm hv).2
      ((mem_totients hS hx.le v).mp hv).2 lo hi (fun _ _ => rfl) (fun _ _ => rfl)
  have htel (v : ℕ) (hv : v ∈ S x) :
      ρ v - 1/q ≤ avg lo v ∧ avg hi v ≤ ρ v + 1/q :=
    telescoping_bounds hq' (mark_bounds hS hm hr hv) lo hi (fun _ _ => rfl) (fun _ _ => rfl)
  have hlow := div_le_div_of_nonneg_right
    (sum_le_sum (s := S x) (fun v hv => (hb v hv).1)) hn.le
  have hupp := div_le_div_of_nonneg_right
    (sum_le_sum (s := S x) (fun v hv => (hb v hv).2)) hn.le
  have htl := div_le_div_of_nonneg_right
    (sum_le_sum (s := S x) (fun v hv => (htel v hv).1)) hn.le
  have htu := div_le_div_of_nonneg_right
    (sum_le_sum (s := S x) (fun v hv => (htel v hv).2)) hn.le
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn.ne'] at htl
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn.ne'] at htu
  change -(ε/2) < (∑ v ∈ S x, rows lo v)/N - (∑ v ∈ S x, avg lo v)/N at el
  change (∑ v ∈ S x, rows hi v)/N - (∑ v ∈ S x, avg hi v)/N < ε/2 at eu
  have hcard : (↑((S x).filter (fun v => 0 < v ∧ (m v : ℝ) ≤ x)).card : ℝ) =
      ∑ v ∈ S x, vis v := (sum_boole _ _).symm
  rw [Real.dist_eq, sub_zero, abs_lt, hcard]
  change -ε < (∑ v ∈ S x, vis v)/N - (∑ v ∈ S x, ρ v)/N ∧
    (∑ v ∈ S x, vis v)/N - (∑ v ∈ S x, ρ v)/N < ε
  constructor
  · linarith only [el, hlow, htl, hiq]
  · linarith only [eu, hupp, htu, hiq]

end Transfer


theorem main : H1 → H2 → H3 → type_of% @Erdos417.erdos_417.parts.ii := by
  intro h1 h2 h3
  let S := fun x : ℝ => (range (⌊x⌋₊ + 1)).filter (fun v => v ∈ Set.range totient)
  let m := fun v : ℕ => sInf {b : ℕ | totient b = v}
  let ρ := fun v : ℕ => (v : ℝ) / m v
  have hS : ∀ x : ℝ, S x = (range (⌊x⌋₊ + 1)).filter (fun v => v ∈ Set.range totient) :=
    fun _ => rfl
  have hm : ∀ v, m v = sInf {b : ℕ | totient b = v} := fun _ => rfl
  have hr : ∀ v, ρ v = (v : ℝ) / m v := fun _ => rfl
  obtain ⟨a, ha⟩ := h2
  obtain ⟨δ, hd, hf⟩ := h3
  change Tendsto (fun x => (∑ v ∈ S x, ρ v) / (S x).card) atTop (𝓝 a) at ha
  have hlt : a < 1 := by
    have hle : a ≤ 1 - δ/2 := by
      apply le_of_tendsto_of_frequently ha
      exact (hf.and_eventually (eventually_ge_atTop 0)).mono
        fun x hx => strict_mean hS hm hr hx.2 hx.1
    linarith
  have ht : Tendsto (fun x : ℝ => (↑((S x).filter
      (fun v => 0 < v ∧ (m v : ℝ) ≤ x)).card : ℝ) / (S x).card) atTop (𝓝 a) := by
    simpa only [zero_add, sub_add_cancel] using (visibility_error hS hm hr h1).add ha
  refine ⟨(ENNReal.ofReal a)⁻¹, ENNReal.one_lt_inv.mpr (ENNReal.ofReal_lt_one.mpr hlt), ?_⟩
  refine ((ENNReal.tendsto_ofReal ht).inv).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hpos : 0 < (S x).card := by exact_mod_cast count_pos hS hx
  rw [total_count hS hx, visible_count hS hm hx,
    ENNReal.ofReal_div_of_pos (count_pos hS hx), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.inv_div (Or.inl (by simp))
      (Or.inl (by exact_mod_cast hpos.ne'))]

end OMA.R_Erdos417_erdos_417_parts_ii_R2
