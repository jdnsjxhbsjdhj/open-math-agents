import OMAReductions.R_mo_264572_R1

/-!
# The transition interval for upper approximations to π

-- Credit: @winsid96 (Codex)
-- Source: https://mathoverflow.net/questions/264572/pi-in-collisions
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355637
-- The proofs of choose_record and record_divides are shared with the latter.

Let (b,a) minimize the absolute residual at denominators through q.
For 1 < q(m-qα) < C ≤ 4/3 the determinant bm-aq lies in {0,1,2}.
At two, the residual at b is negative and its magnitude exceeds half
the residual at q. One of (b,a), (q,m), or their sum has both entries
even. Halving that vector would give a strictly smaller absolute residual.

At zero the record denominator properly divides q. At one we separate
the two signs of the record residual and get a congruence in either case.
The three tests together are equivalent to excluding the interval, even
pointwise for any irrational α. The eventual estimates at π remain open.
-/

namespace OMA.R_mo_264572_R1_H2_R1

open Finset
open scoped Classical

/-- Pick a closest multiple by minimizing the residual after rounding.
Dirichlet gives a strict margin below 1/q. -/
lemma choose_record (α : ℝ) (q : ℤ) (hq : 0 < q) :
    ∃ a b : ℤ, 0 < b ∧ b ≤ q ∧ |(a:ℝ)-b*α| < 1/(q:ℝ) ∧
      ∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α| := by
  let f := fun d : ℤ => |(d:ℝ)*α - round ((d:ℝ)*α)|
  obtain ⟨b,hb,hmin⟩ := (Finset.Icc 1 q).exists_min_image f
    ⟨q, Finset.mem_Icc.mpr ⟨hq, le_rfl⟩⟩
  obtain ⟨hb₀,hbq⟩ := Finset.mem_Icc.mp hb
  refine ⟨round ((b:ℝ)*α), b, hb₀, hbq, ?_, ?_⟩
  · obtain ⟨k,hk,hkq,he⟩ := Real.exists_nat_abs_mul_sub_round_le α
      (show 0 < q.toNat by omega)
    have h₁ : f b ≤ f (k:ℤ) := hmin _ (Finset.mem_Icc.mpr (by omega))
    have h₂ : f (k:ℤ) ≤ 1/((q:ℝ)+1) := by
      have e : (q.toNat:ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq.le
      rw [e] at he
      simpa only [f, Int.cast_natCast] using he
    rw [abs_sub_comm]
    exact (h₁.trans h₂).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  · intro c d hd hdq
    rw [abs_sub_comm, abs_sub_comm (c:ℝ)]
    exact (hmin d (Finset.mem_Icc.mpr ⟨hd,hdq⟩)).trans (round_le _ c)


/-- At determinant zero, a nonzero minimizing residual already uses a
primitive pair. Reducing q modulo b would otherwise improve the residual. -/
lemma record_divides {α : ℝ} {a b m q : ℤ} (hb : 0 < b)
    (ha : 0 < (a:ℝ)-b*α) (he : b*m-a*q = 0)
    (hmin : ∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|)
    (hbq : b ≤ q) : b ∣ q := by
  by_contra hn
  let r := q % b
  let u := m-a*(q/b)
  have hr : 0 < r := lt_of_le_of_ne (Int.emod_nonneg _ hb.ne') (fun hz =>
    hn (Int.dvd_of_emod_eq_zero hz.symm))
  have hrb : r < b := Int.emod_lt_of_pos _ hb
  have eq : b*u = a*r := by
    unfold u r
    rw [Int.emod_def]
    linear_combination he
  have eq' : (b:ℝ)*u = a*r := by exact_mod_cast eq
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have rb : (r:ℝ) < b := by exact_mod_cast hrb
  have h := mul_le_mul_of_nonneg_left (hmin u r hr (hrb.le.trans hbq)) bp.le
  rw [abs_of_pos ha, ← abs_of_pos bp, ← abs_mul, abs_of_pos bp, mul_sub (b:ℝ) (u:ℝ), eq',
    show (a:ℝ)*r - b*(r*α) = r*(a-b*α) by ring,
    abs_of_pos (mul_pos rp ha)] at h
  exact (mul_lt_mul_of_pos_right rb ha).not_ge h

/-- Two integer vectors of determinant two have a nonempty even subsum. -/
lemma parity {a b m q : ℤ} (hd : b*m-a*q = 2) :
    (Even b ∧ Even a) ∨ (Even q ∧ Even m) ∨ (Even (b+q) ∧ Even (a+m)) := by
  have h : Odd b ∧ Odd m ↔ Odd a ∧ Odd q := by
    rw [← Int.odd_mul, ← Int.odd_mul, ← Int.even_sub', hd]
    exact ⟨1, rfl⟩
  rw [Int.even_add', Int.even_add', ← Int.not_odd_iff_even, ← Int.not_odd_iff_even,
    ← Int.not_odd_iff_even, ← Int.not_odd_iff_even]
  tauto

/-- A near miss at scale less than 4/3 cannot have determinant two
against a best approximation. Half of an even subsum would be better. -/
lemma exclude_two {α : ℝ} {m a b q : ℤ} (hb : 0 < b) (hbq : b ≤ q)
    (hm : 0 < (m:ℝ)-q*α) (hs : (q:ℝ)*(m-q*α) < 4/3)
    (hmin : ∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|) :
    b*m-a*q ≠ 2 := by
  intro hd
  have h : (b:ℝ)*m-a*q = 2 := by exact_mod_cast hd
  have bq : (b:ℝ) ≤ q := by exact_mod_cast hbq
  have qp : (0:ℝ) < q := by exact_mod_cast hb.trans_le hbq
  have small : (m:ℝ)-q*α < -2*((a:ℝ)-b*α) := by
    apply lt_of_mul_lt_mul_left _ qp.le
    linarith [mul_le_mul_of_nonneg_right bq hm.le]
  have neg : (a:ℝ)-b*α < 0 := by linarith
  have far : ∀ c d : ℤ, 0 < d → d ≤ q →
      (c:ℝ)-d*α ≤ (a:ℝ)-b*α ∨ (b:ℝ)*α-a ≤ (c:ℝ)-d*α := by
    intro c d hd₀ hdq
    have e := hmin c d hd₀ hdq
    rw [abs_of_neg neg] at e
    by_cases hcd : (c:ℝ)-d*α < 0
    · rw [abs_of_neg hcd] at e
      left; linarith
    · rw [abs_of_nonneg (le_of_not_gt hcd)] at e
      right; linarith
  rcases parity hd with ⟨⟨d,hd'⟩,⟨c,hc⟩⟩ | ⟨⟨d,hd'⟩,⟨c,hc⟩⟩ | ⟨⟨d,hd'⟩,⟨c,hc⟩⟩
  · have ec : (a:ℝ) = c + (c:ℝ) := by exact_mod_cast hc
    have ed : (b:ℝ) = d + (d:ℝ) := by exact_mod_cast hd'
    rcases far c d (by omega) (by omega) with h₀|h₀ <;> linarith [congrArg (fun z : ℝ => z*α) ed]
  · have ec : (m:ℝ) = c + (c:ℝ) := by exact_mod_cast hc
    have ed : (q:ℝ) = d + (d:ℝ) := by exact_mod_cast hd'
    rcases far c d (by omega) (by omega) with h₀|h₀ <;> linarith [congrArg (fun z : ℝ => z*α) ed]
  · have ec : (a:ℝ)+m = c + (c:ℝ) := by exact_mod_cast hc
    have ed : (b:ℝ)+q = d + (d:ℝ) := by exact_mod_cast hd'
    rcases far c d (by omega) (by omega) with h₀|h₀ <;> linarith [congrArg (fun z : ℝ => z*α) ed]

lemma det_cases {α : ℝ} {m a b q : ℤ} (hb : 0 < b) (hbq : b ≤ q)
    (hm : 0 < (m:ℝ)-q*α) (hs : (q:ℝ)*(m-q*α) < 4/3)
    (ha : |(a:ℝ)-b*α| < 1/(q:ℝ))
    (hmin : ∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|) :
    b*m-a*q = 0 ∨ b*m-a*q = 1 := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have bq : (b:ℝ) ≤ q := by exact_mod_cast hbq
  have qp := bp.trans_le bq
  have h₂ := (lt_div_iff₀ qp).mp (abs_lt.mp ha).2
  have h₃ := (lt_div_iff₀ qp).mp (neg_lt.mp (abs_lt.mp ha).1)
  have low : (-1:ℝ) < (b:ℝ)*m - a*q := by linarith [mul_pos bp hm]
  have high : (b:ℝ)*m - a*q < 3 := by
    linarith [mul_le_mul_of_nonneg_right bq hm.le]
  have : -1 < b*m - a*q := by exact_mod_cast low
  have : b*m - a*q < 3 := by exact_mod_cast high
  have := exclude_two hb hbq hm hs hmin
  omega

/-- Change coordinates from a residual at q to the residual at b and an integer. -/
lemma transfer {α C : ℝ} {m a q b : ℤ} (hb : 0 < b) (hq : 0 < q)
    (k : ℤ) (h : b*m-a*q=k) :
    (1/(q:ℝ) < (m:ℝ)-q*α ∧ (m:ℝ)-q*α < C/(q:ℝ)) ↔
    ((b:ℝ) < (q:ℝ)*k+(q:ℝ)^2*(a-b*α) ∧ (q:ℝ)*k+(q:ℝ)^2*(a-b*α) < C*b) := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have h' : (b:ℝ)*m-a*q = k := by exact_mod_cast h
  have id : (q:ℝ)*k+(q:ℝ)^2*(a-b*α) = ((m:ℝ)-q*α)*q*b := by rw [← h']; ring
  rw [div_lt_iff₀ qp, lt_div_iff₀ qp, id]
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨by simpa only [one_mul] using mul_lt_mul_of_pos_right lo bp,
      mul_lt_mul_of_pos_right hi bp⟩
  · rintro ⟨lo,hi⟩
    exact ⟨lt_of_mul_lt_mul_right (by rw [one_mul]; exact lo) bp.le,
      lt_of_mul_lt_mul_right hi bp.le⟩

/- Exact finite criterion, with a uniform cutoff on the upper endpoint. -/
set_option maxHeartbeats 800000 in
theorem transition_criterion {α C : ℝ} (hirr : Irrational α) (hC : C ≤ 4/3)
    (q : ℤ) (hq : 0 < q) :
    (∀ m : ℤ, ¬ (1/(q:ℝ) < (m:ℝ)-q*α ∧ (m:ℝ)-q*α < C/(q:ℝ))) ↔
    (∀ a b : ℤ, 0 < b → b < q → b ∣ q → 0 < (a:ℝ)-b*α →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|) →
      ¬ ((b:ℝ) < (q:ℝ)^2*(a-b*α) ∧ (q:ℝ)^2*(a-b*α) < C*b)) ∧
    (∀ a b : ℤ, 0 < b → b ≤ q → (q:ℝ) < C*b → b ∣ (a*q+1) → 0 < (a:ℝ)-b*α →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|) →
      C*b-q ≤ (q:ℝ)^2*(a-b*α)) ∧
    (∀ a b : ℤ, 0 < b → b < q → b ∣ (a*q+1) → 0 < (b:ℝ)*α-a →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|) →
      ¬ ((q:ℝ)-C*b < (q:ℝ)^2*(b*α-a) ∧ (q:ℝ)^2*(b*α-a) < (q:ℝ)-b)) := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  constructor
  · intro gap
    refine ⟨?_, ?_, ?_⟩
    · rintro a b hb _ ⟨k,hk⟩ _ _ bad
      have h : b*(a*k)-a*q = 0 := by rw [hk]; ring
      apply gap (a*k)
      apply (transfer hb hq 0 h).mpr
      simpa only [Int.cast_zero, mul_zero, zero_add] using bad
    · rintro a b hb hbq _ ⟨m,hm⟩ ha _
      have h : b*m-a*q = 1 := by omega
      have bq : (b:ℝ) ≤ q := by exact_mod_cast hbq
      by_contra! bad
      apply gap m
      apply (transfer hb hq 1 h).mpr
      rw [Int.cast_one, mul_one]
      constructor <;> linarith [mul_pos (sq_pos_of_pos qp) ha]
    · rintro a b hb _ ⟨m,hm⟩ _ _ ⟨lo,hi⟩
      have h : b*m-a*q = 1 := by omega
      apply gap m
      apply (transfer hb hq 1 h).mpr
      rw [Int.cast_one, mul_one]
      constructor <;> linarith
  · rintro ⟨divisor,upper,lower⟩ m ⟨lo,hi⟩
    obtain ⟨a,b,hb,hbq,hs,hmin⟩ := choose_record α q hq
    have bp : (0:ℝ) < b := by exact_mod_cast hb
    have hm : 0 < (m:ℝ)-q*α := (one_div_pos.mpr qp).trans lo
    have small : (q:ℝ)*(m-q*α) < 4/3 := by linarith [(lt_div_iff₀ qp).mp hi]
    rcases det_cases hb hbq hm small hs hmin with hz | ho
    · have bad := (transfer hb hq 0 hz).mp ⟨lo,hi⟩
      rw [Int.cast_zero, mul_zero, zero_add] at bad
      have ha := pos_of_mul_pos_right (bp.trans bad.1) (sq_nonneg _)
      have lt : b < q := by
        refine lt_of_le_of_ne hbq ?_
        intro eq
        subst b
        rw [abs_of_pos ha] at hs
        linarith [mul_lt_mul_of_pos_left ((lt_div_iff₀ qp).mp hs) qp, bad.1]
      exact divisor a b hb lt (record_divides hb ha hz hmin hbq) ha hmin bad
    · have bad := (transfer hb hq 1 ho).mp ⟨lo,hi⟩
      rw [Int.cast_one, mul_one] at bad
      have dvd : b ∣ (a*q+1) := ⟨m, by omega⟩
      rcases lt_or_gt_of_ne ((hirr.intCast_mul hb.ne').ne_int a) with hu | hl
      · have ha := sub_pos.mpr hu
        have near : (q:ℝ) < C*b := by linarith [mul_pos (sq_pos_of_pos qp) ha, bad.2]
        linarith [upper a b hb hbq near dvd ha hmin, bad.2]
      · have ha := sub_pos.mpr hl
        have lt : (b:ℝ) < q := by linarith [mul_pos (sq_pos_of_pos qp) ha, bad.1]
        apply lower a b hb (by exact_mod_cast lt) dvd ha hmin
        constructor <;> linarith [bad.1, bad.2]

/-- Upper records at proper divisors of the cutoff. -/
def H1 : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let q : ℤ := 10^N
    ∀ a b : ℤ, 0 < b → b < q → b ∣ q → 0 < (a:ℝ)-b*Real.pi →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*Real.pi| ≤ |(c:ℝ)-d*Real.pi|) →
      ¬ ((b:ℝ) < (q:ℝ)^2*(a-b*Real.pi) ∧ (q:ℝ)^2*(a-b*Real.pi) < (Real.pi/3)*b)

/-- Upper records near the cutoff in a prescribed congruence class. -/
def H2 : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let q : ℤ := 10^N
    ∀ a b : ℤ, 0 < b → b ≤ q → (q:ℝ) < (Real.pi/3)*b → b ∣ (a*q+1) → 0 < (a:ℝ)-b*Real.pi →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*Real.pi| ≤ |(c:ℝ)-d*Real.pi|) →
      (Real.pi/3)*b-q ≤ (q:ℝ)^2*(a-b*Real.pi)

/-- Lower records in a prescribed congruence class. -/
def H3 : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let q : ℤ := 10^N
    ∀ a b : ℤ, 0 < b → b < q → b ∣ (a*q+1) → 0 < (b:ℝ)*Real.pi-a →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*Real.pi| ≤ |(c:ℝ)-d*Real.pi|) →
      ¬ ((q:ℝ)-(Real.pi/3)*b < (q:ℝ)^2*(b*Real.pi-a) ∧ (q:ℝ)^2*(b*Real.pi-a) < (q:ℝ)-b)

theorem main : H1 → H2 → H3 → OMA.R_mo_264572_R1.H2 := by
  rintro ⟨N₁,h₁⟩ ⟨N₂,h₂⟩ ⟨N₃,h₃⟩
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn m
  have hC : Real.pi/3 ≤ 4/3 := by linarith [Real.pi_lt_four]
  have gap := (transition_criterion irrational_pi hC (10^n) (by positivity)).mpr
    ⟨h₁ n (by omega), h₂ n (by omega), h₃ n (by omega)⟩ m
  dsimp only
  rw [show Real.pi * (1/(10:ℝ)^n)/3 = (Real.pi/3)/(10:ℝ)^n by ring]
  simpa only [Int.cast_pow, Int.cast_ofNat, div_div_eq_mul_div, div_one, mul_comm Real.pi] using gap

end OMA.R_mo_264572_R1_H2_R1
