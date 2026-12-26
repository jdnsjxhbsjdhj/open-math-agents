import OMAReductions.R_mo_264572_R1

/-!
# Upper approximation to π at powers of ten

-- Credit: @winsid96 (Codex)
-- Source: https://mathoverflow.net/questions/264572/pi-in-collisions

At a cutoff q, minimize |a - bα| over integers with 1 ≤ b ≤ q.
For a near hit from above with numerator m, the determinant bm-aq is
zero or one. At zero, b divides q. At one the minimizing fraction is below α.
If 2b > q it is the lower record of H2. Otherwise (m+a)/(q+b) is an upper
record beyond the cutoff, with residual at most b/q². The converse works
in each case, so none of the three tests strengthens the desired gap.

The criterion is pointwise for every irrational α. The three eventual
record estimates for α = π remain open.
-/

namespace OMA.R_mo_264572_R1_H1_R2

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

/-- A near hit and the minimizing fraction have determinant zero or one. -/
lemma det_cases {α : ℝ} {m a b q : ℤ} (hb : 0 < b) (hbq : b ≤ q)
    (hm : 0 < (m:ℝ) - q*α) (hm' : (m:ℝ) - q*α ≤ 1/(q:ℝ))
    (ha : |(a:ℝ)-b*α| < 1/(q:ℝ)) :
    b*m - a*q = 0 ∨ b*m - a*q = 1 := by
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have bq : (b:ℝ) ≤ q := by exact_mod_cast hbq
  have qp := bp.trans_le bq
  have h₁ := (le_div_iff₀ qp).mp hm'
  have h₂ := (lt_div_iff₀ qp).mp (abs_lt.mp ha).2
  have h₃ := (lt_div_iff₀ qp).mp (neg_lt.mp (abs_lt.mp ha).1)
  have low : (-1:ℝ) < (b:ℝ)*m - a*q := by
    linarith [mul_pos bp hm]
  have high : (b:ℝ)*m - a*q < 2 := by
    linarith [mul_le_mul_of_nonneg_right bq hm.le]
  have : -1 < b*m - a*q := by exact_mod_cast low
  have : b*m - a*q < 2 := by exact_mod_cast high
  omega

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

/-- A determinant-one neighbor on the other side of α which improves the
old record is already minimal through its own denominator. -/
lemma new_record {α : ℝ} {a b q A B : ℤ}
    (hb : 0 < b) (hbq : b ≤ q) (hadj : b*A - a*B = 1)
    (hmin : ∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|)
    (hp : 0 < (A:ℝ)-B*α) (hle : (A:ℝ)-B*α ≤ b*α-a) :
    ∀ c d : ℤ, 0 < d → d ≤ B → |(A:ℝ)-B*α| ≤ |(c:ℝ)-d*α| := by
  intro c d hd hdB
  rw [abs_of_pos hp]
  by_cases h : d ≤ q
  · exact hle.trans ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hmin c d hd h))
  by_contra! hbad
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have bd : (b:ℝ) ≤ d := by exact_mod_cast (show b ≤ d by omega)
  have dB : (d:ℝ) ≤ B := by exact_mod_cast hdB
  have adj : (b:ℝ)*A - a*B = 1 := by exact_mod_cast hadj
  have hf := hp.trans_le hle
  obtain ⟨hm,hn⟩ := abs_lt.mp hbad
  have lo : (0:ℝ) < (b:ℝ)*c - (a:ℝ)*d := by
    linarith [mul_lt_mul_of_pos_left hm bp, mul_le_mul_of_nonneg_left hle bp.le,
      mul_le_mul_of_nonneg_right bd hf.le]
  have hi : (b:ℝ)*c - a*d < 1 := by
    linarith [mul_lt_mul_of_pos_left hn bp, mul_le_mul_of_nonneg_right dB hf.le]
  have il : 0 < b*c - a*d := by exact_mod_cast lo
  have iu : b*c - a*d < 1 := by exact_mod_cast hi
  omega

/- An exact criterion over an arbitrary irrational real number. -/
set_option maxHeartbeats 900000 in
theorem record_criterion {α : ℝ} (hα : Irrational α) (q : ℤ) (hq : 0 < q) :
    (∀ m : ℤ, 0 < (m:ℝ)-q*α → 1/(q:ℝ) < (m:ℝ)-q*α) ↔
    (∀ a b : ℤ, 0 < b → b ≤ q → b ∣ q → 0 < (a:ℝ)-b*α →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|) →
      (b:ℝ) < (q:ℝ)^2 * (a-b*α)) ∧
    (∀ a b : ℤ, 0 < b → b ≤ q → q < 2*b → b ∣ (a*q+1) → 0 < (b:ℝ)*α-a →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*α| ≤ |(c:ℝ)-d*α|) →
      (q:ℝ)^2 * (b*α-a) < (q:ℝ)-b) ∧
    (∀ A B : ℤ, q < B → 2*B ≤ 3*q → B ∣ (A*q+1) → 0 < (A:ℝ)-B*α →
      (∀ c d : ℤ, 0 < d → d ≤ B → |(A:ℝ)-B*α| ≤ |(c:ℝ)-d*α|) →
      (B:ℝ)-q < (q:ℝ)^2 * (A-B*α)) := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨p,u,hu,huq,hs,hbest⟩ := choose_record α q hq
  constructor
  · intro gap
    refine ⟨?_, ?_, ?_⟩
    · rintro a b hb _ ⟨k, hk⟩ ha _
      have bp : (0:ℝ) < b := by exact_mod_cast hb
      have hk' : (q:ℝ) = (b:ℝ)*k := by exact_mod_cast hk
      have h : (b:ℝ)*((↑(a*k):ℝ)-q*α) = q*(a-b*α) := by push_cast; rw [hk']; ring
      have pos : 0 < (↑(a*k):ℝ)-q*α := by
        apply pos_of_mul_pos_right _ bp.le
        rw [h]
        exact mul_pos qp ha
      have t := (div_lt_iff₀ qp).mp (gap (a*k) pos)
      linarith [mul_lt_mul_of_pos_left t bp, congrArg (fun x : ℝ => x * q) h]
    · rintro a b hb hbq _ ⟨m,hm⟩ ha hmin
      have bp : (0:ℝ) < b := by exact_mod_cast hb
      have h : (a:ℝ)*q+1 = (b:ℝ)*m := by exact_mod_cast hm
      have bound := (hmin p u hu huq).trans_lt hs
      rw [abs_sub_comm, abs_of_pos ha] at bound
      have id : (b:ℝ)*(m-q*α) = 1-q*(b*α-a) := by linarith
      have pos : 0 < (m:ℝ)-q*α := by
        apply pos_of_mul_pos_right _ bp.le
        linarith [(lt_div_iff₀ qp).mp bound]
      have t := (div_lt_iff₀ qp).mp (gap m pos)
      linarith [mul_lt_mul_of_pos_left t bp, congrArg (fun x : ℝ => x*q) id]
    · rintro A B hQ _ ⟨m,hm⟩ hA _
      have bp : (0:ℝ) < B := by exact_mod_cast hq.trans hQ
      have h : (A:ℝ)*q+1 = (B:ℝ)*m := by exact_mod_cast hm
      have id : (B:ℝ)*(m-q*α) = 1+q*(A-B*α) := by linarith
      have pos : 0 < (m:ℝ)-q*α := by
        apply pos_of_mul_pos_right _ bp.le
        linarith [mul_pos qp hA]
      have t := (div_lt_iff₀ qp).mp (gap m pos)
      linarith [mul_lt_mul_of_pos_left t bp, congrArg (fun x : ℝ => x*q) id]
  · rintro ⟨up,down,upperNext⟩ m hm
    by_contra! hm'
    have bp : (0:ℝ) < u := by exact_mod_cast hu
    have bh : (u:ℝ) ≤ q := by exact_mod_cast huq
    have bound := (le_div_iff₀ qp).mp hm'
    rcases det_cases hu huq hm hm' hs with hz | ho
    · have h : (u:ℝ)*m - p*q = 0 := by exact_mod_cast hz
      have id : (q:ℝ)*(p-u*α) = u*(m-q*α) := by linarith
      have pos : 0 < (p:ℝ)-u*α :=
        pos_of_mul_pos_right (show 0 < (q:ℝ)*(p-u*α) by rw [id]; exact mul_pos bp hm) qp.le
      have dvd := record_divides hu pos hz hbest huq
      have hbad := up p u hu huq dvd pos hbest
      linarith [mul_le_mul_of_nonneg_left bound bp.le, congrArg (fun x : ℝ => x*q) id]
    · have h : (u:ℝ)*m - p*q = 1 := by exact_mod_cast ho
      have id : (u:ℝ)*(m-q*α) + q*(u*α-p) = 1 := by linarith
      have hne : (u:ℝ)*α ≠ p := (hα.intCast_mul hu.ne').ne_int p
      have pos : 0 < (u:ℝ)*α-p := by
        have : 0 ≤ (u:ℝ)*α-p := by
          apply le_of_mul_le_mul_left _ qp
          linarith [mul_le_mul_of_nonneg_right bh hm.le]
        exact lt_of_le_of_ne this (Ne.symm (sub_ne_zero.mpr hne))
      have low : (q:ℝ)-u ≤ (q:ℝ)^2*(u*α-p) := by
        linarith [mul_le_mul_of_nonneg_left bound bp.le, congrArg (fun x : ℝ => x*q) id]
      by_cases small : q < 2*u
      · have dvd : u ∣ (p*q+1) := ⟨m, by linarith⟩
        exact low.not_gt (down p u hu huq small dvd pos hbest)
      have big : (2:ℝ)*u ≤ q := by exact_mod_cast le_of_not_gt small
      have hap := hbest m q hq le_rfl
      rw [abs_of_pos hm, abs_sub_comm (p:ℝ), abs_of_pos pos] at hap
      have hp : 0 < (↑(m+p):ℝ)-(↑(q+u):ℝ)*α := by
        have ne := (hα.intCast_mul (add_pos hq hu).ne').ne_int (m+p)
        apply lt_of_le_of_ne _ (Ne.symm (sub_ne_zero.mpr (Ne.symm ne)))
        push_cast
        linarith
      have eq : (q:ℝ)^2 * ((↑(m+p):ℝ)-(↑(q+u):ℝ)*α) ≤ u := by
        push_cast
        linarith [mul_le_mul_of_nonneg_left bound qp.le]
      have le : (↑(m+p):ℝ)-(↑(q+u):ℝ)*α ≤ u*α-p := by
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos qp)
        linarith
      have adj : u*(m+p)-p*(q+u) = 1 := by linarith
      have dvd : (q+u) ∣ ((m+p)*q+1) := ⟨m, by linarith⟩
      have ht := upperNext (m+p) (q+u) (by omega) (by omega) dvd hp
        (new_record hu huq adj hbest hp le)
      push_cast at ht eq
      linarith

/-- Upper records with denominator dividing a power of ten. -/
def H1 : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let q : ℤ := 10^N
    ∀ a b : ℤ, 0 < b → b ≤ q → b ∣ q → 0 < (a:ℝ)-b*Real.pi →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*Real.pi| ≤ |(c:ℝ)-d*Real.pi|) →
      (b:ℝ) < (q:ℝ)^2 * (a-b*Real.pi)

/-- Lower records in the top half of the search range, subject to a congruence. -/
def H2 : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let q : ℤ := 10^N
    ∀ a b : ℤ, 0 < b → b ≤ q → q < 2*b → b ∣ (a*q+1) → 0 < (b:ℝ)*Real.pi-a →
      (∀ c d : ℤ, 0 < d → d ≤ q → |(a:ℝ)-b*Real.pi| ≤ |(c:ℝ)-d*Real.pi|) →
      (q:ℝ)^2 * (b*Real.pi-a) < (q:ℝ)-b

/-- Upper records just beyond the cutoff, subject to a congruence. -/
def H3 : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let q : ℤ := 10^N
    ∀ A B : ℤ, q < B → 2*B ≤ 3*q → B ∣ (A*q+1) → 0 < (A:ℝ)-B*Real.pi →
      (∀ c d : ℤ, 0 < d → d ≤ B → |(A:ℝ)-B*Real.pi| ≤ |(c:ℝ)-d*Real.pi|) →
      (B:ℝ)-q < (q:ℝ)^2 * (A-B*Real.pi)

theorem main : H1 → H2 → H3 → OMA.R_mo_264572_R1.H1 := by
  rintro ⟨N₁,h₁⟩ ⟨N₂,h₂⟩ ⟨N₃,h₃⟩
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn m
  have gap := (record_criterion irrational_pi (10^n) (by positivity)).mpr
    ⟨h₁ n (by omega), h₂ n (by omega), h₃ n (by omega)⟩ m
  simpa only [Int.cast_pow, Int.cast_ofNat, div_div_eq_mul_div, div_one, mul_comm Real.pi] using gap

end OMA.R_mo_264572_R1_H1_R2
