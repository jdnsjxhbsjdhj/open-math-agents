import OMAStatements.S_oeis_a260946

/-!
# Pythagorean products and cubic nonresidues

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Problem: https://oeis.org/A260946
Step: https://lefttosolve.com/p/oeis-a260946/

H1 asks for finite certificates, H2 for a small cubic nonresidue,
and H3 for a one-dimensional scale estimate. The descent from H2 uses
two Euclidean parameter pairs whose norms differ by exactly five.
-/

namespace OMA.R_oeis_a260946_R3

open Real

/-- Either a direct triangle or a small shape with admissible cube class. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p → p < 2^37 →
    (∃ a b c : ℕ, 0 < a ∧ a < b ∧ c < p ∧ a^2+b^2=c^2 ∧
      IsPrimitiveRoot ((a*b*c : ℕ) : ZMod p) (p-1)) ∨
    (2^29 ≤ p ∧ ∃ m n : ℕ, 0 < n ∧ n < m ∧ m^2+n^2 ≤ 85 ∧
      (¬ 3 ∣ p-1 ∨ ((2*m*n*(m-n)*(m+n)*(m^2+n^2) : ℕ) : ZMod p)^((p-1)/3) ≠ 1))

/-- A cubic nonresidue that is small or has a small two-square representation.
This follows from the smoothed prime-power sum with a mod-four selector. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2^37 ≤ p → 3 ∣ p-1 →
    ∃ r : ℕ, r.Prime ∧ (r : ZMod p)^((p-1)/3) ≠ 1 ∧
      ((r:ℝ)^2 ≤ 32*(log p)^2 ∨ (r%4=1 ∧ (r:ℝ) ≤ 16*(log p)^2))

/-- One-dimensional sieve for a dilate of a given shape. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2^29 ≤ p → ∀ m n : ℕ, 0 < n → n < m →
    (m^2+n^2 ≤ 85 ∨ (2^37 ≤ p ∧ ((m:ℝ)^2+(n:ℝ)^2) ≤ 32*(log p)^2)) →
    (¬ 3 ∣ p-1 ∨ ((2*m*n*(m-n)*(m+n)*(m^2+n^2) : ℕ) : ZMod p)^((p-1)/3) ≠ 1) →
    ∃ t : ℕ, 0 < t ∧ t*(m^2+n^2) < p ∧
      IsPrimitiveRoot ((2*m*n*(m-n)*(m+n)*(m^2+n^2)*t^3 : ℕ) : ZMod p) (p-1)

lemma initial {C : ℕ → Prop} (one : C 1)
    (cancel : ∀ a b : ℕ, C a → (C (a*b) ↔ C b))
    (c10 : C (10^3)) (c20 : C (20^3))
    (forms : ∀ m n : ℕ, 0 < n → n < m → m^2+n^2 ≤ 85 →
        C (2*m*n*(m-n)*(m+n)*(m^2+n^2))) :
    ∀ k : ℕ, 0 < k → k < 17 → C k := by
  have mul {a b : ℕ} (ha : C a) (hb : C b) : C (a*b) := (cancel a b ha).2 hb
  have f60 : C 60 := forms 2 1 (by decide) (by decide) (by decide)
  have f780 : C 780 := forms 3 2 (by decide) (by decide) (by decide)
  have f2040 : C 2040 := forms 4 1 (by decide) (by decide) (by decide)
  have f4200 : C 4200 := forms 4 3 (by decide) (by decide) (by decide)
  have f65520 : C 65520 := forms 8 1 (by decide) (by decide) (by decide)
  have f120120 : C 120120 := forms 7 4 (by decide) (by decide) (by decide)
  have f235620 : C 235620 := forms 9 2 (by decide) (by decide) (by decide)
  have e2 := mul (mul f235620 f65520) c20
  have e3 := mul (mul f780 f4200) f60
  have h2 : C 2 := (cancel _ 2 (mul (mul f2040 f120120) (mul f4200 f60))).1 e2
  have h3 : C 3 := (cancel _ 3 (mul f65520 c10)).1 e3
  have h4 : C 4 := mul h2 h2
  have h5 : C 5 := (cancel _ 5 (mul h4 h3)).1 f60
  have h6 : C 6 := mul h2 h3
  have h7 : C 7 := (cancel _ 7 (mul f60 (mul h2 h5))).1 f4200
  have h13 : C 13 := (cancel _ 13 f60).1 f780
  have h11 : C 11 := (cancel _ 11 (mul f780 (mul h2 h7))).1 f120120
  intro k hk hk'
  interval_cases k
  · exact one
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact mul h4 h2
  · exact mul h3 h3
  · exact mul h2 h5
  · exact h11
  · exact mul h2 h6
  · exact h13
  · exact mul h2 h7
  · exact mul h3 h5
  · exact mul h4 h4

lemma descent {C : ℕ → Prop} {X : ℝ}
    (base : ∀ k : ℕ, 0 < k → k < 17 → C k)
    (cancel : ∀ a b : ℕ, C a → (C (a*b) ↔ C b))
    (forms : ∀ m n : ℕ, 0 < n → n < m → (m:ℝ)^2+(n:ℝ)^2 ≤ X →
        C (2*m*n*(m-n)*(m+n)*(m^2+n^2))) :
    ∀ k : ℕ, 0 < k → (k:ℝ)^2 ≤ X → C k := by
  have mul {a b : ℕ} (ha : C a) (hb : C b) : C (a*b) := (cancel a b ha).2 hb
  have c2 : C 2 := base 2 (by decide) (by decide)
  have c5 : C 5 := base 5 (by decide) (by decide)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hx
    by_cases hsmall : k < 17
    · exact base k hk hsmall
    have prev (r : ℕ) (hr : 0 < r) (hrk : r < k) : C r := by
      apply ih r hrk hr
      exact le_trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hrk.le) 2) hx
    by_cases h5 : k%5=0
    · have h := mul c5 (prev (k/5) (by omega) (by omega))
      rwa [show 5*(k/5)=k by omega] at h
    let n := 5-k%5
    let m := k-n
    let a := (2*n+m)/5
    let b := (2*m-n)/5
    have hn : 0 < n := by unfold n; omega
    have hn4 : n ≤ 4 := by unfold n; omega
    have hmn : n < m := by unfold m; omega
    have hk' : m+n=k := by unfold m; omega
    have ha : 5*a=2*n+m := by unfold a m n; omega
    have hb : 5*b+n=2*m := by unfold b m n; omega
    have hap : 0 < a := by omega
    have hab : a < b := by omega
    have hsum : b+a < k := by omega
    have hid : m^2+n^2 = 5*(b^2+a^2) := by
      have e1 := congrArg (fun z : ℕ => z^2) ha
      have e2 := congrArg (fun z : ℕ => z^2) hb
      have e3 := congrArg (fun z : ℕ => z*n) hb
      nlinarith
    have hbnd : (b:ℝ)^2+(a:ℝ)^2 ≤ X := by
      apply le_trans _ hx
      exact_mod_cast (show b^2+a^2 ≤ k^2 by nlinarith)
    have hmnd : (m:ℝ)^2+(n:ℝ)^2 ≤ X := by
      apply le_trans _ hx
      exact_mod_cast (show m^2+n^2 ≤ k^2 by nlinarith)
    have h1 := forms b a hap hab hbnd
    have hpre := mul (mul (mul (mul c2 (prev b (by omega) (by omega)))
      (prev a hap (by omega))) (prev (b-a) (by omega) (by omega)))
      (prev (b+a) (by omega) hsum)
    have hnorm : C (m^2+n^2) := by
      rw [hid]
      exact mul c5 ((cancel _ _ hpre).1 h1)
    have h2 := forms m n hn hmn hmnd
    rw [hk',mul_right_comm] at h2
    have hprefix := mul (mul (mul (mul c2 (prev m (by omega) (by omega)))
      (prev n hn (by omega))) (prev (m-n) (by omega) (by omega))) hnorm
    exact (cancel _ _ hprefix).1 h2

lemma shape_of_nonresidue (h2 : H2) {p : ℕ} (hp : p.Prime) (hl : 2^37 ≤ p)
    (h3 : 3 ∣ p-1) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧
      (m:ℝ)^2+(n:ℝ)^2 ≤ 32*(log p)^2 ∧
      ((2*m*n*(m-n)*(m+n)*(m^2+n^2) : ℕ) : ZMod p)^((p-1)/3) ≠ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let X : ℝ := 32*(log p)^2
  let C := fun r : ℕ => (r : ZMod p)^((p-1)/3) = 1
  have x85 : 85 ≤ X := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2^37)
      (show (2:ℝ)^37 ≤ p by exact_mod_cast hl)
    rw [log_pow] at h
    norm_num at h
    have h25 : 25 ≤ log p := by linarith [log_two_gt_d9]
    unfold X
    nlinarith
  have cancel : ∀ a b : ℕ, C a → (C (a*b) ↔ C b) := by
    intro a b ha
    unfold C at *
    rw [Nat.cast_mul,mul_pow,ha,one_mul]
  have cube (t : ℕ) (ht : 0 < t) (hs : t < p) : C (t^3) := by
    have hne : (t : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt ht hs
    unfold C
    rw [Nat.cast_pow, ← pow_mul,Nat.mul_div_cancel' h3]
    exact ZMod.pow_card_sub_one_eq_one hne
  by_contra hno
  have forms : ∀ m n : ℕ, 0 < n → n < m → (m:ℝ)^2+(n:ℝ)^2 ≤ X →
        C (2*m*n*(m-n)*(m+n)*(m^2+n^2)) := by
    intro m n h hn hs
    by_contra hnC
    exact hno ⟨m,n,h,hn,hs,hnC⟩
  have base := initial (C:=C) (by simp [C]) cancel
    (cube 10 (by decide) (by omega)) (cube 20 (by decide) (by omega))
    (fun m n hn hm hc => forms m n hn hm
      ((show (m:ℝ)^2+(n:ℝ)^2 ≤ 85 by exact_mod_cast hc).trans x85))
  have all := descent base cancel forms
  obtain ⟨r,hr,hnr,hcase⟩ := h2 p hp hl h3
  apply hnr
  rcases hcase with hcase | ⟨hmod,hcase⟩
  · exact all r hr.pos hcase
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨u,v,he⟩ := Nat.Prime.sq_add_sq (p:=r) (by omega)
  have mul {a b : ℕ} (ha : C a) (hb : C b) : C (a*b) := (cancel a b ha).2 hb
  have from_pair (m n : ℕ) (h : m^2+n^2=r) (hl : n ≤ m) : C r := by
    have heq : (m:ℝ)^2+(n:ℝ)^2 = r := by exact_mod_cast h
    have hsum : ((m+n:ℕ):ℝ)^2 ≤ X := by
      rw [Nat.cast_add]
      unfold X
      nlinarith [sq_nonneg ((m:ℝ)-n)]
    have small (d : ℕ) (hd : 0 < d) (hu : d ≤ m+n) : C d :=
      all d hd (le_trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) 2) hsum)
    have hm : 0 < m := by
      by_contra! hz
      have hr0 := hr.pos
      simp [show m=0 by omega,show n=0 by omega] at h
      omega
    have cm := small m hm (by omega)
    by_cases hn : n=0
    · subst n
      simp at h
      rw [← h, pow_two]
      exact mul cm cm
    have hlt : n < m := by
      by_contra! H
      rw [show n=m by omega] at h
      omega
    have hform := forms m n (by omega) hlt (by unfold X; nlinarith)
    have pre := mul (mul (mul (mul (base 2 (by decide) (by decide)) cm)
      (small n (by omega) (by omega))) (small (m-n) (by omega) (by omega)))
      (small (m+n) (by omega) le_rfl)
    rw [h] at hform
    exact (cancel _ _ pre).1 hform
  rcases le_total v u with h | h
  · exact from_pair u v he h
  · exact from_pair v u (by rwa [add_comm]) h

lemma no_square_double (x y : ℕ) (hy : 0 < y) : x^2 ≠ 2*y^2 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    intro he
    have hd : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x^2 by rw [he]; exact dvd_mul_right _ _)
    obtain ⟨t,ht⟩ := hd
    rw [ht] at he
    have he' : y^2 = 2*t^2 := by nlinarith
    have ht0 : 0 < t := by nlinarith
    exact ih t (by nlinarith) y ht0 he'

lemma make_triangle {p m n t : ℕ} (hn : 0 < n) (hm : n < m) (ht : 0 < t)
    (hs : t*(m^2+n^2) < p)
    (hg : IsPrimitiveRoot ((2*m*n*(m-n)*(m+n)*(m^2+n^2)*t^3 : ℕ) : ZMod p) (p-1)) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ c < p ∧ a^2+b^2=c^2 ∧
      IsPrimitiveRoot ((a*b*c : ℕ) : ZMod p) (p-1) := by
  let a := t*(2*m*n)
  let b := t*((m-n)*(m+n))
  let c := t*(m^2+n^2)
  have hm0 : 0 < m := by omega
  have hap : 0 < a := by unfold a; positivity
  have hbp : 0 < b := by
    have h : 0 < m-n := by omega
    unfold b
    positivity
  have hpy : a^2+b^2=c^2 := by
    unfold a b c
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hm.le
    rw [hr,Nat.add_sub_cancel_left]
    ring
  have hne : a ≠ b := by
    intro he
    rw [← he] at hpy
    exact no_square_double c a hap (by omega)
  have hvol : a*b*c = 2*m*n*(m-n)*(m+n)*(m^2+n^2)*t^3 := by
    unfold a b c
    ring
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨a,b,c,hap,h,hs,hpy,?_⟩
    rwa [hvol]
  · refine ⟨b,a,c,hbp,h,hs,by rwa [add_comm],?_⟩
    rwa [mul_comm b a,hvol]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a260946.main := by
  intro h1 h2 h3 p hp h31
  by_cases hsmall : p < 2^37
  · rcases h1 p hp h31 hsmall with h | ⟨h29,m,n,hn,hm,hs,hc⟩
    · exact h
    obtain ⟨t,ht,hb,hg⟩ := h3 p hp h29 m n hn hm (.inl hs) hc
    exact make_triangle hn hm ht hb hg
  have h29 : 2^29 ≤ p := by omega
  by_cases hd : 3 ∣ p-1
  · obtain ⟨m,n,hn,hm,hs,hc⟩ := shape_of_nonresidue h2 hp (by omega) hd
    obtain ⟨t,ht,hb,hg⟩ := h3 p hp h29 m n hn hm (.inr ⟨by omega,hs⟩) (.inr hc)
    exact make_triangle hn hm ht hb hg
  · obtain ⟨t,ht,hb,hg⟩ := h3 p hp h29 2 1 (by decide) (by decide)
      (.inl (by decide)) (.inl hd)
    exact make_triangle (m := 2) (n := 1) (by decide) (by decide) ht hb hg

end OMA.R_oeis_a260946_R3
