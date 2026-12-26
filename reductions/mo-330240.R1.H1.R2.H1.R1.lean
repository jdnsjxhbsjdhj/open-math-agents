import OMAReductions.R_mo_330240_R1_H1_R2

-- Reduction mo-330240.R1.H1.R2.H1.R1 of step mo-330240.R1.H1.R2.H1
-- Credit: @winsid96

namespace OMA.R_mo_330240_R1_H1_R2_H1_R1

open Polynomial OMA.S_mo_330240

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/602a359277cbea9e8b1535fa5bc31043dcda33dc/reductions/mo-330240.R1.lean (via LTS Wiki)
private lemma two_zero : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

-- In characteristic two, the cross terms cancel when the step is doubled.
private lemma double_step (f : ℕ → (ZMod 2)[X]) (u v w : (ZMod 2)[X])
    (h : ∀ n, f (n+4) = u*f n + v*f (n+1) + w*f (n+2)) (n : ℕ) :
    f (n+8) = u^2*f n + v^2*f (n+2) + w^2*f (n+4) := by
  calc
    f (n+8) = u * f (n+4) + v * f (n+5) + w * f (n+6) := h (n+4)
    _ = _ := by
      conv_lhs =>
        rw [h n, h (n+1), h (n+2)]
      ring_nf
      simp [two_zero]

private lemma leap8 (n : ℕ) :
    A (n+8) = X^8*A n + X^4*A (n+2) + X^2*A (n+4) := by
  have h := double_step A (X^4) (X^2) X (fun _ => rfl) n
  simpa only [← pow_mul] using h

-- Decimation at the even indices, before completing the square.
private lemma even_step (n : ℕ) :
    A (2*n) = A (n+1)^2 + (X^2+X)*A n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => norm_num [A] <;> ring_nf <;> grind only [two_zero]
    | n+4 =>
      have h := leap8 (2*n)
      rw [show 2*n+2=2*(n+1) by omega, show 2*n+4=2*(n+2) by omega,
        show 2*n+8=2*(n+4) by omega] at h
      rw [h, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega),
        show n+4+1=(n+1)+4 by omega, show A (n+1+4) = X^4*A (n+1) + X^2*A (n+1+1) + X*A (n+1+2) by rfl,
        show A (n+4) = X^4*A n + X^2*A (n+1) + X*A (n+2) by rfl]
      simp only [add_pow_char, mul_pow]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a0ec2ff13a68b84da8b449e80c37321eb8cb3c3/reductions/mo-330240.R1.H1.R2.lean
-- The odd subsequence obeys the same doubled recurrence as the even one.
private lemma odd_step (n : ℕ) :
    A (2*n+1) = X * A (n+1)^2 + X^3 * A n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => norm_num [A] <;> ring_nf <;> grind only [two_zero]
    | n+4 =>
      have h := leap8 (2*n+1)
      rw [show 2*n+1+2=2*(n+1)+1 by omega,
        show 2*n+1+4=2*(n+2)+1 by omega,
        show 2*n+1+8=2*(n+4)+1 by omega] at h
      rw [h, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega),
        show n+4+1=(n+1)+4 by omega,
        show A (n+1+4) = X^4*A (n+1) + X^2*A (n+1+1) + X*A (n+1+2) by rfl,
        show A (n+4) = X^4*A n + X^2*A (n+1) + X*A (n+2) by rfl]
      simp only [add_pow_char, mul_pow]
      ring

/-- The even subsequence of the companion consists of shifted squares. -/
theorem B_even (n : ℕ) : A (2*n+1) + X*A (2*n) = (X * A n)^2 := by
  rw [odd_step, even_step, mul_pow]
  ring_nf
  simp [two_zero]

theorem B_odd (n : ℕ) :
    A (2*n+1+1) + X*A (2*n+1) = (A (n+2)+X^2*A n)^2 + X*A (n+1)^2 := by
  rw [show 2*n+1+1=2*(n+1) by omega,even_step,odd_step]
  simp only [add_pow_char,mul_pow]
  ring_nf
  simp [two_zero]

-- A row (u,v) records the polynomial u²+Xv² in the first coordinate.
set_option maxHeartbeats 1100000 in
lemma lift_pair (W : Submodule (ZMod 2) ((ZMod 2)[X] × (ZMod 2)[X]))
    (hw : ∀ n : ℕ, (A (n+1)+X*A n,A n) ∈ W)
    (p : (ZMod 2)[X] × (ZMod 2)[X]) (h : p ∈ Submodule.span (ZMod 2)
    (Set.range (fun n : ℕ => (X * A n, (0 : (ZMod 2)[X]))) ∪
      Set.range (fun n : ℕ => (A (n+2)+X^2*A n,A (n+1))))) :
    ∃ b : (ZMod 2)[X], (p.1^2 + X*p.2^2,b) ∈ W := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n,rfl⟩|⟨n,rfl⟩
    · refine ⟨A (2*n),?_⟩
      change ((X*A n)^2 + X*(0 : (ZMod 2)[X])^2, A (2*n)) ∈ W
      rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,← B_even]
      exact hw _
    · refine ⟨A (2*n+1),?_⟩
      change ((A (n+2)+X^2*A n)^2 + X*A (n+1)^2, A (2*n+1)) ∈ W
      rw [← B_odd]
      exact hw _
  | zero => exact ⟨0,by simp; exact W.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    change ((x.1+y.1)^2 + X*(x.2+y.2)^2, a+b) ∈ W
    rw [add_pow_char,add_pow_char,mul_add,add_add_add_comm]
    exact W.add_mem ha hb
  | smul a x _ hx =>
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl|rfl
    · exact ⟨0,by simp; exact W.zero_mem⟩
    · simpa only [one_smul] using hx

theorem rec4 (n : ℕ) :
    A (n+4) = X^4*A n + X^2*A (n+1) + X*A (n+2) := by rfl

theorem A_bound (n : ℕ) : (A n).natDegree ≤ n-2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [A] <;> ring_nf <;> simp [two_zero]
    | n+6 =>
      rw [rec4 (n+2)]
      have a₁ := ih (n+2) (by omega)
      have a₂ := ih (n+2+1) (by omega)
      have a₃ := ih (n+2+2) (by omega)
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          omega
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          omega
      · apply natDegree_mul_le.trans
        rw [natDegree_X]
        omega

/-- The two apparent terms of degree n+10 cancel at step 16. -/
theorem step16 (n : ℕ) :
    A (n+16) = X^16*A n + (X^6*A (n+5) + X^5*A (n+6)) := by
  have h := double_step (fun j => A (n+j*2)) (X^8) (X^4) (X^2) (by
    intro j
    simpa only [Nat.add_mul,← Nat.add_assoc] using leap8 (n+j*2)) 0
  have h16 : A (n+16) = X^16*A n + X^8*A (n+4) + X^4*A (n+8) := by
    simpa only [← pow_mul,Nat.zero_mul,Nat.add_zero] using h
  rw [h16,rec4 (n+4)]
  ring_nf
  simp [two_zero]

-- Frobenius squares the shift relation, including its two offsets.
lemma double_shift (a b c : (ZMod 2)[X]) (r s t : ℕ)
    (h : ∀ n : ℕ, A (n+r) = a*A n + (b*A (n+s) + c*A (n+t))) (n : ℕ) :
    A (n+r*2) = a^2*A n + (b^2*A (n+s*2) + c^2*A (n+t*2)) := by
  rw [show n+r*2=n+r+r by omega,h (n+r),
    show n+r+s=n+s+r by omega,show n+r+t=n+t+r by omega,
    h n,h (n+s),h (n+t),show n+s+s=n+s*2 by omega,show n+t+t=n+t*2 by omega,
    show n+t+s=n+s+t by omega]
  ring_nf
  simp [two_zero]

theorem dyadic (j n : ℕ) :
    A (n+16*2^j) = X^(16*2^j)*A n +
      (X^(6*2^j)*A (n+5*2^j) + X^(5*2^j)*A (n+6*2^j)) := by
  induction j generalizing n with
  | zero => simpa using step16 n
  | succ j ih =>
    have h := double_shift (X^(16*2^j)) (X^(6*2^j)) (X^(5*2^j))
      (16*2^j) (5*2^j) (6*2^j) ih n
    simpa only [← pow_mul,pow_succ (2 : ℕ) j,Nat.mul_assoc] using h

lemma dyadic_bound (d i k : ℕ) (hk : 0 < k) (hi : i ≤ d+5*k+1) :
    (X^(6*k)*A (i+5*k) + X^(5*k)*A (i+6*k)).natDegree ≤ d+16*k-1 := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have := A_bound (i+5*k)
    omega
  · apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have := A_bound (i+6*k)
    omega

/-- A relation among the first d+5k+2 inputs gives a relation at the
next degree in the progression modulo 16k, for every power k of two. -/
lemma translate (d j : ℕ) (p : (ZMod 2)[X])
    (mem : p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ d+5*2^j+1, A i = v}) :
    ∃ e : (ZMod 2)[X], e.natDegree ≤ d+16*2^j-1 ∧
      X^(16*2^j)*p + e ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ d+16*2^j+5*2^j+1, A i = v} := by
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    refine ⟨_,dyadic_bound d i (2^j) (by exact Nat.pow_pos (by decide)) hi,?_⟩
    rw [← dyadic]
    exact Submodule.subset_span ⟨i+16*2^j,by omega,rfl⟩
  | zero => exact ⟨0,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb,mb⟩ := hx
    obtain ⟨c,hc,mc⟩ := hy
    refine ⟨b+c,natDegree_add_le_of_degree_le hb hc,?_⟩
    rw [mul_add,add_add_add_comm]
    exact Submodule.add_mem _ mb mc
  | smul a x _ hx =>
    have ha : a = 0 ∨ a = 1 := by revert a;decide
    rcases ha with rfl|rfl
    · exact ⟨0,by simp,by simp⟩
    · simpa only [one_smul] using hx

lemma propagate (d j : ℕ)
    (h : ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = d ∧
      p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ d+5*2^j+1, A i = v}) :
    ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = d+16*2^j ∧
      p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ d+16*2^j+5*2^j+1, A i = v} := by
  obtain ⟨p,hp,eq,mem⟩ := h
  obtain ⟨e,le,me⟩ := translate d j p mem
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  have gd : (X^(16*2^j)*p+e).natDegree = d+16*2^j := by
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow_mul _ hp,eq]
    rw [natDegree_X_pow_mul _ hp,eq]
    omega
  refine ⟨_,?_,gd,me⟩
  intro hz
  rw [hz,natDegree_zero] at gd
  omega

lemma main_diagonal (d : ℕ) (hd : d % 4 ≤ 1) : (A (d+2)).natDegree = d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 | 1 => norm_num [A]
    | 2 | 3 => omega
    | j+4 =>
      have deg := ih j (by omega) (by omega)
      have pos : A (j+2) ≠ 0 := by
        intro eq
        rw [eq,natDegree_zero] at deg
        subst j
        exact one_ne_zero eq
      have s : (X^2*A (j+3)+X*A (j+4)).natDegree ≤ j+3 := by
        apply natDegree_add_le_of_degree_le
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          have := A_bound (j+3)
          omega
        · apply natDegree_mul_le.trans
          rw [natDegree_X]
          have := A_bound (j+4)
          omega
      rw [rec4 (j+2),add_assoc,natDegree_add_eq_left_of_natDegree_lt,
        natDegree_X_pow_mul 4 pos,deg]
      rw [natDegree_X_pow_mul 4 pos,deg]
      exact Nat.lt_succ_of_le s

set_option maxHeartbeats 1600000 in
lemma four_seeds (d : ℕ) (hd : d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 7) :
    ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = d ∧
      p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ d+6, A i = v} := by
  have mem (i : ℕ) (hi : i ≤ d+6) :
      A i ∈ Submodule.span (ZMod 2) {v | ∃ j ≤ d+6, A j = v} :=
    Submodule.subset_span ⟨i,hi,rfl⟩
  have go (p : (ZMod 2)[X]) (pm : p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ d+6, A i = v})
      (deg : p.natDegree = d) : ∃ f : (ZMod 2)[X], f ≠ 0 ∧ f.natDegree = d ∧
      f ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ d+6, A i = v} := by
    exact ⟨p, fun h => by rw [h,natDegree_zero] at deg;omega,deg,pm⟩
  have h4 : A 4 = X := by norm_num [A]
  have h5 : A 5 = 0 := by norm_num [A]; ring_nf; simp [two_zero]
  have h6 : A 6 = X^4 + X^3 + X^2 := by
    rw [rec4 2,show A (2+2) = X from h4]
    change X^4 * 1 + X^2 * X + X * X = _
    ring
  have h7 : A 7 = X^5 + X^3 := by
    rw [rec4 3,show A (3+1) = X from h4, show A (3+2) = 0 from h5]
    change X^4 * X + X^2 * X + X * 0 = _
    ring
  have h8 : A 8 = X^4 + X^3 := by
    rw [rec4 4,h4,show A (4+1) = 0 from h5,show A (4+2) = X^4+X^3+X^2 from h6]
    ring_nf
    simp [two_zero]
  have h9 : A 9 = X^5 := by
    rw [rec4 5,h5,show A (5+1) = X^4+X^3+X^2 from h6,show A (5+2) = X^5+X^3 from h7]
    ring_nf
    simp [two_zero]
  have h10 : A 10 = X^8 + X^6 + X^4 := by
    rw [rec4 6,h6,show A (6+1) = X^5+X^3 from h7,show A (6+2) = X^4+X^3 from h8]
    ring_nf
    simp [two_zero]
  have h11 : A 11 = X^9 + X^7 + X^5 := by
    rw [rec4 7,h7,show A (7+1) = X^4+X^3 from h8,show A (7+2) = X^5 from h9]
    ring_nf
    simp [two_zero]
  have h12 : A 12 = X^9 + X^8 + X^7 + X^5 := by
    rw [rec4 8,h8,show A (8+1) = X^5 from h9,show A (8+2) = X^8+X^6+X^4 from h10]
    have ht : (3 : (ZMod 2)[X]) = 1 := by
      rw [show (3 : (ZMod 2)[X]) = 2+1 by norm_num,two_zero,zero_add]
    ring_nf
    simp only [ht,mul_one]
  have h13 : A 13 = X^9 := by
    rw [rec4 9,h9,show A (9+1) = X^8+X^6+X^4 from h10,show A (9+2) = X^9+X^7+X^5 from h11]
    ring_nf
    simp [two_zero]
  rcases hd with rfl|rfl|rfl|rfl
  · apply go _ (Submodule.add_mem _ (mem 6 (by decide)) (mem 8 (by decide)))
    rw [show A 6 + A 8 = X^2 by rw [h6,h8];ring_nf;simp [two_zero]]
    exact natDegree_X_pow _
  · apply go _ (Submodule.add_mem _ (mem 7 (by decide)) (mem 9 (by decide)))
    rw [show A 7 + A 9 = X^3 by rw [h7,h9];ring_nf;simp [two_zero]]
    exact natDegree_X_pow _
  · apply go _ (Submodule.add_mem _ (Submodule.add_mem _ (mem 10 (by decide))
      (mem 11 (by decide))) (mem 12 (by decide)))
    rw [show A 10 + A 11 + A 12 = X^6+X^4 by rw [h10,h11,h12];ring_nf;simp [two_zero]]
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    simp
  · apply go _ (Submodule.add_mem _ (mem 11 (by decide)) (mem 13 (by decide)))
    rw [show A 11 + A 13 = X^7+X^5 by rw [h11,h13];ring_nf;simp [two_zero]]
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    simp

/-- Twelve residue classes of leading degrees are accounted for
by the first fourteen inputs and the shift identities. -/
lemma values (d : ℕ) (good : d%4 ≤ 1 ∨ d%16 < 8) :
    ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = d ∧
      p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ d+6, A i = v} := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d%4 ≤ 1
    · have gd := main_diagonal d hd
      refine ⟨A (d+2),?_,gd,Submodule.subset_span ⟨d+2,by omega,rfl⟩⟩
      intro hz
      rw [hz,natDegree_zero] at gd
      subst d
      exact one_ne_zero hz
    by_cases small : d < 16
    · exact four_seeds d (by omega)
    obtain ⟨k,rfl⟩ : ∃ k, d = k+16 := ⟨d-16,by omega⟩
    simpa using propagate k 0 (by simpa using ih k (by omega) (by omega))

/-- Over the two-element field a single nonzero vector in every leading
degree suffices. No control on the lower coefficients is needed. -/
lemma full (S : Submodule (ZMod 2) ((ZMod 2)[X] × (ZMod 2)[X]))
    (h : ∀ d : ℕ, ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = d ∧ (p,0) ∈ S) :
    ∀ q : (ZMod 2)[X], (q,0) ∈ S := by
  have lc (f : (ZMod 2)[X]) (hf : f ≠ 0) : f.leadingCoeff = 1 := by
    have ht : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (ht _).resolve_left (leadingCoeff_ne_zero.mpr hf)
  intro q
  suffices ∀ k : ℕ, ∀ f : (ZMod 2)[X], f.natDegree = k → (f,0) ∈ S from this _ q rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f hdeg
    by_cases hf : f = 0
    · subst f
      exact S.zero_mem
    obtain ⟨p,hp,dp,mp⟩ := h k
    have lt : (f-p).degree < f.degree := degree_sub_lt_left
      (by rw [degree_eq_natDegree hf,degree_eq_natDegree hp,hdeg,dp]) hf
      (by rw [lc f hf,lc p hp])
    by_cases he : f-p = 0
    · rwa [sub_eq_zero.mp he]
    have sm := ih _ ((natDegree_lt_natDegree he lt).trans_eq hdeg) (f-p) rfl
    have both := S.add_mem sm mp
    change (f-p+p,(0 : (ZMod 2)[X])+0) ∈ S at both
    rwa [sub_add_cancel,zero_add] at both

lemma horizontal (S : Submodule (ZMod 2) ((ZMod 2)[X] × (ZMod 2)[X]))
    (hs : ∀ n, (X*A n,0) ∈ S) (m : ℕ) (p : (ZMod 2)[X])
    (hp : p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ m, A i = v}) : (X*p,0) ∈ S := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,_,rfl⟩ := hx
    exact hs i
  | zero => rw [mul_zero]; exact S.zero_mem
  | add x y _ _ hx hy =>
    have h := S.add_mem hx hy
    change (X*x+X*y,(0 : (ZMod 2)[X])+0) ∈ S at h
    rwa [zero_add,← mul_add] at h
  | smul a x _ hx =>
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl|rfl
    · rw [zero_smul,mul_zero]
      exact S.zero_mem
    · rwa [one_smul]

lemma finish (S : Submodule (ZMod 2) ((ZMod 2)[X] × (ZMod 2)[X]))
    (hs : ∀ n, (X*A n,0) ∈ S) (hone : (1,0) ∈ S)
    (h₁ : ∀ d : ℕ, d%16 = 10 ∨ d%16 = 14 →
      (∀ j r : ℕ, d = r+16*2^j → ¬ ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = r ∧
        p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ r+5*2^j+1, A i = v}) →
      ∃ p : (ZMod 2)[X], p.natDegree = d+1 ∧ (p,0) ∈ S)
    (h₂ : ∀ d : ℕ, d%16 = 11 ∨ d%16 = 15 →
      (∀ j r : ℕ, d = r+16*2^j → ¬ ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = r ∧
        p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ r+5*2^j+1, A i = v}) →
      ∃ p : (ZMod 2)[X], p.natDegree = d+1 ∧ (p,0) ∈ S) :
    ∀ q : (ZMod 2)[X], (q,0) ∈ S := by
  apply full S
  intro n
  cases n with
  | zero => exact ⟨1,one_ne_zero,natDegree_one,hone⟩
  | succ d =>
    suffices ∃ p : (ZMod 2)[X], p.natDegree = d+1 ∧ (p,0) ∈ S by
      obtain ⟨p,eq,mp⟩ := this
      exact ⟨p,fun h => by rw [h,natDegree_zero] at eq; omega,eq,mp⟩
    by_cases hd : d%4 ≤ 1 ∨ d%16 < 8
    · obtain ⟨p,hp,eq,mp⟩ := values d hd
      refine ⟨_,?_,horizontal S hs _ _ mp⟩
      rw [natDegree_mul X_ne_zero hp,natDegree_X,eq,add_comm]
    by_cases fails : (∀ j r : ℕ, d = r+16*2^j → ¬ ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = r ∧
      p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ r+5*2^j+1, A i = v})
    · by_cases he : d%2 = 0
      · exact h₁ d (by omega) fails
      · exact h₂ d (by omega) fails
    obtain ⟨j,hj⟩ := not_forall.mp fails
    obtain ⟨r,hr⟩ := not_forall.mp hj
    obtain ⟨eq,hnn⟩ := _root_.not_imp.mp hr
    subst d
    obtain ⟨p,hp,deg,mp⟩ := propagate r j (not_not.mp hnn)
    refine ⟨_,?_,horizontal S hs _ _ mp⟩
    rw [natDegree_mul X_ne_zero hp,natDegree_X,deg,add_comm]

/-- Odd leading degrees still needed after the dyadic shift test. -/
def H1 : Prop := ∀ d : ℕ, d%16 = 10 ∨ d%16 = 14 →
  (∀ j r : ℕ, d = r+16*2^j → ¬ ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = r ∧
      p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ r+5*2^j+1, A i = v}) →
  ∃ p : (ZMod 2)[X], p.natDegree = d+1 ∧ (p,0) ∈ Submodule.span (ZMod 2)
    (Set.range (fun n : ℕ => (X * A n, (0 : (ZMod 2)[X]))) ∪
      Set.range (fun n : ℕ => (A (n+2)+X^2*A n,A (n+1))))

/-- Even leading degrees still needed after the dyadic shift test. -/
def H2 : Prop := ∀ d : ℕ, d%16 = 11 ∨ d%16 = 15 →
  (∀ j r : ℕ, d = r+16*2^j → ¬ ∃ p : (ZMod 2)[X], p ≠ 0 ∧ p.natDegree = r ∧
      p ∈ Submodule.span (ZMod 2) {v | ∃ i ≤ r+5*2^j+1, A i = v}) →
  ∃ p : (ZMod 2)[X], p.natDegree = d+1 ∧ (p,0) ∈ Submodule.span (ZMod 2)
    (Set.range (fun n : ℕ => (X * A n, (0 : (ZMod 2)[X]))) ∪
      Set.range (fun n : ℕ => (A (n+2)+X^2*A n,A (n+1))))

theorem main : H1 → H2 → OMA.R_mo_330240_R1_H1_R2.H1 := by
  intro h₁ h₂ q
  let S := Submodule.span (ZMod 2)
    (Set.range (fun n : ℕ => (X * A n, (0 : (ZMod 2)[X]))) ∪
      Set.range (fun n : ℕ => (A (n+2)+X^2*A n,A (n+1))))
  let W := Submodule.span (ZMod 2) (Set.range fun n : ℕ => (A (n+1)+X*A n,A n))
  have hs (n : ℕ) : (X*A n,0) ∈ S := Submodule.subset_span (Or.inl ⟨n,rfl⟩)
  have hone : (1,0) ∈ S := by
    have t : (A (0+2)+X^2*A 0,A (0+1)) ∈ S := Submodule.subset_span (Or.inr ⟨0,rfl⟩)
    simpa [A] using t
  have hw (n : ℕ) : (A (n+1)+X*A n,A n) ∈ W := Submodule.subset_span ⟨n,rfl⟩
  change ∃ b, (q^2,b) ∈ W
  simpa using lift_pair W hw _ (finish S hs hone h₁ h₂ q)

end OMA.R_mo_330240_R1_H1_R2_H1_R1
