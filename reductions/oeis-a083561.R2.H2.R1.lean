import OMAReductions.R_oeis_a083561_R2

/-!
# Upper path moment from two local counts for A083561

Moussa El Najmi (@moussan), assisted by Codex.
Source https://oeis.org/A083561. The target is the second step of #371316.

For b = 6k+4, test only x = a(b-1) congruent to 2 modulo 6.
Two overlapping prefix bounds control the excess of path depth over
four vertices per six indices by the two counts below. The finite
bound applies to every maximizing path. Neither sparsity estimate
is asserted here.
-/

namespace OMA.R_oeis_a083561_R2_H2_R1

open OMA.S_oeis_a083561

/-- Zero upper density of descents at the tested positions. -/
def H1 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    ((∑ k ∈ Finset.range m, if a (6*k+3) % 6 = 2 ∧ a (6*k+4) < a (6*k+3)
      then 1 else 0 : ℕ) : ℝ) ≤ r*(m:ℝ) + C

/-- Zero upper density of non-descents blocked at the next index. -/
def H2 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
    ((∑ k ∈ Finset.range m, if a (6*k+3) % 6 = 2 ∧ a (6*k+3) ≤ a (6*k+4) ∧
      ¬ (6*k+5).Coprime (a (6*k+4)) then 1 else 0 : ℕ) : ℝ) ≤ r*(m:ℝ) + C

-- Credit: @moussan, adapted from own_coprime and exclude.
-- Source: https://github.com/moussan/open-math-agents/blob/8920be37dcec1c20e68a63085d3851b59583cffe/research/oeis-a083561/Oscillation.lean
lemma no_factor {n d : ℕ} (hn : 0 < n) (nd : d ∣ n) (large : 2 ≤ d) : ¬d ∣ a n := by
  obtain ⟨p,hp⟩ := OMA.R_oeis_a083561_R2.parents
  obtain ⟨_,cop,eq⟩ := hp n hn
  have own : n.Coprime (a n) := by rw [eq, Nat.coprime_self_add_right]; exact cop
  intro dv
  have g := Nat.dvd_gcd nd dv
  rw [own] at g
  have := Nat.le_of_dvd (by decide : 0 < 1) g
  omega

section Bounds
variable {p h : ℕ → ℕ}
  (P : ∀ i, 0 < i → p i < i ∧ i.Coprime (a (p i)) ∧ a i = i + a (p i))
  (S : ∀ i, 0 < i → h i = h (p i) + 1)
include P

/-- Two adjacent unit jumps cannot start at an even positive index. -/
lemma parity_stop {b : ℕ} (pos : 0 < b) (ev : 2 ∣ b)
    (second : p (b+2) = b+1) : p (b+1) ≠ b := by
  intro first
  have h₀ := no_factor pos ev (by decide)
  have h₂ := no_factor (n:=b+2) (d:=2) (by omega) (by omega) (by decide)
  have e₁ := (P (b+1) (by omega)).2.2
  have e₂ := (P (b+2) (by omega)).2.2
  rw [first] at e₁
  rw [second] at e₂
  omega

/-- The jump over b followed by a unit jump forces one of the two events. -/
lemma local_test (k : ℕ) (first : p (6*k+5) = 6*k+3) (second : p (6*k+6) = 6*k+5) :
    a (6*k+3) % 6 = 2 ∧ (a (6*k+4) < a (6*k+3) ∨
      (a (6*k+3) ≤ a (6*k+4) ∧ ¬ (6*k+5).Coprime (a (6*k+4)))) := by
  have e₁ := (P (6*k+5) (by omega)).2.2
  have e₂ := (P (6*k+6) (by omega)).2.2
  rw [first] at e₁
  rw [second] at e₂
  have x₃ := no_factor (n:=6*k+3) (d:=3) (by omega) (by omega) (by decide)
  have z₃ := no_factor (n:=6*k+6) (d:=3) (by omega) (by omega) (by decide)
  have z₂ := no_factor (n:=6*k+6) (d:=2) (by omega) (by omega) (by decide)
  have y₂ := no_factor (n:=6*k+4) (d:=2) (by omega) (by omega) (by decide)
  have res : a (6*k+3) % 6 = 2 := by omega
  refine ⟨res, ?_⟩
  rcases lt_or_ge (a (6*k+4)) (a (6*k+3)) with lo | ge
  · exact Or.inl lo
  refine Or.inr ⟨ge, fun cp => ?_⟩
  obtain ⟨j,_,_,le,_,eq⟩ := OMA.R_oeis_a083561_R2.transfer_parent
    (i := 6*k+4) (y := 6*k+5) (by omega) (by omega) cp
  omega

include S

lemma trivial_cap (zero : h 0 = 0) (n : ℕ) : h n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases pos : 0 < n
    · have lt := (P n pos).1
      have := ih (p n) lt
      rw [S n pos]
      omega
    · have : n = 0 := by omega
      rw [this, zero]

lemma extend {b L : ℕ} (cap : ∀ i, i ≤ b → h i ≤ L) :
    ∀ i, i ≤ b+1 → h i ≤ L+1 := by
  intro i hi
  by_cases le : i ≤ b
  · exact (cap i le).trans (Nat.le_succ _)
  have pos : 0 < i := by omega
  rw [S i pos]
  exact Nat.succ_le_succ (cap _ (by have := (P i pos).1; omega))

/-- At an even endpoint b, exceeding the old bound by two in two places
forces a vertex strictly before b that already attains the old bound. -/
lemma two_step {b L E : ℕ} (pos : 0 < b) (ev : 2 ∣ b)
    (cap : ∀ i, i ≤ b → h i ≤ L)
    (charge : p (b+1) < b → L ≤ h (p (b+1)) → p (b+2) = b+1 → 1 ≤ E) :
    ∀ i, i ≤ b+2 → h i ≤ L+1+E := by
  intro i hi
  by_cases le : i ≤ b+1
  · exact (extend P S cap i le).trans (Nat.le_add_right _ _)
  have eq : i = b+2 := by omega
  subst i
  by_contra! big
  have top := extend P S (extend P S cap) (b+2) le_rfl
  have lt := (P (b+2) (by omega)).1
  have unit : p (b+2) = b+1 := by
    by_contra ne
    have := cap (p (b+2)) (by omega)
    rw [S (b+2) (by omega)] at big
    omega
  have skip := parity_stop P pos ev unit
  have t := (P (b+1) (by omega)).1
  have prev : L ≤ h (p (b+1)) := by
    rw [S (b+2) (by omega), unit, S (b+1) (by omega)] at big
    omega
  have := charge (by omega) prev unit
  omega

/-- The prefix through 6k+4 has depth at most 4k+4 plus the accumulated
charges. The shorter prefix through 6k+2 saves one more unit. -/
lemma prefix_bound (zero : h 0 = 0) (X Y : ℕ → ℕ)
    (charge : ∀ k, p (6*k+5) = 6*k+3 → p (6*k+6) = 6*k+5 → 1 ≤ X k + Y k)
    (k : ℕ) :
    let L := 4*k+4 + (∑ j ∈ Finset.range k, X j) + (∑ j ∈ Finset.range k, Y j)
    (∀ i, i ≤ 6*k+4 → h i ≤ L) ∧ (∀ i, i ≤ 6*k+2 → h i+1 ≤ L) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    constructor <;> intro i hi <;> have := trivial_cap P S zero i <;> omega
  | succ k ih =>
    obtain ⟨cap,early⟩ := ih
    have mid := two_step P S (b:=6*k+4) (E:=X k + Y k) (by omega) (by omega) cap
      (by
        intro skip high unit
        apply charge k _ unit
        change p (6*k+4+1) = 6*k+3
        by_contra ne
        have := early (p (6*k+4+1)) (by omega)
        omega)
    have next₁ := extend P S mid
    have next₂ := extend P S next₁
    have last := two_step P S (b:=6*k+8) (E:=0) (by omega) (by omega) next₂
      (by
        intro skip high _
        have := next₁ (p (6*k+8+1)) (by omega)
        omega)
    simp only [Finset.sum_range_succ]
    constructor
    · intro i hi
      have := last i (by omega)
      omega
    · intro i hi
      have := next₂ i (by omega)
      omega

end Bounds

/-- An upper bound on depth with arbitrarily small linear error suffices
for the upper moment. Factor the difference of squares, bounding the
sum of the factors' two bases by five times the cutoff. -/
lemma upper_moment (h : ℕ → ℕ) (hn : ∀ n, h n ≤ n)
    (slope : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (3:ℝ)*(h n:ℝ) ≤ 2*(n:ℝ) + r*(n:ℝ) + C) :
    ∀ s : ℝ, 0 < s → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      let m : ℕ := 2^k
      (∑ i ∈ Finset.range (m+1), (9:ℝ)*(h i:ℝ)^2) ≤
        (∑ i ∈ Finset.range (m+1), 4*(i:ℝ)^2) + s*(m:ℝ)^3 := by
  intro s hs
  let r := s/20
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C, _, bound⟩ := slope r hr
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (C/r)
  refine ⟨k₀, fun k hk => ?_⟩
  let m : ℕ := 2^k
  have mp : 0 < m := by unfold m; positivity
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have km : k₀ ≤ m := hk.trans (Nat.lt_two_pow_self (n := k)).le
  have cm : C ≤ r*(m:ℝ) := by
    have hkm : (k₀:ℝ) ≤ m := by exact_mod_cast km
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (hk₀.le.trans hkm)
  let t : ℝ := 10*r*(m:ℝ)^2
  have point (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
      9*(h i:ℝ)^2 ≤ 4*(i:ℝ)^2+t := by
    have im : (i:ℝ) ≤ m := by
      exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have di : (h i:ℝ) ≤ i := Nat.cast_le.mpr (hn i)
    have ri := mul_le_mul_of_nonneg_left im hr.le
    have high : 3*(h i:ℝ)-2*(i:ℝ) ≤ 2*r*m := by linarith only [bound i,ri,cm]
    have size : 3*(h i:ℝ)+2*(i:ℝ) ≤ 5*(m:ℝ) := by linarith only [di,im]
    have e := mul_le_mul_of_nonneg_right high
      (show 0 ≤ 3*(h i:ℝ)+2*(i:ℝ) by positivity)
    have f := mul_le_mul_of_nonneg_left size (show 0 ≤ 2*r*(m:ℝ) by positivity)
    unfold t
    linarith only [e,f]
  have budget : (∑ _i ∈ Finset.range (m+1), t) ≤ s*(m:ℝ)^3 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ 2*(m:ℝ)*t := mul_le_mul_of_nonneg_right (by linarith only [m1])
        (by unfold t; positivity)
      _ = _ := by unfold t r; ring
  have u := Finset.sum_le_sum (s := Finset.range (m+1)) point
  rw [Finset.sum_add_distrib] at u
  exact u.trans (add_le_add_right budget _)

/-- Two local zero-density statements suffice for the upper moment. -/
theorem main : H1 → H2 → OMA.R_oeis_a083561_R2.H2 := by
  intro drop block p h P zero S
  let X (k : ℕ) : ℕ := if a (6*k+3) % 6 = 2 ∧ a (6*k+4) < a (6*k+3)
    then 1 else 0
  let Y (k : ℕ) : ℕ := if a (6*k+3) % 6 = 2 ∧ a (6*k+3) ≤ a (6*k+4) ∧
    ¬ (6*k+5).Coprime (a (6*k+4)) then 1 else 0
  have charge (k : ℕ) (one : p (6*k+5) = 6*k+3) (two : p (6*k+6) = 6*k+5) :
      1 ≤ X k + Y k := by
    obtain ⟨res,lo | bad⟩ := local_test P k one two
    · have e : X k = 1 := if_pos ⟨res,lo⟩
      omega
    · have e : Y k = 1 := if_pos ⟨res,bad⟩
      omega
  apply upper_moment h (trivial_cap P S zero)
  intro r hr
  have rp : 0 < r/6 := by positivity
  obtain ⟨A,ha,x⟩ := drop (r/6) rp
  obtain ⟨B,hb,y⟩ := block (r/6) rp
  refine ⟨24 + r + 3*A + 3*B, by positivity, fun n => ?_⟩
  let k := n/6 + 1
  let U := ∑ j ∈ Finset.range k, X j
  let V := ∑ j ∈ Finset.range k, Y j
  have bound : h n ≤ 4*k+4 + U + V :=
    (prefix_bound P S zero X Y charge k).1 n (by unfold k; omega)
  have nat : 3*h n ≤ 2*n + 24 + 3*U + 3*V := by
    have : 6*k ≤ n+6 := by unfold k; omega
    omega
  have real : (3:ℝ)*(h n:ℝ) ≤ 2*(n:ℝ) + 24 + 3*(U:ℝ) + 3*(V:ℝ) := by
    exact_mod_cast nat
  have xu : (U:ℝ) ≤ r/6*(k:ℝ) + A := x k
  have yv : (V:ℝ) ≤ r/6*(k:ℝ) + B := y k
  have kn : (k:ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (show k ≤ n+1 by unfold k; omega)
  linarith only [real,xu,yv,mul_le_mul_of_nonneg_left kn hr.le]

end OMA.R_oeis_a083561_R2_H2_R1
