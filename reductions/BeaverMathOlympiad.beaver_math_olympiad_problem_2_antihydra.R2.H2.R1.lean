import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R2

-- Credit: @kumagi
/-!
Beaver Math Olympiad 2, Antihydra, cross-term bound of @Ethant35.
Sources: https://wiki.bbchallenge.org/wiki/Antihydra and https://oeis.org/A386792

A finite parity word for floor(3x/2) is characterized by one weighted
congruence. Its triangular structure recovers the bits even in the
absence of the original orbit. A square over 36 positions controls
the cross term over the two halves. Checking dyadic endpoints costs a
factor of two, and leaves separate bounds for the two signs of the bias.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R2_H2_R1
open Finset

/-- Dyadic upper bound on the squared positive part of the block bias. -/
def H1 : Prop := ∀ k : ℕ, 10 ≤ k → ∀ w : ℕ → ℕ, (∀ i, w i < 2) →
  let N := 72 + 36 * 2^k
  (∑ i ∈ range N, 2^i * 3^(N-1-i) * w i) ≡ 3^N * 8 [MOD 2^N] →
  let B (i : ℕ) := ∑ j ∈ range 36,
    if w (72 + 36*i + j) = 0 then (1 : ℤ) else -1
  (∑ i ∈ range (2^k), (max (B i) 0)^2) ≤ 24 * (2:ℤ)^k

/-- Dyadic upper bound on the squared negative part of the block bias. -/
def H2 : Prop := ∀ k : ℕ, 10 ≤ k → ∀ w : ℕ → ℕ, (∀ i, w i < 2) →
  let N := 72 + 36 * 2^k
  (∑ i ∈ range N, 2^i * 3^(N-1-i) * w i) ≡ 3^N * 8 [MOD 2^N] →
  let B (i : ℕ) := ∑ j ∈ range 36,
    if w (72 + 36*i + j) = 0 then (1 : ℤ) else -1
  (∑ i ∈ range (2^k), (max (-B i) 0)^2) ≤ 24 * (2:ℤ)^k

theorem extend (w : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (n+1), 2^i * 3^(n+1-1-i) * w i) =
    3 * (∑ i ∈ range n, 2^i * 3^(n-1-i) * w i) + 2^n * w n := by
  rw [sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [show n-i = (n-1-i)+1 by omega, pow_succ]
  ring

theorem orbit_code (a : ℕ → ℕ) (init : a 0 = 8)
    (step : ∀ n, a (n+1) = 3 * a n / 2) (n : ℕ) :
    (∑ i ∈ range n, 2^i * 3^(n-1-i) * (a i % 2)) ≡ 3^n * 8 [MOD 2^n] := by
  let w (i : ℕ) := a i % 2
  have exact_sum (m : ℕ) :
      (∑ i ∈ range m, 2^i * 3^(m-1-i) * w i) + 2^m * a m = 3^m * 8 := by
    induction m with
    | zero => simp [init]
    | succ m ih =>
      have hstep : w m + 2 * a (m+1) = 3 * a m := by unfold w; rw [step]; omega
      rw [extend w m, pow_succ, pow_succ]
      calc
        _ = 3 * ((∑ i ∈ range m, 2^i * 3^(m-1-i) * w i) + 2^m * a m) := by
          rw [add_assoc, show 2^m * w m + 2^m * 2 * a (m+1) = 2^m * (3*a m) by
            rw [mul_assoc, ← mul_add, hstep]]
          ring
        _ = _ := by rw [ih]; ring
  rw [← exact_sum n]
  exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^n) (a n))).add_left
    (∑ i ∈ range n, 2^i * 3^(n-1-i) * w i)).symm

theorem code_injective (u v : ℕ → ℕ) (hu : ∀ i, u i < 2) (hv : ∀ i, v i < 2)
    (n : ℕ) :
    (∑ i ∈ range n, 2^i * 3^(n-1-i) * u i) ≡
      (∑ i ∈ range n, 2^i * 3^(n-1-i) * v i) [MOD 2^n] →
    ∀ i < n, u i = v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    rw [extend, extend, pow_succ] at h
    have old := h.of_dvd (dvd_mul_right (2^n) 2)
    have strip (x y : ℕ) : x + 2^n * y ≡ x [MOD 2^n] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^n) y)).add_left x
    have hprev := (strip _ _).symm.trans (old.trans (strip _ _))
    have eq := ih (Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 2 3).pow_left n)) hprev)
    have same : (∑ i ∈ range n, 2^i * 3^(n-1-i) * u i) =
        ∑ i ∈ range n, 2^i * 3^(n-1-i) * v i :=
      sum_congr rfl fun i hi => by rw [eq i (mem_range.mp hi)]
    rw [same] at h
    have last : u n ≡ v n [MOD 2] := Nat.ModEq.mul_left_cancel' (by positivity : 2^n ≠ 0)
      (Nat.ModEq.add_left_cancel' _ h)
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact last.eq_of_lt_of_lt (hu _) (hv _)
    · exact eq i lt

theorem code_iff (a : ℕ → ℕ) (init : a 0 = 8)
    (step : ∀ n, a (n+1) = 3 * a n / 2) (n : ℕ) (w : ℕ → ℕ) (hw : ∀ i, w i < 2) :
    (∑ i ∈ range n, 2^i * 3^(n-1-i) * w i) ≡ 3^n * 8 [MOD 2^n] ↔
    ∀ i < n, w i = a i % 2 := by
  constructor
  · intro h
    exact code_injective w (fun i => a i % 2) hw (fun i => Nat.mod_lt _ (by decide)) n
      (h.trans (orbit_code a init step n).symm)
  · intro h
    have eq : (∑ i ∈ range n, 2^i * 3^(n-1-i) * w i) =
        ∑ i ∈ range n, 2^i * 3^(n-1-i) * (a i % 2) :=
      sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
    rw [eq]
    exact orbit_code a init step n

theorem list_sum (m : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range m, f i) = ((List.range m).map f).sum := by
  have e : (List.range m).toFinset = range m := by ext i; simp
  rw [← e, List.sum_toFinset f List.nodup_range]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem initial (a : ℕ → ℕ) (init : a 0 = 8) (step : ∀ n, a (n+1) = 3 * a n / 2)
    (k : ℕ) (hk : k < 10) :
    (∑ i ∈ range (2^k), (∑ j ∈ range 36,
      if a (72+36*i+j) % 2 = 0 then (1 : ℤ) else -1)^2) ≤ 48 * (2:ℤ)^k := by
  let orbit : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 8 (fun _ x => 3*x/2)
  have ho : a = orbit := by
    funext i
    induction i with
    | zero => exact init
    | succ i ih => rw [step, ih]
  rw [ho]
  simp_rw [list_sum]
  unfold orbit
  interval_cases k <;> decide +kernel

theorem upper_power {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, m ≤ 2^k ∧ 2^k < 2*m := by
  have ex : ∃ k : ℕ, m ≤ 2^k := ⟨m, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases h : Nat.find ex with
  | zero => simp; omega
  | succ k =>
    have hlt : k < Nat.find ex := by omega
    have hprev : ¬ m ≤ 2^k := Nat.find_min ex hlt
    rw [pow_succ]
    omega

theorem transfer (s : ℕ → ℤ) (m : ℕ)
    (energy : ∀ k : ℕ, m ≤ 2^k → 2^k < 2*m →
      (∑ i ∈ range (2^k), (∑ j ∈ range 36, s (72+36*i+j))^2) ≤ 48 * (2:ℤ)^k) :
    let D (t : ℕ) := ∑ j ∈ range 18, s (t+j)
    (∑ i ∈ range m, D (72+36*i) * D (90+36*i)) ≤ 24 * (m:ℤ) := by
  intro D
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨k, hmk, hkm⟩ := upper_power (Nat.pos_of_ne_zero hm)
  let B (i : ℕ) := ∑ j ∈ range 36, s (72+36*i+j)
  have decomp (i : ℕ) : B i = D (72+36*i) + D (90+36*i) := by
    unfold B D
    rw [show 36 = 18+18 by rfl, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro j _
    congr 1
    omega
  have four : 4 * (∑ i ∈ range m, D (72+36*i) * D (90+36*i)) ≤ 48 * (2:ℤ)^k := by
    calc
      _ ≤ ∑ i ∈ range m, (B i)^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        rw [decomp]
        nlinarith [sq_nonneg (D (72+36*i) - D (90+36*i))]
      _ ≤ ∑ i ∈ range (2^k), (B i)^2 :=
        sum_le_sum_of_subset_of_nonneg (range_mono hmk) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := energy k hmk hkm
  have hcast : (2:ℤ)^k < 2*(m:ℤ) := by exact_mod_cast hkm
  linarith

/-- The original cross-term inequality up to 512 pairs, without either hypothesis. -/
theorem finite_result (a : ℕ → ℕ) (init : a 0 = 8) (step : ∀ n, a (n+1) = 3 * a n / 2)
    (m : ℕ) (hm : m ≤ 512) :
    let D (t : ℕ) := ∑ j ∈ range 18, if a (t+j) % 2 = 0 then (1 : ℤ) else -1
    (∑ i ∈ range m, D (72+36*i) * D (90+36*i)) ≤ 24 * (m:ℤ) := by
  apply transfer (fun i => if a i % 2 = 0 then (1 : ℤ) else -1) m
  intro k _ hu
  by_cases h : k < 10
  · exact initial a init step k h
  have lo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ k by omega)
  norm_num at lo
  omega

theorem combine (B : ℕ → ℤ) (m : ℕ) (E : ℤ)
    (pos : (∑ i ∈ range m, (max (B i) 0)^2) ≤ 24 * E)
    (neg : (∑ i ∈ range m, (max (-B i) 0)^2) ≤ 24 * E) :
    (∑ i ∈ range m, (B i)^2) ≤ 48 * E := by
  have e : (∑ i ∈ range m, (B i)^2) =
      (∑ i ∈ range m, (max (B i) 0)^2) + ∑ i ∈ range m, (max (-B i) 0)^2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_total (B i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  linarith

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R2.H2 := by
  intro h₁ h₂ a init step D m
  let w (j : ℕ) := a j % 2
  have hw (j : ℕ) : w j < 2 := Nat.mod_lt _ (by decide)
  apply transfer (fun i => if w i = 0 then (1 : ℤ) else -1) m
  intro k _ _
  by_cases hk : k < 10
  · exact initial a init step k hk
  have lo : 10 ≤ k := by omega
  have code := orbit_code a init step (72 + 36 * 2^k)
  let B (i : ℕ) := ∑ j ∈ range 36,
    if w (72 + 36*i + j) = 0 then (1 : ℤ) else -1
  exact combine B (2^k) ((2:ℤ)^k) (h₁ k lo w hw code) (h₂ k lo w hw code)


end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R2_H2_R1
