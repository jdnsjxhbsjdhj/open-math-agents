import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R2

/-!
Reduce to the fixed-length arithmetic Kakeya problem for arbitrary distinct
positive differences. A block of length kn contains k consecutive multiples
of every d ≤ n. Averaging over disjoint blocks pays for the power loss in
the Kakeya bound. This argument needs no restriction on prime factors.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R2_H2_R1

open Filter Finset

/-- Arithmetic Kakeya estimate with a length depending only on the loss.
The starting points may be arbitrary and need not be multiples of the steps. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
    ∀ A S : Finset ℕ, (∀ d ∈ S, 0 < d) →
      (∀ d ∈ S, ∃ a : ℕ, ∀ j : ℕ, j < k → a + j*d ∈ A) →
      (S.card : ℝ) ≤ (A.card : ℝ) * (S.card : ℝ)^ε

/-- Finite averaging over disjoint consecutive blocks, by summing the
cardinalities of their intersections with an arbitrary finite set. -/
def H2 : Prop :=
  ∀ (Y : Finset ℕ) (r w b : ℕ), 0 < b →
    ∃ i : ℕ, i < b ∧
      (Y ∩ Icc (r + w*i + 1) (r + w*i + w)).card * b ≤ Y.card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R2.H2 := by
  intro kakeya avg δ hδ _
  have he : 0 < δ/2 := by positivity
  obtain ⟨k,hk,hK⟩ := kakeya (δ/2) he
  have grow : Tendsto (fun n : ℕ => (n : ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop (2*(k:ℝ))] with n hn
  let q := ⌊(n : ℝ)^δ⌋₊
  let x := (n : ℝ)^(δ/2)
  let b := ⌈x⌉₊
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hx : 2*(k:ℝ) ≤ x := hn
  have xb : x ≤ (b:ℝ) := Nat.le_ceil _
  have bp : 0 < b := by exact_mod_cast (show (0:ℝ) < b by linarith)
  have fit : k*b ≤ q := by
    apply Nat.le_floor
    push_cast
    have ub : (b:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
    calc
      _ ≤ (k:ℝ)*(2*x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ x*x := by nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ x by linarith)]
      _ = (n:ℝ)^δ := by
        dsimp [x]
        rw [← Real.rpow_add_of_nonneg (by positivity) he.le he.le, add_halves]
  intro _ _ r _ _ U hU _ _ _
  let Y := (Icc (r+1) (r+n*q)).filter (fun y => ∃ d ∈ U, d ∣ y)
  obtain ⟨i,hi,light⟩ := avg Y r (n*k) b bp
  let s := r + n*k*i
  let A := Y ∩ Icc (s+1) (s+n*k)
  have end_le : s+n*k ≤ r+n*q := by
    dsimp [s]
    rw [add_assoc, ← Nat.mul_succ, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left k hi).trans fit)) _
  have prog : ∀ d ∈ U, ∃ a : ℕ, ∀ j : ℕ, j < k → a+j*d ∈ A := by
    intro d hd
    obtain ⟨hp,hdn,_⟩ := hU d hd
    refine ⟨(s/d+1)*d, ?_⟩
    intro j hj
    have hm := Nat.mod_lt s hp
    have eq := Nat.mod_add_div s d
    rw [Nat.mul_comm d (s/d)] at eq
    have step := Nat.mul_le_mul (show j+1 ≤ k from hj) hdn
    rw [Nat.add_mul, one_mul, Nat.mul_comm k n] at step
    rw [Nat.add_mul, one_mul]
    have rs : r ≤ s := Nat.le_add_right _ _
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      d,hd,dvd_add (dvd_add (dvd_mul_left _ _) (dvd_refl _)) (dvd_mul_left _ _)⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have size : U.card ≤ n := by
    have sub : U ⊆ Icc 1 n := fun d hd => mem_Icc.mpr ⟨(hU d hd).1,(hU d hd).2.1⟩
    simpa using card_le_card sub
  have loss : (U.card : ℝ)^(δ/2) ≤ b :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast size : (U.card:ℝ) ≤ n) he.le).trans xb
  have bound := (hK A U (fun d hd => (hU d hd).1) prog).trans
    (mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg A.card))
  exact (show U.card ≤ A.card*b by exact_mod_cast bound).trans light

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R2_H2_R1
