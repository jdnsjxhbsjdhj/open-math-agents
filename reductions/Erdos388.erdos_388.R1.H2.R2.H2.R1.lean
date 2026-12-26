import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2

namespace OMA.R_Erdos388_erdos_388_R1_H2_R2_H2_R1


private lemma incompatible {u t w : ℝ} {i j : ℕ} (hu : 0 ≤ u)
    (ht : 1 ≤ t) (hw : 0 ≤ w) (big : w^2 < t) (lt : i < j)
    (lo : 1 ≤ u*t^i*w) (hi : u*t^j ≤ w) : False := by
  have h : u*t^i*t ≤ w := by
    rw [mul_assoc, ← pow_succ]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht lt) hu).trans hi
  apply big.not_ge
  calc
    t ≤ u*t^i*w*t := le_mul_of_one_le_left (by linarith) lo
    _ = u*t^i*t*w := by ring
    _ ≤ w^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h hw

/-- Superpolynomial growth of the common g-th root. A dyadic valuation
comparison forces an exponentially large endpoint in the shorter block. -/
def H1 : Prop :=
  ∀ a b C : ℕ, 0 < b → b < a → ∃ N : ℕ, ∀ g m x : ℕ, N < g →
    m+a*g ≤ x → (∏ i ∈ Finset.Icc 1 (a*g), (m+i)) = (∏ i ∈ Finset.Icc 1 (b*g), (x+i)) →
    (g^C)^(a*b*g) < (∏ i ∈ Finset.Icc 1 (a*g), (m+i))



/-- A single-block estimate. For bounded degrees, clear the denominators
of the polynomial part of the g-th root with a common multiplier D.
In the variable centered at the block midpoint, symmetry predicts first
omitted powers -1 for even degree and -2 for odd degree. Here t^e is
the geometric mean of the entries. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ C N : ℕ, ∀ g : ℕ, N < g → ∃ D : ℕ,
    ∀ d e m : ℕ, 0 < d → d ≤ A → 0 < e → e ≤ A →
    ∀ t : ℝ, (g : ℝ)^C < t → t^(d*e*g) = ((∏ i ∈ Finset.Icc 1 (d*g), (m+i) : ℕ) : ℝ) →
    let z := |D*t^(d*e) - (round (D*t^(d*e)) : ℝ)| * t^(e * (if d % 2 = 0 then 1 else 2))
    1 ≤ z * (g : ℝ)^C ∧ z ≤ (g : ℝ)^C

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1_H2_R2.H2 := by
  intro growth approx a b
  by_cases hab : 0 < b ∧ b < a
  · obtain ⟨C,N,hN⟩ := approx a
    obtain ⟨M,hM⟩ := growth a b (C*2) hab.1 hab.2
    refine ⟨a * (N+M+1), ?_⟩
    intro m k x l hl hk sep ha hb eqn
    let g := k.gcd l
    have ka : a*g = k := by rw [← ha]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left k l)
    have lb : b*g = l := by rw [← hb]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right k l)
    rw [← ka] at sep
    rw [← ka, ← lb] at eqn
    rw [← ka]
    apply Nat.mul_le_mul_left
    by_contra! hg
    have large := hM g m x (by omega) sep eqn
    let P := (∏ i ∈ Finset.Icc 1 (a*g), (m+i))
    let t := (P : ℝ) ^ (((a*b*g : ℕ) : ℝ)⁻¹)
    have hn : a*b*g ≠ 0 := by have : 0 < g := by omega
                              have : 0 < b := hab.1
                              have : 0 < a := by omega
                              positivity
    have root : t^(a*b*g) = (P : ℝ) := Real.rpow_inv_natCast_pow (by positivity) hn
    have big : ((g : ℝ)^C)^2 < t := by
      by_contra! he
      have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg P) _) he (a*b*g)
      rw [root, ← pow_mul (g : ℝ) C 2] at h
      exact large.not_ge (by exact_mod_cast h)
    have one : 1 ≤ (g : ℝ)^C := one_le_pow₀ (by exact_mod_cast (show 1 ≤ g by omega))
    have gt : (g : ℝ)^C < t := lt_of_le_of_lt (by nlinarith) big
    obtain ⟨D,hD⟩ := hN g (by omega)
    have L := hD a b m (by omega) le_rfl hab.1 hab.2.le t gt root
    have R := hD b a x hab.1 hab.2.le (by omega) le_rfl t gt (by
      rw [mul_comm b a, root]; exact congrArg Nat.cast (show P = (∏ i ∈ Finset.Icc 1 (b*g), (x+i)) from eqn))
    dsimp only at L R
    rw [mul_comm b a] at R
    have ne : b * (if a % 2 = 0 then 1 else 2) ≠ a * (if b % 2 = 0 then 1 else 2) := by
      split_ifs <;> omega
    have hu : 0 ≤ |D*t^(a*b) - (round (D*t^(a*b)) : ℝ)| := abs_nonneg _
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact incompatible hu (one.trans gt.le) (by positivity) big lt L.1 R.2
    · exact incompatible hu (one.trans gt.le) (by positivity) big lt R.1 L.2
  · refine ⟨0, ?_⟩
    intro m k x l hl hk sep ha hb eqn
    have ka : a * k.gcd l = k := by rw [← ha]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left k l)
    have lb : b * k.gcd l = l := by rw [← hb]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right k l)
    have bp : 0 < b := by by_contra! h; rw [show b = 0 by omega, zero_mul] at lb; omega
    have := Nat.mul_le_mul_right (k.gcd l) (show a ≤ b by omega)
    omega

end OMA.R_Erdos388_erdos_388_R1_H2_R2_H2_R1
