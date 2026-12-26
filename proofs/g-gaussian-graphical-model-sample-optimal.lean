import OMAStatements.S_g_gaussian_graphical_model_sample_optimal

namespace OMA.P_g_gaussian_graphical_model_sample_optimal

open OMA.S_g_gaussian_graphical_model_sample_optimal

private lemma quadForm_eq_sum_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm A x = ∑ a : Fin n, x a * (A.mulVec x) a := by
  unfold quadForm
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma quadForm_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hAsym : ∀ a b : Fin n, A a b = A b a) (u v : Fin n → ℝ) :
    quadForm A (fun a => u a - v a) =
      quadForm A u - 2 * (∑ a : Fin n, v a * (A.mulVec u) a) + quadForm A v := by
  have hexp :
      quadForm A (fun a => u a - v a) =
        quadForm A u - (∑ a : Fin n, ∑ b : Fin n, u a * A a b * v b) -
          (∑ a : Fin n, ∑ b : Fin n, v a * A a b * u b) + quadForm A v := by
    unfold quadForm
    have hterm : ∀ a b : Fin n,
        (u a - v a) * A a b * (u b - v b) =
          u a * A a b * u b - u a * A a b * v b - v a * A a b * u b + v a * A a b * v b := by
      intro a b; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcross1 :
      ∑ a : Fin n, ∑ b : Fin n, v a * A a b * u b = ∑ a : Fin n, v a * (A.mulVec u) a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hcross2 :
      ∑ a : Fin n, ∑ b : Fin n, u a * A a b * v b = ∑ a : Fin n, v a * (A.mulVec u) a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hAsym b a]
    ring
  rw [hexp, hcross1, hcross2]
  ring

private lemma quadForm_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSPD A)
    (x : Fin n → ℝ) : 0 ≤ quadForm A x := by
  by_cases hx : x = 0
  · subst hx
    simp [quadForm]
  · exact (hA.2 x hx).le

private lemma mulVec_row_eq_basis {n : ℕ} {S Θ : Matrix (Fin n) (Fin n) ℝ}
    (hΘsym : ∀ a b : Fin n, Θ a b = Θ b a) (hST : S * Θ = 1) (i : Fin n) :
    ∀ a : Fin n, (S.mulVec (fun b => Θ i b)) a = if a = i then (1 : ℝ) else 0 := by
  intro a
  have h1 : (S * Θ) a i = (1 : Matrix (Fin n) (Fin n) ℝ) a i := by rw [hST]
  simp only [Matrix.mul_apply, Matrix.one_apply] at h1
  simpa only [Matrix.mulVec, dotProduct, hΘsym i] using h1

private lemma diag_pos {n : ℕ} {S Θ : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSPD S) (hΘsym : ∀ a b : Fin n, Θ a b = Θ b a) (hST : S * Θ = 1) (i : Fin n) :
    0 < Θ i i := by
  let v : Fin n → ℝ := fun b => Θ i b
  have hSv : ∀ a, (S.mulVec v) a = if a = i then (1 : ℝ) else 0 :=
    mulVec_row_eq_basis hΘsym hST i
  have hv_ne : v ≠ 0 := by
    intro h0
    have := hSv i
    simp [h0] at this
  have hq : quadForm S v = Θ i i := by
    rw [quadForm_eq_sum_mulVec]
    simp only [hSv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [← hq]
  exact hS.2 v hv_ne

private lemma mulVec_linear {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c₁ c₂ : ℝ)
    (v₁ v₂ : Fin n → ℝ) (a : Fin n) :
    (S.mulVec (fun b => c₁ * v₁ b + c₂ * v₂ b)) a =
      c₁ * (S.mulVec v₁) a + c₂ * (S.mulVec v₂) a := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma part1 (n : ℕ) (S Θ : Matrix (Fin n) (Fin n) ℝ)
    (hS : IsSPD S) (hΘsym : ∀ a b, Θ a b = Θ b a) (hST : S * Θ = 1) (i : Fin n) :
    0 < Θ i i ∧
    (let βStar : Fin n → ℝ := fun a => if a = i then 0 else -Θ i a / Θ i i
     ∀ β : Fin n → ℝ, β i = 0 →
       regLoss S i β = 1 / Θ i i + quadForm S (fun a => β a - βStar a)) ∧
    (∀ k : Fin n, k ≠ i →
      (-Θ i k / Real.sqrt (Θ i i * Θ k k)) ^ 2 < 1 ∧
      (∀ β : Fin n → ℝ, β i = 0 → β k = 0 →
        1 / (Θ i i * (1 - (-Θ i k / Real.sqrt (Θ i i * Θ k k)) ^ 2)) ≤ regLoss S i β) ∧
      (∃ βSharp : Fin n → ℝ, βSharp i = 0 ∧ βSharp k = 0 ∧
        regLoss S i βSharp = 1 / (Θ i i * (1 - (-Θ i k / Real.sqrt (Θ i i * Θ k k)) ^ 2)))) := by
  have hii : 0 < Θ i i := diag_pos hS hΘsym hST i
  have hSvi : ∀ a, (S.mulVec (fun b => Θ i b)) a = if a = i then (1 : ℝ) else 0 :=
    mulVec_row_eq_basis hΘsym hST i
  refine ⟨hii, ?_, ?_⟩
  · intro βStar β hβi
    let wStar : Fin n → ℝ := fun a => (1 / Θ i i) * Θ i a
    have hSw : ∀ a, (S.mulVec wStar) a = if a = i then 1 / Θ i i else 0 := by
      intro a
      have h1 := mulVec_linear S (1 / Θ i i) 0 (fun b => Θ i b) 0 a
      have h2 : (fun b => (1 / Θ i i) * Θ i b + 0 * (0 : Fin n → ℝ) b) = wStar := by
        ext b; simp [wStar]
      rw [h2, zero_mul, add_zero, hSvi a] at h1
      rw [h1]
      split_ifs <;> ring
    have hdecomp : (fun a => (if a = i then (1 : ℝ) else 0) - β a) =
        (fun a => wStar a - (β a - βStar a)) := by
      ext a
      by_cases ha : a = i
      · subst ha
        simp only [wStar, βStar, ↓reduceIte]
        field_simp [hii.ne']
        ring
      · simp only [wStar, βStar, ha, ↓reduceIte]
        field_simp [hii.ne']
        ring
    unfold regLoss
    rw [hdecomp, quadForm_sub S hS.1 wStar (fun a => β a - βStar a)]
    have hqStar : quadForm S wStar = 1 / Θ i i := by
      rw [quadForm_eq_sum_mulVec]
      simp only [hSw, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, wStar]
      field_simp [hii.ne']
    have hcross : ∑ a : Fin n, (β a - βStar a) * (S.mulVec wStar) a = 0 := by
      simp only [hSw, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, βStar]
      simp [hβi]
    rw [hqStar, hcross]
    ring
  · intro k hki
    have hkk : 0 < Θ k k := diag_pos hS hΘsym hST k
    have hSvk : ∀ a, (S.mulVec (fun b => Θ k b)) a = if a = k then (1 : ℝ) else 0 :=
      mulVec_row_eq_basis hΘsym hST k
    let v : Fin n → ℝ := fun a => Θ k k * Θ i a + (-Θ i k) * Θ k a
    have hSv : ∀ a, (S.mulVec v) a =
        Θ k k * (if a = i then (1 : ℝ) else 0) + (-Θ i k) * (if a = k then (1 : ℝ) else 0) := by
      intro a
      rw [mulVec_linear, hSvi a, hSvk a]
    have hv_ne : v ≠ 0 := by
      intro h0
      have hi := hSv i
      simp [h0, hki.symm] at hi
      linarith
    have hqv : quadForm S v = Θ k k * (Θ i i * Θ k k - (Θ i k) ^ 2) := by
      rw [quadForm_eq_sum_mulVec]
      have hterm : ∀ a : Fin n, v a * (S.mulVec v) a =
          (if a = i then v i * Θ k k else 0) + (if a = k then v k * (-Θ i k) else 0) := by
        intro a
        rw [hSv a]
        by_cases hai : a = i
        · subst hai; simp [hki.symm]
        · by_cases hak : a = k
          · subst hak; simp [hki]
          · simp [hai, hak]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [v, hΘsym k i]
      ring
    have hDpos : 0 < Θ i i * Θ k k - (Θ i k) ^ 2 := by
      have hpos := hS.2 v hv_ne
      rw [hqv] at hpos
      nlinarith
    have hprod_pos : 0 < Θ i i * Θ k k := mul_pos hii hkk
    have hρsq : (-Θ i k / Real.sqrt (Θ i i * Θ k k)) ^ 2 = (Θ i k) ^ 2 / (Θ i i * Θ k k) := by
      rw [div_pow, neg_sq, Real.sq_sqrt hprod_pos.le]
    have hρlt : (-Θ i k / Real.sqrt (Θ i i * Θ k k)) ^ 2 < 1 := by
      rw [hρsq, div_lt_one hprod_pos]
      linarith
    set D : ℝ := Θ i i * Θ k k - (Θ i k) ^ 2
    have htarget_eq :
        1 / (Θ i i * (1 - (-Θ i k / Real.sqrt (Θ i i * Θ k k)) ^ 2)) = Θ k k / D := by
      rw [hρsq]
      have hDne : D ≠ 0 := hDpos.ne'
      have hDdef : Θ i i * Θ k k - Θ i k ^ 2 = D := rfl
      field_simp [hii.ne', hkk.ne', hDne]
      rw [hDdef]
      field_simp [hDne]
    let wSharp : Fin n → ℝ := fun a => (Θ k k / D) * Θ i a + (-Θ i k / D) * Θ k a
    have hSwSharp : ∀ a, (S.mulVec wSharp) a =
        (Θ k k / D) * (if a = i then (1 : ℝ) else 0) +
          (-Θ i k / D) * (if a = k then (1 : ℝ) else 0) := by
      intro a
      rw [mulVec_linear, hSvi a, hSvk a]
    have hwSharp_i : wSharp i = 1 := by
      simp only [wSharp, hΘsym k i]
      have hDne : D ≠ 0 := hDpos.ne'
      field_simp [hDne]
      ring
    have hwSharp_k : wSharp k = 0 := by
      simp only [wSharp]
      have hDne : D ≠ 0 := hDpos.ne'
      field_simp [hDne]
      ring
    let βSharp : Fin n → ℝ := fun a => if a = i then 0 else -wSharp a
    have hβSharp_i : βSharp i = 0 := by simp [βSharp]
    have hβSharp_k : βSharp k = 0 := by simp [βSharp, hki, hwSharp_k]
    have hqSharp : quadForm S wSharp = Θ k k / D := by
      rw [quadForm_eq_sum_mulVec]
      have hterm : ∀ a : Fin n, wSharp a * (S.mulVec wSharp) a =
          (if a = i then wSharp i * (Θ k k / D) else 0) +
            (if a = k then wSharp k * (-Θ i k / D) else 0) := by
        intro a
        rw [hSwSharp a]
        by_cases hai : a = i
        · subst hai; simp [hki.symm]
        · by_cases hak : a = k
          · subst hak; simp [hki]
          · simp [hai, hak]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hwSharp_i, hwSharp_k]
      ring
    have hdecomp_sharp : ∀ β : Fin n → ℝ, β i = 0 → β k = 0 →
        regLoss S i β = Θ k k / D + quadForm S (fun a => β a - βSharp a) := by
      intro β hβi hβk
      have hvec : (fun a => (if a = i then (1 : ℝ) else 0) - β a) =
          (fun a => wSharp a - (β a - βSharp a)) := by
        ext a
        by_cases ha : a = i
        · subst ha
          simp only [βSharp, hwSharp_i, ↓reduceIte]
          ring
        · simp only [βSharp, ha, ↓reduceIte]
          ring
      unfold regLoss
      rw [hvec, quadForm_sub S hS.1 wSharp (fun a => β a - βSharp a), hqSharp]
      have hcross : ∑ a : Fin n, (β a - βSharp a) * (S.mulVec wSharp) a = 0 := by
        have hterm : ∀ a : Fin n, (β a - βSharp a) * (S.mulVec wSharp) a = 0 := by
          intro a
          rw [hSwSharp a]
          by_cases hai : a = i
          · subst hai; simp [hβi, hβSharp_i]
          · by_cases hak : a = k
            · subst hak; simp [hβk, hβSharp_k]
            · simp [hai, hak]
        simp [hterm]
      rw [hcross]
      ring
    refine ⟨hρlt, ?_, ?_⟩
    · intro β hβi hβk
      rw [htarget_eq, hdecomp_sharp β hβi hβk]
      linarith [quadForm_nonneg hS (fun a => β a - βSharp a)]
    · refine ⟨βSharp, hβSharp_i, hβSharp_k, ?_⟩
      rw [htarget_eq, hdecomp_sharp βSharp hβSharp_i hβSharp_k]
      have hz : (fun a => βSharp a - βSharp a) = 0 := by ext a; simp
      rw [hz]
      simp [quadForm]

private def thetaEdge {n : ℕ} (i j : Fin n) (κ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    if a = b then 1
    else if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then -κ
    else 0

private noncomputable def sigmaEdge {n : ℕ} (i j : Fin n) (κ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    if a = b then
      if a = i ∨ a = j then 1 / (1 - κ ^ 2) else 1
    else if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then κ / (1 - κ ^ 2)
    else 0

private lemma sum_split_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ a : Fin n, f a = f i + f j + ∑ a ∈ (Finset.univ.erase i).erase j, f a := by
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  ring

private lemma part2 (n : ℕ) (i j : Fin n) (κ : ℝ) (hij : i ≠ j) (hκ : |κ| < 1) :
    ∃ Se Θe : Matrix (Fin n) (Fin n) ℝ,
      IsSPD Se ∧ IsSPD Θe ∧ Se * Θe = 1 ∧
      (∀ a : Fin n, Θe a a = 1) ∧
      Θe i j = -κ ∧ Θe j i = -κ ∧
      (∀ a b : Fin n, a ≠ b → ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) → Θe a b = 0) ∧
      -Θe i j / Real.sqrt (Θe i i * Θe j j) = κ ∧
      (Θe + Se - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).trace / 2 = κ ^ 2 / (1 - κ ^ 2) ∧
      0 ≤ singleEdgeKL κ ∧ singleEdgeKL κ ≤ κ ^ 2 / (2 * (1 - κ ^ 2)) := by
  have h1m : 0 < 1 - κ ^ 2 := by
    have hlt := abs_lt.mp hκ
    nlinarith
  let Θe := thetaEdge i j κ
  let Se := sigmaEdge i j κ
  have hΘsym : ∀ a b, Θe a b = Θe b a := by
    intro a b
    simp only [Θe, thetaEdge, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte]
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · have h2 : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := by tauto
        simp [h1, h2]
      · have h2 : ¬((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := by tauto
        simp [h1, h2]
  have hSsym : ∀ a b, Se a b = Se b a := by
    intro a b
    simp only [Se, sigmaEdge, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte]
      by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · have h2 : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := by tauto
        simp [h1, h2]
      · have h2 : ¬((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := by tauto
        simp [h1, h2]
  have hΘspd : IsSPD Θe := by
    refine ⟨hΘsym, fun x hx => ?_⟩
    have hq : quadForm Θe x =
        (x i - κ * x j) ^ 2 + (1 - κ ^ 2) * (x j) ^ 2 +
          ∑ a ∈ (Finset.univ.erase i).erase j, (x a) ^ 2 := by
      unfold quadForm
      rw [sum_split_two hij]
      have hrow_i : ∑ b : Fin n, x i * Θe i b * x b = (x i) ^ 2 - κ * x i * x j := by
        rw [sum_split_two hij]
        have hrest : ∑ b ∈ (Finset.univ.erase i).erase j, x i * Θe i b * x b = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
          have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [Θe, thetaEdge, hbi.symm, hbj, hij]
        rw [hrest, add_zero]
        simp [Θe, thetaEdge, hij]
        ring
      have hrow_j : ∑ b : Fin n, x j * Θe j b * x b = -κ * x i * x j + (x j) ^ 2 := by
        rw [sum_split_two hij]
        have hrest : ∑ b ∈ (Finset.univ.erase i).erase j, x j * Θe j b * x b = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
          have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [Θe, thetaEdge, hbj.symm, hbi, hij.symm]
        rw [hrest, add_zero]
        simp [Θe, thetaEdge, hij.symm]
        ring
      have hrow_other : ∀ a ∈ (Finset.univ.erase i).erase j,
          ∑ b : Fin n, x a * Θe a b * x b = (x a) ^ 2 := by
        intro a ha
        have haj : a ≠ j := (Finset.mem_erase.mp ha).1
        have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        rw [Finset.sum_eq_single a]
        · simp [Θe, thetaEdge]; ring
        · intro b _ hba
          simp [Θe, thetaEdge, hba.symm, hai, haj]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hrow_i, hrow_j, Finset.sum_congr rfl hrow_other]
      ring
    rw [hq]
    by_contra hle
    push_neg at hle
    have hsum_nn : 0 ≤ ∑ a ∈ (Finset.univ.erase i).erase j, (x a) ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg (x a)
    have ht1 : 0 ≤ (x i - κ * x j) ^ 2 := sq_nonneg _
    have ht2 : 0 ≤ (1 - κ ^ 2) * (x j) ^ 2 := mul_nonneg h1m.le (sq_nonneg _)
    have hxj0 : x j = 0 := by
      have : (1 - κ ^ 2) * (x j) ^ 2 = 0 := by linarith
      have : (x j) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp this
    have hxi0 : x i = 0 := by
      have : (x i - κ * x j) ^ 2 = 0 := by linarith
      have : x i - κ * x j = 0 := sq_eq_zero_iff.mp this
      rw [hxj0] at this
      linarith
    have hsum0 : ∑ a ∈ (Finset.univ.erase i).erase j, (x a) ^ 2 = 0 := by linarith
    have hall0 : ∀ a : Fin n, x a = 0 := by
      intro a
      by_cases hai : a = i
      · exact hai ▸ hxi0
      · by_cases haj : a = j
        · exact haj ▸ hxj0
        · have ha : a ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.mpr ⟨haj, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩⟩
          have hsq : (x a) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (x b))).mp hsum0 a ha
          exact sq_eq_zero_iff.mp hsq
    exact hx (funext hall0)
  have hSspd : IsSPD Se := by
    refine ⟨hSsym, fun x hx => ?_⟩
    have hq : quadForm Se x =
        (1 / (1 - κ ^ 2)) * ((x i + κ * x j) ^ 2 + (1 - κ ^ 2) * (x j) ^ 2) +
          ∑ a ∈ (Finset.univ.erase i).erase j, (x a) ^ 2 := by
      unfold quadForm
      rw [sum_split_two hij]
      have hrow_i : ∑ b : Fin n, x i * Se i b * x b =
          (1 / (1 - κ ^ 2)) * (x i) ^ 2 + (κ / (1 - κ ^ 2)) * x i * x j := by
        rw [sum_split_two hij]
        have hrest : ∑ b ∈ (Finset.univ.erase i).erase j, x i * Se i b * x b = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
          have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [Se, sigmaEdge, hbi.symm, hbj, hij]
        rw [hrest, add_zero]
        simp [Se, sigmaEdge, hij]
        ring
      have hrow_j : ∑ b : Fin n, x j * Se j b * x b =
          (κ / (1 - κ ^ 2)) * x i * x j + (1 / (1 - κ ^ 2)) * (x j) ^ 2 := by
        rw [sum_split_two hij]
        have hrest : ∑ b ∈ (Finset.univ.erase i).erase j, x j * Se j b * x b = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
          have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [Se, sigmaEdge, hbj.symm, hbi, hij.symm]
        rw [hrest, add_zero]
        simp [Se, sigmaEdge, hij.symm]
        ring
      have hrow_other : ∀ a ∈ (Finset.univ.erase i).erase j,
          ∑ b : Fin n, x a * Se a b * x b = (x a) ^ 2 := by
        intro a ha
        have haj : a ≠ j := (Finset.mem_erase.mp ha).1
        have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        rw [Finset.sum_eq_single a]
        · simp [Se, sigmaEdge, hai, haj]; ring
        · intro b _ hba
          simp [Se, sigmaEdge, hba.symm, hai, haj]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hrow_i, hrow_j, Finset.sum_congr rfl hrow_other]
      field_simp [h1m.ne']
      ring
    rw [hq]
    by_contra hle
    push_neg at hle
    have hsum_nn : 0 ≤ ∑ a ∈ (Finset.univ.erase i).erase j, (x a) ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg (x a)
    have hinv_pos : 0 < 1 / (1 - κ ^ 2) := by positivity
    have hblock_nn : 0 ≤ (x i + κ * x j) ^ 2 + (1 - κ ^ 2) * (x j) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg h1m.le (sq_nonneg _))
    have hblock0 : (x i + κ * x j) ^ 2 + (1 - κ ^ 2) * (x j) ^ 2 = 0 := by
      have h1 : (1 / (1 - κ ^ 2)) * ((x i + κ * x j) ^ 2 + (1 - κ ^ 2) * (x j) ^ 2) = 0 := by
        nlinarith
      nlinarith
    have hxj0 : x j = 0 := by
      have : (1 - κ ^ 2) * (x j) ^ 2 = 0 := by nlinarith [sq_nonneg (x i + κ * x j)]
      have : (x j) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp this
    have hxi0 : x i = 0 := by
      have : (x i + κ * x j) ^ 2 = 0 := by nlinarith [mul_nonneg h1m.le (sq_nonneg (x j))]
      have : x i + κ * x j = 0 := sq_eq_zero_iff.mp this
      rw [hxj0] at this
      linarith
    have hsum0 : ∑ a ∈ (Finset.univ.erase i).erase j, (x a) ^ 2 = 0 := by nlinarith
    have hall0 : ∀ a : Fin n, x a = 0 := by
      intro a
      by_cases hai : a = i
      · exact hai ▸ hxi0
      · by_cases haj : a = j
        · exact haj ▸ hxj0
        · have ha : a ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.mpr ⟨haj, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩⟩
          have hsq : (x a) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (x b))).mp hsum0 a ha
          exact sq_eq_zero_iff.mp hsq
    exact hx (funext hall0)
  have hmul : Se * Θe = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hai : a = i
    · subst hai
      rw [sum_split_two hij]
      have hrest : ∑ c ∈ (Finset.univ.erase a).erase j, Se a c * Θe c b = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [Se, sigmaEdge, hca.symm, hcj, hij]
      rw [hrest, add_zero]
      by_cases hba : b = a
      · subst hba
        simp [Se, Θe, sigmaEdge, thetaEdge, hij, hij.symm]
        field_simp [h1m.ne']
        ring
      · by_cases hbj : b = j
        · subst hbj
          simp [Se, Θe, sigmaEdge, thetaEdge, hij, hij.symm]
          field_simp [h1m.ne']
          ring
        · simp [Se, Θe, sigmaEdge, thetaEdge, hij, hba, Ne.symm hba, hbj, Ne.symm hbj]
    · by_cases haj : a = j
      · subst haj
        rw [sum_split_two hij]
        have hrest : ∑ c ∈ (Finset.univ.erase i).erase a, Se a c * Θe c b = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hca : c ≠ a := (Finset.mem_erase.mp hc).1
          have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [Se, sigmaEdge, hca.symm, hci, hij.symm]
        rw [hrest, add_zero]
        by_cases hbi : b = i
        · subst hbi
          simp [Se, Θe, sigmaEdge, thetaEdge, hij, hij.symm]
          field_simp [h1m.ne']
          ring
        · by_cases hba : b = a
          · subst hba
            simp [Se, Θe, sigmaEdge, thetaEdge, hij, hij.symm]
            field_simp [h1m.ne']
            ring
          · simp [Se, Θe, sigmaEdge, thetaEdge, hij, hij.symm, hbi, Ne.symm hbi, hba, Ne.symm hba]
      · rw [Finset.sum_eq_single a]
        · simp [Se, Θe, sigmaEdge, thetaEdge, hai, haj]
        · intro c _ hca
          simp [Se, sigmaEdge, hca.symm, hai, haj]
        · intro h; exact absurd (Finset.mem_univ a) h
  have htrace :
      (Θe + Se - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).trace / 2 = κ ^ 2 / (1 - κ ^ 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [sum_split_two hij]
    have hrest : ∑ a ∈ (Finset.univ.erase i).erase j, (Θe a a + Se a a - 2) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      simp [Θe, Se, thetaEdge, sigmaEdge, hai, haj]
      ring
    rw [hrest, add_zero]
    simp [Θe, Se, thetaEdge, sigmaEdge]
    field_simp [h1m.ne']
    ring
  have hkl_nn : 0 ≤ singleEdgeKL κ := by
    unfold singleEdgeKL
    have hle : 1 - κ ^ 2 ≤ 1 := by nlinarith [sq_nonneg κ]
    have hlog : Real.log (1 - κ ^ 2) ≤ 0 := Real.log_nonpos h1m.le hle
    linarith
  have hkl_ub : singleEdgeKL κ ≤ κ ^ 2 / (2 * (1 - κ ^ 2)) := by
    unfold singleEdgeKL
    have hinv_pos : 0 < (1 - κ ^ 2)⁻¹ := inv_pos.mpr h1m
    have hlog := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog
    have hrhs : (1 - κ ^ 2)⁻¹ - 1 = κ ^ 2 / (1 - κ ^ 2) := by
      field_simp [h1m.ne']
      ring
    rw [hrhs] at hlog
    have hdiv : (1 / 2 : ℝ) * (κ ^ 2 / (1 - κ ^ 2)) = κ ^ 2 / (2 * (1 - κ ^ 2)) := by
      field_simp [h1m.ne']
    linarith
  refine ⟨Se, Θe, hSspd, hΘspd, hmul, ?_, ?_, ?_, ?_, ?_, htrace, hkl_nn, hkl_ub⟩
  · intro a; simp [Θe, thetaEdge]
  · simp [Θe, thetaEdge, hij]
  · simp [Θe, thetaEdge, hij.symm]
  · intro a b hab hnot
    simp [Θe, thetaEdge, hab, hnot]
  · simp [Θe, thetaEdge, hij]

end OMA.P_g_gaussian_graphical_model_sample_optimal

theorem OMA.solution :
    type_of% @OMA.S_g_gaussian_graphical_model_sample_optimal.main :=
  ⟨OMA.P_g_gaussian_graphical_model_sample_optimal.part1,
   OMA.P_g_gaussian_graphical_model_sample_optimal.part2⟩
