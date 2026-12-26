import OMAStatements.S_arxiv_1902_02275

namespace OMA.P_arxiv_1902_02275

open OMA.S_arxiv_1902_02275 Finset

section
variable {K : Type} [Field K] {N : ℕ} {q : K}

/-! ### Geometric sums -/

lemma tel (f : ℕ → K) {a b M : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    ∑ k ∈ range M, (if a ≤ k ∧ k < b then f (k + 1) - f k else 0) = f b - f a := by
  rw [← sum_filter]
  have : (range M).filter (fun k => a ≤ k ∧ k < b) = Ico a b := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this]
  clear this hb
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; ring

/-- The same for a sum over Fin N. -/
lemma telF (f : ℕ → K) (g : Fin N → K) (p : Fin N → Prop) [DecidablePred p] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N)
    (hp : ∀ k : Fin N, p k ↔ a ≤ (k : ℕ) ∧ (k : ℕ) < b) (hg : ∀ k : Fin N, g k = f (k + 1) - f k) :
    ∑ k, (if p k then g k else 0) = f b - f a := by
  rw [← tel f hab hb, ← Fin.sum_univ_eq_sum_range (fun k => if a ≤ k ∧ k < b then f (k + 1) - f k else 0) N]
  refine sum_congr rfl fun k _ => ?_
  simp only [hp, hg]

lemma w_ne (hq : q ≠ 0) (i : Fin N) : w N q i ≠ 0 := zpow_ne_zero _ hq

lemma w_inv (i : Fin N) : (w N q i)⁻¹ = q ^ (-(2 * (i : ℤ)) + N - 1) := by
  rw [w, ← zpow_neg]; congr 1; ring

lemma w_ratio (hq : q ≠ 0) (i k : Fin N) : (w N q k)⁻¹ * w N q i = q ^ (2 * (i : ℤ) - 2 * k) := by
  rw [w_inv, w, ← zpow_add₀ hq]; congr 1; ring

lemma z_mul (hq : q ≠ 0) (e : ℤ) : (q - q⁻¹) * q ^ e = q ^ (e + 1) - q ^ (e - 1) := by
  rw [zpow_add₀ hq, zpow_sub₀ hq, zpow_one]; field_simp

lemma sum_w (hq : q ≠ 0) : (q - q⁻¹) * ∑ i, w N q i = q ^ (N : ℤ) - (q ^ (N : ℤ))⁻¹ := by
  have h := telF (N := N) (fun k => q ^ (2 * (k : ℤ) - N)) (fun i => (q - q⁻¹) * w N q i) (fun _ => True) (Nat.zero_le N) le_rfl
    (fun k => by simp) (fun k => by rw [w, z_mul hq]; push_cast; congr 2 <;> ring)
  simp only [if_true] at h
  rw [mul_sum, h, ← zpow_neg]
  congr 2
  · ring
  · push_cast; ring

lemma g1 (hq : q ≠ 0) (i : Fin N) :
    ∑ k, (if k < i then (q - q⁻¹) * ((w N q k)⁻¹ * w N q i) else 0) = q ^ (N : ℤ) * w N q i - q := by
  have h := telF (N := N) (fun k => - q ^ (2 * (i : ℤ) - 2 * k + 1)) (fun k => (q - q⁻¹) * ((w N q k)⁻¹ * w N q i))
    (fun k => k < i) (Nat.zero_le i) i.2.le (fun k => by simp only [Fin.lt_def]; omega)
    (fun k => by rw [w_ratio hq, z_mul hq]; push_cast; rw [neg_sub_neg]; congr 2; ring)
  rw [h, w, ← zpow_add₀ hq, neg_sub_neg]
  congr 1
  · congr 1; push_cast; ring
  · rw [sub_self, zero_add, zpow_one]

lemma g5 (hq : q ≠ 0) {i j : Fin N} (hij : j < i) :
    ∑ k, (if j < k ∧ k < i then (q - q⁻¹) * ((w N q k)⁻¹ * w N q i) else 0) = (w N q j)⁻¹ * w N q i * q⁻¹ - q := by
  have h := telF (N := N) (fun k => - q ^ (2 * (i : ℤ) - 2 * k + 1)) (fun k => (q - q⁻¹) * ((w N q k)⁻¹ * w N q i))
    (fun k => j < k ∧ k < i) (a := j + 1) (b := i) hij i.2.le (fun k => by simp only [Fin.lt_def]; omega)
    (fun k => by rw [w_ratio hq, z_mul hq]; push_cast; rw [neg_sub_neg]; congr 2; ring)
  rw [h, w_ratio hq, ← zpow_neg_one, ← zpow_add₀ hq, neg_sub_neg]
  congr 1
  · congr 1; push_cast; ring
  · rw [sub_self, zero_add, zpow_one]

lemma g3 (hq : q ≠ 0) (k : Fin N) :
    ∑ i, (if k < i then (q - q⁻¹) * ((w N q k)⁻¹ * w N q i) else 0) = q ^ (N : ℤ) * (w N q k)⁻¹ - q := by
  have h := telF (N := N) (fun i => q ^ (2 * (i : ℤ) - 2 * k - 1)) (fun i => (q - q⁻¹) * ((w N q k)⁻¹ * w N q i))
    (fun i => k < i) (a := k + 1) (b := N) k.2 le_rfl (fun i => by simp only [Fin.lt_def]; omega)
    (fun i => by rw [w_ratio hq, z_mul hq]; push_cast; congr 2; ring)
  rw [h, w_inv, ← zpow_add₀ hq]
  congr 1
  · congr 1; ring
  · nth_rewrite 2 [← zpow_one q]; congr 1; push_cast; ring

lemma g2 (hq : q ≠ 0) (j : Fin N) :
    ∑ k, (if j < k then (q - q⁻¹) * (w N q k)⁻¹ else 0) = (w N q j)⁻¹ * q⁻¹ - (q ^ (N : ℤ))⁻¹ := by
  have h := telF (N := N) (fun k => - q ^ ((N : ℤ) - 2 * k)) (fun k => (q - q⁻¹) * (w N q k)⁻¹)
    (fun k => j < k) (a := j + 1) (b := N) j.2 le_rfl (fun k => by simp only [Fin.lt_def]; omega)
    (fun k => by rw [w_inv, z_mul hq]; push_cast; rw [neg_sub_neg]; congr 2 <;> ring)
  rw [h, w_inv, ← zpow_neg_one q, ← zpow_add₀ hq, neg_sub_neg, ← zpow_neg]
  congr 2
  · push_cast; ring
  · ring

lemma g4 (hq : q ≠ 0) (k : Fin N) :
    ∑ i, (if i < k then (q - q⁻¹) * w N q i else 0) = w N q k * q⁻¹ - (q ^ (N : ℤ))⁻¹ := by
  have h := telF (N := N) (fun i => q ^ (2 * (i : ℤ) - N)) (fun i => (q - q⁻¹) * w N q i)
    (fun i => i < k) (Nat.zero_le k) k.2.le (fun i => by simp only [Fin.lt_def]; omega)
    (fun i => by rw [w, z_mul hq]; push_cast; congr 2 <;> ring)
  rw [h, w, ← zpow_neg_one q, ← zpow_add₀ hq, ← zpow_neg]
  congr 2
  · ring
  · push_cast; ring

/-! ### Two kinds of matrices -/

abbrev Mat (N : ℕ) (K : Type) := Matrix (Fin N × Fin N) (Fin N × Fin N) K

/-- Exchange of the two factors, with coefficients. -/
def Fl (c : Fin N → Fin N → K) : Mat N K := Matrix.of fun o i => if o.1 = i.2 ∧ o.2 = i.1 then c o.1 o.2 else 0

/-- Cap followed by cup, with coefficients. -/
def Di (g : Fin N → Fin N → K) : Mat N K := Matrix.of fun o i => if o.1 = o.2 ∧ i.1 = i.2 then g o.1 i.1 else 0

lemma Fl_Fl (c c' : Fin N → Fin N → K) (h : ∀ a b, c a b * c' b a = 1) : Fl c * Fl c' = 1 := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, sum_eq_single (b, a)]
  · simp only [Fl, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h1
      simp [h]
    · have h2 : ¬ (b = y ∧ a = x) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rintro ⟨s, t⟩ - hne
    have : ¬ (a = t ∧ b = s) := fun h => hne (by rw [h.1, h.2])
    simp [Fl, this]
  · simp

lemma Fl_Di (c g : Fin N → Fin N → K) : Fl c * Di g = Di fun a x => c a a * g a x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, sum_eq_single (b, a)]
  · simp only [Fl, Di, Matrix.of_apply]
    by_cases h1 : a = b
    · subst h1; by_cases h2 : x = y <;> simp [h2]
    · have : ¬ b = a := fun h => h1 h.symm
      simp [h1, this]
  · rintro ⟨s, t⟩ - hne
    have : ¬ (a = t ∧ b = s) := fun h => hne (by rw [h.1, h.2])
    simp [Fl, this]
  · simp

lemma Di_Fl (c g : Fin N → Fin N → K) : Di g * Fl c = Di fun a x => g a x * c x x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, sum_eq_single (y, x)]
  · simp only [Fl, Di, Matrix.of_apply]
    by_cases h1 : x = y
    · subst h1; by_cases h2 : a = b <;> simp [h2]
    · have : ¬ y = x := fun h => h1 h.symm
      simp [h1, this]
  · rintro ⟨s, t⟩ - hne
    have : ¬ (s = y ∧ t = x) := fun h => hne (by rw [h.1, h.2])
    simp [Fl, this]
  · simp

lemma Di_Di (g h : Fin N → Fin N → K) : Di g * Di h = Di fun a x => ∑ s, g a s * h s x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Di, Matrix.of_apply]
  by_cases h1 : a = b
  · by_cases h2 : x = y
    · simp only [h1, h2, true_and, and_true, if_true, ite_mul, zero_mul, mul_ite, mul_zero]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_eq_single s]
      · simp
      · intro t _ ht; simp [ht.symm]
      · simp
    · simp [h2]
  · simp [h1]

lemma Di_add (g h : Fin N → Fin N → K) : Di g + Di h = Di fun a x => g a x + h a x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  simp only [Di, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma Di_smul (r : K) (g : Fin N → Fin N → K) : r • Di g = Di fun a x => r * g a x := by
  ext ⟨a, b⟩ ⟨x, y⟩
  simp [Di]

/-- Coefficients of the exchange part of a crossing. -/
def co (r : K) : Fin N → Fin N → K := fun a b => if a = b then r else 1

lemma c1R (hq : q ≠ 0) : cross₁ N q (R N q) = Fl (co q) + Di fun k i => if k < i then (q - q⁻¹) * ((w N q k)⁻¹ * w N q i) else 0 := by
  ext ⟨k, l⟩ ⟨i, j⟩
  have h0 := inv_mul_cancel₀ (w_ne (N := N) hq k)
  simp only [cross₁, R, Fl, Di, co, Matrix.of_apply, Matrix.add_apply]
  by_cases h1 : k = i
  · subst h1
    by_cases h2 : l = k
    · subst h2
      by_cases h3 : j = l
      · subst h3; simp [h0]
      · have : ¬ l = j := fun h => h3 h.symm
        simp [h3, this]
    · have : ¬ k = l := fun h => h2 h.symm
      simp [h2, this]
  · by_cases h2 : l = i ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h2
      have : ¬ l = j := fun h => h1 h.symm
      simp [h1, this, h0]
    · by_cases h3 : l = k ∧ j = i
      · obtain ⟨rfl, rfl⟩ := h3
        have : ¬ j = l := fun h => h1 h.symm
        by_cases h4 : l < j <;> simp [h1, this, h4]
        ring
      · have h4 : ¬ (k = j ∧ l = i) := fun h => h2 ⟨h.2, h.1.symm⟩
        have h5 : ¬ (k = l ∧ i = j) := fun h => h3 ⟨h.1.symm, h.2.symm⟩
        simp [h1, h2, h3, h4, h5]

lemma c2Rinv : cross₂ N (Rinv N q) = Fl (co q⁻¹) + Di fun j k => if j < k then - (q - q⁻¹) else 0 := by
  ext ⟨i', j'⟩ ⟨k, l⟩
  simp only [cross₂, Rinv, Fl, Di, co, Matrix.of_apply, Matrix.add_apply]
  by_cases h1 : l = j'
  · subst h1
    by_cases h2 : k = l
    · subst h2
      by_cases h3 : i' = k
      · subst h3; simp
      · simp [h3]
    · have : ¬ l = k := fun h => h2 h.symm
      simp [h2, this]
  · by_cases h2 : k = j' ∧ i' = l
    · obtain ⟨rfl, rfl⟩ := h2
      have : ¬ k = i' := fun h => h1 h.symm
      simp [h1, this]
    · by_cases h3 : k = l ∧ i' = j'
      · obtain ⟨rfl, rfl⟩ := h3
        have : ¬ i' = k := fun h => h1 h.symm
        by_cases h4 : i' < k <;> simp [h1, this, h4]
      · have h4 : ¬ (i' = l ∧ j' = k) := fun h => h2 ⟨h.2.symm, h.1⟩
        have h5 : ¬ (i' = j' ∧ k = l) := fun h => h3 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4, h5]

/-- The skein relation of the two crossings. -/
lemma skein_R (o₁ o₂ i₁ i₂ : Fin N) : R N q o₁ o₂ i₁ i₂ = Rinv N q o₁ o₂ i₁ i₂ + (q - q⁻¹) * if o₁ = i₁ ∧ o₂ = i₂ then 1 else 0 := by
  unfold R Rinv
  rcases lt_trichotomy i₁ i₂ with h | h | h
  · simp only [h.ne, h, not_lt.2 h.le, if_false, true_and, false_and]
    split_ifs <;> ring
  · subst h
    simp only [if_true]
    split_ifs <;> ring
  · simp only [h.ne', h, not_lt.2 h.le, if_false, true_and, false_and]
    split_ifs <;> ring

lemma c2_skein : cross₂ N (R N q) = cross₂ N (Rinv N q) + (q - q⁻¹) • Di fun _ _ => 1 := by
  ext ⟨i', j'⟩ ⟨k, l⟩
  simp only [cross₂, Di, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skein_R (N := N) (q := q)]
  congr 2
  exact if_congr ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩ rfl rfl

lemma c1_skein : cross₁ N q (Rinv N q) = cross₁ N q (R N q) - (q - q⁻¹) • Di fun k i => (w N q k)⁻¹ * w N q i := by
  ext ⟨k, l⟩ ⟨i, j⟩
  simp only [cross₁, Di, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, skein_R (N := N) (q := q)]
  by_cases h : l = k ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    simp
    ring
  · have : ¬ (k = l ∧ i = j) := fun h1 => h ⟨h1.1.symm, h1.2.symm⟩
    simp [h, this]

/-! ### Full twists -/

/-- The second Reidemeister move for antiparallel strands. -/
lemma reid (hq : q ≠ 0) : cross₂ N (Rinv N q) * cross₁ N q (R N q) = 1 := by
  rw [c2Rinv, c1R hq, add_mul, mul_add, mul_add, Fl_Fl _ _ (fun a b => ?_), Fl_Di, Di_Fl, Di_Di, add_assoc, Di_add, Di_add]
  · have : (Di fun a x : Fin N => co q⁻¹ a a * (if a < x then (q - q⁻¹) * ((w N q a)⁻¹ * w N q x) else 0) +
        ((if a < x then - (q - q⁻¹) else 0) * co q x x +
          ∑ s, (if a < s then - (q - q⁻¹) else 0) * (if s < x then (q - q⁻¹) * ((w N q s)⁻¹ * w N q x) else 0))) = 0 := by
      have h0 : (fun a x : Fin N => co q⁻¹ a a * (if a < x then (q - q⁻¹) * ((w N q a)⁻¹ * w N q x) else 0) +
        ((if a < x then - (q - q⁻¹) else 0) * co q x x +
          ∑ s, (if a < s then - (q - q⁻¹) else 0) * (if s < x then (q - q⁻¹) * ((w N q s)⁻¹ * w N q x) else 0))) = fun _ _ => 0 := by
        funext a x
        have h1 : ∀ s, (if a < s then - (q - q⁻¹) else 0) * (if s < x then (q - q⁻¹) * ((w N q s)⁻¹ * w N q x) else 0)
            = - (q - q⁻¹) * (if a < s ∧ s < x then (q - q⁻¹) * ((w N q s)⁻¹ * w N q x) else 0) := by
          intro s
          by_cases h2 : a < s <;> by_cases h3 : s < x <;> simp [h2, h3]
        simp only [h1, ← mul_sum, co, if_true]
        by_cases hax : a < x
        · rw [g5 hq hax]
          simp only [hax, if_true]
          ring
        · have : ∀ s, ¬ (a < s ∧ s < x) := fun s h => hax (h.1.trans h.2)
          simp [hax, this]
      rw [h0]
      ext ⟨a, b⟩ ⟨x, y⟩
      simp [Di]
    rw [this, add_zero]
  · unfold co
    by_cases h : a = b
    · subst h; simp [hq]
    · have : ¬ b = a := fun h1 => h h1.symm
      simp [h, this]

/-- Cup and cap on V ⊗ V*. -/
def E (N : ℕ) (q : K) : Mat N K := Di fun _ x => w N q x

/-- Cup and cap on V* ⊗ V. -/
def E' (N : ℕ) (q : K) : Mat N K := Di fun a _ => (w N q a)⁻¹

lemma curl1 (hq : q ≠ 0) : (Di fun _ _ => 1) * cross₁ N q (R N q) = q ^ (N : ℤ) • E N q := by
  rw [c1R hq, mul_add, Di_Fl, Di_Di, Di_add, E, Di_smul]
  congr 1; funext a x
  simp only [one_mul, co, if_true]
  rw [g1 hq]; ring

lemma curl2 (hq : q ≠ 0) : cross₂ N (Rinv N q) * (Di fun k i => (w N q k)⁻¹ * w N q i) = (q ^ (N : ℤ))⁻¹ • E N q := by
  rw [c2Rinv, add_mul, Fl_Di, Di_Di, Di_add, E, Di_smul]
  congr 1; funext a x
  have h1 : ∀ s, (if a < s then - (q - q⁻¹) else 0) * ((w N q s)⁻¹ * w N q x) = - w N q x * (if a < s then (q - q⁻¹) * (w N q s)⁻¹ else 0) := by
    intro s; split_ifs <;> ring
  simp only [h1, ← mul_sum, g2 hq, co, if_true]
  ring

lemma curl3 (hq : q ≠ 0) : cross₁ N q (R N q) * (Di fun _ _ => 1) = q ^ (N : ℤ) • E' N q := by
  rw [c1R hq, add_mul, Fl_Di, Di_Di, Di_add, E', Di_smul]
  congr 1; funext a x
  simp only [mul_one, co, if_true]
  rw [g3 hq]; ring

lemma curl4 (hq : q ≠ 0) : (Di fun k i => (w N q k)⁻¹ * w N q i) * cross₂ N (Rinv N q) = (q ^ (N : ℤ))⁻¹ • E' N q := by
  rw [c2Rinv, mul_add, Di_Fl, Di_Di, Di_add, E', Di_smul]
  congr 1; funext a x
  have h1 : ∀ s, (w N q a)⁻¹ * w N q s * (if s < x then - (q - q⁻¹) else 0) = - (w N q a)⁻¹ * (if s < x then (q - q⁻¹) * w N q s else 0) := by
    intro s; split_ifs <;> ring
  simp only [h1, ← mul_sum, g4 hq, co, if_true]
  ring

lemma pos1 (hq : q ≠ 0) : cross₂ N (R N q) * cross₁ N q (R N q) = 1 + ((q - q⁻¹) * q ^ (N : ℤ)) • E N q := by
  rw [c2_skein, add_mul, reid hq, smul_mul_assoc, curl1 hq, smul_smul]

lemma neg1 (hq : q ≠ 0) : cross₂ N (Rinv N q) * cross₁ N q (Rinv N q) = 1 + (- (q - q⁻¹) * (q ^ (N : ℤ))⁻¹) • E N q := by
  rw [c1_skein, mul_sub, reid hq, mul_smul_comm, curl2 hq, smul_smul, neg_mul, neg_smul, sub_eq_add_neg]

lemma pos2 (hq : q ≠ 0) : cross₁ N q (R N q) * cross₂ N (R N q) = 1 + ((q - q⁻¹) * q ^ (N : ℤ)) • E' N q := by
  rw [c2_skein, mul_add, mul_eq_one_comm.1 (reid hq), mul_smul_comm, curl3 hq, smul_smul]

lemma neg2 (hq : q ≠ 0) : cross₁ N q (Rinv N q) * cross₂ N (Rinv N q) = 1 + (- (q - q⁻¹) * (q ^ (N : ℤ))⁻¹) • E' N q := by
  rw [c1_skein, sub_mul, mul_eq_one_comm.1 (reid hq), smul_mul_assoc, curl4 hq, smul_smul, neg_mul, neg_smul, sub_eq_add_neg]

lemma E_sq : E N q * E N q = (∑ i, w N q i) • E N q := by
  rw [E, Di_Di, Di_smul]; congr 1; funext a x; rw [sum_mul]

lemma E'_sq (hq : q ≠ 0) : E' N q * E' N q = (∑ i, w N q i) • E' N q := by
  have h : ∑ i : Fin N, (w N q i)⁻¹ = ∑ i, w N q i := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun i _ => ?_
    rw [w_inv, w]
    congr 1
    have := i.2
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [E', Di_Di, Di_smul]
  congr 1; funext a x
  rw [← mul_sum, h, mul_comm]

/-- Powers of 1 + cX for a multiple X of an idempotent. -/
lemma pow_one_add {X : Mat N K} {d c e : K} (hd : d ≠ 0) (hX : X * X = d • X) (he : 1 + c * d = e) (n : ℕ) :
    (1 + c • X) ^ n = 1 + ((e ^ n - 1) / d) • X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hX, smul_smul, add_assoc, ← add_smul, ← add_smul]
    congr 2
    rw [← he, pow_succ]
    field_simp
    ring

section
variable (hq : q ≠ 0) (hd : ∑ i, w N q i ≠ 0)
include hq hd

lemma e_pos : 1 + (q - q⁻¹) * q ^ (N : ℤ) * ∑ i, w N q i = (q ^ (N : ℤ)) ^ (2 : ℤ) := by
  have h := sum_w (N := N) hq
  have hA : q ^ (N : ℤ) ≠ 0 := zpow_ne_zero _ hq
  rw [mul_right_comm, h]
  generalize q ^ (N : ℤ) = A at *
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp; ring

lemma e_neg : 1 + - (q - q⁻¹) * (q ^ (N : ℤ))⁻¹ * ∑ i, w N q i = (q ^ (N : ℤ)) ^ (-2 : ℤ) := by
  have h := sum_w (N := N) hq
  have hA : q ^ (N : ℤ) ≠ 0 := zpow_ne_zero _ hq
  rw [mul_right_comm, neg_mul, h]
  generalize q ^ (N : ℤ) = A at *
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  field_simp; ring

lemma twist_eq (m : ℤ) : twist N q m = 1 + (((q ^ (N : ℤ)) ^ (2 * m) - 1) / ∑ i, w N q i) • E N q := by
  unfold twist
  split_ifs with h
  · rw [pos1 hq, pow_one_add hd E_sq (e_pos hq hd)]
    congr 4
    rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg h]
  · rw [neg1 hq, pow_one_add hd E_sq (e_neg hq hd)]
    congr 4
    rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg (by omega)]
    congr 1; ring

lemma twist'_eq (m : ℤ) : twist' N q m = 1 + (((q ^ (N : ℤ)) ^ (2 * m) - 1) / ∑ i, w N q i) • E' N q := by
  unfold twist'
  split_ifs with h
  · rw [pos2 hq, pow_one_add hd (E'_sq hq) (e_pos hq hd)]
    congr 4
    rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg h]
  · rw [neg2 hq, pow_one_add hd (E'_sq hq) (e_neg hq hd)]
    congr 4
    rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg (by omega)]
    congr 1; ring

lemma rot_eq (b : K) : rot N q (1 + b • E' N q) = E N q + b • 1 := by
  ext ⟨i', j'⟩ ⟨i, j⟩
  have h0 := mul_inv_cancel₀ (w_ne (N := N) hq i)
  simp only [rot, E, E', Di, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i = j ∧ i' = j' <;> by_cases h2 : i = i' ∧ j = j'
  · have h3 : i' = j' ∧ i = j := ⟨h1.2, h1.1⟩
    have h4 : i' = i ∧ j' = j := ⟨h2.1.symm, h2.2.symm⟩
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]
    linear_combination b * h0
  · have h3 : i' = j' ∧ i = j := ⟨h1.2, h1.1⟩
    have h4 : ¬ (i' = i ∧ j' = j) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h1, if_neg h2, if_pos h3, if_neg h4]; ring
  · have h3 : ¬ (i' = j' ∧ i = j) := fun h => h1 ⟨h.2, h.1⟩
    have h4 : i' = i ∧ j' = j := ⟨h2.1.symm, h2.2.symm⟩
    rw [if_neg h1, if_pos h2, if_neg h3, if_pos h4]
    linear_combination b * h0
  · have h3 : ¬ (i' = j' ∧ i = j) := fun h => h1 ⟨h.2, h.1⟩
    have h4 : ¬ (i' = i ∧ j' = j) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring

lemma stateSum_eq (m n : ℤ) : stateSum N q m n = (∑ i, w N q i) * (1 + ((q ^ (N : ℤ)) ^ (2 * m) - 1) + ((q ^ (N : ℤ)) ^ (2 * n) - 1)
    + ((q ^ (N : ℤ)) ^ (2 * m) - 1) * ((q ^ (N : ℤ)) ^ (2 * n) - 1) / (∑ i, w N q i) ^ 2) := by
  unfold stateSum
  rw [twist_eq hq hd, twist'_eq hq hd, rot_eq hq hd]
  set d := ∑ i, w N q i with hdd
  generalize (q ^ (N : ℤ)) ^ (2 * m) - 1 = X
  generalize (q ^ (N : ℤ)) ^ (2 * n) - 1 = Y
  have h1 : (1 + (X / d) • E N q) * (E N q + (Y / d) • 1) = (Y / d) • 1 + (1 + X + X / d * (Y / d)) • E N q := by
    rw [add_mul, one_mul, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc, E_sq, ← hdd, smul_smul, div_mul_cancel₀ _ hd]
    module
  rw [h1]
  have h2 : ∀ i j : Fin N, w N q i * (w N q j)⁻¹ * ((Y / d) • 1 + (1 + X + X / d * (Y / d)) • E N q) (i, j) (i, j)
      = (Y / d) * (w N q i * (w N q j)⁻¹) + (1 + X + X / d * (Y / d)) * (if j = i then w N q i else 0) := by
    intro i j
    have h0 := inv_mul_cancel₀ (w_ne (N := N) hq i)
    simp only [E, Di, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, if_true, and_self]
    by_cases h : j = i
    · subst h
      simp only [if_true]
      linear_combination ((1 + X + X / d * (Y / d)) * w N q j) * h0
    · have : ¬ i = j := fun h' => h h'.symm
      simp only [h, this, if_false]; ring
  simp only [h2, sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq', mem_univ, if_true]
  have h : ∑ i : Fin N, (w N q i)⁻¹ = d := by
    rw [hdd, ← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun i _ => ?_
    rw [w_inv, w]
    congr 1
    have := i.2
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [h, ← hdd]
  field_simp
  ring

end

lemma formula (hq : q ≠ 0) (h2 : q ^ 2 ≠ 1) (hA2 : (q ^ N) ^ 2 ≠ 1) (m n : ℤ) : homfly N q m n =
    1 - (q ^ N) ^ (-2 : ℤ) * twistFactor (q ^ N) m * twistFactor (q ^ N) n *
      ((q ^ N * q - (q ^ N * q)⁻¹) * (q ^ N * q⁻¹ - (q ^ N * q⁻¹)⁻¹)) := by
  have hs := sum_w (N := N) hq
  have hA : q ^ N ≠ 0 := pow_ne_zero _ hq
  have hz : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h2
  have hz2 : (q ^ N) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hA2
  have hdv : ∑ i, w N q i = (((q ^ N) ^ 2 - 1) * q) / (q ^ N * (q ^ 2 - 1)) := by
    rw [zpow_natCast] at hs
    have : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
    rw [this] at hs
    rw [eq_div_iff (mul_ne_zero hA hz)]
    field_simp at hs
    linear_combination hs
  have hd : ∑ i, w N q i ≠ 0 := by
    rw [hdv]; exact div_ne_zero (mul_ne_zero hz2 hq) (mul_ne_zero hA hz)
  unfold homfly
  rw [stateSum_eq hq hd, hdv, zpow_natCast]
  unfold twistFactor
  generalize q ^ N = A at *
  have e1 : A ^ (-2 * (m + n)) = (A ^ (2 * m))⁻¹ * (A ^ (2 * n))⁻¹ := by
    rw [← zpow_neg, ← zpow_neg, ← zpow_add₀ hA]; congr 1; ring
  have e2 : ∀ k : ℤ, A ^ (-2 * k) = (A ^ (2 * k))⁻¹ := fun k => by rw [← zpow_neg]; congr 1; ring
  have e3 : A ^ (-2 : ℤ) = (A ^ 2)⁻¹ := by rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hx : A ^ (2 * m) ≠ 0 := zpow_ne_zero _ hA
  have hy : A ^ (2 * n) ≠ 0 := zpow_ne_zero _ hA
  rw [e1, e2, e2, e3]
  generalize A ^ (2 * m) = x at *
  generalize A ^ (2 * n) = y at *
  have e4 : 1 - (A ^ 2)⁻¹ = (A ^ 2 - 1) / A ^ 2 := by field_simp
  rw [e4]
  field_simp
  ring

lemma tf0 (A : K) : twistFactor A 0 = 0 := by simp [twistFactor]

lemma tf1 {A : K} (hA : A ≠ 0) (h : A ^ 2 ≠ 1) : twistFactor A 1 = 1 := by
  unfold twistFactor
  rw [mul_one, div_self]
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  intro h1
  exact h (inv_eq_one.1 (sub_eq_zero.1 h1).symm)

lemma tfm {A : K} (hA : A ≠ 0) (h : A ^ 2 ≠ 1) : twistFactor A (-1) = - A ^ 2 := by
  unfold twistFactor
  have h1 : A ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h
  rw [show (-2 * -1 : ℤ) = ((2 : ℕ) : ℤ) from rfl, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have e4 : 1 - (A ^ 2)⁻¹ = (A ^ 2 - 1) / A ^ 2 := by field_simp
  rw [e4]
  field_simp
  ring

end

end OMA.P_arxiv_1902_02275

open OMA.S_arxiv_1902_02275 OMA.P_arxiv_1902_02275 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_02275.main := by
  intro K _ N q hq h2 hA2
  have hA : q ^ N ≠ 0 := pow_ne_zero _ hq
  have e3 : (q ^ N) ^ (-2 : ℤ) = ((q ^ N) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have e4 : (q ^ N) ^ (-4 : ℤ) = ((q ^ N) ^ 4)⁻¹ := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  refine ⟨formula hq h2 hA2, fun m => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [formula hq h2 hA2, tf0]; ring
  · rw [formula hq h2 hA2, tf0]; ring
  · rw [formula hq h2 hA2, tf1 hA hA2, tfm hA hA2, e3]
    generalize q ^ N = A at *
    field_simp
    ring
  · rw [formula hq h2 hA2, tf1 hA hA2, e3, e4]
    generalize q ^ N = A at *
    field_simp
    ring
