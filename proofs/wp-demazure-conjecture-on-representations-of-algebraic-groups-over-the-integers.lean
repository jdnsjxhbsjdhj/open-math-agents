import OMAStatements.S_wp_demazure_conjecture_on_representations_of_algebraic_groups_over_the_integers

namespace OMA.P_wp_demazure

open OMA.S_wp_demazure_conjecture_on_representations_of_algebraic_groups_over_the_integers

/-! ### Entries of products with matrix units -/

lemma E_mul_apply (a b : Fin 3) (A : Mat3) (k l : Fin 3) :
    (E a b * A) k l = if k = a then A b l else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : k = a <;> simp [E, h, ite_mul, Finset.sum_ite_eq']

lemma mul_E_apply (a b : Fin 3) (A : Mat3) (k l : Fin 3) :
    (A * E a b) k l = if l = b then A k a else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : l = b <;> simp [E, h, mul_ite, Finset.sum_ite_eq']

lemma ad_apply (a b : Fin 3) (A : Mat3) (k l : Fin 3) :
    ad (E a b) A k l = (if k = a then A b l else 0) - (if l = b then A k a else 0) := by
  unfold ad
  rw [Matrix.sub_apply, E_mul_apply, mul_E_apply]

lemma quad_apply (a b : Fin 3) (A : Mat3) (k l : Fin 3) :
    (E a b * A * E a b) k l = if l = b then (if k = a then A b a else 0) else 0 := by
  rw [mul_E_apply, E_mul_apply]

lemma E_mul_E (a b c d : Fin 3) : E a b * E c d = if b = c then E a d else 0 := by
  ext k l
  rw [E_mul_apply]
  by_cases hbc : b = c <;> by_cases hk : k = a <;> simp [E, hbc, hk]

lemma E_sq (a b : Fin 3) (h : a ≠ b) : E a b * E a b = 0 := by
  rw [E_mul_E, if_neg (Ne.symm h)]

/-! ### Divided powers -/

lemma dp2 (a b : Fin 3) (h : a ≠ b) (A : Mat3) :
    ad (E a b) (ad (E a b) A) = (-2 : ℤ) • (E a b * A * E a b) := by
  have hE := E_sq a b h
  have e1 : E a b * (E a b * A) = 0 := by rw [← mul_assoc, hE, zero_mul]
  have e2 : A * E a b * E a b = 0 := by rw [mul_assoc, hE, mul_zero]
  unfold ad
  rw [mul_sub, sub_mul, e1, e2, ← mul_assoc]
  abel

lemma dp3 (a b : Fin 3) (h : a ≠ b) (A : Mat3) :
    ad (E a b) (ad (E a b) (ad (E a b) A)) = 0 := by
  have hE := E_sq a b h
  have e3 : E a b * (E a b * A * E a b) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hE, zero_mul, zero_mul]
  have e4 : E a b * A * E a b * E a b = 0 := by rw [mul_assoc, hE, mul_zero]
  rw [dp2 a b h A]
  unfold ad
  rw [Matrix.mul_smul, Matrix.smul_mul, e3, e4, smul_zero, sub_zero]

/-! ### The hull -/

lemma hull_self (R : Set (Fin 3 × Fin 3)) (v : Mat3) : v ∈ Hull R v := by
  unfold Hull
  rw [Submodule.mem_sInf]
  intro N hN
  obtain ⟨hv, _⟩ := hN
  exact hv

lemma hull_ad {R : Set (Fin 3 × Fin 3)} {v : Mat3} {a b : Fin 3} (h : (a, b) ∈ R) {A B : Mat3}
    (hA : A ∈ Hull R v) (e : ad (E a b) A = B) : B ∈ Hull R v := by
  subst e
  unfold Hull at hA ⊢
  rw [Submodule.mem_sInf] at hA ⊢
  intro N hN
  have hAN := hA N hN
  obtain ⟨_, hcl⟩ := hN
  exact (hcl (a, b) h A hAN).1

lemma hull_quad {R : Set (Fin 3 × Fin 3)} {v : Mat3} {a b : Fin 3} (h : (a, b) ∈ R) {A B : Mat3}
    (hA : A ∈ Hull R v) (e : E a b * A * E a b = B) : B ∈ Hull R v := by
  subst e
  unfold Hull at hA ⊢
  rw [Submodule.mem_sInf] at hA ⊢
  intro N hN
  have hAN := hA N hN
  obtain ⟨_, hcl⟩ := hN
  exact (hcl (a, b) h A hAN).2

lemma hull_neg {R : Set (Fin 3 × Fin 3)} {v B : Mat3} (h : -B ∈ Hull R v) : B ∈ Hull R v := by
  have h2 := Submodule.neg_mem _ h
  rw [neg_neg] at h2
  exact h2

lemma hull_le {R : Set (Fin 3 × Fin 3)} {v : Mat3} (N : Submodule ℤ Mat3) (hv : v ∈ N)
    (h : ∀ a b : Fin 3, (a, b) ∈ R → ∀ A ∈ N, ad (E a b) A ∈ N ∧ E a b * A * E a b ∈ N) :
    Hull R v ≤ N := by
  unfold Hull
  exact sInf_le ⟨hv, fun p hp A hA => h p.1 p.2 hp A hA⟩

/-! ### Roots -/

lemma pos_cases : ∀ a b : Fin 3, a < b →
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by decide

lemma all_cases : ∀ a b : Fin 3, a ≠ b →
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) ∨
    (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by decide

lemma p01 : ((0 : Fin 3), (1 : Fin 3)) ∈ posRoots := (by decide : (0 : Fin 3) < 1)
lemma p12 : ((1 : Fin 3), (2 : Fin 3)) ∈ posRoots := (by decide : (1 : Fin 3) < 2)
lemma p02 : ((0 : Fin 3), (2 : Fin 3)) ∈ posRoots := (by decide : (0 : Fin 3) < 2)
lemma r01 : ((0 : Fin 3), (1 : Fin 3)) ∈ allRoots := (by decide : (0 : Fin 3) ≠ 1)
lemma r12 : ((1 : Fin 3), (2 : Fin 3)) ∈ allRoots := (by decide : (1 : Fin 3) ≠ 2)
lemma r10 : ((1 : Fin 3), (0 : Fin 3)) ∈ allRoots := (by decide : (1 : Fin 3) ≠ 0)
lemma r21 : ((2 : Fin 3), (1 : Fin 3)) ∈ allRoots := (by decide : (2 : Fin 3) ≠ 1)
lemma r20 : ((2 : Fin 3), (0 : Fin 3)) ∈ allRoots := (by decide : (2 : Fin 3) ≠ 0)

/-! ### Commutators and triple products of matrix units -/

lemma I1 : ad (E 1 0) (E 0 2) = E 1 2 := by
  simp [ad, E_mul_E]

lemma I2 : ad (E 2 1) (E 0 2) = -E 0 1 := by
  simp [ad, E_mul_E]

lemma I3 : E 1 0 * E 0 1 * E 1 0 = E 1 0 := by
  simp [E_mul_E]

lemma I4 : E 2 1 * E 1 2 * E 2 1 = E 2 1 := by
  simp [E_mul_E]

lemma I5 : E 2 0 * E 0 2 * E 2 0 = E 2 0 := by
  simp [E_mul_E]

lemma I6 : ad (E 0 1) (E 1 0) = E 0 0 - E 1 1 := by
  simp [ad, E_mul_E]

lemma I7 : ad (E 1 2) (E 2 1) = E 1 1 - E 2 2 := by
  simp [ad, E_mul_E]

lemma I8 : ad (E 1 2) (E 0 1) = -E 0 2 := by
  simp [ad, E_mul_E]

lemma I9 : ad (E 0 1) (E 1 2) = E 0 2 := by
  simp [ad, E_mul_E]

lemma I10 : E 0 1 * E 1 0 * E 0 1 = E 0 1 := by
  simp [E_mul_E]

lemma I11 : ad (E 0 2) (E 1 0) = -E 1 2 := by
  simp [ad, E_mul_E]

lemma I12 : E 1 2 * E 2 1 * E 1 2 = E 1 2 := by
  simp [E_mul_E]

lemma I13 : ad (E 0 2) (E 2 1) = E 0 1 := by
  simp [ad, E_mul_E]

lemma I14 : ad (E 0 1) (E 2 0) = -E 2 1 := by
  simp [ad, E_mul_E]

lemma I15 : ad (E 1 2) (E 2 0) = E 1 0 := by
  simp [ad, E_mul_E]

lemma I16 : E 0 2 * E 2 0 * E 0 2 = E 0 2 := by
  simp [E_mul_E]

/-! ### Decomposition of a trace zero matrix in the Chevalley basis -/

lemma dec_full (A : Mat3) (h : A 0 0 + A 1 1 + A 2 2 = 0) :
    A = A 0 1 • E 0 1 + A 0 2 • E 0 2 + A 1 0 • E 1 0 + A 1 2 • E 1 2 + A 2 0 • E 2 0
        + A 2 1 • E 2 1 + A 0 0 • (E 0 0 - E 1 1) + (-A 2 2) • (E 1 1 - E 2 2) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [E]
  omega

lemma sum8 (N : Submodule ℤ Mat3) {x1 x2 x3 x4 x5 x6 x7 x8 : Mat3}
    (h1 : x1 ∈ N) (h2 : x2 ∈ N) (h3 : x3 ∈ N) (h4 : x4 ∈ N) (h5 : x5 ∈ N) (h6 : x6 ∈ N)
    (h7 : x7 ∈ N) (h8 : x8 ∈ N) : x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 ∈ N :=
  N.add_mem (N.add_mem (N.add_mem (N.add_mem (N.add_mem (N.add_mem (N.add_mem h1 h2) h3) h4) h5)
    h6) h7) h8

lemma sm (N : Submodule ℤ Mat3) (c : ℤ) (B : Mat3) (h : c = 0 ∨ B ∈ N) : c • B ∈ N := by
  rcases h with rfl | h
  · rw [zero_smul]
    exact N.zero_mem
  · exact N.smul_mem c h

lemma mem_of_reach (N : Submodule ℤ Mat3) (A : Mat3) (htr : A 0 0 + A 1 1 + A 2 2 = 0)
    (h01 : A 0 1 = 0 ∨ E 0 1 ∈ N) (h02 : A 0 2 = 0 ∨ E 0 2 ∈ N) (h10 : A 1 0 = 0 ∨ E 1 0 ∈ N)
    (h12 : A 1 2 = 0 ∨ E 1 2 ∈ N) (h20 : A 2 0 = 0 ∨ E 2 0 ∈ N) (h21 : A 2 1 = 0 ∨ E 2 1 ∈ N)
    (hH1 : A 0 0 = 0 ∨ E 0 0 - E 1 1 ∈ N) (hH2 : A 2 2 = 0 ∨ E 1 1 - E 2 2 ∈ N) : A ∈ N := by
  have hH2' : -A 2 2 = 0 ∨ E 1 1 - E 2 2 ∈ N := by
    rcases hH2 with h | h
    · left
      omega
    · right
      exact h
  rw [dec_full A htr]
  exact sum8 N (sm N _ _ h01) (sm N _ _ h02) (sm N _ _ h10) (sm N _ _ h12) (sm N _ _ h20)
    (sm N _ _ h21) (sm N _ _ hH1) (sm N _ _ hH2')

lemma z {m x : ℤ} (hm : m ≠ 0) (h : m * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left hm

/-! ### The explicit lattices -/

/-- Trace zero. -/
def T0 : Submodule ℤ Mat3 where
  carrier := {A | A 0 0 + A 1 1 + A 2 2 = 0}
  add_mem' := by
    intro A B hA hB
    have hA' : A 0 0 + A 1 1 + A 2 2 = 0 := hA
    have hB' : B 0 0 + B 1 1 + B 2 2 = 0 := hB
    show (A + B) 0 0 + (A + B) 1 1 + (A + B) 2 2 = 0
    simp only [Matrix.add_apply]
    omega
  zero_mem' := by
    show (0 : Mat3) 0 0 + (0 : Mat3) 1 1 + (0 : Mat3) 2 2 = 0
    simp
  smul_mem' := by
    intro c A hA
    have hA' : A 0 0 + A 1 1 + A 2 2 = 0 := hA
    show (c • A) 0 0 + (c • A) 1 1 + (c • A) 2 2 = 0
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination c * hA'

lemma mem_T0 {A : Mat3} : A ∈ T0 ↔ A 0 0 + A 1 1 + A 2 2 = 0 := Iff.rfl

/-- Only the entry (0, 2). -/
def S02 : Submodule ℤ Mat3 where
  carrier := {A | A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0 ∧
    A 2 1 = 0 ∧ A 2 2 = 0}
  add_mem' := by
    rintro A B ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
    show (A + B) 0 0 = 0 ∧ (A + B) 0 1 = 0 ∧ (A + B) 1 0 = 0 ∧ (A + B) 1 1 = 0 ∧
      (A + B) 1 2 = 0 ∧ (A + B) 2 0 = 0 ∧ (A + B) 2 1 = 0 ∧ (A + B) 2 2 = 0
    simp only [Matrix.add_apply]
    omega
  zero_mem' := by
    show (0 : Mat3) 0 0 = 0 ∧ (0 : Mat3) 0 1 = 0 ∧ (0 : Mat3) 1 0 = 0 ∧ (0 : Mat3) 1 1 = 0 ∧
      (0 : Mat3) 1 2 = 0 ∧ (0 : Mat3) 2 0 = 0 ∧ (0 : Mat3) 2 1 = 0 ∧ (0 : Mat3) 2 2 = 0
    simp
  smul_mem' := by
    rintro c A ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    show (c • A) 0 0 = 0 ∧ (c • A) 0 1 = 0 ∧ (c • A) 1 0 = 0 ∧ (c • A) 1 1 = 0 ∧
      (c • A) 1 2 = 0 ∧ (c • A) 2 0 = 0 ∧ (c • A) 2 1 = 0 ∧ (c • A) 2 2 = 0
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ⟨by rw [a1, mul_zero], by rw [a2, mul_zero], by rw [a3, mul_zero], by rw [a4, mul_zero],
      by rw [a5, mul_zero], by rw [a6, mul_zero], by rw [a7, mul_zero], by rw [a8, mul_zero]⟩

lemma mem_S02 {A : Mat3} : A ∈ S02 ↔ A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 ∧
    A 1 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = 0 := Iff.rfl

/-- Only the entries (0, 1) and (0, 2). -/
def S01 : Submodule ℤ Mat3 where
  carrier := {A | A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 ∧ A 1 2 = 0 ∧ A 2 0 = 0 ∧
    A 2 1 = 0 ∧ A 2 2 = 0}
  add_mem' := by
    rintro A B ⟨a1, a3, a4, a5, a6, a7, a8⟩ ⟨b1, b3, b4, b5, b6, b7, b8⟩
    show (A + B) 0 0 = 0 ∧ (A + B) 1 0 = 0 ∧ (A + B) 1 1 = 0 ∧
      (A + B) 1 2 = 0 ∧ (A + B) 2 0 = 0 ∧ (A + B) 2 1 = 0 ∧ (A + B) 2 2 = 0
    simp only [Matrix.add_apply]
    omega
  zero_mem' := by
    show (0 : Mat3) 0 0 = 0 ∧ (0 : Mat3) 1 0 = 0 ∧ (0 : Mat3) 1 1 = 0 ∧
      (0 : Mat3) 1 2 = 0 ∧ (0 : Mat3) 2 0 = 0 ∧ (0 : Mat3) 2 1 = 0 ∧ (0 : Mat3) 2 2 = 0
    simp
  smul_mem' := by
    rintro c A ⟨a1, a3, a4, a5, a6, a7, a8⟩
    show (c • A) 0 0 = 0 ∧ (c • A) 1 0 = 0 ∧ (c • A) 1 1 = 0 ∧
      (c • A) 1 2 = 0 ∧ (c • A) 2 0 = 0 ∧ (c • A) 2 1 = 0 ∧ (c • A) 2 2 = 0
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ⟨by rw [a1, mul_zero], by rw [a3, mul_zero], by rw [a4, mul_zero],
      by rw [a5, mul_zero], by rw [a6, mul_zero], by rw [a7, mul_zero], by rw [a8, mul_zero]⟩

lemma mem_S01 {A : Mat3} : A ∈ S01 ↔ A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 ∧
    A 1 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = 0 := Iff.rfl

/-- Only the entries (1, 2) and (0, 2). -/
def S12 : Submodule ℤ Mat3 where
  carrier := {A | A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 ∧ A 2 0 = 0 ∧
    A 2 1 = 0 ∧ A 2 2 = 0}
  add_mem' := by
    rintro A B ⟨a1, a2, a3, a4, a6, a7, a8⟩ ⟨b1, b2, b3, b4, b6, b7, b8⟩
    show (A + B) 0 0 = 0 ∧ (A + B) 0 1 = 0 ∧ (A + B) 1 0 = 0 ∧ (A + B) 1 1 = 0 ∧
      (A + B) 2 0 = 0 ∧ (A + B) 2 1 = 0 ∧ (A + B) 2 2 = 0
    simp only [Matrix.add_apply]
    omega
  zero_mem' := by
    show (0 : Mat3) 0 0 = 0 ∧ (0 : Mat3) 0 1 = 0 ∧ (0 : Mat3) 1 0 = 0 ∧ (0 : Mat3) 1 1 = 0 ∧
      (0 : Mat3) 2 0 = 0 ∧ (0 : Mat3) 2 1 = 0 ∧ (0 : Mat3) 2 2 = 0
    simp
  smul_mem' := by
    rintro c A ⟨a1, a2, a3, a4, a6, a7, a8⟩
    show (c • A) 0 0 = 0 ∧ (c • A) 0 1 = 0 ∧ (c • A) 1 0 = 0 ∧ (c • A) 1 1 = 0 ∧
      (c • A) 2 0 = 0 ∧ (c • A) 2 1 = 0 ∧ (c • A) 2 2 = 0
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ⟨by rw [a1, mul_zero], by rw [a2, mul_zero], by rw [a3, mul_zero], by rw [a4, mul_zero],
      by rw [a6, mul_zero], by rw [a7, mul_zero], by rw [a8, mul_zero]⟩

lemma mem_S12 {A : Mat3} : A ∈ S12 ↔ A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 ∧
    A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = 0 := Iff.rfl

/-- Last row zero and trace zero. -/
def S10 : Submodule ℤ Mat3 where
  carrier := {A | A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = 0 ∧ A 0 0 + A 1 1 = 0}
  add_mem' := by
    rintro A B ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    show (A + B) 2 0 = 0 ∧ (A + B) 2 1 = 0 ∧ (A + B) 2 2 = 0 ∧ (A + B) 0 0 + (A + B) 1 1 = 0
    simp only [Matrix.add_apply]
    omega
  zero_mem' := by
    show (0 : Mat3) 2 0 = 0 ∧ (0 : Mat3) 2 1 = 0 ∧ (0 : Mat3) 2 2 = 0 ∧
      (0 : Mat3) 0 0 + (0 : Mat3) 1 1 = 0
    simp
  smul_mem' := by
    rintro c A ⟨a1, a2, a3, a4⟩
    show (c • A) 2 0 = 0 ∧ (c • A) 2 1 = 0 ∧ (c • A) 2 2 = 0 ∧ (c • A) 0 0 + (c • A) 1 1 = 0
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ⟨by rw [a1, mul_zero], by rw [a2, mul_zero], by rw [a3, mul_zero],
      by linear_combination c * a4⟩

lemma mem_S10 {A : Mat3} : A ∈ S10 ↔ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = 0 ∧ A 0 0 + A 1 1 = 0 :=
  Iff.rfl

/-- First column zero and trace zero. -/
def S21 : Submodule ℤ Mat3 where
  carrier := {A | A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 1 1 + A 2 2 = 0}
  add_mem' := by
    rintro A B ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    show (A + B) 0 0 = 0 ∧ (A + B) 1 0 = 0 ∧ (A + B) 2 0 = 0 ∧ (A + B) 1 1 + (A + B) 2 2 = 0
    simp only [Matrix.add_apply]
    omega
  zero_mem' := by
    show (0 : Mat3) 0 0 = 0 ∧ (0 : Mat3) 1 0 = 0 ∧ (0 : Mat3) 2 0 = 0 ∧
      (0 : Mat3) 1 1 + (0 : Mat3) 2 2 = 0
    simp
  smul_mem' := by
    rintro c A ⟨a1, a2, a3, a4⟩
    show (c • A) 0 0 = 0 ∧ (c • A) 1 0 = 0 ∧ (c • A) 2 0 = 0 ∧ (c • A) 1 1 + (c • A) 2 2 = 0
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ⟨by rw [a1, mul_zero], by rw [a2, mul_zero], by rw [a3, mul_zero],
      by linear_combination c * a4⟩

lemma mem_S21 {A : Mat3} : A ∈ S21 ↔ A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 1 1 + A 2 2 = 0 :=
  Iff.rfl

/-! ### Stability of the explicit lattices -/

lemma T0_closed : ∀ a b : Fin 3, (a, b) ∈ allRoots → ∀ A ∈ T0,
    ad (E a b) A ∈ T0 ∧ E a b * A * E a b ∈ T0 := by
  intro a b hab A _
  rcases all_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    simp [mem_T0, ad_apply, quad_apply]

lemma S02_closed : ∀ a b : Fin 3, (a, b) ∈ posRoots → ∀ A ∈ S02,
    ad (E a b) A ∈ S02 ∧ E a b * A * E a b ∈ S02 := by
  intro a b hab A hA
  rw [mem_S02] at hA
  rcases pos_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [mem_S02, ad_apply, quad_apply] <;> omega

lemma S01_closed : ∀ a b : Fin 3, (a, b) ∈ posRoots → ∀ A ∈ S01,
    ad (E a b) A ∈ S01 ∧ E a b * A * E a b ∈ S01 := by
  intro a b hab A hA
  rw [mem_S01] at hA
  rcases pos_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [mem_S01, ad_apply, quad_apply] <;> omega

lemma S12_closed : ∀ a b : Fin 3, (a, b) ∈ posRoots → ∀ A ∈ S12,
    ad (E a b) A ∈ S12 ∧ E a b * A * E a b ∈ S12 := by
  intro a b hab A hA
  rw [mem_S12] at hA
  rcases pos_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [mem_S12, ad_apply, quad_apply] <;> omega

lemma S10_closed : ∀ a b : Fin 3, (a, b) ∈ posRoots → ∀ A ∈ S10,
    ad (E a b) A ∈ S10 ∧ E a b * A * E a b ∈ S10 := by
  intro a b hab A hA
  rw [mem_S10] at hA
  rcases pos_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [mem_S10, ad_apply, quad_apply] <;> omega

lemma S21_closed : ∀ a b : Fin 3, (a, b) ∈ posRoots → ∀ A ∈ S21,
    ad (E a b) A ∈ S21 ∧ E a b * A * E a b ∈ S21 := by
  intro a b hab A hA
  rw [mem_S21] at hA
  rcases pos_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [mem_S21, ad_apply, quad_apply] <;> omega

lemma T0_closed_pos : ∀ a b : Fin 3, (a, b) ∈ posRoots → ∀ A ∈ T0,
    ad (E a b) A ∈ T0 ∧ E a b * A * E a b ∈ T0 := by
  intro a b hab A hA
  have hlt : a < b := hab
  have hne : a ≠ b := ne_of_lt hlt
  have hab' : (a, b) ∈ allRoots := hne
  exact T0_closed a b hab' A hA

/-! ### The Z-form is the trace zero lattice -/

lemma vz_le : Hull allRoots (E 0 2) ≤ T0 :=
  hull_le T0 (by simp [mem_T0, E]) T0_closed

lemma vz02 : E 0 2 ∈ Hull allRoots (E 0 2) := hull_self _ _
lemma vz12 : E 1 2 ∈ Hull allRoots (E 0 2) := hull_ad r10 vz02 I1
lemma vz01 : E 0 1 ∈ Hull allRoots (E 0 2) := hull_neg (hull_ad r21 vz02 I2)
lemma vz10 : E 1 0 ∈ Hull allRoots (E 0 2) := hull_quad r10 vz01 I3
lemma vz21 : E 2 1 ∈ Hull allRoots (E 0 2) := hull_quad r21 vz12 I4
lemma vz20 : E 2 0 ∈ Hull allRoots (E 0 2) := hull_quad r20 vz02 I5
lemma vzH1 : E 0 0 - E 1 1 ∈ Hull allRoots (E 0 2) := hull_ad r01 vz10 I6
lemma vzH2 : E 1 1 - E 2 2 ∈ Hull allRoots (E 0 2) := hull_ad r12 vz21 I7

lemma vz_ge (A : Mat3) (h : A 0 0 + A 1 1 + A 2 2 = 0) : A ∈ Hull allRoots (E 0 2) :=
  mem_of_reach _ A h (Or.inr vz01) (Or.inr vz02) (Or.inr vz10) (Or.inr vz12) (Or.inr vz20)
    (Or.inr vz21) (Or.inr vzH1) (Or.inr vzH2)

lemma E_trace (a b : Fin 3) (hab : a ≠ b) : (E a b) 0 0 + (E a b) 1 1 + (E a b) 2 2 = 0 := by
  rcases all_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    simp [E]

lemma dem_le_vz (a b : Fin 3) (hab : a ≠ b) : Hull posRoots (E a b) ≤ Hull allRoots (E 0 2) := by
  refine hull_le _ (vz_ge _ (E_trace a b hab)) ?_
  intro c d hcd A hA
  have hlt : c < d := hcd
  have hne : c ≠ d := ne_of_lt hlt
  have hcd' : (c, d) ∈ allRoots := hne
  exact ⟨hull_ad hcd' hA rfl, hull_quad hcd' hA rfl⟩

/-! ### The six Demazure modules -/

-- generator E 0 2
lemma d02_le : Hull posRoots (E 0 2) ≤ S02 :=
  hull_le S02 (by simp [mem_S02, E]) S02_closed

lemma d02_ge : S02 ≤ Hull posRoots (E 0 2) := by
  intro A hA
  rw [mem_S02] at hA
  obtain ⟨h00, h01, h10, h11, h12, h20, h21, h22⟩ := hA
  exact mem_of_reach _ A (by omega) (Or.inl h01) (Or.inr (hull_self _ _)) (Or.inl h10) (Or.inl h12)
    (Or.inl h20) (Or.inl h21) (Or.inl h00) (Or.inl h22)

lemma S02_sat (m : ℤ) (A : Mat3) (hm : m ≠ 0) (h : m • A ∈ S02) : A ∈ S02 := by
  rw [mem_S02] at h ⊢
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨z hm h1, z hm h2, z hm h3, z hm h4, z hm h5, z hm h6, z hm h7, z hm h8⟩

-- generator E 0 1
lemma d01_le : Hull posRoots (E 0 1) ≤ S01 :=
  hull_le S01 (by simp [mem_S01, E]) S01_closed

lemma d01_01 : E 0 1 ∈ Hull posRoots (E 0 1) := hull_self _ _
lemma d01_02 : E 0 2 ∈ Hull posRoots (E 0 1) := hull_neg (hull_ad p12 d01_01 I8)

lemma d01_ge : S01 ≤ Hull posRoots (E 0 1) := by
  intro A hA
  rw [mem_S01] at hA
  obtain ⟨h00, h10, h11, h12, h20, h21, h22⟩ := hA
  exact mem_of_reach _ A (by omega) (Or.inr d01_01) (Or.inr d01_02) (Or.inl h10) (Or.inl h12)
    (Or.inl h20) (Or.inl h21) (Or.inl h00) (Or.inl h22)

lemma S01_sat (m : ℤ) (A : Mat3) (hm : m ≠ 0) (h : m • A ∈ S01) : A ∈ S01 := by
  rw [mem_S01] at h ⊢
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  obtain ⟨h1, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨z hm h1, z hm h3, z hm h4, z hm h5, z hm h6, z hm h7, z hm h8⟩

-- generator E 1 2
lemma d12_le : Hull posRoots (E 1 2) ≤ S12 :=
  hull_le S12 (by simp [mem_S12, E]) S12_closed

lemma d12_12 : E 1 2 ∈ Hull posRoots (E 1 2) := hull_self _ _
lemma d12_02 : E 0 2 ∈ Hull posRoots (E 1 2) := hull_ad p01 d12_12 I9

lemma d12_ge : S12 ≤ Hull posRoots (E 1 2) := by
  intro A hA
  rw [mem_S12] at hA
  obtain ⟨h00, h01, h10, h11, h20, h21, h22⟩ := hA
  exact mem_of_reach _ A (by omega) (Or.inl h01) (Or.inr d12_02) (Or.inl h10) (Or.inr d12_12)
    (Or.inl h20) (Or.inl h21) (Or.inl h00) (Or.inl h22)

lemma S12_sat (m : ℤ) (A : Mat3) (hm : m ≠ 0) (h : m • A ∈ S12) : A ∈ S12 := by
  rw [mem_S12] at h ⊢
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := h
  exact ⟨z hm h1, z hm h2, z hm h3, z hm h4, z hm h6, z hm h7, z hm h8⟩

-- generator E 1 0
lemma d10_le : Hull posRoots (E 1 0) ≤ S10 :=
  hull_le S10 (by simp [mem_S10, E]) S10_closed

lemma d10_10 : E 1 0 ∈ Hull posRoots (E 1 0) := hull_self _ _
lemma d10_01 : E 0 1 ∈ Hull posRoots (E 1 0) := hull_quad p01 d10_10 I10
lemma d10_H1 : E 0 0 - E 1 1 ∈ Hull posRoots (E 1 0) := hull_ad p01 d10_10 I6
lemma d10_12 : E 1 2 ∈ Hull posRoots (E 1 0) := hull_neg (hull_ad p02 d10_10 I11)
lemma d10_02 : E 0 2 ∈ Hull posRoots (E 1 0) := hull_neg (hull_ad p12 d10_01 I8)

lemma d10_ge : S10 ≤ Hull posRoots (E 1 0) := by
  intro A hA
  rw [mem_S10] at hA
  obtain ⟨h20, h21, h22, h4⟩ := hA
  exact mem_of_reach _ A (by omega) (Or.inr d10_01) (Or.inr d10_02) (Or.inr d10_10) (Or.inr d10_12)
    (Or.inl h20) (Or.inl h21) (Or.inr d10_H1) (Or.inl h22)

lemma S10_sat (m : ℤ) (A : Mat3) (hm : m ≠ 0) (h : m • A ∈ S10) : A ∈ S10 := by
  rw [mem_S10] at h ⊢
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨z hm h1, z hm h2, z hm h3, z hm (by rw [mul_add]; exact h4)⟩

-- generator E 2 1
lemma d21_le : Hull posRoots (E 2 1) ≤ S21 :=
  hull_le S21 (by simp [mem_S21, E]) S21_closed

lemma d21_21 : E 2 1 ∈ Hull posRoots (E 2 1) := hull_self _ _
lemma d21_12 : E 1 2 ∈ Hull posRoots (E 2 1) := hull_quad p12 d21_21 I12
lemma d21_H2 : E 1 1 - E 2 2 ∈ Hull posRoots (E 2 1) := hull_ad p12 d21_21 I7
lemma d21_01 : E 0 1 ∈ Hull posRoots (E 2 1) := hull_ad p02 d21_21 I13
lemma d21_02 : E 0 2 ∈ Hull posRoots (E 2 1) := hull_ad p01 d21_12 I9

lemma d21_ge : S21 ≤ Hull posRoots (E 2 1) := by
  intro A hA
  rw [mem_S21] at hA
  obtain ⟨h00, h10, h20, h4⟩ := hA
  exact mem_of_reach _ A (by omega) (Or.inr d21_01) (Or.inr d21_02) (Or.inl h10) (Or.inr d21_12)
    (Or.inl h20) (Or.inr d21_21) (Or.inl h00) (Or.inr d21_H2)

lemma S21_sat (m : ℤ) (A : Mat3) (hm : m ≠ 0) (h : m • A ∈ S21) : A ∈ S21 := by
  rw [mem_S21] at h ⊢
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨z hm h1, z hm h2, z hm h3, z hm (by rw [mul_add]; exact h4)⟩

-- generator E 2 0
lemma d20_le : Hull posRoots (E 2 0) ≤ T0 :=
  hull_le T0 (by simp [mem_T0, E]) T0_closed_pos

lemma d20_20 : E 2 0 ∈ Hull posRoots (E 2 0) := hull_self _ _
lemma d20_21 : E 2 1 ∈ Hull posRoots (E 2 0) := hull_neg (hull_ad p01 d20_20 I14)
lemma d20_10 : E 1 0 ∈ Hull posRoots (E 2 0) := hull_ad p12 d20_20 I15
lemma d20_02 : E 0 2 ∈ Hull posRoots (E 2 0) := hull_quad p02 d20_20 I16
lemma d20_01 : E 0 1 ∈ Hull posRoots (E 2 0) := hull_quad p01 d20_10 I10
lemma d20_H1 : E 0 0 - E 1 1 ∈ Hull posRoots (E 2 0) := hull_ad p01 d20_10 I6
lemma d20_12 : E 1 2 ∈ Hull posRoots (E 2 0) := hull_quad p12 d20_21 I12
lemma d20_H2 : E 1 1 - E 2 2 ∈ Hull posRoots (E 2 0) := hull_ad p12 d20_21 I7

lemma d20_ge : T0 ≤ Hull posRoots (E 2 0) := by
  intro A hA
  rw [mem_T0] at hA
  exact mem_of_reach _ A hA (Or.inr d20_01) (Or.inr d20_02) (Or.inr d20_10) (Or.inr d20_12)
    (Or.inr d20_20) (Or.inr d20_21) (Or.inr d20_H1) (Or.inr d20_H2)

lemma T0_sat (m : ℤ) (A : Mat3) (hm : m ≠ 0) (h : m • A ∈ T0) : A ∈ T0 := by
  rw [mem_T0] at h ⊢
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  exact z hm (by rw [mul_add, mul_add]; exact h)

/-! ### Complements -/

/-- Matrices whose entries at the positions of the list vanish. -/
def Z (L : List (Fin 3 × Fin 3)) : Submodule ℤ Mat3 where
  carrier := {A | ∀ p ∈ L, A p.1 p.2 = 0}
  add_mem' := by
    intro A B hA hB
    have hA' : ∀ p ∈ L, A p.1 p.2 = 0 := hA
    have hB' : ∀ p ∈ L, B p.1 p.2 = 0 := hB
    show ∀ p ∈ L, (A + B) p.1 p.2 = 0
    intro p hp
    rw [Matrix.add_apply, hA' p hp, hB' p hp, add_zero]
  zero_mem' := by
    show ∀ p ∈ L, (0 : Mat3) p.1 p.2 = 0
    intro p _
    simp
  smul_mem' := by
    intro c A hA
    have hA' : ∀ p ∈ L, A p.1 p.2 = 0 := hA
    show ∀ p ∈ L, (c • A) p.1 p.2 = 0
    intro p hp
    rw [Matrix.smul_apply, hA' p hp, smul_zero]

lemma mem_Z {L : List (Fin 3 × Fin 3)} {A : Mat3} : A ∈ Z L ↔ ∀ p ∈ L, A p.1 p.2 = 0 := Iff.rfl

lemma compl_of (D C : Submodule ℤ Mat3) (hD : D ≤ Hull allRoots (E 0 2)) (hC : C ≤ T0)
    (hinf : ∀ A, A ∈ D → A ∈ C → A = 0)
    (hsup : ∀ A : Mat3, A 0 0 + A 1 1 + A 2 2 = 0 → ∃ P ∈ D, ∃ Q ∈ C, P + Q = A) :
    D ⊓ C = ⊥ ∧ D ⊔ C = Hull allRoots (E 0 2) := by
  constructor
  · rw [eq_bot_iff]
    intro A hA
    obtain ⟨hAD, hAC⟩ := Submodule.mem_inf.mp hA
    rw [Submodule.mem_bot]
    exact hinf A hAD hAC
  · apply le_antisymm
    · exact sup_le hD (fun A hA => vz_ge A (mem_T0.mp (hC hA)))
    · intro A hA
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := hsup A (mem_T0.mp (vz_le hA))
      rw [← hPQ]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hP) (Submodule.mem_sup_right hQ)

lemma c02 : ∃ C : Submodule ℤ Mat3, Hull posRoots (E 0 2) ⊓ C = ⊥ ∧
    Hull posRoots (E 0 2) ⊔ C = Hull allRoots (E 0 2) := by
  refine ⟨Z [(0, 2)] ⊓ T0,
    compl_of _ _ (dem_le_vz 0 2 (by decide)) inf_le_right ?_ ?_⟩
  · intro A hAD hAC
    have hS := mem_S02.mp (d02_le hAD)
    obtain ⟨hZ, hT⟩ := Submodule.mem_inf.mp hAC
    rw [mem_Z] at hZ
    rw [mem_T0] at hT
    have e1 : A 0 2 = 0 := hZ (0, 2) (by decide)
    ext k l
    fin_cases k <;> fin_cases l <;> simp <;> omega
  · intro A htr
    refine ⟨A 0 2 • E 0 2, ?_,
      A 0 1 • E 0 1 + A 1 0 • E 1 0 + A 1 2 • E 1 2 + A 2 0 • E 2 0 + A 2 1 • E 2 1 + A 0 0 • (E 0 0 - E 1 1) + (-A 2 2) • (E 1 1 - E 2 2), ?_, ?_⟩
    · exact (Submodule.smul_mem _ _ (hull_self _ _))
    · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [mem_Z]
        intro p hp
        simp at hp
        subst hp
        simp [E]
      · rw [mem_T0]
        simp [E]
    · conv_rhs => rw [dec_full A htr]
      abel

lemma c01 : ∃ C : Submodule ℤ Mat3, Hull posRoots (E 0 1) ⊓ C = ⊥ ∧
    Hull posRoots (E 0 1) ⊔ C = Hull allRoots (E 0 2) := by
  refine ⟨Z [(0, 1), (0, 2)] ⊓ T0,
    compl_of _ _ (dem_le_vz 0 1 (by decide)) inf_le_right ?_ ?_⟩
  · intro A hAD hAC
    have hS := mem_S01.mp (d01_le hAD)
    obtain ⟨hZ, hT⟩ := Submodule.mem_inf.mp hAC
    rw [mem_Z] at hZ
    rw [mem_T0] at hT
    have e1 : A 0 1 = 0 := hZ (0, 1) (by decide)
    have e2 : A 0 2 = 0 := hZ (0, 2) (by decide)
    ext k l
    fin_cases k <;> fin_cases l <;> simp <;> omega
  · intro A htr
    refine ⟨A 0 1 • E 0 1 + A 0 2 • E 0 2, ?_,
      A 1 0 • E 1 0 + A 1 2 • E 1 2 + A 2 0 • E 2 0 + A 2 1 • E 2 1 + A 0 0 • (E 0 0 - E 1 1) + (-A 2 2) • (E 1 1 - E 2 2), ?_, ?_⟩
    · exact (Submodule.add_mem _ (Submodule.smul_mem _ _ d01_01)
        (Submodule.smul_mem _ _ d01_02))
    · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [mem_Z]
        intro p hp
        simp at hp
        rcases hp with rfl | rfl <;> simp [E]
      · rw [mem_T0]
        simp [E]
    · conv_rhs => rw [dec_full A htr]
      abel

lemma c12 : ∃ C : Submodule ℤ Mat3, Hull posRoots (E 1 2) ⊓ C = ⊥ ∧
    Hull posRoots (E 1 2) ⊔ C = Hull allRoots (E 0 2) := by
  refine ⟨Z [(1, 2), (0, 2)] ⊓ T0,
    compl_of _ _ (dem_le_vz 1 2 (by decide)) inf_le_right ?_ ?_⟩
  · intro A hAD hAC
    have hS := mem_S12.mp (d12_le hAD)
    obtain ⟨hZ, hT⟩ := Submodule.mem_inf.mp hAC
    rw [mem_Z] at hZ
    rw [mem_T0] at hT
    have e1 : A 1 2 = 0 := hZ (1, 2) (by decide)
    have e2 : A 0 2 = 0 := hZ (0, 2) (by decide)
    ext k l
    fin_cases k <;> fin_cases l <;> simp <;> omega
  · intro A htr
    refine ⟨A 1 2 • E 1 2 + A 0 2 • E 0 2, ?_,
      A 0 1 • E 0 1 + A 1 0 • E 1 0 + A 2 0 • E 2 0 + A 2 1 • E 2 1 + A 0 0 • (E 0 0 - E 1 1) + (-A 2 2) • (E 1 1 - E 2 2), ?_, ?_⟩
    · exact (Submodule.add_mem _ (Submodule.smul_mem _ _ d12_12)
        (Submodule.smul_mem _ _ d12_02))
    · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [mem_Z]
        intro p hp
        simp at hp
        rcases hp with rfl | rfl <;> simp [E]
      · rw [mem_T0]
        simp [E]
    · conv_rhs => rw [dec_full A htr]
      abel

lemma c10 : ∃ C : Submodule ℤ Mat3, Hull posRoots (E 1 0) ⊓ C = ⊥ ∧
    Hull posRoots (E 1 0) ⊔ C = Hull allRoots (E 0 2) := by
  refine ⟨Z [(0, 1), (0, 2), (1, 0), (1, 2), (0, 0)] ⊓ T0,
    compl_of _ _ (dem_le_vz 1 0 (by decide)) inf_le_right ?_ ?_⟩
  · intro A hAD hAC
    have hS := mem_S10.mp (d10_le hAD)
    obtain ⟨hZ, hT⟩ := Submodule.mem_inf.mp hAC
    rw [mem_Z] at hZ
    rw [mem_T0] at hT
    have e1 : A 0 1 = 0 := hZ (0, 1) (by decide)
    have e2 : A 0 2 = 0 := hZ (0, 2) (by decide)
    have e3 : A 1 0 = 0 := hZ (1, 0) (by decide)
    have e4 : A 1 2 = 0 := hZ (1, 2) (by decide)
    have e5 : A 0 0 = 0 := hZ (0, 0) (by decide)
    ext k l
    fin_cases k <;> fin_cases l <;> simp <;> omega
  · intro A htr
    refine ⟨A 0 1 • E 0 1 + A 0 2 • E 0 2 + A 1 0 • E 1 0 + A 1 2 • E 1 2 + A 0 0 • (E 0 0 - E 1 1), ?_,
      A 2 0 • E 2 0 + A 2 1 • E 2 1 + (-A 2 2) • (E 1 1 - E 2 2), ?_, ?_⟩
    · exact (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ d10_01)
        (Submodule.smul_mem _ _ d10_02))
        (Submodule.smul_mem _ _ d10_10))
        (Submodule.smul_mem _ _ d10_12))
        (Submodule.smul_mem _ _ d10_H1))
    · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [mem_Z]
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [E]
      · rw [mem_T0]
        simp [E]
    · conv_rhs => rw [dec_full A htr]
      abel

lemma c21 : ∃ C : Submodule ℤ Mat3, Hull posRoots (E 2 1) ⊓ C = ⊥ ∧
    Hull posRoots (E 2 1) ⊔ C = Hull allRoots (E 0 2) := by
  refine ⟨Z [(0, 1), (0, 2), (1, 2), (2, 1), (2, 2)] ⊓ T0,
    compl_of _ _ (dem_le_vz 2 1 (by decide)) inf_le_right ?_ ?_⟩
  · intro A hAD hAC
    have hS := mem_S21.mp (d21_le hAD)
    obtain ⟨hZ, hT⟩ := Submodule.mem_inf.mp hAC
    rw [mem_Z] at hZ
    rw [mem_T0] at hT
    have e1 : A 0 1 = 0 := hZ (0, 1) (by decide)
    have e2 : A 0 2 = 0 := hZ (0, 2) (by decide)
    have e3 : A 1 2 = 0 := hZ (1, 2) (by decide)
    have e4 : A 2 1 = 0 := hZ (2, 1) (by decide)
    have e5 : A 2 2 = 0 := hZ (2, 2) (by decide)
    ext k l
    fin_cases k <;> fin_cases l <;> simp <;> omega
  · intro A htr
    refine ⟨A 0 1 • E 0 1 + A 0 2 • E 0 2 + A 1 2 • E 1 2 + A 2 1 • E 2 1 + (-A 2 2) • (E 1 1 - E 2 2), ?_,
      A 1 0 • E 1 0 + A 2 0 • E 2 0 + A 0 0 • (E 0 0 - E 1 1), ?_, ?_⟩
    · exact (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ d21_01)
        (Submodule.smul_mem _ _ d21_02))
        (Submodule.smul_mem _ _ d21_12))
        (Submodule.smul_mem _ _ d21_21))
        (Submodule.smul_mem _ _ d21_H2))
    · refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [mem_Z]
        intro p hp
        simp at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [E]
      · rw [mem_T0]
        simp [E]
    · conv_rhs => rw [dec_full A htr]
      abel

lemma c20 : ∃ C : Submodule ℤ Mat3, Hull posRoots (E 2 0) ⊓ C = ⊥ ∧
    Hull posRoots (E 2 0) ⊔ C = Hull allRoots (E 0 2) := by
  refine ⟨⊥, by simp, ?_⟩
  rw [sup_bot_eq]
  exact le_antisymm (dem_le_vz 2 0 (by decide)) (fun A hA => d20_ge (vz_le hA))

end OMA.P_wp_demazure

open OMA.S_wp_demazure_conjecture_on_representations_of_algebraic_groups_over_the_integers
open OMA.P_wp_demazure

theorem OMA.solution :
    type_of% @OMA.S_wp_demazure_conjecture_on_representations_of_algebraic_groups_over_the_integers.main := by
  refine ⟨fun a b hab A => ⟨dp2 a b hab A, dp3 a b hab A⟩, fun A => ?_, fun a b hab => ?_⟩
  · rw [Matrix.trace_fin_three]
    exact ⟨fun h => mem_T0.mp (vz_le h), fun h => vz_ge A h⟩
  · refine ⟨dem_le_vz a b hab, ?_⟩
    rcases all_cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
    · exact ⟨c01, fun m A hm _ h => d01_ge (S01_sat m A hm (d01_le h))⟩
    · exact ⟨c12, fun m A hm _ h => d12_ge (S12_sat m A hm (d12_le h))⟩
    · exact ⟨c02, fun m A hm _ h => d02_ge (S02_sat m A hm (d02_le h))⟩
    · exact ⟨c10, fun m A hm _ h => d10_ge (S10_sat m A hm (d10_le h))⟩
    · exact ⟨c21, fun m A hm _ h => d21_ge (S21_sat m A hm (d21_le h))⟩
    · exact ⟨c20, fun m A hm _ h => d20_ge (T0_sat m A hm (d20_le h))⟩
