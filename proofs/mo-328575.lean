import OMAStatements.S_mo_328575
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_328575

lemma pm {g : ℕ} {p : ℤ} {A B : Fin g → G} {H : G} (h : Rep p A B H ∧ IrrS A B H) :
    (H : Mat) = 1 ∨ (H : Mat) = -1 := by
  obtain ⟨⟨hc, -⟩, hi⟩ := h
  obtain ⟨c, hM⟩ := hi (H : Mat)
    (fun i => ⟨congrArg Subtype.val (hc i).1, congrArg Subtype.val (hc i).2⟩) (Commute.refl _)
  have hd : (H : Mat).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 H.2).2
  rw [hM, Matrix.det_smul] at hd
  simp only [Fintype.card_fin, Matrix.det_one, mul_one] at hd
  rw [sq] at hd
  rcases mul_self_eq_one_iff.1 hd with h | h <;> simp [hM, h]

lemma sq1 {H : G} (h : (H : Mat) = 1 ∨ (H : Mat) = -1) : H ^ (2 : ℤ) = 1 := by
  have : H * H = 1 := by
    apply Subtype.ext
    change (H : Mat) * (H : Mat) = 1
    rcases h with h | h <;> simp [h]
  rw [zpow_two, this]

lemma comm_pm {H : G} (h : (H : Mat) = 1 ∨ (H : Mat) = -1) (M : Mat) : Commute M (H : Mat) := by
  rcases h with h | h <;> rw [h]
  · exact Commute.one_right M
  · exact (Commute.one_right M).neg_right

lemma one {g : ℕ} {p : ℤ} {A B : Fin g → G} {H : G} :
    Rep p A B H ∧ IrrS A B H ↔
      ((H : Mat) = 1 ∨ (H : Mat) = -1) ∧ rel A B = H ^ p ∧ Irr A B := by
  constructor
  · intro h
    exact ⟨pm h, h.1.2, fun M hM => h.2 M hM (comm_pm (pm h) M)⟩
  · rintro ⟨h, hr, hi⟩
    exact ⟨⟨fun i => ⟨Subtype.ext (comm_pm h _).symm, Subtype.ext (comm_pm h _).symm⟩, hr⟩,
      fun M hM _ => hi M hM⟩

lemma zp {H : G} (h : (H : Mat) = 1 ∨ (H : Mat) = -1) (p k : ℤ) : H ^ (p + 2 * k) = H ^ p := by
  rw [zpow_add, zpow_mul, sq1 h, one_zpow, mul_one]

def a : G := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

def b : G := ⟨!![0, 1; -1, 0], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

def m : G := ⟨-1, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · simp
  · simp [Matrix.det_fin_two]⟩

lemma ab : a * b * a⁻¹ * b⁻¹ = m := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (!![Complex.I, 0; 0, -Complex.I] : Mat) * !![0, 1; -1, 0]
    = -1 * !![0, 1; -1, 0] * !![Complex.I, 0; 0, -Complex.I]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

end OMA_Helpers

open OMA.S_mo_328575 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_328575.main := by
  refine ⟨fun g p A B H => one, fun g p k A B H => ?_, ?_, ?_⟩
  · rw [one, one]
    refine and_congr_right fun h => ?_
    rw [zp h]
  · rintro p ⟨k, hk⟩ ⟨A, B, H, h⟩
    obtain ⟨h1, h2, h3⟩ := one.1 h
    have e : H ^ p = 1 := by
      have := zp h1 0 k
      rw [zpow_zero] at this
      rw [← this]; congr 1; omega
    rw [e] at h2
    have hc : A 0 * B 0 = B 0 * A 0 := by
      simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h2
      rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    have hc' : Commute (A 0 : Mat) (B 0 : Mat) := congrArg Subtype.val hc
    obtain ⟨c, hA⟩ := h3 (A 0 : Mat) (fun i => by
      rw [Subsingleton.elim i 0]; exact ⟨Commute.refl _, hc'⟩)
    obtain ⟨d, hB⟩ := h3 (B 0 : Mat) (fun i => by
      rw [Subsingleton.elim i 0]; exact ⟨hc'.symm, Commute.refl _⟩)
    obtain ⟨x, hx⟩ := h3 !![0, 1; 0, 0] (fun i => by
      rw [Subsingleton.elim i 0, hA, hB]
      exact ⟨(Commute.one_right _).smul_right c, (Commute.one_right _).smul_right d⟩)
    have := congrFun (congrFun hx 0) 1
    simp at this
  · rintro p ⟨k, hk⟩
    have hm : ((m : G) : Mat) = 1 ∨ ((m : G) : Mat) = -1 := Or.inr rfl
    refine ⟨fun _ => a, fun _ => b, m, ?_⟩
    rw [← and_assoc]
    refine ⟨one.2 ⟨hm, ?_, ?_⟩, rfl⟩
    · rw [hk, add_comm, zp hm, zpow_one]
      simp only [rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      exact ab
    · intro M hM
      obtain ⟨h1, h2⟩ := hM 0
      have h1' : M * !![Complex.I, 0; 0, -Complex.I] = !![Complex.I, 0; 0, -Complex.I] * M := h1
      have h2' : M * !![0, 1; -1, 0] = !![0, 1; -1, 0] * M := h2
      have e1 := congrFun (congrFun h1' 0) 1
      have e2 := congrFun (congrFun h1' 1) 0
      have e3 := congrFun (congrFun h2' 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
      have hI := Complex.I_ne_zero
      have f1 : M 0 1 = 0 := by
        have : Complex.I * M 0 1 = 0 := by linear_combination (-1/2) * e1
        exact (mul_eq_zero.1 this).resolve_left hI
      have f2 : M 1 0 = 0 := by
        have : Complex.I * M 1 0 = 0 := by linear_combination (1/2) * e2
        exact (mul_eq_zero.1 this).resolve_left hI
      refine ⟨M 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [f1, f2, e3]
