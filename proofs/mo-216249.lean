import OMAStatements.S_mo_216249

open Polynomial OMA.S_mo_216249

namespace O270M216249

variable {K : Type} [Field K]

lemma memTX (b : K[X]) (D : (K[X] × K[X]) × (K[X] × K[X])) :
    D ∈ TX b ↔ 2 * b * D.2.2 = derivative b * D.1.1 ∧ 2 * D.2.1 = derivative b * D.1.2 := by
  unfold TX mulA
  simp only [Set.mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

lemma two_ne (h2 : (2 : K) ≠ 0) : (2 : K[X]) ≠ 0 := by
  intro h
  apply h2
  have : C (2 : K) = 0 := by rw [map_ofNat C 2]; exact h
  exact C_eq_zero.1 this

lemma negself (h2 : (2 : K) ≠ 0) (x : K[X]) : -x = x ↔ x = 0 := by
  constructor
  · intro h
    have h' : 2 * x = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h').resolve_left (two_ne h2)
  · intro h; rw [h, neg_zero]

lemma sig_fix (h2 : (2 : K) ≠ 0) (D : (K[X] × K[X]) × (K[X] × K[X])) :
    sig D = D ↔ D.1.2 = 0 ∧ D.2.1 = 0 := by
  obtain ⟨⟨a, c⟩, ⟨e, g⟩⟩ := D
  simp only [sig, Prod.mk.injEq, true_and, and_true]
  rw [negself h2, negself h2]

lemma sig_anti (h2 : (2 : K) ≠ 0) (D : (K[X] × K[X]) × (K[X] × K[X])) :
    sig D = -D ↔ D.1.1 = 0 ∧ D.2.2 = 0 := by
  obtain ⟨⟨a, c⟩, ⟨e, g⟩⟩ := D
  simp only [sig, Prod.neg_mk, Prod.mk.injEq, and_true, true_and]
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨(negself h2 a).1 h1.symm, (negself h2 g).1 h3.symm⟩
  · rintro ⟨h1, h3⟩
    subst h1; subst h3
    simp

lemma half (h2 : (2 : K) ≠ 0) : (2 : K[X]) * C (2⁻¹ : K) = 1 := by
  rw [← map_ofNat C 2, ← C_mul, mul_inv_cancel₀ h2, C_1]

lemma b_ne (b : K[X]) (hc : IsCoprime b (derivative b)) : b ≠ 0 := by
  rintro rfl
  rw [derivative_zero, isCoprime_zero_left] at hc
  exact not_isUnit_zero hc

lemma dvd_a (b : K[X]) (hc : IsCoprime b (derivative b)) (D : (K[X] × K[X]) × (K[X] × K[X]))
    (hD : D ∈ TX b) : b ∣ D.1.1 := by
  rw [memTX] at hD
  exact hc.dvd_of_dvd_mul_left ⟨2 * D.2.2, by linear_combination -hD.1⟩

end O270M216249

open O270M216249 in
theorem OMA.solution : type_of% @OMA.S_mo_216249.main := by
  intro K _ b h2 hc
  have h2' := two_ne h2
  have hb := b_ne b hc
  refine ⟨fun D hD => ?_, fun D hD _ => ?_, fun a0 ha0 => ?_, fun D _ hs => ?_, fun a1 => ?_,
    fun x y => ?_⟩
  · obtain ⟨⟨a, c⟩, ⟨e, g⟩⟩ := D
    rw [memTX] at hD
    simp only at hD
    refine ⟨(((a, 0), (0, g)), ((0, c), (e, 0))), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [memTX]; exact ⟨hD.1, by simp⟩
    · rw [memTX]; exact ⟨by simp, hD.2⟩
    · simp [sig]
    · simp [sig]
    · simp
    · rintro ⟨P1, P2⟩ ⟨_, _, hs1, hs2, hsum⟩
      rw [sig_fix h2] at hs1
      rw [sig_anti h2] at hs2
      obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ := P1
      obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩ := P2
      simp only at hs1 hs2
      obtain ⟨rfl, rfl⟩ := hs1
      obtain ⟨rfl, rfl⟩ := hs2
      simp only [Prod.mk_add_mk, Prod.mk.injEq, add_zero, zero_add] at hsum
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hsum
      rfl
  · exact ⟨((sig_fix h2 D).1 ‹_›).1, dvd_a b hc D hD⟩
  · obtain ⟨γ, rfl⟩ := ha0
    refine ⟨((b * γ, 0), (0, C (2⁻¹ : K) * derivative b * γ)), ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [memTX]
      refine ⟨?_, by simp⟩
      simp only
      linear_combination (b * derivative b * γ) * half h2
    · rw [sig_fix h2]; exact ⟨rfl, rfl⟩
    · rintro ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ ⟨hD, hs, h1⟩
      rw [sig_fix h2] at hs
      rw [memTX] at hD
      simp only at hs hD h1
      obtain ⟨rfl, rfl⟩ := hs
      subst h1
      have : (2 * b) * p4 = (2 * b) * (C (2⁻¹ : K) * derivative b * γ) := by
        linear_combination hD.1 - (b * derivative b * γ) * half h2
      have h4 := mul_left_cancel₀ (mul_ne_zero h2' hb) this
      rw [h4]
  · exact ((sig_anti h2 D).1 hs).1
  · refine ⟨((0, a1), (C (2⁻¹ : K) * derivative b * a1, 0)), ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [memTX]
      refine ⟨by simp, ?_⟩
      simp only
      linear_combination (derivative b * a1) * half h2
    · rw [sig_anti h2]; exact ⟨rfl, rfl⟩
    · rintro ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ ⟨hD, hs, h1⟩
      rw [sig_anti h2] at hs
      rw [memTX] at hD
      simp only at hs hD h1
      obtain ⟨rfl, rfl⟩ := hs
      subst h1
      have : (2 : K[X]) * p3 = 2 * (C (2⁻¹ : K) * derivative b * p2) := by
        linear_combination hD.2 - (derivative b * p2) * half h2
      have h3 := mul_left_cancel₀ h2' this
      rw [h3]
  · constructor
    · rintro ⟨D, hD, hDx⟩
      have := dvd_a b hc D hD
      rw [hDx] at this
      simpa using this
    · rintro ⟨γ, hγ⟩
      refine ⟨((x.1 - y.1, x.2 - y.2), (C (2⁻¹ : K) * derivative b * (x.2 - y.2),
        C (2⁻¹ : K) * derivative b * γ)), ?_, rfl⟩
      rw [memTX]
      simp only
      refine ⟨?_, ?_⟩
      · rw [hγ]; linear_combination (b * derivative b * γ) * half h2
      · linear_combination (derivative b * (x.2 - y.2)) * half h2
