import OMAStatements.S_mo_91650
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_91650

section
variable {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]

theorem proj_same {p : ℕ} {a : A} (h : a ∈ 𝒜 p) : GradedRing.proj 𝒜 p a = a := by
  rw [GradedRing.proj_apply]; exact DirectSum.decompose_of_mem_same 𝒜 h

theorem proj_ne {p i : ℕ} {a : A} (h : a ∈ 𝒜 p) (hi : p ≠ i) : GradedRing.proj 𝒜 i a = 0 := by
  rw [GradedRing.proj_apply]; exact DirectSum.decompose_of_mem_ne 𝒜 h hi

theorem proj_mem (i : ℕ) (a : A) : GradedRing.proj 𝒜 i a ∈ 𝒜 i := by
  rw [GradedRing.proj_apply]; exact SetLike.coe_mem _

variable (d : ℕ) (deg : A →+ ℚ) (hdeg : ∀ i, i ≠ d → ∀ a ∈ 𝒜 i, deg a = 0)
include hdeg

theorem deg_proj (a : A) : deg a = deg (GradedRing.proj 𝒜 d a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    by_cases h : i = d
    · subst h; rw [proj_same 𝒜 m.2]
    · rw [proj_ne 𝒜 m.2 h, hdeg i h _ m.2, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem deg_left {p : ℕ} (hp : p ≤ d) {a : A} (ha : a ∈ 𝒜 p) (b : A) :
    deg (a * b) = deg (a * GradedRing.proj 𝒜 (d - p) b) := by
  rw [deg_proj 𝒜 d deg hdeg (a * b), GradedRing.proj_apply, GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 ha hp]

theorem deg_right {p : ℕ} (hp : p ≤ d) (a : A) {b : A} (hb : b ∈ 𝒜 (d - p)) :
    deg (a * b) = deg (GradedRing.proj 𝒜 p a * b) := by
  rw [deg_proj 𝒜 d deg hdeg (a * b), GradedRing.proj_apply, GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 hb (Nat.sub_le d p), Nat.sub_sub_self hp]

theorem big {p : ℕ} (hp : d < p) {a : A} (ha : a ∈ 𝒜 p) : a ∈ numIdeal deg := by
  intro b
  rw [deg_proj 𝒜 d deg hdeg (a * b), GradedRing.proj_apply,
    DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 ha (by omega), map_zero]

theorem homog (a : A) (ha : a ∈ numIdeal deg) (i : ℕ) :
    GradedRing.proj 𝒜 i a ∈ numIdeal deg := by
  by_cases hi : i ≤ d
  · intro b
    rw [deg_left 𝒜 d deg hdeg hi (proj_mem 𝒜 i a) b,
      ← deg_right 𝒜 d deg hdeg hi a (proj_mem 𝒜 _ b)]
    exact ha _
  · exact big 𝒜 d deg hdeg (by omega) (proj_mem 𝒜 i a)
end

theorem tors {K : Type} [CommRing K] (χ : K →+ ℤ) (m : ℤ) (x : K) (hm : m ≠ 0)
    (h : m • x ∈ numIdeal χ) : x ∈ numIdeal χ := by
  intro y
  have := h y
  rw [smul_mul_assoc, map_zsmul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hm

theorem num_zero {K : Type} [CommRing K] (χ : K →+ ℤ) (x : K)
    (h : x ∈ numIdeal χ) : χ x = 0 := by
  have := h 1
  rwa [mul_one] at this

end OMA_Helpers

open OMA.S_mo_91650 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_91650.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ 𝒜 _ d deg ch td χ hdeg htd hχ
    have key : ∀ x, x ∈ numIdeal χ ↔ ch x ∈ numIdeal deg := by
      intro x
      constructor
      · intro h y
        obtain ⟨u, rfl⟩ := htd
        have := h (ch.symm (y * ↑u⁻¹))
        rw [hχ, map_mul ch, RingEquiv.apply_symm_apply] at this
        rwa [mul_assoc, mul_assoc, Units.inv_mul, mul_one] at this
      · intro h y
        rw [hχ, map_mul ch, mul_assoc]
        exact h _
    have hom := homog 𝒜 d deg hdeg
    refine ⟨key, ⟨Ideal.quotientEquiv _ _ ch ?_⟩, hom, ?_, ?_, ?_⟩
    · ext a
      refine Iff.trans ?_ (Ideal.mem_map_of_equiv ch a).symm
      constructor
      · intro h
        exact ⟨ch.symm a, (key _).2 (by rwa [RingEquiv.apply_symm_apply]),
          RingEquiv.apply_symm_apply _ _⟩
      · rintro ⟨x, hx, rfl⟩
        exact (key x).1 hx
    · intro p a ha
      refine ⟨fun hp => ⟨fun h b _ => h b, fun h b => ?_⟩, fun hp => big 𝒜 d deg hdeg hp ha⟩
      rw [deg_left 𝒜 d deg hdeg hp ha b]
      exact h _ (proj_mem 𝒜 _ b)
    · intro p x hx
      constructor
      · intro h
        refine ⟨ch.symm (GradedRing.proj 𝒜 p (ch x)),
          (key _).2 (by rwa [RingEquiv.apply_symm_apply]), ?_⟩
        intro i hi
        rw [map_sub, RingEquiv.apply_symm_apply, map_sub]
        by_cases hip : i = p
        · subst hip
          rw [proj_same 𝒜 (proj_mem 𝒜 i (ch x)), sub_self]
        · rw [proj_ne 𝒜 (proj_mem 𝒜 p (ch x)) (Ne.symm hip), hx i (by omega), sub_zero]
      · rintro ⟨n, hn, h⟩
        have := h p (Nat.lt_succ_self p)
        rw [map_sub, map_sub, sub_eq_zero] at this
        rw [this]
        exact hom _ ((key n).1 hn) p
    · intro p a ha
      refine ⟨ch.symm a, ?_, ?_⟩
      · intro i hi
        rw [RingEquiv.apply_symm_apply]
        exact proj_ne 𝒜 ha (by omega)
      · rw [RingEquiv.apply_symm_apply]
        exact proj_same 𝒜 ha
  · intro K _ χ F pt hpt h1 hF
    refine ⟨tors χ, ?_, ?_⟩
    · rintro m x hm ⟨f, hf, h⟩
      refine ⟨χ x • pt, F.zsmul_mem hpt _, tors χ m _ hm ?_⟩
      have h2 := num_zero χ _ h
      rw [map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] at h2
      have h3 := (numIdeal χ).add_mem h (hF f hf)
      rw [← h2] at h3
      have e : m • (x - χ x • pt) = m • x - f + (f - (m * χ x) • pt) := by
        rw [smul_sub, smul_smul]; abel
      rw [e]; exact h3
    · intro y hy
      refine ⟨χ y, hF y hy, ?_⟩
      intro k hk
      have := num_zero χ _ hk
      rw [map_sub, map_zsmul, smul_eq_mul, h1, mul_one] at this
      omega
