import OMAStatements.S_mo_463545
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_463545

lemma orth (G : Type) [AddCommGroup G] (H : AddSubgroup G) [Fintype H]
    (χ : AddChar G ℂ) :
    (∑ x : H, χ x.val) =
      @ite ℂ (inPerp H χ) (Classical.propDecidable _) (Fintype.card H : ℂ) 0 := by
  classical
  split_ifs with h
  · rw [Finset.sum_congr rfl (fun x _ => h x.val x.2)]
    simp
  · unfold inPerp at h
    push Not at h
    obtain ⟨a, ha, hne⟩ := h
    have key : χ a * (∑ x : H, χ x.val) = ∑ x : H, χ x.val := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (⟨a, ha⟩ : H)) _ _ (fun x => ?_)
      simp [AddChar.map_add_eq_mul]
    have h2 : (χ a - 1) * (∑ x : H, χ x.val) = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

lemma sum_sub (G : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H]
    (f : G → ℂ) :
    (∑ x : G, @ite ℂ (x ∈ H) (Classical.propDecidable _) (f x) 0) = ∑ x : H, f x.val := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp) f

lemma count (G : Type) [AddCommGroup G] [Fintype G] (H : AddSubgroup G) [Fintype H] :
    (∑ x : G, @ite ℂ (x ∈ H) (Classical.propDecidable _) 1 0) = (Fintype.card H : ℂ) := by
  rw [sum_sub G H (fun _ => 1)]
  simp

end OMA_Helpers

open OMA.S_mo_463545 in
theorem OMA.solution : type_of% @OMA.S_mo_463545.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ H _ χ
    exact OMA_Helpers.orth G H χ
  · intro G _ _ f t χ
    unfold dft
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight t) _ _ (fun x => ?_)
    have h : χ x = χ t * χ (x - t) := by
      rw [← AddChar.map_add_eq_mul, add_sub_cancel]
    simp only [Equiv.subRight_apply]
    rw [h]
    ring
  · intro G _ _ H _ ψ χ f
    rw [← OMA_Helpers.orth G H (ψ * χ), ← OMA_Helpers.sum_sub G H (fun x => (ψ * χ) x)]
    unfold dft
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x ∈ H <;> simp [f, hx, AddChar.mul_apply]
  · intro q n g h0 h1 degE hq h
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    rw [← zpow_sub₀ hq0, ← zpow_add₀ hq0] at h
    exact zpow_right_injective₀ (by positivity) hq1.ne' h
  · intro G _ _ H _ t
    refine ⟨?_, OMA_Helpers.count G H⟩
    rw [← OMA_Helpers.count G H]
    exact Fintype.sum_equiv (Equiv.subRight t) _ _ (fun x => rfl)
