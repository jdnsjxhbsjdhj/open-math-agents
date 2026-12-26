import OMAStatements.S_mo_422732
import Mathlib

namespace OMA_Helpers

theorem ar {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {N : Type}
    [AddCommGroup N] [Module A N] [Module.Finite A N] (K : Submodule A N) :
    ∃ c : ℕ, ∀ (n : ℕ) (x : N), x ∈ K → x ∈ (I ^ (n + c) • ⊤ : Submodule A N) →
      x ∈ I ^ n • K := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I K
  refine ⟨c, fun n x hK hx => ?_⟩
  have h : x ∈ (I ^ (n + c) • ⊤ ⊓ K : Submodule A N) := ⟨hx, hK⟩
  rw [hc (n + c) (Nat.le_add_left _ _), Nat.add_sub_cancel] at h
  exact Submodule.smul_mono le_rfl inf_le_right h

theorem tele {A : Type} [CommRing A] (I : Ideal A) {N : Type}
    [AddCommGroup N] [Module A N] (R K : Submodule A N) (x : ℕ → N)
    (h : ∀ n, x (n + 1) - x n ∈ R ⊔ I ^ n • K) (n k : ℕ) :
    x (n + k) - x n ∈ R ⊔ I ^ n • K := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x (n + k + 1) - x (n + k) ∈ R ⊔ I ^ n • K :=
      sup_le_sup_left (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right n k))) R
        (h (n + k))
    have h2 := add_mem h1 ih
    rwa [sub_add_sub_cancel] at h2

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_422732.main := by
  intro A _ _ I M N P _ _ _ _ _ _ _ _ f g hgf
  have hR : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨m, rfl⟩
    exact LinearMap.congr_fun hgf m
  have H1 : ∃ c : ℕ, ∀ (n : ℕ) (x : N), g x ∈ (I ^ (n + c) • ⊤ : Submodule A P) →
        ∃ y : N, g y = 0 ∧ x - y ∈ (I ^ n • ⊤ : Submodule A N) := by
    obtain ⟨c, hc⟩ := ar I (LinearMap.range g)
    refine ⟨c, fun n x hx => ?_⟩
    have h := hc n (g x) ⟨x, rfl⟩ hx
    rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at h
    obtain ⟨w, hw, hwx⟩ := h
    refine ⟨x - w, by rw [map_sub, hwx, sub_self], ?_⟩
    rw [sub_sub_cancel]
    exact hw
  have H2 : ∃ c : ℕ, ∀ (n : ℕ) (x : N), g x = 0 →
        x ∈ LinearMap.range f ⊔ (I ^ (n + c) • ⊤ : Submodule A N) →
        x ∈ LinearMap.range f ⊔ I ^ n • LinearMap.ker g := by
    obtain ⟨c, hc⟩ := ar I (LinearMap.ker g)
    refine ⟨c, fun n x hx h => ?_⟩
    obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.1 h
    refine Submodule.add_mem_sup hr (hc n w ?_ hw)
    have h0 : g r = 0 := hR hr
    rw [map_add, h0, zero_add] at hx
    exact hx
  refine ⟨H1, H2, ?_, ?_⟩
  · intro x hx hd
    obtain ⟨c, hc⟩ := H1
    obtain ⟨d, hd2⟩ := H2
    choose z hz hzx using fun n => hc (n + d) (x (n + d + c)) (hx _)
    have mono : ∀ {a b : ℕ}, a ≤ b → LinearMap.range f ⊔ (I ^ b • ⊤ : Submodule A N) ≤
        LinearMap.range f ⊔ (I ^ a • ⊤ : Submodule A N) := fun h =>
      sup_le_sup_left (Submodule.smul_mono_left (Ideal.pow_le_pow_right h)) _
    have hzx' : ∀ n, x (n + d + c) - z n ∈
        LinearMap.range f ⊔ (I ^ (n + d) • ⊤ : Submodule A N) := fun n =>
      Submodule.mem_sup_right (hzx n)
    refine ⟨z, hz, fun n => ?_, fun n => ?_⟩
    · refine hd2 n _ (by rw [map_sub, hz, hz, sub_self]) ?_
      have e1 := mono (by omega : n + d ≤ n + 1 + d) (hzx' (n + 1))
      have e2 := mono (by omega : n + d ≤ n + d + c) (hd (n + d + c))
      rw [show n + 1 + d + c = n + d + c + 1 by omega] at e1
      have e3 := add_mem (sub_mem e2 e1) (hzx' n)
      convert e3 using 1
      abel
    · have e1 := mono (by omega : n ≤ n + d) (hzx' n)
      have e2 := tele I _ _ x hd n (d + c)
      rw [← add_assoc] at e2
      have e3 := sub_mem e2 e1
      convert e3 using 1
      abel
  · intro z hz hd h n
    obtain ⟨c, hc⟩ := H2
    have e1 := hc n (z (n + c)) (hz _) (h _)
    have e3 := sub_mem e1 (tele I _ _ z hd n c)
    rwa [sub_sub_cancel] at e3
