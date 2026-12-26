import OMAStatements.S_mo_391759
import Mathlib

namespace OMA.P_mo_391759

open OMA.S_mo_391759

private lemma sum_ico_int_sub_dec (f : ℤ → ℕ) (a b : ℤ) (hab : a ≤ b)
    (hanti : ∀ x y : ℤ, x ≤ y → f y ≤ f x) :
    ∑ p ∈ Finset.Ico a b, (f p - f (p + 1)) = f a - f b := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + n := by omega
  subst hb
  clear hab hn
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico a (a + ↑(m + 1)) =
        insert (a + m) (Finset.Ico a (a + m)) := by
      ext p; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a + (m : ℤ) ∉ Finset.Ico a (a + m) := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    have h1 : f (a + (m : ℤ) + 1) ≤ f (a + (m : ℤ)) := hanti _ _ (by omega)
    have h2 : f (a + (m : ℤ)) ≤ f a := hanti _ _ (by omega)
    have hcast : a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by omega
    rw [hcast]
    omega

private lemma part_dec_sum (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F : ℤ → Submodule ℂ V) (a b : ℤ) (hab : a ≤ b) (hanti : Antitone F)
    (ha : F a = ⊤) (hb : F b = ⊥) :
    ∑ p ∈ Finset.Ico a b, grDecDim F p = Module.finrank ℂ V := by
  unfold grDecDim
  have h := sum_ico_int_sub_dec (fun p => Module.finrank ℂ (F p)) a b hab
    (fun x y hxy => Submodule.finrank_mono (hanti hxy))
  rw [h, ha, hb, finrank_top, finrank_bot, Nat.sub_zero]

private lemma part_double_sum (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (W : ℤ → Submodule ℂ V) (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d) (hmono : Monotone W)
    (ha : W (a - 1) = ⊥) (hb : W (b - 1) = ⊤)
    (F : ∀ w : ℤ, ℤ → Submodule ℂ (W w ⧸ (W (w - 1)).comap (W w).subtype))
    (hF : ∀ w, Antitone (F w) ∧ F w c = ⊤ ∧ F w d = ⊥) :
    ∑ w ∈ Finset.Ico a b, ∑ p ∈ Finset.Ico c d, grDecDim (F w) p = Module.finrank ℂ V := by
  have hinner : ∀ w : ℤ, ∑ p ∈ Finset.Ico c d, grDecDim (F w) p =
      Module.finrank ℂ (W w) - Module.finrank ℂ (W (w - 1)) := fun w => by
    have h1 := part_dec_sum _ (F w) c d hcd (hF w).1 (hF w).2.1 (hF w).2.2
    rw [h1]
    have hsub := Submodule.finrank_quotient_add_finrank ((W (w - 1)).comap (W w).subtype)
    have hle : W (w - 1) ≤ W w := hmono (by omega)
    have hcomap : Module.finrank ℂ ((W (w - 1)).comap (W w).subtype) = Module.finrank ℂ (W (w - 1)) := by
      let e : ((W (w - 1)).comap (W w).subtype) ≃ₗ[ℂ] W (w - 1) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    rw [hcomap] at hsub
    omega
  simp_rw [hinner]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hbn : b = a + n := by omega
  subst hbn
  clear hinner hF F hcd c d
  have htel : ∀ k : ℕ, ∑ w ∈ Finset.Ico a (a + k),
      (Module.finrank ℂ (W w) - Module.finrank ℂ (W (w - 1))) =
      Module.finrank ℂ (W (a + k - 1)) - Module.finrank ℂ (W (a - 1)) := by
    intro k
    induction k with
    | zero =>
      rw [show a + ((0 : ℕ) : ℤ) = a by omega]
      simp
    | succ m ih =>
      have hsplit : Finset.Ico a (a + ↑(m + 1)) =
          insert (a + m) (Finset.Ico a (a + m)) := by
        ext p; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : a + (m : ℤ) ∉ Finset.Ico a (a + m) := by simp
      rw [hsplit, Finset.sum_insert hnot, ih]
      have h1 : Module.finrank ℂ (W (a + m - 1)) ≤ Module.finrank ℂ (W (a + m)) :=
        Submodule.finrank_mono (hmono (by omega))
      have h2 : Module.finrank ℂ (W (a - 1)) ≤ Module.finrank ℂ (W (a + m - 1)) :=
        Submodule.finrank_mono (hmono (by omega))
      have hcast : a + ((m + 1 : ℕ) : ℤ) - 1 = a + (m : ℤ) := by omega
      rw [hcast]
      omega
  rw [htel n, hb, ha, finrank_top, finrank_bot, Nat.sub_zero]

private lemma part_usc_const (T : Type u) [TopologicalSpace T] (I : Finset (ℤ × ℤ))
    (h : T → ℤ × ℤ → ℕ)
    (husc : ∀ idx ∈ I, ∀ t₀ : T, ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧ ∀ t ∈ U, h t idx ≤ h t₀ idx)
    (hsum : IsLocallyConstant (fun t : T => ∑ idx ∈ I, h t idx)) :
    (∀ idx ∈ I, IsLocallyConstant (fun t : T => h t idx)) ∧
    (PreconnectedSpace T → ∀ idx ∈ I, ∀ t₁ t₂ : T, h t₁ idx = h t₂ idx) := by
  have hlc : ∀ idx ∈ I, IsLocallyConstant (fun t : T => h t idx) := by
    intro idx hidx s
    refine isOpen_iff_forall_mem_open.mpr fun t₀ ht₀ => ?_
    let U₀ : Set T := (fun t : T => ∑ j ∈ I, h t j) ⁻¹' {∑ j ∈ I, h t₀ j}
    have hU₀open : IsOpen U₀ := hsum.isOpen_fiber _
    have hU₀mem : t₀ ∈ U₀ := rfl
    have hfin : ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧ ∀ j ∈ I, ∀ t ∈ U, h t j ≤ h t₀ j := by
      clear hsum hU₀open hU₀mem ht₀ idx hidx s
      induction I using Finset.induction_on with
      | empty => exact ⟨Set.univ, isOpen_univ, Set.mem_univ t₀, by simp⟩
      | @insert a s' ha ih =>
        obtain ⟨U₁, h1o, h1m, h1le⟩ := husc a (Finset.mem_insert_self a s') t₀
        obtain ⟨U₂, h2o, h2m, h2le⟩ := ih (fun j hj t => husc j (Finset.mem_insert_of_mem hj) t)
        refine ⟨U₁ ∩ U₂, h1o.inter h2o, ⟨h1m, h2m⟩, fun j hj t ht => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact h1le t ht.1
        · exact h2le j hjs t ht.2
    obtain ⟨U₁, hU₁open, hU₁mem, hU₁le⟩ := hfin
    refine ⟨U₀ ∩ U₁, fun t ht => ?_, hU₀open.inter hU₁open, ⟨hU₀mem, hU₁mem⟩⟩
    have ht_sum : ∑ j ∈ I, h t j = ∑ j ∈ I, h t₀ j := ht.1
    have ht_le : ∀ j ∈ I, h t j ≤ h t₀ j := fun j hj => hU₁le j hj t ht.2
    have hEq := (Finset.sum_eq_sum_iff_of_le ht_le).mp ht_sum
    change h t idx ∈ s
    rw [hEq idx hidx]
    exact ht₀
  refine ⟨hlc, fun hpc idx hidx t₁ t₂ => ?_⟩
  exact (hlc idx hidx).apply_eq_of_preconnectedSpace t₁ t₂

end OMA.P_mo_391759

theorem OMA.solution : type_of% @OMA.S_mo_391759.main := by
  refine ⟨OMA.P_mo_391759.part_dec_sum, OMA.P_mo_391759.part_double_sum,
    OMA.P_mo_391759.part_usc_const, ?_⟩
  refine ⟨fun t b => if t = 0 then 1 else if b then 0 else 2, ?_, ?_, ?_⟩
  · intro t; by_cases ht : t = 0 <;> simp [ht]
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, fun t _ => ?_⟩
    by_cases ht : t = 0 <;> simp [ht]
  · intro hall
    have h01 := hall 0 1
    simp at h01
