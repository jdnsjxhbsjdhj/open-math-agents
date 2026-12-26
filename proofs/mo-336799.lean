import OMAStatements.S_mo_336799
import Mathlib

namespace OMA.P_mo_336799

open OMA.S_mo_336799

end OMA.P_mo_336799

open OMA.P_mo_336799 OMA.S_mo_336799 in
theorem OMA.solution : type_of% @OMA.S_mo_336799.main := by
  intro R L _ _ _ h I M N J
  have hsub : (maxIdealIn h : Set L) ⊆ (h : Set L) := by
    unfold maxIdealIn
    intro x hx
    change x ∈ (sSup {K : LieIdeal R L | (K : Set L) ⊆ (h : Set L)} : LieIdeal R L).toSubmodule at hx
    rw [LieSubmodule.sSup_toSubmodule] at hx
    have hle_sub : sSup {p : Submodule R L | ∃ K : LieIdeal R L, (K : Set L) ⊆ (h : Set L) ∧ K.toSubmodule = p} ≤ h.toSubmodule := by
      refine sSup_le fun p hp => ?_
      rcases hp with ⟨K, hK, rfl⟩
      exact hK
    refine hle_sub ?_
    have : (sSup ((fun K : LieIdeal R L => K.toSubmodule) '' {K : LieIdeal R L | (K : Set L) ⊆ (h : Set L)})) ≤
        sSup {p : Submodule R L | ∃ K : LieIdeal R L, (K : Set L) ⊆ (h : Set L) ∧ K.toSubmodule = p} := by
      refine sSup_le fun p hp => le_sSup ?_
      rcases hp with ⟨K, hK, rfl⟩
      exact ⟨K, hK, rfl⟩
    exact this (by simpa [Set.image] using hx)
  have hle_all : ∀ K : LieIdeal R L, (K : Set L) ⊆ (h : Set L) → K ≤ maxIdealIn h := fun K hK =>
    le_sSup hK
  have heff : IsEffectivePair h ↔ maxIdealIn h = ⊥ := by
    constructor
    · intro hE; exact hE (maxIdealIn h) hsub
    · intro hbot K hK; exact le_antisymm ((hle_all K hK).trans (le_of_eq hbot)) bot_le
  refine ⟨hsub, hle_all I, heff, ?_, ?_, ?_, ?_⟩
  · dsimp only
    intro Q hQ
    let k := maxIdealIn h
    let K : LieIdeal R L := Q.comap (quotHom k)
    have hKsub : (K : Set L) ⊆ (h : Set L) := by
      intro x hx
      have hmx : quotHom k x ∈ Q := hx
      have hmh : quotHom k x ∈ h.map (quotHom k) := hQ hmx
      rcases hmh with ⟨y, hy, hyx⟩
      change quotHom k y = quotHom k x at hyx
      have hdiff : x - y ∈ k := by
        have h0 : LieSubmodule.Quotient.mk' k (x - y) = 0 := by
          change quotHom k (x - y) = 0
          rw [map_sub, hyx, sub_self]
        exact (LieSubmodule.Quotient.mk_eq_zero k).mp h0
      have hd_h : x - y ∈ h := hsub hdiff
      have := h.add_mem hd_h hy
      rwa [sub_add_cancel] at this
    have hKk : K ≤ k := le_sSup hKsub
    ext q
    rcases LieSubmodule.Quotient.surjective_mk' k q with ⟨x, rfl⟩
    constructor
    · intro hx
      have hxk : x ∈ k := hKk hx
      exact (LieSubmodule.Quotient.mk_eq_zero k).mpr hxk
    · intro hx; simp only [LieSubmodule.mem_bot] at hx; rw [hx]; exact Q.zero_mem
  · intro hab
    constructor
    · intro hE
      let Jh : LieIdeal R L :=
        { h.toSubmodule with
          lie_mem := fun {_ _} _ => by rw [hab]; exact h.zero_mem }
      have hbot : Jh = ⊥ := hE Jh (fun x hx => hx)
      ext x; constructor
      · intro hx; have : x ∈ Jh := hx; rw [hbot] at this; exact this
      · intro hx; change x = 0 at hx; rw [hx]; exact h.zero_mem
    · intro hbot K hK
      ext x; constructor
      · intro hx; have : x ∈ h := hK hx; rw [hbot] at this; exact this
      · intro hx; simp only [LieSubmodule.mem_bot] at hx; rw [hx]; exact K.zero_mem
  · intro hsimple hne K hK
    rcases hsimple K with rfl | rfl
    · rfl
    · exfalso; apply hne
      ext x; simp only [LieSubalgebra.mem_top, iff_true]
      exact hK (LieSubmodule.mem_top x)
  · refine ⟨?_, ?_, ?_⟩
    · intro ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
      constructor <;> simp [IsBorelSL2, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hM2, hN2] <;> ring
    · refine ⟨![![0, 0], ![1, 0]], by simp, by simp [IsBorelSL2]⟩
    · intro hJ hinv A hA
      have hA10 : A 1 0 = 0 := (hJ A hA).2
      have hAtr : A 0 0 + A 1 1 = 0 := (hJ A hA).1
      let F : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
      have h1 : F * A - A * F ∈ J := hinv F A hA
      have h1_10 : (F * A - A * F) 1 0 = 0 := (hJ _ h1).2
      have hA00 : A 0 0 = 0 := by
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two] at h1_10
        simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hA10] at h1_10
        linarith
      have hA11 : A 1 1 = 0 := by linarith
      have h2 : F * (F * A - A * F) - (F * A - A * F) * F ∈ J := hinv F _ h1
      have h2_10 : (F * (F * A - A * F) - (F * A - A * F) * F) 1 0 = 0 := (hJ _ h2).2
      have hA01 : A 0 1 = 0 := by
        have hF00 : F 0 0 = 0 := rfl
        have hF01 : F 0 1 = 0 := rfl
        have hF10 : F 1 0 = 1 := rfl
        have hF11 : F 1 1 = 0 := rfl
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
          hF00, hF01, hF10, hF11, hA10, hA00, hA11] at h2_10
        linarith
      ext i j; fin_cases i <;> fin_cases j <;> simp [hA00, hA01, hA10, hA11]
