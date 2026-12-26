import OMAStatements.S_mo_185688
import Mathlib

namespace OMA_Helpers

theorem sep {K X : Type} [Field K] [Nonempty X] (r : ℕ) :
    ∀ (V : Submodule K (X → K)) [FiniteDimensional K V], Module.finrank K V ≤ r →
      ∃ q : Fin r → X, ∀ f ∈ V, (∀ i, f (q i) = 0) → f = 0 := by
  induction r with
  | zero =>
    intro V _ hV
    have h0 : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hV)
    refine ⟨Fin.elim0, fun f hf _ => ?_⟩
    rw [h0] at hf
    exact (Submodule.mem_bot K).mp hf
  | succ r ih =>
    intro V _ hV
    by_cases hb : V = ⊥
    · refine ⟨fun _ => Classical.arbitrary X, fun f hf _ => ?_⟩
      rw [hb] at hf
      exact (Submodule.mem_bot K).mp hf
    · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hf0
      let V' : Submodule K (X → K) := V ⊓ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : X => K) x)
      have hle : V' ≤ V := inf_le_left
      have hlt : V' < V := by
        refine lt_of_le_of_ne hle fun he => hx ?_
        have : f ∈ V' := by rw [he]; exact hf
        exact this.2
      haveI : FiniteDimensional K V' := Submodule.finiteDimensional_of_le hle
      have hr : Module.finrank K V' < Module.finrank K V := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨q, hq⟩ := ih V' (by omega)
      refine ⟨Fin.cons x q, fun p hp hz => hq p ⟨hp, ?_⟩ fun i => ?_⟩
      · exact hz 0
      · exact hz i.succ

theorem part1 (K X : Type) [Field K] [Nonempty X] (V : Submodule K (X → K))
    [FiniteDimensional K V] (r : ℕ) :
    (∀ q : Fin r → X, ∃ f ∈ V, f ≠ 0 ∧ ∀ i, f (q i) = 0) ↔ r + 1 ≤ Module.finrank K V := by
  constructor
  · intro H
    by_contra hc
    obtain ⟨q, hq⟩ := sep r V (by omega)
    obtain ⟨f, hf, h0, hz⟩ := H q
    exact h0 (hq f hf hz)
  · intro H q
    by_contra hc
    push Not at hc
    let L : V →ₗ[K] (Fin r → K) := (LinearMap.funLeft K K q).comp V.subtype
    have hL : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      by_contra hne
      obtain ⟨i, hi⟩ := hc f.1 f.2 (fun h => hne (Subtype.ext h))
      exact hi (congrFun hf i)
    have := LinearMap.finrank_le_finrank_of_injective hL
    rw [Module.finrank_fin_fun] at this
    omega

theorem mono_sum {Pic X : Type} [AddCommGroup Pic] (P : X → Pic) (h : Pic → ℕ)
    (hP : ∀ D x, h D ≤ h (D + P x) ∧ h (D + P x) ≤ h D + 1) (D : Pic) (r : ℕ) :
    ∀ q : Fin r → X, h D ≤ h (D + ∑ i, P (q i)) := by
  induction r with
  | zero => intro q; simp
  | succ r ih =>
    intro q
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact (ih _).trans (hP _ _).1

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_185688.main := by
  refine ⟨fun K X _ _ V _ r => part1 K X V r, ?_⟩
  intro Pic X _ _ deg P h K g hdeg RR eff hP hxy hr
  have dsum : ∀ (r : ℕ) (q : Fin r → X), deg (∑ i, P (q i)) = r := by
    intro r q
    simp [map_sum, hdeg]
  have dK : deg K = 2 * g - 2 := by
    have h1 := RR 0
    have h2 := RR K
    simp only [sub_zero, sub_self, map_zero] at h1 h2
    linarith
  constructor
  · intro r hrg a b
    have e : ∀ D : Pic, D + a - b = (a - b) + D := fun D => by abel
    simp only [OMA.S_mo_185688.W, Set.mem_setOf_eq, e]
    generalize a - b = c
    constructor
    · intro H
      have H' : ∀ q : Fin r → X, deg (c + ∑ i, P (q i)) = g - 1 ∧ 1 ≤ h (c + ∑ i, P (q i)) :=
        fun q => H _ ⟨dsum r q, (eff _).2 ⟨r, q, rfl⟩⟩
      have hc : deg c = g - 1 - r := by
        have := (H' fun _ => Classical.arbitrary X).1
        rw [map_add, dsum] at this
        linarith
      refine ⟨hc, ?_⟩
      have h1 : r + 1 ≤ h (K - c) := by
        rw [hr]
        intro q
        have h2 := RR (c + ∑ i, P (q i))
        have h3 := H' q
        rw [h3.1, ← sub_sub] at h2
        omega
      have h2 := RR c
      omega
    · rintro ⟨hc, h1⟩ D ⟨hD, hD1⟩
      refine ⟨by rw [map_add, hc, hD]; ring, ?_⟩
      obtain ⟨s, q, rfl⟩ := (eff D).1 hD1
      exact h1.trans (mono_sum P h hP c s q)
  · intro _ x y hne D
    simp only [OMA.S_mo_185688.W, Set.mem_setOf_eq, map_sub, hdeg, dK]
    have e1 : D - (P x - P y) = D + P y - P x := by abel
    have e2 : D - (P x - P y) = D - P x + P y := by abel
    constructor
    · rintro ⟨⟨hD, h1⟩, -, h2⟩
      by_cases h3 : 1 ≤ h (D - P x)
      · exact Or.inl ⟨by omega, h3⟩
      · refine Or.inr ⟨by omega, ?_⟩
        by_contra h4
        have h5 := RR (D + P y)
        have e3 : K - (D + P y) = K - P y - D := by abel
        rw [e3, map_add, hdeg, hD] at h5
        have h6 := (hP D y).1
        have h7 := hxy D x y hne (by omega)
        rw [e1] at h2
        omega
    · rintro (⟨hD, h1⟩ | ⟨hD, h1⟩)
      · have h2 := (hP (D - P x) x).1
        have h3 := (hP (D - P x) y).1
        rw [sub_add_cancel] at h2
        rw [e2]
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · have hd : deg D = g - 1 := by omega
        have h2 := (hP (K - P y - D) y).1
        have h3 := (hP (K - P y - D) x).1
        have e3 : K - P y - D + P y = K - D := by abel
        have e4 : K - P y - D + P x = K - (D - (P x - P y)) := by abel
        rw [e3] at h2
        rw [e4] at h3
        have h4 := RR D
        have h5 := RR (D - (P x - P y))
        simp only [map_sub, hdeg] at h5
        exact ⟨⟨hd, by omega⟩, by omega, by omega⟩
