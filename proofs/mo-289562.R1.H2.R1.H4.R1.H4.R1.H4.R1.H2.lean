import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2`:
Finite left-module subring extension Krull descent.
-/

namespace OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2

open OMA.S_mo_289562

private lemma hasKrullDevLe_of_strictMono_map {L₁ L₂ : Type} [PartialOrder L₁] [PartialOrder L₂]
    (f : L₁ → L₂) (hmono : ∀ ⦃x y : L₁⦄, x ≤ y → f x ≤ f y)
    (hrefl : ∀ ⦃x y : L₁⦄, x ≤ y → f x = f y → x = y) :
    ∀ (k : ℕ) {S₁ : Set L₁} {S₂ : Set L₂},
      (∀ x ∈ S₁, f x ∈ S₂) →
      HasKrullDevLe k S₂ → HasKrullDevLe k S₁
  | 0, _, _, hmap, hS₂ => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) (fun i => hmap _ (ha i)) (fun i => hmono (hanti i))
      exact ⟨N, fun i hi => hrefl (hanti i) (hN i hi)⟩
  | k + 1, _, _, hmap, hS₂ => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) (fun i => hmap _ (ha i)) (fun i => hmono (hanti i))
      refine ⟨N, fun i hi => hasKrullDevLe_of_strictMono_map f hmono hrefl k ?_ (hN i hi)⟩
      rintro x ⟨hxS, hlo, hhi⟩
      exact ⟨hmap x hxS, hmono hlo, hmono hhi⟩

private lemma hasKrullDevLe_prod {L₁ L₂ : Type} [PartialOrder L₁] [PartialOrder L₂] :
    ∀ (k : ℕ) {S₁ : Set L₁} {S₂ : Set L₂},
      HasKrullDevLe k S₁ → HasKrullDevLe k S₂ → HasKrullDevLe k (S₁ ×ˢ S₂)
  | 0, _, _, h1, h2 => fun a ha hanti => by
      obtain ⟨N₁, hN₁⟩ := h1 (fun i => (a i).1) (fun i => (ha i).1) (fun i => (hanti i).1)
      obtain ⟨N₂, hN₂⟩ := h2 (fun i => (a i).2) (fun i => (ha i).2) (fun i => (hanti i).2)
      refine ⟨max N₁ N₂, fun i hi => Prod.ext (hN₁ i (le_trans (le_max_left _ _) hi))
        (hN₂ i (le_trans (le_max_right _ _) hi))⟩
  | k + 1, _, _, h1, h2 => fun a ha hanti => by
      obtain ⟨N₁, hN₁⟩ := h1 (fun i => (a i).1) (fun i => (ha i).1) (fun i => (hanti i).1)
      obtain ⟨N₂, hN₂⟩ := h2 (fun i => (a i).2) (fun i => (ha i).2) (fun i => (hanti i).2)
      refine ⟨max N₁ N₂, fun i hi => ?_⟩
      have h1i := hN₁ i (le_trans (le_max_left _ _) hi)
      have h2i := hN₂ i (le_trans (le_max_right _ _) hi)
      have hprod := hasKrullDevLe_prod k h1i h2i
      refine hasKrullDevLe_of_strictMono_map id (fun _ _ h => h) (fun _ _ _ h => h) k ?_ hprod
      rintro ⟨x₁, x₂⟩ ⟨⟨hx₁, hx₂⟩, ⟨hlo₁, hlo₂⟩, ⟨hhi₁, hhi₂⟩⟩
      exact ⟨⟨hx₁, hlo₁, hhi₁⟩, ⟨hx₂, hlo₂, hhi₂⟩⟩

private lemma hasKrullDevLe_module_prod {C M₁ M₂ : Type} [Ring C]
    [AddCommGroup M₁] [Module C M₁] [AddCommGroup M₂] [Module C M₂]
    (n : ℕ)
    (h1 : HasKrullDevLe n (Set.univ : Set (Submodule C M₁)))
    (h2 : HasKrullDevLe n (Set.univ : Set (Submodule C M₂))) :
    HasKrullDevLe n (Set.univ : Set (Submodule C (M₁ × M₂))) := by
  let f : Submodule C (M₁ × M₂) → Submodule C M₁ × Submodule C M₂ :=
    fun N => (N.comap (LinearMap.inl C M₁ M₂), N.map (LinearMap.snd C M₁ M₂))
  refine hasKrullDevLe_of_strictMono_map f ?_ ?_ n (fun _ _ => Set.mem_univ _)
    (by simpa [Set.univ_prod_univ] using hasKrullDevLe_prod n h1 h2)
  · intro N₁ N₂ hle
    exact ⟨Submodule.comap_mono hle, Submodule.map_mono hle⟩
  · intro N₁ N₂ hle heq
    apply le_antisymm hle
    rintro ⟨x, y⟩ hxy
    have hy : y ∈ N₂.map (LinearMap.snd C M₁ M₂) := ⟨(x, y), hxy, rfl⟩
    have h2 : N₂.map (LinearMap.snd C M₁ M₂) = N₁.map (LinearMap.snd C M₁ M₂) :=
      (congrArg Prod.snd heq).symm
    have hy1 : y ∈ N₁.map (LinearMap.snd C M₁ M₂) := h2 ▸ hy
    rcases hy1 with ⟨⟨x', y'⟩, hx'y', rfl⟩
    have hdiff : (x - x', (0 : M₂)) ∈ N₂ := by
      simpa using N₂.sub_mem hxy (hle hx'y')
    have hcomap : x - x' ∈ N₂.comap (LinearMap.inl C M₁ M₂) := hdiff
    have h1 : N₂.comap (LinearMap.inl C M₁ M₂) = N₁.comap (LinearMap.inl C M₁ M₂) :=
      (congrArg Prod.fst heq).symm
    have hcomap1 : x - x' ∈ N₁.comap (LinearMap.inl C M₁ M₂) := h1 ▸ hcomap
    have hsum := N₁.add_mem hcomap1 hx'y'
    simpa [sub_add_cancel] using hsum

private lemma hasKrullDevLe_fin_pi {C : Type} [Ring C] (n : ℕ)
    (hC : HasKrullDevLe n (Set.univ : Set (Submodule C C))) :
    ∀ m : ℕ, HasKrullDevLe n (Set.univ : Set (Submodule C (Fin m → C)))
  | 0 => by
      have h0 : HasKrullDevLe 0 (Set.univ : Set (Submodule C (Fin 0 → C))) := by
        intro a _ _
        refine ⟨0, fun i _ => ?_⟩
        ext v
        have hv : v = 0 := Subsingleton.elim v 0
        rw [hv]
        exact ⟨fun _ => (a i).zero_mem, fun _ => (a (i + 1)).zero_mem⟩
      have hup : ∀ k : ℕ, HasKrullDevLe k (Set.univ : Set (Submodule C (Fin 0 → C))) := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih =>
            intro a _ _
            refine ⟨0, fun i _ => ?_⟩
            exact hasKrullDevLe_of_strictMono_map id (fun _ _ h => h) (fun _ _ _ h => h) k
              (fun _ _ => Set.mem_univ _) ih
      exact hup n
  | m + 1 => by
      have ihm := hasKrullDevLe_fin_pi n hC m
      have hprod := hasKrullDevLe_module_prod n hC ihm
      let e : (Fin (m + 1) → C) ≃ₗ[C] C × (Fin m → C) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun v => by
            ext j
            refine Fin.cases ?_ ?_ j <;> simp
          right_inv := fun ⟨a, b⟩ => by
            ext <;> simp }
      refine hasKrullDevLe_of_strictMono_map
        (fun N : Submodule C (Fin (m + 1) → C) => N.map e.toLinearMap)
        (fun _ _ h => Submodule.map_mono h)
        (fun N₁ N₂ _ heq => ?_)
        n (fun _ _ => Set.mem_univ _) hprod
      ext v
      constructor <;> intro hv
      · have : e v ∈ N₁.map e.toLinearMap := ⟨v, hv, rfl⟩
        rw [heq] at this
        rcases this with ⟨w, hw, hwe⟩
        exact (e.injective hwe) ▸ hw
      · have : e v ∈ N₂.map e.toLinearMap := ⟨v, hv, rfl⟩
        rw [← heq] at this
        rcases this with ⟨w, hw, hwe⟩
        exact (e.injective hwe) ▸ hw

theorem h2_proof : OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro R _ n hfin
  rcases hfin with ⟨C, hFinCR, hKC⟩
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' C R
  have hpi := hasKrullDevLe_fin_pi n hKC m
  have hCR : HasKrullDevLe n (Set.univ : Set (Submodule C R)) := by
    refine hasKrullDevLe_of_strictMono_map
      (fun N : Submodule C R => N.comap f)
      (fun _ _ h => Submodule.comap_mono h)
      (fun N₁ N₂ hle heq => ?_)
      n (fun _ _ => Set.mem_univ _) hpi
    apply le_antisymm hle
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ N₂.comap f := hy
    rw [← heq] at hx
    exact hx
  refine hasKrullDevLe_of_strictMono_map
    (fun I : Submodule R R => I.restrictScalars C)
    (fun _ _ h => Submodule.restrictScalars_mono C h)
    (fun I J _ heq => Submodule.restrictScalars_injective C _ _ heq)
    n (fun _ _ => Set.mem_univ _) hCR

end OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2.h2_proof
