import OMAStatements.S_mo_298054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298054.main := by
  constructor
  · intro A _ I hanti hmul
    let U : ℕ → Subgroup Aˣ := fun n ↦
      { carrier := {u | (u : A) - 1 ∈ I n ∧ ((u⁻¹ : Aˣ) : A) - 1 ∈ I n}
        one_mem' := ⟨by simp, by simp⟩
        mul_mem' := fun {u v} hu hv ↦ by
          constructor
          · have hdecomp : ((u * v : Aˣ) : A) - 1 =
                ((u : A) - 1) * ((v : A) - 1) + ((u : A) - 1) + ((v : A) - 1) := by
              change (u : A) * (v : A) - 1 = _; noncomm_ring
            rw [hdecomp]
            exact (I n).add_mem ((I n).add_mem
              (hanti n (n + n) (Nat.le_add_right n n) (hmul n n _ hu.1 _ hv.1)) hu.1) hv.1
          · have hdecomp : (((u * v)⁻¹ : Aˣ) : A) - 1 =
                (((v⁻¹ : Aˣ) : A) - 1) * (((u⁻¹ : Aˣ) : A) - 1) +
                (((v⁻¹ : Aˣ) : A) - 1) + (((u⁻¹ : Aˣ) : A) - 1) := by
              rw [mul_inv_rev]
              change ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) - 1 = _; noncomm_ring
            rw [hdecomp]
            exact (I n).add_mem ((I n).add_mem
              (hanti n (n + n) (Nat.le_add_right n n) (hmul n n _ hv.2 _ hu.2)) hv.2) hu.2
        inv_mem' := fun {u} hu ↦ ⟨hu.2, by simpa using hu.1⟩ }
    refine ⟨U, fun _ _ ↦ Iff.rfl, fun m n hmn u hu ↦ ⟨hanti m n hmn hu.1, hanti m n hmn hu.2⟩,
      ?_, ?_⟩
    · intro n g hg _ u hu
      constructor
      · have hd : ((g * u * g⁻¹ : Aˣ) : A) - 1 = (g : A) * ((u : A) - 1) * ((g⁻¹ : Aˣ) : A) := by
          change (g : A) * (u : A) * ((g⁻¹ : Aˣ) : A) - 1 = _
          calc (g : A) * (u : A) * ((g⁻¹ : Aˣ) : A) - 1
              = (g : A) * (u : A) * ((g⁻¹ : Aˣ) : A) - (g : A) * ((g⁻¹ : Aˣ) : A) := by
                rw [Units.mul_inv]
            _ = (g : A) * ((u : A) - 1) * ((g⁻¹ : Aˣ) : A) := by noncomm_ring
        rw [hd]; exact hg _ hu.1
      · have hd : (((g * u * g⁻¹)⁻¹ : Aˣ) : A) - 1 =
            (g : A) * (((u⁻¹ : Aˣ) : A) - 1) * ((g⁻¹ : Aˣ) : A) := by
          have hinv : (g * u * g⁻¹)⁻¹ = g * u⁻¹ * g⁻¹ := by group
          rw [hinv]
          change (g : A) * ((u⁻¹ : Aˣ) : A) * ((g⁻¹ : Aˣ) : A) - 1 = _
          calc (g : A) * ((u⁻¹ : Aˣ) : A) * ((g⁻¹ : Aˣ) : A) - 1
              = (g : A) * ((u⁻¹ : Aˣ) : A) * ((g⁻¹ : Aˣ) : A) - (g : A) * ((g⁻¹ : Aˣ) : A) := by
                rw [Units.mul_inv]
            _ = (g : A) * (((u⁻¹ : Aˣ) : A) - 1) * ((g⁻¹ : Aˣ) : A) := by noncomm_ring
        rw [hd]; exact hg _ hu.2
    · intro n u v hu hv
      have hcomm : (u : A) * (v : A) - (v : A) * (u : A) =
          ((u : A) - 1) * ((v : A) - 1) - ((v : A) - 1) * ((u : A) - 1) := by noncomm_ring
      rw [hcomm]
      exact (I (n + n)).sub_mem (hmul n n _ hu.1 _ hv.1) (hmul n n _ hv.1 _ hu.1)
  · let u : (ZMod 9)ˣ := ⟨4, 7, by decide, by decide⟩
    exact ⟨u, ⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩
