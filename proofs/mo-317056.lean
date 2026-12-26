import OMAStatements.S_mo_317056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_317056.main := by
  have harg : Complex.arg ((Circle.exp Real.pi : Circle) : ℂ) = Real.pi :=
    Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl
  have hc : IsConnected ({Circle.exp Real.pi}ᶜ : Set Circle) := by
    have h : ({Circle.exp Real.pi}ᶜ : Set Circle)
        = Circle.exp '' Set.Ioo (-Real.pi) Real.pi := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Ioo]
      constructor
      · intro hz
        refine ⟨Complex.arg z, ⟨Complex.neg_pi_lt_arg _, ?_⟩, Circle.exp_arg z⟩
        refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hz ?_
        rw [← h, Circle.exp_arg]
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩ h
        have h3 := Circle.arg_exp h1 h2.le
        rw [h, harg] at h3
        linarith
    rw [h]
    exact (isConnected_Ioo (by linarith [Real.pi_pos])).image _
      Circle.exp.continuous.continuousOn
  have hu : IsConnected (Set.univ : Set Circle) := by
    have h : (Set.univ : Set Circle) = Set.range Circle.exp := by
      ext z
      simp only [Set.mem_univ, Set.mem_range, true_iff]
      exact ⟨Complex.arg z, Circle.exp_arg z⟩
    rw [h]
    exact isConnected_range Circle.exp.continuous
  refine ⟨fun z => (Circle.exp Real.pi, z), Topology.IsEmbedding.of_comp (f := fun z : Circle => (Circle.exp Real.pi, z)) (g := Prod.snd) (by fun_prop) continuous_snd Topology.IsEmbedding.id, ?_⟩
  have h : (Set.range fun z : Circle => (Circle.exp Real.pi, z))ᶜ
      = ({Circle.exp Real.pi}ᶜ : Set Circle) ×ˢ (Set.univ : Set Circle) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [h]
  exact hc.prod hu
