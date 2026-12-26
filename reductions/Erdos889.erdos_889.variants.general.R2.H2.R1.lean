import OMAReductions.R_Erdos889_erdos_889_variants_general_R2

/-!
Split H2 at l = 300.
-/

namespace OMA.R_Erdos889_erdos_889_variants_general_R2_H2_R1

open Filter Topology Erdos889

def H1 : Prop :=
  ∀ l : ℕ, l ≤ 300 → Tendsto (v_l l)
    (atTop ⊓ 𝓟 ((Set.range (fun m : ℕ => m.factorial - l))ᶜ)) (𝓝 ⊤)

def H2 : Prop :=
  ∀ l : ℕ, 300 < l → Tendsto (v_l l)
    (atTop ⊓ 𝓟 ((Set.range (fun m : ℕ => m.factorial - l))ᶜ)) (𝓝 ⊤)

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R2.H2 := by
  intro h1 h2 l
  by_cases hle : l ≤ 300
  · exact h1 l hle
  · exact h2 l (by omega)

end OMA.R_Erdos889_erdos_889_variants_general_R2_H2_R1
