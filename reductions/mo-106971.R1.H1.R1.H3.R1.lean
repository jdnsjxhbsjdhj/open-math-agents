import OMAReductions.R_mo_106971_R1_H1_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_106971
open scoped Topology unitInterval

namespace OMA.R_mo_106971_R1_H1_R1_H3_R1

noncomputable section

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

/-- Single-cell approximation of based cube loops in the singular realization of TOP. -/
def H1 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let y0 : T := Quot.mk r ⟨0, ContinuousMap.const _ (Homeomorph.refl E),
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  ∀ (n : ℕ), 4 ≤ n → ∀ g : GenLoop (Fin n) T y0,
    ∃ (u : Family n) (ψ : (I^Fin n) ≃ₜ Delta n),
      (∀ t : I^Fin n, t ∈ Cube.boundary (Fin n) ↔ ∃ j : Fin (n + 1), (ψ t).val j = 0) ∧
      (∀ s : Delta n, (∃ j : Fin (n + 1), s.val j = 0) → u s = Homeomorph.refl E) ∧
      g.val.HomotopicRel
        ⟨fun t => Quot.mk r ⟨n, u, ψ t⟩,
          continuous_quot_mk.comp (continuous_sigmaMk.comp
            ((continuous_sigmaMk (i := u)).comp ψ.continuous))⟩
        (Cube.boundary (Fin n))

/-- Cone null-homotopy lifting for single-cell loops in the singular realization of TOP. -/
def H2 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let y0 : T := Quot.mk r ⟨0, ContinuousMap.const _ (Homeomorph.refl E),
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  ∀ (n : ℕ), 4 ≤ n → ∀ (u : Family n) (ψ : (I^Fin n) ≃ₜ Delta n),
    (∀ t : I^Fin n, t ∈ Cube.boundary (Fin n) ↔ ∃ j : Fin (n + 1), (ψ t).val j = 0) →
    (∀ s : Delta n, (∃ j : Fin (n + 1), s.val j = 0) → u s = Homeomorph.refl E) →
    (u.comp ⟨ψ, ψ.continuous⟩).HomotopicRel
      (ContinuousMap.const _ (Homeomorph.refl E)) (Cube.boundary (Fin n)) →
    (⟨fun t => Quot.mk r ⟨n, u, ψ t⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        ((continuous_sigmaMk (i := u)).comp ψ.continuous))⟩ : C(I^Fin n, T)).HomotopicRel
      (ContinuousMap.const _ y0) (Cube.boundary (Fin n))

theorem main : H1 → H2 → OMA.R_mo_106971_R1_H1_R1.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_mo_106971_R1_H1_R1.H3
  dsimp only at h1 h2 ⊢
  intro n hn g hnull
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let ev : C(T, TOP) := ⟨Quot.lift (fun c : Cells => c.2.1 c.2.2) (by
    rintro _ _ ⟨_, _, _, _, _, rfl, rfl⟩
    rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.continuous)⟩
  obtain ⟨u, ψ, hbd, hu, happrox⟩ := h1 n hn g
  let gSingle : C(I^Fin n, T) :=
    ⟨fun t => Quot.mk r ⟨n, u, ψ t⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp
        ((continuous_sigmaMk (i := u)).comp ψ.continuous))⟩
  have hev : ev.comp gSingle = u.comp ⟨ψ, ψ.continuous⟩ :=
    ContinuousMap.ext fun _ => rfl
  obtain ⟨F⟩ := happrox.symm.comp_continuousMap ev
  have huNull : (u.comp ⟨ψ, ψ.continuous⟩).HomotopicRel
      (ContinuousMap.const _ (Homeomorph.refl E)) (Cube.boundary (Fin n)) :=
    ContinuousMap.HomotopicRel.trans ⟨F.cast hev rfl⟩ hnull
  exact happrox.trans (h2 n hn u ψ hbd hu huNull)

end

end OMA.R_mo_106971_R1_H1_R1_H3_R1
