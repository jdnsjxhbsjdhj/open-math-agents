import OMAReductions.R_mo_106971_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_106971
open scoped Topology unitInterval

namespace OMA.R_mo_106971_R1_H1_R1

noncomputable section

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

/-- PL-to-TOP homotopy discrepancy in a degree at least four via direct evaluation into TOP. -/
def H1 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let P := Σ k : ℕ, Σ _ : {u : Family k // LocallyPL (fun s v => u s v) ∧
    LocallyPL (fun s v => (u s).symm v)}, Delta k
  let d : P → Cells := fun c => ⟨c.1, c.2.1.val, c.2.2⟩
  let L := Quot fun a b : P => r (d a) (d b)
  let j : C(L, TOP) := ⟨Quot.lift (fun c : P => (fun z : Cells => z.2.1 z.2.2) (d c)) (by
    rintro _ _ ⟨_, _, _, _, _, h1, h2⟩
    rw [h1, h2]; rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.val.continuous)⟩
  let h0 : LocallyPL (fun (_ : Delta 0) (v : E) => v) :=
    fun _ _ => ⟨Set.univ, isOpen_univ, trivial, 1, fun _ => Set.univ,
      fun _ => AffineMap.snd,
      fun _ => ⟨0, Fin.elim0, by ext; simp⟩,
      fun _ _ => ⟨0, trivial⟩, fun _ _ _ _ => rfl⟩
  let x0 : L := Quot.mk _ ⟨0, ⟨ContinuousMap.const _ (Homeomorph.refl E), h0, h0⟩,
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  (∃ n : ℕ, 4 ≤ n ∧ ∃ f : GenLoop (Fin n) TOP (Homeomorph.refl E), ∀ w : GenLoop (Fin n) L x0,
    ¬ (j.comp w.val).HomotopicRel f.val (Cube.boundary (Fin n))) ∨
  (∃ n : ℕ, 4 ≤ n ∧ ∃ w : GenLoop (Fin n) L x0,
    ¬ w.val.HomotopicRel (ContinuousMap.const _ x0) (Cube.boundary (Fin n)) ∧
    (j.comp w.val).HomotopicRel (ContinuousMap.const _ (Homeomorph.refl E)) (Cube.boundary (Fin n)))

/-- Surjectivity of evaluation from the singular realization of TOP onto TOP in degrees at least four. -/
def H2 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let ev : C(T, TOP) := ⟨Quot.lift (fun c : Cells => c.2.1 c.2.2) (by
    rintro _ _ ⟨_, _, _, _, _, rfl, rfl⟩
    rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.continuous)⟩
  let y0 : T := Quot.mk r ⟨0, ContinuousMap.const _ (Homeomorph.refl E),
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  ∀ (n : ℕ), 4 ≤ n → ∀ f : GenLoop (Fin n) TOP (Homeomorph.refl E),
    ∃ g : GenLoop (Fin n) T y0,
      (ev.comp g.val).HomotopicRel f.val (Cube.boundary (Fin n))

/-- Null-homotopy reflection for evaluation from the singular realization of TOP in degrees at least four. -/
def H3 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let ev : C(T, TOP) := ⟨Quot.lift (fun c : Cells => c.2.1 c.2.2) (by
    rintro _ _ ⟨_, _, _, _, _, rfl, rfl⟩
    rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.continuous)⟩
  let y0 : T := Quot.mk r ⟨0, ContinuousMap.const _ (Homeomorph.refl E),
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  ∀ (n : ℕ), 4 ≤ n → ∀ g : GenLoop (Fin n) T y0,
    (ev.comp g.val).HomotopicRel (ContinuousMap.const _ (Homeomorph.refl E)) (Cube.boundary (Fin n)) →
    g.val.HomotopicRel (ContinuousMap.const _ y0) (Cube.boundary (Fin n))

theorem main : H1 → H2 → H3 → OMA.R_mo_106971_R1.H1 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_mo_106971_R1.H1
  dsimp only at h1 h2 h3 ⊢
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let P := Σ k : ℕ, Σ _ : {u : Family k // LocallyPL (fun s v => u s v) ∧
    LocallyPL (fun s v => (u s).symm v)}, Delta k
  let d : P → Cells := fun c => ⟨c.1, c.2.1.val, c.2.2⟩
  let L := Quot fun a b : P => r (d a) (d b)
  let i : C(L, T) := ⟨Quot.map d (fun _ _ h => h), by
    apply continuous_quot_map
    refine continuous_sigma fun k => continuous_sigma fun u => ?_
    change Continuous fun t : Delta k => (⟨k, u.val, t⟩ : Cells)
    exact continuous_sigmaMk.comp (continuous_sigmaMk (i := u.val))⟩
  let ev : C(T, TOP) := ⟨Quot.lift (fun c : Cells => c.2.1 c.2.2) (by
    rintro _ _ ⟨_, _, _, _, _, rfl, rfl⟩
    rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.continuous)⟩
  let j : C(L, TOP) := ⟨Quot.lift (fun c : P => (fun z : Cells => z.2.1 z.2.2) (d c)) (by
    rintro _ _ ⟨_, _, _, _, _, h1, h2⟩
    rw [h1, h2]; rfl),
    continuous_quot_lift _ (continuous_sigma fun _ => continuous_sigma fun u => u.val.continuous)⟩
  let h0 : LocallyPL (fun (_ : Delta 0) (v : E) => v) :=
    fun _ _ => ⟨Set.univ, isOpen_univ, trivial, 1, fun _ => Set.univ,
      fun _ => AffineMap.snd,
      fun _ => ⟨0, Fin.elim0, by ext; simp⟩,
      fun _ _ => ⟨0, trivial⟩, fun _ _ _ _ => rfl⟩
  let x0 : L := Quot.mk _ ⟨0, ⟨ContinuousMap.const _ (Homeomorph.refl E), h0, h0⟩,
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩⟩
  have hcomp : ev.comp i = j :=
    ContinuousMap.ext fun z => Quot.inductionOn z fun _ => rfl
  refine ⟨x0, ?_⟩
  rcases h1 with ⟨n, hn, f, hf⟩ | ⟨n, hn, w, hw, hj⟩
  · left
    obtain ⟨g, hg⟩ := h2 n hn f
    refine ⟨n, hn, g, fun w hw => hf w ?_⟩
    have hcomp_w : ev.comp (i.comp w.val) = j.comp w.val :=
      ContinuousMap.ext fun t => congrArg (fun m : C(L, TOP) => m (w.val t)) hcomp
    have hw' := hw.comp_continuousMap ev
    obtain ⟨F⟩ := hw'
    have h1' : (j.comp w.val).HomotopicRel (ev.comp g.val) (Cube.boundary (Fin n)) :=
      ⟨F.cast hcomp_w rfl⟩
    exact h1'.trans hg
  · right
    refine ⟨n, hn, w, hw, ?_⟩
    let g : GenLoop (Fin n) T (i x0) :=
      ⟨i.comp w.val, fun t ht => congrArg i (GenLoop.boundary w t ht)⟩
    have hcomp_w : ev.comp g.val = j.comp w.val :=
      ContinuousMap.ext fun t => congrArg (fun m : C(L, TOP) => m (w.val t)) hcomp
    obtain ⟨F⟩ := hj
    have hg : (ev.comp g.val).HomotopicRel (ContinuousMap.const _ (Homeomorph.refl E))
        (Cube.boundary (Fin n)) := ⟨F.cast hcomp_w.symm rfl⟩
    exact h3 n hn g hg

end

end OMA.R_mo_106971_R1_H1_R1
