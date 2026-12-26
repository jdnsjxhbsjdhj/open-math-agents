import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GraphReal (m : ℕ) (G : SimpleGraph (Fin m)) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ u v : Fin m, (u = v ∨ G.Adj u v) ∧ ∀ w, x w ≠ 0 → w = u ∨ w = v}

private noncomputable abbrev affineGraphMap {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → E2) (x : GraphReal m G) : E2 :=
  ∑ v : Fin m, x.1 v • p v

private noncomputable abbrev polyline {k : ℕ} (q : Fin (k + 2) → E2)
    (t : Set.Icc (0 : ℝ) 1) : E2 :=
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j : ℕ := min k ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  (1 - r) • q ⟨j, by omega⟩ + r • q ⟨j + 1, by omega⟩

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

private abbrev IsInteriorVertex {m : ℕ} (S : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ S ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

private abbrev oneSkeleton {m : ℕ} (S : Finset (Finset (Fin m))) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m

private abbrev stdTriangle : Set E2 :=
  {q : E2 | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}

private noncomputable abbrev corner (i : Fin 3) : E2 :=
  WithLp.toLp 2 ![if i = 0 then 1 else 0, if i = 1 then 1 else 0]

private abbrev cross (a b c : E2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private abbrev openSeg (a b : E2) : Set E2 :=
  {q : E2 | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = (1 - t) • a + t • b}

private abbrev triOpen (a b c : E2) : Set E2 :=
  {q : E2 | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    q = α • a + β • b + γ • c}

private abbrev triClosed (a b c : E2) : Set E2 :=
  {q : E2 | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
    q = α • a + β • b + γ • c}

private abbrev IsGoodEdgeSet {n : ℕ} (p : Fin n → E2) (E : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ E, e.card = 2) ∧
  (∀ u v : Fin n, ({u, v} : Finset (Fin n)) ∈ E →
    ∀ w : Fin n, w ≠ u → w ≠ v → p w ∉ openSeg (p u) (p v)) ∧
  (∀ u₁ v₁ u₂ v₂ : Fin n,
    ({u₁, v₁} : Finset (Fin n)) ∈ E → ({u₂, v₂} : Finset (Fin n)) ∈ E →
    ({u₁, v₁} : Finset (Fin n)) ≠ {u₂, v₂} →
    Disjoint (openSeg (p u₁) (p v₁)) (openSeg (p u₂) (p v₂)))

private abbrev vA (M : ℕ) : Fin (M + 3) := ⟨M, by omega⟩
private abbrev vB (M : ℕ) : Fin (M + 3) := ⟨M + 1, by omega⟩
private abbrev vC (M : ℕ) : Fin (M + 3) := ⟨M + 2, by omega⟩
private abbrev outerTri (M : ℕ) : Finset (Fin (M + 3)) := {vA M, vB M, vC M}

private abbrev topBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + (i.val - 1), by omega⟩

private abbrev botBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + k' + (i.val - 1), by omega⟩

private abbrev polyVert {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + 2 * k' + extra + (i.val - 1), by omega⟩

private abbrev IsEmptyTri {n : ℕ} (p : Fin n → E2) (E : Finset (Finset (Fin n))) (a b c : Fin n) : Prop :=
  ({a, b} : Finset (Fin n)) ∈ E ∧ ({b, c} : Finset (Fin n)) ∈ E ∧ ({c, a} : Finset (Fin n)) ∈ E ∧
  0 < cross (p a) (p b) (p c) ∧
  ∀ w : Fin n, w ∉ ({a, b, c} : Finset (Fin n)) → p w ∉ triClosed (p a) (p b) (p c)


private abbrev CorridorData {m k k' extra : ℕ} (G : SimpleGraph (Fin m))
    (p : Fin m → E2) (u v : Fin m) (q : Fin (k + 2) → E2) (q' : Fin (k' + 2) → E2)
    (p₀ : Fin (m + 2 * k' + extra + k') → E2)
    (E₀ : Finset (Finset (Fin (m + 2 * k' + extra + k')))) : Prop :=
      (∀ t : Set.Icc (0 : ℝ) 1, polyline q' t = polyline q t) ∧
      (∀ w : Fin m, p₀ ⟨w.val, by omega⟩ = p w) ∧
      (∀ i : Fin (k' + 2), p₀ (polyVert (extra := extra) u v i) = q' i) ∧
      Function.Injective p₀ ∧
      IsGoodEdgeSet p₀ E₀ ∧
      (∀ a b : Fin m, G.Adj a b → ({⟨a.val, by omega⟩, ⟨b.val, by omega⟩} : Finset _) ∈ E₀) ∧
      (∀ i : Fin k',
        let Qi := polyVert (extra := extra) u v ⟨i.val, by omega⟩
        let Qi1 := polyVert (extra := extra) u v ⟨i.val + 1, by omega⟩
        let Li1 := topBdry (extra := extra) u v ⟨i.val + 1, by omega⟩
        let Li2 := topBdry (extra := extra) u v ⟨i.val + 2, by omega⟩
        let Ri1 := botBdry (extra := extra) u v ⟨i.val + 1, by omega⟩
        let Ri2 := botBdry (extra := extra) u v ⟨i.val + 2, by omega⟩
        IsEmptyTri p₀ E₀ Qi Qi1 Li1 ∧ IsEmptyTri p₀ E₀ Qi1 Li2 Li1 ∧
        IsEmptyTri p₀ E₀ Qi1 Qi Ri1 ∧ IsEmptyTri p₀ E₀ Qi1 Ri1 Ri2) ∧
      ((∃ w : Fin (m + 2 * k' + extra + k'),
          w ≠ ⟨u.val, by omega⟩ ∧ w ≠ ⟨v.val, by omega⟩ ∧ p₀ w ∈ openSeg (p u) (p v)) ∨
        (∃ a b : Fin (m + 2 * k' + extra + k'),
          ({a, b} : Finset _) ∈ E₀ ∧ ({a, b} : Finset _) ≠ {⟨u.val, by omega⟩, ⟨v.val, by omega⟩} ∧
          ¬ Disjoint (openSeg (p u) (p v)) (openSeg (p₀ a) (p₀ b))))


private lemma e2_ext {a b : E2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private noncomputable def mkE2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

private lemma continuous_e2_coord (i : Fin 2) : Continuous (fun z : E2 => z i) :=
  PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i

private lemma continuous_mkE2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => mkE2 (f a) (g a)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

private lemma cross_swap23 (a b c : E2) : cross a b c = -cross a c b := by
  unfold cross; ring

private lemma cross_cyclic (a b c : E2) : cross a b c = cross b c a := by
  unfold cross; ring

private lemma cross_affine3 (a b x y z : E2) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    cross a b (α • x + β • y + γ • z) = α * cross a b x + β * cross a b y + γ * cross a b z := by
  unfold cross
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : α * x 0 + β * y 0 + γ * z 0 - a 0 =
      α * (x 0 - a 0) + β * (y 0 - a 0) + γ * (z 0 - a 0) := by
    calc α * x 0 + β * y 0 + γ * z 0 - a 0
        = α * x 0 + β * y 0 + γ * z 0 - (α + β + γ) * a 0 := by rw [hsum, one_mul]
      _ = _ := by ring
  have h2 : α * x 1 + β * y 1 + γ * z 1 - a 1 =
      α * (x 1 - a 1) + β * (y 1 - a 1) + γ * (z 1 - a 1) := by
    calc α * x 1 + β * y 1 + γ * z 1 - a 1
        = α * x 1 + β * y 1 + γ * z 1 - (α + β + γ) * a 1 := by rw [hsum, one_mul]
      _ = _ := by ring
  rw [h1, h2]; ring

private lemma barycentric_sum (a b c q : E2) :
    cross q b c + cross a q c + cross a b q = cross a b c := by
  unfold cross; ring

private lemma barycentric_comb (a b c q : E2) (hD : cross a b c ≠ 0) :
    (cross q b c / cross a b c) • a + (cross a q c / cross a b c) • b +
      (cross a b q / cross a b c) • c = q := by
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; ring

private lemma triClosed_perm_swap23 (a b c : E2) : triClosed a b c = triClosed a c b := by
  ext q; constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨α, γ, β, hα, hγ, hβ, by linarith, by abel⟩
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨α, γ, β, hα, hγ, hβ, by linarith, by abel⟩

private lemma triClosed_perm_cyclic (a b c : E2) : triClosed a b c = triClosed b c a := by
  ext q; constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨β, γ, α, hβ, hγ, hα, by linarith, by abel⟩
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨γ, α, β, hγ, hα, hβ, by linarith, by abel⟩

private lemma triOpen_convex (a b c : E2) : Convex ℝ (triOpen a b c) := by
  rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩ y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩
    u v hu hv huv
  refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂, ?_, ?_, ?_, by nlinarith, ?_⟩
  · rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv' : v = 1 := by linarith
      rw [hv']; nlinarith
    · nlinarith
  · rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv' : v = 1 := by linarith
      rw [hv']; nlinarith
    · nlinarith
  · rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv' : v = 1 := by linarith
      rw [hv']; nlinarith
    · nlinarith
  · apply e2_ext <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)

private lemma triClosed_subset_triOpen_of_verts {a b c x y z : E2}
    (hx : x ∈ triOpen a b c) (hy : y ∈ triOpen a b c) (hz : z ∈ triOpen a b c) :
    triClosed x y z ⊆ triOpen a b c := by
  rintro q ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  have hconv := triOpen_convex a b c
  by_cases hγ1 : γ = 1
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    rw [hα0, hβ0, hγ1]; simpa using hz
  · have h1γ : 0 < 1 - γ := lt_of_le_of_ne (by linarith) (fun h => hγ1 (by linarith))
    have hxy : (α / (1 - γ)) • x + (β / (1 - γ)) • y ∈ triOpen a b c :=
      hconv hx hy (div_nonneg hα h1γ.le) (div_nonneg hβ h1γ.le)
        (by rw [← add_div, show α + β = 1 - γ by linarith, div_self h1γ.ne'])
    have hq := hconv hxy hz h1γ.le hγ (by linarith)
    convert hq using 1
    apply e2_ext <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1γ.ne'])

private lemma not_mem_triOpen_verts {a b c : E2} (hpos : 0 < cross a b c) :
    a ∉ triOpen a b c ∧ b ∉ triOpen a b c ∧ c ∉ triOpen a b c := by
  have hmem : ∀ q ∈ triOpen a b c, 0 < cross q b c ∧ 0 < cross a q c ∧ 0 < cross a b q := by
    rintro q ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [cross_cyclic, cross_affine3 _ _ _ _ _ hsum]
      have h1 : cross b c a = cross a b c := (cross_cyclic a b c).symm
      have h2 : cross b c b = 0 := by unfold cross; ring
      have h3 : cross b c c = 0 := by unfold cross; ring
      rw [h1, h2, h3]; nlinarith
    · rw [cross_cyclic, cross_cyclic, cross_affine3 _ _ _ _ _ hsum]
      have h1 : cross c a a = 0 := by unfold cross; ring
      have h2 : cross c a b = cross a b c := by unfold cross; ring
      have h3 : cross c a c = 0 := by unfold cross; ring
      rw [h1, h2, h3]; nlinarith
    · rw [cross_affine3 _ _ _ _ _ hsum]
      have h1 : cross a b a = 0 := by unfold cross; ring
      have h2 : cross a b b = 0 := by unfold cross; ring
      rw [h1, h2]; nlinarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (hmem a h).2.1; unfold cross at this; linarith
  · have := (hmem b h).1; unfold cross at this; linarith
  · have := (hmem c h).1; unfold cross at this; linarith

private noncomputable def triToStdHomeo (P₀ P₁ P₂ : E2) (hD : cross P₀ P₁ P₂ ≠ 0) : E2 ≃ₜ E2 where
  toFun z := mkE2 (cross z P₁ P₂ / cross P₀ P₁ P₂) (cross P₀ z P₂ / cross P₀ P₁ P₂)
  invFun w := w 0 • P₀ + w 1 • P₁ + (1 - w 0 - w 1) • P₂
  left_inv z := by
    change (cross z P₁ P₂ / cross P₀ P₁ P₂) • P₀ + (cross P₀ z P₂ / cross P₀ P₁ P₂) • P₁ +
      (1 - cross z P₁ P₂ / cross P₀ P₁ P₂ - cross P₀ z P₂ / cross P₀ P₁ P₂) • P₂ = z
    have h3 : 1 - cross z P₁ P₂ / cross P₀ P₁ P₂ - cross P₀ z P₂ / cross P₀ P₁ P₂ =
        cross P₀ P₁ z / cross P₀ P₁ P₂ := by
      have hs := barycentric_sum P₀ P₁ P₂ z
      field_simp [hD]; linarith
    rw [h3]
    exact barycentric_comb P₀ P₁ P₂ z hD
  right_inv w := by
    apply e2_ext
    · change cross (w 0 • P₀ + w 1 • P₁ + (1 - w 0 - w 1) • P₂) P₁ P₂ / cross P₀ P₁ P₂ = w 0
      have hs : w 0 + w 1 + (1 - w 0 - w 1) = 1 := by ring
      rw [cross_cyclic, cross_affine3 _ _ _ _ _ hs]
      have h1 : cross P₁ P₂ P₀ = cross P₀ P₁ P₂ := (cross_cyclic P₀ P₁ P₂).symm
      have h2 : cross P₁ P₂ P₁ = 0 := by unfold cross; ring
      have h3 : cross P₁ P₂ P₂ = 0 := by unfold cross; ring
      rw [h1, h2, h3]; field_simp [hD]; ring
    · change cross P₀ (w 0 • P₀ + w 1 • P₁ + (1 - w 0 - w 1) • P₂) P₂ / cross P₀ P₁ P₂ = w 1
      have hs : w 0 + w 1 + (1 - w 0 - w 1) = 1 := by ring
      rw [cross_cyclic, cross_cyclic, cross_affine3 _ _ _ _ _ hs]
      have h1 : cross P₂ P₀ P₀ = 0 := by unfold cross; ring
      have h2 : cross P₂ P₀ P₁ = cross P₀ P₁ P₂ := by unfold cross; ring
      have h3 : cross P₂ P₀ P₂ = 0 := by unfold cross; ring
      rw [h1, h2, h3]; field_simp [hD]; ring
  continuous_toFun := by
    refine continuous_mkE2 ?_ ?_
    · refine Continuous.div_const ?_ _
      unfold cross
      exact ((continuous_const.sub (continuous_e2_coord 0)).mul
        (continuous_const.sub (continuous_e2_coord 1))).sub
        ((continuous_const.sub (continuous_e2_coord 1)).mul
        (continuous_const.sub (continuous_e2_coord 0)))
    · refine Continuous.div_const ?_ _
      unfold cross
      exact (((continuous_e2_coord 0).sub continuous_const).mul continuous_const).sub
        (((continuous_e2_coord 1).sub continuous_const).mul continuous_const)
  continuous_invFun :=
    (((continuous_e2_coord 0).smul continuous_const).add
      ((continuous_e2_coord 1).smul continuous_const)).add
      (((continuous_const.sub (continuous_e2_coord 0)).sub (continuous_e2_coord 1)).smul
        continuous_const)

private lemma triToStdHomeo_image_triClosed (P₀ P₁ P₂ : E2) (hD : cross P₀ P₁ P₂ ≠ 0) :
    triToStdHomeo P₀ P₁ P₂ hD '' triClosed P₀ P₁ P₂ = stdTriangle := by
  ext w; constructor
  · rintro ⟨z, ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩, rfl⟩
    have heq : α • P₀ + β • P₁ + γ • P₂ = (triToStdHomeo P₀ P₁ P₂ hD).symm (mkE2 α β) := by
      change α • P₀ + β • P₁ + γ • P₂ = α • P₀ + β • P₁ + (1 - α - β) • P₂
      rw [show 1 - α - β = γ by linarith]
    rw [heq, (triToStdHomeo P₀ P₁ P₂ hD).apply_symm_apply]
    exact ⟨hα, hβ, by change α + β ≤ 1; linarith⟩
  · rintro ⟨hw0, hw1, hwsum⟩
    refine ⟨(triToStdHomeo P₀ P₁ P₂ hD).symm w,
      ⟨w 0, w 1, 1 - w 0 - w 1, hw0, hw1, by linarith, by ring, rfl⟩,
      (triToStdHomeo P₀ P₁ P₂ hD).apply_symm_apply w⟩

private lemma triToStdHomeo_image_triOpen (P₀ P₁ P₂ : E2) (hD : cross P₀ P₁ P₂ ≠ 0) :
    triToStdHomeo P₀ P₁ P₂ hD '' triOpen P₀ P₁ P₂ =
      {w : E2 | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < 1} := by
  ext w; constructor
  · rintro ⟨z, ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩, rfl⟩
    have heq : α • P₀ + β • P₁ + γ • P₂ = (triToStdHomeo P₀ P₁ P₂ hD).symm (mkE2 α β) := by
      change α • P₀ + β • P₁ + γ • P₂ = α • P₀ + β • P₁ + (1 - α - β) • P₂
      rw [show 1 - α - β = γ by linarith]
    rw [heq, (triToStdHomeo P₀ P₁ P₂ hD).apply_symm_apply]
    exact ⟨hα, hβ, by change α + β < 1; linarith⟩
  · rintro ⟨hw0, hw1, hwsum⟩
    refine ⟨(triToStdHomeo P₀ P₁ P₂ hD).symm w,
      ⟨w 0, w 1, 1 - w 0 - w 1, hw0, hw1, by linarith, by ring, rfl⟩,
      (triToStdHomeo P₀ P₁ P₂ hD).apply_symm_apply w⟩

private lemma triToStdHomeo_affine_corners (P₀ P₁ P₂ : E2) (hD : cross P₀ P₁ P₂ ≠ 0)
    (c : Fin 3 → ℝ) (hsum : ∑ i : Fin 3, c i = 1) :
    triToStdHomeo P₀ P₁ P₂ hD (c 0 • P₀ + c 1 • P₁ + c 2 • P₂) =
      ∑ i : Fin 3, c i • corner i := by
  have hsum' : c 0 + c 1 + c 2 = 1 := by
    simpa [Fin.sum_univ_three] using hsum
  have heq : c 0 • P₀ + c 1 • P₁ + c 2 • P₂ =
      (triToStdHomeo P₀ P₁ P₂ hD).symm (mkE2 (c 0) (c 1)) := by
    change c 0 • P₀ + c 1 • P₁ + c 2 • P₂ = c 0 • P₀ + c 1 • P₁ + (1 - c 0 - c 1) • P₂
    rw [show 1 - c 0 - c 1 = c 2 by linarith]
  rw [heq, (triToStdHomeo P₀ P₁ P₂ hD).apply_symm_apply]
  apply e2_ext
  · simp [Fin.sum_univ_three, corner, mkE2]
  · simp [Fin.sum_univ_three, corner, mkE2]

private lemma frontier_stdTriangle_not_open {w : E2} (hw : w ∈ frontier stdTriangle) :
    ¬ (0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < 1) := by
  rintro ⟨h0, h1, hsum⟩
  have hopen : IsOpen {q : E2 | 0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1} :=
    (isOpen_lt continuous_const (continuous_e2_coord 0)).inter
      ((isOpen_lt continuous_const (continuous_e2_coord 1)).inter
        (isOpen_lt ((continuous_e2_coord 0).add (continuous_e2_coord 1)) continuous_const))
  have hsub : {q : E2 | 0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1} ⊆ stdTriangle :=
    fun q ⟨hq0, hq1, hqsum⟩ => ⟨hq0.le, hq1.le, hqsum.le⟩
  exact hw.2 (interior_maximal hsub hopen ⟨h0, h1, hsum⟩)

private lemma isCompact_geomReal (n : ℕ) (T : Finset (Finset (Fin n))) :
    CompactSpace (GeomReal n T) := by
  let S : Set (Fin n → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}
  have hS_sub : S ⊆ stdSimplex ℝ (Fin n) := fun x hx => ⟨hx.1, hx.2.1⟩
  have hS_closed : IsClosed S := by
    have h1 : S = stdSimplex ℝ (Fin n) ∩
        ⋃ t ∈ (T : Set (Finset (Fin n))), ⋂ (v : Fin n) (_ : v ∉ t), {x : Fin n → ℝ | x v = 0} := by
      ext x
      simp only [S, stdSimplex, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_coe]
      constructor
      · rintro ⟨h0, h1, t, ht, hsupp⟩
        refine ⟨⟨h0, h1⟩, t, ht, fun v hv => ?_⟩
        by_contra hne; exact hv (hsupp v hne)
      · rintro ⟨⟨h0, h1⟩, t, ht, hzero⟩
        refine ⟨h0, h1, t, ht, fun v hne => ?_⟩
        by_contra hv; exact hne (hzero v hv)
    rw [h1]
    refine (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin n)).inter ?_
    exact T.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  exact isCompact_iff_compactSpace.mp
    ((isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin n)).of_isClosed_subset hS_closed hS_sub)

private lemma continuous_affineMap {n : ℕ} {T : Finset (Finset (Fin n))} (w : Fin n → E2) :
    Continuous (affineMap (T := T) w) :=
  continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const

private lemma triOpen_perm_swap23 (a b c : E2) : triOpen a b c = triOpen a c b := by
  ext q; constructor <;>
    (rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩;
     exact ⟨α, γ, β, hα, hγ, hβ, by linarith, by abel⟩)

private lemma triOpen_perm_cyclic (a b c : E2) : triOpen a b c = triOpen b c a := by
  ext q; constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨β, γ, α, hβ, hγ, hα, by linarith, by abel⟩
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    exact ⟨γ, α, β, hγ, hα, hβ, by linarith, by abel⟩

private lemma tri_perm_props {A B C P₀ P₁ P₂ : E2}
    (hABC : 0 < cross A B C)
    (hmem0 : P₀ = A ∨ P₀ = B ∨ P₀ = C)
    (hmem1 : P₁ = A ∨ P₁ = B ∨ P₁ = C)
    (hmem2 : P₂ = A ∨ P₂ = B ∨ P₂ = C)
    (h01 : P₀ ≠ P₁) (h02 : P₀ ≠ P₂) (h12 : P₁ ≠ P₂) :
    cross P₀ P₁ P₂ ≠ 0 ∧
      triClosed P₀ P₁ P₂ = triClosed A B C ∧
      triOpen P₀ P₁ P₂ = triOpen A B C := by
  rcases hmem0 with rfl | rfl | rfl <;>
    rcases hmem1 with rfl | rfl | rfl <;>
    rcases hmem2 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
    | exact ⟨hABC.ne', rfl, rfl⟩
    | exact ⟨by rw [cross_swap23]; linarith, triClosed_perm_swap23 _ _ _, triOpen_perm_swap23 _ _ _⟩
    | exact ⟨by rw [cross_cyclic]; exact hABC.ne',
        triClosed_perm_cyclic _ _ _, triOpen_perm_cyclic _ _ _⟩
    | exact ⟨by rw [← cross_cyclic]; exact hABC.ne',
        (triClosed_perm_cyclic _ _ _).symm, (triOpen_perm_cyclic _ _ _).symm⟩
    | exact ⟨by rw [cross_cyclic, cross_swap23]; linarith,
        (triClosed_perm_cyclic _ _ _).trans (triClosed_perm_swap23 _ _ _),
        (triOpen_perm_cyclic _ _ _).trans (triOpen_perm_swap23 _ _ _)⟩
    | exact ⟨by rw [← cross_cyclic, cross_swap23]; linarith,
        (triClosed_perm_swap23 _ _ _).trans (triClosed_perm_cyclic _ _ _),
        (triOpen_perm_swap23 _ _ _).trans (triOpen_perm_cyclic _ _ _)⟩

private lemma cross_sum_affine {ι : Type*} (s : Finset ι) (a b : E2) (w : ι → ℝ) (q : ι → E2)
    (hsum : ∑ i ∈ s, w i = 1) :
    cross a b (∑ i ∈ s, w i • q i) = ∑ i ∈ s, w i * cross a b (q i) := by
  unfold cross
  have h0 : (∑ i ∈ s, w i • q i) 0 - a 0 = ∑ i ∈ s, w i * (q i 0 - a 0) := by
    have hsum0 : (∑ i ∈ s, w i • q i) 0 = ∑ i ∈ s, w i * q i 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.sum_insert hi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
    rw [hsum0]
    calc (∑ i ∈ s, w i * q i 0) - a 0
        = (∑ i ∈ s, w i * q i 0) - (∑ i ∈ s, w i) * a 0 := by rw [hsum, one_mul]
      _ = (∑ i ∈ s, w i * q i 0) - ∑ i ∈ s, w i * a 0 := by rw [Finset.sum_mul]
      _ = ∑ i ∈ s, (w i * q i 0 - w i * a 0) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i ∈ s, w i * (q i 0 - a 0) := Finset.sum_congr rfl fun i _ => by ring
  have h1 : (∑ i ∈ s, w i • q i) 1 - a 1 = ∑ i ∈ s, w i * (q i 1 - a 1) := by
    have hsum1 : (∑ i ∈ s, w i • q i) 1 = ∑ i ∈ s, w i * q i 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.sum_insert hi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
    rw [hsum1]
    calc (∑ i ∈ s, w i * q i 1) - a 1
        = (∑ i ∈ s, w i * q i 1) - (∑ i ∈ s, w i) * a 1 := by rw [hsum, one_mul]
      _ = (∑ i ∈ s, w i * q i 1) - ∑ i ∈ s, w i * a 1 := by rw [Finset.sum_mul]
      _ = ∑ i ∈ s, (w i * q i 1 - w i * a 1) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i ∈ s, w i * (q i 1 - a 1) := Finset.sum_congr rfl fun i _ => by ring
  rw [h0, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma affine_mem_triOpen_of_pos_weight {n : ℕ} {A B C : E2} (hpos : 0 < cross A B C)
    {w : Fin n → ℝ} {q : Fin n → E2}
    (hw0 : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hq_closed : ∀ i, q i ∈ triClosed A B C)
    {i₀ : Fin n} (hwi₀ : 0 < w i₀) (hqi₀ : q i₀ ∈ triOpen A B C) :
    (∑ i, w i • q i) ∈ triOpen A B C := by
  have hcross_closed : ∀ z ∈ triClosed A B C,
      0 ≤ cross z B C ∧ 0 ≤ cross A z C ∧ 0 ≤ cross A B z := by
    rintro z ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [cross_cyclic, cross_affine3 _ _ _ _ _ hs]
      have h1 : cross B C A = cross A B C := (cross_cyclic A B C).symm
      have h2 : cross B C B = 0 := by unfold cross; ring
      have h3 : cross B C C = 0 := by unfold cross; ring
      rw [h1, h2, h3]; nlinarith
    · rw [cross_cyclic, cross_cyclic, cross_affine3 _ _ _ _ _ hs]
      have h1 : cross C A A = 0 := by unfold cross; ring
      have h2 : cross C A B = cross A B C := by unfold cross; ring
      have h3 : cross C A C = 0 := by unfold cross; ring
      rw [h1, h2, h3]; nlinarith
    · rw [cross_affine3 _ _ _ _ _ hs]
      have h1 : cross A B A = 0 := by unfold cross; ring
      have h2 : cross A B B = 0 := by unfold cross; ring
      rw [h1, h2]; nlinarith
  have hcross_open : ∀ z ∈ triOpen A B C,
      0 < cross z B C ∧ 0 < cross A z C ∧ 0 < cross A B z := by
    rintro z ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [cross_cyclic, cross_affine3 _ _ _ _ _ hs]
      have h1 : cross B C A = cross A B C := (cross_cyclic A B C).symm
      have h2 : cross B C B = 0 := by unfold cross; ring
      have h3 : cross B C C = 0 := by unfold cross; ring
      rw [h1, h2, h3]; nlinarith
    · rw [cross_cyclic, cross_cyclic, cross_affine3 _ _ _ _ _ hs]
      have h1 : cross C A A = 0 := by unfold cross; ring
      have h2 : cross C A B = cross A B C := by unfold cross; ring
      have h3 : cross C A C = 0 := by unfold cross; ring
      rw [h1, h2, h3]; nlinarith
    · rw [cross_affine3 _ _ _ _ _ hs]
      have h1 : cross A B A = 0 := by unfold cross; ring
      have h2 : cross A B B = 0 := by unfold cross; ring
      rw [h1, h2]; nlinarith
  let P : E2 := ∑ i, w i • q i
  have h1 : 0 < cross P B C := by
    rw [cross_cyclic, cross_sum_affine Finset.univ B C w q hwsum]
    have hterm : 0 < w i₀ * cross B C (q i₀) := by
      have := (hcross_open (q i₀) hqi₀).1; rw [cross_cyclic] at this; exact mul_pos hwi₀ this
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * cross B C (q i) := fun i _ => by
      have := (hcross_closed (q i) (hq_closed i)).1; rw [cross_cyclic] at this; exact mul_nonneg (hw0 i) this
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnn (Finset.mem_univ i₀))
  have h2 : 0 < cross A P C := by
    rw [cross_cyclic, cross_cyclic, cross_sum_affine Finset.univ C A w q hwsum]
    have hterm : 0 < w i₀ * cross C A (q i₀) := by
      have := (hcross_open (q i₀) hqi₀).2.1; rw [cross_cyclic, cross_cyclic] at this; exact mul_pos hwi₀ this
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * cross C A (q i) := fun i _ => by
      have := (hcross_closed (q i) (hq_closed i)).2.1; rw [cross_cyclic, cross_cyclic] at this; exact mul_nonneg (hw0 i) this
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnn (Finset.mem_univ i₀))
  have h3 : 0 < cross A B P := by
    rw [cross_sum_affine Finset.univ A B w q hwsum]
    have hterm : 0 < w i₀ * cross A B (q i₀) := mul_pos hwi₀ (hcross_open (q i₀) hqi₀).2.2
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * cross A B (q i) := fun i _ =>
      mul_nonneg (hw0 i) (hcross_closed (q i) (hq_closed i)).2.2
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnn (Finset.mem_univ i₀))
  refine ⟨cross P B C / cross A B C, cross A P C / cross A B C, cross A B P / cross A B C,
    div_pos h1 hpos, div_pos h2 hpos, div_pos h3 hpos, ?_, (barycentric_comb A B C P hpos.ne').symm⟩
  have hs := barycentric_sum A B C P
  field_simp [hpos.ne']; linarith

private abbrev incM (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + k')) ↪ Fin ((m + 2 * k' + extra + k') + 3) :=
  Fin.castLEEmb (Nat.le_add_right _ 3)

private abbrev cu₀ {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨u.val, by omega⟩
private abbrev cv₀ {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨v.val, by omega⟩
private abbrev cL₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (topBdry (extra := extra) u v i)
private abbrev cR₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (botBdry (extra := extra) u v i)
private abbrev cQ₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (polyVert (extra := extra) u v i)

private abbrev cTopA₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cTopB₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotC₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotD₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩}

private def cTinTop {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cTopA₀ (extra := extra) u v)) ∪ (Finset.univ.image (cTopB₀ (extra := extra) u v))
private def cTinBot {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cBotC₀ (extra := extra) u v)) ∪ (Finset.univ.image (cBotD₀ (extra := extra) u v))
private def cTin {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  cTinTop (extra := extra) u v ∪ cTinBot (extra := extra) u v

private abbrev cTopC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 3, by omega⟩
private abbrev cBotC (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + 5)) := ⟨(m + 2 * k' + extra) + 4, by omega⟩
private abbrev cu_n {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨u.val, by omega⟩
private abbrev cv_n {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + 5)) := ⟨v.val, by omega⟩
private abbrev cL_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + (i.val - 1), by omega⟩
private abbrev cR_n {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + 5)) :=
  if i.val = 0 then cu_n (k' := k') (extra := extra) u else if i.val = k' + 1 then cv_n (k' := k') (extra := extra) v else ⟨m + k' + (i.val - 1), by omega⟩
private abbrev cOuter_n (m k' extra : ℕ) : Finset (Fin ((m + 2 * k' + extra + 5))) :=
  {⟨(m + 2 * k' + extra), by omega⟩, ⟨(m + 2 * k' + extra) + 1, by omega⟩, ⟨(m + 2 * k' + extra) + 2, by omega⟩}

private def cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3)) : Fin ((m + 2 * k' + extra + 5)) :=
  if h1 : w.val < (m + 2 * k' + extra) then ⟨w.val, by omega⟩
  else if h2 : (m + 2 * k' + extra + k') ≤ w.val then ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩
  else cu_n (k' := k') (extra := extra) u

private def cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5))) : Fin ((m + 2 * k' + extra + k') + 3) :=
  if h1 : z.val < (m + 2 * k' + extra) then ⟨z.val, by omega⟩
  else if h2 : z.val < (m + 2 * k' + extra) + 3 then ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩
  else cu₀ (k' := k') (extra := extra) u

private def cTtop_n {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cTopC m k' extra, cL_n (extra := extra) u v ⟨i.val, by omega⟩, cL_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private def cTbot_n {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + 5)))) :=
  insert ({cBotC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _)
    (Finset.univ.image fun i : Fin (k' + 1) =>
      ({cBotC m k' extra, cR_n (extra := extra) u v ⟨i.val, by omega⟩, cR_n (extra := extra) u v ⟨i.val + 1, by omega⟩} : Finset _))

private lemma cQ₀_val {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    (cQ₀ (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k' + 1 then v.val else (m + 2 * k' + extra) + (i.val - 1) := by
  simp only [cQ₀, incM, polyVert, Fin.castLEEmb_apply, Fin.val_castLE]
  split_ifs <;> rfl

private lemma cQ₀_inj {m k' extra : ℕ} {u v : Fin m} (huv : u ≠ v) :
    Function.Injective (cQ₀ (k' := k') (extra := extra) u v) := fun a b h => by
  have hv := congrArg Fin.val h; rw [cQ₀_val, cQ₀_val] at hv
  have huv_val : u.val ≠ v.val := fun he => huv (Fin.ext he)
  have := u.isLt; have := v.isLt; split_ifs at hv <;> apply Fin.ext <;> omega

private lemma cUnmap_cRemap {m k' extra : ℕ} (u : Fin m) (w : Fin ((m + 2 * k' + extra + k') + 3))
    (hw : w.val < (m + 2 * k' + extra) ∨ (m + 2 * k' + extra + k') ≤ w.val) :
    cUnmap (k' := k') (extra := extra) u (cRemap (k' := k') (extra := extra) u w) = w := by
  rcases hw with h1 | h2
  · have hr : cRemap (k' := k') (extra := extra) u w = ⟨w.val, by omega⟩ := by
      dsimp only [cRemap]; rw [dif_pos h1]
    rw [hr]; apply Fin.ext; dsimp only [cUnmap]; rw [dif_pos h1]
  · have h1 : ¬ w.val < (m + 2 * k' + extra) := by omega
    have hr : cRemap (k' := k') (extra := extra) u w =
        ⟨(m + 2 * k' + extra) + (w.val - (m + 2 * k' + extra + k')), by have := w.isLt; omega⟩ := by
      dsimp only [cRemap]; rw [dif_neg h1, dif_pos h2]
    rw [hr]; apply Fin.ext; dsimp only [cUnmap]
    rw [dif_neg (by omega), dif_pos (by have := w.isLt; omega)]; dsimp; omega

private lemma cRemap_cUnmap {m k' extra : ℕ} (u : Fin m) (z : Fin ((m + 2 * k' + extra + 5)))
    (hz : z.val < (m + 2 * k' + extra) + 3) :
    cRemap (k' := k') (extra := extra) u (cUnmap (k' := k') (extra := extra) u z) = z := by
  by_cases h1 : z.val < (m + 2 * k' + extra)
  · have hu : cUnmap (k' := k') (extra := extra) u z = ⟨z.val, by omega⟩ := by
      dsimp only [cUnmap]; rw [dif_pos h1]
    rw [hu]; apply Fin.ext; dsimp only [cRemap]; rw [dif_pos h1]
  · have hu : cUnmap (k' := k') (extra := extra) u z =
        ⟨(m + 2 * k' + extra + k') + (z.val - (m + 2 * k' + extra)), by omega⟩ := by
      dsimp only [cUnmap]; rw [dif_neg h1, dif_pos hz]
    rw [hu]; apply Fin.ext; dsimp only [cRemap]
    rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega

private lemma cOuter_remap {m k' extra : ℕ} (u : Fin m) :
    (outerTri ((m + 2 * k' + extra + k'))).image (cRemap (k' := k') (extra := extra) u) = cOuter_n m k' extra := by
  ext z
  simp only [outerTri, cOuter_n, Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  have hA : cRemap (k' := k') (extra := extra) u (vA ((m + 2 * k' + extra + k'))) = ⟨(m + 2 * k' + extra), by omega⟩ := by
    apply Fin.ext; dsimp [cRemap, vA]; rw [dif_neg (by omega), dif_pos le_rfl]; dsimp; omega
  have hB : cRemap (k' := k') (extra := extra) u (vB ((m + 2 * k' + extra + k'))) = ⟨(m + 2 * k' + extra) + 1, by omega⟩ := by
    apply Fin.ext; dsimp [cRemap, vB]; rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
  have hC : cRemap (k' := k') (extra := extra) u (vC ((m + 2 * k' + extra + k'))) = ⟨(m + 2 * k' + extra) + 2, by omega⟩ := by
    apply Fin.ext; dsimp [cRemap, vC]; rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
  rw [hA, hB, hC]



private abbrev StripReplacement {m k' extra : ℕ} (u v : Fin m)
    (T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))) : Prop :=
    let T_ext := T₀ \ cTin (extra := extra) u v
    let T_n := T_ext.image (Finset.image (cRemap (k' := k') (extra := extra) u)) ∪ cTtop_n (extra := extra) u v ∪ cTbot_n (extra := extra) u v
    ∃ Θ : GeomReal ((m + 2 * k' + extra + 5)) T_n ≃ₜ GeomReal ((m + 2 * k' + extra + k') + 3) T₀,
      (∀ x : GeomReal ((m + 2 * k' + extra + 5)) T_n,
        (∃ t ∈ T_ext.image (Finset.image (cRemap (k' := k') (extra := extra) u)), ∀ z, x.1 z ≠ 0 → z ∈ t) →
        ∀ w : Fin ((m + 2 * k' + extra + k') + 3),
          (Θ x).1 w = if w.val < (m + 2 * k' + extra) ∨ (m + 2 * k' + extra + k') ≤ w.val then x.1 (cRemap (k' := k') (extra := extra) u w) else 0) ∧
      (∀ (t : Set.Icc (0 : ℝ) 1) (x : GeomReal ((m + 2 * k' + extra + 5)) T_n),
        x.1 (cu_n (k' := k') (extra := extra) u) = 1 - t.1 → x.1 (cv_n (k' := k') (extra := extra) v) = t.1 →
        (∀ z, z ≠ cu_n (k' := k') (extra := extra) u → z ≠ cv_n (k' := k') (extra := extra) v → x.1 z = 0) →
        let s_r : ℝ := t.1 * ((k' + 1 : ℕ) : ℝ)
        let j_r : ℕ := min k' ⌊s_r⌋₊
        let r_r : ℝ := s_r - (j_r : ℝ)
        ∀ w : Fin ((m + 2 * k' + extra + k') + 3),
          (Θ x).1 w = if w = cQ₀ (extra := extra) u v ⟨j_r, by omega⟩ then 1 - r_r
            else if w = cQ₀ (extra := extra) u v ⟨j_r + 1, by omega⟩ then r_r else 0) ∧
      (∀ x : GeomReal ((m + 2 * k' + extra + 5)) T_n,
        (∀ w : Fin ((m + 2 * k' + extra + k') + 3), w.val < (m + 2 * k' + extra + k') → (Θ x).1 w = 0) →
        ∀ z : Fin ((m + 2 * k' + extra + 5)),
          x.1 z = if z.val < (m + 2 * k' + extra) + 3 then (Θ x).1 (cUnmap (k' := k') (extra := extra) u z) else 0)


/-- Complete the fixed straight edges to a triangulation inside an outer triangle. -/
def H1 : Prop :=
  ∀ (M : ℕ) (p : Fin M → E2) (E₀ : Finset (Finset (Fin M))),
    0 < M → Function.Injective p → IsGoodEdgeSet p E₀ →
    ∃ (T : Finset (Finset (Fin (M + 3)))) (p' : Fin (M + 3) → E2)
      (E : Finset (Finset (Fin (M + 3)))),
      (∀ v : Fin M, p' (Fin.castLE (Nat.le_add_right M 3) v) = p v) ∧
      Function.Injective p' ∧
      0 < cross (p' (vA M)) (p' (vB M)) (p' (vC M)) ∧
      (∀ v : Fin M, p v ∈ triOpen (p' (vA M)) (p' (vB M)) (p' (vC M))) ∧
      IsGoodEdgeSet p' E ∧
      (∀ e ∈ E₀, e.image (Fin.castLE (Nat.le_add_right M 3)) ∈ E) ∧
      (∀ a b : Fin M, ({a, b} : Finset (Fin M)) ∈ E₀ →
        ∃ t ∈ T, Fin.castLE (Nat.le_add_right M 3) a ∈ t ∧
          Fin.castLE (Nat.le_add_right M 3) b ∈ t) ∧
      outerTri M ∉ T ∧
      IsSphereTriangulation (M + 3) (insert (outerTri M) T) ∧
      (∀ t ∈ T, ∀ a b : Fin (M + 3), a ∈ t → b ∈ t → a ≠ b →
        ({a, b} : Finset (Fin (M + 3))) ∈ E) ∧
      (∀ a b c : Fin (M + 3), IsEmptyTri p' E a b c →
        ({a, b, c} : Finset (Fin (M + 3))) ∈ T) ∧
      Function.Injective (affineMap (T := T) p') ∧
      Set.range (affineMap (T := T) p') = triClosed (p' (vA M)) (p' (vB M)) (p' (vC M))

/-- Put the polygonal arc in a triangulated strip that leaves the fixed edges clear. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → E2) (u v : Fin m)
    (k : ℕ) (q : Fin (k + 2) → E2),
    Function.Injective (affineGraphMap (G := G) p) →
    u ≠ v → ¬ G.Adj u v →
    q 0 = p u → q (Fin.last (k + 1)) = p v →
    Function.Injective (polyline q) →
    (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
      polyline q t ∉ Set.range (affineGraphMap (G := G) p)) →
    ∃ (k' : ℕ) (_ : 1 ≤ k') (q' : Fin (k' + 2) → E2) (extra : ℕ)
      (p₀ : Fin (m + 2 * k' + extra + k') → E2)
      (E₀ : Finset (Finset (Fin (m + 2 * k' + extra + k')))),
      CorridorData G p u v q q' p₀ E₀

/-- Replace the strip in the face list and keep the original graph vertices and edges. -/
def H3 : Prop :=
  ∀ {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (_ : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    (_ : cTin (extra := extra) u v ⊆ T₀)
    (_ : outerTri ((m + 2 * k' + extra + k')) ∉ T₀)
    (_ : ∀ t ∈ T₀, ¬ (cu₀ (k' := k') (extra := extra) u ∈ t ∧ cv₀ (k' := k') (extra := extra) v ∈ t))
    (_ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀)),
    let T_ext := T₀ \ cTin (extra := extra) u v
    let T_n := T_ext.image (Finset.image (cRemap (k' := k') (extra := extra) u)) ∪ cTtop_n (extra := extra) u v ∪ cTbot_n (extra := extra) u v
    (cOuter_n m k' extra).card = 3 ∧
    cOuter_n m k' extra ∉ T_n ∧
    IsSphereTriangulation ((m + 2 * k' + extra + 5)) (insert (cOuter_n m k' extra) T_n) ∧
    (∀ a b : Fin m, (a = b ∨ ∃ t ∈ T₀,
      incM m k' extra ⟨a.val, by omega⟩ ∈ t ∧ incM m k' extra ⟨b.val, by omega⟩ ∈ t) →
      ∃ t ∈ T_ext, incM m k' extra ⟨a.val, by omega⟩ ∈ t ∧
        incM m k' extra ⟨b.val, by omega⟩ ∈ t)

/-- Identify the replacement with the original strip and preserve its arc parameters. -/
def H4 : Prop :=
  ∀ {m k' extra : ℕ} (hk' : 1 ≤ k') {u v : Fin m} (_ : u ≠ v)
    {T₀ : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3)))}
    (_ : cTin (extra := extra) u v ⊆ T₀)
    (_ : ∀ t ∈ T₀, ¬ (cu₀ (k' := k') (extra := extra) u ∈ t ∧ cv₀ (k' := k') (extra := extra) v ∈ t))
    (_ : IsSphereTriangulation ((m + 2 * k' + extra + k') + 3) (insert (outerTri ((m + 2 * k' + extra + k'))) T₀)),
    StripReplacement (k' := k') (extra := extra) u v T₀

section

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  change H1 → H2 → H3 → H4 →
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → E2) (u v : Fin m)
      (k : ℕ) (q : Fin (k + 2) → E2),
      Function.Injective (affineGraphMap (G := G) p) →
      u ≠ v → ¬ G.Adj u v →
      q 0 = p u → q (Fin.last (k + 1)) = p v →
      Function.Injective (polyline q) →
      (∀ t : Set.Icc (0 : ℝ) 1, 0 < t.1 → t.1 < 1 →
        polyline q t ∉ Set.range (affineGraphMap (G := G) p)) →
      ∃ (N : ℕ) (T : Finset (Finset (Fin N))) (outer : Finset (Fin N))
        (j : Fin m ↪ Fin N),
        outer.card = 3 ∧ outer ∉ T ∧ IsSphereTriangulation N (insert outer T) ∧
        ∀ b : Fin 3 ↪ Fin N, Finset.univ.image b = outer →
          ∃ (F : E2 ≃ₜ E2) (old : GeomReal N T ≃ₜ stdTriangle)
            (g : GraphReal m G → GeomReal N T) (a : Set.Icc (0 : ℝ) 1 → GeomReal N T),
            (∀ x, (old (g x)).val = F (affineGraphMap p x)) ∧
            (∀ t, (old (a t)).val = F (polyline q t)) ∧
            (∀ (w : Fin N → E2) x, affineMap w (g x) = affineGraphMap (w ∘ j) x) ∧
            (∀ (w : Fin N → E2) t,
              affineMap w (a t) = (1 - t.1) • w (j u) + t.1 • w (j v)) ∧
            ∀ x, (old x).val ∈ frontier stdTriangle →
              (∀ z ∉ outer, x.1 z = 0) ∧
              (old x).val = ∑ i : Fin 3, x.1 (b i) • corner i
  intro hH1 hH2 hH3 hH4 m G p u v k q hp_inj huv hnuv hq0 hq1 hq_inj hclear
  obtain ⟨k', hk', q', extra, p₀, E₀, hq'_eq, hp₀_G, hp₀_Q, hp₀_inj, hE₀_good, hE₀_G,
    hcorridor, hblock⟩ :=
    hH2 m G p u v k q hp_inj huv hnuv hq0 hq1 hq_inj hclear
  obtain ⟨T₀, p', E, hp'_ext, hp'_inj, hABC_pos, hp_triOpen, hE_good, hE₀_sub, hE₀_tri,
    houter₀_not, hsphere₀, hT₀_edges, hT₀_empty, haff₀_inj, haff₀_range⟩ :=
    hH1 ((m + 2 * k' + extra + k')) p₀ E₀ (by omega) hp₀_inj hE₀_good
  have hu₀_ne_v₀ : cu₀ (k' := k') (extra := extra) u ≠ cv₀ (k' := k') (extra := extra) v := fun h => huv (Fin.ext (by have := congrArg Fin.val h; exact this))
  have huv_notE : ({cu₀ (k' := k') (extra := extra) u, cv₀ (k' := k') (extra := extra) v} : Finset _) ∉ E := by
    intro huvE
    have hpu : p' (cu₀ (k' := k') (extra := extra) u) = p u := by
      have : cu₀ (k' := k') (extra := extra) u = incM m k' extra ⟨u.val, by omega⟩ := Fin.ext rfl
      rw [this]; simp only [incM, Fin.castLEEmb_apply]; rw [hp'_ext, hp₀_G]
    have hpv : p' (cv₀ (k' := k') (extra := extra) v) = p v := by
      have : cv₀ (k' := k') (extra := extra) v = incM m k' extra ⟨v.val, by omega⟩ := Fin.ext rfl
      rw [this]; simp only [incM, Fin.castLEEmb_apply]; rw [hp'_ext, hp₀_G]
    rcases hblock with ⟨w, hwu, hwv, hwin⟩ | ⟨a, b, habE₀, hab_ne, hndisj⟩
    · exact hE_good.2.1 (cu₀ (k' := k') (extra := extra) u) (cv₀ (k' := k') (extra := extra) v) huvE (incM m k' extra w)
        (fun h => hwu (Fin.ext (by have := congrArg Fin.val h; exact this))) (fun h => hwv (Fin.ext (by have := congrArg Fin.val h; exact this)))
        (by simp only [incM, Fin.castLEEmb_apply]; rw [hp'_ext, hpu, hpv]; exact hwin)
    · have habE : ({incM m k' extra a, incM m k' extra b} : Finset _) ∈ E := by
        simpa [Finset.image_insert, Finset.image_singleton, incM] using hE₀_sub {a, b} habE₀
      have hab_ne' : ({cu₀ (k' := k') (extra := extra) u, cv₀ (k' := k') (extra := extra) v} : Finset _) ≠ {incM m k' extra a, incM m k' extra b} := by
        intro heq; apply hab_ne
        have h1 : ({a, b} : Finset (Fin ((m + 2 * k' + extra + k')))).image (incM m k' extra) =
            ({⟨u.val, by omega⟩, ⟨v.val, by omega⟩} : Finset (Fin ((m + 2 * k' + extra + k')))).image (incM m k' extra) := by
          simpa [Finset.image_insert, Finset.image_singleton, incM, cu₀, cv₀] using heq.symm
        exact Finset.image_injective (incM m k' extra).injective h1
      have hdisj := hE_good.2.2 (cu₀ (k' := k') (extra := extra) u) (cv₀ (k' := k') (extra := extra) v) (incM m k' extra a) (incM m k' extra b) huvE habE hab_ne'
      simp only [incM, Fin.castLEEmb_apply] at hdisj; rw [hpu, hpv, hp'_ext a, hp'_ext b] at hdisj; exact hndisj hdisj
  have huv_notT₀ : ∀ t ∈ T₀, ¬ (cu₀ (k' := k') (extra := extra) u ∈ t ∧ cv₀ (k' := k') (extra := extra) v ∈ t) :=
    fun t ht ⟨hu_t, hv_t⟩ => huv_notE (hT₀_edges t ht (cu₀ (k' := k') (extra := extra) u) (cv₀ (k' := k') (extra := extra) v) hu_t hv_t hu₀_ne_v₀)
  have hTin_sub : cTin (extra := extra) u v ⊆ T₀ := by
    have lift_tri : ∀ a b c : Fin ((m + 2 * k' + extra + k')),
        ({a, b} : Finset _) ∈ E₀ → ({b, c} : Finset _) ∈ E₀ → ({c, a} : Finset _) ∈ E₀ →
        0 < cross (p₀ a) (p₀ b) (p₀ c) →
        (∀ w, w ∉ ({a, b, c} : Finset _) → p₀ w ∉ triClosed (p₀ a) (p₀ b) (p₀ c)) →
        ({incM m k' extra a, incM m k' extra b, incM m k' extra c} : Finset _) ∈ T₀ := by
      intro a b c hab hbc hca hpos hemp
      refine hT₀_empty (incM m k' extra a) (incM m k' extra b) (incM m k' extra c)
        ⟨by simpa [Finset.image_insert, Finset.image_singleton, incM] using hE₀_sub _ hab,
         by simpa [Finset.image_insert, Finset.image_singleton, incM] using hE₀_sub _ hbc,
         by simpa [Finset.image_insert, Finset.image_singleton, incM] using hE₀_sub _ hca,
         by simp only [incM, Fin.castLEEmb_apply]; rw [hp'_ext, hp'_ext, hp'_ext]; exact hpos, ?_⟩
      intro w hw hmem; simp only [incM, Fin.castLEEmb_apply] at hmem; rw [hp'_ext, hp'_ext, hp'_ext] at hmem
      by_cases hlt : w.val < (m + 2 * k' + extra + k')
      · let w' : Fin ((m + 2 * k' + extra + k')) := ⟨w.val, hlt⟩
        have hweq : w = incM m k' extra w' := Fin.ext rfl
        rw [hweq] at hmem; simp only [incM, Fin.castLEEmb_apply] at hmem; rw [hp'_ext] at hmem
        exact hemp w' (fun hm => hw (by rw [hweq]; simpa [Finset.mem_insert, Finset.mem_singleton] using hm)) hmem
      · have hopen := triClosed_subset_triOpen_of_verts (hp_triOpen a) (hp_triOpen b) (hp_triOpen c) hmem
        have hnot := not_mem_triOpen_verts hABC_pos
        have hwlt := w.isLt
        have : w = vA ((m + 2 * k' + extra + k')) ∨ w = vB ((m + 2 * k' + extra + k')) ∨ w = vC ((m + 2 * k' + extra + k')) := by
          have : w.val = (m + 2 * k' + extra + k') ∨ w.val = (m + 2 * k' + extra + k') + 1 ∨ w.val = (m + 2 * k' + extra + k') + 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases this with rfl | rfl | rfl
        · exact hnot.1 hopen
        · exact hnot.2.1 hopen
        · exact hnot.2.2 hopen
    intro t ht; rcases Finset.mem_union.mp ht with ht_top | ht_bot
    · rcases Finset.mem_union.mp ht_top with hA | hB
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; have hc := (hcorridor i).1
        exact lift_tri _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB; have hc := (hcorridor i).2.1
        exact lift_tri _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    · rcases Finset.mem_union.mp ht_bot with hC | hD
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; have hc := (hcorridor i).2.2.1
        exact lift_tri _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD; have hc := (hcorridor i).2.2.2
        exact lift_tri _ _ _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
  obtain ⟨houter_n_card, houter_n_not, hsphere_n, hsurvives⟩ :=
    hH3 hk' huv hTin_sub houter₀_not huv_notT₀ hsphere₀
  obtain ⟨Θ, hΘ_ext, hΘ_bot_edge, hΘ_frontier⟩ :=
    hH4 hk' huv hTin_sub huv_notT₀ hsphere₀
  let T_ext := T₀ \ cTin (extra := extra) u v
  let T_n := T_ext.image (Finset.image (cRemap (k' := k') (extra := extra) u)) ∪ cTtop_n (extra := extra) u v ∪ cTbot_n (extra := extra) u v
  let j_emb : Fin m ↪ Fin ((m + 2 * k' + extra + 5)) := Fin.castLEEmb (by omega)
  refine ⟨(m + 2 * k' + extra + 5), T_n, cOuter_n m k' extra, j_emb, houter_n_card, houter_n_not, hsphere_n, ?_⟩
  intro b hb
  have hb_lt : ∀ i : Fin 3, (b i).val < (m + 2 * k' + extra) + 3 := fun i => by
    have hmem : b i ∈ cOuter_n m k' extra := hb ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [cOuter_n, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> (rw [h]; dsimp; omega)
  have hub_mem : ∀ i : Fin 3, cUnmap (k' := k') (extra := extra) u (b i) = vA ((m + 2 * k' + extra + k')) ∨
      cUnmap (k' := k') (extra := extra) u (b i) = vB ((m + 2 * k' + extra + k')) ∨ cUnmap (k' := k') (extra := extra) u (b i) = vC ((m + 2 * k' + extra + k')) := fun i => by
    have hmem : b i ∈ cOuter_n m k' extra := hb ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [cOuter_n, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · left; apply Fin.ext; rw [h]; dsimp [cUnmap, vA]; rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
    · right; left; apply Fin.ext; rw [h]; dsimp [cUnmap, vB]; rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
    · right; right; apply Fin.ext; rw [h]; dsimp [cUnmap, vC]; rw [dif_neg (by omega), dif_pos (by omega)]; dsimp; omega
  have hub_inj : Function.Injective (fun i : Fin 3 => cUnmap (k' := k') (extra := extra) u (b i)) := fun i₁ i₂ h => by
    have := congrArg (cRemap (k' := k') (extra := extra) u) h
    rw [cRemap_cUnmap (k' := k') (extra := extra) u (b i₁) (hb_lt i₁), cRemap_cUnmap (k' := k') (extra := extra) u (b i₂) (hb_lt i₂)] at this
    exact b.injective this
  let P₀ : E2 := p' (cUnmap (k' := k') (extra := extra) u (b 0))
  let P₁ : E2 := p' (cUnmap (k' := k') (extra := extra) u (b 1))
  let P₂ : E2 := p' (cUnmap (k' := k') (extra := extra) u (b 2))
  obtain ⟨hD, htriC_eq, htriO_eq⟩ := tri_perm_props hABC_pos
    (by rcases hub_mem 0 with h | h | h
        · exact Or.inl (by dsimp only [P₀]; rw [h])
        · exact Or.inr (Or.inl (by dsimp only [P₀]; rw [h]))
        · exact Or.inr (Or.inr (by dsimp only [P₀]; rw [h])))
    (by rcases hub_mem 1 with h | h | h
        · exact Or.inl (by dsimp only [P₁]; rw [h])
        · exact Or.inr (Or.inl (by dsimp only [P₁]; rw [h]))
        · exact Or.inr (Or.inr (by dsimp only [P₁]; rw [h])))
    (by rcases hub_mem 2 with h | h | h
        · exact Or.inl (by dsimp only [P₂]; rw [h])
        · exact Or.inr (Or.inl (by dsimp only [P₂]; rw [h]))
        · exact Or.inr (Or.inr (by dsimp only [P₂]; rw [h])))
    (fun h => absurd (hub_inj (hp'_inj h)) (by decide))
    (fun h => absurd (hub_inj (hp'_inj h)) (by decide))
    (fun h => absurd (hub_inj (hp'_inj h)) (by decide))
  let F : E2 ≃ₜ E2 := triToStdHomeo P₀ P₁ P₂ hD
  letI : CompactSpace (GeomReal ((m + 2 * k' + extra + k') + 3) T₀) := isCompact_geomReal _ _
  let aff_sub : GeomReal ((m + 2 * k' + extra + k') + 3) T₀ → triClosed P₀ P₁ P₂ :=
    fun y => ⟨affineMap (T := T₀) p' y, by rw [htriC_eq, ← haff₀_range]; exact Set.mem_range_self y⟩
  have haff_bij : Function.Bijective aff_sub :=
    ⟨fun a b h => haff₀_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ => by
      rw [htriC_eq, ← haff₀_range] at hz; obtain ⟨y, rfl⟩ := hz; exact ⟨y, rfl⟩⟩
  have haff_cont : Continuous aff_sub :=
    (continuous_affineMap (T := T₀) p').subtype_mk (fun y => (aff_sub y).property)
  let e_aff : GeomReal ((m + 2 * k' + extra + k') + 3) T₀ ≃ₜ triClosed P₀ P₁ P₂ :=
    haff_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective aff_sub haff_bij)
  let e_F : triClosed P₀ P₁ P₂ ≃ₜ stdTriangle := F.subtype (fun z => by
    have hImage : F '' triClosed P₀ P₁ P₂ = stdTriangle :=
      triToStdHomeo_image_triClosed P₀ P₁ P₂ hD
    rw [← hImage]
    constructor
    · intro hz
      exact ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, heq⟩
      exact F.injective heq ▸ hw)
  let old : GeomReal ((m + 2 * k' + extra + 5)) T_n ≃ₜ stdTriangle := (Θ.trans e_aff).trans e_F
  have hold_val : ∀ x : GeomReal ((m + 2 * k' + extra + 5)) T_n, (old x).val = F (affineMap (T := T₀) p' (Θ x)) := fun _ => rfl
  have hex_tri_ext : ∀ x : GraphReal m G, ∃ t ∈ T_ext.image (Finset.image (cRemap (k' := k') (extra := extra) u)),
      ∀ z : Fin ((m + 2 * k' + extra + 5)), (if h : z.val < m then x.1 ⟨z.val, h⟩ else 0) ≠ 0 → z ∈ t := by
    intro x; obtain ⟨a₀, b₀, hab, hsupp⟩ := x.2.2.2
    have htri₀ : ∃ t₀ ∈ T_ext, incM m k' extra ⟨a₀.val, by omega⟩ ∈ t₀ ∧
        incM m k' extra ⟨b₀.val, by omega⟩ ∈ t₀ := by
      apply hsurvives a₀ b₀
      rcases hab with h | hadj
      · exact Or.inl h
      · exact Or.inr (hE₀_tri ⟨a₀.val, by omega⟩ ⟨b₀.val, by omega⟩ (hE₀_G a₀ b₀ hadj))
    obtain ⟨t₀, ht₀, ha₀_in, hb₀_in⟩ := htri₀
    refine ⟨t₀.image (cRemap (k' := k') (extra := extra) u), Finset.mem_image_of_mem _ ht₀, fun z hz => ?_⟩
    by_cases hlt : z.val < m
    · rw [dif_pos hlt] at hz
      have hre : ∀ y : Fin m, cRemap (k' := k') (extra := extra) u (incM m k' extra ⟨y.val, by omega⟩) = ⟨y.val, by omega⟩ := fun y => by
        apply Fin.ext; dsimp only [cRemap]; rw [dif_pos (by dsimp [incM]; have := y.isLt; omega)]; rfl
      rcases hsupp ⟨z.val, hlt⟩ hz with h | h
      · exact (show z = cRemap (k' := k') (extra := extra) u (incM m k' extra ⟨a₀.val, by omega⟩) by rw [hre]; exact Fin.ext (by have := congrArg Fin.val h; exact this)) ▸ Finset.mem_image_of_mem _ ha₀_in
      · exact (show z = cRemap (k' := k') (extra := extra) u (incM m k' extra ⟨b₀.val, by omega⟩) by rw [hre]; exact Fin.ext (by have := congrArg Fin.val h; exact this)) ▸ Finset.mem_image_of_mem _ hb₀_in
    · rw [dif_neg hlt] at hz; exact absurd rfl hz
  let g_map (x : GraphReal m G) : GeomReal ((m + 2 * k' + extra + 5)) T_n :=
    ⟨fun z => if h : z.val < m then x.1 ⟨z.val, h⟩ else 0,
     fun z => by
       dsimp only
       split_ifs
       · exact x.2.1 _
       · exact le_rfl,
     by
      have hsub : ∑ z ∈ Finset.univ.image j_emb, (if h : z.val < m then x.1 ⟨z.val, h⟩ else 0) =
          ∑ z : Fin ((m + 2 * k' + extra + 5)), (if h : z.val < m then x.1 ⟨z.val, h⟩ else 0) :=
        Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
          by_cases hlt : z.val < m
          · exfalso; exact hz (Finset.mem_image.mpr ⟨⟨z.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          · rw [dif_neg hlt]
      rw [← hsub, Finset.sum_image (fun a _ b _ h => j_emb.injective h)]
      calc ∑ y : Fin m, (if h : (j_emb y).val < m then x.1 ⟨(j_emb y).val, h⟩ else 0)
          = ∑ y : Fin m, x.1 y := Finset.sum_congr rfl fun y _ => by
              have hj : (j_emb y).val = y.val := rfl
              rw [dif_pos (hj ▸ y.isLt)]
              exact congrArg x.1 (Fin.ext hj)
        _ = 1 := x.2.2.1,
     let ⟨t, ht, hsupp⟩ := hex_tri_ext x
     ⟨t, Finset.mem_union_left _ (Finset.mem_union_left _ ht), hsupp⟩⟩
  have hu_ne_vn : cu_n (k' := k') (extra := extra) u ≠ cv_n (k' := k') (extra := extra) v := fun h => huv (Fin.ext (by have := congrArg Fin.val h; exact this))
  let a_map (t : Set.Icc (0 : ℝ) 1) : GeomReal ((m + 2 * k' + extra + 5)) T_n :=
    ⟨fun z => if z = cu_n (k' := k') (extra := extra) u then 1 - t.1 else if z = cv_n (k' := k') (extra := extra) v then t.1 else 0,
     fun z => by dsimp only; split_ifs <;> linarith [t.2.1, t.2.2],
     by
      have hsub : ∑ z ∈ ({cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _),
          (if z = cu_n (k' := k') (extra := extra) u then 1 - t.1 else if z = cv_n (k' := k') (extra := extra) v then t.1 else 0) =
          ∑ z : Fin ((m + 2 * k' + extra + 5)), (if z = cu_n (k' := k') (extra := extra) u then 1 - t.1 else if z = cv_n (k' := k') (extra := extra) v then t.1 else 0) :=
        Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; rw [if_neg hz.1, if_neg hz.2]
      rw [← hsub, Finset.sum_insert (by simp [hu_ne_vn]), Finset.sum_singleton, if_pos rfl, if_neg hu_ne_vn.symm, if_pos rfl]; ring,
     ⟨{cTopC m k' extra, cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v},
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
      fun z hz => by
        by_cases h1 : z = cu_n (k' := k') (extra := extra) u; exact h1 ▸ by simp
        by_cases h2 : z = cv_n (k' := k') (extra := extra) v; exact h2 ▸ by simp
        dsimp only at hz; rw [if_neg h1, if_neg h2] at hz; exact absurd rfl hz⟩⟩
  refine ⟨F, old, g_map, a_map, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [hold_val]; congr 1; unfold affineMap affineGraphMap
    have hΘg := hΘ_ext (g_map x) (hex_tri_ext x)
    have hsub : ∑ w ∈ Finset.univ.image (fun y : Fin m => incM m k' extra ⟨y.val, by omega⟩),
        (Θ (g_map x)).1 w • p' w = ∑ w : Fin ((m + 2 * k' + extra + k') + 3), (Θ (g_map x)).1 w • p' w :=
      Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
        rw [hΘg w]; dsimp only [g_map]; split_ifs with hgood hlt
        · exfalso; have hwm : w.val < m := by
            dsimp only [cRemap] at hlt; rcases hgood with h1 | h2
            · rw [dif_pos h1] at hlt; exact hlt
            · rw [dif_neg (by omega), dif_pos h2] at hlt; dsimp at hlt; omega
          exact hw (Finset.mem_image.mpr ⟨⟨w.val, hwm⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        · exact zero_smul _ _
        · exact zero_smul _ _
    rw [← hsub, Finset.sum_image (fun y₁ _ y₂ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hΘg]
    have hltK : (incM m k' extra ⟨y.val, by omega⟩).val < (m + 2 * k' + extra) := by dsimp [incM]; have := y.isLt; omega
    rw [if_pos (Or.inl hltK)]
    have hrem : (cRemap (k' := k') (extra := extra) u (incM m k' extra ⟨y.val, by omega⟩)).val = y.val := by dsimp only [cRemap]; rw [dif_pos hltK]; rfl
    have hrem_lt : (cRemap (k' := k') (extra := extra) u (incM m k' extra ⟨y.val, by omega⟩)).val < m := by rw [hrem]; exact y.isLt
    dsimp only [g_map]
    rw [dif_pos hrem_lt]
    have hfin : (⟨(cRemap (k' := k') (extra := extra) u (incM m k' extra ⟨y.val, by omega⟩)).val, hrem_lt⟩ : Fin m) = y := Fin.ext hrem
    rw [hfin]
    simp only [incM, Fin.castLEEmb_apply]
    rw [hp'_ext, hp₀_G]
  · intro t; rw [hold_val, ← hq'_eq t]; congr 1
    have hΘa := hΘ_bot_edge t (a_map t) (by dsimp [a_map]; rw [if_pos rfl])
      (by dsimp [a_map]; rw [if_neg hu_ne_vn.symm, if_pos rfl])
      (fun z h1 h2 => by dsimp [a_map]; rw [if_neg h1, if_neg h2])
    let s_r : ℝ := t.1 * ((k' + 1 : ℕ) : ℝ)
    let j_r : ℕ := min k' ⌊s_r⌋₊
    let r_r : ℝ := s_r - (j_r : ℝ)
    have hj_lt : j_r ≤ k' := min_le_left _ _
    let qa := cQ₀ (k' := k') (extra := extra) u v ⟨j_r, by omega⟩
    let qb := cQ₀ (k' := k') (extra := extra) u v ⟨j_r + 1, by omega⟩
    have hqab : qa ≠ qb := fun h => by have := congrArg Fin.val (cQ₀_inj huv h); dsimp at this; omega
    unfold affineMap polyline
    have hsub : ∑ w ∈ ({qa, qb} : Finset _), (Θ (a_map t)).1 w • p' w =
        ∑ w : Fin ((m + 2 * k' + extra + k') + 3), (Θ (a_map t)).1 w • p' w :=
      Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [hΘa w, if_neg hw.1, if_neg hw.2, zero_smul]
    rw [← hsub, Finset.sum_insert (by simp [hqab]), Finset.sum_singleton,
      hΘa qa, if_pos rfl, hΘa qb, if_neg hqab.symm, if_pos rfl]
    dsimp only [qa, qb, cQ₀, incM]; simp only [Fin.castLEEmb_apply]; rw [hp'_ext, hp'_ext, hp₀_Q, hp₀_Q]
  · intro w x; unfold affineMap affineGraphMap
    have hsub : ∑ z ∈ Finset.univ.image j_emb, (g_map x).1 z • w z = ∑ z : Fin ((m + 2 * k' + extra + 5)), (g_map x).1 z • w z :=
      Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
        dsimp only [g_map]; by_cases hlt : z.val < m
        · exfalso; exact hz (Finset.mem_image.mpr ⟨⟨z.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        · rw [dif_neg hlt, zero_smul]
    rw [← hsub, Finset.sum_image (fun a _ b _ h => j_emb.injective h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hj : (j_emb y).val = y.val := rfl
    dsimp only [g_map]
    rw [dif_pos (hj ▸ y.isLt)]
    exact congrArg (fun a : Fin m => x.1 a • w (j_emb y)) (Fin.ext hj)
  · intro w t; unfold affineMap
    have hsub : ∑ z ∈ ({cu_n (k' := k') (extra := extra) u, cv_n (k' := k') (extra := extra) v} : Finset _), (a_map t).1 z • w z = ∑ z : Fin ((m + 2 * k' + extra + 5)), (a_map t).1 z • w z :=
      Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; dsimp only [a_map]; rw [if_neg hz.1, if_neg hz.2, zero_smul]
    rw [← hsub, Finset.sum_insert (by simp [hu_ne_vn]), Finset.sum_singleton]
    dsimp only [a_map]; rw [if_pos rfl, if_neg hu_ne_vn.symm, if_pos rfl]
    rw [show j_emb u = cu_n (k' := k') (extra := extra) u from Fin.ext rfl, show j_emb v = cv_n (k' := k') (extra := extra) v from Fin.ext rfl]
  · intro x hx_fr; rw [hold_val] at hx_fr ⊢
    let y := Θ x
    have hnot_open : affineMap (T := T₀) p' y ∉ triOpen (p' (vA ((m + 2 * k' + extra + k')))) (p' (vB ((m + 2 * k' + extra + k')))) (p' (vC ((m + 2 * k' + extra + k')))) := fun hm => by
      rw [← htriO_eq] at hm
      have hm' : F (affineMap (T := T₀) p' (Θ x)) ∈ triToStdHomeo P₀ P₁ P₂ hD '' triOpen P₀ P₁ P₂ := ⟨affineMap (T := T₀) p' y, hm, rfl⟩
      rw [triToStdHomeo_image_triOpen P₀ P₁ P₂ hD] at hm'
      exact frontier_stdTriangle_not_open hx_fr hm'
    have hy_outer : ∀ w : Fin ((m + 2 * k' + extra + k') + 3), w.val < (m + 2 * k' + extra + k') → y.1 w = 0 := fun w hw_lt => by
      by_contra hne
      have hq_cl : ∀ v' : Fin ((m + 2 * k' + extra + k') + 3), p' v' ∈ triClosed (p' (vA ((m + 2 * k' + extra + k')))) (p' (vB ((m + 2 * k' + extra + k')))) (p' (vC ((m + 2 * k' + extra + k')))) := fun v' => by
        by_cases hv : v'.val < (m + 2 * k' + extra + k')
        · rw [show v' = Fin.castLE (Nat.le_add_right _ 3) ⟨v'.val, hv⟩ from Fin.ext rfl, hp'_ext]
          obtain ⟨α, β, γ, hα, hβ, hγ, hs, heq⟩ := hp_triOpen ⟨v'.val, hv⟩
          exact ⟨α, β, γ, hα.le, hβ.le, hγ.le, hs, heq⟩
        · have hv_lt := v'.isLt
          have : v' = vA ((m + 2 * k' + extra + k')) ∨ v' = vB ((m + 2 * k' + extra + k')) ∨ v' = vC ((m + 2 * k' + extra + k')) := by
            have : v'.val = (m + 2 * k' + extra + k') ∨ v'.val = (m + 2 * k' + extra + k') + 1 ∨ v'.val = (m + 2 * k' + extra + k') + 2 := by omega
            rcases this with h | h | h; exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))
          rcases this with rfl | rfl | rfl
          · exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
      exact hnot_open (affine_mem_triOpen_of_pos_weight hABC_pos y.2.1 y.2.2.1 hq_cl
        (lt_of_le_of_ne (y.2.1 w) (Ne.symm hne))
        (by rw [show w = Fin.castLE (Nat.le_add_right _ 3) ⟨w.val, hw_lt⟩ from Fin.ext rfl, hp'_ext]; exact hp_triOpen _))
    have hx_fr_eq := hΘ_frontier x hy_outer
    have hx_zero_out : ∀ z ∉ cOuter_n m k' extra, x.1 z = 0 := fun z hz => by
      rw [hx_fr_eq z]; split_ifs with hlt
      · have hltK : z.val < (m + 2 * k' + extra) := by
          by_contra hge; have : z.val = (m + 2 * k' + extra) ∨ z.val = (m + 2 * k' + extra) + 1 ∨ z.val = (m + 2 * k' + extra) + 2 := by omega
          rcases this with h | h | h
          · exact hz (by rw [show z = ⟨(m + 2 * k' + extra), by omega⟩ from Fin.ext h]; simp [cOuter_n])
          · exact hz (by rw [show z = ⟨(m + 2 * k' + extra) + 1, by omega⟩ from Fin.ext h]; simp [cOuter_n])
          · exact hz (by rw [show z = ⟨(m + 2 * k' + extra) + 2, by omega⟩ from Fin.ext h]; simp [cOuter_n])
        exact hy_outer (cUnmap (k' := k') (extra := extra) u z) (by dsimp only [cUnmap]; rw [dif_pos hltK]; dsimp; omega)
      · rfl
    refine ⟨hx_zero_out, ?_⟩
    have hy_b : ∀ i : Fin 3, y.1 (cUnmap (k' := k') (extra := extra) u (b i)) = x.1 (b i) := fun i => by
      rw [hx_fr_eq (b i), if_pos (hb_lt i)]
    have hsum_b : ∑ i : Fin 3, x.1 (b i) = 1 := by
      have hsub : ∑ z ∈ Finset.univ.image b, x.1 z = ∑ z : Fin ((m + 2 * k' + extra + 5)), x.1 z :=
        Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hx_zero_out z (hb ▸ hz)
      rw [← Finset.sum_image (fun i₁ _ i₂ _ h => b.injective h), hsub, x.2.2.1]
    have haff_eq : affineMap (T := T₀) p' y = x.1 (b 0) • P₀ + x.1 (b 1) • P₁ + x.1 (b 2) • P₂ := by
      unfold affineMap
      have hsub : ∑ w ∈ Finset.univ.image (fun i : Fin 3 => cUnmap (k' := k') (extra := extra) u (b i)), y.1 w • p' w =
          ∑ w : Fin ((m + 2 * k' + extra + k') + 3), y.1 w • p' w :=
        Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
          by_cases hwM : w.val < (m + 2 * k' + extra + k')
          · rw [hy_outer w hwM, zero_smul]
          · exfalso; have hrem_mem : cRemap (k' := k') (extra := extra) u w ∈ cOuter_n m k' extra := by
              rw [← cOuter_remap u]; refine Finset.mem_image_of_mem _ ?_
              have hwlt := w.isLt; have : w.val = (m + 2 * k' + extra + k') ∨ w.val = (m + 2 * k' + extra + k') + 1 ∨ w.val = (m + 2 * k' + extra + k') + 2 := by omega
              rcases this with h | h | h
              · rw [show w = vA ((m + 2 * k' + extra + k')) from Fin.ext h]; simp [outerTri]
              · rw [show w = vB ((m + 2 * k' + extra + k')) from Fin.ext h]; simp [outerTri]
              · rw [show w = vC ((m + 2 * k' + extra + k')) from Fin.ext h]; simp [outerTri]
            rw [← hb] at hrem_mem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hrem_mem
            exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hi, cUnmap_cRemap (k' := k') (extra := extra) u w (Or.inr (by omega))]⟩)
      rw [← hsub, Finset.sum_image (fun i₁ _ i₂ _ h => hub_inj h), Fin.sum_univ_three, hy_b 0, hy_b 1, hy_b 2]
    rw [haff_eq]; exact triToStdHomeo_affine_corners P₀ P₁ P₂ hD (fun i => x.1 (b i)) hsum_b

end

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
