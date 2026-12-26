import OMAStatements.S_mo_385453
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open OMA.S_mo_385453
open scoped BigOperators

namespace OMA.P_mo_385453

/-! ### Part 1: Basic graph facts, Maximum Principle, Existence/Uniqueness, Kac's identity -/

private lemma degree_pos_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have hne : ∃ w : V, w ≠ v := by
    by_contra h
    push Not at h
    have : Subsingleton V := ⟨fun a b => (h a).trans (h b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr ‹_›
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset G v _).mpr hadj⟩

private lemma max_principle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (f : V × V → ℝ) (hdiag : ∀ u : V, f (u, u) ≤ 0)
    (hgen : ∀ u v : V, u ≠ v → 0 ≤ walkGenerator G f (u, v)) :
    ∀ u v : V, f (u, v) ≤ 0 := by
  have hne_V : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne_prod : (Finset.univ : Finset (V × V)).Nonempty :=
    Finset.univ_nonempty
  obtain ⟨⟨u₀, v₀⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne_prod
  set M := f (u₀, v₀)
  suffices hM : M ≤ 0 by
    intro u v
    exact (hmax (u, v) (Finset.mem_univ _)).trans hM
  by_contra hMpos
  push Not at hMpos
  have hstep : ∀ u v : V, f (u, v) = M → ∀ w : V, G.Adj u w → f (w, v) = M := by
    intro u v huv w hadj
    have hne : u ≠ v := by
      rintro rfl
      linarith [hdiag u]
    have hge := hgen u v hne
    have hdu : (0 : ℝ) < (G.degree u : ℝ) :=
      Nat.cast_pos.mpr (degree_pos_of_connected G hconn hcard u)
    have hdv : (0 : ℝ) < (G.degree v : ℝ) :=
      Nat.cast_pos.mpr (degree_pos_of_connected G hconn hcard v)
    have hle_u : ∀ z ∈ G.neighborFinset u, f (z, v) - f (u, v) ≤ 0 := by
      intro z _
      have := hmax (z, v) (Finset.mem_univ _)
      linarith
    have hle_v : ∀ z ∈ G.neighborFinset v, f (u, z) - f (u, v) ≤ 0 := by
      intro z _
      have := hmax (u, z) (Finset.mem_univ _)
      linarith
    have hsum_u : ∑ z ∈ G.neighborFinset u, (f (z, v) - f (u, v)) ≤ 0 :=
      Finset.sum_nonpos hle_u
    have hsum_v : ∑ z ∈ G.neighborFinset v, (f (u, z) - f (u, v)) ≤ 0 :=
      Finset.sum_nonpos hle_v
    have hterm_u : (1 / (G.degree u : ℝ)) * ∑ z ∈ G.neighborFinset u, (f (z, v) - f (u, v)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_u
    have hterm_v : (1 / (G.degree v : ℝ)) * ∑ z ∈ G.neighborFinset v, (f (u, z) - f (u, v)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_v
    unfold walkGenerator at hge
    dsimp only at hge
    have hterm_u_eq : (1 / (G.degree u : ℝ)) * ∑ z ∈ G.neighborFinset u, (f (z, v) - f (u, v)) = 0 := by
      linarith
    have hsum_u_eq : ∑ z ∈ G.neighborFinset u, (f (z, v) - f (u, v)) = 0 := by
      rcases mul_eq_zero.mp hterm_u_eq with h1 | h2
      · exfalso; exact ne_of_gt (one_div_pos.mpr hdu) h1
      · exact h2
    have hw_mem : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u w).mpr hadj
    have hzero : f (w, v) - f (u, v) = 0 := by
      by_contra hne0
      have hlt : f (w, v) - f (u, v) < 0 := lt_of_le_of_ne (hle_u w hw_mem) hne0
      have hsum_lt : ∑ z ∈ G.neighborFinset u, (f (z, v) - f (u, v)) < 0 := by
        have hlt_sum := Finset.sum_lt_sum (f := fun z => f (z, v) - f (u, v)) (g := fun _ => (0 : ℝ))
          hle_u ⟨w, hw_mem, hlt⟩
        simpa using hlt_sum
      linarith
    linarith
  obtain ⟨p⟩ := hconn u₀ v₀
  have hwalk : ∀ {a b : V} (q : G.Walk a b), f (a, v₀) = M → f (b, v₀) = M := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hstep _ v₀ ha _ hadj)
  have hv₀ : f (v₀, v₀) = M := hwalk p rfl
  linarith [hdiag v₀]

private lemma walkGenerator_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V × V → ℝ) (p : V × V) :
    walkGenerator G (fun q => f q - g q) p = walkGenerator G f p - walkGenerator G g p := by
  unfold walkGenerator
  have h1 : ∑ w ∈ G.neighborFinset p.1, ((f (w, p.2) - g (w, p.2)) - (f p - g p)) =
      (∑ w ∈ G.neighborFinset p.1, (f (w, p.2) - f p)) -
      (∑ w ∈ G.neighborFinset p.1, (g (w, p.2) - g p)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  have h2 : ∑ w ∈ G.neighborFinset p.2, ((f (p.1, w) - g (p.1, w)) - (f p - g p)) =
      (∑ w ∈ G.neighborFinset p.2, (f (p.1, w) - f p)) -
      (∑ w ∈ G.neighborFinset p.2, (g (p.1, w) - g p)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, h2]
  ring

private lemma walkGenerator_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V × V → ℝ) (p : V × V) :
    walkGenerator G (fun q => f q + g q) p = walkGenerator G f p + walkGenerator G g p := by
  unfold walkGenerator
  have h1 : ∑ w ∈ G.neighborFinset p.1, ((f (w, p.2) + g (w, p.2)) - (f p + g p)) =
      (∑ w ∈ G.neighborFinset p.1, (f (w, p.2) - f p)) +
      (∑ w ∈ G.neighborFinset p.1, (g (w, p.2) - g p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  have h2 : ∑ w ∈ G.neighborFinset p.2, ((f (p.1, w) + g (p.1, w)) - (f p + g p)) =
      (∑ w ∈ G.neighborFinset p.2, (f (p.1, w) - f p)) +
      (∑ w ∈ G.neighborFinset p.2, (g (p.1, w) - g p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, h2]
  ring

private lemma walkGenerator_smul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (f : V × V → ℝ) (p : V × V) :
    walkGenerator G (fun q => c * f q) p = c * walkGenerator G f p := by
  unfold walkGenerator
  have h1 : ∑ w ∈ G.neighborFinset p.1, (c * f (w, p.2) - c * f p) =
      c * ∑ w ∈ G.neighborFinset p.1, (f (w, p.2) - f p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  have h2 : ∑ w ∈ G.neighborFinset p.2, (c * f (p.1, w) - c * f p) =
      c * ∑ w ∈ G.neighborFinset p.2, (f (p.1, w) - f p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, h2]
  ring

private lemma walkGenerator_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V × V → ℝ) (p : V × V) :
    walkGenerator G (fun q => -f q) p = -walkGenerator G f p := by
  simpa using walkGenerator_smul G (-1) f p

private lemma meetingTime_unique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h₁ h₂ : V × V → ℝ} (hh₁ : IsMeetingTime G h₁) (hh₂ : IsMeetingTime G h₂) :
    h₁ = h₂ := by
  have hle₁ : ∀ u v, h₁ (u, v) - h₂ (u, v) ≤ 0 :=
    max_principle G hconn hcard (fun p => h₁ p - h₂ p)
      (fun u => by rw [hh₁.1 u, hh₂.1 u]; linarith)
      (fun u v huv => by rw [walkGenerator_sub, hh₁.2 u v huv, hh₂.2 u v huv]; linarith)
  have hle₂ : ∀ u v, h₂ (u, v) - h₁ (u, v) ≤ 0 :=
    max_principle G hconn hcard (fun p => h₂ p - h₁ p)
      (fun u => by rw [hh₁.1 u, hh₂.1 u]; linarith)
      (fun u v huv => by rw [walkGenerator_sub, hh₁.2 u v huv, hh₂.2 u v huv]; linarith)
  funext ⟨u, v⟩
  linarith [hle₁ u v, hle₂ u v]

private lemma existsUnique_meetingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃! h : V × V → ℝ, IsMeetingTime G h := by
  let L : (V × V → ℝ) →ₗ[ℝ] (V × V → ℝ) :=
    { toFun := fun f p => if p.1 = p.2 then f p else walkGenerator G f p
      map_add' := fun f g => by
        funext p
        by_cases hp : p.1 = p.2
        · simp [hp]
        · simp only [Pi.add_apply, hp, ↓reduceIte]; exact walkGenerator_add G f g p
      map_smul' := fun c f => by
        funext p
        by_cases hp : p.1 = p.2
        · simp [hp]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hp, ↓reduceIte]; exact walkGenerator_smul G c f p }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hdiag : ∀ u, f (u, u) = 0 := fun u => by
      have := congr_fun hf (u, u)
      simpa [L] using this
    have hgen : ∀ u v, u ≠ v → walkGenerator G f (u, v) = 0 := fun u v huv => by
      have := congr_fun hf (u, v)
      simpa [L, huv] using this
    have hle₁ := max_principle G hconn hcard f
      (fun u => le_of_eq (hdiag u))
      (fun u v huv => le_of_eq (hgen u v huv).symm)
    have hle₂ := max_principle G hconn hcard (fun p => -f p)
      (fun u => by rw [hdiag u]; linarith)
      (fun u v huv => by rw [walkGenerator_neg, hgen u v huv]; linarith)
    funext ⟨u, v⟩
    change f (u, v) = 0
    linarith [hle₁ u v, hle₂ u v]
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨h, hh⟩ := hsurj (fun p => if p.1 = p.2 then 0 else -1)
  refine ⟨h, ⟨?_, ?_⟩, fun h' hh' => meetingTime_unique G hconn hcard hh' ⟨?_, ?_⟩⟩
  · intro u
    have := congr_fun hh (u, u)
    simpa [L] using this
  · intro u v huv
    have := congr_fun hh (u, v)
    simpa [L, huv] using this
  · intro u
    have := congr_fun hh (u, u)
    simpa [L] using this
  · intro u v huv
    have := congr_fun hh (u, v)
    simpa [L, huv] using this

private lemma meetingTime_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) (u v : V) :
    0 ≤ h (u, v) := by
  have hle := max_principle G hconn hcard (fun p => -h p)
    (fun w => by rw [hh.1 w]; linarith)
    (fun a b hab => by rw [walkGenerator_neg, hh.2 a b hab]; linarith)
  linarith [hle u v]

private lemma meetingTime_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) (u v : V) :
    h (u, v) = h (v, u) := by
  let h' : V × V → ℝ := fun p => h (p.2, p.1)
  have hh' : IsMeetingTime G h' := by
    refine ⟨fun w => hh.1 w, fun a b hab => ?_⟩
    have h2 := hh.2 b a hab.symm
    unfold walkGenerator at h2 ⊢
    dsimp only [h'] at h2 ⊢
    linarith
  exact congr_fun (meetingTime_unique G hconn hcard hh hh') (u, v)

private lemma meetingTime_ge_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) {u v : V} (huv : u ≠ v) :
    (1 / 2 : ℝ) ≤ h (u, v) := by
  let g : V × V → ℝ := fun p => if p.1 = p.2 then 0 else (1 / 2 : ℝ)
  have hgen_g : ∀ a b : V, a ≠ b → -1 ≤ walkGenerator G g (a, b) := by
    intro a b hab
    have hda : (1 : ℝ) ≤ (G.degree a : ℝ) := by
      exact_mod_cast degree_pos_of_connected G hconn hcard a
    have hdb : (1 : ℝ) ≤ (G.degree b : ℝ) := by
      exact_mod_cast degree_pos_of_connected G hconn hcard b
    have hs1 : -(1 / 2 : ℝ) ≤ ∑ w ∈ G.neighborFinset a, (g (w, b) - g (a, b)) := by
      have hterm : ∀ w ∈ G.neighborFinset a,
          g (w, b) - g (a, b) = if w = b then -(1 / 2 : ℝ) else 0 := by
        intro w _
        by_cases hwb : w = b <;> simp [g, hab, hwb]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> linarith
    have hs2 : -(1 / 2 : ℝ) ≤ ∑ w ∈ G.neighborFinset b, (g (a, w) - g (a, b)) := by
      have hterm : ∀ w ∈ G.neighborFinset b,
          g (a, w) - g (a, b) = if w = a then -(1 / 2 : ℝ) else 0 := by
        intro w _
        by_cases hwa : w = a
        · subst hwa; simp [g, hab]
        · have haw : a ≠ w := Ne.symm hwa
          simp [g, hab, hwa, haw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> linarith
    have ht1 : -(1 / 2 : ℝ) ≤ (1 / (G.degree a : ℝ)) * ∑ w ∈ G.neighborFinset a, (g (w, b) - g (a, b)) := by
      have h1 : (1 / (G.degree a : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hda
      have h2 : (1 / (G.degree a : ℝ)) * (-(1 / 2 : ℝ)) ≤
          (1 / (G.degree a : ℝ)) * ∑ w ∈ G.neighborFinset a, (g (w, b) - g (a, b)) :=
        mul_le_mul_of_nonneg_left hs1 (by positivity)
      linarith
    have ht2 : -(1 / 2 : ℝ) ≤ (1 / (G.degree b : ℝ)) * ∑ w ∈ G.neighborFinset b, (g (a, w) - g (a, b)) := by
      have h1 : (1 / (G.degree b : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hdb
      have h2 : (1 / (G.degree b : ℝ)) * (-(1 / 2 : ℝ)) ≤
          (1 / (G.degree b : ℝ)) * ∑ w ∈ G.neighborFinset b, (g (a, w) - g (a, b)) :=
        mul_le_mul_of_nonneg_left hs2 (by positivity)
      linarith
    unfold walkGenerator
    dsimp only
    linarith
  have hle := max_principle G hconn hcard (fun p => g p - h p)
    (fun w => by simp [g, hh.1 w])
    (fun a b hab => by
      rw [walkGenerator_sub, hh.2 a b hab]
      linarith [hgen_g a b hab])
  have := hle u v
  simpa [g, huv] using this

private lemma returnTime_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) (x : V) :
    1 ≤ returnTime G h x := by
  unfold returnTime
  have hdx : (0 : ℝ) < (G.degree x : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_connected G hconn hcard x)
  have hsum : (G.degree x : ℝ) * (1 / 2 : ℝ) ≤ ∑ y ∈ G.neighborFinset x, h (x, y) := by
    calc (G.degree x : ℝ) * (1 / 2 : ℝ)
        = ∑ _y ∈ G.neighborFinset x, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ ∑ y ∈ G.neighborFinset x, h (x, y) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hadj : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
            exact meetingTime_ge_half G hconn hcard hh hadj.ne
  have hdiv : (1 / 2 : ℝ) ≤ (1 / (G.degree x : ℝ)) * ∑ y ∈ G.neighborFinset x, h (x, y) := by
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (G.degree x : ℝ))
    field_simp at this ⊢
    linarith
  linarith

private lemma sum_adj_sub_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → ℝ) :
    ∑ u : V, ∑ w ∈ G.neighborFinset u, (φ w - φ u) = 0 := by
  have h1 : ∑ u : V, ∑ w ∈ G.neighborFinset u, φ w =
      ∑ u : V, ∑ w ∈ G.neighborFinset u, φ u := by
    calc ∑ u : V, ∑ w ∈ G.neighborFinset u, φ w
        = ∑ u : V, ∑ w : V, if G.Adj u w then φ w else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext w; simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ w : V, ∑ u : V, if G.Adj u w then φ w else 0 := Finset.sum_comm
      _ = ∑ w : V, ∑ u : V, if G.Adj w u then φ w else 0 := by
            refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
            simp [SimpleGraph.adj_comm]
      _ = ∑ w : V, ∑ u ∈ G.neighborFinset w, φ w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext u; simp [SimpleGraph.mem_neighborFinset]
  have h2 : ∑ u : V, ∑ w ∈ G.neighborFinset u, (φ w - φ u) =
      (∑ u : V, ∑ w ∈ G.neighborFinset u, φ w) -
      (∑ u : V, ∑ w ∈ G.neighborFinset u, φ u) := by
    simp only [Finset.sum_sub_distrib]
  rw [h2, h1, sub_self]

private lemma kac_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h) :
    ∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x =
      (1 / 2 : ℝ) * (∑ v : V, (G.degree v : ℝ)) ^ 2 := by
  have htot : ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * walkGenerator G h (u, v) = 0 := by
    have hsplit : ∀ u v : V,
        (G.degree u : ℝ) * (G.degree v : ℝ) * walkGenerator G h (u, v) =
          (G.degree v : ℝ) * (∑ w ∈ G.neighborFinset u, (h (w, v) - h (u, v))) +
          (G.degree u : ℝ) * (∑ w ∈ G.neighborFinset v, (h (u, w) - h (u, v))) := by
      intro u v
      have hdu : (G.degree u : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (degree_pos_of_connected G hconn hcard u))
      have hdv : (G.degree v : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (degree_pos_of_connected G hconn hcard v))
      unfold walkGenerator
      dsimp only
      field_simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : ∑ u : V, ∑ v : V, (G.degree v : ℝ) * ∑ w ∈ G.neighborFinset u, (h (w, v) - h (u, v)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [← Finset.mul_sum, sum_adj_sub_eq_zero G (fun u => h (u, v)), mul_zero]
    have hs2 : ∑ u : V, ∑ v : V, (G.degree u : ℝ) * ∑ w ∈ G.neighborFinset v, (h (u, w) - h (u, v)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [← Finset.mul_sum, sum_adj_sub_eq_zero G (fun v => h (u, v)), mul_zero]
    rw [hs1, hs2, add_zero]
  have hdiag : ∀ x : V, walkGenerator G h (x, x) = 2 * returnTime G h x - 1 := by
    intro x
    unfold walkGenerator returnTime
    dsimp only
    have hsym : ∑ w ∈ G.neighborFinset x, (h (w, x) - h (x, x)) =
        ∑ w ∈ G.neighborFinset x, h (x, w) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hh.1 x, sub_zero, meetingTime_symm G hconn hcard hh w x]
    have hsym2 : ∑ w ∈ G.neighborFinset x, (h (x, w) - h (x, x)) =
        ∑ w ∈ G.neighborFinset x, h (x, w) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hh.1 x, sub_zero]
    rw [hsym, hsym2]
    ring
  have hrew : ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * walkGenerator G h (u, v) =
      2 * (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x) -
      (∑ v : V, (G.degree v : ℝ)) ^ 2 := by
    have hterm : ∀ u v : V,
        (G.degree u : ℝ) * (G.degree v : ℝ) * walkGenerator G h (u, v) =
          (if u = v then 2 * (G.degree u : ℝ) ^ 2 * returnTime G h u else 0) -
          (G.degree u : ℝ) * (G.degree v : ℝ) := by
      intro u v
      by_cases huv : u = v
      · subst huv
        rw [if_pos rfl, hdiag u]
        ring
      · rw [if_neg huv, hh.2 u v huv]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hdiag_sum : ∑ u : V, ∑ v : V, (if u = v then 2 * (G.degree u : ℝ) ^ 2 * returnTime G h u else 0) =
        2 * ∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    have hprod_sum : ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) =
        (∑ v : V, (G.degree v : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    rw [hdiag_sum, hprod_sum]
  rw [hrew] at htot
  linarith

private lemma sum_degrees_ge_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    2 * (Fintype.card V - 1) ≤ ∑ v : V, G.degree v := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  suffices h : Fintype.card V - 1 ≤ G.edgeFinset.card by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := hne
  have hpar : ∀ v : V, v ≠ r → ∃ w : V, G.Adj v w ∧ G.dist r w + 1 = G.dist r v := by
    intro v hv
    have hreach : G.Reachable r v := hconn r v
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hlen : 0 < p.length := by
      rw [hp]
      exact Nat.pos_of_ne_zero (fun h0 => hv ((hreach.dist_eq_zero_iff).mp h0).symm)
    let hrev := p.reverse
    have hrev_len : hrev.length = p.length := SimpleGraph.Walk.length_reverse p
    cases hq : hrev with
    | nil =>
      rw [hq] at hrev_len
      simp at hrev_len
      omega
    | @cons _ w _ hadj rest =>
      refine ⟨w, hadj, ?_⟩
      have hdist_le : G.dist r w ≤ rest.length := by
        have := SimpleGraph.dist_le rest.reverse
        simpa [SimpleGraph.Walk.length_reverse] using this
      have hdist_ge : G.dist r v ≤ G.dist r w + 1 := by
        obtain ⟨qw, hqw⟩ := (hconn r w).exists_walk_length_eq_dist
        have hle := SimpleGraph.dist_le (qw.concat hadj.symm)
        simpa [SimpleGraph.Walk.length_concat, hqw] using hle
      have hrest : rest.length + 1 = G.dist r v := by
        rw [← hp, ← hrev_len, hq]
        rfl
      omega
  classical
  let parent : V → V := fun v => if hv : v ≠ r then (hpar v hv).choose else r
  let f : V → Sym2 V := fun v => s(v, parent v)
  have hmaps : Set.MapsTo f (Finset.univ.erase r : Set V) (G.edgeFinset : Set (Sym2 V)) := by
    intro v hv
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    have hadj : G.Adj v (parent v) := by
      simp only [parent, dif_pos hvr]
      exact (hpar v hvr).choose_spec.1
    exact SimpleGraph.mem_edgeFinset.mpr hadj
  have hinj : Set.InjOn f (Finset.univ.erase r : Set V) := by
    intro u hu v hv heq
    have hur : u ≠ r := (Finset.mem_erase.mp hu).1
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    have hdu : G.dist r (parent u) + 1 = G.dist r u := by
      simp only [parent, dif_pos hur]
      exact (hpar u hur).choose_spec.2
    have hdv : G.dist r (parent v) + 1 = G.dist r v := by
      simp only [parent, dif_pos hvr]
      exact (hpar v hvr).choose_spec.2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · exfalso; have hdu' : G.dist r v + 1 = G.dist r (parent v) := by rw [← h1, ← h2]; exact hdu
      omega
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Finset.card_erase_of_mem (Finset.mem_univ r)] using hle

private lemma linear_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {h : V × V → ℝ} (hh : IsMeetingTime G h)
    (d : ℕ) (hd : ∀ v : V, G.degree v ≤ d) :
    ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤
      (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x) /
        (∑ x : V, (G.degree x : ℝ) ^ 2) ∧
    ∃ x : V, ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤ returnTime G h x := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have h1 := degree_pos_of_connected G hconn hcard v₀
    have h2 := hd v₀
    exact Nat.cast_pos.mpr (by omega)
  have hsum_deg_sq_pos : 0 < ∑ x : V, (G.degree x : ℝ) ^ 2 := by
    refine Finset.sum_pos (fun x _ => ?_) ⟨v₀, Finset.mem_univ v₀⟩
    exact sq_pos_of_pos (Nat.cast_pos.mpr (degree_pos_of_connected G hconn hcard x))
  have hsum_deg_le : ∑ x : V, (G.degree x : ℝ) ^ 2 ≤ (d : ℝ) * ∑ x : V, (G.degree x : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hdx : (G.degree x : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hd x)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hdx (Nat.cast_nonneg _)
  have hsum_deg_ge : 2 * ((Fintype.card V : ℝ) - 1) ≤ ∑ v : V, (G.degree v : ℝ) := by
    have hnat := sum_degrees_ge_connected G hconn hcard
    have hcast : ((2 * (Fintype.card V - 1) : ℕ) : ℝ) ≤ ((∑ v : V, G.degree v : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at hcast
    exact hcast
  have hkac := kac_identity G hconn hcard hh
  have havg : ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤
      (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x) /
        (∑ x : V, (G.degree x : ℝ) ^ 2) := by
    rw [hkac, div_le_div_iff₀ hd_pos hsum_deg_sq_pos]
    have hsum_deg_nn : 0 ≤ ∑ v : V, (G.degree v : ℝ) :=
      Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
    nlinarith
  refine ⟨havg, ?_⟩
  by_contra hall
  push Not at hall
  have hlt : ∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x <
      ∑ x : V, (G.degree x : ℝ) ^ 2 * (((Fintype.card V : ℝ) - 1) / (d : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨v₀, Finset.mem_univ v₀⟩ fun x _ => ?_
    exact mul_lt_mul_of_pos_left (hall x)
      (sq_pos_of_pos (Nat.cast_pos.mpr (degree_pos_of_connected G hconn hcard x)))
  rw [← Finset.sum_mul] at hlt
  have havg' := (le_div_iff₀ hsum_deg_sq_pos).mp havg
  linarith

/-! ### Part 2: Cycle graph `C_n` (`n ≥ 3`) -/

private lemma cycleGraph_connected (n : ℕ) (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  suffices hreach0 : ∀ k : ℕ, (hk : k < n) → (cycleGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ by
    exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)
  intro k hk
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    have hm : m < n := by omega
    have hadj : (cycleGraph n).Adj ⟨m, hm⟩ ⟨m + 1, hk⟩ := by
      refine ⟨fun h => by simp [Fin.ext_iff] at h, Or.inl ?_⟩
      exact Nat.mod_eq_of_lt hk
    exact (ih hm).trans hadj.reachable

private lemma cycleGraph_degree (n : ℕ) (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).degree x = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let b : Fin n := ⟨(x.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hab : a ≠ b := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [a, b] at hval
    have hx := x.isLt
    by_cases h0 : x.val = 0
    · rw [h0] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · by_cases h1 : x.val + 1 = n
      · have hxval : x.val = n - 1 := by omega
        rw [h1, Nat.mod_self, hxval, show n - 1 + n - 1 = n + (n - 2) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rw [Nat.mod_eq_of_lt (by omega),
            show x.val + n - 1 = n + (x.val - 1) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
        omega
  have hset : (cycleGraph n).neighborFinset x = {a, b} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, cycleGraph, Fin.ext_iff, a, b]
    constructor
    · rintro ⟨hxy, h1 | h2⟩
      · exact Or.inl h1.symm
      · right
        have hx := x.isLt; have hy := y.isLt
        by_cases hy1 : y.val + 1 = n
        · rw [hy1, Nat.mod_self] at h2
          rw [← h2, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2
          rw [← h2, show y.val + 1 + n - 1 = n + y.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hy]
    · rintro (hy | hy)
      · refine ⟨?_, Or.inl hy.symm⟩
        intro hxy; subst hxy
        have hx := x.isLt
        by_cases hx1 : x.val + 1 = n
        · rw [hx1, Nat.mod_self] at hy; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hy; omega
      · refine ⟨?_, Or.inr ?_⟩
        · intro hxy; subst hxy
          have hx := x.isLt
          by_cases hx0 : x.val = 0
          · rw [hx0, Nat.mod_eq_of_lt (by omega)] at hy; omega
          · rw [show x.val + n - 1 = n + (x.val - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hy; omega
        · have hx := x.isLt
          by_cases hx0 : x.val = 0
          · rw [hx0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hy
            rw [hy, show n - 1 + 1 = n by omega, Nat.mod_self, hx0]
          · rw [show x.val + n - 1 = n + (x.val - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hy
            rw [hy, show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
  rw [hset, Finset.card_pair hab]

private lemma cycleGraph_returnTime (n : ℕ) (hn : 3 ≤ n)
    (h : Fin n × Fin n → ℝ) (hh : IsMeetingTime (cycleGraph n) h) (x : Fin n) :
    returnTime (cycleGraph n) h x = (n : ℝ) / 2 := by
  have hconn := cycleGraph_connected n hn
  have hcard : 2 ≤ Fintype.card (Fin n) := by simp; omega
  -- Rotation automorphism of C_n
  have hrot_inv : ∀ (k : ℕ) (u v : Fin n),
      let rot : Fin n ≃ Fin n :=
        { toFun := fun i => ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩
          invFun := fun i => ⟨(i.val + (n - k % n)) % n, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i => by
            ext; dsimp
            have hi := i.isLt
            have hk : k % n < n := Nat.mod_lt k (by omega)
            rw [Nat.mod_add_mod, show i.val + k + (n - k % n) = i.val + (k / n) * n + n by
              have := Nat.div_add_mod k n; rw [mul_comm] at this; omega]
            rw [show i.val + k / n * n + n = i.val + (k / n + 1) * n by ring,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
          right_inv := fun i => by
            ext; dsimp
            have hi := i.isLt
            have hk : k % n < n := Nat.mod_lt k (by omega)
            rw [Nat.mod_add_mod, show i.val + (n - k % n) + k = i.val + (k / n) * n + n by
              have := Nat.div_add_mod k n; rw [mul_comm] at this; omega]
            rw [show i.val + k / n * n + n = i.val + (k / n + 1) * n by ring,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi] }
      h (rot u, rot v) = h (u, v) := by
    intro k u v rot
    have hrot_adj : ∀ a b : Fin n, (cycleGraph n).Adj (rot a) (rot b) ↔ (cycleGraph n).Adj a b := by
      intro a b
      have hmod1 : ∀ i j : Fin n, ((rot i).val + 1) % n = (rot j).val ↔ (i.val + 1) % n = j.val := by
        intro i j
        dsimp [rot]
        constructor
        · intro h1
          have h2 : (i.val + 1 + k) % n = (j.val + k) % n := by
            rw [show i.val + 1 + k = (i.val + k) + 1 by ring, ← Nat.mod_add_mod]
            exact h1
          have h3 : (i.val + 1) % n = j.val % n := by
            have := congr_arg (fun t => (t + (n - k % n)) % n) h2
            have hk : k % n < n := Nat.mod_lt k (by omega)
            have hdiv := Nat.div_add_mod k n
            rw [mul_comm] at hdiv
            rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
            have lhs_eq : i.val + 1 + k + (n - k % n) = (i.val + 1) + (k / n + 1) * n := by
              rw [show (k / n + 1) * n = (k / n) * n + n by ring]; omega
            have rhs_eq : j.val + k + (n - k % n) = j.val + (k / n + 1) * n := by
              rw [show (k / n + 1) * n = (k / n) * n + n by ring]; omega
            rw [lhs_eq, rhs_eq, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
            exact this
          rwa [Nat.mod_eq_of_lt j.isLt] at h3
        · intro h1
          rw [Nat.mod_add_mod, show i.val + k + 1 = (i.val + 1) + k by ring, ← Nat.mod_add_mod, h1]
      simp only [cycleGraph]
      exact ⟨fun ⟨hne, hor⟩ => ⟨fun hab => hne (congr_arg rot hab),
          hor.imp (hmod1 a b).mp (hmod1 b a).mp⟩,
        fun ⟨hne, hor⟩ => ⟨fun hab => hne (rot.injective hab),
          hor.imp (hmod1 a b).mpr (hmod1 b a).mpr⟩⟩
    let h' : Fin n × Fin n → ℝ := fun p => h (rot p.1, rot p.2)
    have hh' : IsMeetingTime (cycleGraph n) h' := by
      refine ⟨fun w => hh.1 (rot w), fun a b hab => ?_⟩
      have h2 := hh.2 (rot a) (rot b) (fun h => hab (rot.injective h))
      unfold walkGenerator at h2 ⊢
      dsimp only [h'] at h2 ⊢
      rw [cycleGraph_degree n hn (rot a), cycleGraph_degree n hn (rot b)] at h2
      rw [cycleGraph_degree n hn a, cycleGraph_degree n hn b]
      have hs1 : ∑ w ∈ (cycleGraph n).neighborFinset a, (h (rot w, rot b) - h (rot a, rot b)) =
          ∑ w ∈ (cycleGraph n).neighborFinset (rot a), (h (w, rot b) - h (rot a, rot b)) := by
        refine Finset.sum_nbij rot ?_ (fun _ _ _ _ heq => rot.injective heq) ?_ (fun _ _ => rfl)
        · intro w hw
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((hrot_adj a w).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
        · intro w hw
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
          refine ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          exact (hrot_adj a (rot.symm w)).mp (by simpa using hw)
      have hs2 : ∑ w ∈ (cycleGraph n).neighborFinset b, (h (rot a, rot w) - h (rot a, rot b)) =
          ∑ w ∈ (cycleGraph n).neighborFinset (rot b), (h (rot a, w) - h (rot a, rot b)) := by
        refine Finset.sum_nbij rot ?_ (fun _ _ _ _ heq => rot.injective heq) ?_ (fun _ _ => rfl)
        · intro w hw
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ((hrot_adj b w).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
        · intro w hw
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
          refine ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          exact (hrot_adj b (rot.symm w)).mp (by simpa using hw)
      rw [hs1, hs2]
      exact h2
    exact congr_fun (meetingTime_unique (cycleGraph n) hconn hcard hh' hh) (u, v)
  -- Therefore returnTime is constant across all vertices of C_n
  have hconst : ∀ y : Fin n, returnTime (cycleGraph n) h y = returnTime (cycleGraph n) h ⟨0, by omega⟩ := by
    intro y
    let rot : Fin n ≃ Fin n :=
      { toFun := fun i => ⟨(i.val + y.val) % n, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.val + (n - y.val % n)) % n, Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          ext; dsimp
          have hi := i.isLt; have hy := y.isLt
          rw [Nat.mod_eq_of_lt hy, Nat.mod_add_mod, show i.val + y.val + (n - y.val) = i.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        right_inv := fun i => by
          ext; dsimp
          have hi := i.isLt; have hy := y.isLt
          rw [Nat.mod_eq_of_lt hy, Nat.mod_add_mod, show i.val + (n - y.val) + y.val = i.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
    have hrot0 : rot ⟨0, by omega⟩ = y := by
      ext; simp [rot, Nat.mod_eq_of_lt y.isLt]
    unfold returnTime
    rw [cycleGraph_degree n hn y, cycleGraph_degree n hn ⟨0, by omega⟩]
    congr 2
    refine (Finset.sum_nbij rot ?_ (fun _ _ _ _ heq => rot.injective heq) ?_ ?_).symm
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      rw [← hrot0]
      have h0 : (cycleGraph n).Adj ⟨0, by omega⟩ w := hw
      refine ⟨fun heq => h0.1 (rot.injective heq), ?_⟩
      rcases h0.2 with h1 | h2
      · left; dsimp [rot]
        rw [Nat.mod_add_mod, show 0 + y.val + 1 = (0 + 1) + y.val by ring, ← Nat.mod_add_mod, h1]
      · right; dsimp [rot]
        rw [Nat.mod_add_mod, show w.val + y.val + 1 = (w.val + 1) + y.val by ring, ← Nat.mod_add_mod, h2]
    · intro w hw
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨rot.symm w, ?_, rot.apply_symm_apply w⟩
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      have hw' : (cycleGraph n).Adj (rot ⟨0, by omega⟩) (rot (rot.symm w)) := by
        simpa [hrot0] using hw
      refine ⟨fun heq => hw'.1 (congr_arg rot heq), ?_⟩
      have hback : ∀ a b : Fin n, ((rot a).val + 1) % n = (rot b).val → (a.val + 1) % n = b.val := by
        intro a b h1
        dsimp [rot] at h1
        have hy := y.isLt
        have h2 : (a.val + 1 + y.val) % n = (b.val + y.val) % n := by
          rw [show a.val + 1 + y.val = (a.val + y.val) + 1 by ring, ← Nat.mod_add_mod]
          exact h1
        have := congr_arg (fun t => (t + (n - y.val)) % n) h2
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
            show a.val + 1 + y.val + (n - y.val) = (a.val + 1) + n by omega,
            show b.val + y.val + (n - y.val) = b.val + n by omega,
            Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt] at this
        exact this
      exact hw'.2.imp (hback _ _) (hback _ _)
    · intro w _
      rw [← hrot0]
      exact (hrot_inv y.val ⟨0, by omega⟩ w).symm
  have hkac := kac_identity (cycleGraph n) hconn hcard hh
  simp_rw [cycleGraph_degree n hn, hconst] at hkac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hkac
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hconst x]
  nlinarith

/-! ### Part 3: Path graph `P_n` (`n ≥ 2`) and the `O(log n)` superharmonic barrier -/

private lemma pathGraph_connected (n : ℕ) (hn : 2 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  suffices hreach0 : ∀ k : ℕ, (hk : k < n) → (pathGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ by
    exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)
  intro k hk
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    have hm : m < n := by omega
    have hadj : (pathGraph n).Adj ⟨m, hm⟩ ⟨m + 1, hk⟩ := Or.inl rfl
    exact (ih hm).trans hadj.reachable

private lemma pathGraph_neighborFinset_zero (n : ℕ) (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_singleton, pathGraph, Fin.ext_iff]
  omega

private lemma pathGraph_neighborFinset_last (n : ℕ) (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_singleton, pathGraph, Fin.ext_iff]
  have hy := y.isLt
  omega

private lemma pathGraph_neighborFinset_mid (n : ℕ) (x : Fin n) (h0 : 0 < x.val) (h1 : x.val + 1 < n) :
    (pathGraph n).neighborFinset x = {⟨x.val - 1, by omega⟩, ⟨x.val + 1, h1⟩} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, pathGraph, Fin.ext_iff]
  omega

private lemma pathGraph_degree_le_two (n : ℕ) (hn : 2 ≤ n) (x : Fin n) :
    (pathGraph n).degree x ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h0 : x.val = 0
  · have hx : x = ⟨0, by omega⟩ := Fin.ext h0
    rw [hx, pathGraph_neighborFinset_zero n hn]
    simp
  · by_cases h1 : x.val + 1 = n
    · have hx : x = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hx, pathGraph_neighborFinset_last n hn]
      simp
    · rw [pathGraph_neighborFinset_mid n x (by omega) (by omega)]
      exact Finset.card_le_two

private noncomputable def pathBarrier (n : ℕ) (p : Fin n × Fin n) : ℝ :=
  if p.1 = p.2 then 0
  else
    let x : ℝ := (min p.1.val p.2.val : ℝ) + 1 / 2
    let y : ℝ := (max p.1.val p.2.val : ℝ) + 1 / 2
    (y ^ 2 - x ^ 2) * Real.log (3 * (n : ℝ) / y)

private lemma pathBarrier_symm (n : ℕ) (i j : Fin n) :
    pathBarrier n (i, j) = pathBarrier n (j, i) := by
  unfold pathBarrier
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, min_comm, max_comm]

private lemma pathBarrier_eq_of_le (n : ℕ) (i j : Fin n) (hle : i.val ≤ j.val) :
    pathBarrier n (i, j) =
      (((j.val : ℝ) + 1 / 2) ^ 2 - ((i.val : ℝ) + 1 / 2) ^ 2) *
        Real.log (3 * (n : ℝ) / ((j.val : ℝ) + 1 / 2)) := by
  unfold pathBarrier
  by_cases h : i = j
  · subst h; simp
  · have hle' : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hle
    simp only [h, ↓reduceIte, min_eq_left hle', max_eq_right hle']

private lemma barrier_interior_alg (x y L0 Lm Lp Lx : ℝ)
    (hy_sub : 0 < y - 1) (hy_add : 0 < y + 1)
    (hLx : Lx ≤ -L0)
    (hm1 : ((y - 1) ^ 2 - x ^ 2) * Lm ≤ ((y - 1) ^ 2 - x ^ 2) * (1 / (y - 1)))
    (hp1 : ((y + 1) ^ 2 - x ^ 2) * Lp ≤ ((y + 1) ^ 2 - x ^ 2) * (-(1 / (y + 1)))) :
    Lx + (1 / ((2 : ℕ) : ℝ)) *
      ((((y - 1) ^ 2 - x ^ 2) * (L0 + Lm) - (y ^ 2 - x ^ 2) * L0) +
       (((y + 1) ^ 2 - x ^ 2) * (L0 + Lp) - (y ^ 2 - x ^ 2) * L0)) ≤ -1 := by
  have hcomb : ((y - 1) ^ 2 - x ^ 2) * (1 / (y - 1)) +
      ((y + 1) ^ 2 - x ^ 2) * (-(1 / (y + 1))) ≤ -2 := by
    have heq : ((y - 1) ^ 2 - x ^ 2) * (1 / (y - 1)) +
        ((y + 1) ^ 2 - x ^ 2) * (-(1 / (y + 1))) =
        -2 - 2 * x ^ 2 / ((y - 1) * (y + 1)) := by
      field_simp
      ring
    rw [heq]
    have hpos : 0 ≤ 2 * x ^ 2 / ((y - 1) * (y + 1)) := by positivity
    linarith
  have hsplit : (((y - 1) ^ 2 - x ^ 2) * (L0 + Lm) - (y ^ 2 - x ^ 2) * L0) +
      (((y + 1) ^ 2 - x ^ 2) * (L0 + Lp) - (y ^ 2 - x ^ 2) * L0) =
      2 * L0 + ((y - 1) ^ 2 - x ^ 2) * Lm + ((y + 1) ^ 2 - x ^ 2) * Lp := by ring
  rw [hsplit]
  norm_num
  linarith

private lemma pathBarrier_gen_le_neg_one (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    walkGenerator (pathGraph n) (pathBarrier n) (i, j) ≤ -1 := by
  -- Reduce by symmetry to i.val < j.val
  suffices hlt : ∀ a b : Fin n, a.val < b.val →
      walkGenerator (pathGraph n) (pathBarrier n) (a, b) ≤ -1 by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt i j h
    · have hsym : walkGenerator (pathGraph n) (pathBarrier n) (i, j) =
          walkGenerator (pathGraph n) (pathBarrier n) (j, i) := by
        unfold walkGenerator
        dsimp only
        have hs1 : ∑ w ∈ (pathGraph n).neighborFinset i, (pathBarrier n (w, j) - pathBarrier n (i, j)) =
            ∑ w ∈ (pathGraph n).neighborFinset i, (pathBarrier n (j, w) - pathBarrier n (j, i)) := by
          refine Finset.sum_congr rfl fun w _ => by rw [pathBarrier_symm n w j, pathBarrier_symm n i j]
        have hs2 : ∑ w ∈ (pathGraph n).neighborFinset j, (pathBarrier n (i, w) - pathBarrier n (i, j)) =
            ∑ w ∈ (pathGraph n).neighborFinset j, (pathBarrier n (w, i) - pathBarrier n (j, i)) := by
          refine Finset.sum_congr rfl fun w _ => by rw [pathBarrier_symm n i w, pathBarrier_symm n i j]
        rw [hs1, hs2]
        ring
      rw [hsym]
      exact hlt j i h
  intro a b hab
  set x : ℝ := (a.val : ℝ) + 1 / 2
  set y : ℝ := (b.val : ℝ) + 1 / 2
  set R : ℝ := 3 * (n : ℝ)
  have hx_pos : 0 < x := by positivity
  have hy_ge : 3 / 2 ≤ y := by
    have : (1 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ b.val)
    dsimp [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hy_sub_pos : 0 < y - 1 := by linarith
  have hy_add_pos : 0 < y + 1 := by linarith
  have hxy : x ≤ y - 1 := by
    have : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hab
    dsimp [x, y]; linarith
  have hR_pos : 0 < R := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [R]; linarith
  have hRy_ge_three : 3 ≤ R / y := by
    have hy_le : y ≤ (n : ℝ) := by
      have : (b.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast b.isLt
      dsimp [y]; linarith
    rw [le_div_iff₀ hy_pos]
    dsimp [R]; linarith
  have hlog_Ry_ge_one : 1 ≤ Real.log (R / y) := by
    have he : Real.exp 1 ≤ R / y := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hFab : pathBarrier n (a, b) = (y ^ 2 - x ^ 2) * Real.log (R / y) :=
    pathBarrier_eq_of_le n a b (le_of_lt hab)
  -- Step A: bound the a-term L_x ≤ -log(R/y)
  have hLx : (1 / ((pathGraph n).degree a : ℝ)) *
      (∑ w ∈ (pathGraph n).neighborFinset a, (pathBarrier n (w, b) - pathBarrier n (a, b))) ≤
      -Real.log (R / y) := by
    by_cases ha0 : a.val = 0
    · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
      have hdeg : (pathGraph n).degree a = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ha_eq, pathGraph_neighborFinset_zero n hn]
        simp
      have hnbr : (pathGraph n).neighborFinset a = {⟨1, by omega⟩} := by
        rw [ha_eq, pathGraph_neighborFinset_zero n hn]
      rw [hdeg, hnbr, Finset.sum_singleton, hFab]
      have hF1 : pathBarrier n (⟨1, by omega⟩, b) =
          (y ^ 2 - (x + 1) ^ 2) * Real.log (R / y) := by
        rw [pathBarrier_eq_of_le n ⟨1, by omega⟩ b (by dsimp; omega)]
        have hx1 : (x + 1) = ((1 : ℕ) : ℝ) + 1 / 2 := by dsimp [x]; rw [ha0]; norm_num
        rw [hx1]
      rw [hF1]
      have hx_half : x = 1 / 2 := by dsimp [x]; rw [ha0]; norm_num
      rw [hx_half]
      norm_num
      linarith
    · have ha_mid : a.val + 1 < n := by have := b.isLt; omega
      have hnbr : (pathGraph n).neighborFinset a =
          {⟨a.val - 1, by omega⟩, ⟨a.val + 1, ha_mid⟩} :=
        pathGraph_neighborFinset_mid n a (by omega) ha_mid
      have hne_ab : (⟨a.val - 1, by omega⟩ : Fin n) ≠ ⟨a.val + 1, ha_mid⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have hdeg : (pathGraph n).degree a = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hne_ab]
      rw [hdeg, hnbr, Finset.sum_pair hne_ab, hFab]
      have hFm : pathBarrier n (⟨a.val - 1, by omega⟩, b) =
          (y ^ 2 - (x - 1) ^ 2) * Real.log (R / y) := by
        rw [pathBarrier_eq_of_le n ⟨a.val - 1, by omega⟩ b (by dsimp; omega)]
        have hxm : ((a.val - 1 : ℕ) : ℝ) + 1 / 2 = x - 1 := by
          dsimp [x]; rw [Nat.cast_sub (by omega : 1 ≤ a.val)]; push_cast; ring
        rw [hxm]
      have hFp : pathBarrier n (⟨a.val + 1, ha_mid⟩, b) =
          (y ^ 2 - (x + 1) ^ 2) * Real.log (R / y) := by
        rw [pathBarrier_eq_of_le n ⟨a.val + 1, ha_mid⟩ b (by dsimp; omega)]
        have hxp : ((a.val + 1 : ℕ) : ℝ) + 1 / 2 = x + 1 := by
          dsimp [x]; push_cast; ring
        rw [hxp]
      rw [hFm, hFp]
      norm_num
      linarith
  -- Step B: bound the b-term L_y and combine L_x + L_y ≤ -1
  unfold walkGenerator
  dsimp only
  by_cases hb_last : b.val + 1 = n
  · -- Top boundary j = n - 1
    have hb_eq : b = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hdeg : (pathGraph n).degree b = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hb_eq, pathGraph_neighborFinset_last n hn]
      simp
    have hnbr : (pathGraph n).neighborFinset b = {⟨n - 2, by omega⟩} := by
      rw [← pathGraph_neighborFinset_last n hn, hb_eq]
    rw [hdeg, hnbr, Finset.sum_singleton, hFab]
    have hFbm : pathBarrier n (a, ⟨n - 2, by omega⟩) =
        ((y - 1) ^ 2 - x ^ 2) * Real.log (R / (y - 1)) := by
      rw [pathBarrier_eq_of_le n a ⟨n - 2, by omega⟩ (by dsimp; omega)]
      have hym : ((n - 2 : ℕ) : ℝ) + 1 / 2 = y - 1 := by
        dsimp [y]
        have hbval : b.val = n - 1 := by omega
        rw [hbval, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; ring
      rw [hym]
    rw [hFbm]
    have hlog_split : Real.log (R / (y - 1)) = Real.log (R / y) + Real.log (y / (y - 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hlog_step : Real.log (y / (y - 1)) ≤ 1 / (y - 1) := by
      have := Real.log_le_sub_one_of_pos (div_pos hy_pos hy_sub_pos)
      have heq : y / (y - 1) - 1 = 1 / (y - 1) := by field_simp; ring
      linarith
    have hsq_nn : 0 ≤ (y - 1) ^ 2 - x ^ 2 := by nlinarith
    have hmul : ((y - 1) ^ 2 - x ^ 2) * Real.log (y / (y - 1)) ≤ y - 1 := by
      calc ((y - 1) ^ 2 - x ^ 2) * Real.log (y / (y - 1))
          ≤ ((y - 1) ^ 2 - x ^ 2) * (1 / (y - 1)) :=
            mul_le_mul_of_nonneg_left hlog_step hsq_nn
        _ ≤ (y - 1) ^ 2 * (1 / (y - 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = y - 1 := by field_simp
    rw [hlog_split]
    have hLx' := hLx
    rw [hFab] at hLx'
    have hLy : (1 / ((1 : ℕ) : ℝ)) *
        (((y - 1) ^ 2 - x ^ 2) * (Real.log (R / y) + Real.log (y / (y - 1))) -
          (y ^ 2 - x ^ 2) * Real.log (R / y)) ≤ -(2 * y - 1) * Real.log (R / y) + (y - 1) := by
      norm_num
      nlinarith
    nlinarith
  · -- Interior j < n - 1
    have hb_mid : b.val + 1 < n := by have := b.isLt; omega
    have hnbr : (pathGraph n).neighborFinset b =
        {⟨b.val - 1, by omega⟩, ⟨b.val + 1, hb_mid⟩} :=
      pathGraph_neighborFinset_mid n b (by omega) hb_mid
    have hne_bm : (⟨b.val - 1, by omega⟩ : Fin n) ≠ ⟨b.val + 1, hb_mid⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hdeg : (pathGraph n).degree b = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hne_bm]
    rw [hdeg, hnbr, Finset.sum_pair hne_bm, hFab]
    have hFbm : pathBarrier n (a, ⟨b.val - 1, by omega⟩) =
        ((y - 1) ^ 2 - x ^ 2) * Real.log (R / (y - 1)) := by
      rw [pathBarrier_eq_of_le n a ⟨b.val - 1, by omega⟩ (by dsimp; omega)]
      have hym : ((b.val - 1 : ℕ) : ℝ) + 1 / 2 = y - 1 := by
        dsimp [y]; rw [Nat.cast_sub (by omega : 1 ≤ b.val)]; push_cast; ring
      rw [hym]
    have hFbp : pathBarrier n (a, ⟨b.val + 1, hb_mid⟩) =
        ((y + 1) ^ 2 - x ^ 2) * Real.log (R / (y + 1)) := by
      rw [pathBarrier_eq_of_le n a ⟨b.val + 1, hb_mid⟩ (by dsimp; omega)]
      have hyp : ((b.val + 1 : ℕ) : ℝ) + 1 / 2 = y + 1 := by
        dsimp [y]; push_cast; ring
      rw [hyp]
    rw [hFbm, hFbp]
    have hlog_m : Real.log (R / (y - 1)) = Real.log (R / y) + Real.log (y / (y - 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hlog_p : Real.log (R / (y + 1)) = Real.log (R / y) + Real.log (y / (y + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hstep_m : Real.log (y / (y - 1)) ≤ 1 / (y - 1) := by
      have := Real.log_le_sub_one_of_pos (div_pos hy_pos hy_sub_pos)
      have heq : y / (y - 1) - 1 = 1 / (y - 1) := by field_simp; ring
      linarith
    have hstep_p : Real.log (y / (y + 1)) ≤ -(1 / (y + 1)) := by
      have := Real.log_le_sub_one_of_pos (div_pos hy_pos hy_add_pos)
      have heq : y / (y + 1) - 1 = -(1 / (y + 1)) := by field_simp; ring
      linarith
    have hsq_m : 0 ≤ (y - 1) ^ 2 - x ^ 2 := by nlinarith
    have hsq_p : 0 ≤ (y + 1) ^ 2 - x ^ 2 := by nlinarith
    have hm1 : ((y - 1) ^ 2 - x ^ 2) * Real.log (y / (y - 1)) ≤
        ((y - 1) ^ 2 - x ^ 2) * (1 / (y - 1)) :=
      mul_le_mul_of_nonneg_left hstep_m hsq_m
    have hp1 : ((y + 1) ^ 2 - x ^ 2) * Real.log (y / (y + 1)) ≤
        ((y + 1) ^ 2 - x ^ 2) * (-(1 / (y + 1))) :=
      mul_le_mul_of_nonneg_left hstep_p hsq_p
    rw [hlog_m, hlog_p]
    have hLx' := hLx
    rw [hFab] at hLx'
    exact barrier_interior_alg x y (Real.log (R / y)) (Real.log (y / (y - 1)))
      (Real.log (y / (y + 1))) _ hy_sub_pos hy_add_pos hLx' hm1 hp1

private lemma pathGraph_returnTime_le (n : ℕ) (hn : 2 ≤ n)
    (h : Fin n × Fin n → ℝ) (hh : IsMeetingTime (pathGraph n) h) :
    returnTime (pathGraph n) h ⟨0, by omega⟩ ≤ 1 / 2 + (8 / Real.pi) * Real.log (n : ℝ) + 10 := by
  have hconn := pathGraph_connected n hn
  have hcard : 2 ≤ Fintype.card (Fin n) := by simp; omega
  have hle_bar : ∀ u v : Fin n, h (u, v) ≤ pathBarrier n (u, v) := by
    have hmp := max_principle (pathGraph n) hconn hcard
      (fun p => h p - pathBarrier n p)
      (fun u => by simp [hh.1 u, pathBarrier])
      (fun u v huv => by
        rw [walkGenerator_sub, hh.2 u v huv]
        linarith [pathBarrier_gen_le_neg_one n hn u v huv])
    intro u v
    linarith [hmp u v]
  have hdeg0 : (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_neighborFinset_zero n hn]
    simp
  unfold returnTime
  rw [hdeg0, pathGraph_neighborFinset_zero n hn, Finset.sum_singleton]
  have hh01 : h (⟨0, by omega⟩, ⟨1, by omega⟩) ≤ 2 * Real.log (2 * (n : ℝ)) := by
    have h1 := hle_bar ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [pathBarrier_eq_of_le n ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)] at h1
    have h2 : (((1 : ℕ) : ℝ) + 1 / 2) ^ 2 - (((0 : ℕ) : ℝ) + 1 / 2) ^ 2 = 2 := by norm_num
    have h3 : 3 * (n : ℝ) / (((1 : ℕ) : ℝ) + 1 / 2) = 2 * (n : ℝ) := by ring
    rw [h2, h3] at h1
    exact h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpi_lt : (2 : ℝ) ≤ 8 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hlog_mul : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hn_pos)
  norm_num
  nlinarith

private lemma refutation_linear (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (h : Fin n × Fin n → ℝ),
      IsMeetingTime (pathGraph n) h ∧
      returnTime (pathGraph n) h ⟨0, by omega⟩ < c * (n : ℝ) := by
  let M : ℕ := Nat.ceil (20 / c) + 2
  let n : ℕ := M ^ 2
  have hM : 2 ≤ M := by omega
  have hn : 2 ≤ n := by
    dsimp [n]
    nlinarith
  have hconn := pathGraph_connected n hn
  have hcard : 2 ≤ Fintype.card (Fin n) := by simp; omega
  obtain ⟨h, hh, _⟩ := existsUnique_meetingTime (pathGraph n) hconn hcard
  refine ⟨n, hn, h, hh, ?_⟩
  have hbound := pathGraph_returnTime_le n hn h hh
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge : 20 / c ≤ (M : ℝ) := by
    have hceil : 20 / c ≤ (Nat.ceil (20 / c) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (20 / c) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil (20 / c) ≤ M)
    linarith
  have hlog_n : Real.log (n : ℝ) ≤ 2 * (M : ℝ) := by
    have hn_eq : (n : ℝ) = (M : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
    rw [hn_eq, Real.log_pow]
    have hlogM := Real.log_le_sub_one_of_pos hM_pos
    push_cast
    linarith
  have hpi_gt : (8 / Real.pi) ≤ 3 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1 : (8 / Real.pi) * Real.log (n : ℝ) ≤ 6 * (M : ℝ) := by nlinarith
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hcn : 20 * (M : ℝ) ≤ c * (n : ℝ) := by
    have hn_eq : (n : ℝ) = (M : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
    rw [hn_eq]
    have h20 : 20 ≤ (M : ℝ) * c := (div_le_iff₀ hc).mp hM_ge
    nlinarith
  linarith

end OMA.P_mo_385453

theorem OMA.solution : type_of% @OMA.S_mo_385453.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_385453.refutation_linear⟩
  · intro V _ _ G _ hconn hcard
    refine ⟨OMA.P_mo_385453.max_principle G hconn hcard,
      OMA.P_mo_385453.existsUnique_meetingTime G hconn hcard, ?_⟩
    intro h hh
    exact ⟨OMA.P_mo_385453.meetingTime_nonneg G hconn hcard hh,
      OMA.P_mo_385453.meetingTime_symm G hconn hcard hh,
      OMA.P_mo_385453.returnTime_ge_one G hconn hcard hh,
      OMA.P_mo_385453.kac_identity G hconn hcard hh,
      OMA.P_mo_385453.linear_lower_bound G hconn hcard hh⟩
  · intro n hn
    exact ⟨OMA.P_mo_385453.cycleGraph_connected n hn,
      OMA.P_mo_385453.cycleGraph_degree n hn,
      OMA.P_mo_385453.cycleGraph_returnTime n hn⟩
  · intro n hn
    exact ⟨OMA.P_mo_385453.pathGraph_connected n hn,
      OMA.P_mo_385453.pathGraph_degree_le_two n hn,
      OMA.P_mo_385453.pathGraph_returnTime_le n hn⟩
