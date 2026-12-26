import OMAStatements.S_mo_460679
import Mathlib

namespace Aux460679

open OMA.S_mo_460679 Module

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

lemma tw (I₀ : B →ₗ[ℝ] B) (x y z : ℝ) (u : B × B) : twistor I₀ x y z u =
    (x • I₀ u.1 - y • u.2 - z • I₀ u.2, -(x • I₀ u.2) + y • u.1 - z • I₀ u.1) := by
  ext <;> simp [twistor, cI, cJ, cK] <;> abel

lemma mJ (u v : B × B) : metric (cJ u) v = -inner ℝ u.2 v.1 + inner ℝ u.1 v.2 := by
  simp [metric, cJ]

lemma mK (I₀ : B →ₗ[ℝ] B) (u v : B × B) :
    metric (cK I₀ u) v = -inner ℝ (I₀ u.2) v.1 - inner ℝ (I₀ u.1) v.2 := by
  simp [metric, cJ, cK, cI]; ring

lemma skew (I₀ : B →ₗ[ℝ] B) (hI : ∀ x, I₀ (I₀ x) = -x)
    (hI' : ∀ x y, inner ℝ (I₀ x) (I₀ y) = (inner ℝ x y : ℝ)) (x y : B) :
    (inner ℝ (I₀ x) y : ℝ) = -inner ℝ x (I₀ y) := by
  have := hI' x (I₀ y)
  rw [hI, inner_neg_right] at this
  linarith

lemma tw_sq (I₀ : B →ₗ[ℝ] B) (hI : ∀ x, I₀ (I₀ x) = -x) (x y z : ℝ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (u : B × B) :
    twistor I₀ x y z (twistor I₀ x y z u) = -u := by
  have h1 : x ^ 2 = 1 - y ^ 2 - z ^ 2 := by linarith
  rw [tw, tw]
  ext
  · simp only [map_sub, map_add, map_neg, map_smul, hI, Prod.fst_neg]
    have : ∀ a : B, a = (x ^ 2 + y ^ 2 + z ^ 2) • a := fun a => by rw [h, one_smul]
    conv_rhs => rw [this u.1]
    module
  · simp only [map_sub, map_add, map_neg, map_smul, hI, Prod.snd_neg]
    have : ∀ a : B, a = (x ^ 2 + y ^ 2 + z ^ 2) • a := fun a => by rw [h, one_smul]
    conv_rhs => rw [this u.2]
    module

lemma tw_iso (I₀ : B →ₗ[ℝ] B) (hI : ∀ x, I₀ (I₀ x) = -x)
    (hI' : ∀ x y, inner ℝ (I₀ x) (I₀ y) = (inner ℝ x y : ℝ)) (x y z : ℝ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (u v : B × B) :
    metric (twistor I₀ x y z u) (twistor I₀ x y z v) = metric u v := by
  rw [tw, tw]
  simp only [metric, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right, hI',
    skew I₀ hI hI']
  linear_combination (inner ℝ u.1 v.1 + inner ℝ u.2 v.2) * h

variable [FiniteDimensional ℝ B]

lemma dimL (L : Submodule ℝ (B × B)) : finrank ℝ L =
    finrank ℝ (L.map (LinearMap.fst ℝ B B)) + finrank ℝ (L.comap (LinearMap.inr ℝ B B)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((LinearMap.fst ℝ B B).domRestrict L)
  have h2 : LinearMap.range ((LinearMap.fst ℝ B B).domRestrict L) =
      L.map (LinearMap.fst ℝ B B) := by
    ext x; simp
  let e : LinearMap.ker ((LinearMap.fst ℝ B B).domRestrict L) ≃ₗ[ℝ]
      L.comap (LinearMap.inr ℝ B B) :=
    { toFun := fun a => ⟨a.1.1.2, by
        have h : a.1.1.1 = 0 := a.2
        have h' := a.1.2
        change ((0 : B), a.1.1.2) ∈ L
        rw [← h]; exact h'⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl
      invFun := fun a => ⟨⟨(0, a.1), a.2⟩, rfl⟩
      left_inv := fun a => by
        have h : a.1.1.1 = 0 := a.2
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext h.symm rfl
      right_inv := fun a => rfl }
  rw [h2, e.finrank_eq] at h1
  exact h1.symm

lemma lift (L : Submodule ℝ (B × B)) : ∃ φ : B →ₗ[ℝ] B,
    ∀ b ∈ L.map (LinearMap.fst ℝ B B), (b, φ b) ∈ L := by
  let p : L →ₗ[ℝ] L.map (LinearMap.fst ℝ B B) :=
    ((LinearMap.fst ℝ B B).domRestrict L).codRestrict _ fun a => ⟨a.1, a.2, rfl⟩
  have hp : LinearMap.range p = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨b, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨g, hg⟩ := p.exists_rightInverse_of_surjective hp
  obtain ⟨φ, hφ⟩ := ((LinearMap.snd ℝ B B) ∘ₗ L.subtype ∘ₗ g).exists_extend
  refine ⟨φ, fun b hb => ?_⟩
  have h1 : (g ⟨b, hb⟩).1.1 = b := congrArg Subtype.val (LinearMap.congr_fun hg ⟨b, hb⟩)
  have h2 : φ b = (g ⟨b, hb⟩).1.2 := LinearMap.congr_fun hφ ⟨b, hb⟩
  have h3 := (g ⟨b, hb⟩).2
  have h4 : (g ⟨b, hb⟩).1 = (b, φ b) := Prod.ext h1 h2.symm
  rwa [h4] at h3

lemma diff {L : Submodule ℝ (B × B)} {b f f' g : B} (h : (b, f) ∈ L) (h' : (b, f') ∈ L)
    (hg : g ∈ (L.comap (LinearMap.inr ℝ B B))ᗮ) : (inner ℝ f g : ℝ) = inner ℝ f' g := by
  have h1 : f - f' ∈ L.comap (LinearMap.inr ℝ B B) := by
    have := L.sub_mem h h'
    simpa using this
  have h2 := (Submodule.mem_orthogonal _ _).1 hg _ h1
  rw [inner_sub_left] at h2
  linarith

lemma curv (L : Submodule ℝ (B × B)) (φ : B →ₗ[ℝ] B)
    (hφ : ∀ b ∈ L.map (LinearMap.fst ℝ B B), (b, φ b) ∈ L) :
    ∃! F, IsDualCurvature L F := by
  let A : (B × B) →ₗ[ℝ] (B × B) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v => inner ℝ (φ u.1) v.2 - inner ℝ (φ v.1) u.2)
    (fun a b c => by simp [inner_add_left, inner_add_right]; ring)
    (fun r a c => by simp [real_inner_smul_left, real_inner_smul_right]; ring)
    (fun a b c => by simp [inner_add_left, inner_add_right]; ring)
    (fun r a c => by simp [real_inner_smul_left, real_inner_smul_right]; ring)
  refine ⟨(A.domRestrict₁₂ (dualSupport L) (dualSupport L)), ?_, ?_⟩
  · intro u v f f' hf hf'
    change inner ℝ (φ u.1.1) v.1.2 - inner ℝ (φ v.1.1) u.1.2 = _
    rw [diff (hφ _ u.2.1) hf v.2.2, diff (hφ _ v.2.1) hf' u.2.2]
  · intro F hF
    ext u v
    exact hF u v _ _ (hφ _ u.2.1) (hφ _ v.2.1)

end Aux460679

open OMA.S_mo_460679 Aux460679 Module in
theorem OMA.solution : type_of% @OMA.S_mo_460679.main := by
  intro B _ _ _ I₀ hI hI'
  refine ⟨fun x y z h u v => ⟨tw_sq I₀ hI x y z h u, tw_iso I₀ hI hI' x y z h u v⟩, fun L => ?_⟩
  obtain ⟨φ, hφ⟩ := lift L
  refine ⟨curv L φ hφ, fun F hF => ?_⟩
  have hsk := skew I₀ hI hI'
  have hdim := dimL L
  have hperp := Submodule.finrank_add_finrank_orthogonal (L.comap (LinearMap.inr ℝ B B))
  have hBB : finrank ℝ (B × B) = finrank ℝ B + finrank ℝ B := finrank_prod
  have hFφ : ∀ u v : dualSupport L,
      F u v = inner ℝ (φ u.1.1) v.1.2 - inner ℝ (φ v.1.1) u.1.2 := fun u v =>
    hF u v _ _ (hφ _ u.2.1) (hφ _ v.2.1)
  constructor
  · rintro ⟨hiso, hd⟩
    have hle : L.map (LinearMap.fst ℝ B B) ≤ (L.comap (LinearMap.inr ℝ B B))ᗮ := by
      intro b hb
      rw [Submodule.mem_orthogonal']
      intro n hn
      have := (hiso _ (hφ b hb) (0, n) hn).1
      rw [mJ] at this
      simpa using this
    have heq : L.map (LinearMap.fst ℝ B B) = (L.comap (LinearMap.inr ℝ B B))ᗮ :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hIP : ∀ b ∈ L.map (LinearMap.fst ℝ B B), I₀ b ∈ L.map (LinearMap.fst ℝ B B) := by
      intro b hb
      rw [heq, Submodule.mem_orthogonal']
      intro n hn
      have := (hiso _ (hφ b hb) (0, n) hn).2
      rw [mK] at this
      simpa using this
    have hsym : ∀ b ∈ L.map (LinearMap.fst ℝ B B), ∀ b' ∈ L.map (LinearMap.fst ℝ B B),
        (inner ℝ (φ b) b' : ℝ) = inner ℝ (φ b') b := by
      intro b hb b' hb'
      have := (hiso _ (hφ b hb) _ (hφ b' hb')).1
      rw [mJ] at this
      simp only at this
      rw [real_inner_comm b (φ b')]
      linarith
    have hK : ∀ b ∈ L.map (LinearMap.fst ℝ B B), ∀ b' ∈ L.map (LinearMap.fst ℝ B B),
        (inner ℝ (φ b) (I₀ b') : ℝ) = inner ℝ (φ b') (I₀ b) := by
      intro b hb b' hb'
      have := (hiso _ (hφ b hb) _ (hφ b' hb')).2
      rw [mK] at this
      simp only at this
      rw [hsk] at this
      rw [real_inner_comm (I₀ b) (φ b')]
      linarith
    have hKK : ∀ b ∈ L.map (LinearMap.fst ℝ B B), ∀ b' ∈ L.map (LinearMap.fst ℝ B B),
        (inner ℝ (φ (I₀ b)) (I₀ b') : ℝ) = -inner ℝ (φ b) b' := by
      intro b hb b' hb'
      rw [hK _ (hIP b hb) _ hb', hI, inner_neg_right, hsym _ hb' _ hb]
    have hI1 : ∀ b ∈ L.map (LinearMap.fst ℝ B B), ∀ b' ∈ L.map (LinearMap.fst ℝ B B),
        (inner ℝ (φ (I₀ b)) b' : ℝ) = inner ℝ (φ b) (I₀ b') := by
      intro b hb b' hb'
      rw [hsym _ (hIP b hb) _ hb', hK _ hb _ hb']
    intro x y z hxyz
    have hst : ∀ u ∈ dualSupport L, twistor I₀ x y z u ∈ dualSupport L := by
      rintro ⟨b, g⟩ ⟨hb, hg⟩
      have hg' : g ∈ L.map (LinearMap.fst ℝ B B) := by rw [heq]; exact hg
      rw [tw]
      refine ⟨?_, ?_⟩
      · exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hIP _ hb))
          (Submodule.smul_mem _ _ hg')) (Submodule.smul_mem _ _ (hIP _ hg'))
      · change _ ∈ (L.comap (LinearMap.inr ℝ B B))ᗮ
        rw [← heq]
        exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.neg_mem _
          (Submodule.smul_mem _ _ (hIP _ hg'))) (Submodule.smul_mem _ _ hb))
          (Submodule.smul_mem _ _ (hIP _ hb))
    refine ⟨hst, ?_⟩
    rintro ⟨⟨b, g⟩, hu⟩ ⟨⟨b', g'⟩, hv⟩
    have hb : b ∈ L.map (LinearMap.fst ℝ B B) := hu.1
    have hb' : b' ∈ L.map (LinearMap.fst ℝ B B) := hv.1
    have hg : g ∈ L.map (LinearMap.fst ℝ B B) := by rw [heq]; exact hu.2
    have hg' : g' ∈ L.map (LinearMap.fst ℝ B B) := by rw [heq]; exact hv.2
    rw [hFφ, hFφ]
    simp only [tw]
    simp only [map_add, map_sub, map_neg, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hKK b hb g' hg', hKK b hb b' hb', hKK g hg g' hg', hKK g hg b' hb', hKK b' hb' g hg,
      hKK b' hb' b hb, hKK g' hg' g hg, hKK g' hg' b hb, hI1 b hb b' hb', hI1 b' hb' b hb,
      hI1 g hg b' hb', hI1 g' hg' b hb, hK b' hb' b hb, hK g' hg' g hg,
      hsym b' hb' b hb, hsym g' hg' g hg, hsym g hg b' hb', hsym g' hg' b hb]
    linear_combination (inner ℝ (φ b) g' - inner ℝ (φ b') g) * hxyz
  · intro hh
    obtain ⟨hJ, hJF⟩ := hh 0 1 0 (by norm_num)
    obtain ⟨hK, hKF⟩ := hh 0 0 1 (by norm_num)
    have heq : L.map (LinearMap.fst ℝ B B) = (L.comap (LinearMap.inr ℝ B B))ᗮ := by
      apply le_antisymm
      · intro b hb
        have := (hJ (b, 0) ⟨hb, Submodule.zero_mem _⟩).2
        rw [tw] at this
        simpa using this
      · intro g hg
        have := (hJ (0, g) ⟨Submodule.zero_mem _, hg⟩).1
        rw [tw] at this
        have h2 := Submodule.neg_mem _ this
        simpa using h2
    have hIP : ∀ b ∈ L.map (LinearMap.fst ℝ B B), I₀ b ∈ L.map (LinearMap.fst ℝ B B) := by
      intro b hb
      have := (hK (b, 0) ⟨hb, Submodule.zero_mem _⟩).2
      rw [tw] at this
      have h2 := Submodule.neg_mem _ this
      rw [heq]
      simpa using h2
    have hsym : ∀ b ∈ L.map (LinearMap.fst ℝ B B), ∀ b' ∈ L.map (LinearMap.fst ℝ B B),
        (inner ℝ (φ b) b' : ℝ) = inner ℝ (φ b') b := by
      intro b hb b' hb'
      have := hJF ⟨(b, 0), hb, Submodule.zero_mem _⟩
        ⟨(0, b'), Submodule.zero_mem _, by change b' ∈ _; rw [← heq]; exact hb'⟩
      rw [hFφ, hFφ] at this
      simp only [tw] at this
      simp at this
      linarith
    have hKK : ∀ b ∈ L.map (LinearMap.fst ℝ B B), ∀ b' ∈ L.map (LinearMap.fst ℝ B B),
        (inner ℝ (φ (I₀ b')) (I₀ b) : ℝ) = -inner ℝ (φ b) b' := by
      intro b hb b' hb'
      have := hKF ⟨(b, 0), hb, Submodule.zero_mem _⟩
        ⟨(0, b'), Submodule.zero_mem _, by change b' ∈ _; rw [← heq]; exact hb'⟩
      rw [hFφ, hFφ] at this
      simp only [tw] at this
      simp at this
      linarith
    have hKs : ∀ b ∈ L.map (LinearMap.fst ℝ B B), ∀ b' ∈ L.map (LinearMap.fst ℝ B B),
        (inner ℝ (φ b) (I₀ b') : ℝ) = inner ℝ (φ b') (I₀ b) := by
      intro b hb b' hb'
      have := hKK _ (hIP b hb) b' hb'
      rw [hI, inner_neg_right, neg_inj, hsym _ (hIP b' hb') _ hb, hsym _ (hIP b hb) _ hb'] at this
      exact this
    refine ⟨?_, ?_⟩
    · rintro ⟨b, f⟩ hu ⟨b', f'⟩ hv
      have hb : b ∈ L.map (LinearMap.fst ℝ B B) := ⟨_, hu, rfl⟩
      have hb' : b' ∈ L.map (LinearMap.fst ℝ B B) := ⟨_, hv, rfl⟩
      have h1 := diff hu (hφ b hb) (by rw [← heq]; exact hb')
      have h2 := diff hv (hφ b' hb') (by rw [← heq]; exact hb)
      have h3 := diff hu (hφ b hb) (by rw [← heq]; exact hIP _ hb')
      have h4 := diff hv (hφ b' hb') (by rw [← heq]; exact hIP _ hb)
      constructor
      · rw [mJ]
        simp only
        rw [real_inner_comm f' b, h1, h2, hsym b hb b' hb']
        ring
      · rw [mK]
        simp only
        rw [hsk, real_inner_comm f' (I₀ b), h3, h4, hKs b hb b' hb']
        ring
    · rw [← heq] at hperp
      omega
