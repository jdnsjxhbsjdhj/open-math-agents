import OMAStatements.S_mo_327832
import Mathlib

-- Credit: @bigdegenenergy

open Module OMA.S_mo_327832

theorem OMA.solution : type_of% @OMA.S_mo_327832.main := by
  intro A _ _ B p hskew hder
  have hX : ∀ a b, X B p a b = p (B a b) := fun a b => rfl
  have hXs : ∀ a b, X B p a b = - X B p b a := by
    intro a b; rw [hX, hX, hskew a b, map_neg]
  have hJ : ∀ a b c, jac B p a b c = commutator B p a b c + X B p c (B a b) := by
    intro a b c
    simp only [jac, OMA.S_mo_327832.commutator, hX, LinearMap.comp_apply, LinearMap.sub_apply,
      AlgHom.toLinearMap_apply, map_add, map_sub]
    rw [hskew c a, map_neg, map_neg]; ring
  have h3 : IsThreeForm (jac B p) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c; simp only [jac]; congr 1; abel
    · intro a b c; simp only [jac]
      rw [show B a c = -B c a from hskew a c, show B c b = -B b c from hskew c b,
        show B b a = -B a b from hskew b a]
      simp only [map_neg, map_add, LinearMap.neg_apply]; ring
    · intro a b c d; simp only [jac, map_add, LinearMap.add_apply]; ring
    · intro a b t c; simp only [jac, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hder3 : ∀ a b c d, jac B p a b (c*d) = p c * jac B p a b d + p d * jac B p a b c := by
    intro a b c d
    have key : B a (B b (c*d)) + B b (B (c*d) a) + B (c*d) (B a b)
        = c * (B a (B b d) + B b (B d a) + B d (B a b))
          + d * (B a (B b c) + B b (B c a) + B c (B a b)) := by
      rw [hder b c d, map_add, hder a c (B b d), hder a d (B b c), hskew (c*d) a, map_neg,
        hder a c d, map_add, hder b c (B a d), hder b d (B a c),
        hskew (c*d) (B a b), hder (B a b) c d, hskew d a, hskew c a, map_neg, map_neg,
        hskew d (B a b), hskew c (B a b)]
      ring
    simp only [jac]
    rw [key, map_add, map_mul, map_mul]
  have hsurj := (X B p).surjective_rangeRestrict
  have hg : ∀ a a', (X B p).rangeRestrict a = (X B p).rangeRestrict a' ↔ X B p a = X B p a' := by
    intro a a'
    rw [Subtype.ext_iff]; rfl
  refine ⟨?_, ?_, h3, hder3, ?_⟩
  · intro a v
    constructor
    · intro h
      ext b
      have := h b
      rw [hXs b a] at this
      linarith
    · rintro rfl b
      rw [hXs b a]; ring
  · intro a b c
    simp only [hX]; rw [hder, map_add, map_mul, map_mul]
  -- the main equivalence
  have hjac0 : ∀ a b, jac B p a b 0 = 0 := by
    intro a b
    have := h3.2.2.2 a b 0 0
    simpa using this
  have WDiff : (∀ a b c, X B p c = 0 → commutator B p a b c = 0) →
      ∀ a a' b b' c c', X B p a = X B p a' → X B p b = X B p b' → X B p c = X B p c' →
        jac B p a b c = jac B p a' b' c' := by
    intro WD
    have L3 : ∀ a b c c', X B p c = X B p c' → jac B p a b c = jac B p a b c' := by
      intro a b c c' hc
      have e : jac B p a b c = jac B p a b c' + jac B p a b (c - c') := by
        rw [← h3.2.2.1]; congr 1; abel
      have hz : X B p (c - c') = 0 := by rw [map_sub, hc, sub_self]
      rw [e, hJ a b (c - c'), WD a b _ hz, hz]
      simp
    intro a a' b b' c c' ha hb hc
    rw [L3 a b c c' hc, ← h3.1 c' a b, L3 c' a b b' hb, ← h3.1 b' c' a,
      L3 b' c' a a' ha, h3.1 a' b' c']
  constructor
  · rintro ⟨w, ⟨hw3, hw⟩, _⟩
    have WD : ∀ a b c, X B p c = 0 → commutator B p a b c = 0 := by
      intro a b c hc
      have h0 : (X B p).rangeRestrict c = (X B p).rangeRestrict 0 := by
        rw [hg, hc, map_zero]
      have hj : jac B p a b c = 0 := by
        rw [← hw, h0, hw, hjac0]
      rw [hJ, hc] at hj
      simpa using hj
    intro a b n h
    let T : A →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun i => (X B p).flip (h i))
    let y : Fin n → ℝ := fun i => commutator B p a b (h i)
    have hT : ∀ f i, T f i = X B p f (h i) := fun f i => rfl
    suffices hy : y ∈ LinearMap.range T by
      obtain ⟨f, hf⟩ := hy
      exact ⟨f, fun i => by rw [← hT, hf]⟩
    by_contra hy
    obtain ⟨φ, hφy, hle⟩ := Submodule.exists_le_ker_of_notMem hy
    let lam : Fin n → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
    have hφ : ∀ z, φ z = ∑ i, z i * lam i := by
      intro z
      rw [LinearMap.pi_apply_eq_sum_univ φ z]
      simp [lam, smul_eq_mul]
    have hTf : ∀ f, φ (T f) = 0 := fun f =>
      LinearMap.mem_ker.mp (hle (LinearMap.mem_range_self T f))
    let c : A := ∑ i, lam i • h i
    have hXc : X B p c = 0 := by
      ext f
      have h1 := hTf f
      rw [hφ] at h1
      simp only [c, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      calc ∑ i, lam i * X B p (h i) f = - ∑ i, T f i * lam i := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hT, hXs f (h i)]; ring
        _ = 0 := by rw [h1, neg_zero]
    have hc := WD a b c hXc
    simp only [c, map_sum, map_smul, smul_eq_mul] at hc
    apply hφy
    rw [hφ]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y]; ring
  · intro H
    have WD : ∀ a b c, X B p c = 0 → commutator B p a b c = 0 := by
      intro a b c hc
      obtain ⟨f, hf⟩ := H a b 1 (fun _ => c)
      have := hf 0
      rw [hXs f c, hc] at this
      simpa using this.symm
    have hwd := WDiff WD
    let s : (LinearMap.range (X B p)) → A := fun x => (hsurj x).choose
    have hs : ∀ x, (X B p).rangeRestrict (s x) = x := fun x => (hsurj x).choose_spec
    have hsX : ∀ a, X B p (s ((X B p).rangeRestrict a)) = X B p a := fun a =>
      (hg _ _).mp (hs _)
    let w : (LinearMap.range (X B p)) → (LinearMap.range (X B p)) →
        (LinearMap.range (X B p)) → ℝ := fun x y z => jac B p (s x) (s y) (s z)
    have hwp : ∀ a b c, w ((X B p).rangeRestrict a) ((X B p).rangeRestrict b)
        ((X B p).rangeRestrict c) = jac B p a b c := by
      intro a b c
      exact hwd _ _ _ _ _ _ (hsX a) (hsX b) (hsX c)
    refine ⟨w, ⟨⟨?_, ?_, ?_, ?_⟩, hwp⟩, ?_⟩
    · intro x y z; exact h3.1 _ _ _
    · intro x y z; exact h3.2.1 _ _ _
    · intro x y z z'
      show jac B p (s x) (s y) (s (z + z')) = _
      rw [hwd (s x) (s x) (s y) (s y) (s (z + z')) (s z + s z') rfl rfl ?_, h3.2.2.1]
      rw [← hg, hs, map_add, hs, hs]
    · intro x y t z
      show jac B p (s x) (s y) (s (t • z)) = _
      rw [hwd (s x) (s x) (s y) (s y) (s (t • z)) (t • s z) rfl rfl ?_, h3.2.2.2]
      rw [← hg, hs, map_smul, hs]
    · rintro w' ⟨_, hw'⟩
      funext x y z
      obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      obtain ⟨c, rfl⟩ := hsurj z
      rw [hw', hwp]
