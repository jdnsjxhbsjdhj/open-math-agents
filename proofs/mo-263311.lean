import OMAStatements.S_mo_263311
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_263311

variable {k F A : Type} [Field k] [Field F] [CommRing A] [Algebra k A] [Algebra F A] {n : ℕ}

lemma map_extend (φ : Matrix (Fin n) (Fin n) F) (U W : Submodule F (Fin n → F))
    (h : ∀ w ∈ U, φ.mulVec w ∈ W) (v : Fin n → A) (hv : v ∈ extend A U) :
    (φ.map (algebraMap F A)).mulVec v ∈ extend A W := by
  have : extend A U ≤ (extend A W).comap (φ.map (algebraMap F A)).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.subset_span ⟨φ.mulVec w, h w hw, ?_⟩
    funext i
    exact RingHom.map_mulVec (algebraMap F A) φ w i
  exact this hv

lemma pow_zero_on (φ : Matrix (Fin n) (Fin n) F) (V : Flag F n)
    (h : ∀ j, ∀ w ∈ V.V (j + 1), φ.mulVec w ∈ V.V j)
    (x : Matrix (Fin n) (Fin n) A) (hx : x ∈ parabolic A V) :
    ∀ j, ∀ v ∈ extend A (V.V j), ((φ.map (algebraMap F A) * x) ^ j).mulVec v = 0 := by
  intro j
  induction j with
  | zero =>
    intro v hv
    have h0 : extend A (V.V 0) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [V.bot] at hw
      have hw0 : w = 0 := by simpa using hw
      subst hw0
      simp only [Pi.zero_apply, map_zero]
      exact Submodule.zero_mem _
    have := (Submodule.mem_bot A).1 (h0 hv)
    simp [this]
  | succ j ih =>
    intro v hv
    rw [pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ih _ (map_extend φ _ _ (h j) _ (hx _ _ hv))

lemma extend_top : extend A (⊤ : Submodule F (Fin n → F)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun A (Fin n)).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, trivial, ?_⟩
  funext l
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl]

lemma nilp (φ : Matrix (Fin n) (Fin n) F) (V : Flag F n)
    (h : ∀ j, ∀ w ∈ V.V (j + 1), φ.mulVec w ∈ V.V j)
    (x : Matrix (Fin n) (Fin n) A) (hx : x ∈ parabolic A V) :
    IsNilpotent (φ.map (algebraMap F A) * x) := by
  obtain ⟨N, hN⟩ := V.top
  refine ⟨N, ?_⟩
  apply Matrix.mulVec_injective
  funext v
  rw [pow_zero_on φ V h x hx N v (by rw [hN, extend_top]; trivial), Matrix.zero_mulVec]

lemma conormal_eq [Nontrivial A] [IsReduced A] (R : A →ₗ[k] k)
    (hR : ∀ x : A, (∀ y, R (y * x) = 0) → x = 0)
    (O : Set (Matrix (Fin n) (Fin n) A)) (V : Flag F n) :
    conormal R O V = {φ | φ ∈ higgs R O ∧ ∀ j, ∀ w ∈ V.V (j + 1), φ.mulVec w ∈ V.V j} := by
  ext φ
  refine and_congr_right fun _ => ⟨fun h j w hw => ?_, fun h x hx => ?_⟩
  · by_contra hc
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hc
    apply hf
    let l : Fin n → F := fun i => f (Pi.single i 1)
    have hl : ∀ v, f v = l ⬝ᵥ v := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      simp only [dotProduct, l, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 2
      funext m
      simp [Pi.single_apply, eq_comm]
    apply (algebraMap F A).injective
    rw [map_zero]
    apply hR
    intro a
    have key := h (Matrix.vecMulVec (a • (algebraMap F A ∘ w)) (algebraMap F A ∘ l)) ?_
    · unfold pairing at key
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_comm] at key
      have e : (φ.map (algebraMap F A)).mulVec (algebraMap F A ∘ w)
          = algebraMap F A ∘ (φ.mulVec w) := by
        funext i
        exact (RingHom.map_mulVec (algebraMap F A) φ w i).symm
      rw [e, ← RingHom.map_dotProduct, ← hl, smul_eq_mul] at key
      exact key
    · intro i v hv
      rw [Matrix.vecMulVec_mulVec]
      rcases Nat.lt_or_ge j i with hi | hi
      · have hm : (algebraMap F A ∘ w) ∈ extend A (V.V i) :=
          Submodule.subset_span ⟨w, V.mono hi hw, rfl⟩
        have := Submodule.smul_mem _ ((algebraMap F A ∘ l) ⬝ᵥ v) (Submodule.smul_mem _ a hm)
        convert this using 1
        try (funext m; simp [mul_comm])
      · have hz : (algebraMap F A ∘ l) ⬝ᵥ v = 0 := by
          refine Submodule.span_induction (p := fun v _ => (algebraMap F A ∘ l) ⬝ᵥ v = 0)
            ?_ (by simp) (fun a b _ _ ha hb => by rw [dotProduct_add, ha, hb, add_zero])
            (fun c a _ ha => by rw [dotProduct_smul, ha, smul_zero]) hv
          rintro _ ⟨u, hu, rfl⟩
          have h1 : f u = 0 := hle (V.mono hi hu)
          have h2 := RingHom.map_dotProduct (algebraMap F A) l u
          rw [← hl, h1, map_zero] at h2
          exact h2.symm
        rw [hz]
        simp
  · unfold pairing
    rw [(Matrix.isNilpotent_trace_of_isNilpotent (nilp φ V h x hx)).eq_zero, map_zero]

lemma nilp_field (φ : Matrix (Fin n) (Fin n) F) (V : Flag F n)
    (h : ∀ j, ∀ w ∈ V.V (j + 1), φ.mulVec w ∈ V.V j) : IsNilpotent φ := by
  have := nilp (A := F) φ V h 1 (fun j w hw => by simpa using hw)
  simpa using this

def kerFlag (φ : Matrix (Fin n) (Fin n) F) (h : IsNilpotent φ) : Flag F n where
  V j := LinearMap.ker (φ ^ j).mulVecLin
  mono := by
    refine monotone_nat_of_le_succ fun j w hw => ?_
    have hw' : (φ ^ j).mulVec w = 0 := hw
    change (φ ^ (j + 1)).mulVec w = 0
    rw [pow_succ', ← Matrix.mulVec_mulVec, hw', Matrix.mulVec_zero]
  bot := by
    rw [eq_bot_iff]
    intro w hw
    have hw' : (φ ^ 0).mulVec w = 0 := hw
    simpa using hw'
  top := by
    obtain ⟨N, hN⟩ := h
    refine ⟨N, ?_⟩
    rw [hN]
    simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_263311 in
theorem OMA.solution : type_of% @OMA.S_mo_263311.main := by
  intro k F A _ _ _ _ _ _ _ R hR n O
  have h3 : ∀ φ : Matrix (Fin n) (Fin n) F, φ ∈ higgs R O → IsNilpotent φ →
      ∃ V : Flag F n, (∀ j, V.V j = LinearMap.ker (φ ^ j).mulVecLin) ∧ φ ∈ conormal R O V := by
    intro φ hφ hn
    refine ⟨kerFlag φ hn, fun _ => rfl, ?_⟩
    rw [conormal_eq R hR]
    refine ⟨hφ, fun j w hw => ?_⟩
    have hw' : (φ ^ (j + 1)).mulVec w = 0 := hw
    change (φ ^ j).mulVec (φ.mulVec w) = 0
    rw [Matrix.mulVec_mulVec, ← pow_succ, hw']
  refine ⟨conormal_eq R hR O, ?_, h3⟩
  ext φ
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hφ, hn⟩
    obtain ⟨V, _, hV⟩ := h3 φ hφ hn
    exact ⟨V, hV⟩
  · rintro ⟨V, hV⟩
    rw [conormal_eq R hR] at hV
    exact ⟨hV.1, nilp_field φ V hV.2⟩
