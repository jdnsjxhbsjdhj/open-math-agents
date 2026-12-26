import OMAStatements.S_mo_313014
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_313014
open scoped Topology Topology.Homotopy unitInterval

section alg
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

lemma curv_eq (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L) (u v : Fin 4 → ℂ) :
    curv d A u v = (u 0 * v 1 - u 1 * v 0) • F d A 0 1 + (u 2 * v 3 - u 3 * v 2) • F d A 2 3
      + (u 0 * v 2 - u 2 * v 0) • F d A 0 2 + (u 3 * v 1 - u 1 * v 3) • F d A 3 1
      + (u 0 * v 3 - u 3 * v 0) • F d A 0 3 + (u 1 * v 2 - u 2 * v 1) • F d A 1 2 := by
  have h10 := (lie_skew (A 1) (A 0)).symm
  have h20 := (lie_skew (A 2) (A 0)).symm
  have h30 := (lie_skew (A 3) (A 0)).symm
  have h21 := (lie_skew (A 2) (A 1)).symm
  have h13 := (lie_skew (A 1) (A 3)).symm
  have h32 := (lie_skew (A 3) (A 2)).symm
  simp only [curv, F, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, lie_add, add_lie, smul_lie, lie_smul, lie_self, h10, h20, h30, h21, h13, h32]
  module

lemma curv_tw (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L) (z : ℂ) :
    curv d A (twU z) (twV z) = (-2 * Complex.I * z) • (F d A 0 1 + F d A 2 3)
      + (1 + z ^ 2) • (F d A 0 2 + F d A 3 1)
      + (Complex.I * (1 - z ^ 2)) • (F d A 0 3 + F d A 1 2) := by
  have hI := Complex.I_sq
  rw [curv_eq]
  have e1 : twU z 0 * twV z 1 - twU z 1 * twV z 0 = -2 * Complex.I * z := by
    simp [twU, twV]; ring
  have e2 : twU z 2 * twV z 3 - twU z 3 * twV z 2 = -2 * Complex.I * z := by
    simp [twU, twV]; ring
  have e3 : twU z 0 * twV z 2 - twU z 2 * twV z 0 = 1 + z ^ 2 := by
    simp [twU, twV]; ring
  have e4 : twU z 3 * twV z 1 - twU z 1 * twV z 3 = 1 + z ^ 2 := by
    simp only [twU, twV, Matrix.cons_val]; linear_combination (-1 - z ^ 2) * hI
  have e5 : twU z 0 * twV z 3 - twU z 3 * twV z 0 = Complex.I * (1 - z ^ 2) := by
    simp [twU, twV]; ring
  have e6 : twU z 1 * twV z 2 - twU z 2 * twV z 1 = Complex.I * (1 - z ^ 2) := by
    simp [twU, twV]; ring
  rw [e1, e2, e3, e4, e5, e6]
  module

lemma asd_curv (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L) (h : IsASD d A) (z : ℂ) :
    curv d A (twU z) (twV z) = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [curv_tw, h1, h2, h3]; simp

lemma three (d : Fin 4 → L →ₗ[ℂ] L) (A : Fin 4 → L) (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : curv d A (twU a) (twV a) = 0) (hb : curv d A (twU b) (twV b) = 0)
    (hc : curv d A (twU c) (twV c) = 0) : IsASD d A := by
  rw [curv_tw] at ha hb hc
  unfold IsASD
  generalize F d A 0 1 + F d A 2 3 = P at *
  generalize F d A 0 2 + F d A 3 1 = Q at *
  generalize F d A 0 3 + F d A 1 2 = R at *
  have h1 : (a - b) • ((-2 * Complex.I) • P + (a + b) • (Q - Complex.I • R)) = 0 := by
    linear_combination (norm := module) ha - hb
  have h2 : (a - c) • ((-2 * Complex.I) • P + (a + c) • (Q - Complex.I • R)) = 0 := by
    linear_combination (norm := module) ha - hc
  have h1' := (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hab)
  have h2' := (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hac)
  have h3 : (b - c) • (Q - Complex.I • R) = 0 := by
    linear_combination (norm := module) h1' - h2'
  have h3' := (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hbc)
  rw [h3', smul_zero, add_zero] at h1'
  have hP : P = 0 := (smul_eq_zero.mp h1').resolve_left (by simp)
  subst hP
  have h4 : (2 : ℂ) • Q = 0 := by
    linear_combination (norm := module) ha + (1 - a ^ 2) • h3'
  have hQ : Q = 0 := (smul_eq_zero.mp h4).resolve_left (by simp)
  subst hQ
  have hR : R = 0 := by simpa using h3'
  exact ⟨rfl, rfl, hR⟩

end alg

section top
variable {G : Type} [TopologicalSpace G] (x : G)

def e3 : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
def il (t : I^ (Fin 3)) : I^ (Fin 2) := fun i => t (e3 (Sum.inl i))
def ir (t : I^ (Fin 3)) : I^ (Fin 1) := fun i => t (e3 (Sum.inr i))
def jn (a : I^ (Fin 2)) (b : I^ (Fin 1)) : I^ (Fin 3) :=
  fun k => Sum.elim a b (e3.symm k)

lemma il_jn (a b) : il (jn a b) = a := by
  funext i; simp only [il, jn, Equiv.symm_apply_apply, Sum.elim_inl]
lemma ir_jn (a b) : ir (jn a b) = b := by
  funext i; simp only [ir, jn, Equiv.symm_apply_apply, Sum.elim_inr]
lemma cil : Continuous il := by unfold il; fun_prop
lemma cir : Continuous ir := by unfold ir; fun_prop
lemma cjn : Continuous (fun p : (I^ (Fin 2)) × (I^ (Fin 1)) => jn p.1 p.2) := by
  refine continuous_pi fun k => ?_
  obtain ⟨k, rfl⟩ := e3.surjective k
  rcases k with k | k <;> simp only [jn, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;>
    fun_prop

lemma bd_iff (t : I^ (Fin 3)) :
    t ∈ Cube.boundary (Fin 3) ↔ il t ∈ Cube.boundary (Fin 2) ∨ ir t ∈ Cube.boundary (Fin 1) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := e3.surjective k
    rcases k with k | k
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, hk⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨e3 (Sum.inl k), hk⟩
    · exact ⟨e3 (Sum.inr k), hk⟩

noncomputable def E : Ω^ (Fin 2) (Ω^ (Fin 1) G x) GenLoop.const ≃ₜ Ω^ (Fin 3) G x :=
  (GenLoop.genLoopGenLoopEquiv x).trans (GenLoop.congr x e3)

lemma E_apply (p : Ω^ (Fin 2) (Ω^ (Fin 1) G x) GenLoop.const) (t) :
    E x p t = p (il t) (ir t) := rfl

lemma E_jn (p : Ω^ (Fin 2) (Ω^ (Fin 1) G x) GenLoop.const) (a b) :
    E x p (jn a b) = p a b := by rw [E_apply, il_jn, ir_jn]

lemma hom_iff (p q : Ω^ (Fin 2) (Ω^ (Fin 1) G x) GenLoop.const) :
    GenLoop.Homotopic p q ↔ GenLoop.Homotopic (E x p) (E x q) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨⟨⟨fun s => H (s.1, il s.2) (ir s.2), ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · have h1 : Continuous fun s : I × (I^ (Fin 3)) => H (s.1, il s.2) :=
        H.continuous.comp (continuous_fst.prodMk (cil.comp continuous_snd))
      have h2 : Continuous fun s : I × (I^ (Fin 3)) => ir s.2 := cir.comp continuous_snd
      exact h1.eval h2
    · intro t
      exact congrArg (fun g : Ω^ (Fin 1) G x => g (ir t)) (H.apply_zero (il t))
    · intro t
      exact congrArg (fun g : Ω^ (Fin 1) G x => g (ir t)) (H.apply_one (il t))
    · intro s t ht
      change H (s, il t) (ir t) = p (il t) (ir t)
      rcases (bd_iff t).1 ht with h | h
      · exact congrArg (fun g : Ω^ (Fin 1) G x => g (ir t)) (H.eq_fst s h)
      · rw [GenLoop.boundary _ _ h, GenLoop.boundary _ _ h]
  · rintro ⟨H⟩
    have hb : ∀ (s : I) (a) (b), b ∈ Cube.boundary (Fin 1) → H (s, jn a b) = x := by
      intro s a b hb
      have hm : jn a b ∈ Cube.boundary (Fin 3) := (bd_iff _).2 (Or.inr (by rwa [ir_jn]))
      exact (H.eq_fst s hm).trans ((E x p).2 _ hm)
    have hc : Continuous fun r : (I × (I^ (Fin 2))) × (I^ (Fin 1)) => H (r.1.1, jn r.1.2 r.2) :=
      H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (cjn.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    refine ⟨⟨⟨⟨fun s => ⟨⟨fun b => H (s.1, jn s.2 b), ?_⟩, fun b h => hb _ _ _ h⟩, ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · exact hc.comp (continuous_const.prodMk continuous_id)
    · exact Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hc) _
    · intro a
      refine GenLoop.ext _ _ fun b => ?_
      exact (H.apply_zero (jn a b)).trans (E_jn x p a b)
    · intro a
      refine GenLoop.ext _ _ fun b => ?_
      exact (H.apply_one (jn a b)).trans (E_jn x q a b)
    · intro s a ha
      refine GenLoop.ext _ _ fun b => ?_
      exact (H.eq_fst s ((bd_iff _).2 (Or.inl (by rwa [il_jn])))).trans (E_jn x p a b)

lemma E_trans (p q : Ω^ (Fin 2) (Ω^ (Fin 1) G x) GenLoop.const) :
    E x (GenLoop.transAt 0 p q) = GenLoop.transAt 0 (E x p) (E x q) := by
  have hl : ∀ (t : I^ (Fin 3)) (r : I), il (Function.update t 0 r) = Function.update (il t) 0 r := by
    intro t r; funext i; fin_cases i <;> rfl
  have hr : ∀ (t : I^ (Fin 3)) (r : I), ir (Function.update t 0 r) = ir t := by
    intro t r; funext i; fin_cases i; rfl
  have h0 : ∀ t : I^ (Fin 3), il t 0 = t 0 := fun t => rfl
  refine GenLoop.ext _ _ fun t => ?_
  rw [E_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy, h0]
  split_ifs
  · rw [E_apply, hl, hr]
  · rw [E_apply, hl, hr]

noncomputable def EE : π_ 2 (Ω^ (Fin 1) G x) GenLoop.const ≃* π_ 3 G x where
  toEquiv := Quotient.congr (E x).toEquiv (hom_iff x)
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    have h1 := HomotopyGroup.mul_spec (i := (0 : Fin 2)) (p := p) (q := q)
    have h2 := HomotopyGroup.mul_spec (i := (0 : Fin 3)) (p := E x p) (q := E x q)
    refine (congrArg (Quotient.congr (E x).toEquiv (hom_iff x)) h1).trans (Eq.trans ?_ h2.symm)
    exact congrArg (Quotient.mk _) (E_trans x q p)

end top
end OMA_Helpers

open OMA_Helpers OMA.S_mo_313014 in
theorem OMA.solution : type_of% @OMA.S_mo_313014.main := by
  refine ⟨fun L _ _ d A => ⟨⟨asd_curv d A, fun h => ?_⟩, three d A⟩, ?_, fun G _ _ _ => ⟨EE 1⟩⟩
  · exact three d A 0 1 2 (by norm_num) (by norm_num) (by norm_num) (h _) (h _) (h _)
  · intro L _ _ ι M _ _ φ d d' A hinj hd
    have hF : ∀ s i j, φ s (F d A i j) = F (d' s) (fun i => φ s (A i)) i j := by
      intro s i j
      simp only [F, map_add, map_sub, LieHom.map_lie, hd]
    constructor
    · rintro ⟨h1, h2, h3⟩ s
      refine ⟨?_, ?_, ?_⟩
      · rw [← hF, ← hF, ← map_add, h1, map_zero]
      · rw [← hF, ← hF, ← map_add, h2, map_zero]
      · rw [← hF, ← hF, ← map_add, h3, map_zero]
    · intro h
      refine ⟨hinj _ fun s => ?_, hinj _ fun s => ?_, hinj _ fun s => ?_⟩
      · rw [map_add, hF, hF]; exact (h s).1
      · rw [map_add, hF, hF]; exact (h s).2.1
      · rw [map_add, hF, hF]; exact (h s).2.2
