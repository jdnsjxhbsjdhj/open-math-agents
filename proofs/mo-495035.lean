import OMAStatements.S_mo_495035
import Mathlib

namespace Aux495035
open OMA.S_mo_495035 MvPolynomial

/-! ### The curves on the quadric cone -/

/-- `P(u, v, s)`: the equation of the curve of degree `δ` in the coordinates of the cone -/
noncomputable def eqn (δ : ℕ) (c : ℂ) : MvPolynomial (Fin 3) ℂ :=
  if δ = 1 then X 0 - C c * X 1 else X 1 ^ (δ - 2) * X 2 - X 0 ^ δ - C c * X 1 ^ δ

def wt : Fin 3 → ℕ := ![1, 1, 2]

lemma eqn_wh {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) : IsWeightedHomogeneous wt (eqn δ c) δ := by
  have h0 : IsWeightedHomogeneous wt (X 0 : MvPolynomial (Fin 3) ℂ) 1 := isWeightedHomogeneous_X ℂ wt 0
  have h1 : IsWeightedHomogeneous wt (X 1 : MvPolynomial (Fin 3) ℂ) 1 := isWeightedHomogeneous_X ℂ wt 1
  have h2 : IsWeightedHomogeneous wt (X 2 : MvPolynomial (Fin 3) ℂ) 2 := isWeightedHomogeneous_X ℂ wt 2
  have hc : IsWeightedHomogeneous wt (C c : MvPolynomial (Fin 3) ℂ) 0 := isWeightedHomogeneous_C wt c
  unfold eqn
  split_ifs with h
  · rw [h]
    have := hc.mul h1
    rw [zero_add] at this
    exact (weightedHomogeneousSubmodule ℂ wt 1).sub_mem h0 this
  · have a1 := (h1.pow (δ - 2)).mul h2
    have a2 := h0.pow δ
    have a3 := hc.mul (h1.pow δ)
    rw [smul_eq_mul, mul_one] at a1 a2 a3
    rw [show δ - 2 + 2 = δ by omega] at a1
    rw [zero_add] at a3
    exact (weightedHomogeneousSubmodule ℂ wt δ).sub_mem
      ((weightedHomogeneousSubmodule ℂ wt δ).sub_mem a1 a2) a3

/-- the parametrization `(v², uv, u², s)` of the cone -/
noncomputable def th : Fin 4 → MvPolynomial (Fin 3) ℂ := ![X 1 ^ 2, X 0 * X 1, X 0 ^ 2, X 2]

/-- weighted homogeneous polynomials of even degree come from homogeneous polynomials on the cone -/
lemma descend (P : MvPolynomial (Fin 3) ℂ) (e : ℕ) (hP : IsWeightedHomogeneous wt P (2 * e)) :
    ∃ F : MvPolynomial (Fin 4) ℂ, F.IsHomogeneous e ∧ aeval th F = P := by
  let m : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 4) ℂ := fun a =>
    X 0 ^ (a 1 / 2) * X 1 ^ (a 0 % 2) * X 2 ^ (a 0 / 2) * X 3 ^ (a 2)
  have key : ∀ a ∈ P.support, a 0 + a 1 + 2 * a 2 = 2 * e := by
    intro a ha
    have := hP (mem_support_iff.1 ha)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
    simp [wt] at this
    omega
  refine ⟨∑ a ∈ P.support, C (P.coeff a) * m a, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun a ha => ?_
    have h := key a ha
    have h1 : (m a).IsHomogeneous (a 1 / 2 + a 0 % 2 + a 0 / 2 + a 2) :=
      ((((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
        (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _))
    have h2 := (isHomogeneous_C (Fin 4) (P.coeff a)).mul h1
    rwa [show 0 + (a 1 / 2 + a 0 % 2 + a 0 / 2 + a 2) = e by omega] at h2
  · rw [map_sum]
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h := key a ha
    rw [map_mul, algHom_C, monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    simp only [m, map_mul, map_pow, aeval_X, th, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have e0 : (X 0 : MvPolynomial (Fin 3) ℂ) ^ (a 0) = X 0 ^ (a 0 % 2) * (X 0 ^ 2) ^ (a 0 / 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have e1 : (X 1 : MvPolynomial (Fin 3) ℂ) ^ (a 1) = (X 1 ^ 2) ^ (a 1 / 2) * X 1 ^ (a 0 % 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [e0, e1, mul_pow]
    ring

lemma ev_th (F : MvPolynomial (Fin 4) ℂ) (z : Fin 3 → ℂ) :
    eval ![z 1 ^ 2, z 0 * z 1, z 0 ^ 2, z 2] F = eval z (aeval th F) := by
  have : (eval z).comp (aeval th : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] _).toRingHom =
      eval ![z 1 ^ 2, z 0 * z 1, z 0 ^ 2, z 2] := by
    refine ringHom_ext (fun r => by simp) fun i => ?_
    fin_cases i <;> simp [th]
  exact (RingHom.congr_fun this F).symm

lemma cone_param {y : Fin 4 → ℂ} (h : y 0 * y 2 = y 1 ^ 2) :
    ∃ u v : ℂ, y = ![v ^ 2, u * v, u ^ 2, y 3] := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (y 0) (n := 2) (by norm_num)
  by_cases h0 : v = 0
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (y 2) (n := 2) (by norm_num)
    have hy0 : y 0 = 0 := by rw [← hv, h0]; norm_num
    have hy1 : y 1 = 0 := by
      rw [hy0, zero_mul] at h
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h.symm
    refine ⟨u, v, ?_⟩
    funext i; fin_cases i
    · exact hv.symm
    · simp [h0, hy1]
    · exact hu.symm
    · rfl
  · refine ⟨y 1 / v, v, ?_⟩
    funext i; fin_cases i
    · exact hv.symm
    · simp [h0]
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [div_pow, hv, ← h, mul_div_cancel_left₀]
      rw [← hv]; exact pow_ne_zero 2 h0
    · rfl

/-- the homogeneous parametrization of the curve -/
noncomputable def ch (δ : ℕ) (c u v : ℂ) : Fin 4 → ℂ :=
  if δ = 1 then ![v, c * v, c ^ 2 * v, u]
  else ![v ^ δ, u * v ^ (δ - 1), u ^ 2 * v ^ (δ - 2), u ^ δ + c * v ^ δ]

/-- the affine cone over the curve -/
def cone (δ : ℕ) (c : ℂ) : Set (Fin 4 → ℂ) := {y | ∃ u v, y = ch δ c u v}

lemma ch_hom {δ : ℕ} (hδ : 1 ≤ δ) (c μ u v : ℂ) : ch δ c (μ * u) (μ * v) = μ ^ δ • ch δ c u v := by
  unfold ch
  split_ifs with h
  · subst h
    funext i; fin_cases i <;> simp <;> ring
  · obtain ⟨m, rfl⟩ : ∃ m, δ = m + 2 := ⟨δ - 2, by omega⟩
    funext i; fin_cases i <;> simp <;> ring

lemma cone_smul {δ : ℕ} (hδ : 1 ≤ δ) {c : ℂ} (a : ℂ) {y : Fin 4 → ℂ} (hy : y ∈ cone δ c) :
    a • y ∈ cone δ c := by
  obtain ⟨u, v, rfl⟩ := hy
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq a (n := δ) (by omega)
  exact ⟨μ * u, μ * v, by rw [ch_hom hδ, hμ]⟩

/-- the curve is cut out on the quadric cone by its equation -/
lemma cone_iff {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) {F : MvPolynomial (Fin 4) ℂ}
    (hF : aeval th F = eqn δ c ^ 2) (y : Fin 4 → ℂ) :
    y ∈ cone δ c ↔ y 0 * y 2 = y 1 ^ 2 ∧ eval y F = 0 := by
  have hev : ∀ u v s : ℂ, eval ![v ^ 2, u * v, u ^ 2, s] F = 0 ↔ eval ![u, v, s] (eqn δ c) = 0 := by
    intro u v s
    have := ev_th F ![u, v, s]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    rw [this, hF, map_pow, pow_eq_zero_iff two_ne_zero]
  constructor
  · rintro ⟨u, v, rfl⟩
    by_cases h : δ = 1
    · subst h
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq v (n := 2) (by norm_num)
      have e : ch 1 c u v = ![w ^ 2, c * w * w, (c * w) ^ 2, u] := by
        unfold ch
        rw [if_pos rfl, ← hw]
        funext i; fin_cases i <;> simp <;> ring
      rw [e, hev]
      refine ⟨by simp; ring, by simp [eqn]⟩
    · obtain ⟨m, rfl⟩ : ∃ m, δ = m + 2 := ⟨δ - 2, by omega⟩
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq v (n := 2) (by norm_num)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v ^ m) (n := 2) (by norm_num)
      have e : ch (m + 2) c u v = ![(v * z) ^ 2, (u * z) * (v * z), (u * z) ^ 2,
          u ^ (m + 2) + c * v ^ (m + 2)] := by
        unfold ch
        rw [if_neg h]
        funext i; fin_cases i
        · simp [mul_pow, hz]; ring
        · simp
          have : u * z * (v * z) = u * v * z ^ 2 := by ring
          rw [this, hz]; ring
        · simp [mul_pow, hz]
        · simp
      rw [e, hev]
      refine ⟨by simp; ring, ?_⟩
      have hzm : (z ^ (m + 2)) = z ^ m * v ^ m := by rw [pow_add, hz]
      simp only [eqn, if_neg h, map_sub, map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_pow, hzm, Nat.add_sub_cancel]
      ring
  · rintro ⟨h1, h2⟩
    obtain ⟨u, v, hy⟩ := cone_param h1
    rw [hy, hev] at h2
    by_cases h : δ = 1
    · subst h
      simp only [eqn, if_true, map_sub, map_mul, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h2
      have hu : u = c * v := sub_eq_zero.1 h2
      refine ⟨y 3, v ^ 2, ?_⟩
      rw [hy, hu]
      unfold ch
      rw [if_pos rfl]
      funext i; fin_cases i <;> simp <;> ring
    · obtain ⟨m, rfl⟩ : ∃ m, δ = m + 2 := ⟨δ - 2, by omega⟩
      simp only [eqn, if_neg h, map_sub, map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Nat.add_sub_cancel] at h2
      by_cases hv : v = 0
      · subst hv
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have h3 : y 3 = u ^ 2 := by
            have : y 3 - u ^ 2 = 0 := by simpa using h2
            exact sub_eq_zero.1 this
          refine ⟨u, 0, ?_⟩
          rw [hy]
          unfold ch
          rw [if_neg h]
          funext i; fin_cases i <;> simp [h3]
        · have hu : u = 0 := by
            simpa [hm.ne'] using h2
          subst hu
          obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (y 3) (n := m + 2) (by omega)
          refine ⟨w, 0, ?_⟩
          rw [hy]
          unfold ch
          rw [if_neg h]
          funext i; fin_cases i <;> simp [hw, hm.ne']
      · have hs : y 3 = v ^ 2 * ((u / v) ^ (m + 2) + c) := by
          have hvm := pow_ne_zero m hv
          have h4 : v ^ m * y 3 = u ^ (m + 2) + c * v ^ (m + 2) := by linear_combination h2
          refine mul_left_cancel₀ hvm ?_
          have hv2 := pow_ne_zero (m + 2) hv
          rw [h4, div_pow, ← mul_assoc, ← pow_add, mul_add, mul_div_cancel₀ _ hv2]
          ring
        have h5 : ![v ^ 2, u * v, u ^ 2, y 3] = v ^ 2 • ch (m + 2) c (u / v) 1 := by
          unfold ch
          rw [if_neg h, hs]
          funext i; fin_cases i <;> simp <;> field_simp
        rw [hy, h5]
        exact cone_smul hδ _ ⟨_, _, rfl⟩

end Aux495035
namespace Aux495035
open OMA.S_mo_495035 MvPolynomial
open scoped LinearAlgebra.Projectivization

lemma eval_smul_hom {σ : Type} [Fintype σ] {f : MvPolynomial σ ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    (a : ℂ) (x : σ → ℂ) : eval (a • x) f = a ^ d * eval x f := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := hf (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  have h' : ∑ i, m i = d := by simpa using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h']
  ring

section
variable {n : ℕ} (hn : 3 ≤ n)

/-- the first four coordinates -/
def io : Fin 4 → Fin (n + 1) := Fin.castLE (by omega)

lemma io_val (i : Fin 4) : ((io hn i : Fin (n + 1)) : ℕ) = i := rfl

/-- the vector with first four coordinates `y` and the others from `w` -/
def ext4 (y : Fin 4 → ℂ) (w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => if h : (i : ℕ) < 4 then y ⟨i, h⟩ else w i

lemma ext4_io (y : Fin 4 → ℂ) (w : Fin (n + 1) → ℂ) : ext4 y w ∘ io hn = y := by
  funext i
  change (if h : (i : ℕ) < 4 then y ⟨i, h⟩ else w (io hn i)) = y i
  rw [dif_pos i.2]

lemma ext4_self (x : Fin (n + 1) → ℂ) : ext4 (x ∘ io hn) x = x := by
  funext i
  unfold ext4
  split_ifs with h
  · rfl
  · rfl

/-- the component of degree `δ` with parameter `c`: a cone over a curve in `ℙ³` -/
def comp (δ : ℕ) (c : ℂ) : Set (Pt n) := {p | p.rep ∘ io hn ∈ cone δ c}

lemma cone_smul_iff {δ : ℕ} (hδ : 1 ≤ δ) {c a : ℂ} (ha : a ≠ 0) {y : Fin 4 → ℂ} :
    a • y ∈ cone δ c ↔ y ∈ cone δ c := by
  refine ⟨fun h => ?_, cone_smul hδ a⟩
  have := cone_smul hδ a⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this

lemma rep_eq {x : Fin (n + 1) → ℂ} (hx : x ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ (Projectivization.mk ℂ x hx).rep = a • x := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  exact ⟨a, a.ne_zero, ha.symm⟩

lemma mem_comp_mk {δ : ℕ} (hδ : 1 ≤ δ) {c : ℂ} {x : Fin (n + 1) → ℂ} (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ comp hn δ c ↔ x ∘ io hn ∈ cone δ c := by
  obtain ⟨a, ha, h⟩ := rep_eq hx
  change (Projectivization.mk ℂ x hx).rep ∘ io hn ∈ cone δ c ↔ _
  rw [h]
  exact cone_smul_iff hδ ha

lemma eval_mk {f : MvPolynomial (Fin (n + 1)) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    {x : Fin (n + 1) → ℂ} (hx : x ≠ 0) :
    eval (Projectivization.mk ℂ x hx).rep f = 0 ↔ eval x f = 0 := by
  obtain ⟨a, ha, h⟩ := rep_eq hx
  rw [h, eval_smul_hom hf, mul_eq_zero, or_iff_right (pow_ne_zero d ha)]

/-- the quadric cone -/
noncomputable def quad : MvPolynomial (Fin 4) ℂ := X 0 * X 2 - X 1 ^ 2

lemma quad_hom : quad.IsHomogeneous 2 := by
  have h := (isHomogeneous_X ℂ (0 : Fin 4)).mul (isHomogeneous_X ℂ (2 : Fin 4))
  have h' := isHomogeneous_X_pow (R := ℂ) (1 : Fin 4) 2
  exact h.sub h'

lemma quad_eval (y : Fin 4 → ℂ) : eval y quad = 0 ↔ y 0 * y 2 = y 1 ^ 2 := by
  simp [quad, sub_eq_zero]

lemma comp_eq {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) {F : MvPolynomial (Fin 4) ℂ}
    (hF : aeval th F = eqn δ c ^ 2) :
    comp hn δ c = zeroSet {rename (io hn) quad, rename (io hn) F} := by
  ext p
  change p.rep ∘ io hn ∈ cone δ c ↔ ∀ f ∈ _, _
  rw [cone_iff hδ c hF]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, eval_rename,
    quad_eval]

lemma comp_closed {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) : IsProjectiveVariety (comp hn δ c) := by
  have h := (eqn_wh hδ c).pow 2
  rw [smul_eq_mul] at h
  obtain ⟨F, hF, hF'⟩ := descend _ δ h
  refine ⟨_, ?_, comp_eq hn hδ c hF'⟩
  rintro f (rfl | rfl)
  · exact ⟨2, quad_hom.rename_isHomogeneous⟩
  · exact ⟨δ, hF.rename_isHomogeneous⟩

lemma ch_ne {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) {u v : ℂ} (h : u ≠ 0 ∨ v ≠ 0) : ch δ c u v ≠ 0 := by
  intro h0
  have a0 := congrFun h0 0
  have a3 := congrFun h0 3
  unfold ch at a0 a3
  split_ifs at a0 a3 with hd
  · have : v = 0 := by simpa using a0
    have : u = 0 := by simpa using a3
    simp_all
  · have hv : v = 0 := by
      have : v ^ δ = 0 := by simpa using a0
      exact pow_eq_zero_iff (by omega) |>.1 this
    have hu : u = 0 := by
      subst hv
      have : u ^ δ + c * 0 ^ δ = 0 := by simpa using a3
      rw [zero_pow (by omega), mul_zero, add_zero] at this
      exact pow_eq_zero_iff (by omega) |>.1 this
    simp_all

/-- polynomial version of the parametrization of the affine cone over a component -/
noncomputable def chP (δ : ℕ) (c : ℂ) (τ : Type) : Fin 4 → MvPolynomial (Fin 2 ⊕ τ) ℂ :=
  if δ = 1 then ![X (Sum.inl 1), C c * X (Sum.inl 1), C (c ^ 2) * X (Sum.inl 1), X (Sum.inl 0)]
  else ![X (Sum.inl 1) ^ δ, X (Sum.inl 0) * X (Sum.inl 1) ^ (δ - 1),
    X (Sum.inl 0) ^ 2 * X (Sum.inl 1) ^ (δ - 2), X (Sum.inl 0) ^ δ + C c * X (Sum.inl 1) ^ δ]

lemma chP_eval (δ : ℕ) (c : ℂ) (τ : Type) (z : Fin 2 ⊕ τ → ℂ) (i : Fin 4) :
    eval z (chP δ c τ i) = ch δ c (z (Sum.inl 0)) (z (Sum.inl 1)) i := by
  unfold chP ch
  split_ifs with h <;> fin_cases i <;> simp

noncomputable def PhiP (n : ℕ) (δ : ℕ) (c : ℂ) (i : Fin (n + 1)) :
    MvPolynomial (Fin 2 ⊕ Fin (n + 1)) ℂ :=
  if h : (i : ℕ) < 4 then chP δ c _ ⟨i, h⟩ else X (Sum.inr i)

lemma PhiP_eval (δ : ℕ) (c : ℂ) (z : Fin 2 ⊕ Fin (n + 1) → ℂ) :
    (fun i => eval z (PhiP n δ c i)) =
      ext4 (ch δ c (z (Sum.inl 0)) (z (Sum.inl 1))) (fun i => z (Sum.inr i)) := by
  funext i
  unfold PhiP ext4
  split_ifs with h
  · exact chP_eval δ c _ z _
  · simp

lemma pull_eval (δ : ℕ) (c : ℂ) (f : MvPolynomial (Fin (n + 1)) ℂ) (z : Fin 2 ⊕ Fin (n + 1) → ℂ) :
    eval z (aeval (PhiP n δ c) f) =
      eval (ext4 (ch δ c (z (Sum.inl 0)) (z (Sum.inl 1))) (fun i => z (Sum.inr i))) f := by
  rw [← PhiP_eval]
  have : (eval z).comp (aeval (PhiP n δ c) : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] _).toRingHom =
      eval (fun i => eval z (PhiP n δ c i)) :=
    ringHom_ext (fun r => by simp) fun i => by simp
  exact RingHom.congr_fun this f

lemma comp_irred {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) : IsIrreducibleVariety (comp hn δ c) := by
  refine ⟨comp_closed hn hδ c, ?_, ?_⟩
  · have hx : (ext4 (ch δ c 1 0) 0 : Fin (n + 1) → ℂ) ≠ 0 := by
      intro h
      have := ext4_io hn (ch δ c 1 0) 0
      rw [h] at this
      exact ch_ne hδ c (Or.inl one_ne_zero) this.symm
    exact ⟨_, (mem_comp_mk hn hδ hx).2 (by rw [ext4_io]; exact ⟨1, 0, rfl⟩)⟩
  · rintro A B ⟨SA, hSA, rfl⟩ ⟨SB, hSB, rfl⟩ hAB
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨p, hp, hpA⟩ := Set.not_subset.1 h1
    obtain ⟨q, hq, hqB⟩ := Set.not_subset.1 h2
    have hpA' : ∃ f ∈ SA, eval p.rep f ≠ 0 := by
      by_contra hc; push Not at hc; exact hpA hc
    have hqB' : ∃ f ∈ SB, eval q.rep f ≠ 0 := by
      by_contra hc; push Not at hc; exact hqB hc
    obtain ⟨f, hf, hfp⟩ := hpA'
    obtain ⟨g, hg, hgq⟩ := hqB'
    obtain ⟨df, hdf⟩ := hSA f hf
    obtain ⟨dg, hdg⟩ := hSB g hg
    have hne : ∀ (h : MvPolynomial (Fin (n + 1)) ℂ) (r : Pt n), r ∈ comp hn δ c →
        eval r.rep h ≠ 0 → aeval (PhiP n δ c) h ≠ 0 := by
      rintro h r ⟨u, v, huv⟩ hr h0
      refine hr ?_
      have := pull_eval δ c h (Sum.elim ![u, v] r.rep)
      rw [h0, map_zero] at this
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [← huv, ext4_self] at this
      exact this.symm
    have hprod : (X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ Fin (n + 1)) ℂ) *
        (aeval (PhiP n δ c) f * aeval (PhiP n δ c) g) = 0 := by
      refine MvPolynomial.funext fun z => ?_
      rw [map_zero, map_mul, map_mul, eval_X, pull_eval, pull_eval]
      by_cases hz : z (Sum.inl 1) = 0
      · rw [hz, zero_mul]
      · set x : Fin (n + 1) → ℂ := ext4 (ch δ c (z (Sum.inl 0)) (z (Sum.inl 1)))
          (fun i => z (Sum.inr i)) with hxdef
        have hxio : x ∘ io hn = ch δ c (z (Sum.inl 0)) (z (Sum.inl 1)) := ext4_io hn _ _
        have hx : x ≠ 0 := by
          intro h
          rw [h] at hxio
          exact ch_ne hδ c (Or.inr hz) hxio.symm
        have hm : Projectivization.mk ℂ x hx ∈ comp hn δ c :=
          (mem_comp_mk hn hδ hx).2 (by rw [hxio]; exact ⟨_, _, rfl⟩)
        rcases hAB hm with h | h
        · rw [(eval_mk hdf hx).1 (h f hf)]; ring
        · rw [(eval_mk hdg hx).1 (h g hg)]; ring
    rcases mul_eq_zero.1 hprod with h | h
    · exact X_ne_zero _ h
    · rcases mul_eq_zero.1 h with h | h
      · exact hne f p hp hfp h
      · exact hne g q hq hgq h

/-- a coordinate of the point `ch δ c t 1` that is equal to `t` -/
lemma ch_one {δ : ℕ} (hδ : 1 ≤ δ) (c t : ℂ) :
    ch δ c t 1 0 = 1 ∧ ch δ c t 1 (if δ = 1 then 3 else 1) = t := by
  unfold ch
  split_ifs with h <;> simp

lemma comp_distinct {δ δ' : ℕ} (hδ : 1 ≤ δ) (hδ' : 1 ≤ δ') {c c' : ℂ}
    (h : comp hn δ c ⊆ comp hn δ' c') : c = c' := by
  have key : ∀ t, ∃ t', ch δ c t 1 = ch δ' c' t' 1 := by
    intro t
    have hx : (ext4 (ch δ c t 1) 0 : Fin (n + 1) → ℂ) ≠ 0 := by
      intro h
      have := ext4_io hn (ch δ c t 1) 0
      rw [h] at this
      exact ch_ne hδ c (Or.inr one_ne_zero) this.symm
    have h1 := h ((mem_comp_mk hn hδ hx).2 (by rw [ext4_io]; exact ⟨t, 1, rfl⟩))
    rw [mem_comp_mk hn hδ', ext4_io] at h1
    obtain ⟨u, v, huv⟩ := h1
    have hv : v ≠ 0 := by
      rintro rfl
      have h0 := congrFun huv 0
      rw [(ch_one hδ c t).1] at h0
      unfold ch at h0
      split_ifs at h0
      · simp at h0
      · simp [show δ' ≠ 0 by omega] at h0
    have h2 : ch δ' c' u v = v ^ δ' • ch δ' c' (u / v) 1 := by
      rw [← ch_hom hδ', mul_one, mul_div_cancel₀ _ hv]
    have h3 : v ^ δ' = 1 := by
      have h0 := congrFun huv 0
      rw [h2, Pi.smul_apply, (ch_one hδ c t).1, (ch_one hδ' c' _).1, smul_eq_mul, mul_one] at h0
      exact h0.symm
    exact ⟨u / v, by rw [huv, h2, h3, one_smul]⟩
  by_cases hd : δ = 1 <;> by_cases hd' : δ' = 1
  · obtain ⟨t', h'⟩ := key 0
    have := congrFun h' 1
    simpa [ch, hd, hd'] using this
  · exfalso
    obtain ⟨a, ha⟩ := key 0
    obtain ⟨b, hb⟩ := key 1
    have a1 := congrFun ha 1
    have a3 := congrFun ha 3
    have b1 := congrFun hb 1
    have b3 := congrFun hb 3
    simp [ch, hd, hd'] at a1 a3 b1 b3
    rw [← a1] at a3
    rw [← b1, ← a3] at b3
    exact one_ne_zero b3
  · exfalso
    obtain ⟨a, ha⟩ := key 0
    obtain ⟨b, hb⟩ := key 1
    have a1 := congrFun ha 1
    have b1 := congrFun hb 1
    simp [ch, hd, hd'] at a1 b1
    rw [← a1] at b1
    exact one_ne_zero b1
  · obtain ⟨a, ha⟩ := key 0
    have a1 := congrFun ha 1
    have a3 := congrFun ha 3
    simp [ch, hd, hd'] at a1 a3
    rw [← a1, zero_pow (by omega), zero_pow (by omega), zero_add, zero_add] at a3
    exact a3

/-- the zero set of the two equations -/
lemma whole {k : ℕ} (δ : Fin k → ℕ) (hδ : ∀ j, 1 ≤ δ j) (c : Fin k → ℂ)
    {F : MvPolynomial (Fin 4) ℂ} (hF : aeval th F = ∏ j, eqn (δ j) (c j)) :
    zeroSet (Set.range ![rename (io hn) quad, rename (io hn) F]) =
      ⋃ j, comp hn (δ j) (c j) := by
  have hG : ∀ j, ∃ G : MvPolynomial (Fin 4) ℂ, aeval th G = eqn (δ j) (c j) ^ 2 := by
    intro j
    have h := (eqn_wh (hδ j) (c j)).pow 2
    rw [smul_eq_mul] at h
    obtain ⟨G, -, hG⟩ := descend _ (δ j) h
    exact ⟨G, hG⟩
  choose G hG using hG
  ext p
  rw [Set.mem_iUnion]
  have e1 : p ∈ zeroSet (Set.range ![rename (io hn) quad, rename (io hn) F]) ↔
      eval (p.rep ∘ io hn) quad = 0 ∧ eval (p.rep ∘ io hn) F = 0 := by
    change (∀ f ∈ _, _) ↔ _
    simp only [Set.forall_mem_range, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_rename]
  rw [e1, quad_eval]
  set y := p.rep ∘ io hn with hy
  have e2 : ∀ j, p ∈ comp hn (δ j) (c j) ↔ y 0 * y 2 = y 1 ^ 2 ∧ eval y (G j) = 0 := fun j =>
    cone_iff (hδ j) (c j) (hG j) y
  simp only [e2]
  rw [exists_and_left]
  refine and_congr_right fun hq => ?_
  obtain ⟨u, v, huv⟩ := cone_param hq
  have ev : ∀ H : MvPolynomial (Fin 4) ℂ, eval y H = eval ![u, v, y 3] (aeval th H) := by
    intro H
    have := ev_th H ![u, v, y 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    rw [← this, ← huv]
  simp only [ev, hF, hG, map_prod, map_pow, pow_eq_zero_iff two_ne_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and]

end
end Aux495035
namespace Aux495035
open OMA.S_mo_495035
open scoped LinearAlgebra.Projectivization
open Polynomial (natDegree roots)

/-- the four coordinates of the affine part of the curve as polynomials in the parameter -/
noncomputable def cp (δ : ℕ) (c : ℂ) : Fin 4 → Polynomial ℂ :=
  if δ = 1 then ![1, Polynomial.C c, Polynomial.C (c ^ 2), Polynomial.X]
  else ![1, Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ δ + Polynomial.C c]

lemma cp_eval (δ : ℕ) (c t : ℂ) (i : Fin 4) : (cp δ c i).eval t = ch δ c t 1 i := by
  unfold cp ch
  split_ifs with h <;> fin_cases i <;> simp

lemma cp_deg {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (i : Fin 4) : (cp δ c i).natDegree ≤ δ := by
  unfold cp
  split_ifs with h
  · subst h
    fin_cases i
    · simp
    · simp
    · change (Polynomial.C (c ^ 2)).natDegree ≤ 1
      rw [Polynomial.natDegree_C]; omega
    · simp
  · fin_cases i
    · simp
    · simpa using hδ
    · simp; omega
    · simp

lemma cp_coeff {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (i : Fin 4) : (cp δ c i).coeff δ = ch δ c 1 0 i := by
  unfold cp ch
  split_ifs with h
  · subst h
    fin_cases i
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_C]
    · change (Polynomial.C (c ^ 2)).coeff 1 = _
      rw [Polynomial.coeff_C]; simp
    · simp
  · obtain ⟨m, rfl⟩ : ∃ m, δ = m + 2 := ⟨δ - 2, by omega⟩
    fin_cases i
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_X]
    · simp [Polynomial.coeff_X_pow, zero_pow_eq]
    · simp [Polynomial.coeff_C]

/-- the restriction of a linear form to the curve -/
noncomputable def lp (δ : ℕ) (c : ℂ) (α : Fin 4 → ℂ) : Polynomial ℂ :=
  ∑ i, Polynomial.C (α i) * cp δ c i

lemma lp_eval (δ : ℕ) (c t : ℂ) (α : Fin 4 → ℂ) : (lp δ c α).eval t = ∑ i, α i * ch δ c t 1 i := by
  simp [lp, Polynomial.eval_finset_sum, cp_eval]

lemma lp_deg {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (α : Fin 4 → ℂ) : (lp δ c α).natDegree ≤ δ :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans (cp_deg hδ c i)

lemma lp_coeff {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (α : Fin 4 → ℂ) :
    (lp δ c α).coeff δ = ∑ i, α i * ch δ c 1 0 i := by
  simp [lp, Polynomial.finset_sum_coeff, cp_coeff hδ]

/-- every plane through the origin of `ℂ⁴` meets the cone -/
lemma plane_meets {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (α : Fin 4 → ℂ) :
    ∃ y ∈ cone δ c, y ≠ 0 ∧ ∑ i, α i * y i = 0 := by
  by_cases h : (lp δ c α).coeff δ = 0
  · exact ⟨_, ⟨1, 0, rfl⟩, ch_ne hδ c (Or.inl one_ne_zero), by rw [← lp_coeff hδ, h]⟩
  · have hd : (lp δ c α).degree ≠ 0 := by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h0.le
      exact h (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hd
    exact ⟨_, ⟨t, 1, rfl⟩, ch_ne hδ c (Or.inr one_ne_zero), by rw [← lp_eval]; exact ht⟩

lemma hyper (U : Submodule ℂ (Fin 4 → ℂ)) (hU : 3 ≤ Module.finrank ℂ U) :
    ∃ α : Fin 4 → ℂ, ∀ y, y ∈ U ↔ ∑ i, α i * y i = 0 := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [Module.finrank_fin_fun] at h1
  obtain ⟨φ, hφ⟩ := finrank_le_one_iff.1 (by omega : Module.finrank ℂ U.dualAnnihilator ≤ 1)
  have e : ∀ y, (φ : Module.Dual ℂ (Fin 4 → ℂ)) y = ∑ i, (φ : Module.Dual ℂ (Fin 4 → ℂ)) (Pi.single i 1) * y i := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (y i) : Fin 4 → ℂ) = y i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun i => (φ : Module.Dual ℂ (Fin 4 → ℂ)) (Pi.single i 1), fun y => ?_⟩
  rw [← e]
  constructor
  · exact fun hy => (Submodule.mem_dualAnnihilator _).1 φ.2 y hy
  · intro hy
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U y).1 fun ψ hψ => ?_
    obtain ⟨a, ha⟩ := hφ ⟨ψ, hψ⟩
    have : ψ = a • (φ : Module.Dual ℂ (Fin 4 → ℂ)) := (congrArg Subtype.val ha).symm
    rw [this, LinearMap.smul_apply, hy, smul_zero]

section
variable {n : ℕ} (hn : 3 ≤ n)

/-- the vector space of solutions of the linear equations -/
def sol {m : ℕ} (ℓ : Fin m → Fin (n + 1) → ℂ) : Submodule ℂ (Fin (n + 1) → ℂ) :=
  LinearMap.ker (Matrix.mulVecLin (Matrix.of ℓ))

lemma mem_sol {m : ℕ} (ℓ : Fin m → Fin (n + 1) → ℂ) (x : Fin (n + 1) → ℂ) :
    x ∈ sol ℓ ↔ ∀ i, ∑ j, ℓ i j * x j = 0 := by
  unfold sol
  rw [LinearMap.mem_ker, funext_iff]
  rfl

lemma mem_lin {m : ℕ} (ℓ : Fin m → Fin (n + 1) → ℂ) (p : Pt n) :
    p ∈ linearSpace ℓ ↔ p.rep ∈ sol ℓ := (mem_sol ℓ _).symm

lemma mk_mem_lin {m : ℕ} (ℓ : Fin m → Fin (n + 1) → ℂ) {x : Fin (n + 1) → ℂ} (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ linearSpace ℓ ↔ x ∈ sol ℓ := by
  obtain ⟨a, ha, h⟩ := rep_eq hx
  rw [mem_lin, h, Submodule.smul_mem_iff _ ha]

lemma sol_dim (ℓ : Fin (n - 2) → Fin (n + 1) → ℂ) (hn : 3 ≤ n) :
    3 ≤ Module.finrank ℂ (sol ℓ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.of ℓ))
  have h2 := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (Matrix.of ℓ)))
  rw [Module.finrank_fin_fun] at h h2
  unfold sol
  omega

/-- projection to the first four coordinates -/
def pr : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := LinearMap.funLeft ℂ ℂ (io hn)

lemma pr_apply (x : Fin (n + 1) → ℂ) : pr hn x = x ∘ io hn := rfl

/-- if no solution projects to zero, the solutions project to a hyperplane (or everything) -/
lemma image_sol (ℓ : Fin (n - 2) → Fin (n + 1) → ℂ)
    (h : ∀ x ∈ sol ℓ, x ∘ io hn = 0 → x = 0) :
    ∃ α : Fin 4 → ℂ, ∀ y, (∃ x ∈ sol ℓ, x ∘ io hn = y) ↔ ∑ i, α i * y i = 0 := by
  have hinj : Function.Injective ((pr hn).domRestrict (sol ℓ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h x.1 x.2 hx)
  have hd := LinearMap.finrank_range_of_inj hinj
  obtain ⟨α, hα⟩ := hyper (LinearMap.range ((pr hn).domRestrict (sol ℓ)))
    (by rw [hd]; exact sol_dim ℓ hn)
  refine ⟨α, fun y => ?_⟩
  rw [← hα, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, hxy⟩
  · rintro ⟨x, hxy⟩; exact ⟨x.1, x.2, hxy⟩

lemma zero_cone {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) : (0 : Fin 4 → ℂ) ∈ cone δ c := by
  have := cone_smul hδ 0 (y := ch δ c 1 0) ⟨1, 0, rfl⟩
  rwa [zero_smul] at this

lemma meets_all {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (ℓ : Fin (n - 2) → Fin (n + 1) → ℂ) :
    (comp hn δ c ∩ linearSpace ℓ).Nonempty := by
  by_cases h : ∀ x ∈ sol ℓ, x ∘ io hn = 0 → x = 0
  · obtain ⟨α, hα⟩ := image_sol hn ℓ h
    obtain ⟨y, hy, hy0, hyα⟩ := plane_meets hδ c α
    obtain ⟨x, hx, hxy⟩ := (hα y).2 hyα
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hy0 hxy.symm
    exact ⟨_, (mem_comp_mk hn hδ hx0).2 (by rwa [hxy]), (mk_mem_lin ℓ hx0).2 hx⟩
  · push Not at h
    obtain ⟨x, hx, hxz, hx0⟩ := h
    exact ⟨_, (mem_comp_mk hn hδ hx0).2 (by rw [hxz]; exact zero_cone hδ c),
      (mk_mem_lin ℓ hx0).2 hx⟩

lemma mk_smul_eq {x y : Fin (n + 1) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {a : ℂ} (h : a • y = x) :
    Projectivization.mk ℂ x hx = Projectivization.mk ℂ y hy :=
  (Projectivization.mk_eq_mk_iff' ℂ x y hx hy).2 ⟨a, h⟩

lemma cone_add {δ : ℕ} {c : ℂ} {x q : Fin (n + 1) → ℂ} (hx : x ∘ io hn = 0)
    (hq : q ∘ io hn ∈ cone δ c) (t : ℂ) : (q + t • x) ∘ io hn ∈ cone δ c := by
  have : (q + t • x) ∘ io hn = q ∘ io hn := by
    funext i
    have := congrFun hx i
    simp only [Function.comp, Pi.zero_apply] at this
    simp [this]
  rwa [this]

lemma lp_ne {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (ℓ : Fin (n - 2) → Fin (n + 1) → ℂ)
    (hfin : (comp hn δ c ∩ linearSpace ℓ).Finite) {α : Fin 4 → ℂ}
    (hα : ∀ y, (∃ x ∈ sol ℓ, x ∘ io hn = y) ↔ ∑ i, α i * y i = 0) : lp δ c α ≠ 0 := by
  intro hp
  have hx : ∀ t : ℂ, ∃ x ∈ sol ℓ, x ∘ io hn = ch δ c t 1 := fun t =>
    (hα _).2 (by rw [← lp_eval, hp, Polynomial.eval_zero])
  choose x hx1 hx2 using hx
  have hx0 : ∀ t, x t ≠ 0 := fun t h0 => by
    have := hx2 t
    rw [h0] at this
    exact ch_ne hδ c (Or.inr one_ne_zero) this.symm
  refine Set.infinite_of_injective_forall_mem (s := comp hn δ c ∩ linearSpace ℓ) (f := fun t => Projectivization.mk ℂ (x t) (hx0 t))
    ?_ (fun t => ⟨(mem_comp_mk hn hδ (hx0 t)).2 (by rw [hx2]; exact ⟨t, 1, rfl⟩),
      (mk_mem_lin ℓ (hx0 t)).2 (hx1 t)⟩) hfin
  intro s t hst
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hst
  have e : a • ch δ c t 1 = ch δ c s 1 := by
    rw [← hx2, ← hx2, ← ha]; rfl
  have a1 : a = 1 := by
    have := congrFun e 0
    rwa [Pi.smul_apply, (ch_one hδ c t).1, (ch_one hδ c s).1, smul_eq_mul, mul_one] at this
  have := congrFun e (if δ = 1 then 3 else 1)
  rw [Pi.smul_apply, (ch_one hδ c t).2, (ch_one hδ c s).2, a1, one_smul] at this
  exact this.symm

/-- the points of the curve: affine parameter or the point at infinity -/
noncomputable def yy (δ : ℕ) (c : ℂ) (o : Option ℂ) : Fin 4 → ℂ :=
  o.elim (ch δ c 1 0) (fun t => ch δ c t 1)

/-- the parameters of the points in a hyperplane -/
noncomputable def TT (δ : ℕ) (c : ℂ) (α : Fin 4 → ℂ) : Finset (Option ℂ) :=
  (lp δ c α).roots.toFinset.map Function.Embedding.some ∪
    if (lp δ c α).coeff δ = 0 then {none} else ∅

lemma TT_card {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) {α : Fin 4 → ℂ} (hp0 : lp δ c α ≠ 0) :
    (TT δ c α).card ≤ δ := by
  have h1 : (lp δ c α).roots.toFinset.card ≤ (lp δ c α).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have h2 := lp_deg hδ c α
  unfold TT
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_map]
  split_ifs with h0
  · rw [Finset.card_singleton]
    have : (lp δ c α).natDegree ≠ δ := by
      intro he
      refine hp0 (Polynomial.leadingCoeff_eq_zero.1 ?_)
      unfold Polynomial.leadingCoeff
      rw [he]; exact h0
    omega
  · rw [Finset.card_empty]; omega

lemma param_pt {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (ℓ : Fin (n - 2) → Fin (n + 1) → ℂ)
    (h : ∀ x ∈ sol ℓ, x ∘ io hn = 0 → x = 0) {α : Fin 4 → ℂ}
    (hα : ∀ y, (∃ x ∈ sol ℓ, x ∘ io hn = y) ↔ ∑ i, α i * y i = 0) (hp0 : lp δ c α ≠ 0) :
    ∀ p ∈ comp hn δ c ∩ linearSpace ℓ,
      ∃ o ∈ TT δ c α, ∃ a : ℂ, a ≠ 0 ∧ p.rep ∘ io hn = a • yy δ c o := by
  rintro p ⟨⟨u, v, huv⟩, hpl⟩
  have hps := (mem_lin ℓ p).1 hpl
  have hα' : ∑ i, α i * ch δ c u v i = 0 := (hα _).1 ⟨_, hps, huv⟩
  have hne : ch δ c u v ≠ 0 := fun h0 => p.rep_nonzero (h _ hps (huv.trans h0))
  have cancel : ∀ (a : ℂ) (z : Fin 4 → ℂ), ch δ c u v = a • z →
      a ≠ 0 ∧ ∑ i, α i * z i = 0 := by
    intro a z haz
    have ha : a ≠ 0 := by rintro rfl; exact hne (by rw [haz, zero_smul])
    refine ⟨ha, ?_⟩
    rw [haz] at hα'
    have : a * ∑ i, α i * z i = 0 := by
      rw [← hα', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]; ring
    exact (mul_eq_zero.1 this).resolve_left ha
  by_cases hv : v = 0
  · subst hv
    have e : ch δ c u 0 = u ^ δ • ch δ c 1 0 := by rw [← ch_hom hδ, mul_one, mul_zero]
    obtain ⟨ha, hz⟩ := cancel _ _ e
    refine ⟨none, ?_, u ^ δ, ha, huv.trans e⟩
    rw [← lp_coeff hδ] at hz
    refine Finset.mem_union_right _ ?_
    rw [if_pos hz]
    exact Finset.mem_singleton_self _
  · have e : ch δ c u v = v ^ δ • ch δ c (u / v) 1 := by
      rw [← ch_hom hδ, mul_one, mul_div_cancel₀ _ hv]
    obtain ⟨ha, hz⟩ := cancel _ _ e
    refine ⟨some (u / v), ?_, v ^ δ, ha, huv.trans e⟩
    rw [← lp_eval] at hz
    refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨u / v, ?_, rfl⟩)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    exact hz

lemma count_deg {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (ℓ : Fin (n - 2) → Fin (n + 1) → ℂ)
    (hfin : (comp hn δ c ∩ linearSpace ℓ).Finite) {x : Fin (n + 1) → ℂ} (hx : x ∈ sol ℓ)
    (hxz : x ∘ io hn = 0) (hx0 : x ≠ 0) : (comp hn δ c ∩ linearSpace ℓ).ncard ≤ δ := by
  have hsub : comp hn δ c ∩ linearSpace ℓ ⊆ {Projectivization.mk ℂ x hx0} := by
    intro p hp
    by_contra hne
    have hq : ∀ t : ℂ, p.rep + t • x ≠ 0 := by
      intro t ht
      have h1 : (-t) • x = p.rep := by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left ht).symm
      exact hne (by rw [Set.mem_singleton_iff, ← p.mk_rep]; exact mk_smul_eq _ _ h1)
    refine Set.infinite_of_injective_forall_mem (s := comp hn δ c ∩ linearSpace ℓ)
      (f := fun t : ℂ => Projectivization.mk ℂ (p.rep + t • x) (hq t)) ?_ (fun t => ⟨?_, ?_⟩) hfin
    · intro s t hst
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hst
      have h1 : (a - 1) • p.rep = (s - a * t) • x := by
        have e : (a - 1) • p.rep - (s - a * t) • x = a • (p.rep + t • x) - (p.rep + s • x) := by
          module
        rw [ha, sub_self] at e
        exact sub_eq_zero.1 e
      by_cases ha1 : a - 1 = 0
      · rw [ha1, zero_smul] at h1
        have h2 := (smul_eq_zero.1 h1.symm).resolve_right hx0
        have h3 : a = 1 := sub_eq_zero.1 ha1
        rw [h3, one_mul] at h2
        exact sub_eq_zero.1 h2
      · exfalso
        have h2 : ((a - 1)⁻¹ * (s - a * t)) • x = p.rep := by
          rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ ha1, one_smul]
        exact hne (by rw [Set.mem_singleton_iff, ← p.mk_rep]; exact mk_smul_eq _ _ h2)
    · exact (mem_comp_mk hn hδ (hq t)).2 (cone_add hn hxz hp.1 t)
    · exact (mk_mem_lin ℓ (hq t)).2
        (Submodule.add_mem _ ((mem_lin ℓ p).1 hp.2) (Submodule.smul_mem _ _ hx))
  calc _ ≤ ({Projectivization.mk ℂ x hx0} : Set (Pt n)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
    _ = 1 := Set.ncard_singleton _
    _ ≤ δ := hδ

lemma count {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) (ℓ : Fin (n - 2) → Fin (n + 1) → ℂ)
    (hfin : (comp hn δ c ∩ linearSpace ℓ).Finite) :
    (comp hn δ c ∩ linearSpace ℓ).ncard ≤ δ := by
  by_cases h : ∀ x ∈ sol ℓ, x ∘ io hn = 0 → x = 0
  · obtain ⟨α, hα⟩ := image_sol hn ℓ h
    have hp0 := lp_ne hn hδ c ℓ hfin hα
    have key := param_pt hn hδ c ℓ h hα hp0
    have hT := TT_card hδ c hp0
    choose! f hfT hf using key
    refine (Set.ncard_le_ncard_of_injOn f (t := (TT δ c α : Set (Option ℂ))) hfT ?_
      (TT δ c α).finite_toSet).trans (by rwa [Set.ncard_coe_finset])
    intro p hp q hq hpq
    obtain ⟨a, ha, hpa⟩ := hf p hp
    obtain ⟨b, hb, hqb⟩ := hf q hq
    rw [← hpq] at hqb
    have hs : b • p.rep - a • q.rep ∈ sol ℓ :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ ((mem_lin ℓ p).1 hp.2))
        (Submodule.smul_mem _ _ ((mem_lin ℓ q).1 hq.2))
    have hz : b • p.rep - a • q.rep = 0 := by
      refine h _ hs ?_
      have : (b • p.rep - a • q.rep) ∘ io hn = b • (p.rep ∘ io hn) - a • (q.rep ∘ io hn) := rfl
      rw [this, hpa, hqb, smul_smul, smul_smul, mul_comm, sub_self]
    have hpq' : (b⁻¹ * a) • q.rep = p.rep := by
      rw [mul_smul, ← sub_eq_zero.1 hz, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [← p.mk_rep, ← q.mk_rep]
    exact mk_smul_eq _ _ hpq'
  · push Not at h
    obtain ⟨x, hx, hxz, hx0⟩ := h
    exact count_deg hn hδ c ℓ hfin hx hxz hx0

/-- a linear space that meets the component in `δ` points -/
noncomputable def good (κ : ℂ) : Fin (n - 2) → Fin (n + 1) → ℂ := fun i =>
  if h : (i : ℕ) < n - 3 then Pi.single ⟨i + 4, by omega⟩ 1
  else Pi.single (io hn 3) 1 - κ • Pi.single (io hn 0) 1

lemma mem_good (κ : ℂ) (x : Fin (n + 1) → ℂ) : x ∈ sol (good hn κ) ↔
    x = ext4 (x ∘ io hn) 0 ∧ x (io hn 3) = κ * x (io hn 0) := by
  have e1 : ∀ (a : Fin (n + 1)), ∑ j, (Pi.single a (1 : ℂ) : Fin (n + 1) → ℂ) j * x j = x a := by
    intro a
    rw [Finset.sum_eq_single a (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (by simp)]
    rw [Pi.single_eq_same, one_mul]
  have e2 : ∑ j, (Pi.single (io hn 3) (1 : ℂ) - κ • Pi.single (io hn 0) (1 : ℂ) :
      Fin (n + 1) → ℂ) j * x j = x (io hn 3) - κ * x (io hn 0) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, e1]
  rw [mem_sol]
  constructor
  · intro h
    constructor
    · funext i
      unfold ext4
      split_ifs with hi
      · rfl
      · have := h ⟨i - 4, by omega⟩
        unfold good at this
        rw [dif_pos (by simp only; omega), e1] at this
        rw [Pi.zero_apply, ← this]
        congr 1
        exact Fin.ext (by simp only; omega)
    · have := h ⟨n - 3, by omega⟩
      unfold good at this
      rw [dif_neg (by simp), e2] at this
      exact sub_eq_zero.1 this
  · rintro ⟨h1, h2⟩ i
    unfold good
    split_ifs with hi
    · rw [e1, h1]
      unfold ext4
      rw [dif_neg (by simp)]
      rfl
    · rw [e2, h2, sub_self]

lemma attained {δ : ℕ} (hδ : 1 ≤ δ) (c : ℂ) : ∃ ℓ : Fin (n - 2) → Fin (n + 1) → ℂ,
    (comp hn δ c ∩ linearSpace ℓ).Finite ∧ (comp hn δ c ∩ linearSpace ℓ).ncard = δ := by
  set κ : ℂ := if δ = 1 then 1 else c + 1 with hκ
  have hch : ∀ u v, (ch δ c u v 3 = κ * ch δ c u v 0 ↔ u ^ δ = v ^ δ) := by
    intro u v
    rw [hκ]
    unfold ch
    split_ifs with h
    · simp [h]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val]
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
  let R : Finset ℂ := Polynomial.nthRootsFinset δ (1 : ℂ)
  have hR : ∀ t, t ∈ R ↔ t ^ δ = 1 := fun t => Polynomial.mem_nthRootsFinset (by omega) 1
  have hRc : R.card = δ :=
    (Complex.isPrimitiveRoot_exp δ (by omega)).card_nthRootsFinset
  have hx0 : ∀ t : ℂ, (ext4 (ch δ c t 1) 0 : Fin (n + 1) → ℂ) ≠ 0 := by
    intro t h
    have := ext4_io hn (ch δ c t 1) 0
    rw [h] at this
    exact ch_ne hδ c (Or.inr one_ne_zero) this.symm
  let g : ℂ → Pt n := fun t => Projectivization.mk ℂ _ (hx0 t)
  have hg : Function.Injective g := by
    intro s t hst
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hst
    have e : a • ch δ c t 1 = ch δ c s 1 := by
      have h1 : (a • (ext4 (ch δ c t 1) 0 : Fin (n + 1) → ℂ)) ∘ io hn =
          ext4 (ch δ c s 1) 0 ∘ io hn := congrArg (fun x => x ∘ io hn) ha
      have h2 : (a • (ext4 (ch δ c t 1) 0 : Fin (n + 1) → ℂ)) ∘ io hn =
          a • (ext4 (ch δ c t 1) 0 ∘ io hn) := rfl
      rwa [h2, ext4_io, ext4_io] at h1
    have a1 : a = 1 := by
      have := congrFun e 0
      rwa [Pi.smul_apply, (ch_one hδ c t).1, (ch_one hδ c s).1, smul_eq_mul, mul_one] at this
    have := congrFun e (if δ = 1 then 3 else 1)
    rw [Pi.smul_apply, (ch_one hδ c t).2, (ch_one hδ c s).2, a1, one_smul] at this
    exact this.symm
  have himg : comp hn δ c ∩ linearSpace (good hn κ) = g '' (R : Set ℂ) := by
    ext p
    constructor
    · rintro ⟨⟨u, v, huv⟩, hpl⟩
      obtain ⟨h1, h2⟩ := (mem_good hn κ _).1 ((mem_lin _ p).1 hpl)
      have h3 : u ^ δ = v ^ δ := by
        rw [← hch, ← huv]; exact h2
      have hv : v ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega)] at h3
        have hu := pow_eq_zero_iff (by omega) |>.1 h3
        subst hu
        have h4 : ch δ c 0 0 = 0 := by
          have := ch_hom hδ c 0 0 0
          rwa [mul_zero, zero_pow (by omega), zero_smul] at this
        refine p.rep_nonzero ?_
        rw [h1, huv, h4]
        funext i; unfold ext4; split_ifs <;> rfl
      refine ⟨u / v, ?_, ?_⟩
      · rw [Finset.mem_coe, hR, div_pow, h3, div_self (pow_ne_zero δ hv)]
      · have e : ch δ c u v = v ^ δ • ch δ c (u / v) 1 := by
          rw [← ch_hom hδ, mul_one, mul_div_cancel₀ _ hv]
        have e' : v ^ δ • (ext4 (ch δ c (u / v) 1) 0 : Fin (n + 1) → ℂ) = p.rep := by
          rw [h1, huv, e]
          funext i; simp only [Pi.smul_apply, ext4]; split_ifs
          · rfl
          · simp
        rw [← p.mk_rep]
        exact (mk_smul_eq _ _ e').symm
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_coe, hR] at ht
      refine ⟨(mem_comp_mk hn hδ (hx0 t)).2 (by rw [ext4_io]; exact ⟨t, 1, rfl⟩),
        (mk_mem_lin _ (hx0 t)).2 ((mem_good hn κ _).2 ?_)⟩
      rw [ext4_io]
      refine ⟨rfl, ?_⟩
      have e : ∀ i, (ext4 (ch δ c t 1) 0 : Fin (n + 1) → ℂ) (io hn i) = ch δ c t 1 i := fun i =>
        congrFun (ext4_io hn (ch δ c t 1) 0) i
      rw [e, e, hch, ht, one_pow]
  refine ⟨good hn κ, ?_, ?_⟩
  · rw [himg]; exact R.finite_toSet.image g
  · rw [himg, Set.ncard_image_of_injective _ hg, Set.ncard_coe_finset, hRc]

end
end Aux495035

open Aux495035 OMA.S_mo_495035 in
theorem OMA.solution : type_of% @OMA.S_mo_495035.main := by
  intro n hn e k δ hδ hsum
  let c : Fin k → ℂ := fun j => ((j : ℕ) : ℂ)
  have hP : MvPolynomial.IsWeightedHomogeneous wt (∏ j, eqn (δ j) (c j)) (2 * e) := by
    rw [← hsum]
    exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun j _ => eqn_wh (hδ j) (c j)
  obtain ⟨F, hF, hF'⟩ := descend _ e hP
  refine ⟨![MvPolynomial.rename (io hn) quad, MvPolynomial.rename (io hn) F], ?_,
    fun j => comp hn (δ j) (c j), fun j => comp_irred hn (hδ j) (c j), ?_, whole hn δ hδ c hF',
    fun j => ⟨meets_all hn (hδ j) (c j), count hn (hδ j) (c j), attained hn (hδ j) (c j)⟩⟩
  · intro i
    fin_cases i
    · exact quad_hom.rename_isHomogeneous
    · exact hF.rename_isHomogeneous
  · intro i j hij
    have := comp_distinct hn (hδ i) (hδ j) hij
    exact Fin.ext (Nat.cast_injective this)
