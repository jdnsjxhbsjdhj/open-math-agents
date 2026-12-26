import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-
Dimension 16, tangent Jacobi eigenvalues with multiplicities 7, 3, 4, 1. The large eigenvalue lies between
the eigenvalue of multiplicity three and the other two, and the simple eigenvalue is the outermost one.

Shift by the large eigenvalue: T(u,u) = a P + b Q + c R on unit vectors, a < 0 < b < c, with traces 3, 4, 1.
For w in K = ker T(u,u) let L y = 2 T(u,y) w and H(w) = L L^T - b |w|^2 T(u,u).
1. H(w) is positive semidefinite, with the spectrum of |w|^2 (T - b) relative to T. A spectral gap shows: if
   H(w0) v = 0 and the polar form H(w0,w1) v is zero, with w0 nonzero, then H(w1) v = 0.
2. If H(w) v = 0 on a subspace N of K of dimension at least five, then H(w) v = 0 on K. If not, w -> H(w,w1) v is
   injective on N and its value is orthogonal to the b eigenspace at w. On a plane in N its a part at u is zero, so
   its component along the simple eigenvector at w is not zero. That component is odd and continuous: contradiction.
3. On im Q the form is |Y(w) v|^2, with Y(w) a matrix of size four that is linear in w. If det Y is not zero, the
   polynomial eigenvector of c gives four polynomials with sum of squares equal to (x1^2 + ... + x8^2) times a
   square. This is impossible by the theorem of Cassels. So det Y = 0, and a point of maximal rank gives a vector v
   and a subspace N as in step 2.
4. So some z in im Q has H(w) z = 0 on K. For the eigenvalue a the mixed terms are then orthogonal to z, and they
   lie in a space of dimension four. The rigidity argument of the parent reduction applies to a.
5. As in the parent reduction, T^3 = 0 on the complex null cone and the projection of c is quadratic.

The lemmas in the namespace Cas are adapted from the merged proof of
PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2 by @lettucrisp.
-/
-- Credit: @bigdegenenergy, @lettucrisp

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0

open Set Matrix

private abbrev V := Fin 16 → ℝ

private def S : Set V := {u | u ⬝ᵥ u = 1}

lemma mem_S {u : V} : u ∈ S ↔ u ⬝ᵥ u = 1 := Iff.rfl

lemma neg_S {u : V} (h : u ∈ S) : -u ∈ S := by
  rw [mem_S] at *; simpa using h

lemma cont_dot : Continuous fun p : V × V => p.1 ⬝ᵥ p.2 := by
  unfold dotProduct; fun_prop

lemma con_dot {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → V} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => f x ⬝ᵥ g x) s :=
  cont_dot.comp_continuousOn (hf.prodMk hg)

lemma closed_S : IsClosed S :=
  isClosed_eq (cont_dot.comp (continuous_id.prodMk continuous_id)) continuous_const

lemma compact_S : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded closed_S ?_
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 1)).subset fun u hu => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : u i * u i ≤ ∑ j, u j * u j :=
    Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h1 : ∑ j, u j * u j = 1 := hu
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- radial normalization -/
private noncomputable def nz (x : V) : V := (√(x ⬝ᵥ x))⁻¹ • x

lemma dot_self_pos {x : V} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm)

lemma nz_mem {x : V} (hx : 0 < x ⬝ᵥ x) : nz x ∈ S := by
  rw [mem_S, nz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

lemma nz_neg (x : V) : nz (-x) = -nz x := by
  simp [nz]

lemma nz_of_mem {x : V} (hx : x ∈ S) : nz x = x := by
  rw [mem_S] at hx
  simp [nz, hx]

lemma con_nz {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → V} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, 0 < f x ⬝ᵥ f x) : ContinuousOn (fun x => nz (f x)) s := by
  have h1 : ContinuousOn (fun x => √(f x ⬝ᵥ f x)) s :=
    Real.continuous_sqrt.comp_continuousOn (con_dot hf hf)
  have h2 : ContinuousOn (fun x => (√(f x ⬝ᵥ f x))⁻¹) s :=
    h1.inv₀ fun x hx => (Real.sqrt_pos.2 (h0 x hx)).ne'
  exact h2.smul hf

/-- A function continuous on a closed half of a symmetric set glues with its reflection. -/
lemma glue {Y : Type*} [TopologicalSpace Y] {A : Set V} (hA : ∀ u ∈ A, -u ∈ A) (i : Fin 16)
    (τ : Y → Y) (hτ : Continuous τ) (hττ : ∀ y, τ (τ y) = y) (f : V → Y)
    (hf : ContinuousOn f (A ∩ {u | 0 ≤ u i})) (h : ∀ u ∈ A, u i = 0 → f (-u) = τ (f u)) :
    ∃ σ : V → Y, ContinuousOn σ A ∧ (∀ u ∈ A, σ (-u) = τ (σ u)) ∧
      ∀ u, 0 ≤ u i → σ u = f u := by
  classical
  let σ : V → Y := fun u => if 0 ≤ u i then f u else τ (f (-u))
  have h1 : ∀ u, 0 ≤ u i → σ u = f u := fun u hu => by simp [σ, hu]
  have h2 : ∀ u ∈ A, u i ≤ 0 → σ u = τ (f (-u)) := by
    intro u hu hi
    by_cases h0 : u i = 0
    · rw [h1 u h0.ge, h u hu h0, hττ]
    · have : ¬ 0 ≤ u i := fun h' => h0 (le_antisymm hi h')
      simp [σ, this]
  have hci : Continuous fun u : V => u i := continuous_apply i
  refine ⟨σ, ?_, ?_, h1⟩
  · have hU : A = (A ∩ {u | 0 ≤ u i}) ∪ (A ∩ {u | u i ≤ 0}) := by
      ext u; constructor
      · intro hu
        rcases le_total 0 (u i) with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      · rintro (h | h) <;> exact h.1
    have c1 : ContinuousOn σ (A ∩ {u | 0 ≤ u i}) := hf.congr fun u hu => h1 u hu.2
    have c2 : ContinuousOn σ (A ∩ {u | u i ≤ 0}) := by
      refine (hτ.comp_continuousOn (hf.comp continuous_neg.continuousOn ?_)).congr
        fun u hu => h2 u hu.1 hu.2
      intro u hu
      exact ⟨hA u hu.1, by simpa using hu.2⟩
    intro u hu
    have e1 : ContinuousWithinAt σ (A ∩ {u | 0 ≤ u i}) u := by
      by_cases hi : 0 ≤ u i
      · exact c1 u ⟨hu, hi⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => hi ?_
        exact (closure_minimal inter_subset_right (isClosed_le continuous_const hci)) hc
    have e2 : ContinuousWithinAt σ (A ∩ {u | u i ≤ 0}) u := by
      by_cases hi : u i ≤ 0
      · exact c2 u ⟨hu, hi⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => hi ?_
        exact (closure_minimal inter_subset_right (isClosed_le hci continuous_const)) hc
    rw [hU]
    exact e1.union e2
  · intro u hu
    rcases le_total 0 (u i) with hi | hi
    · rw [h1 u hi, h2 (-u) (hA u hu) (by simpa using hi), neg_neg]
    · rw [h1 (-u) (by simpa using hi), h2 u hu hi, hττ]

/-- Clopen continuation along the unit interval. -/
lemma march {X M : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace M]
    (Φ : unitInterval × X → M) (hΦ : Continuous Φ) {ε : ℝ} (hε : 0 < ε) (T : unitInterval → Prop)
    (h0 : T 0) (step : ∀ t t', (∀ x, dist (Φ (t, x)) (Φ (t', x)) < ε) → T t → T t') : T 1 := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hΦ) ε hε
  have key : ∀ t t', dist t t' < δ → T t → T t' := by
    intro t t' h
    refine step t t' fun x => hd ?_
    rw [Prod.dist_eq, dist_self]; exact max_lt h hδ
  have ho : IsOpen {t | T t} := Metric.isOpen_iff.2 fun t ht => ⟨δ, hδ, fun s hs =>
    key t s (by rw [dist_comm]; exact hs) ht⟩
  have hc : IsClosed {t | T t} := by
    rw [← isOpen_compl_iff]
    exact Metric.isOpen_iff.2 fun t ht => ⟨δ, hδ, fun s hs h' => ht (key s t hs h')⟩
  have := IsClopen.eq_univ ⟨hc, ho⟩ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ {t | T t} := by rw [this]; trivial
  exact h1

lemma ext_on {Y : Type*} [TopologicalSpace Y] [Inhabited Y] {K : Set V} (s : ↥K → Y)
    (hs : Continuous s) : ∃ f : V → Y, ContinuousOn f K ∧ ∀ (u) (h : u ∈ K), f u = s ⟨u, h⟩ := by
  classical
  refine ⟨fun u => if h : u ∈ K then s ⟨u, h⟩ else default, ?_, fun u h => by simp [h]⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert hs using 1
  funext u
  simp [Set.domRestrict]

/-- The straight contraction to a pole. -/
private def ct (i : Fin 16) (t : ℝ) (u : V) : V := (1 - t) • Pi.single i 1 + t • u

lemma ct_pos {i : Fin 16} {t : ℝ} {u : V} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : u ∈ S) (hi : 0 ≤ u i) :
    0 < ct i t u ⬝ᵥ ct i t u := by
  have e : ct i t u ⬝ᵥ ct i t u = (1 - t) ^ 2 + 2 * (t * (1 - t) * u i) + t ^ 2 := by
    rw [mem_S] at hu
    simp only [ct, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hu,
      single_one_dotProduct, dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same]
    ring
  rw [e]
  have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) hi
  nlinarith [sq_nonneg (1 - 2 * t)]

lemma ct_one (i : Fin 16) (u : V) : ct i 1 u = u := by simp [ct]
lemma ct_zero (i : Fin 16) (u : V) : ct i 0 u = Pi.single i 1 := by simp [ct]

lemma single_S (i : Fin 16) : (Pi.single i 1 : V) ∈ S := by simp [mem_S]

/-- Homotopy data: a map on a subset of the sphere, pulled back along the contraction. -/
lemma ct_map {M : Type*} [TopologicalSpace M] {A K : Set V} (i : Fin 16) (f : V → M)
    (hf : ContinuousOn f A) (hK : K ⊆ S) (hKi : ∀ u ∈ K, 0 ≤ u i)
    (hKA : ∀ u ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ A) :
    Continuous fun p : unitInterval × ↥K => f (nz (ct i p.1 p.2)) := by
  rw [← continuousOn_univ]
  refine hf.comp (con_nz ?_ ?_) ?_
  · unfold ct; fun_prop
  · intro p _
    exact ct_pos p.1.2.1 p.1.2.2 (hK p.2.2) (hKi _ p.2.2)
  · intro p _
    exact hKA _ p.2.2 _ p.1.2.1 p.1.2.2

lemma int_const {E : Set V} (hE : IsPreconnected E) (f : V → ℝ) (hf : ContinuousOn f E)
    (h : ∀ u ∈ E, ∃ k : ℤ, f u = k) : ∃ k : ℤ, ∀ u ∈ E, f u = k := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨u₀, h0⟩
  · exact ⟨0, by simp⟩
  choose! k hk using h
  refine ⟨k u₀, fun u hu => ?_⟩
  have hc : ContinuousOn k E := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun u hu => (hk u hu).symm
  rw [hk u hu, hE.constant hc hu h0]

/-- Lifting a homotopy of unit complex functions through the exponential. -/
lemma lift_march {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (G : unitInterval × X → ℂ)
    (hG : Continuous G) (h1 : ∀ p, ‖G p‖ = 1) (c : ℂ) (h0 : ∀ x, G (0, x) = c) :
    ∃ θ : X → ℝ, Continuous θ ∧ ∀ x, G (1, x) = Complex.exp (θ x * Complex.I) := by
  refine march G hG one_pos
    (fun t => ∃ θ : X → ℝ, Continuous θ ∧ ∀ x, G (t, x) = Complex.exp (θ x * Complex.I)) ?_ ?_
  · refine ⟨fun _ => c.arg, continuous_const, fun x => ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (G (0, x))
    rw [h1, Complex.ofReal_one, one_mul] at h
    rw [← h0 x, h]
  · rintro t t' hd ⟨θ, hθ, he⟩
    have hs : ∀ s : unitInterval, Continuous fun x : X => G (s, x) := fun s =>
      hG.comp (continuous_const.prodMk continuous_id)
    have hn0 : ∀ x, G (t, x) ≠ 0 := fun x h => by
      have := h1 (t, x); rw [h, norm_zero] at this; exact zero_ne_one this
    have hw : Continuous fun x => G (t', x) / G (t, x) := (hs t').div (hs t) hn0
    have hslit : ∀ x, G (t', x) / G (t, x) ∈ Complex.slitPlane := by
      intro x
      have hx := hd x
      rw [dist_eq_norm] at hx
      have h2 : ‖G (t', x) / G (t, x) - 1‖ < 1 := by
        rw [div_sub_one (hn0 x), norm_div, h1, div_one, norm_sub_rev]
        exact hx
      have h3 := (Complex.abs_re_le_norm _).trans_lt h2
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h3
      exact Or.inl (by linarith [h3.1])
    refine ⟨fun x => θ x + (G (t', x) / G (t, x)).arg,
      hθ.add (continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (f := fun x => G (t', x) / G (t, x))
          (Complex.continuousAt_arg (hslit x)) hw.continuousAt), fun x => ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (G (t', x) / G (t, x))
    rw [norm_div, h1, h1, div_one, Complex.ofReal_one, one_mul] at h
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← he x, h, mul_div_cancel₀ _ (hn0 x)]

/-- Lifting a unit complex function on a closed half of a set through the exponential. -/
lemma lift_half {E : Set V} (hE : E ⊆ S) (hEc : IsClosed E) (i : Fin 16)
    (hct : ∀ u ∈ E, 0 ≤ u i → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ E)
    (g : V → ℂ) (hg : ContinuousOn g E) (h1 : ∀ u ∈ E, ‖g u‖ = 1) :
    ∃ θ : V → ℝ, ContinuousOn θ (E ∩ {u | 0 ≤ u i}) ∧
      ∀ u ∈ E ∩ {u | 0 ≤ u i}, g u = Complex.exp (θ u * Complex.I) := by
  have hKc : IsCompact (E ∩ {u | 0 ≤ u i}) := compact_S.of_isClosed_subset
    (hEc.inter (isClosed_le continuous_const (continuous_apply i))) fun u hu => hE hu.1
  have : CompactSpace ↥(E ∩ {u | 0 ≤ u i}) := isCompact_iff_compactSpace.1 hKc
  have hΦ := ct_map (K := E ∩ {u | 0 ≤ u i}) i g hg (fun u hu => hE hu.1) (fun u hu => hu.2)
    (fun u hu t h0 h1 => hct u hu.1 hu.2 t h0 h1)
  obtain ⟨θ, hθ, he⟩ := lift_march _ hΦ
    (fun p => h1 _ (hct _ p.2.2.1 p.2.2.2 _ p.1.2.1 p.1.2.2)) (g (nz (Pi.single i 1)))
    (fun x => by
      show g (nz (ct i 0 x)) = _
      rw [ct_zero])
  obtain ⟨f, hf, hfe⟩ := ext_on θ hθ
  refine ⟨f, hf, fun u hu => ?_⟩
  have h2 : g (nz (ct i 1 u)) = Complex.exp (θ ⟨u, hu⟩ * Complex.I) := he ⟨u, hu⟩
  rw [ct_one, nz_of_mem (hE hu.1)] at h2
  rw [h2, hfe u hu]

/-- An orthogonal projection of rank two, as entry conditions. -/
private def Proj2 (P : Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ P.trace = 2

/-- An orthonormal pair in the range of P. -/
private def Fr (P : Matrix (Fin 16) (Fin 16) ℝ) (a b : V) : Prop :=
  a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧ P.mulVec a = a ∧ P.mulVec b = b

lemma symm_zero {R : Matrix (Fin 16) (Fin 16) ℝ} (h1 : R.transpose = R) (h2 : R * R = R)
    (h3 : R.trace = 0) : R = 0 := by
  have h : (R.transpose * R).trace = 0 := by rw [h1, h2, h3]
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := R)).1
    (by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact h)
  exact this

lemma vmv_tr (a b : V) : (vecMulVec a b).trace = a ⬝ᵥ b := by
  simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]

lemma mulV {P : Matrix (Fin 16) (Fin 16) ℝ} {a : V} (b : V) (h : P.mulVec a = a) :
    P * vecMulVec a b = vecMulVec a b := by
  rw [Matrix.mul_vecMulVec, h]

lemma vMul {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : P.transpose = P) {a : V} (b : V)
    (h : P.mulVec a = a) : vecMulVec b a * P = vecMulVec b a := by
  rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hP, h]

lemma vv (a b c d : V) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The range of a rank-two projection is spanned by an orthonormal pair. -/
lemma Fr.span {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : Proj2 P) {a b : V} (h : Fr P a b) {v : V}
    (hv : P.mulVec v = v) : v = (v ⬝ᵥ a) • a + (v ⬝ᵥ b) • b := by
  obtain ⟨h1, h2, h3⟩ := hP
  obtain ⟨ha, hb, hab, hPa, hPb⟩ := h
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have hR := symm_zero (R := P - vecMulVec a a - vecMulVec b b)
    (by simp only [Matrix.transpose_sub, Matrix.transpose_vecMulVec, h1])
    (by
      simp only [Matrix.sub_mul, Matrix.mul_sub, h2, mulV _ hPa, mulV _ hPb, vMul h1 _ hPa,
        vMul h1 _ hPb, vv, ha, hb, hab, hba, one_smul, zero_smul]
      abel)
    (by rw [Matrix.trace_sub, Matrix.trace_sub, vmv_tr, vmv_tr, h3, ha, hb]; norm_num)
  have := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M.mulVec v) hR
  simp only [Matrix.sub_mulVec, hv, Matrix.zero_mulVec] at this
  funext i
  have hi := congrFun this i
  have e : ∀ c : V, (vecMulVec c c).mulVec v i = (v ⬝ᵥ c) * c i := fun c => by
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [Pi.sub_apply, e, Pi.zero_apply] at hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

lemma nz_dot (x y : V) : nz x ⬝ᵥ y = (√(x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ y) := by
  rw [nz, smul_dotProduct, smul_eq_mul]

/-- Every rank-two projection has an orthonormal pair in its range. -/
lemma Proj2.frame {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : Proj2 P) : ∃ a b : V, Fr P a b := by
  obtain ⟨h1, h2, h3⟩ := hP
  have ex : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, M.trace ≠ 0 → ∃ j, M.col j ≠ 0 := by
    intro M hM
    by_contra hc
    push Not at hc
    exact hM (Finset.sum_eq_zero fun j _ => congrFun (hc j) j)
  have hc : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, P * M = M → ∀ j, P.mulVec (M.col j) = M.col j := by
    intro M hM j
    funext i
    exact congrFun (congrFun hM i) j
  obtain ⟨j, hj⟩ := ex P (by rw [h3]; norm_num)
  set a := nz (P.col j)
  have ha : a ⬝ᵥ a = 1 := nz_mem (dot_self_pos hj)
  have hPa : P.mulVec a = a := by
    simp only [a, nz, Matrix.mulVec_smul, hc P h2 j]
  obtain ⟨k, hk⟩ := ex (P - vecMulVec a a) (by rw [Matrix.trace_sub, vmv_tr, h3, ha]; norm_num)
  have hPk := hc (P - vecMulVec a a) (by rw [Matrix.mul_sub, h2, mulV _ hPa]) k
  have hak : (P - vecMulVec a a).col k ⬝ᵥ a = 0 := by
    have e : a ᵥ* (P - vecMulVec a a) = 0 := by
      rw [Matrix.vecMul_sub, ← Matrix.mulVec_transpose, h1, hPa, Matrix.vecMul_vecMulVec, ha,
        one_smul, sub_self]
    have := congrFun e k
    rw [dotProduct_comm]
    exact this
  refine ⟨a, nz ((P - vecMulVec a a).col k), ha, nz_mem (dot_self_pos hk), ?_, hPa, ?_⟩
  · rw [dotProduct_comm, nz_dot, hak, mul_zero]
  · simp only [nz, Matrix.mulVec_smul, hPk]

lemma abs_le_one {a : V} (h : a ⬝ᵥ a = 1) (i : Fin 16) : |a i| ≤ 1 := by
  have h2 : a i * a i ≤ ∑ j, a j * a j :=
    Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h1 : ∑ j, a j * a j = 1 := h
  rw [abs_le]
  constructor <;> nlinarith

lemma small_dot {P P' : Matrix (Fin 16) (Fin 16) ℝ} (hd : ∀ i j, |P' i j - P i j| ≤ 1 / 10000)
    {a b : V} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hPa : P.mulVec a = a) :
    |P'.mulVec a ⬝ᵥ b - a ⬝ᵥ b| ≤ 1 / 10 := by
  have e : P'.mulVec a ⬝ᵥ b - a ⬝ᵥ b = ∑ i, ∑ j, (P' i j - P i j) * a j * b i := by
    conv_lhs => rw [← hPa]
    rw [hPa]
    nth_rewrite 2 [← hPa]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have hb1 : ∀ i j, |(P' i j - P i j) * a j * b i| ≤ 1 / 10000 := by
    intro i j
    rw [abs_mul, abs_mul]
    have h1 := hd i j
    have h2 := abs_le_one ha j
    have h3 := abs_le_one hb i
    calc |P' i j - P i j| * |a j| * |b i| ≤ 1 / 10000 * 1 * 1 := by gcongr
      _ = 1 / 10000 := by norm_num
  calc _ ≤ ∑ i : Fin 16, |∑ j, (P' i j - P i j) * a j * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 16, ∑ j : Fin 16, (1 / 10000 : ℝ) :=
      Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => hb1 i j)
    _ ≤ 1 / 10 := by simp; norm_num

/-- Transport of a frame to a nearby projection by projection and Gram-Schmidt. -/
lemma fr_step {P P' : Matrix (Fin 16) (Fin 16) ℝ} (hP' : P' * P' = P')
    (hd : ∀ i j, |P' i j - P i j| ≤ 1 / 10000) {a b : V} (h : Fr P a b) :
    0 < P'.mulVec a ⬝ᵥ P'.mulVec a ∧
    0 < (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a)) ⬝ᵥ
      (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a)) ∧
    Fr P' (nz (P'.mulVec a))
      (nz (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a))) := by
  obtain ⟨ha, hb, hab, hPa, hPb⟩ := h
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have aa := small_dot hd ha ha hPa
  have ab := small_dot hd ha hb hPa
  have ba := small_dot hd hb ha hPb
  have bb := small_dot hd hb hb hPb
  rw [ha, abs_le] at aa
  rw [hb, abs_le] at bb
  rw [hab, sub_zero, abs_le] at ab
  rw [hba, sub_zero, abs_le] at ba
  have hPP : ∀ v : V, P'.mulVec (P'.mulVec v) = P'.mulVec v := fun v => by
    rw [Matrix.mulVec_mulVec, hP']
  set p := P'.mulVec a with hp
  set q := P'.mulVec b with hq
  have hp0 : p ≠ 0 := by
    intro h; rw [h, zero_dotProduct] at aa; linarith [aa.1]
  have hpp := dot_self_pos hp0
  have hw : q - (q ⬝ᵥ nz p) • nz p ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, q = c • p := by
      refine ⟨(q ⬝ᵥ nz p) * (√(p ⬝ᵥ p))⁻¹, ?_⟩
      have := sub_eq_zero.1 h
      conv_lhs => rw [this]
      conv_lhs => rw [nz]
      rw [smul_smul, nz]
    rw [hc, smul_dotProduct, smul_eq_mul] at ba bb
    have hc1 : |c| ≤ 1 / 5 := by
      rw [abs_le]
      constructor
      · by_contra hh
        push Not at hh
        nlinarith [aa.1, ba.1]
      · by_contra hh
        push Not at hh
        nlinarith [aa.1, ba.2]
    have h4 : |c * (p ⬝ᵥ b)| ≤ 1 / 5 * (1 / 10) := by
      rw [abs_mul]
      have := abs_le.2 ab
      gcongr
    have := abs_le.1 h4
    linarith [bb.1, this.2]
  have hnn : nz p ⬝ᵥ nz p = 1 := nz_mem hpp
  have hPn : P'.mulVec (nz p) = nz p := by simp only [nz, Matrix.mulVec_smul, hp, hPP]
  refine ⟨hpp, dot_self_pos hw, hnn, nz_mem (dot_self_pos hw), ?_, hPn, ?_⟩
  · have h0 : (q - (q ⬝ᵥ nz p) • nz p) ⬝ᵥ nz p = 0 := by
      rw [sub_dotProduct, smul_dotProduct, hnn, smul_eq_mul, mul_one, sub_self]
    rw [dotProduct_comm, nz_dot, h0, mul_zero]
  · rw [nz, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hPn, hq, hPP]

/-- Frames move along a homotopy of rank-two projections. -/
lemma fr_march {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (G : unitInterval × X → Fin 16 → Fin 16 → ℝ) (hG : Continuous G)
    (h1 : ∀ p, Proj2 (Matrix.of (G p))) (a₀ b₀ : V) (h0 : ∀ x, Fr (Matrix.of (G (0, x))) a₀ b₀) :
    ∃ a b : X → V, Continuous a ∧ Continuous b ∧ ∀ x, Fr (Matrix.of (G (1, x))) (a x) (b x) := by
  refine march G hG (by norm_num : (0 : ℝ) < 1 / 10000)
    (fun t => ∃ a b : X → V, Continuous a ∧ Continuous b ∧
      ∀ x, Fr (Matrix.of (G (t, x))) (a x) (b x)) ?_ ?_
  · exact ⟨fun _ => a₀, fun _ => b₀, continuous_const, continuous_const, h0⟩
  · rintro t t' hd ⟨a, b, ha, hb, hf⟩
    have hs : Continuous fun x : X => G (t', x) :=
      hG.comp (continuous_const.prodMk continuous_id)
    have hmv : ∀ c : X → V, Continuous c →
        Continuous fun x => (Matrix.of (G (t', x))).mulVec (c x) := by
      intro c hc
      refine continuous_pi fun i => ?_
      have : ∀ j, Continuous fun x => G (t', x) i j := fun j =>
        (continuous_apply j).comp ((continuous_apply i).comp hs)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact continuous_finset_sum _ fun j _ => (this j).mul ((continuous_apply j).comp hc)
    have hst := fun x => fr_step (P := Matrix.of (G (t, x))) (P' := Matrix.of (G (t', x)))
      (h1 (t', x)).2.1 (fun i j => by
        have h2 := hd x
        rw [dist_comm] at h2
        have h3 := (dist_le_pi_dist (G (t', x) i) (G (t, x) i) j).trans
          ((dist_le_pi_dist (G (t', x)) (G (t, x)) i).trans h2.le)
        rw [Real.dist_eq] at h3
        exact h3) (hf x)
    have cn : ∀ c : X → V, Continuous c → (∀ x, 0 < c x ⬝ᵥ c x) →
        Continuous fun x => nz (c x) := by
      intro c hc h
      rw [← continuousOn_univ]
      exact con_nz hc.continuousOn fun x _ => h x
    have cp := cn _ (hmv a ha) fun x => (hst x).1
    have cd : ∀ c d : X → V, Continuous c → Continuous d → Continuous fun x => c x ⬝ᵥ d x :=
      fun c d hc hd => cont_dot.comp (hc.prodMk hd)
    have cw := cn _ ((hmv b hb).sub ((cd _ _ (hmv b hb) cp).smul cp)) fun x => (hst x).2.1
    exact ⟨_, _, cp, cw, fun x => (hst x).2.2⟩

/-- A frame over the closed upper hemisphere. -/
lemma frame_half (Q : V → Matrix (Fin 16) (Fin 16) ℝ) (hQ : ContinuousOn Q S)
    (hP : ∀ u ∈ S, Proj2 (Q u)) (i : Fin 16) :
    ∃ a b : V → V, ContinuousOn a (S ∩ {u | 0 ≤ u i}) ∧ ContinuousOn b (S ∩ {u | 0 ≤ u i}) ∧
      ∀ u ∈ S ∩ {u | 0 ≤ u i}, Fr (Q u) (a u) (b u) := by
  have hKc : IsCompact (S ∩ {u : V | 0 ≤ u i}) := compact_S.of_isClosed_subset
    (closed_S.inter (isClosed_le continuous_const (continuous_apply i))) fun u hu => hu.1
  have : CompactSpace ↥(S ∩ {u : V | 0 ≤ u i}) := isCompact_iff_compactSpace.1 hKc
  have hq : ContinuousOn (fun u => (fun k l => Q u k l : Fin 16 → Fin 16 → ℝ)) S := by
    refine continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => ?_
    exact (continuous_id.matrix_elem k l).comp_continuousOn hQ
  have hm : ∀ u ∈ S ∩ {u : V | 0 ≤ u i}, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ S :=
    fun u hu t h0 h1 => nz_mem (ct_pos h0 h1 hu.1 hu.2)
  have hΦ := ct_map (K := S ∩ {u : V | 0 ≤ u i}) i _ hq (fun u hu => hu.1) (fun u hu => hu.2) hm
  obtain ⟨a₀, b₀, h00⟩ := (hP _ (nz_mem (by rw [mem_S.1 (single_S i)]; exact one_pos :
    0 < (Pi.single i 1 : V) ⬝ᵥ Pi.single i 1))).frame
  obtain ⟨a, b, ha, hb, hf⟩ := fr_march _ hΦ
    (fun p => hP _ (hm _ p.2.2 _ p.1.2.1 p.1.2.2)) a₀ b₀
    (fun x => by
      show Fr (Q (nz (ct i 0 x))) a₀ b₀
      rw [ct_zero]; exact h00)
  obtain ⟨a', ha', hae⟩ := ext_on a ha
  obtain ⟨b', hb', hbe⟩ := ext_on b hb
  refine ⟨a', b', ha', hb', fun u hu => ?_⟩
  have h2 : Fr (Q (nz (ct i 1 u))) (a ⟨u, hu⟩) (b ⟨u, hu⟩) := hf ⟨u, hu⟩
  rw [ct_one, nz_of_mem hu.1] at h2
  rw [hae u hu, hbe u hu]
  exact h2

/-- The equator. -/
private def Eq0 : Set V := S ∩ {u | u 0 = 0}

lemma neg_E {u : V} (h : u ∈ Eq0) : -u ∈ Eq0 := ⟨neg_S h.1, by
  have : u 0 = 0 := h.2
  simp [this]⟩

lemma pre_sphere (m : ℕ) (hm : 2 ≤ m) :
    IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  refine isPreconnected_sphere ?_ 0 1
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  exact_mod_cast hm

lemma pre_E : IsPreconnected Eq0 := by
  have h := (pre_sphere 15 (by norm_num)).image
    (fun y => (Fin.cons 0 (fun j => y j) : V)) (by
      refine Continuous.continuousOn (continuous_pi fun j => ?_)
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]; fun_prop)
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one] at h
  convert h using 1
  ext u
  constructor
  · rintro ⟨h1, h2⟩
    have h2 : u 0 = 0 := h2
    refine ⟨WithLp.toLp 2 (fun j => u j.succ), ?_, ?_⟩
    · have h1 : ∑ i, u i * u i = 1 := h1
      rw [Fin.sum_univ_succ, h2] at h1
      simp only [mem_setOf_eq, pow_two]
      linarith
    · funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [h2]
      · simp
  · rintro ⟨y, hy, rfl⟩
    simp only [mem_setOf_eq, pow_two] at hy
    refine ⟨?_, by simp⟩
    show ∑ i, _ = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    linarith

lemma pre_F : IsPreconnected (Eq0 ∩ {u | u 1 = 0}) := by
  have h := (pre_sphere 14 (by norm_num)).image
    (fun y => (Fin.cons 0 (Fin.cons 0 (fun j => y j) : Fin 15 → ℝ) : V)) (by
      refine Continuous.continuousOn (continuous_pi fun j => ?_)
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]
        refine Fin.cases ?_ (fun l => ?_) k
        · simp only [Fin.cons_zero]; exact continuous_const
        · simp only [Fin.cons_succ]; fun_prop)
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one] at h
  convert h using 1
  ext u
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h2 : u 0 = 0 := h2
    have h3 : u (Fin.succ 0) = 0 := h3
    refine ⟨WithLp.toLp 2 (fun j => u j.succ.succ), ?_, ?_⟩
    · have h1 : ∑ i, u i * u i = 1 := h1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h2, h3] at h1
      simp only [mem_setOf_eq, pow_two]
      linarith
    · funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [h2]
      · refine Fin.cases ?_ (fun l => ?_) k
        · simp only [Fin.cons_succ, Fin.cons_zero, h3]
        · simp
  · rintro ⟨y, hy, rfl⟩
    simp only [mem_setOf_eq, pow_two] at hy
    refine ⟨⟨?_, by simp⟩, ?_⟩
    · show ∑ i, _ = _
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith
    · show (Fin.cons 0 (Fin.cons 0 (fun j => y j) : Fin 15 → ℝ) : V) (Fin.succ 0) = 0
      simp only [Fin.cons_succ, Fin.cons_zero]

lemma closed_E : IsClosed Eq0 :=
  closed_S.inter (isClosed_eq (continuous_apply 0) continuous_const)

lemma ct_E : ∀ u ∈ Eq0, 0 ≤ u 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct 1 t u) ∈ Eq0 := by
  intro u hu h1 t h0 ht
  refine ⟨nz_mem (ct_pos h0 ht hu.1 h1), ?_⟩
  have h2 : u 0 = 0 := hu.2
  have h3 : (Pi.single 1 1 : V) 0 = 0 := Pi.single_eq_of_ne (by decide) _
  simp [nz, ct, h2, h3]

/-- The transition angle of a frame along the equator. -/
lemma angle (a b : V → V) (ha : ContinuousOn a Eq0) (hb : ContinuousOn b Eq0)
    (Q : V → Matrix (Fin 16) (Fin 16) ℝ) (hP : ∀ u ∈ S, Proj2 (Q u)) (he : ∀ u ∈ S, Q (-u) = Q u)
    (hf : ∀ u ∈ Eq0, Fr (Q u) (a u) (b u)) :
    ∃ θ : V → ℝ, ContinuousOn θ Eq0 ∧
      ((∃ k : ℤ, ∀ u ∈ Eq0, θ (-u) = 2 * Real.pi * k - θ u ∧
          a (-u) = Real.cos (θ u) • a u + Real.sin (θ u) • b u ∧
          b (-u) = -Real.sin (θ u) • a u + Real.cos (θ u) • b u) ∨
        (∀ u ∈ Eq0, θ (-u) = θ u ∧
          a (-u) = Real.cos (θ u) • a u + Real.sin (θ u) • b u ∧
          b (-u) = Real.sin (θ u) • a u + -Real.cos (θ u) • b u)) := by
  have hcn : ∀ c : V → V, ContinuousOn c Eq0 → ContinuousOn (fun u => c (-u)) Eq0 := fun c hc =>
    hc.comp continuous_neg.continuousOn fun u hu => neg_E hu
  obtain ⟨p, hp⟩ : ∃ p : V → ℝ, ∀ u, p u = a (-u) ⬝ᵥ a u := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : V → ℝ, ∀ u, q u = a (-u) ⬝ᵥ b u := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : V → ℝ, ∀ u, r u = b (-u) ⬝ᵥ a u := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : V → ℝ, ∀ u, s u = b (-u) ⬝ᵥ b u := ⟨_, fun _ => rfl⟩
  have cp : ContinuousOn p Eq0 := (con_dot (hcn a ha) ha).congr fun u _ => hp u
  have cq : ContinuousOn q Eq0 := (con_dot (hcn a ha) hb).congr fun u _ => hq u
  have cr : ContinuousOn r Eq0 := (con_dot (hcn b hb) ha).congr fun u _ => hr u
  have cs : ContinuousOn s Eq0 := (con_dot (hcn b hb) hb).congr fun u _ => hs u
  have pn : ∀ u, p (-u) = p u := fun u => by rw [hp, hp, neg_neg, dotProduct_comm]
  have qn : ∀ u, q (-u) = r u := fun u => by rw [hq, hr, neg_neg, dotProduct_comm]
  have sa : ∀ u ∈ Eq0, a (-u) = p u • a u + q u • b u := fun u hu => by
    rw [hp, hq]
    exact (hf u hu).span (hP u hu.1) (by rw [← he u hu.1]; exact (hf _ (neg_E hu)).2.2.2.1)
  have sb : ∀ u ∈ Eq0, b (-u) = r u • a u + s u • b u := fun u hu => by
    rw [hr, hs]
    exact (hf u hu).span (hP u hu.1) (by rw [← he u hu.1]; exact (hf _ (neg_E hu)).2.2.2.2)
  have dd : ∀ u ∈ Eq0, ∀ x y z w : ℝ,
      (x • a u + y • b u) ⬝ᵥ (z • a u + w • b u) = x * z + y * w := by
    intro u hu x y z w
    obtain ⟨h1, h2, h3, -, -⟩ := hf u hu
    have h4 : b u ⬝ᵥ a u = 0 := by rw [dotProduct_comm]; exact h3
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h4,
      smul_eq_mul]
    ring
  have e1 : ∀ u ∈ Eq0, p u * p u + q u * q u = 1 := fun u hu => by
    rw [← dd u hu, ← sa u hu]; exact (hf _ (neg_E hu)).1
  have e2 : ∀ u ∈ Eq0, r u * r u + s u * s u = 1 := fun u hu => by
    rw [← dd u hu, ← sb u hu]; exact (hf _ (neg_E hu)).2.1
  have e3 : ∀ u ∈ Eq0, p u * r u + q u * s u = 0 := fun u hu => by
    rw [← dd u hu, ← sa u hu, ← sb u hu]; exact (hf _ (neg_E hu)).2.2.1
  -- the determinant has a constant sign
  have hD : ∀ u ∈ Eq0, p u * s u - q u * r u = 1 ∨ p u * s u - q u * r u = -1 := fun u hu => by
    have : (p u * s u - q u * r u) ^ 2 = 1 := by
      linear_combination (r u * r u + s u * s u) * e1 u hu + e2 u hu
        - (p u * r u + q u * s u) * e3 u hu
    have h2 : (p u * s u - q u * r u - 1) * (p u * s u - q u * r u + 1) = 0 := by
      linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · left; linarith
    · right; linarith
  have hDc : (∀ u ∈ Eq0, p u * s u - q u * r u = 1) ∨
      (∀ u ∈ Eq0, p u * s u - q u * r u = -1) := by
    obtain ⟨k, hk⟩ := int_const pre_E (fun u => p u * s u - q u * r u)
      ((cp.mul cs).sub (cq.mul cr)) (fun u hu => by
        rcases hD u hu with h | h
        · exact ⟨1, by rw [h]; norm_num⟩
        · exact ⟨-1, by rw [h]; norm_num⟩)
    rcases Eq0.eq_empty_or_nonempty with h | ⟨u₀, h0⟩
    · left; rw [h]; simp
    · rcases hD u₀ h0 with h | h
      · left; intro u hu; rw [hk u hu, ← hk u₀ h0]; exact h
      · right; intro u hu; rw [hk u hu, ← hk u₀ h0]; exact h
  -- the angle on the closed half of the equator
  obtain ⟨φ, hφ, hφe⟩ := lift_half (E := Eq0) (fun u hu => hu.1) closed_E 1 ct_E
    (fun u => (p u : ℂ) + (q u : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn cp).add
      ((Complex.continuous_ofReal.comp_continuousOn cq).mul continuousOn_const))
    (fun u hu => by
      rw [Complex.norm_add_mul_I, pow_two, pow_two, e1 u hu, Real.sqrt_one])
  have hc : ∀ u ∈ Eq0, 0 ≤ u 1 → p u = Real.cos (φ u) := fun u hu h1 => by
    have := congrArg Complex.re (hφe u ⟨hu, h1⟩)
    rw [Complex.exp_ofReal_mul_I_re] at this
    simpa using this
  have hsn : ∀ u ∈ Eq0, 0 ≤ u 1 → q u = Real.sin (φ u) := fun u hu h1 => by
    have := congrArg Complex.im (hφe u ⟨hu, h1⟩)
    rw [Complex.exp_ofReal_mul_I_im] at this
    simpa using this
  have hEn : ∀ u ∈ Eq0, -u ∈ Eq0 := fun u hu => neg_E hu
  have hFn : ∀ u ∈ Eq0 ∩ {u : V | u 1 = 0}, -u ∈ Eq0 ∩ {u : V | u 1 = 0} := fun u hu =>
    ⟨neg_E hu.1, by have : u 1 = 0 := hu.2; simp [this]⟩
  have hFs : ∀ u ∈ Eq0 ∩ {u : V | u 1 = 0}, 0 ≤ u 1 := fun u hu => (hu.2 : u 1 = 0).ge
  have cF : ContinuousOn φ (Eq0 ∩ {u : V | u 1 = 0}) := hφ.mono fun u hu => ⟨hu.1, hFs u hu⟩
  have cFn : ContinuousOn (fun u => φ (-u)) (Eq0 ∩ {u : V | u 1 = 0}) :=
    cF.comp continuous_neg.continuousOn hFn
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rcases hDc with hD1 | hD1
  · have hsp : ∀ u ∈ Eq0, s u = p u := fun u hu => by
      linear_combination -s u * e1 u hu + p u * hD1 u hu + q u * e3 u hu
    have hrq : ∀ u ∈ Eq0, r u = -q u := fun u hu => by
      linear_combination -r u * e1 u hu + p u * e3 u hu - q u * hD1 u hu
    obtain ⟨k, hk⟩ := int_const pre_F (fun u => (φ u + φ (-u)) / (2 * Real.pi))
      ((cF.add cFn).div_const _) (fun u hu => by
        have h1 : Real.cos (φ u + φ (-u)) = 1 := by
          rw [Real.cos_add, ← hc u hu.1 (hFs u hu), ← hc _ (hFn u hu).1 (hFs _ (hFn u hu)),
            ← hsn u hu.1 (hFs u hu), ← hsn _ (hFn u hu).1 (hFs _ (hFn u hu)), pn, qn,
            hrq u hu.1]
          linear_combination e1 u hu.1
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
        exact ⟨n, by rw [← hn, mul_div_cancel_right₀ _ hpi]⟩)
    obtain ⟨θ, hθ, hθn, hθe⟩ := glue hEn 1 (fun x : ℝ => 2 * Real.pi * k - x) (by fun_prop)
      (fun y => by ring) φ hφ (fun u hu h1 => by
        have := hk u ⟨hu, h1⟩
        rw [div_eq_iff hpi] at this
        linarith)
    have hcs : ∀ u ∈ Eq0, p u = Real.cos (θ u) ∧ q u = Real.sin (θ u) := by
      intro u hu
      rcases le_total 0 (u 1) with h | h
      · rw [hθe u h]; exact ⟨hc u hu h, hsn u hu h⟩
      · have h' : 0 ≤ (-u) 1 := by simpa using h
        have t1 := hθn (-u) (neg_E hu)
        rw [neg_neg, hθe _ h'] at t1
        have t2 : θ u = k * (2 * Real.pi) - φ (-u) := by rw [t1]; ring
        rw [t2, Real.cos_int_mul_two_pi_sub, Real.sin_int_mul_two_pi_sub, ← hc _ (neg_E hu) h',
          ← hsn _ (neg_E hu) h', pn, qn, hrq u hu]
        simp
    refine ⟨θ, hθ, Or.inl ⟨k, fun u hu => ⟨hθn u hu, ?_, ?_⟩⟩⟩
    · rw [← (hcs u hu).1, ← (hcs u hu).2]; exact sa u hu
    · rw [← (hcs u hu).1, ← (hcs u hu).2, ← hrq u hu]
      conv_rhs => rw [← hsp u hu]
      exact sb u hu
  · have hsp : ∀ u ∈ Eq0, s u = -p u := fun u hu => by
      linear_combination -s u * e1 u hu + p u * hD1 u hu + q u * e3 u hu
    have hrq : ∀ u ∈ Eq0, r u = q u := fun u hu => by
      linear_combination -r u * e1 u hu + p u * e3 u hu - q u * hD1 u hu
    obtain ⟨k, hk⟩ := int_const pre_F (fun u => (φ u - φ (-u)) / (2 * Real.pi))
      ((cF.sub cFn).div_const _) (fun u hu => by
        have h1 : Real.cos (φ u - φ (-u)) = 1 := by
          rw [Real.cos_sub, ← hc u hu.1 (hFs u hu), ← hc _ (hFn u hu).1 (hFs _ (hFn u hu)),
            ← hsn u hu.1 (hFs u hu), ← hsn _ (hFn u hu).1 (hFs _ (hFn u hu)), pn, qn,
            hrq u hu.1]
          linear_combination e1 u hu.1
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
        exact ⟨n, by rw [← hn, mul_div_cancel_right₀ _ hpi]⟩)
    obtain ⟨θ, hθ, hθn, hθe⟩ := glue hEn 1 (fun x : ℝ => x) continuous_id
      (fun y => rfl) φ hφ (fun u hu h1 => by
        have t1 := hk u ⟨hu, h1⟩
        have t2 := hk (-u) (hFn u ⟨hu, h1⟩)
        simp only [neg_neg] at t1 t2
        have t3 : (φ u - φ (-u)) / (2 * Real.pi) = 0 := by
          have : (φ (-u) - φ u) / (2 * Real.pi) = -((φ u - φ (-u)) / (2 * Real.pi)) := by ring
          linarith
        rw [div_eq_zero_iff, or_iff_left hpi] at t3
        linarith)
    have hcs : ∀ u ∈ Eq0, p u = Real.cos (θ u) ∧ q u = Real.sin (θ u) := by
      intro u hu
      rcases le_total 0 (u 1) with h | h
      · rw [hθe u h]; exact ⟨hc u hu h, hsn u hu h⟩
      · have h' : 0 ≤ (-u) 1 := by simpa using h
        have t1 := hθn (-u) (neg_E hu)
        rw [neg_neg, hθe _ h'] at t1
        rw [t1, ← hc _ (neg_E hu) h', ← hsn _ (neg_E hu) h', pn, qn, hrq u hu]
        exact ⟨rfl, rfl⟩
    refine ⟨θ, hθ, Or.inr fun u hu => ⟨hθn u hu, ?_, ?_⟩⟩
    · rw [← (hcs u hu).1, ← (hcs u hu).2]; exact sa u hu
    · rw [← (hcs u hu).1, ← (hcs u hu).2, ← hsp u hu]
      conv_rhs => rw [← hrq u hu]
      exact sb u hu

lemma Fr.rot {P : Matrix (Fin 16) (Fin 16) ℝ} {a b : V} (h : Fr P a b) (x : ℝ) :
    Fr P (Real.cos x • a + Real.sin x • b) (-Real.sin x • a + Real.cos x • b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h6 : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact h3
  have := Real.sin_sq_add_cos_sq x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    linear_combination this
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    linear_combination this
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    ring
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h4, h5]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h4, h5]

/-- The great circle through a unit vector and a unit vector of its plane stays tangent to the planes. -/
private def Dual (Q : V → Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, (Q u).mulVec w = w → ∀ x : ℝ,
    Real.cos x • u + Real.sin x • w ∈ S ∧
    -Real.sin x • u + Real.cos x • w ∈ S ∧
    (Q (Real.cos x • u + Real.sin x • w)).mulVec (-Real.sin x • u + Real.cos x • w) =
      -Real.sin x • u + Real.cos x • w

lemma Dual.congr {Q Q' : V → Matrix (Fin 16) (Fin 16) ℝ} (h : ∀ u, ∑ i, u i * u i = 1 → Q u = Q' u)
    (hD : Dual Q) : Dual Q' := by
  intro u hu w hw hq x
  rw [← h u hu] at hq
  obtain ⟨h1, h2, h3⟩ := hD u hu w hw hq x
  exact ⟨h1, h2, by rw [← h _ h1]; exact h3⟩

/-- A continuous logarithm of a constant function is constant. -/
lemma log_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (f : X → ℂ)
    (hf : Continuous f) (c : ℂ) (h : ∀ x, Complex.exp (f x) = c) (x y : X) : f x = f y := by
  have h1 : ∀ z, ∃ n : ℤ, f z = f y + n * (2 * Real.pi * Complex.I) := fun z =>
    Complex.exp_eq_exp_iff_exists_int.1 ((h z).trans (h y).symm)
  choose n hn using h1
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hnc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : (fun z => (n z : ℝ)) = fun z => (f z - f y).im / (2 * Real.pi) := by
      funext z
      rw [hn z, eq_div_iff hp]
      simp
    show Continuous fun z => (n z : ℝ)
    rw [this]
    exact (Complex.continuous_im.comp (hf.sub continuous_const)).div_const _
  have h2 := PreconnectedSpace.constant ‹_› hnc (x := x) (y := y)
  have h3 := hn y
  rw [hn x, h2, ← h3]

/-- The two parities that a frame cannot have, by the winding of the great circles. -/
lemma wind (L : ℝ → ℝ → ℂ) (hL : Continuous fun p : ℝ × ℝ => L p.1 p.2)
    (g : ℝ → ℝ → ℂ) (hg : ∀ y x, Complex.exp (L y x) = g y x) (hn : ∀ y x, g y x ≠ 0)
    (g0 : ∀ y, g y 0 = Complex.exp (y * Complex.I))
    (gp : ∀ y x, g (y + Real.pi) x = -g y (-x))
    (h : (∀ y x, g y (x + Real.pi) = -g y x) ∨
      ∀ y, g y Real.pi = -Complex.exp (-(y * Complex.I))) : False := by
  have hc : ∀ {X : Type} [TopologicalSpace X] (a b : X → ℝ), Continuous a → Continuous b →
      Continuous fun z => L (a z) (b z) := fun a b ha hb => hL.comp (ha.prodMk hb)
  rcases h with h | h
  · have k1 := log_const (fun p : ℝ × ℝ => L p.1 (p.2 + Real.pi) - L p.1 p.2)
      ((hc _ _ continuous_fst (continuous_snd.add continuous_const)).sub
        (hc _ _ continuous_fst continuous_snd)) (-1)
      (fun p => by rw [Complex.exp_sub, hg, hg, h, neg_div, div_self (hn _ _)])
    have k2 := log_const (fun x : ℝ => L (0 + Real.pi) x - L 0 (-x))
      ((hc _ _ continuous_const continuous_id).sub (hc _ _ continuous_const continuous_neg)) (-1)
      (fun x => by rw [Complex.exp_sub, hg, hg, gp, neg_div, div_self (hn _ _)])
    have e1 := k1 (0 + Real.pi, 0) (0, -Real.pi)
    have e2 := k2 Real.pi 0
    have e3 := k1 (0, -Real.pi) (0, 0)
    simp only [zero_add, neg_zero, neg_add_cancel] at e1 e2 e3
    have e4 : L 0 Real.pi - L 0 0 = 0 := by linear_combination -(1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2 - e3
    have e5 : Complex.exp (L 0 Real.pi - L 0 0) = -1 := by
      have := h 0 0
      rw [zero_add] at this
      rw [Complex.exp_sub, hg, hg, this, neg_div, div_self (hn _ _)]
    rw [e4, Complex.exp_zero] at e5
    norm_num at e5
  · have gpp : ∀ y x, g (y + 2 * Real.pi) x = g y x := fun y x => by
      rw [show y + 2 * Real.pi = y + Real.pi + Real.pi by ring, gp, gp, neg_neg, neg_neg]
    have k1 := log_const (fun y : ℝ => L y 0 - y * Complex.I)
      ((hc _ _ continuous_id continuous_const).sub (by fun_prop)) 1
      (fun y => by rw [Complex.exp_sub, hg, g0, div_self (Complex.exp_ne_zero _)])
    have k2 := log_const (fun y : ℝ => L y Real.pi + y * Complex.I)
      ((hc _ _ continuous_id continuous_const).add (by fun_prop)) (-1)
      (fun y => by rw [Complex.exp_add, hg, h, neg_mul, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero])
    have k3 := log_const (fun x : ℝ => L (0 + 2 * Real.pi) x - L 0 x)
      ((hc _ _ continuous_const continuous_id).sub (hc _ _ continuous_const continuous_id)) 1
      (fun x => by rw [Complex.exp_sub, hg, hg, gpp, div_self (hn _ _)])
    have e1 := k1 (0 + 2 * Real.pi) 0
    have e2 := k2 (0 + 2 * Real.pi) 0
    have e3 := k3 Real.pi 0
    have e4 : (Real.pi : ℂ) * Complex.I = 0 := by
      push_cast at e1 e2
      linear_combination (1 / 4 : ℂ) * e2 - (1 / 4 : ℂ) * e1 - (1 / 4 : ℂ) * e3
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) e4

/-- An even unit section over the closed hemisphere is impossible. -/
lemma even_bad (Q : V → Matrix (Fin 16) (Fin 16) ℝ) (hP : ∀ u ∈ S, Proj2 (Q u))
    (he : ∀ u ∈ S, Q (-u) = Q u) (hD : Dual Q) (t r : V → V)
    (ht : ContinuousOn t (S ∩ {u | 0 ≤ u 0})) (hr : ContinuousOn r (S ∩ {u | 0 ≤ u 0}))
    (h1 : ∀ u ∈ S ∩ {u | 0 ≤ u 0}, Fr (Q u) (t u) (r u)) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (h3 : ∀ u ∈ Eq0, t (-u) = t u ∧ r (-u) = ε • r u) : False := by
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  obtain ⟨p, hp, hpn, hpe⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => x) continuous_id
    (fun _ => rfl) t ht (fun u hu h => (h3 u ⟨hu, h⟩).1)
  obtain ⟨q, hq, hqn, hqe⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => ε • x)
    (continuous_const_smul ε) (fun _ => by rw [smul_smul, hεε, one_smul]) r hr
    (fun u hu h => (h3 u ⟨hu, h⟩).2)
  have key : ∀ u ∈ S, Fr (Q u) (p u) (q u) := by
    intro u hu
    rcases le_total 0 (u 0) with h | h
    · rw [hpe u h, hqe u h]; exact h1 u ⟨hu, h⟩
    · have h' : 0 ≤ (-u) 0 := by simpa using h
      have g1 := hpn (-u) (neg_S hu)
      have g2 := hqn (-u) (neg_S hu)
      rw [neg_neg, hpe _ h'] at g1
      rw [neg_neg, hqe _ h'] at g2
      have hh := h1 (-u) ⟨neg_S hu, h'⟩
      rw [he u hu] at hh
      obtain ⟨f1, f2, f3, f4, f5⟩ := hh
      rw [g1, g2]
      exact ⟨f1, by rw [smul_dotProduct, dotProduct_smul, f2, smul_smul, hεε, one_smul],
        by rw [dotProduct_smul, f3, smul_zero], f4, by rw [Matrix.mulVec_smul, f5]⟩
  obtain ⟨e, heS⟩ : ∃ e : V, e ∈ S := ⟨_, single_S 0⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → V, ∀ y, w y = Real.cos y • p e + Real.sin y • q e := ⟨_, fun _ => rfl⟩
  have hwF : ∀ y, w y ∈ S ∧ (Q e).mulVec (w y) = w y := fun y => by
    rw [hw]; exact ⟨((key e heS).rot y).1, ((key e heS).rot y).2.2.2.1⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ → V, ∀ y x, c y x = Real.cos x • e + Real.sin x • w y :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ → V, ∀ y x, d y x = -Real.sin x • e + Real.cos x • w y :=
    ⟨_, fun _ _ => rfl⟩
  have hcd : ∀ y x, c y x ∈ S ∧ d y x ∈ S ∧ (Q (c y x)).mulVec (d y x) = d y x := fun y x => by
    rw [hc, hd]; exact hD e heS (w y) (hwF y).1 (hwF y).2 x
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℂ, ∀ y x, g y x =
      ((d y x ⬝ᵥ p (c y x) : ℝ) : ℂ) + ((d y x ⬝ᵥ q (c y x) : ℝ) : ℂ) * Complex.I :=
    ⟨_, fun _ _ => rfl⟩
  have wn : ∀ y, w (y + Real.pi) = -w y := fun y => by
    rw [hw, hw, Real.cos_add_pi, Real.sin_add_pi]; module
  have cw : Continuous w := by
    rw [show w = _ from funext hw]; fun_prop
  have cc : Continuous fun z : ℝ × ℝ => c z.1 z.2 := by
    simp only [hc]
    exact ((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
      ((Real.continuous_sin.comp continuous_snd).smul (cw.comp continuous_fst))
  have cd : Continuous fun z : ℝ × ℝ => d z.1 z.2 := by
    simp only [hd]
    exact ((Real.continuous_sin.comp continuous_snd).neg.smul continuous_const).add
      ((Real.continuous_cos.comp continuous_snd).smul (cw.comp continuous_fst))
  have cp : Continuous fun z : ℝ × ℝ => p (c z.1 z.2) :=
    hp.comp_continuous cc fun z => (hcd _ _).1
  have cq : Continuous fun z : ℝ × ℝ => q (c z.1 z.2) :=
    hq.comp_continuous cc fun z => (hcd _ _).1
  have cg : Continuous fun z : ℝ × ℝ => g z.1 z.2 := by
    simp only [hg]
    exact (Complex.continuous_ofReal.comp (cont_dot.comp (cd.prodMk cp))).add
      ((Complex.continuous_ofReal.comp (cont_dot.comp (cd.prodMk cq))).mul continuous_const)
  have gn : ∀ y x, g y x ≠ 0 := by
    intro y x h
    obtain ⟨s1, s2, s3⟩ := hcd y x
    have e1 := (key _ s1).span (hP _ s1) s3
    rw [hg] at h
    have r1 := congrArg Complex.re h
    have r2 := congrArg Complex.im h
    simp at r1 r2
    rw [r1, r2, zero_smul, zero_smul, add_zero] at e1
    rw [mem_S, e1, zero_dotProduct] at s2
    exact zero_ne_one s2
  -- the logarithm
  let G : ℂ → ℂ := fun z => g z.re z.im
  have hG : Continuous G := cg.comp (Complex.continuous_re.prodMk Complex.continuous_im)
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    change SimplyConnectedSpace (Set.univ : Set ℂ)
    let _ : ContractibleSpace (Set.univ : Set ℂ) :=
      (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
    infer_instance
  obtain ⟨L, hL, hLift⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hG.continuousOn (by
      rintro ⟨z, -, hz⟩
      exact gn _ _ hz)
  have hLc : Continuous L := continuousOn_univ.mp hL
  have he' (z : ℂ) : Complex.exp (L z) = G z := hLift (Set.mem_univ z)
  refine wind (fun y x => L (y + x * Complex.I)) (hLc.comp (by fun_prop)) g
    (fun y x => by rw [he']; simp [G]) gn ?_ ?_ ?_
  · intro y
    have h0 : c y 0 = e := by rw [hc]; simp
    have h0' : d y 0 = w y := by rw [hd]; simp
    obtain ⟨f1, f2, f3, -, -⟩ := key e heS
    have f4 : q e ⬝ᵥ p e = 0 := by rw [dotProduct_comm]; exact f3
    rw [hg, h0, h0', hw, Complex.exp_mul_I]
    simp only [add_dotProduct, smul_dotProduct, f1, f2, f3, f4, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, Complex.ofReal_cos, Complex.ofReal_sin]
  · intro y x
    have h0 : c (y + Real.pi) x = c y (-x) := by
      rw [hc, hc, wn, Real.cos_neg, Real.sin_neg]; module
    have h0' : d (y + Real.pi) x = -d y (-x) := by
      rw [hd, hd, wn, Real.cos_neg, Real.sin_neg]; module
    rw [hg, hg, h0, h0', neg_dotProduct, neg_dotProduct]
    push_cast; ring
  · have h0 : ∀ y x, c y (x + Real.pi) = -c y x := fun y x => by
      rw [hc, hc, Real.cos_add_pi, Real.sin_add_pi]; module
    have h0' : ∀ y x, d y (x + Real.pi) = -d y x := fun y x => by
      rw [hd, hd, Real.cos_add_pi, Real.sin_add_pi]; module
    have hx : ∀ y x, g y (x + Real.pi) = ((-(d y x ⬝ᵥ p (c y x)) : ℝ) : ℂ) +
        ((-(ε * (d y x ⬝ᵥ q (c y x))) : ℝ) : ℂ) * Complex.I := fun y x => by
      rw [hg, h0, h0', hpn _ (hcd y x).1, hqn _ (hcd y x).1, neg_dotProduct, neg_dotProduct,
        dotProduct_smul, smul_eq_mul]
    rcases hε with h | h
    · left
      intro y x
      rw [hx, hg, h]
      push_cast; ring
    · right
      intro y
      have c0 : c y 0 = e := by rw [hc]; simp
      have d0 : d y 0 = w y := by rw [hd]; simp
      obtain ⟨f1, f2, f3, -, -⟩ := key e heS
      have f4 : q e ⬝ᵥ p e = 0 := by rw [dotProduct_comm]; exact f3
      have h5 := hx y 0
      rw [zero_add] at h5
      rw [h5, h, c0, d0, hw, show -((y : ℂ) * Complex.I) = (-(y : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp only [add_dotProduct, smul_dotProduct, f1, f2, f3, f4, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add]
      push_cast; ring

theorem split (Q : V → Matrix (Fin 16) (Fin 16) ℝ) (hQ : ContinuousOn Q S)
    (he : ∀ u ∈ S, Q (-u) = Q u) (hP : ∀ u ∈ S, Proj2 (Q u))
    (hD : Dual Q) :
    ∃ s₁ s₂ : V → V, ContinuousOn s₁ S ∧ ContinuousOn s₂ S ∧
      (∀ u ∈ S, s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) ∧ ∀ u ∈ S, Fr (Q u) (s₁ u) (s₂ u) := by
  obtain ⟨a, b, ha, hb, hf⟩ := frame_half Q hQ hP 0
  have hEH : Eq0 ⊆ S ∩ {u : V | 0 ≤ u 0} := fun u hu => ⟨hu.1, (hu.2 : u 0 = 0).ge⟩
  obtain ⟨θ, hθ, hcase⟩ := angle a b (ha.mono hEH) (hb.mono hEH) Q hP he fun u hu => hf u (hEH hu)
  obtain ⟨α, hα⟩ := ContinuousMap.exists_restrict_eq closed_E
    (⟨Eq0.restrict fun u => θ u / 2, by
      exact continuousOn_iff_continuous_restrict.1 (hθ.div_const 2)⟩ : C(↥Eq0, ℝ))
  have hαe : ∀ u ∈ Eq0, α u = θ u / 2 := fun u hu => congrArg (fun f => f ⟨u, hu⟩) hα
  have cα : ContinuousOn (fun u => α u) (S ∩ {u : V | 0 ≤ u 0}) := α.continuous.continuousOn
  have cc := Real.continuous_cos.comp_continuousOn cα
  have cs := Real.continuous_sin.comp_continuousOn cα
  obtain ⟨t₁, ht1⟩ : ∃ t : V → V, ∀ u, t u = Real.cos (α u) • a u + Real.sin (α u) • b u :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t₂, ht2⟩ : ∃ t : V → V, ∀ u, t u = -Real.sin (α u) • a u + Real.cos (α u) • b u :=
    ⟨_, fun _ => rfl⟩
  have c1 : ContinuousOn t₁ (S ∩ {u : V | 0 ≤ u 0}) :=
    ((cc.smul ha).add (cs.smul hb)).congr fun u _ => ht1 u
  have c2 : ContinuousOn t₂ (S ∩ {u : V | 0 ≤ u 0}) :=
    ((cs.neg.smul ha).add (cc.smul hb)).congr fun u _ => ht2 u
  have hF : ∀ u ∈ S ∩ {u : V | 0 ≤ u 0}, Fr (Q u) (t₁ u) (t₂ u) := fun u hu => by
    rw [ht1, ht2]; exact (hf u hu).rot _
  rcases hcase with ⟨k, hk⟩ | hk
  · have hA : ∀ u ∈ Eq0, ∀ ε : ℝ, Real.cos (Real.pi * k + θ u / 2) = ε * Real.cos (θ u / 2) →
        Real.sin (Real.pi * k + θ u / 2) = ε * Real.sin (θ u / 2) →
        t₁ (-u) = ε • t₁ u ∧ t₂ (-u) = ε • t₂ u := by
      intro u hu ε e1 e2
      obtain ⟨k1, k2, k3⟩ := hk u hu
      have h1 : Real.pi * k + θ u / 2 = α (-u) + θ u := by
        rw [hαe _ (neg_E hu), k1]; ring
      rw [h1, Real.cos_add] at e1
      rw [h1, Real.sin_add] at e2
      constructor
      · rw [ht1, ht1, k2, k3, hαe u hu]
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination a u j * e1 + b u j * e2
      · rw [ht2, ht2, k2, k3, hαe u hu]
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination b u j * e1 - a u j * e2
    rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
    · exfalso
      refine even_bad Q hP he hD t₁ t₂ c1 c2 hF 1 (Or.inl rfl) fun u hu => ?_
      have e : Real.pi * k + θ u / 2 = θ u / 2 + m * (2 * Real.pi) := by
        rw [hm]; push_cast; ring
      have := hA u hu 1 (by rw [e, Real.cos_add_int_mul_two_pi, one_mul])
        (by rw [e, Real.sin_add_int_mul_two_pi, one_mul])
      exact ⟨by rw [this.1, one_smul], this.2⟩
    · have hodd : ∀ u ∈ Eq0, t₁ (-u) = -t₁ u ∧ t₂ (-u) = -t₂ u := by
        intro u hu
        have e : Real.pi * k + θ u / 2 = θ u / 2 + Real.pi + m * (2 * Real.pi) := by
          rw [hm]; push_cast; ring
        have := hA u hu (-1) (by rw [e, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]; ring)
          (by rw [e, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]; ring)
        simpa using this
      obtain ⟨σ₁, hs1, hn1, hh1⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => -x) continuous_neg
        (fun _ => neg_neg _) t₁ c1 (fun u hu h => (hodd u ⟨hu, h⟩).1)
      obtain ⟨σ₂, hs2, hn2, hh2⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => -x) continuous_neg
        (fun _ => neg_neg _) t₂ c2 (fun u hu h => (hodd u ⟨hu, h⟩).2)
      refine ⟨σ₁, σ₂, hs1, hs2, fun u hu => ⟨hn1 u hu, hn2 u hu⟩, fun u hu => ?_⟩
      rcases le_total 0 (u 0) with h | h
      · rw [hh1 u h, hh2 u h]; exact hF u ⟨hu, h⟩
      · have h' : 0 ≤ (-u) 0 := by simpa using h
        have g1 := hn1 (-u) (neg_S hu)
        have g2 := hn2 (-u) (neg_S hu)
        rw [neg_neg, hh1 _ h'] at g1
        rw [neg_neg, hh2 _ h'] at g2
        have hh := hF (-u) ⟨neg_S hu, h'⟩
        rw [he u hu] at hh
        obtain ⟨f1, f2, f3, f4, f5⟩ := hh
        rw [g1, g2]
        exact ⟨by simpa using f1, by simpa using f2, by simpa using f3,
          by rw [Matrix.mulVec_neg, f4], by rw [Matrix.mulVec_neg, f5]⟩
  · exfalso
    refine even_bad Q hP he hD t₁ t₂ c1 c2 hF (-1) (Or.inr rfl) fun u hu => ?_
    obtain ⟨k1, k2, k3⟩ := hk u hu
    have h1 : α (-u) = θ u / 2 := by rw [hαe _ (neg_E hu), k1]
    have h2 : θ u / 2 = θ u - θ u / 2 := by ring
    have e1 : Real.cos (θ u / 2) = Real.cos (θ u) * Real.cos (θ u / 2) +
        Real.sin (θ u) * Real.sin (θ u / 2) := by rw [← Real.cos_sub, ← h2]
    have e2 : Real.sin (θ u / 2) = Real.sin (θ u) * Real.cos (θ u / 2) -
        Real.cos (θ u) * Real.sin (θ u / 2) := by rw [← Real.sin_sub, ← h2]
    constructor
    · rw [ht1, ht1, k2, k3, hαe u hu, h1]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -a u j * e1 - b u j * e2
    · rw [ht2, ht2, k2, k3, hαe u hu, h1]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -a u j * e2 + b u j * e1

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T1

/-- Odd orthonormal sections of an even rank-two tangent projection field. -/
theorem top :
  ∀ Q : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → Q (-u) = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.Dual Q →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).trace = 2) →
    ∃ s₁ s₂ : (Fin 16 → ℝ) → (Fin 16 → ℝ),
      ContinuousOn s₁ {u | ∑ i, u i * u i = 1} ∧
      ContinuousOn s₂ {u | ∑ i, u i * u i = 1} ∧
      (∀ u, ∑ i, u i * u i = 1 → s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) ∧
      (∀ u, ∑ i, u i * u i = 1 →
        ∑ i, s₁ u i * s₁ u i = 1 ∧
        ∑ i, s₂ u i * s₂ u i = 1 ∧
        ∑ i, s₁ u i * s₂ u i = 0 ∧
        (Q u).mulVec (s₁ u) = s₁ u ∧
        (Q u).mulVec (s₂ u) = s₂ u) := by
  intro Q hQ he hs hi ht htr
  obtain ⟨s₁, s₂, h1, h2, h3, h4⟩ :=
    OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.split Q hQ he
      (fun u hu => ⟨hs u hu, hi u hu, htr u hu⟩) ht
  exact ⟨s₁, s₂, h1, h2, h3, h4⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T1

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T02

open scoped BigOperators

/-- The unit sphere in R^8 is compact. -/
lemma isCompact_unitSphere : IsCompact {u : Fin 16 → ℝ | ∑ i, u i * u i = 1} := by
  have hClosed : IsClosed {u : Fin 16 → ℝ | ∑ i, u i * u i = 1} :=
    isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  refine (isCompact_closedBall (0 : Fin 16 → ℝ) 1).of_isClosed_subset hClosed ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  have hle : u i * u i ≤ 1 := by
    rw [← hu]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  have habs : |u i| * |u i| ≤ 1 := by
    rw [abs_mul_abs_self]
    exact hle
  nlinarith [abs_nonneg (u i)]

/-- Stone-Weierstrass polynomial approximation of a continuous real-valued function on S^7. -/
lemma exists_poly_approx {f : (Fin 16 → ℝ) → ℝ}
    (hf : ContinuousOn f {u : Fin 16 → ℝ | ∑ i, u i * u i = 1}) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin 16) ℝ,
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → |MvPolynomial.eval u p - f u| < ε := by
  let U := {u : Fin 16 → ℝ // ∑ i, u i * u i = 1}
  have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_unitSphere
  let coord : Fin 16 → C(U, ℝ) :=
    fun i => ⟨fun u => u.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let ev : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] C(U, ℝ) := MvPolynomial.aeval coord
  have hev : ∀ (p : MvPolynomial (Fin 16) ℝ) (u : U), ev p u = MvPolynomial.eval u.1 p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro u
      simp [ev, Algebra.algebraMap_eq_smul_one]
    | add p q hp hq =>
      intro u
      simp [map_add, hp u, hq u]
    | mul_X p i hp =>
      intro u
      simp [map_mul, hp u, ev, coord]
  have hsep : ev.range.SeparatesPoints := by
    intro x y hxy
    have hval : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ y.1 i := Function.ne_iff.mp hval
    refine ⟨_, ⟨ev (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    simpa [hev] using hi
  have hfc : Continuous (fun u : U => f u.1) := hf.domRestrict
  obtain ⟨⟨g, ⟨p, rfl⟩⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      ev.range hsep (fun u : U => f u.1) hfc ε hε
  refine ⟨p, fun u hu => ?_⟩
  simpa [hev, Real.norm_eq_abs] using hg ⟨u, hu⟩

/-- Evaluating a homogeneous polynomial of degree m at -x multiplies its value by (-1)^m. -/
lemma eval_neg_of_isHomogeneous {m : ℕ} {φ : MvPolynomial (Fin 16) ℝ}
    (hφ : φ.IsHomogeneous m) (x : Fin 16 → ℝ) :
    MvPolynomial.eval (-x) φ = (-1 : ℝ) ^ m * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : m = ∑ i ∈ d.support, d i := hφ.degree_eq_sum_deg_support hd
  have hprod : (∏ i ∈ d.support, (-x i) ^ d i) =
      (-1 : ℝ) ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, x i ^ d i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, neg_one_mul]
  change φ.coeff d * ∏ i ∈ d.support, (-x i) ^ d i = _
  rw [hprod, ← hdeg]
  ring

/-- Splitting a sum over `Finset.range (2 * n)` into even and odd indices. -/
lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), f m =
      (∑ k ∈ Finset.range n, f (2 * k)) + ∑ k ∈ Finset.range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl

/-- The squared Euclidean norm polynomial on R^8. -/
private noncomputable def normSqPoly : MvPolynomial (Fin 16) ℝ :=
  ∑ j : Fin 16, MvPolynomial.X j * MvPolynomial.X j

lemma normSqPoly_isHomogeneous : normSqPoly.IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact (MvPolynomial.isHomogeneous_X ℝ j).mul (MvPolynomial.isHomogeneous_X ℝ j)

lemma eval_normSqPoly {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    MvPolynomial.eval u normSqPoly = 1 := by
  unfold normSqPoly
  simp [map_sum, hu]

/-- Odd homogenization of a polynomial p to homogeneous degree `2 * N + 1`. -/
private noncomputable def oddHomog (N : ℕ) (p : MvPolynomial (Fin 16) ℝ) : MvPolynomial (Fin 16) ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    MvPolynomial.homogeneousComponent (2 * k + 1) p * normSqPoly ^ (N - k)

lemma oddHomog_isHomogeneous (N : ℕ) (p : MvPolynomial (Fin 16) ℝ) :
    (oddHomog N p).IsHomogeneous (2 * N + 1) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (MvPolynomial.homogeneousComponent (2 * k + 1) p).IsHomogeneous (2 * k + 1) :=
    MvPolynomial.homogeneousComponent_isHomogeneous (2 * k + 1) p
  have h2 : (normSqPoly ^ (N - k)).IsHomogeneous (2 * (N - k)) :=
    normSqPoly_isHomogeneous.pow (N - k)
  have hdeg : (2 * k + 1) + 2 * (N - k) = 2 * N + 1 := by omega
  rw [← hdeg]
  exact h1.mul h2

lemma eval_oddHomog_on_sphere {N : ℕ} {p : MvPolynomial (Fin 16) ℝ}
    (hp : p.totalDegree ≤ N) {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    MvPolynomial.eval u (oddHomog N p) =
      (MvPolynomial.eval u p - MvPolynomial.eval (-u) p) / 2 := by
  have hdecomp : ∑ m ∈ Finset.range (2 * (N + 1)), MvPolynomial.homogeneousComponent m p = p := by
    have hsub : ∑ m ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent m p =
        ∑ m ∈ Finset.range (2 * (N + 1)), MvPolynomial.homogeneousComponent m p := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm1 hm2 => ?_
      rw [Finset.mem_range] at hm1 hm2
      exact MvPolynomial.homogeneousComponent_eq_zero m p (by omega)
    rw [← hsub, MvPolynomial.sum_homogeneousComponent p]
  have hev_pos : MvPolynomial.eval u p =
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p)) +
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p)) := by
    conv_lhs => rw [← hdecomp]
    rw [map_sum, sum_range_two_mul]
  have hev_neg : MvPolynomial.eval (-u) p =
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p)) -
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p)) := by
    conv_lhs => rw [← hdecomp]
    rw [map_sum, sum_range_two_mul]
    have h_even : ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval (-u) (MvPolynomial.homogeneousComponent (2 * k) p) =
        ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_neg_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous (2 * k) p) u,
        pow_mul]
      norm_num
    have h_odd : ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval (-u) (MvPolynomial.homogeneousComponent (2 * k + 1) p) =
        - ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_neg_of_isHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous (2 * k + 1) p) u,
        pow_add, pow_mul]
      norm_num
    rw [h_even, h_odd, sub_eq_add_neg]
  have hodd_sum : MvPolynomial.eval u (oddHomog N p) =
      ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p) := by
    unfold oddHomog
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, eval_normSqPoly hu, one_pow, mul_one]
  rw [hodd_sum, hev_pos, hev_neg]
  ring

/-- An orthogonal projection matrix does not increase the squared Euclidean norm. -/
lemma proj_norm_sq_le {W : Matrix (Fin 16) (Fin 16) ℝ}
    (hWt : W.transpose = W) (hW2 : W * W = W) (δ : Fin 16 → ℝ) :
    ∑ i, (W.mulVec δ i) * (W.mulVec δ i) ≤ ∑ i, δ i * δ i := by
  have hdot : δ ⬝ᵥ W.mulVec δ = W.mulVec δ ⬝ᵥ W.mulVec δ := by
    conv_lhs => rw [← hW2, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWt]
  have hdot' : ∑ i, δ i * W.mulVec δ i = ∑ i, W.mulVec δ i * W.mulVec δ i := hdot
  have hnonneg : 0 ≤ ∑ i : Fin 16, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : ∑ i : Fin 16, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) =
      (∑ i, δ i * δ i) - 2 * (∑ i, δ i * W.mulVec δ i) +
        ∑ i, W.mulVec δ i * W.mulVec δ i := by
    have hpt : ∀ i : Fin 16, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) =
        (δ i * δ i - 2 * (δ i * W.mulVec δ i)) + W.mulVec δ i * W.mulVec δ i := fun _ => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Elementary sum-of-squares bounds on perturbed orthonormal vectors. -/
lemma approx_orthonormal_bounds {r₁ r₂ s₁ s₂ : Fin 16 → ℝ}
    (hs1 : ∑ i, s₁ i * s₁ i = 1) (hs2 : ∑ i, s₂ i * s₂ i = 1)
    (hs12 : ∑ i, s₁ i * s₂ i = 0)
    (he1 : ∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i) < 1 / 100)
    (he2 : ∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i) < 1 / 100) :
    (49 : ℝ) / 100 ≤ ∑ i, r₁ i * r₁ i ∧
    (49 : ℝ) / 100 ≤ ∑ i, r₂ i * r₂ i ∧
    -(43 : ℝ) / 200 < ∑ i, r₁ i * r₂ i ∧
    ∑ i, r₁ i * r₂ i < 43 / 200 := by
  have hsq1 : 0 ≤ ∑ i : Fin 16, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hid1 : ∑ i : Fin 16, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) =
      2 * (∑ i, r₁ i * r₁ i) + 2 * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) -
        ∑ i, s₁ i * s₁ i := by
    have hpt : ∀ i : Fin 16, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) =
        (2 * (r₁ i * r₁ i) + 2 * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) - s₁ i * s₁ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq2 : 0 ≤ ∑ i : Fin 16, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hid2 : ∑ i : Fin 16, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) =
      2 * (∑ i, r₂ i * r₂ i) + 2 * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i)) -
        ∑ i, s₂ i * s₂ i := by
    have hpt : ∀ i : Fin 16, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) =
        (2 * (r₂ i * r₂ i) + 2 * ((r₂ i - s₂ i) * (r₂ i - s₂ i))) - s₂ i * s₂ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpos_cross : 0 ≤ ∑ i : Fin 16,
      ((s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i)))) :=
    Finset.sum_nonneg fun i _ => by
      have a := mul_self_nonneg (s₁ i / 4 - 2 * (r₂ i - s₂ i))
      have b := mul_self_nonneg (s₂ i / 4 - 2 * (r₁ i - s₁ i))
      have c := mul_self_nonneg ((r₁ i - s₁ i) - (r₂ i - s₂ i))
      linarith
  have hid_pos : ∑ i : Fin 16,
      ((s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i)))) =
      ((1 / 16) * (∑ i, s₁ i * s₁ i) + (1 / 16) * (∑ i, s₂ i * s₂ i) +
       (9 / 2) * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) +
       (9 / 2) * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i)) +
       ∑ i, s₁ i * s₂ i) - ∑ i, r₁ i * r₂ i := by
    have hpt : ∀ i : Fin 16,
        (s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
        (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
        (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i))) =
        ((((1 / 16) * (s₁ i * s₁ i) + (1 / 16) * (s₂ i * s₂ i)) +
          (9 / 2) * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) +
          (9 / 2) * ((r₂ i - s₂ i) * (r₂ i - s₂ i)) + s₁ i * s₂ i) - r₁ i * r₂ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hneg_cross : 0 ≤ ∑ i : Fin 16,
      ((s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i)))) :=
    Finset.sum_nonneg fun i _ => by
      have a := mul_self_nonneg (s₁ i / 4 + 2 * (r₂ i - s₂ i))
      have b := mul_self_nonneg (s₂ i / 4 + 2 * (r₁ i - s₁ i))
      have c := mul_self_nonneg ((r₁ i - s₁ i) + (r₂ i - s₂ i))
      linarith
  have hid_neg : ∑ i : Fin 16,
      ((s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i)))) =
      (((1 / 16) * (∑ i, s₁ i * s₁ i) + (1 / 16) * (∑ i, s₂ i * s₂ i) +
       (9 / 2) * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) +
       (9 / 2) * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i))) -
       ∑ i, s₁ i * s₂ i) + ∑ i, r₁ i * r₂ i := by
    have hpt : ∀ i : Fin 16,
        (s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
        (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
        (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i))) =
        ((((1 / 16) * (s₁ i * s₁ i) + (1 / 16) * (s₂ i * s₂ i)) +
          (9 / 2) * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) +
          (9 / 2) * ((r₂ i - s₂ i) * (r₂ i - s₂ i)) - s₁ i * s₂ i) + r₁ i * r₂ i :=
      fun _ => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T02

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T1

open scoped BigOperators in
open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T02 in
/-- Odd polynomial approximation of the sections. -/
theorem app :
  ∀ (e : ℕ) (w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ))
    (s₁ s₂ : (Fin 16 → ℝ) → (Fin 16 → ℝ)),
    (∀ l i, (w l i).IsHomogeneous (2 * e)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W) →
    ContinuousOn s₁ {u | ∑ i, u i * u i = 1} →
    ContinuousOn s₂ {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) →
    (∀ u, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      ∑ i, s₁ u i * s₁ u i = 1 ∧
      ∑ i, s₂ u i * s₂ u i = 1 ∧
      ∑ i, s₁ u i * s₂ u i = 0 ∧
      W.mulVec (s₁ u) = s₁ u ∧
      W.mulVec (s₂ u) = s₂ u) →
    ∃ (d : ℕ) (P₁ P₂ : Fin 16 → MvPolynomial (Fin 16) ℝ),
      Odd d ∧
      (∀ i, (P₁ i).IsHomogeneous d) ∧
      (∀ i, (P₂ i).IsHomogeneous d) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
        let p₁ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (P₁ i)
        let p₂ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (P₂ i)
        0 < ∑ i, p₁ i * p₁ i ∧
        0 < ∑ i, p₂ i * p₂ i ∧
        ∑ i, p₁ i * p₂ i = 0 ∧
        W.mulVec p₁ = p₁ ∧
        W.mulVec p₂ = p₂ := by
  intro e w s₁ s₂ hw hWproj hs₁ hs₂ hodd horth
  have h1_ex : ∀ i : Fin 16, ∃ p : MvPolynomial (Fin 16) ℝ,
      ∀ u : Fin 16 → ℝ, ∑ j, u j * u j = 1 → |MvPolynomial.eval u p - s₁ u i| < 1 / 64 :=
    fun i => exists_poly_approx ((continuous_apply i).comp_continuousOn hs₁) (by norm_num)
  have h2_ex : ∀ i : Fin 16, ∃ p : MvPolynomial (Fin 16) ℝ,
      ∀ u : Fin 16 → ℝ, ∑ j, u j * u j = 1 → |MvPolynomial.eval u p - s₂ u i| < 1 / 64 :=
    fun i => exists_poly_approx ((continuous_apply i).comp_continuousOn hs₂) (by norm_num)
  choose p₁_raw hp₁_raw using h1_ex
  choose p₂_raw hp₂_raw using h2_ex
  let N : ℕ := (∑ i : Fin 16, (p₁_raw i).totalDegree) + ∑ i : Fin 16, (p₂_raw i).totalDegree
  have hdeg1 : ∀ i : Fin 16, (p₁_raw i).totalDegree ≤ N := by
    intro i
    have hle : (p₁_raw i).totalDegree ≤ ∑ j : Fin 16, (p₁_raw j).totalDegree :=
      Finset.single_le_sum (f := fun j : Fin 16 => (p₁_raw j).totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hdeg2 : ∀ i : Fin 16, (p₂_raw i).totalDegree ≤ N := by
    intro i
    have hle : (p₂_raw i).totalDegree ≤ ∑ j : Fin 16, (p₂_raw j).totalDegree :=
      Finset.single_le_sum (f := fun j : Fin 16 => (p₂_raw j).totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let S₁ : Fin 16 → MvPolynomial (Fin 16) ℝ := fun i => oddHomog N (p₁_raw i)
  let S₂ : Fin 16 → MvPolynomial (Fin 16) ℝ := fun i => oddHomog N (p₂_raw i)
  let K : ℕ := 2 * e + (2 * N + 1)
  let R₁ : Fin 16 → MvPolynomial (Fin 16) ℝ := fun l => ∑ j : Fin 16, w l j * S₁ j
  let R₂ : Fin 16 → MvPolynomial (Fin 16) ℝ := fun l => ∑ j : Fin 16, w l j * S₂ j
  have hR1_hom : ∀ l : Fin 16, (R₁ l).IsHomogeneous K := fun l =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (hw l j).mul (oddHomog_isHomogeneous N (p₁_raw j))
  have hR2_hom : ∀ l : Fin 16, (R₂ l).IsHomogeneous K := fun l =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (hw l j).mul (oddHomog_isHomogeneous N (p₂_raw j))
  let d : ℕ := (K + K) + K
  let P₁ : Fin 16 → MvPolynomial (Fin 16) ℝ :=
    fun i => (∑ j : Fin 16, R₂ j * R₂ j) * R₁ i - (∑ j : Fin 16, R₁ j * R₂ j) * R₂ i
  let P₂ : Fin 16 → MvPolynomial (Fin 16) ℝ :=
    fun i => (∑ j : Fin 16, R₂ j * R₂ j) * R₂ i
  have hd_odd : Odd d := ⟨3 * e + 3 * N + 1, by dsimp [d, K]; omega⟩
  have hsum22_hom : (∑ j : Fin 16, R₂ j * R₂ j).IsHomogeneous (K + K) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (hR2_hom j).mul (hR2_hom j)
  have hsum12_hom : (∑ j : Fin 16, R₁ j * R₂ j).IsHomogeneous (K + K) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (hR1_hom j).mul (hR2_hom j)
  have hP1_hom : ∀ i : Fin 16, (P₁ i).IsHomogeneous d := fun i =>
    (hsum22_hom.mul (hR1_hom i)).sub (hsum12_hom.mul (hR2_hom i))
  have hP2_hom : ∀ i : Fin 16, (P₂ i).IsHomogeneous d := fun i =>
    hsum22_hom.mul (hR2_hom i)
  refine ⟨d, P₁, P₂, hd_odd, hP1_hom, hP2_hom, ?_⟩
  intro u hu
  set W : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun l i => MvPolynomial.eval u (w l i)
  obtain ⟨hWt, hW2⟩ := hWproj u hu
  have hWt' : W.transpose = W := hWt
  have hW2' : W * W = W := hW2
  obtain ⟨hs1_norm, hs2_norm, hs12_orth, hWs1, hWs2⟩ := horth u hu
  have hnegu : ∑ i : Fin 16, (-u) i * (-u) i = 1 := by
    simpa using hu
  let q₁ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (S₁ i)
  let q₂ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (S₂ i)
  have hq1_bound : ∀ i : Fin 16, |q₁ i - s₁ u i| < 1 / 64 := by
    intro i
    have hpos := hp₁_raw i u hu
    have hneg := hp₁_raw i (-u) hnegu
    have hodd1 : s₁ (-u) i = -s₁ u i := by
      rw [(hodd u hu).1]
      rfl
    rw [hodd1] at hneg
    have hev : q₁ i = (MvPolynomial.eval u (p₁_raw i) - MvPolynomial.eval (-u) (p₁_raw i)) / 2 :=
      eval_oddHomog_on_sphere (hdeg1 i) hu
    rw [hev, abs_lt]
    rw [abs_lt] at hpos hneg
    constructor <;> linarith
  have hq2_bound : ∀ i : Fin 16, |q₂ i - s₂ u i| < 1 / 64 := by
    intro i
    have hpos := hp₂_raw i u hu
    have hneg := hp₂_raw i (-u) hnegu
    have hodd2 : s₂ (-u) i = -s₂ u i := by
      rw [(hodd u hu).2]
      rfl
    rw [hodd2] at hneg
    have hev : q₂ i = (MvPolynomial.eval u (p₂_raw i) - MvPolynomial.eval (-u) (p₂_raw i)) / 2 :=
      eval_oddHomog_on_sphere (hdeg2 i) hu
    rw [hev, abs_lt]
    rw [abs_lt] at hpos hneg
    constructor <;> linarith
  have hq1_sq : ∑ i : Fin 16, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) < 1 / 100 := by
    have hsum_lt : ∑ i : Fin 16, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) <
        ∑ _i : Fin 16, ((1 : ℝ) / 64) * (1 / 64) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have hb := hq1_bound i
      rw [abs_lt] at hb
      nlinarith
    have hconst : (∑ _i : Fin 16, ((1 : ℝ) / 64) * (1 / 64)) = 1 / 256 := by norm_num
    linarith
  have hq2_sq : ∑ i : Fin 16, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) < 1 / 100 := by
    have hsum_lt : ∑ i : Fin 16, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) <
        ∑ _i : Fin 16, ((1 : ℝ) / 64) * (1 / 64) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have hb := hq2_bound i
      rw [abs_lt] at hb
      nlinarith
    have hconst : (∑ _i : Fin 16, ((1 : ℝ) / 64) * (1 / 64)) = 1 / 256 := by norm_num
    linarith
  let r₁ : Fin 16 → ℝ := fun l => MvPolynomial.eval u (R₁ l)
  let r₂ : Fin 16 → ℝ := fun l => MvPolynomial.eval u (R₂ l)
  have hr1_eq : r₁ = W.mulVec q₁ := by
    ext l
    simp [r₁, R₁, q₁, W, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hr2_eq : r₂ = W.mulVec q₂ := by
    ext l
    simp [r₂, R₂, q₂, W, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hWr1 : W.mulVec r₁ = r₁ := by
    rw [hr1_eq, Matrix.mulVec_mulVec, hW2]
  have hWr2 : W.mulVec r₂ = r₂ := by
    rw [hr2_eq, Matrix.mulVec_mulVec, hW2]
  have hr1_diff : r₁ - s₁ u = W.mulVec (q₁ - s₁ u) := by
    rw [hr1_eq, Matrix.mulVec_sub, hWs1]
  have hr2_diff : r₂ - s₂ u = W.mulVec (q₂ - s₂ u) := by
    rw [hr2_eq, Matrix.mulVec_sub, hWs2]
  have hr1_sq : ∑ i : Fin 16, (r₁ i - s₁ u i) * (r₁ i - s₁ u i) < 1 / 100 := by
    have hle : ∑ i : Fin 16, W.mulVec (q₁ - s₁ u) i * W.mulVec (q₁ - s₁ u) i ≤
        ∑ i : Fin 16, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) :=
      proj_norm_sq_le hWt' hW2' (q₁ - s₁ u)
    have heq : ∑ i : Fin 16, (r₁ i - s₁ u i) * (r₁ i - s₁ u i) =
        ∑ i : Fin 16, W.mulVec (q₁ - s₁ u) i * W.mulVec (q₁ - s₁ u) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : r₁ i - s₁ u i = W.mulVec (q₁ - s₁ u) i := congrFun hr1_diff i
      rw [hi]
    linarith
  have hr2_sq : ∑ i : Fin 16, (r₂ i - s₂ u i) * (r₂ i - s₂ u i) < 1 / 100 := by
    have hle : ∑ i : Fin 16, W.mulVec (q₂ - s₂ u) i * W.mulVec (q₂ - s₂ u) i ≤
        ∑ i : Fin 16, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) :=
      proj_norm_sq_le hWt' hW2' (q₂ - s₂ u)
    have heq : ∑ i : Fin 16, (r₂ i - s₂ u i) * (r₂ i - s₂ u i) =
        ∑ i : Fin 16, W.mulVec (q₂ - s₂ u) i * W.mulVec (q₂ - s₂ u) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : r₂ i - s₂ u i = W.mulVec (q₂ - s₂ u) i := congrFun hr2_diff i
      rw [hi]
    linarith
  obtain ⟨hα, hβ, hγ1, hγ2⟩ :=
    approx_orthonormal_bounds hs1_norm hs2_norm hs12_orth hr1_sq hr2_sq
  let α : ℝ := ∑ j : Fin 16, r₁ j * r₁ j
  let β : ℝ := ∑ j : Fin 16, r₂ j * r₂ j
  let γ : ℝ := ∑ j : Fin 16, r₁ j * r₂ j
  let p₁ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (P₁ i)
  let p₂ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (P₂ i)
  have hp1_val : ∀ i : Fin 16, p₁ i = β * r₁ i - γ * r₂ i := by
    intro i
    simp [p₁, P₁, β, γ, r₁, r₂, map_sub, map_mul, map_sum]
  have hp2_val : ∀ i : Fin 16, p₂ i = β * r₂ i := by
    intro i
    simp [p₂, P₂, β, r₂, map_mul, map_sum]
  have hp1_norm : ∑ i : Fin 16, p₁ i * p₁ i = β * (α * β - γ * γ) := by
    have hpt : ∀ i : Fin 16, p₁ i * p₁ i =
        (β * β * (r₁ i * r₁ i) - 2 * β * γ * (r₁ i * r₂ i)) + γ * γ * (r₂ i * r₂ i) := by
      intro i
      rw [hp1_val i]
      ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (β * β * α - 2 * β * γ * γ) + γ * γ * β = β * (α * β - γ * γ)
    ring
  have hp2_norm : ∑ i : Fin 16, p₂ i * p₂ i = β * β * β := by
    have hpt : ∀ i : Fin 16, p₂ i * p₂ i = (β * β) * (r₂ i * r₂ i) := by
      intro i
      rw [hp2_val i]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    change (β * β) * β = β * β * β
    ring
  have hp12_orth : ∑ i : Fin 16, p₁ i * p₂ i = 0 := by
    have hpt : ∀ i : Fin 16, p₁ i * p₂ i =
        (β * β) * (r₁ i * r₂ i) - (β * γ) * (r₂ i * r₂ i) := by
      intro i
      rw [hp1_val i, hp2_val i]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (β * β) * γ - (β * γ) * β = 0
    ring
  have hp1_vec : p₁ = β • r₁ - γ • r₂ := by
    ext i
    exact hp1_val i
  have hp2_vec : p₂ = β • r₂ := by
    ext i
    exact hp2_val i
  have hWp1 : W.mulVec p₁ = p₁ := by
    rw [hp1_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hWr1, hWr2]
  have hWp2 : W.mulVec p₂ = p₂ := by
    rw [hp2_vec, Matrix.mulVec_smul, hWr2]
  change 0 < ∑ i, p₁ i * p₁ i ∧ 0 < ∑ i, p₂ i * p₂ i ∧
    ∑ i, p₁ i * p₂ i = 0 ∧ W.mulVec p₁ = p₁ ∧ W.mulVec p₂ = p₂
  have hα' : (49 : ℝ) / 100 ≤ α := hα
  have hβ' : (49 : ℝ) / 100 ≤ β := hβ
  have hγ1' : -(43 : ℝ) / 200 < γ := hγ1
  have hγ2' : γ < 43 / 200 := hγ2
  have hβ_pos : 0 < β := by linarith
  have hdet_pos : 0 < α * β - γ * γ := by nlinarith
  refine ⟨?_, ?_, hp12_orth, hWp1, hWp2⟩
  · rw [hp1_norm]
    exact mul_pos hβ_pos hdet_pos
  · rw [hp2_norm]
    exact mul_pos (mul_pos hβ_pos hβ_pos) hβ_pos

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T1

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T2

section Q1
open MvPolynomial

/-- A continuous odd complex function on punctured `R^8` has a zero (lifting on a hemisphere
of a two-sphere). -/
lemma odd_zero (f : (Fin 16 → ℝ) → ℂ) (hc : Continuous f)
    (odd : ∀ x, x ≠ 0 → f (-x) = -f x) : ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! hnone
  let v : ℂ → Fin 16 → ℝ := fun z => ![2 * z.re, 2 * z.im, 1 - Complex.normSq z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hv0 : ∀ z, v z ≠ 0 := by
    intro z h
    have h0 : 2 * z.re = 0 := congrFun h 0
    have h1 : 2 * z.im = 0 := congrFun h 1
    have h2 : 1 - Complex.normSq z = 0 := congrFun h 2
    rw [Complex.normSq_apply, show z.re = 0 by linarith, show z.im = 0 by linarith] at h2
    norm_num at h2
  have hvc : Continuous v := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [v, Complex.normSq_apply] <;> fun_prop
  have hve : ∀ z, Complex.normSq z = 1 → v (-z) = -v z := by
    intro z hz
    funext i
    fin_cases i <;> simp [v, Complex.normSq_neg, hz]
  let g : ℂ → ℂ := fun z => f (v z)
  have hg : Continuous g := hc.comp hvc
  have hnonzero (z : ℂ) : g z ≠ 0 := hnone _ (hv0 z)
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    change SimplyConnectedSpace (Set.univ : Set ℂ)
    let _ : ContractibleSpace (Set.univ : Set ℂ) :=
      (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
    infer_instance
  obtain ⟨L, hL, hLift⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hg.continuousOn (by simpa [Set.mem_image] using hnonzero)
  have hLc : Continuous L := continuousOn_univ.mp hL
  have he (z : ℂ) : Complex.exp (L z) = g z := hLift (Set.mem_univ z)
  let ζ (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζc : Continuous ζ := by unfold ζ; fun_prop
  have hζ (t : ℝ) : Complex.normSq (ζ t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hex (t : ℝ) : Complex.exp (L (-ζ t) - L (ζ t)) = -1 := by
    have h : g (-ζ t) = -g (ζ t) := by
      show f (v (-ζ t)) = -f (v (ζ t))
      rw [hve _ (hζ t), odd _ (hv0 _)]
    rw [Complex.exp_sub, he, he, h, neg_div, div_self (hnonzero _)]
  let d (t : ℝ) : ℝ := (L (-ζ t) - L (ζ t)).im
  have hd : Continuous d := Complex.continuous_im.comp ((hLc.comp hζc.neg).sub (hLc.comp hζc))
  have h0 : ζ 0 = 1 := by simp [ζ]
  have hπ : ζ Real.pi = -1 := Complex.exp_pi_mul_I
  have flip : d Real.pi = -d 0 := by
    simp only [d, hπ, h0, neg_neg, Complex.sub_im]
    ring
  have hz : ∃ t, d t = 0 := by
    by_cases hh : d 0 ≤ 0
    · exact intermediate_value_univ 0 Real.pi hd (show (0 : ℝ) ∈ Set.Icc (d 0) (d Real.pi) from
        ⟨hh, by rw [flip]; linarith⟩)
    · exact intermediate_value_univ Real.pi 0 hd (show (0 : ℝ) ∈ Set.Icc (d Real.pi) (d 0) from
        ⟨by rw [flip]; linarith, by linarith⟩)
  obtain ⟨t, ht⟩ := hz
  have h := congrArg Complex.re (hex t)
  rw [Complex.exp_re, show (L (-ζ t) - L (ζ t)).im = 0 from ht,
    Real.cos_zero, mul_one, Complex.neg_re, Complex.one_re] at h
  linarith [Real.exp_pos (L (-ζ t) - L (ζ t)).re]

lemma sum16 {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

/-- The squared norm is irreducible over the complex numbers. -/
lemma irrC : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 16) ℂ) := by
  have h1 : Irreducible (sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 8 => (1 : ℂ)))) := by
    refine irreducible_sumSMulXSMulY _ ?_ ?_
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · intro r hr
      exact isUnit_of_dvd_one (by simpa using hr 0)
  have h2 : sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 8 => (1 : ℂ))) =
      ∑ k : Fin 8, X (Sum.inl k) * X (Sum.inr k) := by
    rw [sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [h2] at h1
  have hI : (C Complex.I * C Complex.I : MvPolynomial (Fin 16) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hI' : (C Complex.I * C Complex.I : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hh : (C (1 / 2) : MvPolynomial (Fin 16) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 16) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  have hh' : (C (1 / 2) : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  let a : Fin 8 → Fin 16 := ![0, 2, 4, 6, 8, 10, 12, 14]
  let b : Fin 8 → Fin 16 := ![1, 3, 5, 7, 9, 11, 13, 15]
  let P : Fin 8 → MvPolynomial (Fin 8 ⊕ Fin 8) ℂ :=
    fun k => C (1 / 2) * (X (Sum.inl k) + X (Sum.inr k))
  let Q : Fin 8 → MvPolynomial (Fin 8 ⊕ Fin 8) ℂ :=
    fun k => C (1 / 2) * (C Complex.I * (X (Sum.inr k) - X (Sum.inl k)))
  let φ : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ →ₐ[ℂ] MvPolynomial (Fin 16) ℂ :=
    aeval (Sum.elim (fun k => X (a k) + C Complex.I * X (b k))
      (fun k => X (a k) - C Complex.I * X (b k)))
  let ψ : MvPolynomial (Fin 16) ℂ →ₐ[ℂ] MvPolynomial (Fin 8 ⊕ Fin 8) ℂ :=
    aeval ![P 0, Q 0, P 1, Q 1, P 2, Q 2, P 3, Q 3, P 4, Q 4, P 5, Q 5, P 6, Q 6, P 7, Q 7]
  have hφC : ∀ c, φ (C c) = C c := fun c => φ.commutes c
  have hψC : ∀ c, ψ (C c) = C c := fun c => ψ.commutes c
  have hφl : ∀ k, φ (X (Sum.inl k)) = X (a k) + C Complex.I * X (b k) := fun k => by simp [φ]
  have hφr : ∀ k, φ (X (Sum.inr k)) = X (a k) - C Complex.I * X (b k) := fun k => by simp [φ]
  have hφP : ∀ k, φ (P k) = X (a k) := fun k => by
    simp only [P, map_mul, map_add, hφC, hφl, hφr]
    linear_combination X (a k) * hh
  have hφQ : ∀ k, φ (Q k) = X (b k) := fun k => by
    simp only [Q, map_mul, map_sub, hφC, hφl, hφr]
    linear_combination X (b k) * hh - 2 * C (1 / 2) * X (b k) * hI
  have hψa : ∀ k, ψ (X (a k)) = P k := fun k => by fin_cases k <;> simp [ψ, a]
  have hψb : ∀ k, ψ (X (b k)) = Q k := fun k => by fin_cases k <;> simp [ψ, b]
  let e : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 16) ℂ := by
    refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
    · refine MvPolynomial.algHom_ext fun i => ?_
      show φ (ψ (X i)) = X i
      fin_cases i
      · exact (congrArg φ (hψa 0)).trans (hφP 0)
      · exact (congrArg φ (hψb 0)).trans (hφQ 0)
      · exact (congrArg φ (hψa 1)).trans (hφP 1)
      · exact (congrArg φ (hψb 1)).trans (hφQ 1)
      · exact (congrArg φ (hψa 2)).trans (hφP 2)
      · exact (congrArg φ (hψb 2)).trans (hφQ 2)
      · exact (congrArg φ (hψa 3)).trans (hφP 3)
      · exact (congrArg φ (hψb 3)).trans (hφQ 3)
      · exact (congrArg φ (hψa 4)).trans (hφP 4)
      · exact (congrArg φ (hψb 4)).trans (hφQ 4)
      · exact (congrArg φ (hψa 5)).trans (hφP 5)
      · exact (congrArg φ (hψb 5)).trans (hφQ 5)
      · exact (congrArg φ (hψa 6)).trans (hφP 6)
      · exact (congrArg φ (hψb 6)).trans (hφQ 6)
      · exact (congrArg φ (hψa 7)).trans (hφP 7)
      · exact (congrArg φ (hψb 7)).trans (hφQ 7)
    · refine MvPolynomial.algHom_ext fun i => ?_
      show ψ (φ (X i)) = X i
      rcases i with k | k
      · rw [hφl, map_add, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inl k) * hh' + C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
      · rw [hφr, map_sub, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inr k) * hh' - C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
  have h3 := (MulEquiv.irreducible_iff (e : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ ≃* MvPolynomial (Fin 16) ℂ)).2 h1
  have h4 : e (∑ k : Fin 8, X (Sum.inl k) * X (Sum.inr k)) = ∑ i, X i * X i := by
    show φ _ = _
    simp only [map_sum, map_mul, hφl, hφr]
    simp only [Fin.sum_univ_eight, sum16, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -(X 1 * X 1 + X 3 * X 3 + X 5 * X 5 + X 7 * X 7 + X 9 * X 9 + X 11 * X 11 + X 13 * X 13 + X 15 * X 15) * hI
  rw [← h4]
  exact h3

/-- A real polynomial that is a unit over the complex numbers is a unit. -/
lemma unit_of_map {p : MvPolynomial (Fin 16) ℝ} (h : IsUnit (map Complex.ofRealHom p)) :
    IsUnit p := by
  obtain ⟨r, hr, hp⟩ := (isUnit_iff_eq_C_of_isReduced).1 h
  have hp2 : p = C (coeff 0 p) := by
    ext m
    have h1 := congrArg (coeff m) hp
    rw [coeff_map, coeff_C] at h1
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · rw [if_neg hm] at h1
      simpa using h1
  have h0 : coeff 0 p ≠ 0 := by
    intro h0
    rw [hp2, h0] at h
    simp at h
  rw [hp2]
  exact (isUnit_iff_ne_zero.2 h0).map C

/-- The squared norm is irreducible over the real numbers. -/
lemma irrR : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) := by
  have hm : map Complex.ofRealHom (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) = ∑ i, X i * X i := by
    simp
  refine ⟨fun h => irrC.not_isUnit (hm ▸ h.map _), fun {a b} hab => ?_⟩
  rcases irrC.isUnit_or_isUnit (a := map Complex.ofRealHom a) (b := map Complex.ofRealHom b)
    (by rw [← hm, hab, map_mul]) with h | h
  · exact Or.inl (unit_of_map h)
  · exact Or.inr (unit_of_map h)

/-- A complex polynomial whose modulus is homogeneous along a real line is homogeneous there. -/
lemma scal (F : MvPolynomial (Fin 16) ℂ) (s : ℕ) (x : Fin 16 → ℝ)
    (h : ∀ t : ℝ, t ≠ 0 → Complex.normSq (eval (fun i => ((t * x i : ℝ) : ℂ)) F) =
      t ^ (2 * s) * Complex.normSq (eval (fun i => ((x i : ℝ) : ℂ)) F)) (t : ℝ) :
    eval (fun i => ((t * x i : ℝ) : ℂ)) F = (t : ℂ) ^ s * eval (fun i => ((x i : ℝ) : ℂ)) F := by
  let f : Polynomial ℂ := aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X) F
  have hf : ∀ t : ℝ, f.eval (t : ℂ) = eval (fun i => ((t * x i : ℝ) : ℂ)) F := by
    intro t
    have := MvPolynomial.map_aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X)
      (Polynomial.evalRingHom (t : ℂ)) F
    show Polynomial.evalRingHom (t : ℂ) f = _
    rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext c; simp
    · funext i
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Complex.ofReal_mul]
      ring
  set κ := eval (fun i => ((x i : ℝ) : ℂ)) F with hκ
  have hf1 : f.eval 1 = κ := by
    have := hf 1
    simpa using this
  have key : f * f.map (starRingEnd ℂ) =
      Polynomial.C ((Complex.normSq κ : ℝ) : ℂ) * Polynomial.X ^ (2 * s) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := (fun t : ℝ => (t : ℂ)) '' (Set.Ioi (0 : ℝ))) ?_
      ((Set.Ioi_infinite 0).image (Complex.ofReal_injective.injOn))
    rintro _ ⟨t, ht, rfl⟩
    have h2 : (f.map (starRingEnd ℂ)).eval (t : ℂ) = starRingEnd ℂ (f.eval (t : ℂ)) := by
      have := Polynomial.eval₂_at_apply (p := f) (starRingEnd ℂ) (t : ℂ)
      rwa [Complex.conj_ofReal, ← Polynomial.eval_map] at this
    show (f * f.map (starRingEnd ℂ)).eval (t : ℂ) = _
    rw [Polynomial.eval_mul, h2, Complex.mul_conj, hf, h t (ne_of_gt ht)]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  rw [← hf]
  by_cases h0 : κ = 0
  · have : f = 0 := by
      rw [h0] at key
      simp only [map_zero, Complex.ofReal_zero, zero_mul, mul_eq_zero] at key
      rcases key with h | h
      · exact h
      · exact (Polynomial.map_eq_zero_iff (starRingEnd ℂ).injective).1 h
    rw [this, h0]; simp
  · have hκ0 : ((Complex.normSq κ : ℝ) : ℂ) ≠ 0 := by
      simpa using h0
    have hd : f ∣ Polynomial.X ^ (2 * s) := by
      have h1 : f ∣ Polynomial.C ((Complex.normSq κ : ℝ) : ℂ) * Polynomial.X ^ (2 * s) :=
        ⟨_, key.symm⟩
      exact ((Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hκ0)).dvd_mul_left).1 h1
    obtain ⟨j, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X _).1 hd
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
    have hev : ∀ z : ℂ, f.eval z * c = z ^ j := fun z => by
      have := congrArg (Polynomial.eval z) hu
      rwa [Polynomial.eval_mul, ← hcu, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        at this
    have hc0 : c ≠ 0 := hc.ne_zero
    have h1 : κ * c = 1 := by rw [← hf1, hev, one_pow]
    have hev2 : ∀ z : ℂ, f.eval z = z ^ j * κ := fun z => by
      apply mul_right_cancel₀ hc0
      rw [hev, mul_assoc, h1, mul_one]
    have hj : j = s := by
      have h2 := h 2 two_ne_zero
      rw [← hf, hev2, map_mul, map_pow] at h2
      have h3 := mul_right_cancel₀ (Complex.normSq_pos.2 h0).ne' h2
      have h4 : Complex.normSq ((2 : ℝ) : ℂ) = 2 ^ 2 := by rw [Complex.normSq_ofReal]; norm_num
      rw [h4, ← pow_mul] at h3
      have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h3
      omega
    rw [hev2, hj]
end Q1

section Q2
open MvPolynomial

/-- Every nonzero element of a factorial domain is a square times a squarefree element. -/
lemma sq_free {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R] (q : R) (hq : q ≠ 0) :
    ∃ s q0 : R, q = s ^ 2 * q0 ∧ Squarefree q0 := by
  induction q using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ q ih =>
    by_cases h : Squarefree q
    · exact ⟨1, q, by ring, h⟩
    · unfold Squarefree at h
      push Not at h
      obtain ⟨x, ⟨y, hy⟩, hx⟩ := h
      have hy0 : y ≠ 0 := by rintro rfl; exact hq (by rw [hy, mul_zero])
      have hx0 : x ≠ 0 := by rintro rfl; exact hq (by rw [hy]; ring)
      obtain ⟨s, q0, h1, h2⟩ := ih y ⟨hy0, x * x, fun hu => hx (isUnit_of_mul_isUnit_left hu),
        by rw [hy]; ring⟩ hy0
      exact ⟨x * s, q0, by rw [hy, h1]; ring, h2⟩

/-- If a common multiplier turns every minor into a square and the minors generate a power of an
irreducible element, then the multiplier is a square up to that element. -/
lemma sq_class {R ι : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (S : Finset ι)
    (q N : R) (hN : Irreducible N) (hq : q ≠ 0) (m z : ι → R) (h : ∀ i, q * m i = z i ^ 2)
    (k : ℕ) (hk : k ≠ 0) (c : R) (hc : IsUnit c) (hs : ∑ i ∈ S, m i = c * N ^ k) :
    ∃ s c : R, IsUnit c ∧ (q = c * s ^ 2 ∨ q = c * N * s ^ 2) := by
  obtain ⟨s, q0, h1, h2⟩ := sq_free q hq
  have hs0 : s ≠ 0 := by rintro rfl; exact hq (by rw [h1]; ring)
  have hq0 : q0 ≠ 0 := by rintro rfl; exact hq (by rw [h1]; ring)
  have hd : ∀ i, q0 ∣ m i := by
    intro i
    have h3 : s ^ 2 ∣ z i ^ 2 := ⟨q0 * m i, by rw [← h i, h1]; ring⟩
    obtain ⟨y, hy⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 h3
    have h4 : q0 * m i = y ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
      rw [← mul_assoc, ← h1, h i, hy]; ring
    obtain ⟨w, hw⟩ := (h2.dvd_pow_iff_dvd two_ne_zero).1 (Dvd.intro _ h4)
    refine ⟨w ^ 2, ?_⟩
    apply mul_left_cancel₀ hq0
    rw [h4, hw]; ring
  have h5 : q0 ∣ N := by
    have : q0 ∣ c * N ^ k := hs ▸ Finset.dvd_sum fun i _ => hd i
    exact (h2.dvd_pow_iff_dvd hk).1 ((hc.dvd_mul_left).1 this)
  obtain ⟨e, he⟩ := h5
  rcases hN.isUnit_or_isUnit he with hu | hu
  · exact ⟨s, q0, hu, Or.inl (by rw [h1]; ring)⟩
  · obtain ⟨u, rfl⟩ := hu
    refine ⟨s, ↑u⁻¹, u⁻¹.isUnit, Or.inr ?_⟩
    rw [h1, he]
    linear_combination -(s ^ 2 * q0) * u.inv_mul

/-- The division step of the descent. -/
lemma dstep {R : Type*} [CommRing R] [IsDomain R] (σ : R →+* R)
    {w : Fin 16 → Fin 16 → R} {F : Fin 16 → R} {d r : R} (hr : Prime r) (hrd : r ∣ d)
    (h : ∀ i j, F i * σ (F j) + σ (F i) * F j = d * w i j) (h2 : IsUnit (2 : R)) :
    ∃ G : Fin 16 → R, (∀ i, F i = r * G i) ∨ (∀ i, σ (F i) = r * G i) := by
  have hii : ∀ i, r ∣ F i ∨ r ∣ σ (F i) := by
    intro i
    have h1 : r ∣ 2 * (F i * σ (F i)) := by
      rw [show 2 * (F i * σ (F i)) = d * w i i by rw [← h i i]; ring]
      exact hrd.mul_right _
    exact hr.dvd_or_dvd ((h2.dvd_mul_left).1 h1)
  have key : (∀ i, r ∣ F i) ∨ (∀ i, r ∣ σ (F i)) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hc
    have h1 := (hii i).resolve_left hi
    have h3 : r ∣ F i * σ (F j) + σ (F i) * F j := h i j ▸ hrd.mul_right _
    have h4 : r ∣ F i * σ (F j) := (dvd_add_left (h1.mul_right _)).1 h3
    rcases hr.dvd_or_dvd h4 with h5 | h5
    · exact hi h5
    · exact hj h5
  rcases key with hk | hk
  · choose G hG using hk
    exact ⟨G, Or.inl hG⟩
  · choose G hG using hk
    exact ⟨G, Or.inr hG⟩

/-- Descent for primes that do not divide all entries. -/
lemma descD {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (h2 : IsUnit (2 : R))
    {w : Fin 16 → Fin 16 → R} (d : R) :
    d ≠ 0 → σ d = d → (∀ r, Prime r → r ∣ d → ¬ ∀ i j, r ∣ w i j) →
    ∀ F : Fin 16 → R, (∀ i j, F i * σ (F j) + σ (F i) * F j = d * w i j) →
    ∃ (G : Fin 16 → R) (c : R), IsUnit c ∧ σ c = c ∧
      ∀ i j, G i * σ (G j) + σ (G i) * G j = c * w i j := by
  induction d using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ d ih =>
    intro hd0 hdσ hp F hF
    by_cases hu : IsUnit d
    · exact ⟨F, d, hu, hdσ, hF⟩
    obtain ⟨r, hr, hrd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
    have hrp : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.1 hr
    let e : R ≃+* R := RingEquiv.ofRingHom σ σ (RingHom.ext hσ) (RingHom.ext hσ)
    have hrp' : Prime (σ r) := (MulEquiv.prime_iff (e : R ≃* R)).2 hrp
    have hrd' : σ r ∣ d := by rw [← hdσ]; exact map_dvd σ hrd
    have hr0 : r ≠ 0 := hrp.ne_zero
    have hr0' : σ r ≠ 0 := hrp'.ne_zero
    obtain ⟨d1, hd1⟩ := hrd
    obtain ⟨G, hG⟩ : ∃ G : Fin 16 → R, ∀ i j,
        r * σ r * (G i * σ (G j) + σ (G i) * G j) = d * w i j := by
      obtain ⟨G, hG | hG⟩ := dstep σ hrp ⟨d1, hd1⟩ hF h2
      · refine ⟨G, fun i j => ?_⟩
        rw [← hF i j, hG i, hG j, map_mul, map_mul]; ring
      · refine ⟨G, fun i j => ?_⟩
        have hG' : ∀ i, F i = σ r * σ (G i) := fun i => by rw [← map_mul, ← hG i, hσ]
        rw [← hF i j, hG i, hG j, hG' i, hG' j]; ring
    have h3 : ∀ i j, σ r * (G i * σ (G j) + σ (G i) * G j) = d1 * w i j := fun i j => by
      apply mul_left_cancel₀ hr0
      rw [← mul_assoc, hG i j, hd1]; ring
    have h4 : σ r ∣ d1 := by
      by_contra hn
      exact hp _ hrp' hrd' fun i j =>
        (hrp'.dvd_or_dvd (Dvd.intro _ (h3 i j))).resolve_left hn
    obtain ⟨d2, hd2⟩ := h4
    have hdd : d = r * σ r * d2 := by rw [hd1, hd2]; ring
    have hd20 : d2 ≠ 0 := by rintro rfl; exact hd0 (by rw [hdd, mul_zero])
    refine ih d2 ⟨hd20, r * σ r, fun h => hrp.not_isUnit (isUnit_of_mul_isUnit_left h),
      by rw [hdd]; ring⟩ hd20 ?_ ?_ G ?_
    · apply mul_left_cancel₀ (mul_ne_zero hr0 hr0')
      rw [← hdd]
      conv_rhs => rw [← hdσ, hdd]
      rw [map_mul, map_mul, hσ]; ring
    · intro p hpp hpd
      exact hp p hpp (hdd ▸ hpd.mul_left _)
    · intro i j
      apply mul_left_cancel₀ hr0'
      rw [h3 i j, hd2]; ring

/-- Descent with one real prime `N` that may divide all entries. -/
lemma descN {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (h2 : IsUnit (2 : R))
    {w : Fin 16 → Fin 16 → R} {N : R} (hN : Prime N) (hNσ : σ N = N)
    (hw : ∀ r, Prime r → (∀ i j, r ∣ w i j) → N ∣ r) (d : R) (hd0 : d ≠ 0) (hdσ : σ d = d)
    (hNd : ¬ N ∣ d) : ∀ (k : ℕ) (F : Fin 16 → R),
    (∀ i j, F i * σ (F j) + σ (F i) * F j = N ^ k * d * w i j) →
    ∃ (G : Fin 16 → R) (c : R), IsUnit c ∧ σ c = c ∧
      ((∀ i j, G i * σ (G j) + σ (G i) * G j = c * w i j) ∨
        ∃ w' : Fin 16 → Fin 16 → R, (∀ i j, w i j = N * w' i j) ∧
          ∀ i j, G i * σ (G j) + σ (G i) * G j = c * w' i j) := by
  have step : ∀ (k : ℕ) (F : Fin 16 → R),
      (∀ i j, F i * σ (F j) + σ (F i) * F j = N ^ (k + 1) * d * w i j) →
      ∃ G : Fin 16 → R, ∀ i j, N * (G i * σ (G j) + σ (G i) * G j) = N ^ k * d * w i j := by
    intro k F hF
    have hq : ∀ G : Fin 16 → R, (∀ i j, N * N * (G i * σ (G j) + σ (G i) * G j) =
        N ^ (k + 1) * d * w i j) →
        ∃ G : Fin 16 → R, ∀ i j, N * (G i * σ (G j) + σ (G i) * G j) = N ^ k * d * w i j :=
      fun G hG => ⟨G, fun i j => by
        apply mul_left_cancel₀ hN.ne_zero
        rw [← mul_assoc, hG i j]; ring⟩
    obtain ⟨G, hG | hG⟩ := dstep σ hN ⟨N ^ k * d, by ring⟩ hF h2
    · refine hq G fun i j => ?_
      rw [← hF i j, hG i, hG j, map_mul, map_mul, hNσ]; ring
    · refine hq G fun i j => ?_
      have hG' : ∀ i, F i = N * σ (G i) := fun i => by rw [← hNσ, ← map_mul, ← hG i, hσ]
      rw [← hF i j, hG i, hG j, hG' i, hG' j]; ring
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro F hF
    obtain ⟨G, c, hc, hcσ, hG⟩ := descD σ hσ h2 d hd0 hdσ
      (fun r hr hrd hrw => hNd ((hw r hr hrw).trans hrd)) F (by simpa using hF)
    exact ⟨G, c, hc, hcσ, Or.inl hG⟩
  | one =>
    intro F hF
    obtain ⟨G, hG⟩ := step 0 F hF
    have hdv : ∀ i j, N ∣ w i j := fun i j => by
      have : N ∣ d * w i j := ⟨_, by rw [hG i j]; ring⟩
      exact (hN.dvd_or_dvd this).resolve_left hNd
    choose w' hw' using hdv
    obtain ⟨G', c, hc, hcσ, hG'⟩ := descD σ hσ h2 (w := w') d hd0 hdσ
      (fun r hr hrd hrw => hNd ((hw r hr fun i j => by
        rw [hw' i j]; exact (hrw i j).mul_left _).trans hrd)) G (fun i j => by
        apply mul_left_cancel₀ hN.ne_zero
        rw [hG i j, hw' i j]; ring)
    exact ⟨G', c, hc, hcσ, Or.inr ⟨w', hw', hG'⟩⟩
  | more k ih _ =>
    intro F hF
    obtain ⟨G, hG⟩ := step (k + 1) F hF
    exact ih G fun i j => by
      apply mul_left_cancel₀ hN.ne_zero
      rw [hG i j]; ring
end Q2

section Q3
open MvPolynomial Matrix

lemma eval_scale {P : MvPolynomial (Fin 16) ℝ} {n : ℕ} (h : P.IsHomogeneous n) (t : ℝ)
    (x : Fin 16 → ℝ) : eval (fun i => t * x i) P = t ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = n := by
    have := h (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma sph {x : Fin 16 → ℝ} (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ u : Fin 16 → ℝ,
    ∑ i, u i * u i = 1 ∧ x = fun i => r * u i := by
  have hp : 0 < ∑ i, x i * x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  have hr := Real.sqrt_pos.2 hp
  refine ⟨_, hr, fun i => (√(∑ i, x i * x i))⁻¹ * x i, ?_, ?_⟩
  · have : ∀ i, (√(∑ i, x i * x i))⁻¹ * x i * ((√(∑ i, x i * x i))⁻¹ * x i) =
        (√(∑ i, x i * x i) * √(∑ i, x i * x i))⁻¹ * (x i * x i) := fun i => by
      rw [mul_inv]; ring
    simp only [this, ← Finset.mul_sum]
    rw [Real.mul_self_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  · funext i
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

lemma hom_ext {f g : MvPolynomial (Fin 16) ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    (hg : g.IsHomogeneous n) (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → eval u f = eval u g) :
    f = g := by
  have h1 : X 0 * f = X 0 * g := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_mul, eval_X]
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨r, -, u, hu, rfl⟩ := sph hx
      rw [eval_scale hf, eval_scale hg, h u hu]
  exact mul_left_cancel₀ (X_ne_zero 0) h1

lemma vv (a b c d : Fin 16 → ℝ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A rank-two orthogonal projection written with two orthogonal vectors of its image. -/
lemma proj_two {Q : Matrix (Fin 16) (Fin 16) ℝ} (h1 : Q.transpose = Q) (h2 : Q * Q = Q)
    (h3 : Q.trace = 2) {p q : Fin 16 → ℝ} (hp : Q.mulVec p = p) (hq : Q.mulVec q = q)
    (hpq : p ⬝ᵥ q = 0) (i j : Fin 16) :
    (q ⬝ᵥ q) * (p i * p j) + (p ⬝ᵥ p) * (q i * q j) = (p ⬝ᵥ p) * (q ⬝ᵥ q) * Q i j := by
  have hqp : q ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hpq
  have e1 : ∀ v : Fin 16 → ℝ, Q.mulVec v = v → Q * vecMulVec v v = vecMulVec v v := fun v hv => by
    rw [Matrix.mul_vecMulVec, hv]
  have e2 : ∀ v : Fin 16 → ℝ, Q.mulVec v = v → vecMulVec v v * Q = vecMulVec v v := fun v hv => by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, h1, hv]
  have ht : ∀ v : Fin 16 → ℝ, (vecMulVec v v).trace = v ⬝ᵥ v := fun v => by
    simp [Matrix.trace, vecMulVec_apply, dotProduct]
  obtain ⟨D, hD⟩ : ∃ D, D = ((p ⬝ᵥ p) * (q ⬝ᵥ q)) • Q - (q ⬝ᵥ q) • vecMulVec p p -
    (p ⬝ᵥ p) • vecMulVec q q := ⟨_, rfl⟩
  have hDt : D.transpose = D := by
    rw [hD]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, h1, Matrix.transpose_vecMulVec]
  have hDD : D * D = ((p ⬝ᵥ p) * (q ⬝ᵥ q)) • D := by
    rw [hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h2, e1 p hp,
      e1 q hq, e2 p hp, e2 q hq, vv, hpq, hqp, zero_smul, smul_zero]
    module
  have hDtr : D.trace = 0 := by
    rw [hD]
    simp only [Matrix.trace_sub, Matrix.trace_smul, h3, ht, smul_eq_mul]
    ring
  have hz : ∑ i, ∑ j, D i j * D i j = 0 := by
    have : (D * D.transpose).trace = 0 := by rw [hDt, hDD, Matrix.trace_smul, hDtr, smul_zero]
    simpa [Matrix.trace, Matrix.mul_apply] using this
  have h0 : D i j = 0 := by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (D i j)).1 hz i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_self_nonneg (D i j)).1 h4 j (Finset.mem_univ j))
  rw [hD] at h0
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h0
  linarith

lemma ev_real (p : MvPolynomial (Fin 16) ℝ) (x : Fin 16 → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (map Complex.ofRealHom p) = ((eval x p : ℝ) : ℂ) :=
  (MvPolynomial.map_eval Complex.ofRealHom x p).symm

lemma ev_conj (p : MvPolynomial (Fin 16) ℂ) (x : Fin 16 → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (map (starRingEnd ℂ) p) =
      starRingEnd ℂ (eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  rw [MvPolynomial.map_eval]
  congr 2
  funext i
  simp

lemma ev_diff (p : MvPolynomial (Fin 16) ℂ) :
    Differentiable ℝ (fun x : Fin 16 → ℝ => eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (Complex.ofRealCLM.differentiable.comp (differentiable_apply i))

/-- A polynomial that is homogeneous of degree one on real lines is a linear form. -/
lemma lin (p : MvPolynomial (Fin 16) ℂ)
    (h : ∀ x : Fin 16 → ℝ, x ≠ 0 → ∀ t : ℝ, eval (fun i => ((t * x i : ℝ) : ℂ)) p =
      (t : ℂ) * eval (fun i => ((x i : ℝ) : ℂ)) p) :
    ∃ M : Fin 16 → ℂ, ∀ x : Fin 16 → ℝ, x ≠ 0 →
      eval (fun i => ((x i : ℝ) : ℂ)) p = ∑ j, (x j : ℂ) * M j := by
  set f := fun x : Fin 16 → ℝ => eval (fun i => ((x i : ℝ) : ℂ)) p with hf
  let L := fderiv ℝ f 0
  refine ⟨fun j => L (Pi.single j 1), fun x hx => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have h2 : HasFDerivAt f L ((0 : ℝ) • x) := by
    rw [zero_smul]; exact (ev_diff p 0).hasFDerivAt
  have h3 : HasDerivAt (f ∘ fun t : ℝ => t • x) (L x) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1
  have h4 : (f ∘ fun t : ℝ => t • x) = fun t : ℝ => (t : ℂ) * f x := by
    funext t; exact h x hx t
  have h5 : HasDerivAt (fun t : ℝ => (t : ℂ) * f x) (1 * f x) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (f x)
  rw [h4] at h3
  have h6 : f x = L x := by rw [← one_mul (f x)]; exact h5.unique h3
  show f x = _
  rw [h6]
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (x j) : Fin 16 → ℝ) = x j • Pi.single j 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Complex.real_smul]
end Q3

section Q3b
open MvPolynomial
/-- A real polynomial that scales like a homogeneous one is homogeneous. -/
lemma homog_of_eval {p : MvPolynomial (Fin 16) ℝ} {d : ℕ}
    (h : ∀ (t : ℝ) (x : Fin 16 → ℝ), eval (fun i => t * x i) p = t ^ d * eval x p) : p.IsHomogeneous d := by
  have h0 : ∀ k, k ≠ d → homogeneousComponent k p = 0 := by
    intro k hk
    refine MvPolynomial.funext fun x => ?_
    let f : Polynomial ℝ := ∑ k ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (eval x (homogeneousComponent k p)) * Polynomial.X ^ k -
      Polynomial.C (eval x p) * Polynomial.X ^ d
    have hf : f = 0 := by
      refine Polynomial.funext fun t => ?_
      simp only [f, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      have h1 := h t x
      conv_lhs at h1 => rw [← sum_homogeneousComponent p]
      rw [map_sum] at h1
      simp only [eval_scale (homogeneousComponent_isHomogeneous _ p)] at h1
      rw [sub_eq_zero, mul_comm (eval x p), ← h1]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h2 := congrArg (fun q => Polynomial.coeff q k) hf
    simp only [f, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg hk, mul_zero, sub_zero, mul_ite, mul_one, Polynomial.coeff_zero, Finset.sum_ite_eq] at h2
    rw [map_zero]
    by_cases h3 : k ∈ Finset.range (p.totalDegree + 1)
    · rwa [if_pos h3] at h2
    · rw [homogeneousComponent_eq_zero k p (by simpa using h3), map_zero]
  have h1 : p = homogeneousComponent d p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    by_cases h3 : d ∈ Finset.range (p.totalDegree + 1)
    · exact Finset.sum_eq_single_of_mem d h3 fun k _ hk => h0 k hk
    · rw [homogeneousComponent_eq_zero d p (by simpa using h3)]
      exact Finset.sum_eq_zero fun k hk => h0 k fun h => h3 (h ▸ hk)
  rw [h1]
  exact homogeneousComponent_isHomogeneous _ _

end Q3b

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T2

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T2

section Q4
open MvPolynomial Matrix

/-- The product of the two squared norms is a square. -/
lemma prod_sq {w : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ} {P₁ P₂ : Fin 16 → MvPolynomial (Fin 16) ℝ}
    {a b N : MvPolynomial (Fin 16) ℝ} {d e₀ : ℕ} (he₀ : e₀ ≠ 0) (hd : Odd d) (hNi : Irreducible N)
    (hN2 : N.IsHomogeneous 2) (habh : (a * b).IsHomogeneous (4 * d))
    (hpos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x (a * b)) (hNpos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x N)
    (hI : ∀ i j, N ^ e₀ * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j)
    (hT : ∑ i, w i i = 2 * N ^ e₀) (hS : ∀ i j, ∑ k, w i k * w k j = N ^ e₀ * w i j)
    (hsym : ∀ i j, w i j = w j i) : ∃ T : MvPolynomial (Fin 16) ℝ, a * b = T ^ 2 := by
  have hne : (fun _ : Fin 16 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hab0 : a * b ≠ 0 := by
    intro h
    have := hpos _ hne
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  have h2u : IsUnit (2 : MvPolynomial (Fin 16) ℝ) := by
    rw [show (2 : MvPolynomial (Fin 16) ℝ) = C 2 from (map_ofNat C 2).symm]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map C
  have hm : ∀ p : Fin 16 × Fin 16, a * b * (w p.1 p.1 * w p.2 p.2 - w p.1 p.2 * w p.1 p.2) =
      (N ^ e₀ * (P₁ p.1 * P₂ p.2 - P₁ p.2 * P₂ p.1)) ^ 2 := by
    rintro ⟨i, j⟩
    apply mul_left_cancel₀ hab0
    calc a * b * (a * b * (w i i * w j j - w i j * w i j))
        = (a * b * w i i) * (a * b * w j j) - (a * b * w i j) * (a * b * w i j) := by ring
      _ = _ := by rw [← hI i i, ← hI j j, ← hI i j]; ring
  have hs : ∑ p : Fin 16 × Fin 16, (w p.1 p.1 * w p.2 p.2 - w p.1 p.2 * w p.1 p.2) = 2 * N ^ (2 * e₀) := by
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have e1 : ∑ i, ∑ j, w i i * w j j = (∑ i, w i i) * ∑ j, w j j := by
      rw [Finset.sum_mul_sum]
    have e2 : ∑ i, ∑ j, w i j * w i j = N ^ e₀ * ∑ i, w i i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hS i i]
      exact Finset.sum_congr rfl fun j _ => by rw [hsym j i]
    show ∑ i, ∑ j, w i i * w j j - ∑ i, ∑ j, w i j * w i j = _
    rw [e1, e2, hT]; ring
  obtain ⟨s, c, hc, h⟩ := sq_class Finset.univ (a * b) N hNi hab0 _ _ hm (2 * e₀) (by omega) 2 h2u hs
  obtain ⟨c0, hc0, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hc
  have hc0' : c0 ≠ 0 := hc0.ne_zero
  rcases h with h | h
  · have hcp : 0 < c0 := by
      have h1 := hpos _ hne
      rw [h, map_mul, map_pow, eval_C] at h1
      exact pos_of_mul_pos_left h1 (sq_nonneg _)
    refine ⟨C (√c0) * s, ?_⟩
    rw [h, mul_pow, ← C_pow, Real.sq_sqrt hcp.le]
  · exfalso
    obtain ⟨e, he⟩ := hd
    have hodd : ∀ x : Fin 16 → ℝ, x ≠ 0 → ((eval (-x) s : ℝ) : ℂ) = -((eval x s : ℝ) : ℂ) := by
      intro x hx
      have h1 := scal (map Complex.ofRealHom s) (2 * d - 1) x (fun t ht => by
        have h2 := ev_real s (fun i => t * x i)
        rw [h2, ev_real s x, Complex.normSq_ofReal, Complex.normSq_ofReal]
        have h3 := eval_scale habh t x
        rw [h] at h3
        simp only [map_mul, map_pow, eval_C, eval_scale hN2] at h3
        have h4 : c0 * eval x N * t ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hc0' (hNpos x hx).ne') (pow_ne_zero 2 ht)
        apply mul_left_cancel₀ h4
        have h5 : t ^ (4 * d) = t ^ 2 * t ^ (2 * (2 * d - 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [h5] at h3
        linear_combination h3) (-1)
      have h2 := ev_real s (fun i => -1 * x i)
      rw [h2, ev_real s x] at h1
      have h3 : (fun i => -1 * x i) = -x := by funext i; simp
      rw [h3] at h1
      have h6 : ((-1 : ℝ) : ℂ) ^ (2 * d - 1) = -1 := by
        rw [Complex.ofReal_neg, Complex.ofReal_one]
        exact Odd.neg_one_pow ⟨2 * e, by omega⟩
      rw [h1, h6]
      ring
    obtain ⟨x, hx, h0⟩ := odd_zero (fun x => ((eval x s : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval s)) hodd
    have h1 := hpos x hx
    rw [h, map_mul, map_pow, Complex.ofReal_eq_zero.1 h0] at h1
    simp at h1

/-- Real form of the complex factorization. -/
lemma re_form {v : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ} {G : Fin 16 → MvPolynomial (Fin 16) ℂ}
    {γ : ℝ} (h : ∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
      C (γ : ℂ) * map Complex.ofRealHom (v i j)) (x : Fin 16 → ℝ) (i j : Fin 16) :
    γ * eval x (v i j) = 2 * ((eval (fun i => ((x i : ℝ) : ℂ)) (G i)).re *
        (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).re +
      (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).im * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).im) := by
  have h1 := congrArg (eval (fun i => ((x i : ℝ) : ℂ))) (h i j)
  simp only [map_add, map_mul, ev_conj, ev_real, eval_C] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im] at h2
  linarith

/-- The complex vector field that starts the descent and the outcome of the descent. -/
lemma factor {w : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ} {P₁ P₂ : Fin 16 → MvPolynomial (Fin 16) ℝ}
    {a b T : MvPolynomial (Fin 16) ℝ} {e₀ : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = T ^ 2)
    (hI : ∀ i j, (∑ i, X i * X i) ^ e₀ * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j)
    (hT : ∑ i, w i i = 2 * (∑ i, X i * X i) ^ e₀) :
    ∃ (G : Fin 16 → MvPolynomial (Fin 16) ℂ) (γ : ℝ), γ ≠ 0 ∧
      ((∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
        C (γ : ℂ) * map Complex.ofRealHom (w i j)) ∨
      ∃ v : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ, (∀ i j, w i j = (∑ i, X i * X i) * v i j) ∧
        ∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
          C (γ : ℂ) * map Complex.ofRealHom (v i j)) := by
  obtain ⟨NR, hNR⟩ : ∃ NR : MvPolynomial (Fin 16) ℝ, NR = ∑ i, X i * X i := ⟨_, rfl⟩
  rw [← hNR] at hI hT ⊢
  obtain ⟨ι, hι⟩ : ∃ ι, ι = (map Complex.ofRealHom : MvPolynomial (Fin 16) ℝ →+* _) := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = (map (starRingEnd ℂ) : MvPolynomial (Fin 16) ℂ →+* _) := ⟨_, rfl⟩
  have hιinj : Function.Injective ι := hι ▸ map_injective _ Complex.ofReal_injective
  have hσ : ∀ x, σ (σ x) = x := fun x => by
    rw [hσd, MvPolynomial.map_map]
    have : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
    rw [this, MvPolynomial.map_id]
  have hσι : ∀ p, σ (ι p) = ι p := fun p => by
    have : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom :=
      RingHom.ext fun z => Complex.conj_ofReal z
    rw [hσd, hι, MvPolynomial.map_map, this]
  have hσI : σ (C Complex.I) = -C Complex.I := by rw [hσd, map_C]; simp
  have hII : (C Complex.I * C Complex.I : MvPolynomial (Fin 16) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have h2u : IsUnit (2 : MvPolynomial (Fin 16) ℂ) := by
    rw [show (2 : MvPolynomial (Fin 16) ℂ) = C 2 from (map_ofNat C 2).symm]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map C
  have hNi : Irreducible (ι NR) := by
    have : ι NR = ∑ i, X i * X i := by rw [hι, hNR]; simp
    rw [this]; exact irrC
  have hNp : Prime (ι NR) := UniqueFactorizationMonoid.irreducible_iff_prime.1 hNi
  have hNR0 : NR ≠ 0 := fun h => hNi.ne_zero (by rw [h, map_zero])
  have hd0 : ι (2 * (a * b ^ 2) * NR ^ e₀) ≠ 0 := by
    rw [Ne, map_eq_zero_iff ι hιinj]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hb))) (pow_ne_zero _ hNR0)
  obtain ⟨k, d, hNd, hdk⟩ := WfDvdMonoid.max_power_factor hd0 hNi
  have hd : d ≠ 0 := by rintro rfl; exact hNd (dvd_zero _)
  have hdσ : σ d = d := by
    apply mul_left_cancel₀ (pow_ne_zero k hNp.ne_zero)
    rw [← hdk]
    conv_rhs => rw [← hσι, hdk]
    rw [map_mul, map_pow, hσι]
  have hw : ∀ r, Prime r → (∀ i j, r ∣ ι (w i j)) → ι NR ∣ r := by
    intro r hr h
    have h1 : r ∣ ι (∑ i, w i i) := by
      rw [map_sum]; exact Finset.dvd_sum fun i _ => h i i
    rw [hT, map_mul, map_pow, map_ofNat] at h1
    exact hr.irreducible.dvd_symm hNi (hr.dvd_of_dvd_pow ((h2u.dvd_mul_left).1 h1))
  obtain ⟨G, c, hc, hcσ, hG⟩ := descN σ hσ h2u (w := fun i j => ι (w i j)) hNp (hσι NR) hw d hd hdσ
    hNd k (fun i => ι (NR ^ e₀ * b * P₁ i) + C Complex.I * ι (NR ^ e₀ * T * P₂ i)) (by
      intro i j
      rw [← hdk]
      simp only [map_add, map_mul, hσι, hσI]
      have e := congrArg ι (congrArg (fun p => 2 * b * NR ^ e₀ * p) (hI i j))
      have e2 := congrArg ι hab
      simp only [map_add, map_mul, map_pow, map_ofNat] at e e2 ⊢
      linear_combination e - 2 * ι NR ^ (2 * e₀) * ι (P₂ i) * ι (P₂ j) * e2 -
        2 * ι NR ^ (2 * e₀) * ι T ^ 2 * ι (P₂ i) * ι (P₂ j) * hII)
  obtain ⟨c0, hc0, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hc
  have hcr : starRingEnd ℂ c0 = c0 := by
    rw [hσd, map_C] at hcσ
    exact C_injective _ _ hcσ
  obtain ⟨γ, rfl⟩ := Complex.conj_eq_iff_real.1 hcr
  refine ⟨G, γ, fun h => hc0.ne_zero (by rw [h]; simp), ?_⟩
  rw [← hι, ← hσd]
  rcases hG with hG | ⟨w', hw', hG⟩
  · exact Or.inl hG
  · right
    -- the quotient is real
    have hre : ∀ i j, ∃ v, w' i j = ι v := by
      intro i j
      have hf : σ (w' i j) = w' i j := by
        apply mul_left_cancel₀ hNp.ne_zero
        rw [← hw' i j]
        conv_lhs => rw [← hσι NR, ← map_mul, ← hw' i j]
        exact hσι _
      have hc : ∀ m, coeff m (w' i j) = ((coeff m (w' i j)).re : ℂ) := by
        intro m
        have := congrArg (coeff m) hf
        rw [hσd, coeff_map] at this
        exact (Complex.conj_eq_iff_re.1 this).symm
      have hr : w' i j ∈ Set.range (map Complex.ofRealHom : MvPolynomial (Fin 16) ℝ →+* _) := by
        rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
        intro z hz
        obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
        exact ⟨_, (hc m).symm⟩
      obtain ⟨v, hv⟩ := hr
      exact ⟨v, by rw [hι, hv]⟩
    choose v hv using hre
    refine ⟨v, fun i j => hιinj ?_, fun i j => by rw [hG i j, hv i j]⟩
    rw [map_mul, ← hv i j]
    exact hw' i j

end Q4

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T2

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T2

section Q5
open MvPolynomial Matrix

lemma N_hom : (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ => (isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ j)

lemma N_eval (u : Fin 16 → ℝ) : eval u (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) = ∑ i, u i * u i := by
  simp

/-- The quotient of a homogeneous polynomial by the squared norm is homogeneous. -/
lemma div_hom {s : ℕ} {P : MvPolynomial (Fin 16) ℝ} (hP : P.IsHomogeneous (s + 2))
    (h : (∑ i, X i * X i) ∣ P) :
    ∃ P' : MvPolynomial (Fin 16) ℝ, P'.IsHomogeneous s ∧ P = (∑ i, X i * X i) * P' := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨homogeneousComponent s Q, homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h1 : homogeneousComponent (s + 2) P = P := by
    rw [homogeneousComponent_of_mem hP, if_pos rfl]
  have h2 : Q = ∑ k ∈ Finset.range (Q.totalDegree + 1), homogeneousComponent k Q :=
    (sum_homogeneousComponent Q).symm
  have h3 : homogeneousComponent (s + 2) ((∑ i, X i * X i) * Q) =
      ∑ k ∈ Finset.range (Q.totalDegree + 1), if k = s then (∑ i, X i * X i) * homogeneousComponent k Q
        else 0 := by
    conv_lhs => rw [h2, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [homogeneousComponent_of_mem (N_hom.mul (homogeneousComponent_isHomogeneous k Q))]
    by_cases hk : k = s
    · rw [if_pos hk, if_pos (by omega)]
    · rw [if_neg hk, if_neg (by omega)]
  rw [← h1, hQ, h3, Finset.sum_ite_eq']
  split_ifs with h4
  · rfl
  · rw [homogeneousComponent_eq_zero s Q (by simpa using h4), mul_zero]

/-- Real and imaginary part of a complex polynomial. -/
lemma re_im (p : MvPolynomial (Fin 16) ℂ) : ∃ A B : MvPolynomial (Fin 16) ℝ, ∀ x : Fin 16 → ℝ,
    eval (fun i => ((x i : ℝ) : ℂ)) p = ((eval x A : ℝ) : ℂ) + ((eval x B : ℝ) : ℂ) * Complex.I := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a.re, C a.im, fun x => by simp only [eval_C]; exact (Complex.re_add_im a).symm⟩
  | add p q hp hq =>
    obtain ⟨A, B, h⟩ := hp
    obtain ⟨A', B', h'⟩ := hq
    exact ⟨A + A', B + B', fun x => by rw [map_add, h, h', map_add, map_add]; push_cast; ring⟩
  | mul_X p i hp =>
    obtain ⟨A, B, h⟩ := hp
    exact ⟨A * X i, B * X i, fun x => by
      rw [map_mul, h, map_mul, map_mul, eval_X, eval_X]; push_cast; ring⟩

/-- The case in which the squared norm does not divide all entries. -/
lemma prim (e : ℕ) (he0 : e ≠ 0) (w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ))
    (hwh : ∀ l i, (w l i).IsHomogeneous (2 * e))
    (hW : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W ∧ W.mulVec u = 0 ∧ W.trace = 2)
    (hD : OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.Dual fun u => Matrix.of fun l i => eval u (w l i))
    (hnd : ¬ ∀ i j, (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) ∣ w i j) :
    ∃ (s : ℕ) (P Q : Fin 16 → MvPolynomial (Fin 16) ℝ), Odd s ∧ s ≤ e ∧ (∀ i, (P i).IsHomogeneous s) ∧
      (∀ i, (Q i).IsHomogeneous s) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => MvPolynomial.eval u (w l i)) =
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (P i)) (fun i => MvPolynomial.eval u (P i)) +
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (Q i)) (fun i => MvPolynomial.eval u (Q i)) := by
  have hneg : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ l i, eval (-u) (w l i) = eval u (w l i) := by
    intro u _ l i
    have h1 := eval_scale (hwh l i) (-1) u
    rw [show (fun i => -1 * u i) = -u by funext i; simp, (even_two_mul e).neg_one_pow, one_mul] at h1
    exact h1
  obtain ⟨s₁, s₂, hs1, hs2, hso, hs⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T1.top
    (fun u => Matrix.of fun l i => eval u (w l i))
    (Continuous.continuousOn (continuous_matrix fun l i => MvPolynomial.continuous_eval (w l i)))
    (fun u hu => by ext l i; exact hneg u hu l i)
    (fun u hu => (hW u hu).1) (fun u hu => (hW u hu).2.1) hD
    (fun u hu => (hW u hu).2.2.2)
  obtain ⟨d, P₁, P₂, hd, hP1, hP2, hP⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T1.app e w s₁ s₂ hwh
    (fun u hu => ⟨(hW u hu).1, (hW u hu).2.1⟩) hs1 hs2 hso hs
  obtain ⟨N, hN⟩ : ∃ N : MvPolynomial (Fin 16) ℝ, N = ∑ i, X i * X i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i, P₁ i * P₁ i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i, P₂ i * P₂ i := ⟨_, rfl⟩
  have hNe : ∀ x, eval x N = ∑ i, x i * x i := fun x => by rw [hN]; simp
  have hae : ∀ x, eval x a = ∑ i, eval x (P₁ i) * eval x (P₁ i) := fun x => by rw [ha]; simp
  have hbe : ∀ x, eval x b = ∑ i, eval x (P₂ i) * eval x (P₂ i) := fun x => by rw [hb]; simp
  have hNh : N.IsHomogeneous 2 := by
    rw [hN]
    exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)
  have hah : a.IsHomogeneous (d + d) := by
    rw [ha]; exact IsHomogeneous.sum _ _ _ fun i _ => (hP1 i).mul (hP1 i)
  have hbh : b.IsHomogeneous (d + d) := by
    rw [hb]; exact IsHomogeneous.sum _ _ _ fun i _ => (hP2 i).mul (hP2 i)
  have hN2h : (N ^ e).IsHomogeneous (2 * e) := hNh.pow e
  have hu1 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → eval u N = 1 := fun u hu => by rw [hNe, hu]
  have hNpos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x N := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    rw [eval_scale hNh, hu1 u hu]; positivity
  have hapos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x a := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    have : 0 < eval u a := by rw [hae]; exact (hP u hu).1
    rw [eval_scale hah]; positivity
  have hbpos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x b := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    have : 0 < eval u b := by rw [hbe]; exact (hP u hu).2.1
    rw [eval_scale hbh]; positivity
  have hI : ∀ i j, N ^ e * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j := by
    intro i j
    have h1 : (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)).IsHomogeneous (d + d + (d + d)) :=
      (hbh.mul ((hP1 i).mul (hP1 j))).add (hah.mul ((hP2 i).mul (hP2 j)))
    refine hom_ext (n := 2 * e + (d + d + (d + d))) (hN2h.mul h1) ?_ fun u hu => ?_
    · rw [add_comm]; exact (hah.mul hbh).mul (hwh i j)
    · obtain ⟨-, -, h3, h4, h5⟩ := hP u hu
      obtain ⟨k1, k2, -, k4⟩ := hW u hu
      have := proj_two k1 k2 k4 h4 h5 h3 i j
      simp only [map_mul, map_add, map_pow, hu1 u hu, one_pow, one_mul, hae, hbe]
      exact this
  have hsym : ∀ i j, w i j = w j i := fun i j =>
    hom_ext (hwh i j) (hwh j i) fun u hu => congrFun (congrFun (hW u hu).1 j) i
  have h2C : (2 : MvPolynomial (Fin 16) ℝ) = C 2 := (map_ofNat C 2).symm
  have hT : ∑ i, w i i = 2 * N ^ e := by
    refine hom_ext (n := 2 * e) (IsHomogeneous.sum _ _ _ fun i _ => hwh i i) ?_ fun u hu => ?_
    · rw [h2C]; exact hN2h.C_mul 2
    · rw [map_mul, map_pow, hu1 u hu, map_sum, h2C, eval_C, one_pow, mul_one]
      exact (hW u hu).2.2.2
  have hS : ∀ i j, ∑ k, w i k * w k j = N ^ e * w i j := by
    intro i j
    refine hom_ext (n := 2 * e + 2 * e) (IsHomogeneous.sum _ _ _ fun k _ => (hwh i k).mul (hwh k j))
      (hN2h.mul (hwh i j)) fun u hu => ?_
    rw [map_mul, map_pow, hu1 u hu, map_sum, one_pow, one_mul]
    have := congrFun (congrFun (hW u hu).2.1 i) j
    simp only [Matrix.mul_apply, Matrix.of_apply] at this
    simpa only [map_mul] using this
  have hWP : ∀ i, ∑ j, w i j * P₁ j = N ^ e * P₁ i := by
    intro i
    refine hom_ext (n := 2 * e + d) (IsHomogeneous.sum _ _ _ fun k _ => (hwh i k).mul (hP1 k))
      (hN2h.mul (hP1 i)) fun u hu => ?_
    rw [map_mul, map_pow, hu1 u hu, map_sum, one_pow, one_mul]
    have := congrFun (hP u hu).2.2.2.1 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simpa only [map_mul] using this
  have hNi : Irreducible N := hN ▸ irrR
  have habh : (a * b).IsHomogeneous (4 * d) := by
    have := hah.mul hbh
    rwa [show d + d + (d + d) = 4 * d by ring] at this
  obtain ⟨T, hTT⟩ := prod_sq he0 hd hNi hNh habh
    (fun x hx => by rw [map_mul]; exact mul_pos (hapos x hx) (hbpos x hx)) hNpos hI hT hS hsym
  have hne : (fun _ : Fin 16 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have ha0 : a ≠ 0 := by
    intro h; have := hapos _ hne; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hb0 : b ≠ 0 := by
    intro h; have := hbpos _ hne; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hfac := factor (w := w) (P₁ := P₁) (P₂ := P₂) (e₀ := e) ha0 hb0 hTT
    (by rw [← hN]; exact hI) (by rw [← hN]; exact hT)
  rw [← hN] at hfac hnd
  obtain ⟨G, γ, hγ0, hG | ⟨v, hwv, -⟩⟩ := hfac
  swap
  · exact absurd (fun i j => ⟨v i j, hwv i j⟩) hnd
  have hre := re_form hG
  have hsc : ∀ (x : Fin 16 → ℝ) (i : Fin 16) (t : ℝ), eval (fun i => ((t * x i : ℝ) : ℂ)) (G i) =
      (t : ℂ) ^ e * eval (fun i => ((x i : ℝ) : ℂ)) (G i) := by
    intro x i t
    exact scal (G i) e x (fun t _ => by
      have e1 := hre (fun i => t * x i) i i
      have e2 := hre x i i
      rw [eval_scale (hwh i i)] at e1
      rw [Complex.normSq_apply, Complex.normSq_apply]
      linear_combination (1 / 2) * t ^ (2 * e) * e2 - (1 / 2) * e1) t
  have hodd : Odd e := by
    by_contra hev0
    rw [Nat.not_odd_iff_even] at hev0
    have hev : ∀ x : Fin 16 → ℝ, ∀ i, eval (fun i => (((-x) i : ℝ) : ℂ)) (G i) =
        eval (fun i => ((x i : ℝ) : ℂ)) (G i) := by
      intro x i
      have h1 := hsc x i (-1)
      have h3 : (fun i => ((-1 * x i : ℝ) : ℂ)) = fun i => (((-x) i : ℝ) : ℂ) := by
        funext i; simp
      rw [h3] at h1
      rw [h1, Complex.ofReal_neg, Complex.ofReal_one, hev0.neg_one_pow, one_mul]
    have hPodd : ∀ x : Fin 16 → ℝ, ∀ i, eval (-x) (P₁ i) = -eval x (P₁ i) := by
      intro x i
      have h1 := eval_scale (hP1 i) (-1) x
      rw [hd.neg_one_pow, show (fun i => -1 * x i) = -x by funext i; simp] at h1
      rw [h1]; ring
    obtain ⟨x, hx, h0⟩ := odd_zero
      (fun x => ∑ i, ((eval x (P₁ i) : ℝ) : ℂ) * eval (fun i => ((x i : ℝ) : ℂ)) (G i))
      (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval (P₁ i))).mul
          (ev_diff (G i)).continuous)
      (fun x _ => by
        simp only [hev, hPodd]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring)
    have hr0 := congrArg Complex.re h0
    have hi0 := congrArg Complex.im h0
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.zero_re, Complex.zero_im] at hr0 hi0
    have hz : ∀ i, eval x (P₁ i) = 0 := by
      intro i
      have h1 := congrArg (eval x) (hWP i)
      rw [map_sum, map_mul, map_pow] at h1
      have h2 : γ * (eval x N ^ e * eval x (P₁ i)) = 0 := by
        rw [← h1, Finset.mul_sum]
        have h3 : ∀ j, γ * eval x (w i j * P₁ j) =
            2 * (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).re *
              (eval x (P₁ j) * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).re) +
            2 * (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).im *
              (eval x (P₁ j) * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).im) := fun j => by
          rw [map_mul]
          linear_combination eval x (P₁ j) * hre x i j
        simp only [h3]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr0, hi0]
        ring
      have h4 := (mul_eq_zero.1 h2).resolve_left hγ0
      exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero e (hNpos x hx).ne')
    have := hapos x hx
    rw [hae] at this
    simp [hz] at this
  have hγ : 0 < γ := by
    have h1 := congrArg (eval (fun _ : Fin 16 => (1 : ℝ))) hT
    rw [map_sum, h2C, map_mul, map_pow, eval_C] at h1
    have h3 : 0 ≤ γ * (2 * eval (fun _ : Fin 16 => (1 : ℝ)) N ^ e) := by
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [hre]
      have := mul_self_nonneg (eval (fun i : Fin 16 => ((1 : ℝ) : ℂ)) (G i)).re
      have := mul_self_nonneg (eval (fun i : Fin 16 => ((1 : ℝ) : ℂ)) (G i)).im
      linarith
    have h4 : 0 < 2 * eval (fun _ : Fin 16 => (1 : ℝ)) N ^ e := by
      have := pow_pos (hNpos _ hne) e; linarith
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h3 h4) (Ne.symm hγ0)
  choose A B hAB using fun i => re_im (G i)
  have hA : ∀ x i, (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).re = eval x (A i) := fun x i => by
    rw [hAB]; simp
  have hB : ∀ x i, (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).im = eval x (B i) := fun x i => by
    rw [hAB]; simp
  refine ⟨e, fun i => C √(2 / γ) * A i, fun i => C √(2 / γ) * B i, hodd, le_rfl,
    fun i => (homog_of_eval fun t x => ?_).C_mul _, fun i => (homog_of_eval fun t x => ?_).C_mul _,
    fun u hu => ?_⟩
  · rw [← hA, ← hA, hsc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  · rw [← hB, ← hB, hsc, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  · ext i j
    have hsq : √(2 / γ) * √(2 / γ) = 2 / γ := Real.mul_self_sqrt (by positivity)
    have h5 := hre u i j
    have h6 : 2 / γ * γ = 2 := by field_simp
    rw [hA, hA, hB, hB] at h5
    rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply, Matrix.of_apply, map_mul, map_mul, map_mul,
      map_mul, eval_C]
    apply mul_left_cancel₀ hγ0
    rw [h5]
    linear_combination -(eval u (A i) * eval u (A j) + eval u (B i) * eval u (B j)) * (γ * hsq + h6)

theorem main : ∀ (d : ℕ) (w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)),
    (∀ l i, (w l i).IsHomogeneous (2 * d)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W ∧ W.mulVec u = 0 ∧ W.trace = 2) →
    (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.Dual fun u => Matrix.of fun l i => eval u (w l i)) →
    ∃ (s : ℕ) (P Q : Fin 16 → MvPolynomial (Fin 16) ℝ), Odd s ∧ s ≤ d ∧ (∀ i, (P i).IsHomogeneous s) ∧
      (∀ i, (Q i).IsHomogeneous s) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => MvPolynomial.eval u (w l i)) =
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (P i)) (fun i => MvPolynomial.eval u (P i)) +
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (Q i)) (fun i => MvPolynomial.eval u (Q i)) := by
  intro d
  induction d with
  | zero =>
    intro w hw hW hD
    exfalso
    have hc : ∀ l i, ∃ c, w l i = C c := fun l i =>
      ⟨_, (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (by simpa using (hw l i).totalDegree_le)))⟩
    choose c hc using hc
    have hz : ∀ l i, c l i = 0 := by
      intro l i
      have h1 := congrFun (hW (Pi.single i 1) (by simp [Pi.single_apply])).2.2.1 l
      simpa [Matrix.mulVec, dotProduct, hc, Pi.single_apply] using h1
    have h2 := (hW (Pi.single 0 1) (by simp [Pi.single_apply])).2.2.2
    simp [Matrix.trace, hc, hz] at h2
  | succ d ih =>
    intro w hw hW hD
    by_cases h : ∀ i j, (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) ∣ w i j
    · have h1 : ∀ i j, ∃ v : MvPolynomial (Fin 16) ℝ, v.IsHomogeneous (2 * d) ∧
          w i j = (∑ i, X i * X i) * v := fun i j =>
        div_hom (s := 2 * d)
          (by have := hw i j; rwa [show 2 * (d + 1) = 2 * d + 2 by ring] at this) (h i j)
      choose v hv hwv using h1
      have he : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => eval u (w l i)) =
          Matrix.of fun l i => eval u (v l i) := by
        intro u hu
        ext l i
        have : eval u (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) = 1 := by simpa using hu
        rw [Matrix.of_apply, Matrix.of_apply, hwv, map_mul, this, one_mul]
      obtain ⟨s, P, Q, h2, h2', h3, h4, h5⟩ := ih v hv (fun u hu => by
        have := hW u hu
        dsimp only at this ⊢
        rwa [he u hu] at this) (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.Dual.congr he hD)
      exact ⟨s, P, Q, h2, h2'.trans (Nat.le_succ d), h3, h4, fun u hu => by rw [he u hu]; exact h5 u hu⟩
    · exact prim (d + 1) (Nat.succ_ne_zero d) w hw hW hD h

end Q5

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T2

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T3

open MvPolynomial Matrix

private abbrev Jac (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : Fin 16 → ℝ) :
    Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

/-- The spectral data of the Jacobi operators. -/
private def Spec (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
    (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
      Jac R u * E t u = t • E t u) ∧
    (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
    ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u

/-- The polarized curvature form. -/
private def F4 (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c d : Fin 16 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R i j k l

variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

lemma F4_jac (u v w : Fin 16 → ℝ) : w ⬝ᵥ (Jac R u).mulVec v = F4 R v u u w := by
  simp only [F4, Jac, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun l _ => by ring

lemma F4_add1 (a a' b c d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R (x • a + y • a') b c d = x * F4 R a b c d + y * F4 R a' b c d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma F4_add2 (a b b' c d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R a (x • b + y • b') c d = x * F4 R a b c d + y * F4 R a b' c d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma F4_add3 (a b c c' d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R a b (x • c + y • c') d = x * F4 R a b c d + y * F4 R a b c' d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma F4_12 (h : ∀ i j k l, R i j k l = -R j i k l) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = -F4 R b a c d := by
  simp only [F4]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [h j i]; ring

lemma F4_34 (h : ∀ i j k l, R i j k l = -R i j l k) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = -F4 R a b d c := by
  simp only [F4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [h i j l k]; ring

lemma pair (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h2 i j k l, h2 j k i l, h2 k i j l, h1 k l i j, h2 k l i j, h1 l i j k, h2 l i j k, h1 j k l i,
    h2 j k l i, h1 l i k j, h1 i k j l, h2 i k j l, h1 l j i k, h2 l j i k, h1 j l k i, h2 j l k i,
    h1 k l j i, h1 i j l k, h1 j l i k, h2 j l i k, h1 i l j k, h2 i l j k, h1 k j l i, h1 k i l j]

lemma F4_pair (h : ∀ i j k l, R i j k l = R k l i j) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = F4 R c d a b := by
  have e : ∀ f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
  simp only [F4]
  rw [e]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [h k l i j]; ring

/-- An eigenvector orthogonal to the base point lies in the image of the eigenprojection. -/
lemma mem_eig {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) {u v : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1)
    (huv : u ⬝ᵥ v = 0) (hv : (Jac R u).mulVec v = t • v) : (E t u).mulVec v = v := by
  classical
  obtain ⟨h1, h2, h3⟩ := h u hu
  have hs : v = ∑ s ∈ σ, (E s u).mulVec v := by
    have := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M.mulVec v) h3
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec, huv] at this
    rw [this]; simp
  have hz : ∀ s ∈ σ, s ≠ t → (E s u).mulVec v = 0 := by
    intro s hs' hst
    have e0 : ∀ r ∈ σ, E s u * (Jac R u * E r u) = if r = s then s • E s u else 0 := by
      intro r hr
      rw [(h1 r hr).2.2.2, Matrix.mul_smul]
      split_ifs with hrs
      · rw [hrs, (h1 s hs').2.1]
      · rw [h2 s hs' r hr (Ne.symm hrs), smul_zero]
    have e1 : (E s u).mulVec ((Jac R u).mulVec v) = s • (E s u).mulVec v := by
      conv_lhs => rw [hs]
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_mulVec]
      rw [Finset.sum_congr rfl fun r hr => by rw [e0 r hr], Finset.sum_eq_single_of_mem s hs']
      · rw [if_pos rfl, Matrix.smul_mulVec]
      · intro r _ hr; rw [if_neg hr, Matrix.zero_mulVec]
    rw [hv, Matrix.mulVec_smul] at e1
    have e2 : (t - s) • (E s u).mulVec v = 0 := by rw [sub_smul, e1, sub_self]
    exact (smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm hst))
  conv_rhs => rw [hs]
  exact (Finset.sum_eq_single_of_mem t ht hz).symm

/-- The Jacobi operators are symmetric. -/
lemma eig_sym (hp : ∀ i j k l, R i j k l = R k l i j) (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h2 : ∀ i j k l, R i j k l = -R i j l k) (u : Fin 16 → ℝ) : (Jac R u).transpose = Jac R u := by
  ext l i
  simp only [Jac, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hp l k j i, h1 j i l k, h2 i j l k]; ring

/-- Duality of the eigenvalue relation. -/
lemma duality {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ)
    (hc : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1)
    {u w : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) (hw : ∑ i, w i * w i = 1)
    (hq : (E t u).mulVec w = w) : (Jac R w).mulVec u = t • u := by
  have hp := pair h1 h2 h3
  have hww : w ⬝ᵥ w = 1 := hw
  have huu : u ⬝ᵥ u = 1 := hu
  have hJw : (Jac R u).mulVec w = t • w := by
    conv_lhs => rw [← hq]
    rw [Matrix.mulVec_mulVec, ((h u hu).1 t ht).2.2.2, Matrix.smul_mulVec, hq]
  have key : ∀ x : Fin 16 → ℝ, x ⬝ᵥ x = 1 → u ⬝ᵥ x = 0 → F4 R w u x w = 0 := by
    intro x hx hux
    have hxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hux
    have hS : ∀ s : ℝ, ∑ i, (Real.cos s • u + Real.sin s • x) i * (Real.cos s • u + Real.sin s • x) i = 1 := by
      intro s
      change (Real.cos s • u + Real.sin s • x) ⬝ᵥ (Real.cos s • u + Real.sin s • x) = 1
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hx, huu, hux, hxu,
        smul_eq_mul]
      linear_combination Real.cos_sq_add_sin_sq s
    obtain ⟨e, he⟩ : ∃ e : ℝ → Fin 16 → ℝ, ∀ s, e s = (E t (Real.cos s • u + Real.sin s • x)).mulVec w :=
      ⟨_, fun _ => rfl⟩
    have hec : Continuous e := by
      have : Continuous fun s : ℝ => E t (Real.cos s • u + Real.sin s • x) :=
        hc.comp (f := fun s : ℝ => (⟨Real.cos s • u + Real.sin s • x, hS s⟩ :
          {u : Fin 16 → ℝ // ∑ i, u i * u i = 1})) (Continuous.subtype_mk (by fun_prop) _)
      rw [show e = _ from funext he]
      exact this.matrix_mulVec continuous_const
    have he0 : e 0 = w := by rw [he]; simp [hq]
    have hid : ∀ s : ℝ, Real.sin s * (Real.cos s * (F4 R (e s) u x w + F4 R (e s) x u w) +
        Real.sin s * (F4 R (e s) x x w - F4 R (e s) u u w)) = 0 := by
      intro s
      have e1 : (Jac R (Real.cos s • u + Real.sin s • x)).mulVec (e s) = t • e s := by
        rw [he, Matrix.mulVec_mulVec, ((h _ (hS s)).1 t ht).2.2.2, Matrix.smul_mulVec]
      have e2 := congrArg (fun v => w ⬝ᵥ v) e1
      simp only [F4_jac, F4_add2, F4_add3, dotProduct_smul, smul_eq_mul] at e2
      have e3 : F4 R (e s) u u w = t * (w ⬝ᵥ e s) := by
        rw [← F4_jac, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, eig_sym hp h1 h2, hJw,
          smul_dotProduct, smul_eq_mul]
      linear_combination e2 - e3 + F4 R (e s) u u w * (1 - Real.cos_sq_add_sin_sq s)
    have cF : ∀ b c : Fin 16 → ℝ, Continuous fun s => F4 R (e s) b c w := by
      intro b c; unfold F4
      have : ∀ i, Continuous fun s => e s i := fun i => (continuous_apply i).comp hec
      fun_prop
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ s, g s = Real.cos s * (F4 R (e s) u x w + F4 R (e s) x u w) +
        Real.sin s * (F4 R (e s) x x w - F4 R (e s) u u w) := ⟨_, fun _ => rfl⟩
    have cg : Continuous g := by
      rw [show g = _ from funext hg]
      exact (Real.continuous_cos.mul ((cF _ _).add (cF _ _))).add
        (Real.continuous_sin.mul ((cF _ _).sub (cF _ _)))
    have h0 : g 0 = 0 := by
      have t1 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (g 0)) :=
        cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hpos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_gt_three]))
        have := hid s
        rw [← hg] at this
        exact ((mul_eq_zero.1 this).resolve_left hpos.ne').symm
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]; infer_instance
      exact tendsto_nhds_unique t1 t2
    rw [hg, he0] at h0
    simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h0
    have e4 : F4 R w x u w = F4 R w u x w := by
      rw [F4_pair hp, F4_12 h1, F4_34 h2, neg_neg]
    linarith
  have huu2 : u ⬝ᵥ (Jac R w).mulVec u = t := by
    have e1 : F4 R w u u w = t := by rw [← F4_jac, hJw, dotProduct_smul, hww, smul_eq_mul, mul_one]
    rw [F4_jac, F4_12 h1, F4_34 h2, neg_neg]; exact e1
  -- the remainder is orthogonal to itself
  obtain ⟨y, hy⟩ : ∃ y, y = (Jac R w).mulVec u - t • u := ⟨_, rfl⟩
  have huy : u ⬝ᵥ y = 0 := by rw [hy, dotProduct_sub, huu2, dotProduct_smul, huu, smul_eq_mul, mul_one, sub_self]
  by_cases hy0 : y = 0
  · rw [hy0] at hy; exact (sub_eq_zero.1 hy.symm)
  exfalso
  have hpos : 0 < y ⬝ᵥ y := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.dot_self_pos hy0
  have hk := key (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.nz y) (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.nz_mem hpos) (by rw [OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.nz, dotProduct_smul, huy, smul_zero])
  have e5 : y ⬝ᵥ (Jac R w).mulVec u = F4 R w u y w := by
    rw [F4_jac, F4_12 h1, F4_34 h2, neg_neg]
  have e6 : F4 R w u (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.nz y) w = (√(y ⬝ᵥ y))⁻¹ * F4 R w u y w := by
    have := F4_add3 (R := R) w u y 0 w (√(y ⬝ᵥ y))⁻¹ 0
    simpa [OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.nz] using this
  rw [e6] at hk
  have e7 := (mul_eq_zero.1 hk).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hpos).ne')
  have e8 : y ⬝ᵥ y = 0 := by
    have hyu : y ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huy
    have e9 := congrArg (fun v => y ⬝ᵥ v) hy
    simp only [dotProduct_sub, e5, e7, dotProduct_smul, hyu, smul_zero, sub_zero] at e9
    exact e9
  exact hpos.ne' e8

/-- Eigenplanes contain the velocity of the great circles that they span. -/
lemma dual {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ)
    (hc : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1)
    (hE0 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (E t u).mulVec u = 0) : OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T0.Dual (E t) := by
  intro u hu w hw hq x
  have hp := pair h1 h2 h3
  have huu : u ⬝ᵥ u = 1 := hu
  have hww : w ⬝ᵥ w = 1 := hw
  have huw : u ⬝ᵥ w = 0 := by
    rw [← hq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ((h u hu).1 t ht).1, hE0 u hu,
      zero_dotProduct]
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  have hJw : (Jac R u).mulVec w = t • w := by
    conv_lhs => rw [← hq]
    rw [Matrix.mulVec_mulVec, ((h u hu).1 t ht).2.2.2, Matrix.smul_mulVec, hq]
  have hJu := duality h1 h2 h3 h ht hc hu hw hq
  have cs := Real.cos_sq_add_sin_sq x
  have a1 : (Real.cos x • u + Real.sin x • w) ⬝ᵥ (Real.cos x • u + Real.sin x • w) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw, hwu,
      smul_eq_mul]
    linear_combination cs
  have a2 : (-Real.sin x • u + Real.cos x • w) ⬝ᵥ (-Real.sin x • u + Real.cos x • w) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw, hwu,
      smul_eq_mul]
    linear_combination cs
  refine ⟨a1, a2, mem_eig h ht a1 ?_ ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw, hwu,
      smul_eq_mul]
    ring
  · have ext : ∀ a b : Fin 16 → ℝ, (∀ z, z ⬝ᵥ a = z ⬝ᵥ b) → a = b := by
      intro a b hab
      funext i
      have := hab (Pi.single i 1)
      simpa using this
    refine ext _ _ fun z => ?_
    have z1 : ∀ c d, F4 R u u c d = 0 := fun c d => by linarith [F4_12 h1 u u c d]
    have z2 : ∀ c d, F4 R w w c d = 0 := fun c d => by linarith [F4_12 h1 w w c d]
    have z3 : F4 R w u u z = t * (z ⬝ᵥ w) := by
      rw [← F4_jac, hJw, dotProduct_smul, smul_eq_mul]
    have z4 : F4 R u w w z = t * (z ⬝ᵥ u) := by
      rw [← F4_jac, hJu, dotProduct_smul, smul_eq_mul]
    have z5 : F4 R w u w z = -(t * (z ⬝ᵥ u)) := by rw [F4_12 h1, z4]
    have z6 : F4 R u w u z = -(t * (z ⬝ᵥ w)) := by rw [F4_12 h1, z3]
    rw [F4_jac]
    simp only [F4_add1, F4_add2, F4_add3, z1, z2, z3, z4, z5, z6, dotProduct_smul, dotProduct_add,
      smul_eq_mul]
    linear_combination (t * (Real.cos x * (z ⬝ᵥ w) - Real.sin x * (z ⬝ᵥ u))) * cs

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T3

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T3

open MvPolynomial Matrix

variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

lemma jac_self (h1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin 16 → ℝ) :
    (Jac R u).mulVec u = 0 := by
  funext l
  have e1 : F4 R u u u (Pi.single l 1) = 0 := by linarith [F4_12 h1 u u u (Pi.single l 1)]
  rw [← F4_jac] at e1
  simpa using e1

lemma E_self {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    (E t u).mulVec u = 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := h u hu
  have huu : u ⬝ᵥ u = 1 := hu
  have e1 : E t u * ∑ s ∈ σ, E s u = E t u := by
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem t ht, (h1 t ht).2.1]
    intro s hs hst
    exact h2 t ht s hs (Ne.symm hst)
  rw [← e1, h3, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, huu]
  simp

private abbrev V := Fin 16 → ℝ
private abbrev Tensor := Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ
private abbrev P := MvPolynomial (Fin 16) ℝ
private abbrev PM := Matrix (Fin 16) (Fin 16) P

private noncomputable def polyNorm : P := ∑ i : Fin 16, X i * X i

private noncomputable def polyJac (R : Tensor) : PM :=
  Matrix.of fun l i => ∑ j, ∑ k, X j * X k * C (R i j k l)

private noncomputable def polyTangent : PM := polyNorm • 1 - Matrix.vecMulVec X X

private noncomputable def polyFilter (R : Tensor) : List ℝ → PM
  | [] => polyTangent
  | a :: L => (polyJac R - (C a * polyNorm) • 1) * polyFilter R L

lemma eval_q (r : ℝ) {v : Fin 16 → ℝ} (hv : v ⬝ᵥ v = 1) : eval (r • v) polyNorm = r * r := by
  have : eval (r • v) polyNorm = (r • v) ⬝ᵥ (r • v) := by simp [polyNorm, dotProduct]
  rw [this, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]

lemma Spec.dec {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) (hR1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin 16 → ℝ) (hu : u ⬝ᵥ u = 1) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) = ∑ t ∈ σ, t • E t u := by
  have hJu : ∀ u : Fin 16 → ℝ,
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
    intro u
    ext l
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    have e : ∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i =
        -∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i := by
      conv_lhs => simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hR1 j i k l]
      ring
    linarith
  obtain ⟨k1, k2, k3⟩ := h u hu
  have e4 : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * (1 - vecMulVec u u) =
      Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu]
    simp
  conv_lhs => rw [← e4, ← k3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => (k1 s hs).2.2.2

lemma ev_filter {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → V → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) (r : ℝ) {v : V} (hv : v ⬝ᵥ v = 1) : ∀ L : List ℝ,
    (polyFilter R L).map (eval (r • v)) = (r * r) ^ (L.length + 1) • ∑ s ∈ σ, (L.map fun a => s - a).prod • E s v
  | [] => by
    have hn : eval (r • v) polyNorm = r * r := eval_q r hv
    have h1 : ∑ s ∈ σ, (([] : List ℝ).map fun a => s - a).prod • E s v = 1 - vecMulVec v v := by
      rw [← (h v hv).2.2]; exact Finset.sum_congr rfl fun s _ => by simp
    rw [h1]
    ext l i
    by_cases e : l = i <;> simp [polyFilter, polyTangent, hn, Matrix.vecMulVec_apply, e, Matrix.one_apply] <;> ring
  | a :: L => by
    have hn : eval (r • v) polyNorm = r * r := eval_q r hv
    have e2 : (polyJac R - (C a * polyNorm) • 1).map (eval (r • v)) = (r * r) • ((Matrix.of fun l i => ∑ j, ∑ k, v j * v k * R i j k l) - a • 1) := by
      ext l i
      have : ∑ j, ∑ k, r * v j * (r * v k) * R i j k l = r * r * ∑ j, ∑ k, v j * v k * R i j k l := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hn, eval_C, mul_sub, ← this]
      congr 1
      · simp [polyJac]
      · by_cases e : l = i <;> simp [Matrix.one_apply, e] <;> ring
    rw [polyFilter, Matrix.map_mul, e2, ev_filter hR1 h r hv L, Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ' _ (L.length + 1)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Matrix.mul_smul, Matrix.sub_mul, ((h v hv).1 s hs).2.2.2, Matrix.smul_mul, Matrix.one_mul, ← sub_smul, smul_smul, List.map_cons, List.prod_cons, mul_comm]

lemma ev_single {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → V → Matrix (Fin 16) (Fin 16) ℝ}
    (hR1 : ∀ i j k l, R i j k l = -R j i k l) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (r : ℝ) (v : V), v ⬝ᵥ v = 1 →
    (polyFilter R (σ.erase t).toList).map (eval (r • v)) = ((r * r) ^ ((σ.erase t).card + 1) * κ) • E t v := by
  refine ⟨((σ.erase t).toList.map fun a => t - a).prod, List.prod_ne_zero ?_, fun r v hv => ?_⟩
  · rw [List.mem_map]
    rintro ⟨s, hs, he⟩
    exact (Finset.mem_erase.1 (Finset.mem_toList.1 hs)).1 (sub_eq_zero.1 he).symm
  · rw [ev_filter hR1 h r hv, Finset.length_toList, Finset.sum_eq_single_of_mem t ht fun s hs hst => ?_, smul_smul]
    rw [List.prod_eq_zero (List.mem_map.2 ⟨s, Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hst, hs⟩), sub_self s⟩), zero_smul]

/-- A factor with as many columns as the rank has orthonormal columns. -/
lemma gram {n : ℕ} {C : Matrix (Fin 16) (Fin n) ℝ} {Q : Matrix (Fin 16) (Fin 16) ℝ} (h : C * C.transpose = Q) (h2 : Q * Q = Q)
    (h3 : Q.trace = n) : C.transpose * C = 1 := by
  have t1 : (C.transpose * C).trace = n := by rw [Matrix.trace_mul_comm, h, h3]
  have t2 : ((C.transpose * C) * (C.transpose * C)).trace = n := by
    rw [← h3, ← h2, ← h, Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have s : (C.transpose * C - 1).transpose = C.transpose * C - 1 := by
    rw [transpose_sub, transpose_mul, transpose_transpose, transpose_one]
  have t3 : ((C.transpose * C - 1).transpose * (C.transpose * C - 1)).trace = 0 := by
    rw [s, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, trace_sub, trace_sub, trace_sub, t1, t2, trace_one, Fintype.card_fin]
    ring
  have t4 : C.transpose * C - 1 = 0 := by
    ext i j
    have h4 : ∑ j, ∑ i, (C.transpose * C - 1 : Matrix (Fin n) (Fin n) ℝ) i j * (C.transpose * C - 1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 := t3
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _).1 h4 j (Finset.mem_univ j)
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h5 i (Finset.mem_univ i))
  exact sub_eq_zero.1 t4

lemma unit_scale (x : Fin 16 → ℝ) : ∃ (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 ∧ x = r • v := by
  by_cases hx : x = 0
  · exact ⟨0, Pi.single 0 1, by simp, by rw [hx, zero_smul]⟩
  · obtain ⟨r, hr, u, hu, h⟩ := T2.sph hx
    exact ⟨r, u, hu, by rw [h]; rfl⟩

/-- The eigenprojection is a homogeneous polynomial matrix of even degree on the unit sphere. -/
lemma poly_proj (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) (t : ℝ) (hR1 : ∀ i j k l, R i j k l = -R j i k l)
    (h : Spec R σ m E) (ht : t ∈ σ) : ∃ (d : ℕ) (w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)), d ≠ 0 ∧ (∀ l i, (w l i).IsHomogeneous (2 * d)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → E t u = Matrix.of fun l i => eval u (w l i) := by
  obtain ⟨κ, k0, hκ⟩ := ev_single hR1 h ht
  have e : ∀ l i (r : ℝ) (v : Fin 16 → ℝ), v ⬝ᵥ v = 1 → eval (r • v) (C κ⁻¹ * polyFilter R (σ.erase t).toList l i) = (r * r) ^ ((σ.erase t).card + 1) * E t v l i := by
    intro l i r v hv
    have := congrFun (congrFun (hκ r v hv) l) i
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [map_mul, eval_C, this]; field_simp
  refine ⟨(σ.erase t).card + 1, Matrix.of fun l i => C κ⁻¹ * polyFilter R (σ.erase t).toList l i, Nat.succ_ne_zero _, fun l i => ?_, fun u hu => ?_⟩
  · refine T2.homog_of_eval fun r x => ?_
    obtain ⟨ρ, v, hv, rfl⟩ := unit_scale x
    have h1 : (fun i => r * (ρ • v) i) = (r * ρ) • v := by funext i; simp [mul_assoc]
    rw [h1, Matrix.of_apply, e l i _ v hv, e l i _ v hv, pow_mul]
    rw [show r * ρ * (r * ρ) = r ^ 2 * (ρ * ρ) by ring, mul_pow]; ring
  · ext l i
    have := e l i 1 u hu
    rw [one_smul, one_mul, one_pow, one_mul] at this
    rw [Matrix.of_apply, Matrix.of_apply, this]

lemma sq_hom {p g : MvPolynomial (Fin 16) ℝ} {D : ℕ} (h : p ^ 2 = g) (hg : g.IsHomogeneous (2 * D)) : p.IsHomogeneous D := by
  refine T2.homog_of_eval fun t x => ?_
  have h1 := T2.scal (map Complex.ofRealHom p) D x (fun t _ => by
    have e : ∀ y : Fin 16 → ℝ, Complex.normSq (eval (fun i => ((y i : ℝ) : ℂ)) (map Complex.ofRealHom p)) = eval y g := fun y => by
      rw [T2.ev_real, Complex.normSq_ofReal, ← h, map_pow, pow_two]
    have e1 := e fun i => t * x i
    rw [e1, e x, T2.eval_scale hg]) t
  have e2 := T2.ev_real p fun i => t * x i
  rw [e2, T2.ev_real] at h1
  exact_mod_cast h1

/-- A symmetric projection of trace one is a square of a vector. -/
lemma proj_one {W : Matrix (Fin 16) (Fin 16) ℝ} (h1 : W.transpose = W) (h2 : W * W = W) (h3 : W.trace = 1) :
    ∃ a : Fin 16 → ℝ, W = vecMulVec a a := by
  have hsq : ∀ k, W k k = ∑ i, W i k * W i k := fun k => by
    conv_lhs => rw [← h2, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← congrFun (congrFun h1 k) i, transpose_apply]
  obtain ⟨k, hk⟩ : ∃ k, W k k ≠ 0 := by
    by_contra hc
    push Not at hc
    have h4 : W.trace = 0 := Finset.sum_eq_zero fun i _ => hc i
    rw [h4] at h3
    exact zero_ne_one h3
  have hpos : 0 < W k k := lt_of_le_of_ne (by rw [hsq k]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _) hk.symm
  have rt : (√(W k k))⁻¹ * (√(W k k))⁻¹ = (W k k)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  obtain ⟨a, ha⟩ : ∃ a : Fin 16 → ℝ, a = fun i => (√(W k k))⁻¹ * W i k := ⟨_, rfl⟩
  have a1 : a ⬝ᵥ a = 1 := by
    have : a ⬝ᵥ a = (W k k)⁻¹ * ∑ i, W i k * W i k := by
      rw [ha, dotProduct, Finset.mul_sum, ← rt]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, ← hsq, inv_mul_cancel₀ hk]
  have a2 : W.mulVec a = a := by
    funext i
    have : W i k = ∑ j, W i j * W j k := by conv_lhs => rw [← h2, Matrix.mul_apply]
    rw [ha]
    show ∑ j, W i j * ((√(W k k))⁻¹ * W j k) = (√(W k k))⁻¹ * W i k
    rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have a3 : vecMulVec a a * W = vecMulVec a a := by rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, h1, a2]
  have a4 : W * vecMulVec a a = vecMulVec a a := by rw [Matrix.mul_vecMulVec, a2]
  refine ⟨a, sub_eq_zero.1 (T0.symm_zero (R := W - vecMulVec a a) ?_ ?_ ?_)⟩
  · rw [transpose_sub, h1, Matrix.transpose_vecMulVec]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, a3, a4, Matrix.vecMulVec_mul_vecMulVec, a1]; simp
  · rw [trace_sub, h3, trace_vecMulVec, a1, sub_self]

/-- A polynomial projection field of rank one is a square of a homogeneous polynomial vector. -/
lemma rank_one {d : ℕ} (hd : d ≠ 0) {w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)} (hw : ∀ l i, (w l i).IsHomogeneous (2 * d))
    (hW : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∃ a : Fin 16 → ℝ, a ⬝ᵥ a = 1 ∧ (Matrix.of fun l i => eval u (w l i)) = vecMulVec a a) :
    ∃ (D : ℕ) (p : Fin 16 → MvPolynomial (Fin 16) ℝ), (∀ i, (p i).IsHomogeneous D) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => eval u (w l i)) = vecMulVec (fun i => eval u (p i)) (fun i => eval u (p i)) := by
  have ent : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∃ a : Fin 16 → ℝ, a ⬝ᵥ a = 1 ∧ ∀ i j, eval u (w i j) = a i * a j := fun u hu => by
    obtain ⟨a, h1, h2⟩ := hW u hu
    exact ⟨a, h1, fun i j => congrFun (congrFun h2 i) j⟩
  have m1 : ∀ k i j, w k k * w i j = w k i * w k j := fun k i j => T2.hom_ext ((hw k k).mul (hw i j)) ((hw k i).mul (hw k j)) fun u hu => by
    obtain ⟨a, -, h⟩ := ent u hu
    rw [map_mul, map_mul, h, h, h, h]; ring
  have m2 : ∑ i, w i i = 1 * (∑ i, X i * X i) ^ d := by
    rw [one_mul]
    refine T2.hom_ext (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => hw i i) (T2.N_hom.pow d) fun u hu => ?_
    obtain ⟨a, h1, h⟩ := ent u hu
    rw [map_sum, map_pow, T2.N_eval, hu, one_pow, ← h1]
    exact Finset.sum_congr rfl fun i _ => h i i
  have e0 : ∑ i, (Pi.single 0 1 : Fin 16 → ℝ) i * (Pi.single 0 1 : Fin 16 → ℝ) i = 1 := by simp [Pi.single_apply]
  obtain ⟨k, hk⟩ : ∃ k, w k k ≠ 0 := by
    by_contra hc
    push Not at hc
    have := congrArg (eval (Pi.single 0 1 : Fin 16 → ℝ)) m2
    rw [Finset.sum_eq_zero fun i _ => hc i, map_zero, map_mul, map_one, map_pow, T2.N_eval, e0] at this
    norm_num at this
  obtain ⟨s, c, hc, hs⟩ := T2.sq_class Finset.univ (w k k) _ T2.irrR hk (fun i => w i i) (fun i => w k i) (fun i => by rw [m1, pow_two]) d hd 1 isUnit_one m2
  obtain ⟨c0, h00, rfl⟩ : ∃ c0 : ℝ, c0 ≠ 0 ∧ c = C c0 := by
    obtain ⟨b, hb⟩ := hc.exists_right_inv
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain (left_ne_zero_of_mul (hb ▸ one_ne_zero)) (right_ne_zero_of_mul (hb ▸ one_ne_zero))
    rw [hb, totalDegree_one] at h1
    have h2 := totalDegree_eq_zero_iff_eq_C.1 (show c.totalDegree = 0 by omega)
    refine ⟨_, fun h => ?_, h2⟩
    rw [h, map_zero] at h2
    exact hc.ne_zero h2
  obtain ⟨δ, hs⟩ : ∃ δ : ℕ, w k k = (C c0 * (∑ i, X i * X i) ^ δ) * s ^ 2 := by
    rcases hs with h | h
    · exact ⟨0, by rw [h, pow_zero, mul_one]⟩
    · exact ⟨1, by rw [h, pow_one]⟩
  have s0 : s ≠ 0 := by rintro rfl; exact hk (by rw [hs]; ring)
  have hp : ∀ i, ∃ p, w k i = s * p := fun i => by
    have : s ^ 2 ∣ (w k i) ^ 2 := ⟨(C c0 * (∑ i, X i * X i) ^ δ) * w i i, by rw [pow_two (w k i), ← m1, hs]; ring⟩
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 this
  choose p hp using hp
  have m3 : ∀ i j, (C c0 * (∑ i, X i * X i) ^ δ) * w i j = p i * p j := fun i j => by
    refine mul_left_cancel₀ (pow_ne_zero 2 s0) ?_
    have := m1 k i j
    rw [hs, hp i, hp j] at this
    linear_combination this
  have ev : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ i j, c0 * eval u (w i j) = eval u (p i) * eval u (p j) := fun u hu i j => by
    have := congrArg (eval u) (m3 i j)
    rwa [map_mul, map_mul, map_mul, map_pow, eval_C, T2.N_eval, hu, one_pow, mul_one] at this
  have cpos : 0 < c0 := by
    refine lt_of_le_of_ne ?_ h00.symm
    obtain ⟨a, h1, h⟩ := ent _ e0
    have : c0 = ∑ i, eval (Pi.single 0 1 : Fin 16 → ℝ) (p i) * eval (Pi.single 0 1 : Fin 16 → ℝ) (p i) := by
      have h5 : c0 = c0 * (a ⬝ᵥ a) := by rw [h1, mul_one]
      rw [h5, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← ev _ e0, h]
    rw [this]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨d + δ, fun i => C (√c0)⁻¹ * p i, fun i => (sq_hom (g := p i * p i) (pow_two _) ?_).C_mul _, fun u hu => ?_⟩
  · rw [← m3 i i, mul_assoc, show 2 * (d + δ) = 2 * δ + 2 * d by ring]
    exact ((T2.N_hom.pow δ).mul (hw i i)).C_mul _
  · ext i j
    rw [vecMulVec_apply, Matrix.of_apply, map_mul, map_mul, eval_C]
    have k : (√c0)⁻¹ * (√c0)⁻¹ * c0 = 1 := by rw [← mul_inv, Real.mul_self_sqrt cpos.le, inv_mul_cancel₀ h00]
    linear_combination (-eval u (w i j)) * k + ((√c0)⁻¹ * (√c0)⁻¹) * ev u hu i j

/-- Duality excludes an even vector field. -/
lemma odd_deg {Q : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ} (hD : T0.Dual Q) {D : ℕ} {p : Fin 16 → MvPolynomial (Fin 16) ℝ}
    (hp : ∀ i, (p i).IsHomogeneous D) (hQ : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Q u = vecMulVec (fun i => eval u (p i)) (fun i => eval u (p i)))
    (h1 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (fun i => eval u (p i)) ⬝ᵥ (fun i => eval u (p i)) = 1) : Odd D := by
  by_contra hodd
  have hev : Even D := Nat.not_odd_iff_even.1 hodd
  obtain ⟨u, hu⟩ : ∃ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 := ⟨Pi.single 0 1, by simp [Pi.single_apply]⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 16 → ℝ, v = fun i => eval u (p i) := ⟨_, rfl⟩
  have hvv : v ⬝ᵥ v = 1 := by rw [hv]; exact h1 u hu
  have hc := hD u hu v hvv (by rw [hQ u hu, ← hv, Matrix.vecMulVec_mulVec, hvv]; simp)
  let f : ℝ → ℝ := fun x => (fun i => eval (Real.cos x • u + Real.sin x • v) (p i)) ⬝ᵥ (-Real.sin x • u + Real.cos x • v)
  have hf : Continuous f := by
    have a1 : Continuous fun x : ℝ => Real.cos x • u + Real.sin x • v := by fun_prop
    have a2 : Continuous fun x : ℝ => -Real.sin x • u + Real.cos x • v := by fun_prop
    exact continuous_finset_sum _ fun i _ => ((MvPolynomial.continuous_eval (p i)).comp a1).mul ((continuous_apply i).comp a2)
  have hf2 : ∀ x, f x * f x = 1 := fun x => by
    obtain ⟨b1, b2, b3⟩ := hc x
    rw [hQ _ b1, Matrix.vecMulVec_mulVec] at b3
    have b4 := congrArg (fun z => z ⬝ᵥ (-Real.sin x • u + Real.cos x • v)) b3
    have b5 : (-Real.sin x • u + Real.cos x • v) ⬝ᵥ (-Real.sin x • u + Real.cos x • v) = 1 := b2
    simp only [b5, smul_dotProduct, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at b4
    exact b4
  have f0 : f 0 = 1 := by
    show (fun i => eval (Real.cos 0 • u + Real.sin 0 • v) (p i)) ⬝ᵥ (-Real.sin 0 • u + Real.cos 0 • v) = 1
    rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero, zero_smul, zero_add, one_smul, ← hv, hvv]
  have f1 : f Real.pi = -1 := by
    show (fun i => eval (Real.cos Real.pi • u + Real.sin Real.pi • v) (p i)) ⬝ᵥ (-Real.sin Real.pi • u + Real.cos Real.pi • v) = -1
    rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_zero, zero_smul, zero_add]
    have : (fun i => eval ((-1 : ℝ) • u) (p i)) = v := by
      funext i
      have := T2.eval_scale (hp i) (-1) u
      rw [hev.neg_one_pow, one_mul] at this
      rw [hv]; exact this
    rw [this, dotProduct_smul, hvv]; simp
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨Real.pi, by rw [f1]; norm_num⟩ ⟨0, by rw [f0]; norm_num⟩ (c := (0 : ℝ))
  have := hf2 x
  rw [hx] at this
  norm_num at this

theorem final1 (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) (t : ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : Spec R σ m E) (ht : t ∈ σ) (hm : m t = 1) :
    ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ)),
      ∀ (r : ℝ) (v : Fin 16 → ℝ), ∑ i, v i * v i = 1 →
        (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose =
          ((r * r) ^ (2 * d + 1)) • E t v ∧
        (C.map (MvPolynomial.eval (r • v))).transpose * (C.map (MvPolynomial.eval (r • v))) =
          ((r * r) ^ (2 * d + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  classical
  obtain ⟨d, w, hd, hw, hE⟩ := poly_proj R σ m E t hR.1 h ht
  have hcont : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1 := by
    have : (fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1) =
        fun u => Matrix.of fun l i => eval u.1 (w l i) := funext fun u => hE u.1 u.2
    rw [this]
    exact continuous_matrix fun l i => (MvPolynomial.continuous_eval (w l i)).comp continuous_subtype_val
  have hD' := dual hR.1 hR.2.1 hR.2.2 h ht hcont fun u hu => E_self h ht hu
  have h1 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∃ a : Fin 16 → ℝ, a ⬝ᵥ a = 1 ∧ (Matrix.of fun l i => eval u (w l i)) = vecMulVec a a := fun u hu => by
    obtain ⟨k1, k2, k3, -⟩ := (h u hu).1 t ht
    obtain ⟨a, ha⟩ := proj_one k1 k2 (by rw [k3, hm]; norm_num)
    exact ⟨a, by rw [← trace_vecMulVec, ← ha, k3, hm]; norm_num, by rw [← hE u hu, ha]⟩
  obtain ⟨s, p, hp, hpw⟩ := rank_one hd hw h1
  have hEp : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → E t u = vecMulVec (fun i => eval u (p i)) (fun i => eval u (p i)) := fun u hu => by rw [hE u hu, hpw u hu]
  obtain ⟨e, rfl⟩ := odd_deg hD' hp hEp fun u hu => by
    rw [← trace_vecMulVec, ← hEp u hu, ((h u hu).1 t ht).2.2.1, hm]; norm_num
  let D : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ) := Matrix.of fun a _ => p a
  have hs : ∀ (r : ℝ) (v : Fin 16 → ℝ), D.map (eval (r • v)) = r ^ (2 * e + 1) • D.map (eval v) := by
    intro r v
    ext a j
    exact T2.eval_scale (hp a) r v
  have hD1 : ∀ v : Fin 16 → ℝ, ∑ i, v i * v i = 1 → D.map (eval v) * (D.map (eval v)).transpose = E t v := by
    intro v hv
    rw [hEp v hv]
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_one]; rfl
  have rr : ∀ r : ℝ, r ^ (2 * e + 1) * r ^ (2 * e + 1) = (r * r) ^ (2 * e + 1) := fun r => (mul_pow r r _).symm
  refine ⟨e, D, fun r v hv => ⟨?_, ?_⟩⟩
  · rw [hs, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hD1 v hv, rr]
  · obtain ⟨-, k2, k3, -⟩ := (h v hv).1 t ht
    rw [hs, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, gram (hD1 v hv) k2 (by rw [k3, hm]), rr]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T3

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
open Matrix Topology Filter

/-- Limits of values stay in the range of the limit matrix when the rank does not jump up. -/
lemma lim_range {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (y : ℝ → Fin n → ℝ)
    (hA : Continuous A) (hy : Continuous y)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).rank ≤ (A 0).rank)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ x, (A t).mulVec x = y t) : ∃ x, (A 0).mulVec x = y 0 := by
  by_contra hno
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin ((A 0).rank + 1) → (Fin n → ℝ) :=
    fun t => Fin.cons (y t) (fun i => (A t).mulVec (c i))
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [f] using hy
    · simpa [f] using hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : (fun i => (A 0).mulVec (c i)) = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · rw [hb]
      exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    · intro hm
      have : Submodule.span ℝ (Set.range fun i => (A 0).mulVec (c i)) ≤
          LinearMap.range (A 0).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨c i, rfl⟩
      obtain ⟨x, hx⟩ := this hm
      exact hno ⟨x, hx⟩
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (f t) :=
    (hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, x, h3⟩ := (hev.and (hr.and hx)).exists
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨x, h3⟩
    · exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h1, Fintype.card_fin] at h5
  have : (A t).rank = Module.finrank ℝ (LinearMap.range (A t).mulVecLin) := rfl
  omega

/-- The rank is lower semicontinuous. -/
lemma rank_lower {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℝ) (hA : Continuous A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A 0).rank ≤ (A t).rank := by
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin (A 0).rank → (Fin n → ℝ) := fun t i => (A t).mulVec (c i)
  have hf : Continuous f := continuous_pi fun i => hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℝ (f 0) := by
    have hb : f 0 = fun i => ((b i : _) : Fin n → ℝ) := by
      funext i
      exact hc i
    rw [hb]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  filter_upwards [hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)]
    with t h1
  have h4 : Submodule.span ℝ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  have h1' : LinearIndependent ℝ (f t) := h1
  rw [finrank_span_eq_card h1', Fintype.card_fin] at h5
  exact h5

/-- For a symmetric matrix the range is orthogonal to the kernel. -/
lemma sym_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (x y : Fin n → ℝ) :
    A.mulVec x ⬝ᵥ y = x ⬝ᵥ A.mulVec y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

section Pencil
variable {n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ)

lemma pencil_expand (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) (t : ℝ) :
    T (X + t • Y) (X + t • Y) = T X X + (2 * t) • T X Y + (t * t) • T Y Y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs Y X]
  module

lemma pencil_cont (hs : ∀ u v, T u v = T v u) (X Y : Fin n → ℝ) :
    Continuous fun t : ℝ => T (X + t • Y) (X + t • Y) := by
  simp only [pencil_expand T hs]
  fun_prop

lemma line_ne {X Y : Fin n → ℝ} (hX : X ≠ 0) : ∀ᶠ t in 𝓝 (0 : ℝ), X + t • Y ≠ 0 := by
  have : Continuous fun t : ℝ => X + t • Y := by fun_prop
  exact this.continuousAt.eventually_ne (by simpa using hX)

/-- First order: the derivative maps the kernel to the range. -/
lemma first_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ) :
    ∃ x, (T X X).mulVec x = (T X Y).mulVec w := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (2 : ℝ) • (T X Y).mulVec w + t • (T Y Y).mulVec w) (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨t⁻¹ • w, ?_⟩
      rw [pencil_expand T hs, add_mulVec, add_mulVec, mulVec_smul, hw, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_smul, smul_zero, zero_add, smul_smul, smul_smul]
      congr 2 <;> field_simp)
  refine ⟨(1 / 2 : ℝ) • x, ?_⟩
  simp only [zero_smul, add_zero] at hx
  rw [mulVec_smul, hx, smul_smul]
  norm_num

/-- Second order: the Schur complement of a pencil of constant rank vanishes on the kernel. -/
lemma second_order (hs : ∀ u v, T u v = T v u) (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    {X : Fin n → ℝ} (hX : X ≠ 0) {w z : Fin p → ℝ} (hw : (T X X).mulVec w = 0) (Y : Fin n → ℝ)
    (hz : (T X X).mulVec z = (2 : ℝ) • (T X Y).mulVec w) :
    ∃ x, (T X X).mulVec x = (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z := by
  obtain ⟨x, hx⟩ := lim_range (fun t => T (X + t • Y) (X + t • Y))
    (fun t => (T Y Y).mulVec w - (2 : ℝ) • (T X Y).mulVec z - t • (T Y Y).mulVec z)
    (pencil_cont T hs X Y)
    (by fun_prop) (by
      filter_upwards [(line_ne (Y := Y) hX).filter_mono nhdsWithin_le_nhds] with t ht
      rw [hr _ ht, zero_smul, add_zero, hr _ hX]) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨(t⁻¹ * t⁻¹) • (w - t • z), ?_⟩
      rw [pencil_expand T hs, mulVec_smul, add_mulVec, add_mulVec]
      simp only [mulVec_sub, mulVec_smul, smul_mulVec, hw, hz]
      match_scalars <;> field_simp <;> ring)
  exact ⟨x, by simpa using hx⟩

/-- A positive semidefinite pencil of constant rank with large source has a constant kernel. -/
lemma const_kernel (hs : ∀ u v, T u v = T v u) (ht : ∀ u, (T u u).transpose = T u u)
    (r : ℕ) (hr : ∀ u, u ≠ 0 → (T u u).rank = r)
    (hpos : ∀ u w, 0 ≤ (T u u).mulVec w ⬝ᵥ w) (hn : (p - r + 1) * r < n)
    {X X' : Fin n → ℝ} (hX : X ≠ 0) (hX' : X' ≠ 0) {w : Fin p → ℝ}
    (hw : (T X' X').mulVec w = 0) : (T X X).mulVec w = 0 := by
  -- the zero set of the form at a kernel vector
  have key : ∀ {Z : Fin n → ℝ} (_ : Z ≠ 0) {v : Fin p → ℝ} (_ : (T Z Z).mulVec v = 0)
      (Y : Fin n → ℝ), (T Z Y).mulVec v = 0 → (T Y Y).mulVec v = 0 := by
    intro Z hZ v hv Y hY
    obtain ⟨x, hx⟩ := second_order T hs r hr hZ hv Y (z := 0) (by simp [hY])
    have h0 : (T Y Y).mulVec v ⬝ᵥ v = 0 := by
      have : (T Y Y).mulVec v = (T Z Z).mulVec x := by simp [hx]
      rw [this, sym_dot (ht Z), hv, dotProduct_zero]
    have hP : (T Y Y).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ht]
      · have := hpos Y x
        rw [dotProduct_comm] at this
        simpa using this
    exact (hP.dotProduct_mulVec_zero_iff v).1 (by
      rw [dotProduct_comm] at h0
      simpa using h0)
  have hker : ∀ Z, Z ≠ 0 → Module.finrank ℝ (LinearMap.ker (T Z Z).mulVecLin) = p - r := by
    intro Z hZ
    have h1 := LinearMap.finrank_range_add_finrank_ker (T Z Z).mulVecLin
    have h2 : Module.finrank ℝ (LinearMap.range (T Z Z).mulVecLin) = r := hr Z hZ
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker (T X X).mulVecLin) (hker X hX)
  have hb : ∀ i, (T X X).mulVec (b i : Fin p → ℝ) = 0 := fun i => LinearMap.mem_ker.1 (b i).2
  let g : ∀ (Z : Fin n → ℝ) (v : Fin p → ℝ), (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ) := fun Z v =>
    { toFun := fun Y => (T Z Y).mulVec v
      map_add' := fun a c => by simp [add_mulVec]
      map_smul' := fun a c => by simp [smul_mulVec] }
  have hg : ∀ Z, Z ≠ 0 → ∀ v, (T Z Z).mulVec v = 0 → ∀ Y,
      g Z v Y ∈ LinearMap.range (T Z Z).mulVecLin := by
    intro Z hZ v hv Y
    obtain ⟨x, hx⟩ := first_order T hs r hr hZ hv Y
    exact ⟨x, hx⟩
  let G : (Fin n → ℝ) →ₗ[ℝ] (Fin (p - r) → LinearMap.range (T X X).mulVecLin) ×
      LinearMap.range (T X' X').mulVecLin :=
    (LinearMap.pi fun i => (g X (b i)).codRestrict _ (hg X hX _ (hb i))).prod
      ((g X' w).codRestrict _ (hg X' hX' _ hw))
  have hlt : Module.finrank ℝ ((Fin (p - r) → LinearMap.range (T X X).mulVecLin) ×
      LinearMap.range (T X' X').mulVecLin) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range (T X X).mulVecLin) = r := hr X hX
    have h2 : Module.finrank ℝ (LinearMap.range (T X' X').mulVecLin) = r := hr X' hX'
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have hGY : G Y = 0 := hY
  have h1 : ∀ i, (T Y Y).mulVec (b i : Fin p → ℝ) = 0 := by
    intro i
    refine key hX (hb i) Y ?_
    have := congrFun (congrArg Prod.fst hGY) i
    exact congrArg Subtype.val this
  have h2 : (T Y Y).mulVec w = 0 := by
    refine key hX' hw Y ?_
    have := congrArg Prod.snd hGY
    exact congrArg Subtype.val this
  have hle : LinearMap.ker (T X X).mulVecLin ≤ LinearMap.ker (T Y Y).mulVecLin := by
    intro v hv
    have := b.sum_repr ⟨v, hv⟩
    have h3 : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : Fin p → ℝ) := by
      have h4 := congrArg Subtype.val this
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h4.symm
    rw [LinearMap.mem_ker, h3]
    simp [mulVec_smul, h1, map_sum]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hker X hX, hker Y hY0])
  have : w ∈ LinearMap.ker (T Y Y).mulVecLin := h2
  rw [← heq] at this
  exact this

end Pencil
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
open Matrix Topology Filter

/-- Rank-one deflation: subtracting a multiple of the projection on a unit eigenvector changes the
characteristic polynomial in a way that depends only on the polynomial and the eigenvalue. -/
lemma deflate_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∑ i, w i * w i = 1)
    (μ c : ℝ) (hA : A.mulVec w = μ • w) (x : ℝ) (hx : x ≠ μ) :
    (A - c • Matrix.vecMulVec w w).charpoly.eval x * (x - μ) =
      A.charpoly.eval x * (x - μ + c) := by
  have hx' : x - μ ≠ 0 := sub_ne_zero.2 hx
  have hww : w ⬝ᵥ w = 1 := hw
  have key : Matrix.scalar (Fin n) x - (A - c • Matrix.vecMulVec w w) =
      (Matrix.scalar (Fin n) x - A) *
        (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w) := by
    have h1 : (Matrix.scalar (Fin n) x - A) * Matrix.vecMulVec ((c / (x - μ)) • w) w =
        c • Matrix.vecMulVec w w := by
      rw [Matrix.mul_vecMulVec, Matrix.mulVec_smul, Matrix.sub_mulVec, hA]
      have : (Matrix.scalar (Fin n) x).mulVec w = x • w := by
        ext i
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [this, ← sub_smul, smul_smul, div_mul_cancel₀ _ hx', Matrix.smul_vecMulVec]
    rw [Matrix.mul_add, h1, Matrix.mul_one]
    abel
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, key, Matrix.det_mul]
  have hd : (1 + Matrix.vecMulVec ((c / (x - μ)) • w) w).det = 1 + c / (x - μ) := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    rw [dotProduct_smul, hww]
    simp
  rw [hd]
  field_simp

/-- Two real polynomials that agree away from one point are equal. -/
lemma poly_eq_of_ne {p q : Polynomial ℝ} (μ : ℝ) (h : ∀ x, x ≠ μ → p.eval x = q.eval x) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    ((Set.finite_singleton μ).infinite_compl.mono fun x hx => h x hx)

/-- A matrix of full column rank is injective. -/
lemma inj_of_rank {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : p ≤ A.rank) {v : Fin p → ℝ}
    (hv : A.mulVec v = 0) : v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have : v ∈ LinearMap.ker A.mulVecLin := hv
  rwa [h3, Submodule.mem_bot] at this

lemma left_inv {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ} (h : ∀ v, A.mulVec v = 0 → v = 0) :
    ∃ E : Matrix (Fin p) (Fin n) ℝ, E * A = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot'.2 h)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
  rw [← this]
  congr 1
  exact (LinearMap.toMatrix'_toLin' A).symm

lemma det_of_rank {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (h : p ≤ A.rank) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (inj_of_rank h hv0)

lemma nullity_le {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker (1 - B * A).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (1 - A * B).mulVecLin) := by
  have hm : ∀ v, v ∈ LinearMap.ker (1 - B * A).mulVecLin → v = B.mulVec (A.mulVec v) := by
    intro v hv
    have : (1 - B * A).mulVec v = 0 := hv
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_zero.1 this
  let f : LinearMap.ker (1 - B * A).mulVecLin →ₗ[ℝ] LinearMap.ker (1 - A * B).mulVecLin :=
    (A.mulVecLin.comp (Submodule.subtype _)).codRestrict _ (by
      intro v
      have h := hm v.1 v.2
      show (1 - A * B).mulVec (A.mulVec v.1) = 0
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← h, sub_self])
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  intro v w hvw
  have h : A.mulVec v.1 = A.mulVec w.1 := congrArg Subtype.val hvw
  apply Subtype.ext
  rw [hm v.1 v.2, hm w.1 w.2, h]

lemma rank_swap {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    (1 - B * A).rank + n = (1 - A * B).rank + p := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - B * A).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (1 - A * B).mulVecLin
  have h3 : Module.finrank ℝ (LinearMap.range (1 - B * A).mulVecLin) = (1 - B * A).rank := rfl
  have h4 : Module.finrank ℝ (LinearMap.range (1 - A * B).mulVecLin) = (1 - A * B).rank := rfl
  rw [h3, Module.finrank_fin_fun] at h1
  rw [h4, Module.finrank_fin_fun] at h2
  have := nullity_le A B
  have := nullity_le B A
  omega

lemma herm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.transpose = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h]

lemma rank_smul' {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).rank = A.rank := by
  have h1 : ∀ (B : Matrix (Fin n) (Fin p) ℝ) (d : ℝ), (d • B).rank ≤ B.rank := by
    intro B d
    have : d • B = (d • (1 : Matrix (Fin n) (Fin n) ℝ)) * B := by simp
    rw [this]
    exact Matrix.rank_mul_le_right _ _
  refine le_antisymm (h1 _ _) ?_
  have := h1 (c • A) c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Symmetric matrices with the same characteristic polynomial have eigenspaces of equal size. -/
lemma rank_shift {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (h : A.charpoly = B.charpoly) (c : ℝ) :
    (1 - c • A).rank = (1 - c • B).rank := by
  by_cases hc : c = 0
  · simp [hc]
  have e : ∀ C : Matrix (Fin n) (Fin n) ℝ, (1 - c • C).rank = (C - c⁻¹ • 1).rank := by
    intro C
    have : 1 - c • C = (-c) • (C - c⁻¹ • 1) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hc]
      module
    rw [this, rank_smul' _ (neg_ne_zero.2 hc)]
  rw [e, e]
  have s : ∀ C : Matrix (Fin n) (Fin n) ℝ, C.transpose = C →
      (C - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    intro C hC
    apply herm
    rw [transpose_sub, transpose_smul, transpose_one, hC]
  have hp : (A - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly =
      (B - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly := by
    have k : ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : ℝ),
        (C - c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly.eval x =
          C.charpoly.eval (x + c⁻¹) := by
      intro C x
      rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.scalar_apply]
        ring
      · simp [Matrix.scalar_apply, hij]
    exact Polynomial.funext fun x => by rw [k, k, h]
  rw [(s A hA).rank_eq_card_non_zero_eigs, (s B hB).rank_eq_card_non_zero_eigs]
  simp only [((s A hA).eigenvalues_eq_eigenvalues_iff (s B hB)).2 hp]

/-- Orthonormal eigenvectors of a symmetric matrix. -/
lemma spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) :
    ∃ (x : Fin n → Fin n → ℝ) (e : Fin n → ℝ),
      (∀ i j, x i ⬝ᵥ x j = if i = j then 1 else 0) ∧ (∀ i, A.mulVec (x i) = e i • x i) ∧
      (∀ v : Fin n → ℝ, v = ∑ i, (x i ⬝ᵥ v) • x i) ∧
      A.rank = Fintype.card {i // e i ≠ 0} := by
  have h := herm hA
  refine ⟨fun i => (h.eigenvectorBasis i).ofLp, h.eigenvalues, ?_, ?_, ?_,
    h.rank_eq_card_non_zero_eigs⟩
  · intro i j
    have := orthonormal_iff_ite.1 h.eigenvectorBasis.orthonormal i j
    rw [← this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  · intro i
    exact h.mulVec_eigenvectorBasis i
  · intro v
    have := h.eigenvectorBasis.sum_repr (WithLp.toLp 2 v)
    have h2 := congrArg (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) this
    rw [map_sum] at h2
    simp only [map_smul] at h2
    refine Eq.trans h2.symm ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [h.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp

lemma eig_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    A.charpoly.eval c = 0 ↔ ∃ x, x ≠ 0 ∧ A.mulVec x = c • x := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have : ∀ v, (Matrix.scalar (Fin n) c).mulVec v = c • v := by
    intro v
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, this, sub_eq_zero, eq_comm]

/-- The form of a symmetric matrix dominates a multiple of the form of its square. -/
lemma dom {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A) (m : ℝ)
    (h : ∀ e, e ≠ 0 → (∃ x, x ≠ 0 ∧ A.mulVec x = e • x) → m ≤ e⁻¹) (y : Fin n → ℝ) :
    m * (A.mulVec y ⬝ᵥ A.mulVec y) ≤ A.mulVec y ⬝ᵥ y := by
  obtain ⟨x, e, h1, h2, h3, -⟩ := spec hA
  have hx : ∀ i, x i ≠ 0 := by
    intro i h0
    have := h1 i i
    simp [h0] at this
  have par : ∀ a b : Fin n → ℝ, a ⬝ᵥ b = ∑ i, (x i ⬝ᵥ a) * (x i ⬝ᵥ b) := by
    intro a b
    conv_lhs => rw [h3 a]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have hc : ∀ i, x i ⬝ᵥ A.mulVec y = e i * (x i ⬝ᵥ y) := by
    intro i
    rw [← sym_dot hA, h2, smul_dotProduct, smul_eq_mul]
  rw [par (A.mulVec y) (A.mulVec y), par (A.mulVec y) y, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc]
  by_cases h0 : e i = 0
  · simp [h0]
  · have h4 := h (e i) h0 ⟨x i, hx i, h2 i⟩
    have h5 : 0 ≤ (e i * (x i ⬝ᵥ y)) ^ 2 := sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (e i)⁻¹ * (e i * (x i ⬝ᵥ y)) ^ 2 = e i * (x i ⬝ᵥ y) * (x i ⬝ᵥ y) := by
      field_simp
    nlinarith

lemma skew_of {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (h : ∀ u, J.mulVec u ⬝ᵥ u = 0) :
    J.transpose = -J := by
  have hq : ∀ u v, J.mulVec u ⬝ᵥ v + J.mulVec v ⬝ᵥ u = 0 := by
    intro u v
    have := h (u + v)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h u, h v] at this
    linarith
  ext i j
  have := hq (Pi.single i 1) (Pi.single j 1)
  simp at this
  simp only [transpose_apply, Matrix.neg_apply]
  linarith

lemma normalize {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) :
    ∃ (r : ℝ) (v : Fin n → ℝ), r ≠ 0 ∧ v ⬝ᵥ v = 1 ∧ u = r • v := by
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)
  have hs : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨Real.sqrt (u ⬝ᵥ u), (Real.sqrt (u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- The matrix with columns M_s u. -/
private def mm {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i s => (M s).mulVec u i

lemma mm_eq {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin p) (Fin p) ℝ)
    (u : Fin n → ℝ) : (∑ s, ∑ t, L s t • vecMulVec ((M s).mulVec u) ((M t).mulVec u)) =
      mm M u * L * (mm M u).transpose := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_apply, mm, of_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

lemma mm_smul {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (u : Fin n → ℝ) :
    mm M (r • u) = r • mm M u := by
  ext i s
  simp [mm, mulVec_smul]

lemma mm_add {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    mm M (u + v) = mm M u + mm M v := by
  ext i s
  simp [mm, mulVec_add]

lemma mm_mulVec {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (w : Fin p → ℝ) : (mm M u).mulVec w = (∑ s, w s • M s).mulVec u := by
  ext i
  rw [sum_mulVec]
  simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mm,
    of_apply]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
open Matrix Topology Filter

/-- Two symmetric matrices with the same quadratic form are equal. -/
lemma eq_of_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (h : ∀ y, A.mulVec y ⬝ᵥ y = B.mulVec y ⬝ᵥ y) : A = B := by
  have h1 : (A - B).transpose = -(A - B) := skew_of fun y => by
    rw [sub_mulVec, sub_dotProduct, h, sub_self]
  rw [transpose_sub, hA, hB] at h1
  have h2 : (2 : ℝ) • (A - B) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    simp
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Three matrices of small rank have a common kernel vector. -/
lemma common {n ν : ℕ} (hn : 3 * ν < n) {A B C : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν)
    (hB : B.rank = ν) (hC : C.rank = ν) :
    ∃ w, w ≠ 0 ∧ A.mulVec w = 0 ∧ B.mulVec w = 0 ∧ C.mulVec w = 0 := by
  let G := (A.mulVecLin.rangeRestrict).prod
    ((B.mulVecLin.rangeRestrict).prod C.mulVecLin.rangeRestrict)
  have hlt : Module.finrank ℝ (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin ×
      LinearMap.range C.mulVecLin) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = ν := hA
    have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = ν := hB
    have h3 : Module.finrank ℝ (LinearMap.range C.mulVecLin) = ν := hC
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have h : G w = 0 := hw
  exact ⟨w, hw0, congrArg Subtype.val (congrArg Prod.fst h),
    congrArg Subtype.val (congrArg (fun z => z.2.1) h),
    congrArg Subtype.val (congrArg (fun z => z.2.2) h)⟩

section Curv
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)
include hs ht hp hr

/-- Duality for the kernel. -/
lemma dual {X v : Fin n → ℝ} (hX : X ≠ 0) (hv : (T X X).mulVec v = 0) :
    (T v v).mulVec X = 0 := by
  obtain ⟨x, hx⟩ := first_order T hs ν hr hX hv ((T v v).mulVec X)
  refine dotProduct_self_eq_zero.1 ?_
  rw [← hp X ((T v v).mulVec X) v v, ← hx, sym_dot (ht X X), hv, dotProduct_zero]

/-- On the kernel of the Jacobi operator at w there is a linear factorization. -/
lemma local_factor {w : Fin n → ℝ} (hw : w ≠ 0) :
    ∃ (D : Matrix (Fin ν) (Fin ν) ℝ) (m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ)
      (x : Fin ν → Fin n → ℝ), D.transpose = D ∧ IsUnit D.det ∧
      (∀ u i s, m u i s = (T u (x s)).mulVec w i) ∧
      ∀ u u', (T w w).mulVec u = 0 → (T w w).mulVec u' = 0 →
        (2 : ℝ) • T u u' = m u * D * (m u').transpose + m u' * D * (m u).transpose := by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := spec (ht w w)
  rw [hr w hw] at h4
  let σ : Fin ν ≃ {i // e i ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h4])
  let m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ :=
    { toFun := fun u => Matrix.of fun i s => (T u (x (σ s))).mulVec w i
      map_add' := fun a b => by
        ext i s
        simp [add_mulVec]
      map_smul' := fun r a => by
        ext i s
        simp [smul_mulVec] }
  have hD : ∀ s, 4 / e (σ s) ≠ 0 := fun s => div_ne_zero (by norm_num) (σ s).2
  refine ⟨diagonal fun s => 4 / e (σ s), m, fun s => x (σ s), diagonal_transpose _, ?_,
    fun u i s => rfl, ?_⟩
  · rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun s _ => hD s
  intro u u' hu hu'
  have hcol : ∀ v y s, (m v).transpose.mulVec y s = x (σ s) ⬝ᵥ (T w y).mulVec v := by
    intro v y s
    rw [dotProduct_comm, hp w y v (x (σ s))]
    simp only [mulVec, dotProduct, transpose_apply]
    rfl
  have par : ∀ a b : Fin n → ℝ, a ⬝ᵥ b = ∑ i, (x i ⬝ᵥ a) * (x i ⬝ᵥ b) := by
    intro a b
    conv_lhs => rw [h3 a]
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  have key : ∀ y, (T u u').mulVec y ⬝ᵥ y =
      ∑ s, 4 / e (σ s) * ((m u).transpose.mulVec y s * (m u').transpose.mulVec y s) := by
    intro y
    obtain ⟨z, hz⟩ := first_order T hs ν hr hw hu y
    obtain ⟨z', hz'⟩ := first_order T hs ν hr hw hu' y
    obtain ⟨q, hq⟩ := second_order T hs ν hr hw hu y (z := (2 : ℝ) • z) (by rw [mulVec_smul, hz])
    have h5 : (T w w).mulVec q ⬝ᵥ u' = 0 := by rw [sym_dot (ht w w), hu', dotProduct_zero]
    rw [hq, sub_dotProduct, mulVec_smul, smul_smul, smul_dotProduct, sym_dot (ht w y), smul_eq_mul,
      hp y y u u', par z] at h5
    have h6 : ∀ v z, (T w w).mulVec z = (T w y).mulVec v → ∀ i,
        x i ⬝ᵥ (T w y).mulVec v = e i * (x i ⬝ᵥ z) := by
      intro v z hz i
      rw [← hz, ← sym_dot (ht w w), h2, smul_dotProduct, smul_eq_mul]
    have h7 : ∑ i, (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u') =
        ∑ s, (x (σ s) ⬝ᵥ z) * (x (σ s) ⬝ᵥ (T w y).mulVec u') := by
      rw [Equiv.sum_comp σ (fun i : {i // e i ≠ 0} => (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u'))]
      rw [← Finset.sum_subtype (Finset.univ.filter fun i => e i ≠ 0) (by simp)
        (fun i => (x i ⬝ᵥ z) * (x i ⬝ᵥ (T w y).mulVec u')), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : e i = 0
      · rw [h6 u' z' hz' i, h0]
        simp
      · simp [h0]
    rw [h7] at h5
    have h8 : ∀ s, 4 / e (σ s) * ((m u).transpose.mulVec y s * (m u').transpose.mulVec y s) =
        2 * 2 * ((x (σ s) ⬝ᵥ z) * (x (σ s) ⬝ᵥ (T w y).mulVec u')) := by
      intro s
      have h0 : e (σ s) ≠ 0 := (σ s).2
      rw [hcol, hcol, h6 u z hz (σ s)]
      field_simp
      ring
    simp only [h8, ← Finset.mul_sum]
    linarith
  have hform : ∀ a b y, (m a * (diagonal fun s => 4 / e (σ s)) * (m b).transpose).mulVec y ⬝ᵥ y =
      ∑ s, 4 / e (σ s) * ((m a).transpose.mulVec y s * (m b).transpose.mulVec y s) := by
    intro a b y
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mulVec_diagonal]
    ring
  refine eq_of_quad ?_ ?_ fun y => ?_
  · rw [transpose_smul, ht]
  · simp only [transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
    rw [add_comm]
  · rw [smul_mulVec, smul_dotProduct, key, add_mulVec, add_dotProduct, hform, hform, smul_eq_mul,
      two_mul]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

end Curv
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
open Matrix Topology Filter

section Glue
variable {n ν : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
  (hs : ∀ u v, T u v = T v u) (ht : ∀ u v, (T u v).transpose = T u v)
  (hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v)
  (hr : ∀ u, u ≠ 0 → (T u u).rank = ν)

/-- A symmetric factorization of full rank: both factors are injective. -/
lemma fac_inj {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) {m : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (h : A = m * D * m.transpose) :
    ∃ E : Matrix (Fin ν) (Fin n) ℝ, E * m = 1 := by
  refine left_inv fun v hv => inj_of_rank ?_ hv
  refine hA.symm.le.trans ?_
  rw [h, Matrix.mul_assoc]
  exact Matrix.rank_mul_le_left _ _

lemma fac_ker {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) {m : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det) (h : A = m * D * m.transpose)
    {b : Fin n → ℝ} (hb : A.mulVec b = 0) : m.transpose.mulVec b = 0 := by
  obtain ⟨E, hE⟩ := fac_inj hA h
  have h1 : (D⁻¹ * (E * A)).mulVec b = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_zero, mulVec_zero]
  rwa [h, Matrix.mul_assoc m, ← Matrix.mul_assoc E, hE, Matrix.one_mul,
    Matrix.nonsing_inv_mul_cancel_left _ _ hD] at h1

/-- The second factor is unique once the first one is fixed. -/
lemma uniq {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν) (hB : B.rank = ν)
    (hAB : ∀ v : Fin n → ℝ, ∃ a b, v = a + b ∧ A.mulVec a = 0 ∧ B.mulVec b = 0)
    {C m1 m2 : Matrix (Fin n) (Fin ν) ℝ} {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det)
    (h0 : A = C * D * C.transpose) (h1 : B = m1 * D * m1.transpose)
    (h2 : B = m2 * D * m2.transpose)
    (h : C * D * m1.transpose + m1 * D * C.transpose =
      C * D * m2.transpose + m2 * D * C.transpose) : m1 = m2 := by
  have h3 : (m1 - m2) * D * C.transpose = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨a, b, rfl, ha, hb⟩ := hAB v
    have e1 := fac_ker hA hD h0 ha
    have e2 := fac_ker hB hD h1 hb
    have e3 := fac_ker hB hD h2 hb
    have e4 := congrArg (fun K => K.mulVec b) h
    simp only [add_mulVec, ← mulVec_mulVec, e2, e3, mulVec_zero, zero_add] at e4
    simp only [toLin'_apply, map_zero, LinearMap.zero_apply, mulVec_add, ← mulVec_mulVec, e1,
      mulVec_zero, zero_add, sub_mulVec, e4, sub_self]
  obtain ⟨E, hE⟩ := fac_inj hA h0
  have hE' : C.transpose * E.transpose = 1 := by rw [← transpose_mul, hE, transpose_one]
  have h4 : (m1 - m2) * D * C.transpose * E.transpose * D⁻¹ = 0 := by
    rw [h3, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_assoc _ C.transpose, hE', Matrix.mul_one,
    Matrix.mul_nonsing_inv_cancel_right _ _ hD] at h4
  exact sub_eq_zero.1 h4

include hs ht hp hr

/-- The local factorization with a prescribed value at X. -/
lemma local_norm {X : Fin n → ℝ} (hX : X ≠ 0) {C : Matrix (Fin n) (Fin ν) ℝ}
    {D : Matrix (Fin ν) (Fin ν) ℝ} (hD : IsUnit D.det)
    (h0 : T X X = C * D * C.transpose) {w : Fin n → ℝ} (hw : w ≠ 0)
    (hwX : (T w w).mulVec X = 0) :
    ∃ m : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin ν) ℝ, m X = C ∧
      ∀ u u', (T w w).mulVec u = 0 → (T w w).mulVec u' = 0 →
        (2 : ℝ) • T u u' = m u * D * (m u').transpose + m u' * D * (m u).transpose := by
  obtain ⟨D1, m, x, hD1, hD1', -, hm⟩ := local_factor T hs ht hp hr hw
  have h1 : T X X = m X * D1 * (m X).transpose := by
    have := hm X X hwX hwX
    rw [← two_smul ℝ] at this
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
  obtain ⟨E, hE⟩ := fac_inj (hr X hX) h0
  obtain ⟨E1, hE1⟩ := fac_inj (hr X hX) h1
  have hE' : C.transpose * E.transpose = 1 := by rw [← transpose_mul, hE, transpose_one]
  have hE1' : (m X).transpose * E1.transpose = 1 := by rw [← transpose_mul, hE1, transpose_one]
  obtain ⟨G, hG⟩ : ∃ G, G = D1 * (m X).transpose * E.transpose * D⁻¹ := ⟨_, rfl⟩
  have hC : m X * G = C := by
    have : m X * G = (m X * D1 * (m X).transpose) * E.transpose * D⁻¹ := by
      rw [hG]
      simp only [Matrix.mul_assoc]
    rw [this, ← h1, h0, Matrix.mul_assoc _ C.transpose, hE', Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_right _ _ hD]
  have hGD : G * D * G.transpose = D1 := by
    have h2 : m X * (G * D * G.transpose) * (m X).transpose = m X * D1 * (m X).transpose := by
      rw [← h1, h0, ← hC, transpose_mul]
      simp only [Matrix.mul_assoc]
    have h3 : ∀ K : Matrix (Fin ν) (Fin ν) ℝ,
        E1 * (m X * K * (m X).transpose) * E1.transpose = K := by
      intro K
      rw [Matrix.mul_assoc (m X), ← Matrix.mul_assoc E1, hE1, Matrix.one_mul, Matrix.mul_assoc K,
        hE1', Matrix.mul_one]
    rw [← h3 (G * D * G.transpose), h2, h3]
  refine ⟨{ toFun := fun u => m u * G
            map_add' := fun a b => by rw [map_add, Matrix.add_mul]
            map_smul' := fun r a => by rw [map_smul, Matrix.smul_mul, RingHom.id_apply] }, hC, ?_⟩
  intro u u' hu hu'
  have e : ∀ a b, m a * G * D * (m b * G).transpose = m a * D1 * (m b).transpose := by
    intro a b
    rw [← hGD, transpose_mul]
    simp only [Matrix.mul_assoc]
  show _ = m u * G * D * (m u' * G).transpose + m u' * G * D * (m u * G).transpose
  rw [e, e, hm u u' hu hu']

end Glue
end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K

lemma rank_proj {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (h1 : W.transpose = W) (h2 : W * W = W) :
    (W.rank : ℝ) = W.trace := by
  have h : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h1]
  have he : ∀ i, h.eigenvalues i = 0 ∨ h.eigenvalues i = 1 := by
    intro i
    have a1 := h.mulVec_eigenvectorBasis i
    have a2 : W.mulVec (W.mulVec (h.eigenvectorBasis i).ofLp) =
        W.mulVec (h.eigenvectorBasis i).ofLp := by rw [Matrix.mulVec_mulVec, h2]
    rw [a1, Matrix.mulVec_smul, a1, smul_smul] at a2
    have a3 : (h.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have := h.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext j; exact congrFun h0 j)
    have a4 := smul_left_injective ℝ a3 a2
    have a5 : h.eigenvalues i * (h.eigenvalues i - 1) = 0 := by linear_combination a4
    rcases mul_eq_zero.1 a5 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (sub_eq_zero.1 h5)
  rw [h.rank_eq_card_non_zero_eigs, h.trace_eq_sum_eigenvalues, Fintype.card_subtype,
    Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases he i with h5 | h5 <;> simp [h5]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.Alg
open Matrix

lemma adj {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ) (y : Fin n → ℝ) :
    M.mulVec x ⬝ᵥ y = x ⬝ᵥ M.transpose.mulVec y := by
  rw [dotProduct_mulVec, vecMul_transpose]

lemma skd {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S) (u z : Fin p → ℝ) :
    u ⬝ᵥ S.mulVec z = -(z ⬝ᵥ S.mulVec u) := by
  rw [dotProduct_comm, adj, hS, neg_mulVec, dotProduct_neg]

lemma skd0 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S) (u : Fin p → ℝ) :
    u ⬝ᵥ S.mulVec u = 0 := by
  have := skd hS u u
  linarith

/-- Two skew matrices that vanish on a common subspace of codimension two are proportional. -/
lemma prop_of_codim_two {p : ℕ} {S ω : Matrix (Fin p) (Fin p) ℝ} (hS : S.transpose = -S)
    (hω : ω.transpose = -ω) (W : Submodule ℝ (Fin p → ℝ)) (hW : p ≤ Module.finrank ℝ W + 2)
    (h1 : ∀ w ∈ W, S.mulVec w = 0) (h2 : ∀ w ∈ W, ω.mulVec w = 0) (h0 : ω ≠ 0) :
    ∃ s : ℝ, S = s • ω := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : Fin p → ℝ, x ⬝ᵥ ω.mulVec y ≠ 0 := by
    by_contra h
    push Not at h
    refine h0 (Matrix.ext fun i j => ?_)
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa using this
  have hyx : y ⬝ᵥ ω.mulVec x = -(x ⬝ᵥ ω.mulVec y) := skd hω y x
  let φ : (Fin p → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi ![(dotProductBilin ℝ ℝ x).comp ω.mulVecLin, (dotProductBilin ℝ ℝ y).comp ω.mulVecLin]
  have p0 : ∀ z, φ z 0 = x ⬝ᵥ ω.mulVec z := fun z => rfl
  have p1 : ∀ z, φ z 1 = y ⬝ᵥ ω.mulVec z := fun z => rfl
  have hφ : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun r => ⟨(r 1 / (y ⬝ᵥ ω.mulVec x)) • x +
      (r 0 / (x ⬝ᵥ ω.mulVec y)) • y, ?_⟩
    have hyx' : y ⬝ᵥ ω.mulVec x ≠ 0 := by rw [hyx]; exact neg_ne_zero.2 hxy
    ext i
    fin_cases i
    · show φ _ 0 = r 0
      rw [p0, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, skd0 hω, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hxy]
    · show φ _ 1 = r 1
      rw [p1, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, skd0 hω, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hyx']
  have hker : W = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_le (fun w hw => ?_) ?_
    · rw [LinearMap.mem_ker]
      ext i
      fin_cases i
      · show φ w 0 = 0
        rw [p0, h2 w hw, dotProduct_zero]
      · show φ w 1 = 0
        rw [p1, h2 w hw, dotProduct_zero]
    · have h := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
  have dec : ∀ z, ∃ w ∈ W, ∃ a b : ℝ, z = w + (a • x + b • y) := by
    intro z
    obtain ⟨d, hd⟩ : ∃ d, d = x ⬝ᵥ ω.mulVec y := ⟨_, rfl⟩
    have hd0 : d ≠ 0 := hd ▸ hxy
    refine ⟨z - ((-(y ⬝ᵥ ω.mulVec z) / d) • x + ((x ⬝ᵥ ω.mulVec z) / d) • y), ?_, _, _,
      (sub_add_cancel _ _).symm⟩
    rw [hker, LinearMap.mem_ker]
    ext i
    fin_cases i
    · show φ _ 0 = 0
      rw [p0, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_add,
        dotProduct_smul, dotProduct_smul, skd0 hω, ← hd]
      simp only [smul_eq_mul]
      field_simp
      ring
    · show φ _ 1 = 0
      rw [p1, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_add,
        dotProduct_smul, dotProduct_smul, skd0 hω, hyx, ← hd]
      simp only [smul_eq_mul]
      field_simp
      ring
  have form : ∀ {R : Matrix (Fin p) (Fin p) ℝ}, R.transpose = -R → (∀ w ∈ W, R.mulVec w = 0) →
      ∀ w ∈ W, ∀ w' ∈ W, ∀ a b a' b' : ℝ, (w + (a • x + b • y)) ⬝ᵥ
        R.mulVec (w' + (a' • x + b' • y)) = (a * b' - b * a') * (x ⬝ᵥ R.mulVec y) := by
    intro R hR hRW w hw w' hw' a b a' b'
    have e1 : ∀ z, w ⬝ᵥ R.mulVec z = 0 := fun z => by
      rw [skd hR, hRW w hw, dotProduct_zero, neg_zero]
    simp only [mulVec_add, mulVec_smul, hRW w' hw', zero_add, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, e1, skd0 hR, skd hR y x, smul_eq_mul]
    ring
  refine ⟨(x ⬝ᵥ S.mulVec y) / (x ⬝ᵥ ω.mulVec y), Matrix.ext fun i j => ?_⟩
  obtain ⟨w, hw, a, b, h3⟩ := dec (Pi.single i 1)
  obtain ⟨w', hw', a', b', h4⟩ := dec (Pi.single j 1)
  have e1 := form hS h1 w hw w' hw' a b a' b'
  have e2 := form hω h2 w hw w' hw' a b a' b'
  rw [← h3, ← h4] at e1 e2
  have e3 : ∀ R : Matrix (Fin p) (Fin p) ℝ,
      (Pi.single i 1 : Fin p → ℝ) ⬝ᵥ R.mulVec (Pi.single j 1) = R i j := by
    intro R
    simp
  rw [e3] at e1 e2
  rw [Matrix.smul_apply, e1, e2, smul_eq_mul]
  field_simp

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.Alg

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
open Matrix
/-- Two matrices of small rank have a common kernel vector. -/
lemma common2 {n ν : ℕ} (hn : 2 * ν < n) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.rank = ν)
    (hB : B.rank = ν) : ∃ w, w ≠ 0 ∧ A.mulVec w = 0 ∧ B.mulVec w = 0 := by
  let G := (A.mulVecLin.rangeRestrict).prod B.mulVecLin.rangeRestrict
  have hlt : Module.finrank ℝ (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) <
      Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    have h1 : Module.finrank ℝ (LinearMap.range A.mulVecLin) = ν := hA
    have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = ν := hB
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := G) hlt)
  have h : G w = 0 := hw
  exact ⟨w, hw0, congrArg Subtype.val (congrArg Prod.fst h),
    congrArg Subtype.val (congrArg Prod.snd h)⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
open Matrix

/-- Pair symmetry. -/
lemma pair_symm' {α : Type} {R : α → α → α → α → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : α) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 l i j k]

lemma sum4 {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ k, ∑ j, ∑ i, ∑ l, f i j k l := by
  have h1 : ∀ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ k, ∑ j, ∑ i, f i j k l := by
    intro l
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
      (f := fun i k => f i _ k l)]
    rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- The polarized Jacobi operator. -/
lemma polar {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ, ∀ u v l i,
      T u v l i = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => Matrix.of fun l i =>
    ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l) ?_ ?_ ?_ ?_, fun _ _ _ _ => rfl⟩
  · intro a b c
    ext l i
    simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro r a c
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro a b c
    ext l i
    simp only [of_apply, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  · intro r a c
    ext l i
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
open Matrix Topology Filter

/-- The symmetric bilinear pencil |u|^2 N - m M(u)^T M(u). -/
lemma pencil_exists {n p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) ℝ)
    (N : Matrix (Fin p) (Fin p) ℝ) (m : ℝ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ, ∀ u v,
      T u v = (u ⬝ᵥ v) • N -
        (m / 2) • ((mm M u).transpose * mm M v + (mm M v).transpose * mm M u) := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => (u ⬝ᵥ v) • N -
        (m / 2) • ((mm M u).transpose * mm M v + (mm M v).transpose * mm M u)) ?_ ?_ ?_ ?_,
      fun u v => rfl⟩
  · intro a b c
    simp only [mm_add, add_dotProduct, transpose_add, Matrix.add_mul, Matrix.mul_add]
    module
  · intro r a c
    simp only [mm_smul, smul_dotProduct, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_eq_mul]
    module
  · intro a b c
    simp only [mm_add, dotProduct_add, transpose_add, Matrix.add_mul, Matrix.mul_add]
    module
  · intro r a c
    simp only [mm_smul, dotProduct_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_eq_mul]
    module

/-- One vector of the eigenspace of an extremal eigenvalue does not depend on the point. -/
lemma peel {n p : ℕ} (hp : 0 < p) (hn0 : 0 < n) (hn : (p + 1) ^ 2 < 4 * n)
    (L : Matrix (Fin p) (Fin p) ℝ) (M : Fin p → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ)
    (hL : L.transpose = L)
    (hrk : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = p)
    (hP : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = P) :
    ∃ (l : ℝ) (w : Fin p → ℝ), l ≠ 0 ∧ l * (w ⬝ᵥ L⁻¹.mulVec w) = 1 ∧
      ∀ u : Fin n → ℝ, (mm M u).transpose.mulVec ((mm M u).mulVec w) =
        (l * (u ⬝ᵥ u)) • L⁻¹.mulVec w := by
  have ksym : ∀ u, (mm M u * L * (mm M u).transpose).transpose =
      mm M u * L * (mm M u).transpose := by
    intro u
    rw [transpose_mul, transpose_mul, transpose_transpose, hL, Matrix.mul_assoc]
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single ⟨0, hn0⟩ 1, by simp⟩
  have hLd : IsUnit L.det := by
    refine det_of_rank ((hrk e he).symm.le.trans ?_)
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hNs : L⁻¹.transpose = L⁻¹ := by rw [transpose_nonsing_inv, hL]
  have hmr : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → p ≤ (mm M u).rank := by
    intro u hu
    refine (hrk u hu).symm.le.trans ?_
    rw [Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  -- the extremal eigenvalue
  obtain ⟨l, hl0, hlP, hlm⟩ : ∃ l : ℝ, l ≠ 0 ∧ P.eval l = 0 ∧
      ∀ e, e ≠ 0 → P.eval e = 0 → l⁻¹ ≤ e⁻¹ := by
    have hPm : P ≠ 0 := by
      rw [← hP e he]
      exact (Matrix.charpoly_monic _).ne_zero
    obtain ⟨x, ev, h1, h2, h3, h4⟩ := spec (ksym e)
    rw [hrk e he] at h4
    have : Nonempty {i // ev i ≠ 0} := Fintype.card_pos_iff.1 (h4 ▸ hp)
    obtain ⟨i, hi⟩ := this
    have hroot : P.eval (ev i) = 0 := by
      rw [← hP e he]
      refine (eig_iff _ _).2 ⟨x i, ?_, h2 i⟩
      intro h0
      have := h1 i i
      simp [h0] at this
    obtain ⟨l, hl, hmin⟩ := (P.roots.toFinset.filter (· ≠ 0)).exists_min_image (fun e => e⁻¹)
      ⟨ev i, by simp [hPm, hroot, hi]⟩
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPm,
      Polynomial.IsRoot.def] at hl hmin
    exact ⟨l, hl.2, hl.1, fun e he he' => hmin e ⟨he', he⟩⟩
  obtain ⟨T, hT⟩ := pencil_exists M L⁻¹ l⁻¹
  have hTu : ∀ u, T u u = (u ⬝ᵥ u) • L⁻¹ - l⁻¹ • ((mm M u).transpose * mm M u) := by
    intro u
    rw [hT]
    module
  have hTsm : ∀ (r : ℝ) u, T (r • u) (r • u) = (r * r) • T u u := by
    intro r u
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
  have hT1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (T u u).rank = (T e e).rank := by
    have h5 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (T u u).rank + n =
        (1 - l⁻¹ • (mm M u * L * (mm M u).transpose)).rank + p := by
      intro u hu
      have h6 : T u u = L⁻¹ * (1 - (l⁻¹ • (L * (mm M u).transpose)) * mm M u) := by
        rw [hTu, hu, one_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_assoc L, Matrix.nonsing_inv_mul_cancel_left _ _ hLd]
      rw [h6, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hLd),
        rank_swap, Matrix.mul_smul, Matrix.mul_assoc]
    intro u hu
    have h7 := h5 u hu
    have h8 := h5 e he
    rw [rank_shift (ksym u) (ksym e) ((hP u hu).trans (hP e he).symm)] at h7
    omega
  have hTr : ∀ u : Fin n → ℝ, u ≠ 0 → (T u u).rank = (T e e).rank := by
    intro u hu
    obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
    rw [hTsm, rank_smul' _ (mul_ne_zero hr hr), hT1 v hv]
  have hrp : (T e e).rank ≤ p := by
    simpa using Matrix.rank_le_width (T e e)
  have hpos1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → ∀ w, 0 ≤ (T u u).mulVec w ⬝ᵥ w := by
    intro u hu w
    obtain ⟨E, hE⟩ := left_inv (fun v hv => inj_of_rank (hmr u hu) hv)
    have hE' : (mm M u).transpose * E.transpose = 1 := by
      rw [← transpose_mul, hE, transpose_one]
    obtain ⟨y, hy⟩ : ∃ y, (mm M u).transpose.mulVec y = L⁻¹.mulVec w :=
      ⟨E.transpose.mulVec (L⁻¹.mulVec w), by rw [mulVec_mulVec, hE', one_mulVec]⟩
    have hw : w = L.mulVec ((mm M u).transpose.mulVec y) := by
      rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hLd, one_mulVec]
    have hK : (mm M u * L * (mm M u).transpose).mulVec y = (mm M u).mulVec w := by
      rw [hw, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hd := dom (ksym u) l⁻¹ (fun e he hx => hlm e he (by
      rw [← hP u hu]
      exact (eig_iff _ _).2 hx)) y
    rw [hK] at hd
    rw [hTu, hu, one_smul, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, ← mulVec_mulVec,
      smul_eq_mul]
    have a1 : (mm M u).transpose.mulVec ((mm M u).mulVec w) ⬝ᵥ w =
        (mm M u).mulVec w ⬝ᵥ (mm M u).mulVec w := by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    have a2 : L⁻¹.mulVec w ⬝ᵥ w = (mm M u).mulVec w ⬝ᵥ y := by
      rw [← hy, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
    rw [a1, a2]
    linarith
  have hpos : ∀ u w, 0 ≤ (T u u).mulVec w ⬝ᵥ w := by
    intro u w
    by_cases hu : u = 0
    · simp [hu]
    · obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
      rw [hTsm, smul_mulVec, smul_dotProduct, smul_eq_mul]
      exact mul_nonneg (mul_self_nonneg r) (hpos1 v hv w)
  -- a kernel vector at e
  obtain ⟨x, hx0, hx⟩ := (eig_iff (mm M e * L * (mm M e).transpose) l).1 (by rw [hP e he]; exact hlP)
  let w0 : Fin p → ℝ := l⁻¹ • L.mulVec ((mm M e).transpose.mulVec x)
  have hw0 : (mm M e).mulVec w0 = x := by
    simp only [w0]
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, hx, smul_smul,
      inv_mul_cancel₀ hl0, one_smul]
  have hNw0 : L⁻¹.mulVec w0 = l⁻¹ • (mm M e).transpose.mulVec x := by
    simp only [w0]
    rw [mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hLd, one_mulVec]
  have hker : (T e e).mulVec w0 = 0 := by
    rw [hTu, he, one_smul, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hw0, hNw0, sub_self]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hall : ∀ u : Fin n → ℝ, (T u u).mulVec w0 = 0 := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · refine const_kernel T ?_ ?_ (T e e).rank hTr hpos ?_ hu he0 hker
      · intro u v
        rw [hT, hT, dotProduct_comm, add_comm]
      · intro u
        rw [hTu, transpose_sub, transpose_smul, transpose_smul, transpose_mul, transpose_transpose,
          hNs]
      · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hrp
        generalize (T e e).rank = r at *
        subst ha
        rw [Nat.add_sub_cancel_left]
        zify at hn ⊢
        nlinarith [sq_nonneg ((a : ℤ) + 1 - r)]
  have hall' : ∀ u : Fin n → ℝ, (mm M u).transpose.mulVec ((mm M u).mulVec w0) =
        (l * (u ⬝ᵥ u)) • L⁻¹.mulVec w0 := by
    intro u
    have := hall u
    rw [hTu, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, sub_eq_zero] at this
    rw [mul_smul, this, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  have hk : l * (w0 ⬝ᵥ L⁻¹.mulVec w0) = x ⬝ᵥ x := by
    have h1 := hall' e
    rw [he, mul_one] at h1
    rw [← smul_eq_mul, ← dotProduct_smul, ← h1, dotProduct_mulVec, vecMul_transpose, hw0]
  have hxp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun h => hx0 (dotProduct_self_eq_zero.1 h.symm)
  refine ⟨l, (Real.sqrt (x ⬝ᵥ x))⁻¹ • w0, hl0, ?_, ?_⟩
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_assoc, mul_assoc l, ← mul_inv, Real.mul_self_sqrt hxp.le, mul_comm l, mul_assoc, hk,
      inv_mul_cancel₀ hxp.ne']
  · intro u
    rw [mulVec_smul, mulVec_smul, hall' u, mulVec_smul L⁻¹ _ w0, smul_comm]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
open Matrix Topology Filter

lemma rank_add_le' {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A basis of a hyperplane as a matrix with a left inverse. -/
lemma hyper {ν : ℕ} {q : Fin (ν + 1) → ℝ} (hq : q ≠ 0) :
    ∃ (B : Matrix (Fin (ν + 1)) (Fin ν) ℝ) (C : Matrix (Fin ν) (Fin (ν + 1)) ℝ),
      C * B = 1 ∧ (∀ v, B.mulVec v ⬝ᵥ q = 0) ∧ ∀ w, w ⬝ᵥ q = 0 → B.mulVec (C.mulVec w) = w := by
  let f : (Fin (ν + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => w ⬝ᵥ q
      map_add' := fun a b => add_dotProduct a b q
      map_smul' := fun r a => by simp }
  have hr : Module.finrank ℝ (LinearMap.range f) = 1 := by
    have : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]
      refine LinearMap.surjective ?_
      intro h0
      have : f q = 0 := by rw [h0]; rfl
      exact hq (dotProduct_self_eq_zero.1 this)
    rw [this, finrank_top, Module.finrank_self]
  have hk : Module.finrank ℝ (LinearMap.ker f) = ν := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hr, Module.finrank_fin_fun] at this
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker f) hk
  let B : Matrix (Fin (ν + 1)) (Fin ν) ℝ := Matrix.of fun s j => (b j : Fin (ν + 1) → ℝ) s
  have hB : ∀ v, B.mulVec v = ((∑ j, v j • b j : LinearMap.ker f) : Fin (ν + 1) → ℝ) := by
    intro v
    ext s
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      B, mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨C, hC⟩ := left_inv (A := B) (fun v hv => by
    rw [hB] at hv
    have h1 : (∑ j, v j • b j : LinearMap.ker f) = 0 := Subtype.ext hv
    funext j
    exact Fintype.linearIndependent_iff.1 b.linearIndependent v h1 j)
  refine ⟨B, C, hC, ?_, ?_⟩
  · intro v
    rw [hB]
    exact (∑ j, v j • b j : LinearMap.ker f).2
  · intro w hw
    have h2 : B.mulVec (b.repr ⟨w, hw⟩) = w := by
      rw [hB]
      have := b.sum_repr ⟨w, hw⟩
      exact congrArg Subtype.val this
    obtain ⟨v, hv⟩ : ∃ v, B.mulVec v = w := ⟨_, h2⟩
    rw [← hv, mulVec_mulVec v C B, hC, one_mulVec]

theorem factor {n : ℕ} (hn0 : 0 < n) : ∀ ν : ℕ, (ν + 1) ^ 2 < 4 * n →
    ∀ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    L.transpose = L →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).rank = ν) →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).charpoly = P) →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → (mm M u * L * (mm M u).transpose).mulVec u = 0) →
    ∃ (c : Fin ν → ℝ) (J : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s t (u : Fin n → ℝ), (J s).mulVec u ⬝ᵥ (J t).mulVec u = if s = t then u ⬝ᵥ u else 0) ∧
      (∀ s, ∃ C : Fin ν → ℝ, ∀ u, (J s).mulVec u = (mm M u).mulVec C) ∧
      ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → mm M u * L * (mm M u).transpose =
          ∑ s, c s • vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  intro ν
  induction ν with
  | zero =>
    intro _ L M P _ _ _ _
    refine ⟨Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, ?_⟩
    intro u _
    ext i j
    simp [mul_apply]
  | succ ν ih =>
    intro hn L M P hL hrk hP hu0
    obtain ⟨l, w, hl0, hw, hall⟩ := peel (Nat.succ_pos ν) hn0 hn L M P hL hrk hP
    obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, e ⬝ᵥ e = 1 := ⟨Pi.single ⟨0, hn0⟩ 1, by simp⟩
    have hLd : IsUnit L.det := by
      refine det_of_rank ((hrk e he).symm.le.trans ?_)
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    obtain ⟨q, hq⟩ : ∃ q, q = L⁻¹.mulVec w := ⟨_, rfl⟩
    rw [← hq] at hw
    simp only [← hq] at hall
    have hLq : L.mulVec q = w := by
      rw [hq, mulVec_mulVec, Matrix.mul_nonsing_inv _ hLd, one_mulVec]
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hw
    obtain ⟨B, C, hCB, hB, hBC⟩ := hyper hq0
    obtain ⟨J0, hJ0⟩ : ∃ J0, J0 = ∑ s, w s • M s := ⟨_, rfl⟩
    have hJm : ∀ u, J0.mulVec u = (mm M u).mulVec w := fun u => by rw [hJ0, mm_mulVec]
    have hJn : ∀ u, J0.mulVec u ⬝ᵥ J0.mulVec u = u ⬝ᵥ u := by
      intro u
      rw [hJm, dotProduct_mulVec, ← mulVec_transpose, hall, smul_dotProduct, dotProduct_comm q,
        smul_eq_mul]
      linear_combination (u ⬝ᵥ u) * hw
    have hKJ : ∀ u, (mm M u * L * (mm M u).transpose).mulVec (J0.mulVec u) =
        (l * (u ⬝ᵥ u)) • J0.mulVec u := by
      intro u
      rw [hJm, ← mulVec_mulVec, hall, ← mulVec_mulVec, mulVec_smul, hLq, mulVec_smul]
    have ksym : ∀ u, (mm M u * L * (mm M u).transpose).transpose =
        mm M u * L * (mm M u).transpose := by
      intro u
      rw [transpose_mul, transpose_mul, transpose_transpose, hL, Matrix.mul_assoc]
    have hJu1 : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → J0.mulVec u ⬝ᵥ u = 0 := by
      intro u hu
      have h1 := sym_dot (ksym u) (J0.mulVec u) u
      rw [hu0 u hu, dotProduct_zero, hKJ, hu, mul_one, smul_dotProduct, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hl0
    have hJu : ∀ u : Fin n → ℝ, J0.mulVec u ⬝ᵥ u = 0 := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
        simp [mulVec_smul, hJu1 v hv]
    -- the complementary block
    obtain ⟨L2, hL2⟩ : ∃ L2, L2 = L - l • vecMulVec w w := ⟨_, rfl⟩
    have hL2s : L2.transpose = L2 := by
      rw [hL2, transpose_sub, transpose_smul, transpose_vecMulVec, hL]
    have hL2q : L2.mulVec q = 0 := by
      rw [hL2, sub_mulVec, hLq, smul_mulVec, vecMulVec_mulVec]
      have : l • MulOpposite.op (w ⬝ᵥ q) • w = (l * (w ⬝ᵥ q)) • w := by
        rw [op_smul_eq_smul, smul_smul]
      rw [this, hw, one_smul, sub_self]
    have hBCL : B * (C * L2) = L2 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec]
      exact hBC _ (by rw [sym_dot hL2s, hL2q, dotProduct_zero])
    obtain ⟨L1, hL1⟩ : ∃ L1, L1 = C * L2 * C.transpose := ⟨_, rfl⟩
    have hL1s : L1.transpose = L1 := by
      rw [hL1, transpose_mul, transpose_mul, transpose_transpose, hL2s, Matrix.mul_assoc]
    have hL21 : B * L1 * B.transpose = L2 := by
      have h1 : (L2 * C.transpose) * B.transpose = L2 := by
        have := congrArg transpose hBCL
        rwa [transpose_mul, transpose_mul, hL2s] at this
      calc B * L1 * B.transpose = (B * (C * L2)) * C.transpose * B.transpose := by
            rw [hL1]
            simp only [Matrix.mul_assoc]
        _ = L2 := by rw [hBCL, h1]
    let M' : Fin ν → Matrix (Fin n) (Fin n) ℝ := fun j => ∑ s, B s j • M s
    have hM' : ∀ u, mm M' u = mm M u * B := by
      intro u
      ext i j
      have := congrFun (mm_mulVec M u (fun s => B s j)) i
      simp only [mm, of_apply, M']
      rw [← this]
      rfl
    have hK' : ∀ u, mm M' u * L1 * (mm M' u).transpose = mm M u * L * (mm M u).transpose -
        l • vecMulVec (J0.mulVec u) (J0.mulVec u) := by
      intro u
      have h1 : mm M' u * L1 * (mm M' u).transpose = mm M u * L2 * (mm M u).transpose := by
        rw [hM', transpose_mul, ← hL21]
        simp only [Matrix.mul_assoc]
      rw [h1, hL2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, vecMul_transpose, hJm]
    have hdef : ∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → ∀ x, x ≠ l →
        (mm M' u * L1 * (mm M' u).transpose).charpoly.eval x * (x - l) = P.eval x * x := by
      intro u hu x hx
      have h1 := deflate_eval (mm M u * L * (mm M u).transpose) (J0.mulVec u)
        ((hJn u).trans hu) l l (by rw [hKJ, hu, mul_one]) x hx
      rw [hK', h1, hP u hu, sub_add_cancel]
    obtain ⟨c, J, h1, h2, h3, h4⟩ := ih (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hn) L1 M'
      (mm M' e * L1 * (mm M' e).transpose).charpoly hL1s (fun u hu => by
        refine le_antisymm ?_ ?_
        · refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans ?_
          simpa using Matrix.rank_le_width L1
        · have h5 : mm M u * L * (mm M u).transpose = mm M' u * L1 * (mm M' u).transpose +
              vecMulVec (l • J0.mulVec u) (J0.mulVec u) := by
            rw [hK', smul_vecMulVec]
            abel
          have h6 := hrk u hu
          rw [h5] at h6
          have h7 := rank_add_le' (mm M' u * L1 * (mm M' u).transpose)
            (vecMulVec (l • J0.mulVec u) (J0.mulVec u))
          have h8 := Matrix.rank_vecMulVec_le (l • J0.mulVec u) (J0.mulVec u)
          omega) (fun u hu => by
        refine poly_eq_of_ne l fun x hx => ?_
        exact mul_right_cancel₀ (sub_ne_zero.2 hx) ((hdef u hu x hx).trans (hdef e he x hx).symm))
      (fun u hu => by
        rw [hK', sub_mulVec, hu0 u hu, smul_mulVec, vecMulVec_mulVec, hJu]
        simp)
    have hcross : ∀ s u, J0.mulVec u ⬝ᵥ (J s).mulVec u = 0 := by
      intro s u
      obtain ⟨D, hD⟩ := h3 s
      rw [hD, hM', ← mulVec_mulVec, hJm, dotProduct_mulVec, ← mulVec_transpose, hall,
        smul_dotProduct, dotProduct_comm q, hB, smul_zero]
    refine ⟨Fin.cons l c, Fin.cons J0 J, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases ?_ (fun s => ?_)
      · exact skew_of hJu
      · exact h1 s
    · intro s t u
      refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
      · simpa using hJn u
      · simpa [(Fin.succ_ne_zero t).symm] using hcross t u
      · rw [dotProduct_comm]
        simpa [Fin.succ_ne_zero s] using hcross s u
      · simpa using h2 s t u
    · refine Fin.cases ?_ (fun s => ?_)
      · exact ⟨w, hJm⟩
      · obtain ⟨D, hD⟩ := h3 s
        exact ⟨B.mulVec D, fun u => by rw [Fin.cons_succ, hD, hM', mulVec_mulVec]⟩
    · intro u hu
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← h4 u hu, hK']
      abel

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B in
theorem OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.diagonal :
  ∀ n ν : ℕ, (ν + 1) ^ 2 < 4 * n →
    ∀ (L : Matrix (Fin ν) (Fin ν) ℝ) (M : Fin ν → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    L.transpose = L → IsUnit L.det →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).rank = ν) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).charpoly = P) →
    (∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
      (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)).mulVec u = 0) →
    ∃ (c : Fin ν → ℝ) (J : Fin ν → Matrix (Fin n) (Fin n) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s t (u : Fin n → ℝ), ∑ i, (J s).mulVec u i * (J t).mulVec u i =
        if s = t then ∑ i, u i * u i else 0) ∧
      ∀ u : Fin n → ℝ, ∑ i, u i * u i = 1 →
        (∑ s, ∑ t, L s t • Matrix.vecMulVec ((M s).mulVec u) ((M t).mulVec u)) =
          ∑ s, c s • Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  intro n ν hν L M P hL _ hrk hP hu
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hν
    · exact h
  simp only [mm_eq] at hrk hP hu ⊢
  obtain ⟨c, J, h1, h2, -, h3⟩ := factor hn0 ν hν L M P hL hrk hP hu
  exact ⟨c, J, h1, h2, h3⟩

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.G.Cas

open Polynomial Finset

/-- Rational functions in several variables. -/
private abbrev MvRatFunc (σ R : Type) [CommRing R] : Type := FractionRing (MvPolynomial σ R)

/-- The element x is a sum of m squares. -/
private def IsSumSqOfLength {K : Type*} [Field K] (m : ℕ) (x : K) : Prop := ∃ f : Fin m → K, x = ∑ i, f i * f i

/-- Clear a common denominator for a finite tuple in `FractionRing R`. -/
lemma clear_denom {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (f : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * f i = algebraMap R (FractionRing R) (p i) := by
  classical
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * f i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only; rw [IsLocalization.mk'_spec' (FractionRing R) n den]
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- A univariate real polynomial vanishing everywhere is zero. -/
lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hcard : (Finset.range (p.natDegree + 1)).card ≤ p.roots.toFinset.card := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℝ)) := Nat.cast_injective
    have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h x
    calc (Finset.range (p.natDegree + 1)).card
        = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  simp only [Finset.card_range] at hcard
  omega

/-- A multivariate real polynomial vanishing everywhere is zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 => i.elim0) p = 0 := h _
    have hp : p = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => i.elim0) p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb
        exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq : q = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero (q.coeff d)
      intro x
      have hmap : q.map (MvPolynomial.eval x) = 0 := by
        apply real_poly_eq_zero_of_eval_eq_zero
        intro t
        have hev : (q.map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.cons t x) p := by
          exact (MvPolynomial.eval_eq_eval_mv_eval' x t p).symm
        rw [hev]
        exact h (Fin.cons t x)
      have hc := congr_arg (fun r : ℝ[X] => r.coeff d) hmap
      simpa [Polynomial.coeff_map] using hc
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq)

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply mvPoly_eq_zero_of_eval_eq_zero
  intro x
  have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval x) h
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval x (p i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- Sums of squares in `MvRatFunc (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvRatFunc (k : ℕ) {m : ℕ} (f : Fin m → MvRatFunc (Fin k) ℝ)
    (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  obtain ⟨d, p, hd, hspec⟩ := clear_denom f
  have hsum : ∑ i, p i ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ)
    rw [map_sum, map_zero]
    have hrewrite :
        ∑ i, algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (p i ^ 2) =
        algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ^ 2 * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_pow]
    rw [hrewrite, h, mul_zero]
  have hp0 := anisotropic_mvPoly k p hsum
  intro i
  have hd_ne : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ≠ 0 := by
    intro h0
    apply hd
    exact IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (by simpa using h0)
  have hmul : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d * f i = 0 := by
    rw [hspec i, hp0 i, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hd_ne

/-- Over an anisotropic field `K`, the `2 * D`-th coefficient of a sum of squares of polynomials
with `natDegree ≤ D` is the sum of squares of their `D`-th coefficients. -/
lemma coeff_two_mul_sq_of_natDegree_le {K : Type*} [Field K] {r : K[X]} {D : ℕ}
    (hr : r.natDegree ≤ D) : (r ^ 2).coeff (2 * D) = (r.coeff D) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, Finset.sum_eq_single (D, D)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
    · have h2 : D < x.2 := by
        by_contra h2'
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

/-- Over an anisotropic field, a nontrivial sum of squares of polynomials is nonzero and has
`natDegree = 2 * max_i (p i).natDegree`. -/
lemma sum_sq_ne_zero_and_natDegree {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (p : Fin m → K[X]) (hne : ∃ i, p i ≠ 0) :
    let D := Finset.univ.sup (fun i => (p i).natDegree)
    (∑ i, p i ^ 2) ≠ 0 ∧ (∑ i, p i ^ 2).natDegree = 2 * D := by
  intro D
  have hle_D : ∀ i, (p i).natDegree ≤ D := fun i => Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
  have hcoeff : (∑ i, p i ^ 2).coeff (2 * D) = ∑ i, ((p i).coeff D) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hle_D i)
  have hcoeff_ne : (∑ i, p i ^ 2).coeff (2 * D) ≠ 0 := by
    rw [hcoeff]
    intro hzero
    have hall := haniso (fun i => (p i).coeff D) hzero
    obtain ⟨i₀, hi₀⟩ := hne
    by_cases hD : D = 0
    · have hd0 : (p i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hD ▸ hle_D i₀)
      have hlc : (p i₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi₀
      rw [Polynomial.leadingCoeff, hd0, ← hD] at hlc
      exact hlc (hall i₀)
    · have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun i => (p i).natDegree)
      have hj_ne : p j ≠ 0 := by
        intro hpj
        rw [hpj, Polynomial.natDegree_zero] at hj
        exact hD hj
      have hlc : (p j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj_ne
      rw [Polynomial.leadingCoeff, ← hj] at hlc
      exact hlc (hall j)
  have hsum_ne : (∑ i, p i ^ 2) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hsum_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (p i ^ 2).natDegree ≤ 2 * (p i).natDegree := Polynomial.natDegree_pow_le
    _ ≤ 2 * D := Nat.mul_le_mul_left 2 (hle_D i)

/-- Cassels' Lemma (1964): over an anisotropic field `K`, if `f ∈ K[X]` satisfies
`f * q^2 = ∑ p_i^2` with `q ≠ 0`, then `f = ∑ r_i^2` in `K[X]`. -/
lemma cassels_lemma {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (f : K[X]) :
    ∀ (d : ℕ) (q : K[X]) (p : Fin m → K[X]),
      q ≠ 0 → q.natDegree ≤ d → f * q ^ 2 = ∑ i, p i ^ 2 →
      ∃ r : Fin m → K[X], f = ∑ i, r i ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q p hq hqd hfq
    by_cases hdeg0 : q.natDegree = 0
    · set c₀ : K := q.coeff 0
      have hqC : q = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : c₀ ≠ 0 := by
        intro hc
        apply hq
        rw [hqC, hc, map_zero]
      refine ⟨fun i => Polynomial.C c₀⁻¹ * p i, ?_⟩
      have h1 : ∑ i, (Polynomial.C c₀⁻¹ * p i) ^ 2 =
          Polynomial.C (c₀⁻¹ ^ 2) * ∑ i, p i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, map_pow]
      rw [h1, ← hfq, hqC, ← map_pow, mul_left_comm, ← map_mul]
      have hinv : c₀⁻¹ ^ 2 * c₀ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
      rw [hinv, map_one, mul_one]
    · have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero hdeg0
      let g : Fin m → K[X] := fun i => p i / q
      let r : Fin m → K[X] := fun i => p i % q
      have hdiv : ∀ i, p i = q * g i + r i := fun i => (EuclideanDomain.div_add_mod (p i) q).symm
      by_cases hall0 : ∀ i, r i = 0
      · refine ⟨g, ?_⟩
        have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
        apply mul_right_cancel₀ hq2
        rw [hfq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiv i, hall0 i, add_zero, mul_comm q (g i), mul_pow]
      · push Not at hall0
        have hr_deg : ∀ i, (r i).natDegree < q.natDegree := by
          intro i
          by_cases hri : r i = 0
          · rw [hri, Polynomial.natDegree_zero]
            exact hqpos
          · have hlt := Polynomial.degree_mod_lt (p i) hq
            rwa [Polynomial.degree_eq_natDegree hri, Polynomial.degree_eq_natDegree hq,
              Nat.cast_lt] at hlt
        obtain ⟨hS_ne, hS_deg⟩ := sum_sq_ne_zero_and_natDegree haniso r hall0
        let D := Finset.univ.sup (fun i => (r i).natDegree)
        have hD_lt : D < q.natDegree := by
          obtain ⟨i₀, _⟩ := hall0
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
            (fun i => (r i).natDegree)
          rw [show D = (r j).natDegree from hj]; exact hr_deg j
        -- Cassels reflection
        let A : K[X] := (∑ i, g i ^ 2) - f
        let B : K[X] := (∑ i, p i * g i) - f * q
        let q₁ : K[X] := q * A - 2 * B
        let p₁ : Fin m → K[X] := fun i => A * p i - 2 * B * g i
        have hS_eq : ∑ i, r i ^ 2 = q * q₁ := by
          have hr_sub : ∀ i, r i = p i - q * g i := fun i => by
            have := hdiv i
            linear_combination -this
          have hexp : ∑ i, r i ^ 2 =
              (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, r i ^ 2
                = ∑ i, (p i ^ 2 - 2 * q * (p i * g i) + q ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hr_sub i]; ring
              _ = (∑ i, p i ^ 2) - ∑ i, 2 * q * (p i * g i) + ∑ i, q ^ 2 * g i ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          simp only [q₁, A, B]
          ring
        have hq₁_ne : q₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hS_eq
          exact hS_ne hS_eq
        have hq₁_deg : q₁.natDegree < q.natDegree := by
          have hmul_deg : (q * q₁).natDegree = q.natDegree + q₁.natDegree :=
            Polynomial.natDegree_mul hq hq₁_ne
          rw [← hS_eq, hS_deg] at hmul_deg
          omega
        have hfq₁ : f * q₁ ^ 2 = ∑ i, p₁ i ^ 2 := by
          have hexp : ∑ i, p₁ i ^ 2 =
              A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                4 * B ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, p₁ i ^ 2
                = ∑ i, (A ^ 2 * p i ^ 2 - 4 * A * B * (p i * g i) + 4 * B ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [p₁]; ring
              _ = (∑ i, A ^ 2 * p i ^ 2) - (∑ i, 4 * A * B * (p i * g i)) +
                    (∑ i, 4 * B ^ 2 * g i ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                    4 * B ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          have hpg : ∑ i, p i * g i = B + f * q := by simp only [B]; ring
          have hgg : ∑ i, g i ^ 2 = A + f := by simp only [A]; ring
          rw [hpg, hgg]
          simp only [q₁]
          ring
        exact ih q₁.natDegree (lt_of_lt_of_le hq₁_deg hqd) q₁ p₁ hq₁_ne le_rfl hfq₁

/-- Variable-adjunction step: if `c` is not a sum of `m` squares in an anisotropic field `K`
of characteristic zero, then `C c + X^2` is not a sum of `m + 1` squares in `K[X]`. -/
lemma not_sum_sq_poly_add_X_sq {K : Type*} [Field K] [CharZero K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} {c : K} (hc : ¬ IsSumSqOfLength m c) :
    ¬ ∃ p : Fin (m + 1) → K[X], Polynomial.C c + Polynomial.X ^ 2 = ∑ i, p i ^ 2 := by
  rintro ⟨p, hp⟩
  have hne : ∃ i, p i ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsum0 : (∑ i, p i ^ 2) = 0 := Finset.sum_eq_zero fun i _ => by rw [h0 i]; ring
    rw [hsum0] at hp
    have hcoeff2 := congr_arg (fun r : K[X] => r.coeff 2) hp
    simp [Polynomial.coeff_X_pow] at hcoeff2
  obtain ⟨_, hdeg⟩ := sum_sq_ne_zero_and_natDegree haniso p hne
  have hdeg_lhs : (Polynomial.C c + Polynomial.X ^ 2 : K[X]).natDegree = 2 := by
    have hCdeg : (Polynomial.C c : K[X]).natDegree < (Polynomial.X ^ 2 : K[X]).natDegree := by
      simp [Polynomial.natDegree_C]
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hCdeg,
      Polynomial.natDegree_X_pow]
  rw [← hp, hdeg_lhs] at hdeg
  have hdeg_le : ∀ i, (p i).natDegree ≤ 1 := fun i => by
    have hi : (p i).natDegree ≤ Finset.univ.sup (fun j => (p j).natDegree) :=
      Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
    omega
  have hp0_lin : p 0 = Polynomial.C ((p 0).coeff 1) * Polynomial.X +
      Polynomial.C ((p 0).coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg_le 0; omega)]
      simp
  set a : K := (p 0).coeff 1
  set b : K := (p 0).coeff 0
  have heval0 : ∃ t : K, ((p 0).eval t) ^ 2 = t ^ 2 := by
    by_cases ha : a = 1
    · refine ⟨-b / 2, ?_⟩
      rw [hp0_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C, ha]
      have h2 : (2 : K) ≠ 0 := by norm_num
      field_simp [h2]
      ring
    · refine ⟨b / (1 - a), ?_⟩
      rw [hp0_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C]
      have h1a : (1 - a : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      field_simp [h1a]
      ring
  obtain ⟨t, ht⟩ := heval0
  have hev : c + t ^ 2 = ((p 0).eval t) ^ 2 + ∑ i : Fin m, ((p i.succ).eval t) ^ 2 := by
    have := congr_arg (Polynomial.eval t) hp
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum] at this
    rw [Fin.sum_univ_succ] at this
    exact this
  rw [ht] at hev
  apply hc
  refine ⟨fun i => (p i.succ).eval t, ?_⟩
  have hcancel : c = ∑ i : Fin m, ((p i.succ).eval t) ^ 2 := by
    linear_combination hev
  simpa [sq] using hcancel

/-- The sum of the squares of k + 1 variables is not a sum of k squares of rational functions. -/
theorem cassels :
    ∀ n : ℕ, ¬ IsSumSqOfLength n (algebraMap (MvPolynomial (Fin (n + 1)) ℝ) (MvRatFunc (Fin (n + 1)) ℝ)
      (∑ i, MvPolynomial.X i * MvPolynomial.X i))
  | 0 => by
    rintro ⟨f, hf⟩
    rw [Fin.sum_univ_zero, Fin.sum_univ_one] at hf
    have h := IsFractionRing.injective (MvPolynomial (Fin 1) ℝ) (MvRatFunc (Fin 1) ℝ)
      (hf.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 1) (mul_self_eq_zero.1 h)
  | k + 1 => by
    intro hsum
    have ih := cassels k
    set K := MvRatFunc (Fin (k + 1)) ℝ
    set ιK : MvPolynomial (Fin (k + 1)) ℝ →+* K :=
      algebraMap (MvPolynomial (Fin (k + 1)) ℝ) (MvRatFunc (Fin (k + 1)) ℝ)
    set ιKX : K[X] →+* FractionRing K[X] := algebraMap K[X] (FractionRing K[X])
    -- Build the injective ring homomorphism MvPolynomial (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X]
    let e := MvPolynomial.finSuccEquiv ℝ (k + 1)
    let φPoly : MvPolynomial (Fin (k + 1 + 1)) ℝ →+* K[X] :=
      (Polynomial.mapRingHom ιK).comp e.toAlgHom.toRingHom
    have hφPoly_inj : Function.Injective φPoly := by
      have hιK_inj : Function.Injective ιK :=
        IsFractionRing.injective (MvPolynomial (Fin (k + 1)) ℝ) K
      exact (Polynomial.map_injective ιK hιK_inj).comp e.injective
    let φ : MvPolynomial (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X] := ιKX.comp φPoly
    have hφ_inj : Function.Injective φ :=
      (IsFractionRing.injective K[X] (FractionRing K[X])).comp hφPoly_inj
    let Φ : MvRatFunc (Fin (k + 1 + 1)) ℝ →+* FractionRing K[X] :=
      IsFractionRing.lift hφ_inj
    -- Compute the image of 1 + ∑ i : Fin (k + 1), X i * X i under φPoly
    set c : K := ιK (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)
    have himg : φPoly (∑ i : Fin (k + 1 + 1), MvPolynomial.X i * MvPolynomial.X i) =
        Polynomial.C c + Polynomial.X ^ 2 := by
      have hX0 : φPoly (MvPolynomial.X 0) = Polynomial.X := by
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_zero]
      have hXs : ∀ i : Fin (k + 1), φPoly (MvPolynomial.X i.succ) = Polynomial.C (ιK (MvPolynomial.X i)) := by
        intro i
        simp [φPoly, e, MvPolynomial.finSuccEquiv_X_succ]
      rw [Fin.sum_univ_succ, map_add, map_mul, hX0, map_sum]
      have hsum_eq : ∑ i : Fin (k + 1), φPoly (MvPolynomial.X i.succ * MvPolynomial.X i.succ) =
          Polynomial.C (ιK (∑ i : Fin (k + 1), MvPolynomial.X i * MvPolynomial.X i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hXs i, ← map_mul, ← map_mul]
      rw [hsum_eq]
      simp only [c]
      ring
    obtain ⟨g, hg⟩ := hsum
    have hΦg : ιKX (Polynomial.C c + Polynomial.X ^ 2) = ∑ i : Fin (k + 1), (Φ (g i)) ^ 2 := by
      have := congr_arg Φ hg
      rw [IsFractionRing.lift_algebraMap] at this
      rw [show φ = ιKX.comp φPoly from rfl, RingHom.comp_apply, himg] at this
      simp only [map_sum, map_mul] at this
      simpa [sq] using this
    obtain ⟨q, p, hq, hspec⟩ := clear_denom (fun i => Φ (g i))
    have hpoly_eq : (Polynomial.C c + Polynomial.X ^ 2) * q ^ 2 = ∑ i : Fin (k + 1), p i ^ 2 := by
      apply IsFractionRing.injective K[X] (FractionRing K[X])
      rw [map_mul, map_pow, map_sum, hΦg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_comm, mul_pow]
    have hpoly_sum := cassels_lemma (anisotropic_mvRatFunc (k + 1))
      (Polynomial.C c + Polynomial.X ^ 2) q.natDegree q p hq le_rfl hpoly_eq
    exact not_sum_sq_poly_add_X_sq (anisotropic_mvRatFunc (k + 1)) ih hpoly_sum

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.G.Cas

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.OQ

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
section k1
private abbrev R4 := MvPolynomial (Fin 4) ℝ

/-- A definite quadratic form in four variables is not a sum of three squares of rational functions. -/
lemma no3 (f D : R4) (B : Fin 4 → Fin 4 → ℝ) (hB : ∀ x, MvPolynomial.eval x f = ∑ j, ∑ k, x j * x k * B j k)
    (hD : D ≠ 0) (g : Fin 3 → R4) (h : ∑ i, g i * g i = 2 * D ^ 2 * f) : ∃ x, x ≠ 0 ∧ MvPolynomial.eval x f ≤ 0 := by
  by_contra hh
  push Not at hh
  let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j k => (B j k + B k j) / 2
  have Ft : F.transpose = F := by ext j k; simp [F, add_comm]
  have hF : ∀ x, MvPolynomial.eval x f = F *ᵥ x ⬝ᵥ x := by
    intro x
    rw [hB]
    have e1 : F *ᵥ x ⬝ᵥ x = ∑ j, ∑ k, (x j * x k * B j k + x k * x j * B k j) / 2 := by
      simp only [dotProduct, mulVec, F, of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    simp only [add_div, Finset.sum_add_distrib]
    have e2 : ∑ j, ∑ k, x k * x j * B k j / 2 = ∑ j, ∑ k, x j * x k * B j k / 2 := Finset.sum_comm
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨x, e, h1, h2, h3, -⟩ := spec Ft
  have hx : ∀ i, x i ≠ 0 := by
    intro i h0
    have := h1 i i
    simp [h0] at this
  have he : ∀ i, 0 < e i := by
    intro i
    have := hh (x i) (hx i)
    rw [hF, h2, smul_dotProduct, h1, if_pos rfl, smul_eq_mul, mul_one] at this
    exact this
  let c : Fin 4 → ℝ := fun i => (Real.sqrt (e i))⁻¹
  have hc : ∀ i, c i ≠ 0 := fun i => inv_ne_zero (Real.sqrt_pos.2 (he i)).ne'
  have hce : ∀ i, c i * c i * e i = 1 := by
    intro i
    have := Real.mul_self_sqrt (he i).le
    have h0 := (Real.sqrt_pos.2 (he i)).ne'
    simp only [c]
    rw [← mul_inv, this, inv_mul_cancel₀ (he i).ne']
  let L : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun t => ∑ i, (t i * c i) • x i
  let θ : R4 →ₐ[ℝ] R4 := MvPolynomial.aeval fun a => ∑ i, MvPolynomial.C (c i * x i a) * MvPolynomial.X i
  have hθ : ∀ (p : R4) (t : Fin 4 → ℝ), MvPolynomial.eval t (θ p) = MvPolynomial.eval (L t) p := by
    intro p t
    have := MvPolynomial.comp_aeval_apply (R := ℝ) (f := fun a => ∑ i, MvPolynomial.C (c i * x i a) * MvPolynomial.X i)
      (MvPolynomial.aeval t : R4 →ₐ[ℝ] ℝ) p
    rw [show MvPolynomial.eval t (θ p) = MvPolynomial.aeval t (θ p) from rfl, this]
    show MvPolynomial.eval _ p = _
    congr 2
    ext a
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.algHom_C, L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have hLf : ∀ t, MvPolynomial.eval (L t) f = ∑ i, t i * t i := by
    intro t
    rw [hF]
    have e1 : F *ᵥ L t = ∑ i, (t i * c i * e i) • x i := by
      simp only [L, mulVec_sum, mulVec_smul, h2, smul_smul]
    rw [e1, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [L, dotProduct_sum, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]; linear_combination (t i * t i) * hce i
    · intro j _ hj; rw [if_neg hj.symm]; ring
    · simp
  have hθf : θ f = ∑ i, MvPolynomial.X i * MvPolynomial.X i := by
    refine MvPolynomial.funext fun t => ?_
    rw [hθ, hLf]; simp
  have hθD : θ D ≠ 0 := by
    intro h0
    apply hD
    refine MvPolynomial.funext fun v => ?_
    have := hθ D (fun i => (c i)⁻¹ * (x i ⬝ᵥ v))
    rw [h0, map_zero] at this
    rw [map_zero, this]
    congr 2
    simp only [L]
    conv_lhs => rw [h3 v]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have := hc i
    field_simp
  let ι := algebraMap R4 (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.G.Cas.MvRatFunc (Fin 4) ℝ)
  have ιi : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (Real.sqrt 2) ≠ 0 := by positivity
  let G : R4 := MvPolynomial.C (Real.sqrt 2) * θ D
  have hG : ι G ≠ 0 := by
    intro h0
    have := ιi (h0.trans (map_zero ι).symm)
    exact mul_ne_zero (fun h => hs (MvPolynomial.C_injective (Fin 4) ℝ (h.trans (map_zero MvPolynomial.C).symm))) hθD this
  have hG2 : G * G = 2 * θ D ^ 2 := by
    have : (MvPolynomial.C (Real.sqrt 2) : R4) * MvPolynomial.C (Real.sqrt 2) = 2 := by
      rw [← map_mul, Real.mul_self_sqrt (by norm_num)]; exact map_ofNat _ 2
    simp only [G]
    linear_combination (θ D ^ 2) * this
  refine OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.G.Cas.cassels 3 ⟨fun i => ι (θ (g i)) / ι G, ?_⟩
  have k := congrArg (fun p => ι (θ p)) h
  simp only [map_sum, map_mul, map_pow, map_ofNat] at k
  rw [hθf] at k
  have k2 : ι G * ι G = 2 * ι (θ D) ^ 2 := by rw [← map_mul, hG2, map_mul, map_pow, map_ofNat]
  rw [← k2] at k
  have k3 : ∑ i, ι (θ (g i)) / ι G * (ι (θ (g i)) / ι G) = (∑ i, ι (θ (g i)) * ι (θ (g i))) / (ι G * ι G) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]
  rw [k3, k, mul_div_cancel_left₀ _ (mul_ne_zero hG hG)]

lemma deg_two {n : ℕ} [NeZero n] (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous 2) :
    ∃ B : Fin n → Fin n → ℝ, ∀ u, MvPolynomial.eval u p = ∑ j, ∑ k, u j * u k * B j k := by
  have h : ∀ d ∈ p.support, ∃ j k, d = Finsupp.single j 1 + Finsupp.single k 1 := by
    intro d hd
    have h1 := hp (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply] at h1
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
    have h1' : d.degree = 2 := h1
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at h1'
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hd0
    have e1 : Finsupp.single j 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj)
    obtain ⟨c, rfl⟩ := exists_add_of_le e1
    rw [map_add, Finsupp.degree_single] at h1'
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at h1'
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hc0
    have e2 : Finsupp.single k 1 ≤ c := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    obtain ⟨c', rfl⟩ := exists_add_of_le e2
    rw [map_add, Finsupp.degree_single] at h1'
    have : c' = 0 := (Finsupp.degree_eq_zero_iff c').1 (by omega)
    exact ⟨j, k, by rw [this, add_zero]⟩
  haveI : Nonempty (Fin n) := ⟨0⟩
  choose! f g hfg using h
  refine ⟨fun j k => ∑ d ∈ p.support, if j = f d ∧ k = g d then p.coeff d else 0, fun u => ?_⟩
  rw [MvPolynomial.eval_eq']
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_eq_single (f d), Finset.sum_eq_single (g d)]
  · rw [if_pos ⟨rfl, rfl⟩, mul_comm]
    congr 1
    conv_lhs => rw [hfg d hd]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Finsupp.single_apply, pow_ite,
      pow_one, pow_zero, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  · intro k _ hk
    rw [if_neg fun h => hk h.2, mul_zero]
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg fun h => hj h.1, mul_zero]
  · simp

lemma hom_eval {k n : ℕ} {p : MvPolynomial (Fin k) ℝ} (hp : p.IsHomogeneous n) (r : ℝ)
    (u : Fin k → ℝ) : MvPolynomial.eval (r • u) p = r ^ n * MvPolynomial.eval u p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 := hp (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h1
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i ∈ d.support, d i = n from h1]
  ring

/-- A polynomial function that is homogeneous of degree two is a quadratic form. -/
lemma quad_of_hom {n : ℕ} [NeZero n] (c : MvPolynomial (Fin n) ℝ)
    (hc : ∀ (r : ℝ) u, MvPolynomial.eval (r • u) c = r ^ 2 * MvPolynomial.eval u c) :
    ∃ B : Fin n → Fin n → ℝ, ∀ u, MvPolynomial.eval u c = ∑ j, ∑ k, u j * u k * B j k := by
  obtain ⟨B, hB⟩ := deg_two (MvPolynomial.homogeneousComponent 2 c)
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 c)
  refine ⟨B, fun u => ?_⟩
  rw [← hB]
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (c.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval u (MvPolynomial.homogeneousComponent i c)) * Polynomial.X ^ i
  have hP : P = Polynomial.C (MvPolynomial.eval u c) * Polynomial.X ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono fun r hr => ?_)
    have _ : r ≠ 0 := hr
    show P.eval r = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm, ← hc r]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent c]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact (hom_eval (MvPolynomial.homogeneousComponent_isHomogeneous i c) r u).symm
  have h2 := congrArg (fun Q : Polynomial ℝ => Q.coeff 2) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    if_true, mul_one] at h2
  rw [← h2]
  by_cases hd : 2 ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem 2 hd]
    · simp
    · intro i _ hi
      rw [if_neg (Ne.symm hi), mul_zero]
  · rw [Finset.sum_eq_zero, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    · simpa using hd
    · intro i hi
      rw [if_neg, mul_zero]
      rintro rfl
      exact hd hi

/-- A fourth root of a form of degree eight is a form of degree two. -/
lemma root_hom {n : ℕ} (τ δ : MvPolynomial (Fin n) ℝ) (h : τ ^ 4 = δ)
    (hδ : ∀ (r : ℝ) x, MvPolynomial.eval (r • x) δ = r ^ 8 * MvPolynomial.eval x δ) (r : ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (r • x) τ = r ^ 2 * MvPolynomial.eval x τ := by
  let T : Polynomial ℝ := MvPolynomial.aeval (fun i => Polynomial.C (x i) * Polynomial.X) τ
  have hT : ∀ r, T.eval r = MvPolynomial.eval (r • x) τ := by
    intro r
    have := MvPolynomial.comp_aeval_apply (R := ℝ) (f := fun i => Polynomial.C (x i) * Polynomial.X) (Polynomial.aeval (R := ℝ) r) τ
    simp only [Polynomial.coe_aeval_eq_eval] at this
    rw [this]
    show MvPolynomial.eval _ τ = _
    congr 2
    ext i; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨c, hc⟩ : ∃ c, c = MvPolynomial.eval x τ := ⟨_, rfl⟩
  let S : Polynomial ℝ := Polynomial.C c * Polynomial.X ^ 2
  have h4 : T ^ 4 = S ^ 4 := by
    refine Polynomial.funext fun r => ?_
    rw [Polynomial.eval_pow, hT, ← map_pow, h, hδ, ← h, map_pow, ← hc]
    simp only [S, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have T1 : T.eval 1 = c := by rw [hT, one_smul, hc]
  have S1 : S.eval 1 = c := by simp [S]
  have main : T = S := by
    have k : (T ^ 2 - S ^ 2) * (T ^ 2 + S ^ 2) = 0 := by linear_combination h4
    have k2 : (T - S) * (T + S) = 0 := by
      rcases mul_eq_zero.1 k with k | k
      · linear_combination k
      · have : T = 0 := by
          refine Polynomial.funext fun r => ?_
          have := congrArg (Polynomial.eval r) k
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_zero] at this ⊢
          nlinarith [sq_nonneg (T.eval r), sq_nonneg (S.eval r)]
        rw [this] at k ⊢
        linear_combination -k
    rcases mul_eq_zero.1 k2 with k | k
    · exact sub_eq_zero.1 k
    · have := congrArg (Polynomial.eval 1) k
      rw [Polynomial.eval_add, T1, S1, Polynomial.eval_zero] at this
      have c0 : c = 0 := by linarith
      have : S = 0 := by simp [S, c0]
      rw [this, add_zero] at k
      rw [k, this]
  rw [← hT, main, ← hc]
  simp only [S, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring
end k1
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
/-- Rigidity of the kernel. If T(u,u) has the two nonzero eigenvalues a and b with multiplicities p + q = 8, then the
square of T(w,w) for w in the kernel of T(u,u) is the squared norm of w times an explicit quadratic form. -/

lemma bil {n : ℕ} {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ u, T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (∀ u v, T u v = T v u) ∧ (∀ u v, (T u v).transpose = T u v) ∧
      ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v := by
  have h4 := pair_symm' h1 h2 h3
  obtain ⟨T, hT⟩ := polar R
  have hTu : ∀ u, T u u = Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
    intro u
    ext l i
    rw [hT, of_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hs : ∀ u v, T u v = T v u := by
    intro u v
    ext l i
    rw [hT, hT]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have ht : ∀ u v, (T u v).transpose = T u v := by
    intro u v
    ext l i
    rw [transpose_apply, hT, hT, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have : R l k j i = R i j k l := by rw [h4 l k j i, h1 j i l k, h2 i j l k, neg_neg]
    rw [this]
    ring
  have hdot : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = ∑ l, ∑ i, ∑ j, ∑ k,
      (1 / 2 : ℝ) * (u j * v k + v j * u k) * R i j k l * x i * y l := by
    intro u v x y
    simp only [mulVec, dotProduct, hT, Finset.sum_mul]
  have hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v := by
    intro u v x y
    have e : ∀ u v x y : Fin n → ℝ, (T u v).mulVec x ⬝ᵥ y = ∑ l, ∑ i, ∑ j, ∑ k,
        (1 / 2 : ℝ) * (u j * v k * x i * y l) * (R i j k l + R i k j l) := by
      intro u v x y
      rw [hdot]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      have : ∀ g : Fin n → Fin n → ℝ, ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * g j k *
          x i * y l = ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k * x i * y l) * (g j k + g k j) := by
        intro g
        have a1 : ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * g j k * x i * y l =
            ∑ j, ∑ k, (1 / 2 : ℝ) * (v k * u j) * g k j * x i * y l := Finset.sum_comm
        have a2 : ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k + v j * u k) * g j k * x i * y l =
            ∑ j, ∑ k, (1 / 2 : ℝ) * (u j * v k) * g j k * x i * y l +
              ∑ j, ∑ k, (1 / 2 : ℝ) * (v j * u k) * g j k * x i * y l := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [a2, a1]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      exact this fun j k => R i j k l
    rw [e, e, sum4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have a1 : R j i l k = R i j k l := by rw [h1 j i l k, h2 i j l k, neg_neg]
    have a2 : R j l i k = R i k j l := h4 j l i k
    rw [a1, a2]
    ring
  exact ⟨T, hTu, hs, ht, hp⟩

/-- Two orthogonal projections. -/
private structure Two (a1 a2 : ℝ) (J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ) : Prop where
  s1 : P1.transpose = P1
  s2 : P2.transpose = P2
  i1 : P1 * P1 = P1
  i2 : P2 * P2 = P2
  o12 : P1 * P2 = 0
  o21 : P2 * P1 = 0
  hJ : J = a1 • P1 + a2 • P2

namespace Two
variable {a1 a2 : ℝ} {J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ}

lemma sq (h : Two a1 a2 J P1 P2) : J * J = (a1 * a1) • P1 + (a2 * a2) • P2 := by
  rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
    zero_add, smul_smul]

end Two
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
namespace Two
variable {a1 a2 : ℝ} {J P1 P2 : Matrix (Fin 16) (Fin 16) ℝ}

lemma cube (h : Two a1 a2 J P1 P2) : J * (J * J) = (a1 + a2) • (J * J) - (a1 * a2) • J := by
  rw [h.sq, h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
    zero_add, smul_smul]
  module

lemma rank (h : Two a1 a2 J P1 P2) (h1 : a1 ≠ 0) (h2 : a2 ≠ 0) : J.rank = P1.rank + P2.rank := by
  have hQ : (P1 + P2).rank = P1.rank + P2.rank := by
    have e := rank_proj (W := P1 + P2) (by rw [transpose_add, h.s1, h.s2]) (by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.i1, h.i2, h.o12, h.o21, add_zero, zero_add])
    rw [trace_add, ← rank_proj h.s1 h.i1, ← rank_proj h.s2 h.i2] at e
    exact_mod_cast e
  have e1 : J = J * (P1 + P2) := by
    rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero, zero_add]
  have e2 : P1 + P2 = J * (a1⁻¹ • P1 + a2⁻¹ • P2) := by
    rw [h.hJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h.i1, h.i2, h.o12, h.o21, smul_zero, add_zero,
      zero_add, smul_smul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, one_smul]
  refine le_antisymm ?_ ?_
  · rw [e1, ← hQ]
    exact Matrix.rank_mul_le_right _ _
  · rw [← hQ, e2]
    exact Matrix.rank_mul_le_left _ _

end Two
section k8
private abbrev M16 := Matrix (Fin 16) (Fin 16) ℝ
private abbrev V16 := Fin 16 → ℝ

lemma mext {M M' : M16} (h : ∀ y, M *ᵥ y = M' *ᵥ y) : M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by rw [toLin'_apply, toLin'_apply, h])

lemma gramA {L R N G A : M16} {s n : ℝ} (c : L.transpose * G * L * (L.transpose * G * L * (L.transpose * G * L)) =
      s • (L.transpose * G * L * (L.transpose * G * L)) - n • (L.transpose * G * L)) (NL : N * L = L) (AG : A * G = N) (GA : G * A = N)
    (NA : N * A = A) (AN : A * N = A) (Nt : N.transpose = N) (hR : L * R = N) :
    (L * L.transpose) * G * (L * L.transpose) = s • (L * L.transpose) - n • A := by
  have hR' : R.transpose * L.transpose = N := by rw [← transpose_mul, hR, Nt]
  have LN : L.transpose * N = L.transpose := by
    have := congrArg Matrix.transpose NL
    rwa [transpose_mul, Nt] at this
  have l1 : ∀ X : M16, A * (R.transpose * (L.transpose * (G * X))) = N * X := fun X => by
    rw [← Matrix.mul_assoc R.transpose, hR', ← Matrix.mul_assoc A, AN, ← Matrix.mul_assoc, AG]
  have l2 : G * (L * (R * A)) = N := by rw [← Matrix.mul_assoc L, hR, NA, GA]
  have l3 : ∀ X : M16, N * (L * X) = L * X := fun X => by rw [← Matrix.mul_assoc, NL]
  have k := congrArg (fun M => A * (R.transpose * (M * (R * A)))) c
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, l1, l2, l3, LN] at k
  rw [hR', AN] at k
  simpa only [Matrix.mul_assoc] using k

/-- The bilinear data with two eigenvalues. -/
private structure Dat (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b : ℝ) (p q : ℕ) (P Q : V16 → M16) : Prop where
  ha : a < 0
  hb : 0 < b
  pq : p + q = 8
  hp3 : 3 ≤ p
  hq3 : 3 ≤ q
  hs : ∀ u v, T u v = T v u
  ht : ∀ u v, (T u v).transpose = T u v
  hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v
  h : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ P u * P u = P u ∧
      Q u * Q u = Q u ∧ P u * Q u = 0 ∧ Q u * P u = 0 ∧ (P u).trace = (p : ℝ) ∧ (Q u).trace = (q : ℝ) ∧
      T u u = a • P u + b • Q u ∧ (T u u).mulVec u = 0

namespace Dat
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q)
include D

lemma two {u : V16} (hu : u ⬝ᵥ u = 1) : Two a b (T u u) (P u) (Q u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, h9, -⟩ := D.h u hu
  exact ⟨h1, h2, h3, h4, h5, h6, h9⟩

lemma rP {u : V16} (hu : u ⬝ᵥ u = 1) : (P u).rank = p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := D.h u hu
  have := rank_proj h1 h3
  rw [h7] at this; exact_mod_cast this

lemma rQ {u : V16} (hu : u ⬝ᵥ u = 1) : (Q u).rank = q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := D.h u hu
  have := rank_proj h2 h4
  rw [h8] at this; exact_mod_cast this

omit D in
lemma hTs (r : ℝ) (v : V16) : T (r • v) (r • v) = (r * r) • T v v := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]

omit D in
lemma hnn (r : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) : (r • v) ⬝ᵥ (r • v) = r * r := by
  rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one]

lemma hr : ∀ u, u ≠ 0 → (T u u).rank = 8 := by
  intro u hu
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hu
  rw [hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (D.two hv).rank D.ha.ne D.hb.ne', D.rP hv, D.rQ hv, D.pq]

lemma hcub : ∀ w, T w w * (T w w * T w w) = ((a + b) * (w ⬝ᵥ w)) • (T w w * T w w) - ((a * b) * (w ⬝ᵥ w) ^ 2) • T w w := by
  intro w
  by_cases hw : w = 0
  · subst hw
    simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  rw [hTs, hnn r hv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, (D.two hv).cube]
  module

lemma self0 (v : V16) : T v v *ᵥ v = 0 := by
  by_cases hw : v = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [hTs, smul_mulVec, mulVec_smul, h10, smul_zero, smul_zero]

/-- The polarized kernel identity. -/
lemma bianchi (u y : V16) : (2 : ℝ) • (T u y *ᵥ u) = -(T u u *ᵥ y) := by
  have e1 := D.self0 (u + (1 : ℝ) • y)
  have e2 := D.self0 (u + (-1 : ℝ) • y)
  rw [pencil_expand T D.hs] at e1 e2
  simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, D.self0 u, D.self0 y] at e1 e2
  linear_combination (norm := module) (1 / 2 : ℝ) • e1 - (1 / 2 : ℝ) • e2

omit D in
variable (T) in
/-- The derivative of the Jacobi operator applied to a kernel vector. -/
private def Lm (u : V16) : V16 →ₗ[ℝ] M16 where
  toFun w := Matrix.of fun i j => 2 * (T u (Pi.single j 1) *ᵥ w) i
  map_add' w w' := by ext i j; simp only [of_apply, mulVec_add, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' r w := by ext i j; simp only [of_apply, mulVec_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit D in
lemma Lspec (u w y : V16) : Lm T u w *ᵥ y = (2 : ℝ) • (T u y *ᵥ w) := by
  have e : T u y = ∑ i, y i • T u (Pi.single i 1) := by
    have : y = ∑ j, y j • (Pi.single j 1 : V16) := by funext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul]
  rw [e]
  ext i
  simp only [sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [Lm, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma u0 : u ≠ 0 := by rintro rfl; simp at hu

lemma NA : (P u + Q u) * T u u = T u u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add]

lemma AN : T u u * (P u + Q u) = T u u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add]

lemma AG : T u u * (a⁻¹ • P u + b⁻¹ • Q u) = P u + Q u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ D.ha.ne, mul_inv_cancel₀ D.hb.ne', inv_mul_cancel₀ D.ha.ne, inv_mul_cancel₀ D.hb.ne', one_smul]

lemma GA : (a⁻¹ • P u + b⁻¹ • Q u) * T u u = P u + Q u := by
  have t := D.two hu
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.o12, t.o21, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ D.ha.ne, mul_inv_cancel₀ D.hb.ne', inv_mul_cancel₀ D.ha.ne, inv_mul_cancel₀ D.hb.ne', one_smul]

lemma Nt : (P u + Q u).transpose = P u + Q u := by
  rw [transpose_add, (D.two hu).s1, (D.two hu).s2]

lemma NN : (P u + Q u) * (P u + Q u) = P u + Q u := by
  have t := D.two hu
  simp only [Matrix.add_mul, Matrix.mul_add, t.i1, t.i2, t.o12, t.o21, add_zero, zero_add]

variable {w : V16} (hw : T u u *ᵥ w = 0)
include hw

lemma NL : (P u + Q u) * Lm T u w = Lm T u w := by
  refine mext fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  rw [← mulVec_mulVec, Lspec, ← hx, mulVec_smul, mulVec_mulVec, D.NA hu]

lemma TL : T w w = (Lm T u w).transpose * (a⁻¹ • P u + b⁻¹ • Q u) * Lm T u w := by
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u := ⟨_, rfl⟩
  have Gt : G.transpose = G := by rw [hG, transpose_add, transpose_smul, transpose_smul, (D.two hu).s1, (D.two hu).s2]
  rw [← hG]
  refine eq_of_quad (D.ht w w) (by simp only [transpose_mul, transpose_transpose, Gt, Matrix.mul_assoc]) fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  obtain ⟨z, hz⟩ := second_order T D.hs 8 D.hr (D.u0 hu) hw y (z := (2 : ℝ) • x) (by rw [mulVec_smul, hx])
  have h1 := congrArg (fun v => v ⬝ᵥ w) hz
  simp only [sub_dotProduct, smul_dotProduct, mulVec_smul] at h1
  rw [sym_dot (D.ht u u), hw, dotProduct_zero, sym_dot (D.ht u y), ← hx] at h1
  have h2 : ((Lm T u w).transpose * G * Lm T u w) *ᵥ y ⬝ᵥ y = 4 * (x ⬝ᵥ T u u *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, Lspec, ← hx, mulVec_smul, mulVec_mulVec, hG, D.GA hu,
      smul_dotProduct, dotProduct_smul, sym_dot (D.Nt hu), mulVec_mulVec, D.NA hu, smul_eq_mul, smul_eq_mul]
    ring
  rw [h2, D.hp]
  simp only [smul_eq_mul] at h1
  linarith

lemma Rinv (w0 : w ≠ 0) : ∃ R : M16, Lm T u w * R = P u + Q u := by
  have r1 : 8 ≤ (Lm T u w).rank := by
    rw [← D.hr w w0, D.TL hu hw]; exact Matrix.rank_mul_le_right _ _
  have r2 : (P u + Q u).rank ≤ 8 := by
    rw [← D.hr u (D.u0 hu), ← D.AG hu]; exact Matrix.rank_mul_le_left _ _
  have h1 : LinearMap.range (Lm T u w).mulVecLin ≤ LinearMap.range (P u + Q u).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Lm T u w *ᵥ v, by simp only [mulVecLin_apply]; rw [mulVec_mulVec, D.NL hu hw]⟩
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (r2.trans r1)
  have h4 : ∀ j, ∃ r, Lm T u w *ᵥ r = (P u + Q u) *ᵥ (Pi.single j 1) := fun j => by
    have : (P u + Q u) *ᵥ (Pi.single j 1) ∈ LinearMap.range (Lm T u w).mulVecLin := by rw [h3]; exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩
  choose r hr using h4
  refine ⟨Matrix.of fun i j => r j i, ?_⟩
  ext i j
  have := congrFun (hr j) i
  rw [mulVec_single_one] at this
  exact this

/-- The quadratic relation of the Gram matrix. -/
lemma gram : (Lm T u w * (Lm T u w).transpose) * (a⁻¹ • P u + b⁻¹ • Q u) * (Lm T u w * (Lm T u w).transpose) =
    ((a + b) * (w ⬝ᵥ w)) • (Lm T u w * (Lm T u w).transpose) - ((a * b) * (w ⬝ᵥ w) ^ 2) • T u u := by
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨R, hR⟩ := D.Rinv hu hw w0
  have c := D.hcub w
  rw [D.TL hu hw] at c
  exact gramA c (D.NL hu hw) (D.AG hu) (D.GA hu) (D.NA hu) (D.AN hu) (D.Nt hu) hR
end Dat
end k8
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
section n1

/-- Extension of the bilinear operator to a commutative algebra. -/
private def TR (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (R : Type) [CommRing R] [Algebra ℝ R] :
    (Fin 16 → R) →ₗ[R] (Fin 16 → R) →ₗ[R] Matrix (Fin 16) (Fin 16) R :=
  LinearMap.mk₂ R (fun u v => Matrix.of fun l m => ∑ i, ∑ k, (u i * v k) * algebraMap ℝ R (T (Pi.single i 1) (Pi.single k 1) l m))
    (fun u u' v => by ext l m; simp only [of_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v => by ext l m; simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun u v v' => by ext l m; simp only [of_apply, Matrix.add_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v => by
      ext l m; simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring)

variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

lemma TRa (R : Type) [CommRing R] [Algebra ℝ R] (u v : Fin 16 → R) (l m) :
    TR T R u v l m = ∑ i, ∑ k, (u i * v k) * algebraMap ℝ R (T (Pi.single i 1) (Pi.single k 1) l m) := rfl

lemma TRn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) (l m) :
    φ (TR T R u v l m) = TR T S (φ ∘ u) (φ ∘ v) l m := by
  simp only [TRa, map_sum, map_mul, AlgHom.commutes, Function.comp_apply]

lemma TRr (u v : V16) : TR T ℝ u v = T u v := by
  ext l m
  have e : ∀ y : V16, y = ∑ j, y j • (Pi.single j 1 : V16) := fun y => by funext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [e u, e v]
  simp only [TRa, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- A polynomial identity extends from the reals to the complex numbers. -/
lemma trans {ι : Type} (f : ∀ (R : Type) [CommRing R] [Algebra ℝ R], (ι → R) → R)
    (nat : ∀ (R S : Type) [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (x : ι → R), φ (f R x) = f S (φ ∘ x))
    (h : ∀ x : ι → ℝ, f ℝ x = 0) (z : ι → ℂ) : f ℂ z = 0 := by
  have h0 : f (MvPolynomial ι ℝ) MvPolynomial.X = 0 := by
    refine MvPolynomial.funext fun x => ?_
    have := nat (MvPolynomial ι ℝ) ℝ (MvPolynomial.aeval x) MvPolynomial.X
    rw [show (MvPolynomial.aeval x : MvPolynomial ι ℝ →ₐ[ℝ] ℝ) ∘ MvPolynomial.X = x from funext fun i => MvPolynomial.aeval_X x i, h] at this
    rw [map_zero]; exact this
  have := nat (MvPolynomial ι ℝ) ℂ (MvPolynomial.aeval z) MvPolynomial.X
  rw [show (MvPolynomial.aeval z : MvPolynomial ι ℝ →ₐ[ℝ] ℂ) ∘ MvPolynomial.X = z from funext fun i => MvPolynomial.aeval_X z i, h0, map_zero] at this
  exact this.symm

private abbrev VC := Fin 16 → ℂ
private abbrev MC := Matrix (Fin 16) (Fin 16) ℂ

/-- The complex extension with the facts that are used on the null cone. -/
private structure CD (TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC) (a b : ℂ) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  hs : ∀ u v, TC u v = TC v u
  ht : ∀ u v, (TC u v).transpose = TC u v
  hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v
  cub : ∀ u, TC u u * (TC u u * TC u u) = ((a + b) * (u ⬝ᵥ u)) • (TC u u * TC u u) - ((a * b) * (u ⬝ᵥ u) ^ 2) • TC u u
  rk : ∀ u, (TC u u).rank ≤ 8
  rg : ∀ u w, u ⬝ᵥ u = 1 → w ⬝ᵥ w = 0 → TC u u *ᵥ w = 0 → TC w w * TC w w = 0
  ea : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - a • 1).rank
  eb : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - b • 1).rank

lemma minor9 (N : MC) (h : 9 ≤ N.rank) :
    ∃ (L : Matrix (Fin 9) (Fin 16) ℂ) (Q : Matrix (Fin 16) (Fin 9) ℂ), (L * N * Q).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := LinearMap.range N.mulVecLin) h
  choose r hr using fun i => (f i).2
  let Q : Matrix (Fin 16) (Fin 9) ℂ := Matrix.of fun j i => r i j
  have hc : (N * Q).col = fun i => ((f i : LinearMap.range N.mulVecLin) : Fin 16 → ℂ) := by
    ext i a
    rw [← hr i]; rfl
  have li : LinearIndependent ℂ (N * Q).col := by
    rw [hc]
    exact hf.map' (LinearMap.range N.mulVecLin).subtype (Submodule.ker_subtype _)
  have inj : Function.Injective (N * Q).mulVecLin := Matrix.mulVec_injective_iff.2 li
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (N * Q).mulVecLin (LinearMap.ker_eq_bot.2 inj)
  refine ⟨LinearMap.toMatrix' g, Q, ?_⟩
  have : LinearMap.toMatrix' g * N * Q = 1 := by
    rw [Matrix.mul_assoc]
    have := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
    rw [← this]; congr 1
    exact (LinearMap.toMatrix'_toLin' (N * Q)).symm
  rw [this, det_one]; exact one_ne_zero

/-- The rank of an idempotent complex matrix is its trace. -/
lemma rk_idem {E : MC} (h : E * E = E) {p : ℕ} (ht : E.trace = (p : ℂ)) : E.rank = p := by
  have hi : IsIdempotentElem (Matrix.toLin' E) := by
    show Matrix.toLin' E * Matrix.toLin' E = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.trace_toLin'_eq, ht] at this
  exact_mod_cast this.symm

/-- Lower bound of the rank after a shift by an eigenvalue. -/
lemma shift_rank {A : MC} {a b : ℂ} (a0 : a ≠ 0) (ab : a - b ≠ 0) (hc : A * (A * A) = (a + b) • (A * A) - (a * b) • A) {p : ℕ} (hp : p ≤ 5)
    (ht : ((a * (a - b))⁻¹ • (A * A - b • A)).trace = (p : ℂ)) : 11 ≤ (A - a • 1).rank := by
  obtain ⟨E, hE⟩ : ∃ E, E = (a * (a - b))⁻¹ • (A * A - b • A) := ⟨_, rfl⟩
  have h4 : A * (A * (A * A)) = (a + b) • ((a + b) • (A * A) - (a * b) • A) - (a * b) • (A * A) := by
    rw [hc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hc]
  have hi : E * E = E := by
    rw [hE]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, h4, hc]
    match_scalars <;> field_simp <;> ring
  rw [← hE] at ht
  have r1 := rk_idem hi ht
  have k : (1 : MC) - E = (A - a • 1) * ((-(a * (a - b))⁻¹) • A + (b / (a * (a - b)) - (a - b)⁻¹) • 1) := by
    rw [hE]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    match_scalars <;> field_simp <;> ring
  have r2 : (1 : MC).rank ≤ ((1 : MC) - E).rank + E.rank := by
    conv_lhs => rw [show (1 : MC) = (1 - E) + E by abel]
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Matrix.rank_one, Fintype.card_fin, r1, k] at r2
  have := Matrix.rank_mul_le_left (A - a • 1) ((-(a * (a - b))⁻¹) • A + (b / (a * (a - b)) - (a - b)⁻¹) • 1)
  omega
end n1
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section n2
/-- Limits of values stay in the range of the limit matrix when the rank does not jump up. -/
lemma lim_rangeC {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℂ) (y : ℝ → Fin n → ℂ)
    (hA : Continuous A) (hy : Continuous y)
    (hr : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (A t).rank ≤ (A 0).rank)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ x, (A t).mulVec x = y t) : ∃ x, (A 0).mulVec x = y 0 := by
  by_contra hno
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin ((A 0).rank + 1) → (Fin n → ℂ) :=
    fun t => Fin.cons (y t) (fun i => (A t).mulVec (c i))
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [f] using hy
    · simpa [f] using hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℂ (f 0) := by
    have hb : (fun i => (A 0).mulVec (c i)) = fun i => ((b i : _) : Fin n → ℂ) := by
      funext i
      exact hc i
    refine linearIndependent_finCons.2 ⟨?_, ?_⟩
    · rw [hb]
      exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    · intro hm
      have : Submodule.span ℂ (Set.range fun i => (A 0).mulVec (c i)) ≤
          LinearMap.range (A 0).mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨c i, rfl⟩
      obtain ⟨x, hx⟩ := this hm
      exact hno ⟨x, hx⟩
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℂ (f t) :=
    (hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2, x, h3⟩ := (hev.and (hr.and hx)).exists
  have h4 : Submodule.span ℂ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨x, h3⟩
    · exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  rw [finrank_span_eq_card h1, Fintype.card_fin] at h5
  have : (A t).rank = Module.finrank ℂ (LinearMap.range (A t).mulVecLin) := rfl
  omega

/-- The rank is lower semicontinuous. -/
lemma rank_lowerC {n p : ℕ} (A : ℝ → Matrix (Fin n) (Fin p) ℂ) (hA : Continuous A) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A 0).rank ≤ (A t).rank := by
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (A 0).mulVecLin) (rfl : _ = (A 0).rank)
  choose c hc using fun i => LinearMap.mem_range.1 (b i).2
  let f : ℝ → Fin (A 0).rank → (Fin n → ℂ) := fun t i => (A t).mulVec (c i)
  have hf : Continuous f := continuous_pi fun i => hA.matrix_mulVec continuous_const
  have h0 : LinearIndependent ℂ (f 0) := by
    have hb : f 0 = fun i => ((b i : _) : Fin n → ℂ) := by
      funext i
      exact hc i
    rw [hb]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  filter_upwards [hf.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)]
    with t h1
  have h4 : Submodule.span ℂ (Set.range (f t)) ≤ LinearMap.range (A t).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, rfl⟩
  have h5 := Submodule.finrank_mono h4
  have h1' : LinearIndependent ℂ (f t) := h1
  rw [finrank_span_eq_card h1', Fintype.card_fin] at h5
  exact h5

private abbrev WC := Fin 16 → ℂ
private abbrev NC := Matrix (Fin 16) (Fin 16) ℂ

lemma sdC {A : NC} (hA : A.transpose = A) (x y : WC) : A *ᵥ x ⬝ᵥ y = x ⬝ᵥ A *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA]

lemma rn (A : NC) : A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 16 := by
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rwa [Module.finrank_fin_fun] at this

/-- An isotropic kernel of dimension at least eight makes the square zero. -/
lemma iso_sq {A : NC} (hA : A.transpose = A) (hr : A.rank ≤ 8) (h : ∀ x, A *ᵥ x = 0 → x ⬝ᵥ x = 0) : A * A = 0 := by
  have h2 : ∀ x y, A *ᵥ x = 0 → A *ᵥ y = 0 → x ⬝ᵥ y = 0 := fun x y hx hy => by
    have := h (x + y) (by rw [mulVec_add, hx, hy, add_zero])
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h x hx, h y hy, dotProduct_comm y x] at this
    linear_combination (1 / 2 : ℂ) * this
  obtain ⟨N, hN⟩ : ∃ N : NC, LinearMap.range N.mulVecLin = LinearMap.ker A.mulVecLin := by
    obtain ⟨f, hf⟩ := (LinearMap.ker A.mulVecLin).exists_isCompl
    refine ⟨LinearMap.toMatrix' ((LinearMap.ker A.mulVecLin).subtype ∘ₗ Submodule.linearProjOfIsCompl _ f hf), ?_⟩
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    refine le_antisymm ?_ fun v hv => ⟨v, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact Subtype.property _
    · have := Submodule.linearProjOfIsCompl_apply_left hf ⟨v, hv⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      exact congrArg Subtype.val this
  have rN : N.rank = Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by rw [← hN]; rfl
  have r1 := rn A
  have r2 := rn N.transpose
  rw [Matrix.rank_transpose] at r2
  have ker : ∀ v, A *ᵥ (N *ᵥ v) = 0 := fun v => by
    have : N *ᵥ v ∈ LinearMap.ker A.mulVecLin := by rw [← hN]; exact ⟨v, rfl⟩
    exact this
  have o : ∀ z, (∀ v, N *ᵥ v ⬝ᵥ z = 0) → z ∈ LinearMap.ker N.transpose.mulVecLin := fun z hz => by
    show N.transpose *ᵥ z = 0
    refine dotProduct_eq_zero _ fun v => ?_
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]; exact hz v
  have i1 : LinearMap.range A.mulVecLin ≤ LinearMap.ker N.transpose.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine o _ fun v => ?_
    show N *ᵥ v ⬝ᵥ A *ᵥ x = 0
    rw [← sdC hA, ker, zero_dotProduct]
  have e1 := Submodule.eq_of_le_of_finrank_le i1 (by show _ ≤ A.rank; omega)
  have i2 : LinearMap.range N.mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [e1]
    rintro _ ⟨x, rfl⟩
    exact o _ fun v => h2 _ _ (ker v) (ker x)
  have e2 := Submodule.eq_of_le_of_finrank_le i2 (by show A.rank ≤ N.rank; omega)
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
  have : A *ᵥ v ∈ LinearMap.ker A.mulVecLin := by rw [← hN, e2]; exact ⟨v, rfl⟩
  exact this

variable {TC : WC →ₗ[ℂ] WC →ₗ[ℂ] NC}

/-- The expansion of the Jacobi operator along a curve of degree two. -/
lemma cexp (hs : ∀ u v, TC u v = TC v u) (w y z : WC) (t : ℂ) : TC (w + t • y + (t * t) • z) (w + t • y + (t * t) • z) =
    TC w w + (2 * t) • TC w y + (t * t) • (TC y y + (2 : ℂ) • TC w z) + (2 * (t * t * t)) • TC y z + (t * t * t * t) • TC z z := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs y w, hs z w, hs z y]
  module

/-- First and second order on the null cone at a vector of maximal rank. -/
lemma cone2 (hs : ∀ u v, TC u v = TC v u) (ht : ∀ u v, (TC u v).transpose = TC u v) (hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v)
    {w : WC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) {u : WC} (hu : TC w w *ᵥ u = 0) {y z : WC}
    (hwy : w ⬝ᵥ y = 0) (hyz : y ⬝ᵥ z = 0) (hzz : z ⬝ᵥ z = 0) (hq : y ⬝ᵥ y + 2 * (w ⬝ᵥ z) = 0) :
    ∃ x, TC w w *ᵥ x = (2 : ℂ) • (TC w y *ᵥ u) ∧ TC u u *ᵥ y ⬝ᵥ y + 2 * (TC u u *ᵥ w ⬝ᵥ z) = x ⬝ᵥ TC w w *ᵥ x := by
  let γ : ℝ → WC := fun t => w + (t : ℂ) • y + ((t : ℂ) * t) • z
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, hwy, hyz, hzz, dotProduct_comm y w, dotProduct_comm z w, dotProduct_comm z y,
      smul_eq_mul]
    linear_combination ((t : ℂ) * t) * hq
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by
    simp only [γ, cexp hs]
    fun_prop
  have A0 : TC (γ 0) (γ 0) = TC w w := by simp [γ]
  have rkk : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (TC (γ t) (γ t)).rank ≤ (TC (γ 0) (γ 0)).rank := Eventually.of_forall fun t => by rw [A0]; exact hmax _ (g0 t)
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨x, hx⟩ := lim_rangeC (fun t => TC (γ t) (γ t)) (fun t => (2 : ℂ) • (TC w y *ᵥ u) + (t : ℂ) • ((TC y y + (2 : ℂ) • TC w z) *ᵥ u) +
      (2 * ((t : ℂ) * t)) • (TC y z *ᵥ u) + ((t : ℂ) * t * t) • (TC z z *ᵥ u)) hc (by fun_prop) rkk (by
    filter_upwards [ev] with t ht0
    have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    refine ⟨(t : ℂ)⁻¹ • u, ?_⟩
    simp only [γ, cexp hs, mulVec_smul, add_mulVec, smul_mulVec, hu]
    match_scalars <;> field_simp)
  simp only [A0, Complex.ofReal_zero, zero_smul, mul_zero, zero_mul, add_zero] at hx
  obtain ⟨x', hx'⟩ := lim_rangeC (fun t => TC (γ t) (γ t)) (fun t => (TC y y + (2 : ℂ) • TC w z) *ᵥ u +
      (2 * (t : ℂ)) • (TC y z *ᵥ u) + ((t : ℂ) * t) • (TC z z *ᵥ u) - ((2 : ℂ) • (TC w y *ᵥ x) + (t : ℂ) • ((TC y y + (2 : ℂ) • TC w z) *ᵥ x) +
      (2 * ((t : ℂ) * t)) • (TC y z *ᵥ x) + ((t : ℂ) * t * t) • (TC z z *ᵥ x))) hc (by fun_prop) rkk (by
    filter_upwards [ev] with t ht0
    have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    refine ⟨((t : ℂ)⁻¹ * (t : ℂ)⁻¹) • u - (t : ℂ)⁻¹ • x, ?_⟩
    simp only [γ, cexp hs, mulVec_sub, mulVec_smul, add_mulVec, smul_mulVec, hu, hx]
    match_scalars <;> field_simp <;> ring)
  simp only [A0, Complex.ofReal_zero, zero_smul, mul_zero, zero_mul, add_zero] at hx'
  refine ⟨x, hx, ?_⟩
  have k := congrArg (fun v => v ⬝ᵥ u) hx'
  simp only [sub_dotProduct, add_mulVec, add_dotProduct, smul_mulVec, smul_dotProduct, smul_eq_mul] at k
  rw [sdC (ht w w), hu, dotProduct_zero, hp y y, hp w z, sdC (ht w y) x u] at k
  have k2 : x ⬝ᵥ TC w w *ᵥ x = 2 * (x ⬝ᵥ TC w y *ᵥ u) := by rw [hx, dotProduct_smul, smul_eq_mul]
  rw [k2]
  linear_combination -k
end n2
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
section n3
private abbrev R16 := MvPolynomial (Fin 16) ℝ
private noncomputable def q16 : R16 := ∑ i, MvPolynomial.X i * MvPolynomial.X i
private noncomputable def d15 : MvPolynomial (Fin 15) ℝ := ∑ i, MvPolynomial.X i * MvPolynomial.X i

/-- A real polynomial that vanishes at the complex null vectors is a multiple of the squared norm. -/
lemma null_dvd (p : R16) (h : ∀ z : Fin 16 → ℂ, z ⬝ᵥ z = 0 → MvPolynomial.aeval z p = 0) : ∃ c, p = q16 * c := by
  let e := MvPolynomial.finSuccEquiv ℝ 15
  let g : Polynomial (MvPolynomial (Fin 15) ℝ) := Polynomial.X ^ 2 + Polynomial.C d15
  have hg : g.Monic := Polynomial.monic_X_pow_add_C _ two_ne_zero
  have hq : e q16 = g := by
    simp only [q16, Fin.sum_univ_succ (n := 15), map_add, map_mul, map_sum, e, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, g, d15, sq]
  let ψ : (Fin 15 → ℝ) → Polynomial (MvPolynomial (Fin 15) ℝ) →+* ℂ := fun x =>
    Polynomial.eval₂RingHom (Complex.ofRealHom.comp (MvPolynomial.eval x)) (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ))
  have hψ : ∀ x r, ψ x (e r) = MvPolynomial.aeval (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) r := by
    intro x r
    have : (ψ x).comp e.toAlgHom.toRingHom = (MvPolynomial.aeval (R := ℝ) (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · have h1 : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := e.commutes r
        change ψ x (e (MvPolynomial.C r)) = MvPolynomial.aeval _ (MvPolynomial.C r)
        rw [h1]
        simp [ψ, MvPolynomial.algHom_C]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [ψ, e, MvPolynomial.finSuccEquiv_X_zero]
        · simp [ψ, e, MvPolynomial.finSuccEquiv_X_succ]
    exact DFunLike.congr_fun this r
  have nul : ∀ x : Fin 15 → ℝ, (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) ⬝ᵥ
      (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) = 0 := by
    intro x
    have hs : Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) = x ⬝ᵥ x := Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have hs' : ((Real.sqrt (x ⬝ᵥ x) : ℝ) : ℂ) * (Real.sqrt (x ⬝ᵥ x) : ℝ) = ∑ i, (x i : ℂ) * x i := by
      rw [← Complex.ofReal_mul, hs]; simp [dotProduct]
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hs']
    linear_combination ((Real.sqrt (x ⬝ᵥ x) : ℝ) : ℂ) * (Real.sqrt (x ⬝ᵥ x) : ℝ) * Complex.I_mul_I
  have hd := Polynomial.modByMonic_add_div (e p) g
  obtain ⟨r, hr⟩ : ∃ r, r = e p %ₘ g := ⟨_, rfl⟩
  rw [← hr] at hd
  have hdeg : r.natDegree < 2 := by
    rw [hr]
    have := Polynomial.natDegree_modByMonic_lt (e p) hg (by
      intro h1
      have := congrArg Polynomial.natDegree h1
      simp [g] at this)
    simpa [g] using this
  have hr0 : ∀ x, ψ x r = 0 := by
    intro x
    have h1 := congrArg (ψ x) hd
    rw [map_add, map_mul, hψ x p, h _ (nul x), ← hq, hψ] at h1
    have : MvPolynomial.aeval (Fin.cons (Complex.I * (Real.sqrt (x ⬝ᵥ x) : ℝ)) fun i => (x i : ℂ) : Fin 16 → ℂ) q16 = 0 := by
      rw [← nul x]; simp only [q16, map_sum, map_mul, MvPolynomial.aeval_X, dotProduct]
    rw [this, zero_mul, add_zero] at h1
    exact h1
  have hr1 : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    conv_lhs => rw [Polynomial.as_sum_range' r 2 hdeg]
    simp [Finset.sum_range_succ, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hr2 : ∀ x, MvPolynomial.eval x (r.coeff 0) = 0 ∧ MvPolynomial.eval x (r.coeff 1) * Real.sqrt (x ⬝ᵥ x) = 0 := by
    intro x
    have h1 := hr0 x
    rw [hr1] at h1
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe] at h1
    have a1 := congrArg Complex.re h1
    have a2 := congrArg Complex.im h1
    simp at a1 a2
    refine ⟨a1, ?_⟩
    rcases a2 with a2 | a2
    · rw [a2, zero_mul]
    · rw [a2, mul_zero]
  have k0 : r.coeff 0 = 0 := MvPolynomial.funext fun x => by rw [(hr2 x).1, map_zero]
  have k1 : r.coeff 1 = 0 := by
    have : r.coeff 1 * d15 = 0 := MvPolynomial.funext fun x => by
      have nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have nm := Real.mul_self_sqrt nn
      have ed : MvPolynomial.eval x d15 = x ⬝ᵥ x := by simp [d15, dotProduct]
      rw [map_mul, map_zero, ed]
      linear_combination (-(MvPolynomial.eval x (r.coeff 1))) * nm + Real.sqrt (x ⬝ᵥ x) * (hr2 x).2
    refine (mul_eq_zero.1 this).resolve_right fun h0 => ?_
    have := congrArg (MvPolynomial.eval fun _ => (1 : ℝ)) h0
    simp [d15] at this
  rw [k0, k1, map_zero, zero_mul, add_zero] at hr1
  refine ⟨e.symm (e p /ₘ g), e.injective ?_⟩
  rw [map_mul, hq, AlgEquiv.apply_symm_apply]
  rw [hr1, zero_add] at hd
  exact hd.symm

/-- Exact division by the squared norm. -/
lemma quartic (p c : MvPolynomial (Fin 16) ℝ) (h : p = q16 * c)
    (h4 : ∀ (r : ℝ) u, MvPolynomial.eval (r • u) p = r ^ 4 * MvPolynomial.eval u p) :
    ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u,
      MvPolynomial.eval u p = (u ⬝ᵥ u) * ∑ j, ∑ k, u j * u k * B j k := by
  have hq : ∀ u : Fin 16 → ℝ, MvPolynomial.eval u q16 = u ⬝ᵥ u := by
    intro u
    simp [q16, dotProduct]
  obtain ⟨B, hB⟩ := deg_two (MvPolynomial.homogeneousComponent 2 c)
    (MvPolynomial.homogeneousComponent_isHomogeneous 2 c)
  refine ⟨B, fun u => ?_⟩
  rw [h, map_mul, hq, ← hB]
  by_cases hu : u ⬝ᵥ u = 0
  · rw [hu, zero_mul, zero_mul]
  congr 1
  have hc : ∀ r : ℝ, r ≠ 0 → MvPolynomial.eval (r • u) c = r ^ 2 * MvPolynomial.eval u c := by
    intro r hr
    have h1 := h4 r u
    rw [h, map_mul, map_mul, hq, hq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr hr) hu) ?_
    linear_combination h1
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (c.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval u (MvPolynomial.homogeneousComponent i c)) * Polynomial.X ^ i
  have hP : P = Polynomial.C (MvPolynomial.eval u c) * Polynomial.X ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : ℝ)).infinite_compl.mono fun r hr => ?_)
    have hr0 : r ≠ 0 := hr
    show P.eval r = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm, ← hc r hr0]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent c]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    exact (hom_eval (MvPolynomial.homogeneousComponent_isHomogeneous i c) r u).symm
  have h2 := congrArg (fun Q : Polynomial ℝ => Q.coeff 2) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    if_true, mul_one] at h2
  rw [← h2]
  by_cases hd : 2 ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem 2 hd]
    · simp
    · intro i _ hi
      rw [if_neg (Ne.symm hi), mul_zero]
  · rw [Finset.sum_eq_zero, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    · simpa using hd
    · intro i hi
      rw [if_neg, mul_zero]
      rintro rfl
      exact hd hi

end n3
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
open scoped ComplexOrder
section n4

/-- A vector orthogonal to a hyperbolic complement. -/
lemma dec {v w z : VC} (hw : w ⬝ᵥ w = 0) (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) (h : ∀ y, w ⬝ᵥ y = 0 → z ⬝ᵥ y = 0 → v ⬝ᵥ y = 0) (hv : v ⬝ᵥ w = 0) :
    v = ((v ⬝ᵥ z) / (w ⬝ᵥ z)) • w := by
  refine sub_eq_zero.1 (dotProduct_eq_zero _ fun y => ?_)
  have hzw : z ⬝ᵥ w = w ⬝ᵥ z := dotProduct_comm _ _
  have k := h (y - ((z ⬝ᵥ y) / (w ⬝ᵥ z)) • w - ((w ⬝ᵥ y) / (w ⬝ᵥ z)) • z)
    (by simp only [dotProduct_sub, dotProduct_smul, hw, smul_eq_mul]; field_simp; ring)
    (by simp only [dotProduct_sub, dotProduct_smul, hz, hzw, smul_eq_mul]; field_simp; ring)
  simp only [dotProduct_sub, dotProduct_smul, hv, smul_eq_mul, mul_zero, sub_zero] at k
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination k

lemma two_ker (w z : VC) : 14 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.of ![w, z]).mulVecLin) := by
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.of ![w, z]).mulVecLin
  rw [Module.finrank_fin_fun] at this
  have h2 : (Matrix.of ![w, z]).rank ≤ 2 := Matrix.rank_le_height _
  have h3 : Module.finrank ℂ (LinearMap.range (Matrix.of ![w, z]).mulVecLin) = (Matrix.of ![w, z]).rank := rfl
  omega

lemma mem_two {w z y : VC} : y ∈ LinearMap.ker (Matrix.of ![w, z]).mulVecLin ↔ w ⬝ᵥ y = 0 ∧ z ⬝ᵥ y = 0 := by
  constructor
  · intro h
    have h' : (Matrix.of ![w, z]) *ᵥ y = 0 := h
    exact ⟨congrFun h' 0, congrFun h' 1⟩
  · rintro ⟨h1, h2⟩
    show (Matrix.of ![w, z]) *ᵥ y = 0
    ext i
    fin_cases i
    · exact h1
    · exact h2

namespace CD
variable {TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC} {a b : ℂ} (C : CD TC a b)
include C

/-- The eigenvalue of w under the operator at u cannot be a nonzero eigenvalue. -/
lemma nope {w u z : VC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) (hu1 : u ⬝ᵥ u = 1) (hu : TC w w *ᵥ u = 0)
    (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) {μ : ℂ} (m0 : μ ≠ 0) (m1 : 2 * μ - a - b ≠ 0) (m2 : μ * (a + b - μ) = a * b) (hμ : TC u u *ᵥ w = μ • w)
    (hr : 11 ≤ (TC u u - μ • 1).rank) : False := by
  let W := LinearMap.ker (Matrix.of ![w, z]).mulVecLin
  let M : VC →ₗ[ℂ] VC :=
    { toFun := fun y => (2 : ℂ) • (TC w y *ᵥ u)
      map_add' := fun y y' => by rw [map_add, add_mulVec, smul_add]
      map_smul' := fun c y => by rw [map_smul, smul_mulVec, smul_comm]; rfl }
  have hx : ∀ y ∈ W, ∃ x, TC w w *ᵥ x = M y ∧ TC u u *ᵥ y ⬝ᵥ y - μ * (y ⬝ᵥ y) = x ⬝ᵥ TC w w *ᵥ x := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    obtain ⟨x, h1, h2⟩ := cone2 C.hs C.ht C.hp hw hmax hu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
      (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, hz, smul_zero, smul_zero])
      (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
    refine ⟨x, h1, ?_⟩
    rw [← h2, hμ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp; ring
  let g : W →ₗ[ℂ] LinearMap.range (TC w w).mulVecLin := (M ∘ₗ W.subtype).codRestrict _ fun y => by
    obtain ⟨x, h1, -⟩ := hx y y.2
    exact ⟨x, h1⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℂ (LinearMap.range g) ≤ (TC w w).rank := Submodule.finrank_le _
  have d3 := C.rk w
  have d4 : 14 ≤ Module.finrank ℂ W := two_ker w z
  have d5 : (LinearMap.ker g).map W.subtype ≤ LinearMap.ker (TC u u - μ • 1).mulVecLin := by
    rintro _ ⟨⟨y, hy⟩, hy0, rfl⟩
    have My : M y = 0 := congrArg Subtype.val (show g ⟨y, hy⟩ = 0 from hy0)
    show (TC u u - μ • 1) *ᵥ y = 0
    obtain ⟨x0, k1, k2⟩ := hx y hy
    rw [k1, My, dotProduct_zero] at k2
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    have St : ∀ x y : VC, TC u u *ᵥ x ⬝ᵥ y = x ⬝ᵥ TC u u *ᵥ y := sdC (C.ht u u)
    have o : ∀ y', w ⬝ᵥ y' = 0 → z ⬝ᵥ y' = 0 → ((TC u u - μ • 1) *ᵥ y) ⬝ᵥ y' = 0 := by
      intro y' h1 h2
      have hy' : y' ∈ W := mem_two.2 ⟨h1, h2⟩
      obtain ⟨x1, l1, l2⟩ := hx y' hy'
      obtain ⟨x2, l3, l4⟩ := hx (y + y') (W.add_mem hy hy')
      have e : TC w w *ᵥ x2 = TC w w *ᵥ x1 := by rw [l3, map_add, My, zero_add, l1]
      have e2 : x2 ⬝ᵥ TC w w *ᵥ x2 = x1 ⬝ᵥ TC w w *ᵥ x1 := by
        rw [e, ← sdC (C.ht w w), e, dotProduct_comm]
      rw [e2, ← l2] at l4
      simp only [mulVec_add, add_dotProduct, dotProduct_add] at l4
      rw [show TC u u *ᵥ y' ⬝ᵥ y = TC u u *ᵥ y ⬝ᵥ y' by rw [St, dotProduct_comm], dotProduct_comm y' y] at l4
      simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * l4 - (1 / 2 : ℂ) * k2
    obtain ⟨d, hd'⟩ : ∃ d, d = (TC u u - μ • 1) *ᵥ y := ⟨_, rfl⟩
    rw [← hd'] at o ⊢
    have dd : d = TC u u *ᵥ y - μ • y := by rw [hd', sub_mulVec, smul_mulVec, one_mulVec]
    have dw : d ⬝ᵥ w = 0 := by
      rw [dd, sub_dotProduct, St, hμ, dotProduct_smul, smul_dotProduct, sub_self]
    have e := dec hw hz hd o dw
    have Ad : TC u u *ᵥ d = μ • d := by rw [e, mulVec_smul, hμ, smul_comm]
    have cb := congrArg (fun Q => Q *ᵥ y) (C.cub u)
    simp only [hu1, mul_one, one_pow, sub_mulVec, smul_mulVec, ← mulVec_mulVec] at cb
    have a1 : TC u u *ᵥ y = d + μ • y := by rw [dd]; abel
    simp only [a1, mulVec_add, mulVec_smul, Ad] at cb
    have : (μ * (2 * μ - a - b)) • d = 0 := by
      have m2' := congrArg (fun c => c • d) m2
      have m3 := congrArg (fun c => (c * μ) • y) m2
      linear_combination (norm := module) cb + m2' + m3
    exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero m0 m1)
  have d6 := Submodule.finrank_mono d5
  rw [Submodule.finrank_map_subtype_eq] at d6
  have d7 := rn (TC u u - μ • 1)
  omega

lemma max_case (hab : a ≠ b) {w : VC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) : TC w w * TC w w = 0 := by
  by_cases hiso : ∀ x, TC w w *ᵥ x = 0 → x ⬝ᵥ x = 0
  · exact iso_sq (C.ht w w) (C.rk w) hiso
  push Not at hiso
  obtain ⟨x, hx, hxx⟩ := hiso
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ⬝ᵥ x) (n := 2) (by norm_num)
  have s0 : s ≠ 0 := by rintro rfl; exact hxx (by rw [← hs]; simp)
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ • x := ⟨_, rfl⟩
  have u1 : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, ← hs, smul_eq_mul, smul_eq_mul]; field_simp
  have wu : TC w w *ᵥ u = 0 := by rw [hu, mulVec_smul, hx, smul_zero]
  obtain ⟨z, hz⟩ : ∃ z : VC, z = star w := ⟨_, rfl⟩
  have zz : z ⬝ᵥ z = 0 := by
    have := congrArg star hw
    rw [star_zero] at this
    rw [hz, ← this]; simp [dotProduct]
  have hd : w ⬝ᵥ z ≠ 0 := by
    rw [hz]; exact fun h => w0 (dotProduct_star_self_eq_zero.1 ((dotProduct_comm _ _).trans h))
  obtain ⟨v, hv⟩ : ∃ v, v = TC u u *ᵥ w := ⟨_, rfl⟩
  have e := dec (v := v) hw zz hd (fun y y1 y2 => by
      obtain ⟨x, h1, -⟩ := cone2 C.hs C.ht C.hp hw hmax wu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
        (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, zz, smul_zero, smul_zero])
        (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
      have k := congrArg (fun q => q ⬝ᵥ u) h1
      simp only [smul_dotProduct, smul_eq_mul] at k
      rw [sdC (C.ht w w), wu, dotProduct_zero, C.hp w y u u] at k
      rw [hv]; linear_combination (-1 / 2 : ℂ) * k) (by rw [hv, C.hp u u w w, wu, zero_dotProduct])
  obtain ⟨l, hl⟩ : ∃ l, l = (v ⬝ᵥ z) / (w ⬝ᵥ z) := ⟨_, rfl⟩
  rw [← hl, hv] at e
  have cb := congrArg (fun Q => Q *ᵥ w) (C.cub u)
  simp only [u1, mul_one, one_pow, sub_mulVec, smul_mulVec, ← mulVec_mulVec, e, mulVec_smul] at cb
  have cb2 : (l * ((l - a) * (l - b))) • w = 0 := by linear_combination (norm := module) cb
  have ab : a - b ≠ 0 := sub_ne_zero.2 hab
  rcases mul_eq_zero.1 ((smul_eq_zero.1 cb2).resolve_right w0) with h | h
  · rw [h, zero_smul] at e
    exact C.rg u w u1 hw e
  exfalso
  rcases mul_eq_zero.1 h with h | h
  · rw [sub_eq_zero.1 h] at e
    exact C.nope hw hmax u1 wu zz hd C.a0 (fun h => ab (by linear_combination h)) (by ring) e (C.ea u u1)
  · rw [sub_eq_zero.1 h] at e
    exact C.nope hw hmax u1 wu zz hd C.b0 (fun h => ab (by linear_combination -h)) (by ring) e (C.eb u u1)

/-- The square of the operator vanishes on the null cone. -/
lemma null (hab : a ≠ b) (w0 : VC) (h0 : w0 ⬝ᵥ w0 = 0) : TC w0 w0 * TC w0 w0 = 0 := by
  obtain ⟨⟨w, hw⟩, -, hm⟩ := (measure fun v : {v : VC // v ⬝ᵥ v = 0} => 16 - (TC v v).rank).wf.has_min Set.univ ⟨⟨0, by simp⟩, trivial⟩
  have hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank := fun v hv => by
    have h1 : ¬ (16 - (TC v v).rank < 16 - (TC w w).rank) := hm ⟨v, hv⟩ trivial
    have := C.rk v
    have := C.rk w
    omega
  obtain ⟨e, e1, e2, e3⟩ : ∃ e, w ⬝ᵥ e = 0 ∧ e ⬝ᵥ w0 = 0 ∧ e ⬝ᵥ e + 2 * (w ⬝ᵥ w0) = 0 := by
    by_cases hd : w ⬝ᵥ w0 = 0
    · exact ⟨0, by simp, by simp, by simp [hd]⟩
    obtain ⟨y, y1, y2, y3⟩ : ∃ y, w ⬝ᵥ y = 0 ∧ w0 ⬝ᵥ y = 0 ∧ y ⬝ᵥ y ≠ 0 := by
      by_contra hh
      push Not at hh
      obtain ⟨y, hy, yn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.of ![w, w0]).mulVecLin) (by
        intro h
        have := two_ker w w0
        rw [h, finrank_bot] at this; omega)
      obtain ⟨y1, y2⟩ := mem_two.1 hy
      have := dec (v := y) hw h0 hd (fun y' h1 h2 => by
        have k := hh (y + y') (by rw [dotProduct_add, y1, h1, add_zero]) (by rw [dotProduct_add, y2, h2, add_zero])
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hh y y1 y2, hh y' h1 h2, dotProduct_comm y' y] at k
        linear_combination (1 / 2 : ℂ) * k) (by rw [dotProduct_comm]; exact y1)
      rw [dotProduct_comm y w0, y2, zero_div, zero_smul] at this
      exact yn this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(2 * (w ⬝ᵥ w0)) / (y ⬝ᵥ y)) (n := 2) (by norm_num)
    refine ⟨s • y, by rw [dotProduct_smul, y1, smul_zero], by rw [smul_dotProduct, dotProduct_comm, y2, smul_zero], ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs]; field_simp; ring
  let γ : ℝ → VC := fun t => w + (t : ℂ) • e + ((t : ℂ) * t) • w0
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, e1, e2, h0, dotProduct_comm e w, dotProduct_comm w0 w, dotProduct_comm w0 e,
      smul_eq_mul]
    linear_combination ((t : ℂ) * t) * e3
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by
    simp only [γ, cexp C.hs]
    fun_prop
  have ev := rank_lowerC (fun t => TC (γ t) (γ t)) hc
  have A0 : TC (γ 0) (γ 0) = TC w w := by simp [γ]
  have van : ∀ᶠ t in 𝓝 (0 : ℝ), TC (γ t) (γ t) * TC (γ t) (γ t) = 0 := by
    filter_upwards [ev] with t ht
    rw [A0] at ht
    exact C.max_case hab (g0 t) fun v hv => (hmax v hv).trans ht
  let p : Fin 16 → Fin 16 → Polynomial ℂ := fun i j => Polynomial.C (TC w w i j) + Polynomial.C (2 * TC w e i j) * Polynomial.X +
    Polynomial.C (TC e e i j + 2 * TC w w0 i j) * Polynomial.X ^ 2 + Polynomial.C (2 * TC e w0 i j) * Polynomial.X ^ 3 + Polynomial.C (TC w0 w0 i j) * Polynomial.X ^ 4
  have pe : ∀ (t : ℝ) i j, (p i j).eval (t : ℂ) = TC (γ t) (γ t) i j := fun t i j => by
    simp only [γ, cexp C.hs, p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have pd : ∀ i j, (p i j).natDegree ≤ 4 := fun i j => by simp only [p]; compute_degree
  have pc : ∀ i j, (p i j).coeff 4 = TC w0 w0 i j := fun i j => by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  ext i j
  have z : ∑ l, p i l * p l j = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (((infinite_of_mem_nhds (0 : ℝ) van).image Complex.ofReal_injective.injOn).mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    show Polynomial.eval _ _ = 0
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, pe]
    exact congrFun (congrFun ht i) j
  have := congrArg (fun q => Polynomial.coeff q (4 + 4)) z
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_add_eq_of_natDegree_le (pd _ _) (pd _ _), pc, Polynomial.coeff_zero] at this
  exact this
end CD
end n4
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
section n5
variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

/-- The kernel component of a vector. -/
private def wv (R : Type) [CommRing R] [Algebra ℝ R] (s r : ℝ) (u z : Fin 16 → R) : Fin 16 → R := fun i =>
  (TR T R u u *ᵥ (TR T R u u *ᵥ z)) i - algebraMap ℝ R s * (u ⬝ᵥ u) * (TR T R u u *ᵥ z) i + algebraMap ℝ R r * (u ⬝ᵥ u) ^ 2 * z i

lemma mvn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v z : Fin 16 → R) :
    φ ∘ (TR T R u v *ᵥ z) = TR T S (φ ∘ u) (φ ∘ v) *ᵥ (φ ∘ z) := by
  ext i; simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, TRn]

lemma dpn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) :
    φ (u ⬝ᵥ v) = (φ ∘ u) ⬝ᵥ (φ ∘ v) := by
  simp only [dotProduct, map_sum, map_mul, Function.comp_apply]

lemma wvn {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (s r : ℝ) (u z : Fin 16 → R) :
    φ ∘ wv T R s r u z = wv T S s r (φ ∘ u) (φ ∘ z) := by
  ext i
  have h1 := congrFun (mvn T φ u u z) i
  have h2 := congrFun (mvn T φ u u (TR T R u u *ᵥ z)) i
  rw [show φ ∘ (TR T R u u *ᵥ z) = _ from mvn T φ u u z] at h2
  simp only [Function.comp_apply] at h1 h2
  simp only [Function.comp_apply, wv, map_add, map_sub, map_mul, map_pow, AlgHom.commutes, h1, h2, dpn]

variable {T} {a b : ℝ} {p q : ℕ} {P Q : V16 → M16} (D : Dat T a b p q P Q)
include D

lemma trA (u : V16) : (T u u).trace = (a * p + b * q) * (u ⬝ᵥ u) := by
  by_cases hw : u = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [Dat.hTs, Dat.hnn r hv, h9, trace_smul, trace_add, trace_smul, trace_smul, h7, h8]; simp only [smul_eq_mul]; ring

lemma trA2 (u : V16) : (T u u * T u u).trace = (a ^ 2 * p + b ^ 2 * q) * (u ⬝ᵥ u) ^ 2 := by
  by_cases hw : u = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := D.h v hv
  rw [Dat.hTs, Dat.hnn r hv, Matrix.smul_mul, Matrix.mul_smul, (D.two hv).sq, trace_smul, trace_smul, trace_add, trace_smul, trace_smul, h7, h8]
  simp only [smul_eq_mul]; ring

lemma rgR (rig : ∀ u w y : V16, u ⬝ᵥ u = 1 → (T u u).mulVec w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y = 4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w))) (u z y : V16) :
    (u ⬝ᵥ u) * ((T (wv T ℝ (a + b) (a * b) u z) (wv T ℝ (a + b) (a * b) u z) *ᵥ y) ⬝ᵥ (T (wv T ℝ (a + b) (a * b) u z) (wv T ℝ (a + b) (a * b) u z) *ᵥ y)) -
      4 * (wv T ℝ (a + b) (a * b) u z ⬝ᵥ wv T ℝ (a + b) (a * b) u z) * ((T u y *ᵥ wv T ℝ (a + b) (a * b) u z) ⬝ᵥ (T u y *ᵥ wv T ℝ (a + b) (a * b) u z)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = wv T ℝ (a + b) (a * b) u z := ⟨_, rfl⟩
  have we : w = T u u *ᵥ (T u u *ᵥ z) - ((a + b) * (u ⬝ᵥ u)) • (T u u *ᵥ z) + (a * b * (u ⬝ᵥ u) ^ 2) • z := by
    rw [hw]; ext i
    simp only [wv, TRr, Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hw]
  by_cases h0 : u = 0
  · have : w = 0 := by rw [we, h0]; simp
    rw [this, h0]; simp
  have kw : T u u *ᵥ w = 0 := by
    have cb := congrArg (fun M => M *ᵥ z) (D.hcub u)
    simp only [sub_mulVec, smul_mulVec, ← mulVec_mulVec] at cb
    rw [we, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, cb]; module
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize h0
  have kv : T v v *ᵥ w = 0 := by
    rw [Dat.hTs, smul_mulVec] at kw
    exact (smul_eq_zero.1 kw).resolve_left (mul_ne_zero hr0 hr0)
  have nl : (P v + Q v) *ᵥ (T v y *ᵥ w) = T v y *ᵥ w := by
    have := congrArg (fun M => M *ᵥ y) (D.NL hv kv)
    simp only [← mulVec_mulVec, Dat.Lspec, mulVec_smul] at this
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
  have k := rig v w y hv kv
  rw [nl] at k
  rw [k, Dat.hnn r hv, map_smul, LinearMap.smul_apply, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma mkCD (rig : ∀ u w y : V16, u ⬝ᵥ u = 1 → (T u u).mulVec w = 0 →
      (T w w).mulVec y ⬝ᵥ (T w w).mulVec y = 4 * (w ⬝ᵥ w) * ((T u y).mulVec w ⬝ᵥ (P u + Q u).mulVec ((T u y).mulVec w))) :
    CD (TR T ℂ) (a : ℂ) (b : ℂ) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast D.ha.ne
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast D.hb.ne'
  have hab : (a : ℂ) - b ≠ 0 := by
    have : a - b ≠ 0 := by have := D.ha; have := D.hb; intro h; linarith
    exact_mod_cast this
  have ht : ∀ u v, (TR T ℂ u v).transpose = TR T ℂ u v := fun u v => by
    ext l m
    simp only [transpose_apply, TRa]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← congrFun (congrFun (D.ht (Pi.single i 1) (Pi.single k 1)) l) m, transpose_apply]
  have cub : ∀ u, TR T ℂ u u * (TR T ℂ u u * TR T ℂ u u) = (((a : ℂ) + b) * (u ⬝ᵥ u)) • (TR T ℂ u u * TR T ℂ u u) - (((a : ℂ) * b) * (u ⬝ᵥ u) ^ 2) • TR T ℂ u u := by
    intro u
    ext l m
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x * (TR T R x x * TR T R x x)) l m -
        ((algebraMap ℝ R (a + b) * (x ⬝ᵥ x)) * (TR T R x x * TR T R x x) l m - (algebraMap ℝ R (a * b) * (x ⬝ᵥ x) ^ 2) * TR T R x x l m))
      (fun R S _ _ _ _ φ x => by simp only [Matrix.mul_apply, map_sub, map_mul, map_sum, map_pow, TRn, dpn, AlgHom.commutes])
      (fun x => by
        have := congrFun (congrFun (D.hcub x) l) m
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
        simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]
        rw [this]; ring) u
    simp only [Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_mul] at this
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have t1 : ∀ u, (TR T ℂ u u).trace = ((a : ℂ) * p + b * q) * (u ⬝ᵥ u) := fun u => by
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x).trace - algebraMap ℝ R (a * p + b * q) * (x ⬝ᵥ x))
      (fun R S _ _ _ _ φ x => by simp only [Matrix.trace, Matrix.diag, map_sub, map_mul, map_sum, TRn, dpn, AlgHom.commutes])
      (fun x => by simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]; rw [trA D]; ring) u
    simp only [Complex.coe_algebraMap] at this
    push_cast at this
    linear_combination this
  have t2 : ∀ u, (TR T ℂ u u * TR T ℂ u u).trace = ((a : ℂ) ^ 2 * p + b ^ 2 * q) * (u ⬝ᵥ u) ^ 2 := fun u => by
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x * TR T R x x).trace - algebraMap ℝ R (a ^ 2 * p + b ^ 2 * q) * (x ⬝ᵥ x) ^ 2)
      (fun R S _ _ _ _ φ x => by simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sub, map_mul, map_sum, map_pow, TRn, dpn, AlgHom.commutes])
      (fun x => by simp only [TRr, Algebra.algebraMap_self, RingHom.id_apply]; rw [trA2 D]; ring) u
    simp only [Complex.coe_algebraMap] at this
    push_cast at this
    linear_combination this
  have pq := D.pq
  have hp3 := D.hp3
  have hq3 := D.hq3
  refine ⟨ha, hb, fun u v => ?_, ht, fun u v x y => ?_, cub, fun u => ?_, fun u w hu hw hk => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · ext l m
    rw [TRa, TRa, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [D.hs (Pi.single k 1) (Pi.single i 1), mul_comm (u k)]
  · have := trans (ι := Fin 4 × Fin 16) (fun R _ _ x => (TR T R (fun i => x (0, i)) (fun i => x (1, i)) *ᵥ fun i => x (2, i)) ⬝ᵥ (fun i => x (3, i)) -
        (TR T R (fun i => x (2, i)) (fun i => x (3, i)) *ᵥ fun i => x (0, i)) ⬝ᵥ (fun i => x (1, i)))
      (fun R S _ _ _ _ φ x => by simp only [map_sub, dpn, mvn]; rfl)
      (fun x => by simp only [TRr]; rw [D.hp, sub_self]) (fun i => (![u, v, x, y] : Fin 4 → VC) i.1 i.2)
    exact sub_eq_zero.1 this
  · by_contra hh
    obtain ⟨L, K, hLK⟩ := minor9 (TR T ℂ u u) (by omega)
    apply hLK
    exact trans (ι := Fin 16 ⊕ ((Fin 9 × Fin 16) ⊕ (Fin 16 × Fin 9))) (fun R _ _ x =>
        ((Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j)))) * TR T R (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)) *
          (Matrix.of fun i j => x (Sum.inr (Sum.inr (i, j)))) : Matrix (Fin 9) (Fin 9) R).det)
      (fun R S _ _ _ _ φ x => by
        rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, TRn, of_apply]
        rfl)
      (fun x => by
        simp only [TRr]
        by_contra hd
        have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
        rw [Fintype.card_fin] at h1
        have h2 := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right (Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j))) : Matrix (Fin 9) (Fin 16) ℝ)
          (T (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)))) |> (h1.symm.le.trans ·)
        by_cases h0 : (fun i => x (Sum.inl i) : V16) = 0
        · rw [h0] at h2; simp at h2
        · rw [D.hr _ h0] at h2; omega)
      (Sum.elim u (Sum.elim (fun i => L i.1 i.2) fun i => K i.1 i.2))
  · have ab0 : (a : ℂ) * b ≠ 0 := mul_ne_zero ha hb
    obtain ⟨z, hz⟩ : ∃ z, z = ((a : ℂ) * b)⁻¹ • w := ⟨_, rfl⟩
    have wz : wv T ℂ (a + b) (a * b) u z = w := by
      have : TR T ℂ u u *ᵥ z = 0 := by rw [hz, mulVec_smul, hk, smul_zero]
      ext i
      simp only [wv, this, mulVec_zero, Pi.zero_apply, hu, Complex.coe_algebraMap]
      rw [hz, Pi.smul_apply, smul_eq_mul]
      push_cast; field_simp; ring
    have k : ∀ y, (TR T ℂ w w *ᵥ y) ⬝ᵥ (TR T ℂ w w *ᵥ y) = 0 := by
      intro y
      have := trans (ι := Fin 3 × Fin 16) (fun R _ _ x => ((fun i => x (0, i)) ⬝ᵥ (fun i => x (0, i))) *
          ((TR T R (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *ᵥ (fun i => x (2, i))) ⬝ᵥ
           (TR T R (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *ᵥ (fun i => x (2, i)))) -
          4 * (wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i)) ⬝ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) *
          ((TR T R (fun i => x (0, i)) (fun i => x (2, i)) *ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i))) ⬝ᵥ
           (TR T R (fun i => x (0, i)) (fun i => x (2, i)) *ᵥ wv T R (a + b) (a * b) (fun i => x (0, i)) (fun i => x (1, i)))))
        (fun R S _ _ _ _ φ x => by simp only [map_sub, map_mul, map_ofNat, dpn, mvn, wvn]; rfl)
        (fun x => by simp only [TRr]; exact rgR D rig _ _ _) (fun i => (![u, z, y] : Fin 3 → VC) i.1 i.2)
      have e0 : (fun i => (![u, z, y] : Fin 3 → VC) 0 i) = u := rfl
      have e1 : (fun i => (![u, z, y] : Fin 3 → VC) 1 i) = z := rfl
      have e2 : (fun i => (![u, z, y] : Fin 3 → VC) 2 i) = y := rfl
      simp only [e0, e1, e2, wz, hu, hw] at this
      linear_combination this
    have sq : ∀ y y', (TR T ℂ w w *ᵥ y) ⬝ᵥ (TR T ℂ w w *ᵥ y') = 0 := fun y y' => by
      have := k (y + y')
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, k y, k y', dotProduct_comm (TR T ℂ w w *ᵥ y')] at this
      linear_combination (1 / 2 : ℂ) * this
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    refine dotProduct_eq_zero _ fun y' => ?_
    have := sq y y'
    rwa [dotProduct_mulVec, ← mulVec_transpose, ht] at this
  · refine shift_rank ha hab ?_ (p := p) (by omega) ?_
    · have := cub u; rw [hu] at this; simpa using this
    · rw [trace_smul, trace_sub, trace_smul, t1, t2, hu]; simp only [smul_eq_mul]; field_simp; ring
  · have hba : (b : ℂ) - a ≠ 0 := fun h => hab (by linear_combination -h)
    refine shift_rank hb hba (b := (a : ℂ)) ?_ (p := q) (by omega) ?_
    · have := cub u; rw [hu, add_comm (a : ℂ) b, mul_comm (a : ℂ) b] at this; simpa using this
    · rw [trace_smul, trace_sub, trace_smul, t1, t2, hu]; simp only [smul_eq_mul]; field_simp; ring
end n5
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
section m1

/-- Three orthogonal projections. -/
private structure Tr (a b c : ℝ) (J P Q R : M16) : Prop where
  s1 : P.transpose = P
  s2 : Q.transpose = Q
  s3 : R.transpose = R
  i1 : P * P = P
  i2 : Q * Q = Q
  i3 : R * R = R
  o12 : P * Q = 0
  o21 : Q * P = 0
  o13 : P * R = 0
  o31 : R * P = 0
  o23 : Q * R = 0
  o32 : R * Q = 0
  hJ : J = a • P + b • Q + c • R

/-- The bilinear data with three eigenvalues; the negative one is a. -/
private structure D3 (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b c : ℝ) (p q r : ℕ) (P Q R : V16 → M16) : Prop where
  ha : a < 0
  hb : 0 < b
  hc : 0 < c
  bc : b ≠ c
  pq : p + q + r = 8
  hp5 : p ≤ 5
  qr : q + r ≤ 5
  q4 : q = 4
  r1 : r = 1
  bl : b < c
  fac : ∃ (d : ℕ) (W : Fin 16 → MvPolynomial (Fin 16) ℝ), ∀ (s : ℝ) (v : V16), v ⬝ᵥ v = 1 → ∀ l i,
    MvPolynomial.eval (s • v) (W l) * MvPolynomial.eval (s • v) (W i) = (s * s) ^ (2 * d + 1) * R v l i
  hs : ∀ u v, T u v = T v u
  ht : ∀ u v, (T u v).transpose = T u v
  hp : ∀ u v x y, (T u v).mulVec x ⬝ᵥ y = (T x y).mulVec u ⬝ᵥ v
  tr : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u)
  t1 : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)
  t2 : ∀ u : V16, u ⬝ᵥ u = 1 → (Q u).trace = (q : ℝ)
  t3 : ∀ u : V16, u ⬝ᵥ u = 1 → (R u).trace = (r : ℝ)
  k0 : ∀ u : V16, u ⬝ᵥ u = 1 → (T u u).mulVec u = 0

namespace Tr
variable {a b c : ℝ} {J P Q R : M16} (t : Tr a b c J P Q R)
include t

lemma NA : (P + Q + R) * J = J := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
lemma AN : J * (P + Q + R) = J := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
lemma AG (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : J * (a⁻¹ • P + b⁻¹ • Q + c⁻¹ • R) = P + Q + R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc, one_smul]
lemma GA (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : (a⁻¹ • P + b⁻¹ • Q + c⁻¹ • R) * J = P + Q + R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add,
    smul_smul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, inv_mul_cancel₀ hc, one_smul]
lemma Nt : (P + Q + R).transpose = P + Q + R := by rw [transpose_add, transpose_add, t.s1, t.s2, t.s3]
lemma NN : (P + Q + R) * (P + Q + R) = P + Q + R := by
  simp only [Matrix.add_mul, Matrix.mul_add, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, add_zero, zero_add]
lemma PJ : P * J = a • P := by
  rw [t.hJ]; simp only [Matrix.mul_add, Matrix.mul_smul, t.i1, t.o12, t.o13, smul_zero, add_zero]
lemma JP : J * P = a • P := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t.i1, t.o21, t.o31, smul_zero, add_zero]
/-- The spectral gap. -/
lemma gap : J * J - a • J = (b * (b - a)) • Q + (c * (c - a)) • R := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  module
lemma cub : J * ((J - b • 1) * (J - c • 1)) = (a * (a - b) * (a - c)) • P := by
  rw [t.hJ]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  module
omit t in
lemma sqf {X : M16} (h1 : X.transpose = X) (h2 : X * X = X) (z : V16) : X *ᵥ z ⬝ᵥ z = X *ᵥ z ⬝ᵥ X *ᵥ z := by
  conv_lhs => rw [← h2, ← mulVec_mulVec, sym_dot h1]
lemma split (z : V16) : J *ᵥ z ⬝ᵥ z = a * (P *ᵥ z ⬝ᵥ P *ᵥ z) + b * (Q *ᵥ z ⬝ᵥ Q *ᵥ z) + c * (R *ᵥ z ⬝ᵥ R *ᵥ z) := by
  rw [t.hJ]; simp only [add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, sqf t.s1 t.i1, sqf t.s2 t.i2, sqf t.s3 t.i3]
lemma rk (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : (P + Q + R).trace = n) : J.rank = n := by
  have h1 := rank_proj t.Nt t.NN
  rw [hn] at h1
  have h2 : (P + Q + R).rank = n := by exact_mod_cast h1
  refine le_antisymm ?_ ?_
  · rw [← h2]; conv_lhs => rw [← t.NA]
    exact Matrix.rank_mul_le_left _ _
  · rw [← h2, ← t.AG ha hb hc]; exact Matrix.rank_mul_le_left _ _
end Tr

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

lemma hr : ∀ u, u ≠ 0 → (T u u).rank = 8 := by
  intro u hu
  obtain ⟨s, v, hr0, hv, rfl⟩ := normalize hu
  rw [Dat.hTs, rank_smul' _ (mul_ne_zero hr0 hr0), (D.tr v hv).rk D.ha.ne D.hb.ne' D.hc.ne' (n := 8)]
  rw [trace_add, trace_add, D.t1 v hv, D.t2 v hv, D.t3 v hv]; exact_mod_cast D.pq

lemma self0 (v : V16) : T v v *ᵥ v = 0 := by
  by_cases hw : v = 0
  · subst hw; simp
  obtain ⟨r, v, hr0, hv, rfl⟩ := normalize hw
  rw [Dat.hTs, smul_mulVec, mulVec_smul, D.k0 v hv, smul_zero, smul_zero]

lemma bianchi (u y : V16) : (2 : ℝ) • (T u y *ᵥ u) = -(T u u *ᵥ y) := by
  have e1 := D.self0 (u + (1 : ℝ) • y)
  have e2 := D.self0 (u + (-1 : ℝ) • y)
  rw [pencil_expand T D.hs] at e1 e2
  simp only [add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, D.self0 u, D.self0 y] at e1 e2
  linear_combination (norm := module) (1 / 2 : ℝ) • e1 - (1 / 2 : ℝ) • e2

variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma u0 : u ≠ 0 := by rintro rfl; simp at hu

variable {w : V16} (hw : T u u *ᵥ w = 0)
include hw

lemma NL : (P u + Q u + R u) * Dat.Lm T u w = Dat.Lm T u w := by
  refine mext fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  rw [← mulVec_mulVec, Dat.Lspec, ← hx, mulVec_smul, mulVec_mulVec, (D.tr u hu).NA]

lemma TL : T w w = (Dat.Lm T u w).transpose * (a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u) * Dat.Lm T u w := by
  have t := D.tr u hu
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have Gt : G.transpose = G := by rw [hG, transpose_add, transpose_add, transpose_smul, transpose_smul, transpose_smul, t.s1, t.s2, t.s3]
  rw [← hG]
  refine eq_of_quad (D.ht w w) (by simp only [transpose_mul, transpose_transpose, Gt, Matrix.mul_assoc]) fun y => ?_
  obtain ⟨x, hx⟩ := first_order T D.hs 8 D.hr (D.u0 hu) hw y
  obtain ⟨z, hz⟩ := second_order T D.hs 8 D.hr (D.u0 hu) hw y (z := (2 : ℝ) • x) (by rw [mulVec_smul, hx])
  have h1 := congrArg (fun v => v ⬝ᵥ w) hz
  simp only [sub_dotProduct, smul_dotProduct, mulVec_smul] at h1
  rw [sym_dot (D.ht u u), hw, dotProduct_zero, sym_dot (D.ht u y), ← hx] at h1
  have h2 : ((Dat.Lm T u w).transpose * G * Dat.Lm T u w) *ᵥ y ⬝ᵥ y = 4 * (x ⬝ᵥ T u u *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, Dat.Lspec, ← hx, mulVec_smul, mulVec_mulVec, hG, t.GA D.ha.ne D.hb.ne' D.hc.ne',
      smul_dotProduct, dotProduct_smul, sym_dot t.Nt, mulVec_mulVec, t.NA, smul_eq_mul, smul_eq_mul]
    ring
  rw [h2, D.hp]
  simp only [smul_eq_mul] at h1
  linarith

lemma Rinv (w0 : w ≠ 0) : ∃ X : M16, Dat.Lm T u w * X = P u + Q u + R u := by
  have t := D.tr u hu
  have r1 : 8 ≤ (Dat.Lm T u w).rank := by
    rw [← D.hr w w0, D.TL hu hw]; exact Matrix.rank_mul_le_right _ _
  have r2 : (P u + Q u + R u).rank ≤ 8 := by
    rw [← D.hr u (D.u0 hu), ← t.AG D.ha.ne D.hb.ne' D.hc.ne']; exact Matrix.rank_mul_le_left _ _
  have h1 : LinearMap.range (Dat.Lm T u w).mulVecLin ≤ LinearMap.range (P u + Q u + R u).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Dat.Lm T u w *ᵥ v, by simp only [mulVecLin_apply]; rw [mulVec_mulVec, D.NL hu hw]⟩
  have h3 := Submodule.eq_of_le_of_finrank_le h1 (r2.trans r1)
  have h4 : ∀ j, ∃ r, Dat.Lm T u w *ᵥ r = (P u + Q u + R u) *ᵥ (Pi.single j 1) := fun j => by
    have : (P u + Q u + R u) *ᵥ (Pi.single j 1) ∈ LinearMap.range (Dat.Lm T u w).mulVecLin := by rw [h3]; exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := this
    exact ⟨r, hr⟩
  choose r hr using h4
  refine ⟨Matrix.of fun i j => r j i, ?_⟩
  ext i j
  have := congrFun (hr j) i
  rw [mulVec_single_one] at this
  exact this

end D3
end m1
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section m2
lemma nn (x : V16) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
lemma nz {x : V16} (h : x ⬝ᵥ x ≤ 0) : x = 0 := dotProduct_self_eq_zero.1 (le_antisymm h (nn x))
lemma adjL (M : M16) (x y : V16) : M *ᵥ x ⬝ᵥ y = x ⬝ᵥ M.transpose *ᵥ y := by
  rw [mulVec_transpose, dotProduct_comm x, ← dotProduct_mulVec, dotProduct_comm]

/-- The shifted Gram operator. -/
private def HH (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w z : V16) : V16 :=
  Dat.Lm T u w *ᵥ ((Dat.Lm T u w).transpose *ᵥ z) - (a * (w ⬝ᵥ w)) • (T u u *ᵥ z)

/-- The polar form of the shifted Gram operator. -/
private def HP (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w w' z : V16) : V16 :=
  Dat.Lm T u w *ᵥ ((Dat.Lm T u w').transpose *ᵥ z) + Dat.Lm T u w' *ᵥ ((Dat.Lm T u w).transpose *ᵥ z) - (2 * a * (w ⬝ᵥ w')) • (T u u *ᵥ z)

lemma HHp (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w w' z : V16) (t : ℝ) :
    HH T a u (w + t • w') z = HH T a u w z + t • HP T a u w w' z + (t * t) • HH T a u w' z := by
  simp only [HH, HP, map_add, map_smul, transpose_add, transpose_smul, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm w' w]
  module

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D
variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

omit hu in
lemma Hadd (u w z z' : V16) : HH T a u w (z + z') = HH T a u w z + HH T a u w z' := by
  simp only [HH, mulVec_add, smul_add]; abel
omit hu in
lemma Hsm (u w z : V16) (t : ℝ) : HH T a u w (t • z) = t • HH T a u w z := by
  simp only [HH, mulVec_smul, smul_sub]; module
omit hu in
lemma Hsym (u w z z' : V16) : HH T a u w z ⬝ᵥ z' = HH T a u w z' ⬝ᵥ z := by
  simp only [HH, sub_dotProduct, smul_dotProduct, adjL _ _ z', adjL _ _ z, D.ht, dotProduct_comm z, adjL (Dat.Lm T u w).transpose, transpose_transpose]

omit hu in
lemma Hsq (u w z : V16) : HH T a u w z ⬝ᵥ z = (Dat.Lm T u w).transpose *ᵥ z ⬝ᵥ (Dat.Lm T u w).transpose *ᵥ z - a * (w ⬝ᵥ w) * (T u u *ᵥ z ⬝ᵥ z) := by
  simp only [HH, sub_dotProduct, smul_dotProduct, smul_eq_mul, adjL (Dat.Lm T u w)]

variable {w : V16} (hw : T u u *ᵥ w = 0)
include hw

lemma psd (z : V16) (hz : (P u + Q u + R u) *ᵥ z = z) : 0 ≤ HH T a u w z ⬝ᵥ z := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨X, hX⟩ := D.Rinv hu hw w0
  obtain ⟨x, hx⟩ : ∃ x, x = X *ᵥ (T u u *ᵥ z) := ⟨_, rfl⟩
  have h1 : Dat.Lm T u w *ᵥ x = T u u *ᵥ z := by
    rw [hx, mulVec_mulVec, hX, mulVec_mulVec, t.NA]
  have h2 : T w w *ᵥ x = (Dat.Lm T u w).transpose *ᵥ z := by
    rw [D.TL hu hw, ← mulVec_mulVec, h1, ← mulVec_mulVec, mulVec_mulVec (M := _ + _), t.GA D.ha.ne D.hb.ne' D.hc.ne', hz]
  have h3 : T u u *ᵥ z ⬝ᵥ z = T w w *ᵥ x ⬝ᵥ x := by
    rw [← h1, adjL, ← h2, dotProduct_comm]
  rw [D.Hsq, h3, ← h2]
  obtain ⟨s, v, hs0, hv, rfl⟩ := normalize w0
  have t' := D.tr v hv
  have g := congrArg (fun M => M *ᵥ x ⬝ᵥ x) t'.gap
  simp only [sub_mulVec, add_mulVec, smul_mulVec, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, ← mulVec_mulVec, Tr.sqf t'.s2 t'.i2, Tr.sqf t'.s3 t'.i3] at g
  rw [sym_dot (D.ht v v), ] at g
  rw [Dat.hTs, Dat.hnn s hv]
  simp only [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have e : s * s * (s * s * (T v v *ᵥ x ⬝ᵥ T v v *ᵥ x)) - a * (s * s) * (s * s * (T v v *ᵥ x ⬝ᵥ x)) =
      (s * s) * (s * s) * (b * (b - a) * (Q v *ᵥ x ⬝ᵥ Q v *ᵥ x) + c * (c - a) * (R v *ᵥ x ⬝ᵥ R v *ᵥ x)) := by
    rw [← g]; ring
  rw [e]
  have ha := D.ha
  have hb := D.hb
  have hc := D.hc
  have q1 := nn (Q v *ᵥ x)
  have q2 := nn (R v *ᵥ x)
  have : 0 < b - a := by linarith
  have : 0 < c - a := by linarith
  have := mul_self_nonneg s
  positivity

/-- Vectors of the positive block. -/
lemma pos {φ : V16} (h : P u *ᵥ φ = 0) (hN : (P u + Q u + R u) *ᵥ φ = φ) :
    (-a * min b c * (w ⬝ᵥ w)) * (φ ⬝ᵥ φ) ≤ HH T a u w φ ⬝ᵥ φ := by
  have t := D.tr u hu
  rw [D.Hsq, t.split, h, zero_dotProduct]
  have e : φ ⬝ᵥ φ = Q u *ᵥ φ ⬝ᵥ Q u *ᵥ φ + R u *ᵥ φ ⬝ᵥ R u *ᵥ φ := by
    conv_lhs => rw [← hN]
    rw [hN]
    conv_lhs => arg 1; rw [← hN]
    simp only [add_mulVec, add_dotProduct, h, zero_dotProduct, zero_add, Tr.sqf t.s2 t.i2, Tr.sqf t.s3 t.i3]
  rw [e]
  have q0 := nn ((Dat.Lm T u w).transpose *ᵥ φ)
  have q1 := nn (Q u *ᵥ φ)
  have q2 := nn (R u *ᵥ φ)
  have q3 := nn w
  have k : 0 ≤ -a * (w ⬝ᵥ w) := mul_nonneg (by have := D.ha; linarith) q3
  have m1 := mul_nonneg k (mul_nonneg (sub_nonneg.2 (min_le_left b c)) q1)
  have m2 := mul_nonneg k (mul_nonneg (sub_nonneg.2 (min_le_right b c)) q2)
  linarith

/-- The kernel of the shifted Gram operator is a graph over the negative block. -/
lemma graph (w0 : w ≠ 0) (v : V16) (hv : P u *ᵥ v = v) :
    ∃ φ, P u *ᵥ φ = 0 ∧ (P u + Q u + R u) *ᵥ φ = φ ∧ HH T a u w (v + φ) = 0 := by
  have t := D.tr u hu
  have wp : 0 < w ⬝ᵥ w := lt_of_not_ge fun h => w0 (nz h)
  obtain ⟨s, v', hs0, hv', hwv⟩ := normalize w0
  have t' := D.tr v' hv'
  have hA : ∀ x, T w w *ᵥ (P v' *ᵥ x) = (a * (w ⬝ᵥ w)) • (P v' *ᵥ x) := fun x => by
    rw [hwv, Dat.hTs, Dat.hnn s hv', smul_mulVec, mulVec_mulVec, t'.JP, smul_mulVec, smul_smul]; ring_nf
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have AG : T u u * G = P u + Q u + R u := by rw [hG]; exact t.AG D.ha.ne D.hb.ne' D.hc.ne'
  have NG : (P u + Q u + R u) * G = G := by
    rw [hG]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
  have TL := D.TL hu hw
  rw [← hG] at TL
  have hz : ∀ x, (Dat.Lm T u w).transpose *ᵥ (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) = (a * (w ⬝ᵥ w)) • (P v' *ᵥ x) := fun x => by
    rw [← hA, TL]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hN : ∀ x, (P u + Q u + R u) *ᵥ (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) = G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x)) := fun x => by
    rw [mulVec_mulVec, NG]
  have hH : ∀ x, HH T a u w (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) = 0 := fun x => by
    have e : T u u *ᵥ (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) = Dat.Lm T u w *ᵥ (P v' *ᵥ x) := by
      rw [mulVec_mulVec, AG, mulVec_mulVec, D.NL hu hw]
    rw [HH, hz, e, mulVec_smul, sub_self]
  obtain ⟨M, hM⟩ : ∃ M, M = P u * (G * (Dat.Lm T u w * P v')) := ⟨_, rfl⟩
  have Mx : ∀ x, M *ᵥ x = P u *ᵥ (G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x))) := fun x => by
    rw [hM]; simp only [mulVec_mulVec]
  have inj : ∀ x, M *ᵥ x = 0 → P v' *ᵥ x = 0 := fun x hx => by
    rw [Mx] at hx
    have h1 := D.pos hu hw hx (hN x)
    rw [hH, zero_dotProduct] at h1
    have k : 0 < -a * min b c * (w ⬝ᵥ w) := mul_pos (mul_pos (by have := D.ha; linarith) (lt_min D.hb D.hc)) wp
    have h2 := nz (nonpos_of_mul_nonpos_right h1 k)
    have h3 := hz x
    rw [h2, mulVec_zero] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left (mul_ne_zero D.ha.ne wp.ne')
  have r1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker (P v').mulVecLin
  have r3 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ Module.finrank ℝ (LinearMap.ker (P v').mulVecLin) :=
    Submodule.finrank_mono fun x hx => inj x hx
  have r4 : (P u).rank = (P v').rank := by
    have e1 := rank_proj t.s1 t.i1
    have e2 := rank_proj t'.s1 t'.i1
    rw [D.t1 u hu] at e1
    rw [D.t1 v' hv'] at e2
    exact_mod_cast e1.trans e2.symm
  have r5 : LinearMap.range M.mulVecLin ≤ LinearMap.range (P u).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (Mx x).symm⟩
  have r6 := Submodule.eq_of_le_of_finrank_le r5 (by
    have : Module.finrank ℝ (LinearMap.range (P u).mulVecLin) = Module.finrank ℝ (LinearMap.range (P v').mulVecLin) := r4
    omega)
  have hv2 : v ∈ LinearMap.range M.mulVecLin := by rw [r6]; exact ⟨v, hv⟩
  obtain ⟨x, hx⟩ := hv2
  have hx' : M *ᵥ x = v := hx
  rw [Mx] at hx'
  have Nv : (P u + Q u + R u) *ᵥ v = v := by
    rw [← hv, mulVec_mulVec]; simp only [Matrix.add_mul, t.i1, t.o21, t.o31, add_zero]
  refine ⟨G *ᵥ (Dat.Lm T u w *ᵥ (P v' *ᵥ x)) - v, by rw [mulVec_sub, hx', hv, sub_self], by rw [mulVec_sub, hN, Nv], ?_⟩
  rw [add_sub_cancel]; exact hH x

/-- The lower bound of the mixed block. -/
lemma low (v : V16) (hv : P u *ᵥ v = v) :
    (-a * min b c * (w ⬝ᵥ w)) * (HH T a u w v ⬝ᵥ v) ≤ (Q u + R u) *ᵥ HH T a u w v ⬝ᵥ (Q u + R u) *ᵥ HH T a u w v := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨φ, h1, h2, h3⟩ := D.graph hu hw w0 v hv
  have p1 := D.pos hu hw h1 h2
  rw [D.Hadd] at h3
  have e0 : HH T a u w φ = -HH T a u w v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
  have e1 : HH T a u w v ⬝ᵥ v = -(HH T a u w v ⬝ᵥ φ) := by
    rw [D.Hsym u w v φ, e0, neg_dotProduct, neg_neg]
  have QRt : (Q u + R u).transpose = Q u + R u := by rw [transpose_add, t.s2, t.s3]
  have e2 : HH T a u w v ⬝ᵥ φ = (Q u + R u) *ᵥ HH T a u w v ⬝ᵥ φ := by
    have : (Q u + R u) *ᵥ φ = φ := by
      conv_rhs => rw [← h2]
      simp only [add_mulVec, h1, zero_add]
    rw [sym_dot QRt, this]
  rw [e0, neg_dotProduct, e2] at p1
  rw [e1, e2]
  obtain ⟨h, hh⟩ : ∃ h, h = (Q u + R u) *ᵥ HH T a u w v := ⟨_, rfl⟩
  rw [← hh] at p1 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = -a * min b c * (w ⬝ᵥ w) := ⟨_, rfl⟩
  rw [← hk] at p1 ⊢
  have k0 : 0 ≤ k := by
    rw [hk]; exact mul_nonneg (mul_nonneg (by have := D.ha; linarith) (lt_min D.hb D.hc).le) (nn w)
  have s := nn (k • φ + h)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm φ h] at s
  have := mul_le_mul_of_nonneg_left p1 k0
  linarith
end D3
end m2
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section m3
lemma rank0 {X : M16} (h : X.rank = 0) : X = 0 := by
  have h1 : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  refine mext fun y => ?_
  have : X *ᵥ y ∈ LinearMap.range X.mulVecLin := ⟨y, rfl⟩
  rw [h1] at this
  rw [zero_mulVec]; exact this
namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D
variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma Pfix (v : V16) (hv : P u *ᵥ v = v) : (P u + Q u + R u) *ᵥ v = v := by
  have t := D.tr u hu
  conv_lhs => rw [← hv, mulVec_mulVec]
  simp only [Matrix.add_mul, t.i1, t.o21, t.o31, add_zero, hv]

lemma Hfix {w : V16} (hw : T u u *ᵥ w = 0) (z : V16) : (P u + Q u + R u) *ᵥ HH T a u w z = HH T a u w z := by
  have t := D.tr u hu
  rw [HH, mulVec_sub, mulVec_smul, mulVec_mulVec, D.NL hu hw, mulVec_mulVec z (P u + Q u + R u) (T u u), t.NA]

/-- A zero of the form gives a zero of the operator. -/
lemma zero {w : V16} (hw : T u u *ᵥ w = 0) (v : V16) (hv : P u *ᵥ v = v) (h : HH T a u w v ⬝ᵥ v = 0) : HH T a u w v = 0 := by
  have hh := D.Hfix hu hw v
  have N1 := D.Pfix hu v hv
  obtain ⟨y, hy⟩ : ∃ y, y = HH T a u w v := ⟨_, rfl⟩
  have key : ∀ t : ℝ, 0 ≤ 2 * t * (y ⬝ᵥ y) + t * t * (HH T a u w y ⬝ᵥ y) := fun t => by
    have := D.psd hu hw (v + t • y) (by rw [mulVec_add, mulVec_smul, N1, hy, hh])
    rw [D.Hadd, D.Hsm] at this
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h] at this
    rw [D.Hsym u w y v, ← hy] at this
    linarith
  rw [← hy]
  refine nz ?_
  by_contra hc
  push Not at hc
  obtain ⟨m, hm⟩ : ∃ m, m = HH T a u w y ⬝ᵥ y := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; exact D.psd hu hw y (by rw [hy]; exact hh)
  rw [← hm] at key
  have k := key (-(y ⬝ᵥ y) / (m + 1))
  have e : 2 * (-(y ⬝ᵥ y) / (m + 1)) * (y ⬝ᵥ y) + -(y ⬝ᵥ y) / (m + 1) * (-(y ⬝ᵥ y) / (m + 1)) * m = -((y ⬝ᵥ y) ^ 2 * (m + 2)) / (m + 1) ^ 2 := by
    field_simp; ring
  rw [e] at k
  have : 0 < (y ⬝ᵥ y) ^ 2 * (m + 2) / (m + 1) ^ 2 := by positivity
  rw [neg_div] at k
  linarith

lemma ker_add {w w' : V16} (hw : T u u *ᵥ w = 0) (hw' : T u u *ᵥ w' = 0) (t : ℝ) : T u u *ᵥ (w + t • w') = 0 := by
  rw [mulVec_add, mulVec_smul, hw, hw', smul_zero, add_zero]

/-- The central step: no second order term without a mixed term. -/
lemma stepX (v : V16) (hv : P u *ᵥ v = v) {w0 w1 : V16} (h0 : T u u *ᵥ w0 = 0) (h1 : T u u *ᵥ w1 = 0) (n0 : w0 ≠ 0)
    (f0 : HH T a u w0 v = 0) (hx : (Q u + R u) *ᵥ HP T a u w0 w1 v = 0) : HH T a u w1 v = 0 := by
  have Nv := D.Pfix hu v hv
  have f1 := D.psd hu h1 v Nv
  refine D.zero hu h1 v hv (le_antisymm ?_ f1)
  obtain ⟨F, hF⟩ : ∃ F, F = HH T a u w1 v ⬝ᵥ v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = HP T a u w0 w1 v ⬝ᵥ v := ⟨_, rfl⟩
  have pol : ∀ t : ℝ, HH T a u (w0 + t • w1) v ⬝ᵥ v = t * g + t * t * F := fun t => by
    rw [HHp, f0, hF, hg]; simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, zero_add]
  have g0 : g = 0 := by
    have key : ∀ t : ℝ, 0 ≤ t * g + t * t * F := fun t => by
      rw [← pol]; exact D.psd hu (D.ker_add hu h0 h1 t) v Nv
    rw [← hF] at f1
    have k := key (-g / (F + 1))
    have e : -g / (F + 1) * g + -g / (F + 1) * (-g / (F + 1)) * F = -(g ^ 2 / (F + 1) ^ 2) := by field_simp; ring
    rw [e] at k
    have : g ^ 2 / (F + 1) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
    have h2 : g ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · have : 0 < (F + 1) ^ 2 := by positivity
        exact absurd h this.ne'
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  rw [← hF]
  by_contra hc
  push Not at hc
  obtain ⟨h, hh⟩ : ∃ h, h = (Q u + R u) *ᵥ HH T a u w1 v ⬝ᵥ (Q u + R u) *ᵥ HH T a u w1 v := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = -a * min b c := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; exact mul_pos (by have := D.ha; linarith) (lt_min D.hb D.hc)
  have wp : 0 < w0 ⬝ᵥ w0 := lt_of_not_ge fun h => n0 (nz h)
  have bd : ∀ t : ℝ, t ≠ 0 → k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F ≤ t * t * h := fun t ht => by
    have l := D.low hu (D.ker_add hu h0 h1 t) v hv
    rw [pol, g0, HHp, f0, ← hk] at l
    simp only [mulVec_add, mulVec_smul, hx, smul_zero, zero_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, mulVec_zero, mul_zero] at l
    rw [← hh] at l
    have tp : 0 < t * t := mul_self_pos.2 ht
    refine le_of_mul_le_mul_left ?_ tp
    linarith
  have ct : Continuous fun t : ℝ => t * t * h - k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    fun_prop
  have lt0 : (fun t : ℝ => t * t * h - k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) * F) 0 < 0 := by
    have : 0 < k * (w0 ⬝ᵥ w0) * F := mul_pos (mul_pos k0 wp) hc
    simpa using this
  have ev := (ct.tendsto 0).eventually (gt_mem_nhds lt0)
  obtain ⟨t, h2, h3⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have := bd t h3
  linarith

/-- The mixed term as a linear map. -/
private def MX (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (Z : M16) (u w1 v : V16) : V16 →ₗ[ℝ] V16 where
  toFun w := Z *ᵥ HP T a u w w1 v
  map_add' w w' := by
    rw [← mulVec_add]; congr 1
    simp only [HP, map_add, transpose_add, add_mulVec, mulVec_add, add_dotProduct]; module
  map_smul' s w := by
    rw [RingHom.id_apply, ← mulVec_smul]; congr 1
    simp only [HP, map_smul, transpose_smul, smul_mulVec, mulVec_smul, smul_dotProduct, smul_eq_mul]; module

omit D hu in
lemma HPc (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a : ℝ) (u w w' z : V16) : HP T a u w w' z = HP T a u w' w z := by
  simp only [HP, dotProduct_comm w' w]; abel

end D3
end m3
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section g1
namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)

/-- The inverse of the operator on its range. -/
private noncomputable def Gi (a b c : ℝ) (P Q R : V16 → M16) (u : V16) : M16 := a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u

include D
variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma TG : T u u * Gi a b c P Q R u = P u + Q u + R u := (D.tr u hu).AG D.ha.ne D.hb.ne' D.hc.ne'
lemma GT' : Gi a b c P Q R u * T u u = P u + Q u + R u := (D.tr u hu).GA D.ha.ne D.hb.ne' D.hc.ne'
lemma NG : (P u + Q u + R u) * Gi a b c P Q R u = Gi a b c P Q R u := by
  have t := D.tr u hu
  simp only [Gi, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, t.i1, t.i2, t.i3, t.o12, t.o21, t.o13, t.o31, t.o23, t.o32, smul_zero, add_zero, zero_add]
lemma Gt : (Gi a b c P Q R u).transpose = Gi a b c P Q R u := by
  have t := D.tr u hu
  simp only [Gi, transpose_add, transpose_smul, t.s1, t.s2, t.s3]
lemma NT : (P u + Q u + R u) * T u u = T u u := (D.tr u hu).NA

variable {w : V16} (hw : T u u *ᵥ w = 0)
include hw

lemma HfixL (l : ℝ) (z : V16) : (P u + Q u + R u) *ᵥ HH T l u w z = HH T l u w z := by
  rw [HH, mulVec_sub, mulVec_smul, mulVec_mulVec, D.NL hu hw, mulVec_mulVec z (P u + Q u + R u) (T u u), D.NT hu]

lemma Tww : T w w = (Dat.Lm T u w).transpose * Gi a b c P Q R u * Dat.Lm T u w := D.TL hu hw

/-- A vector of the range has a companion vector. -/
lemma rep (w0 : w ≠ 0) (y : V16) (hy : (P u + Q u + R u) *ᵥ y = y) :
    ∃ ξ, Dat.Lm T u w *ᵥ ξ = T u u *ᵥ y ∧ T w w *ᵥ ξ = (Dat.Lm T u w).transpose *ᵥ y := by
  obtain ⟨X, hX⟩ := D.Rinv hu hw w0
  have h1 : Dat.Lm T u w *ᵥ (X *ᵥ (T u u *ᵥ y)) = T u u *ᵥ y := by
    rw [mulVec_mulVec, hX, mulVec_mulVec, D.NT hu]
  refine ⟨X *ᵥ (T u u *ᵥ y), h1, ?_⟩
  rw [D.Tww hu hw, ← mulVec_mulVec, h1, ← mulVec_mulVec, mulVec_mulVec y, D.GT' hu, hy]

lemma Hr (l : ℝ) {y ξ : V16} (h1 : Dat.Lm T u w *ᵥ ξ = T u u *ᵥ y) (h2 : T w w *ᵥ ξ = (Dat.Lm T u w).transpose *ᵥ y) :
    HH T l u w y = Dat.Lm T u w *ᵥ (T w w *ᵥ ξ - (l * (w ⬝ᵥ w)) • ξ) := by
  rw [HH, mulVec_sub, mulVec_smul, h1, h2]

/-- The values of the form at a vector and at its image. -/
lemma vals (w0 : w ≠ 0) (y : V16) (hy : (P u + Q u + R u) *ᵥ y = y) :
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      HH T b u w y ⬝ᵥ y = (w ⬝ᵥ w) ^ 2 * (a * (a - b) * p + c * (c - b) * r) ∧
      T u u *ᵥ (Gi a b c P Q R u *ᵥ HH T b u w y) ⬝ᵥ (Gi a b c P Q R u *ᵥ HH T b u w y) =
        (w ⬝ᵥ w) ^ 3 * (a * (a - b) ^ 2 * p + c * (c - b) ^ 2 * r) ∧
      HH T b u w (Gi a b c P Q R u *ᵥ HH T b u w y) ⬝ᵥ (Gi a b c P Q R u *ᵥ HH T b u w y) =
        (w ⬝ᵥ w) ^ 4 * (a * (a - b) ^ 3 * p + c * (c - b) ^ 3 * r) ∧
      (p = 0 → r = 0 → HH T b u w y = 0) := by
  obtain ⟨ξ, h1, h2⟩ := D.rep hu hw w0 y hy
  obtain ⟨s, v, hs0, hv, hwv⟩ := normalize w0
  have t := D.tr v hv
  obtain ⟨n, hn⟩ : ∃ n, n = w ⬝ᵥ w := ⟨_, rfl⟩
  have ns : n = s * s := by rw [hn, hwv, Dat.hnn s hv]
  have Tw : ∀ x, T w w *ᵥ x = n • (a • (P v *ᵥ x) + b • (Q v *ᵥ x) + c • (R v *ᵥ x)) := fun x => by
    rw [hwv, Dat.hTs, ← ns, t.hJ]; simp only [smul_mulVec, add_mulVec]
  obtain ⟨L, hL⟩ : ∃ L, L = Dat.Lm T u w := ⟨_, rfl⟩
  obtain ⟨ξ2, h22⟩ : ∃ x, x = T w w *ᵥ ξ - (b * n) • ξ := ⟨_, rfl⟩
  have e1 : HH T b u w y = L *ᵥ ξ2 := by rw [D.Hr hu hw b h1 h2, h22, hL, hn]
  obtain ⟨y1, hy1⟩ : ∃ x, x = Gi a b c P Q R u *ᵥ HH T b u w y := ⟨_, rfl⟩
  have k1 : L *ᵥ ξ2 = T u u *ᵥ y1 := by
    rw [hy1, mulVec_mulVec, D.TG hu, D.HfixL hu hw, e1]
  have k2 : T w w *ᵥ ξ2 = L.transpose *ᵥ y1 := by
    rw [D.Tww hu hw, ← hL, ← mulVec_mulVec, ← e1, ← mulVec_mulVec, ← hy1]
  have p2 : P v *ᵥ ξ2 = (n * (a - b)) • (P v *ᵥ ξ) := by
    rw [h22, Tw]; simp only [mulVec_sub, mulVec_smul, mulVec_add, mulVec_mulVec, t.i1, t.o12, t.o13, zero_mulVec, smul_zero, add_zero]; module
  have q2 : Q v *ᵥ ξ2 = 0 := by
    rw [h22, Tw]; simp only [mulVec_sub, mulVec_smul, mulVec_add, mulVec_mulVec, t.i2, t.o21, t.o23, zero_mulVec, smul_zero, add_zero, zero_add]; module
  have r2 : R v *ᵥ ξ2 = (n * (c - b)) • (R v *ᵥ ξ) := by
    rw [h22, Tw]; simp only [mulVec_sub, mulVec_smul, mulVec_add, mulVec_mulVec, t.i3, t.o31, t.o32, zero_mulVec, smul_zero, zero_add]; module
  obtain ⟨ξ3, h33⟩ : ∃ x, x = T w w *ᵥ ξ2 - (b * n) • ξ2 := ⟨_, rfl⟩
  have p3 : P v *ᵥ ξ3 = (n * (a - b)) • (P v *ᵥ ξ2) := by
    rw [h33, Tw]; simp only [mulVec_sub, mulVec_smul, mulVec_add, mulVec_mulVec, t.i1, t.o12, t.o13, zero_mulVec, smul_zero, add_zero]; module
  have r3 : R v *ᵥ ξ3 = (n * (c - b)) • (R v *ᵥ ξ2) := by
    rw [h33, Tw]; simp only [mulVec_sub, mulVec_smul, mulVec_add, mulVec_mulVec, t.i3, t.o31, t.o32, zero_mulVec, smul_zero, zero_add]; module
  have dt : ∀ {X : M16}, X.transpose = X → X * X = X → ∀ x z, x ⬝ᵥ X *ᵥ z = X *ᵥ x ⬝ᵥ X *ᵥ z := fun {X} h1 h2 x z => by
    rw [sym_dot h1, mulVec_mulVec, h2]
  have e2 : HH T b u w y1 = L *ᵥ ξ3 := by
    rw [D.Hr hu hw b (hL ▸ k1) (hL ▸ k2), h33, hL, hn]
  have LL : ∀ x z, L *ᵥ x ⬝ᵥ z = x ⬝ᵥ L.transpose *ᵥ z := fun x z => adjL L x z
  refine ⟨P v *ᵥ ξ ⬝ᵥ P v *ᵥ ξ, Q v *ᵥ ξ ⬝ᵥ Q v *ᵥ ξ, R v *ᵥ ξ ⬝ᵥ R v *ᵥ ξ, nn _, nn _, nn _, ?_, ?_, ?_, ?_⟩
  · rw [e1, LL, hL, ← h2, Tw, ← hn]
    simp only [dotProduct_smul, dotProduct_add, dt t.s1 t.i1 ξ2, dt t.s2 t.i2 ξ2, dt t.s3 t.i3 ξ2, p2, q2, r2, smul_dotProduct, dotProduct_smul, dotProduct_zero, zero_dotProduct, smul_eq_mul]; ring
  · rw [← hy1, ← k1, LL, ← k2, Tw, ← hn]
    simp only [dotProduct_smul, dotProduct_add, dt t.s1 t.i1 ξ2, dt t.s2 t.i2 ξ2, dt t.s3 t.i3 ξ2, p2, q2, r2, smul_dotProduct, dotProduct_smul, dotProduct_zero, zero_dotProduct, smul_eq_mul]; ring
  · rw [← hy1, e2, LL, ← k2, Tw, ← hn]
    simp only [dotProduct_smul, dotProduct_add, dt t.s1 t.i1 ξ3, dt t.s2 t.i2 ξ3, dt t.s3 t.i3 ξ3, p3, r3, p2, q2, r2, smul_dotProduct, dotProduct_smul, dotProduct_zero, zero_dotProduct, smul_eq_mul]; ring
  · intro z1 z3
    have u1 : P v *ᵥ ξ = 0 := dotProduct_self_eq_zero.1 z1
    have u3 : R v *ᵥ ξ = 0 := dotProduct_self_eq_zero.1 z3
    have l0 : L.transpose *ᵥ y1 = 0 := by
      rw [← k2, Tw, p2, q2, r2, u1, u3]; simp
    obtain ⟨X, hX⟩ := D.Rinv hu hw w0
    have Ny : (P u + Q u + R u) *ᵥ y1 = y1 := by rw [hy1, mulVec_mulVec, D.NG hu]
    have y0 : y1 = 0 := by
      have := congrArg Matrix.transpose hX
      rw [transpose_mul, (D.tr u hu).Nt, ← hL] at this
      rw [← Ny, ← this, ← mulVec_mulVec, l0, mulVec_zero]
    rw [e1, k1, y0, mulVec_zero]

omit hw in
lemma cA : 0 < a * (a - b) := by nlinarith [D.ha, D.hb]
omit hw in
lemma cB : 0 < c * (c - b) := mul_pos D.hc (sub_pos.2 D.bl)

lemma psdb (y : V16) (hy : (P u + Q u + R u) *ᵥ y = y) : 0 ≤ HH T b u w y ⬝ᵥ y := by
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨p, q, r, hp, -, hr, e, -⟩ := D.vals hu hw w0 y hy
  rw [e]
  have := D.cA hu
  have := D.cB hu
  positivity

lemma zerob (y : V16) (hy : (P u + Q u + R u) *ᵥ y = y) (h : HH T b u w y ⬝ᵥ y = 0) : HH T b u w y = 0 := by
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨p, q, r, hp, -, hr, e, -, -, z⟩ := D.vals hu hw w0 y hy
  have wp : 0 < w ⬝ᵥ w := lt_of_not_ge fun h => w0 (nz h)
  have h1 := D.cA hu
  have h2 := D.cB hu
  rw [h] at e
  have e' := (mul_eq_zero.1 e.symm).resolve_left (pow_pos wp 2).ne'
  have m1 := mul_nonneg h1.le hp
  have m2 := mul_nonneg h2.le hr
  exact z ((mul_eq_zero.1 (by linarith : a * (a - b) * p = 0)).resolve_left h1.ne') ((mul_eq_zero.1 (by linarith : c * (c - b) * r = 0)).resolve_left h2.ne')

/-- The cubic relation. -/
lemma cubr (y : V16) (hy : (P u + Q u + R u) *ᵥ y = y) :
    HH T b u w (Gi a b c P Q R u *ᵥ HH T b u w y) ⬝ᵥ (Gi a b c P Q R u *ᵥ HH T b u w y) =
      ((a - b) + (c - b)) * (w ⬝ᵥ w) * (T u u *ᵥ (Gi a b c P Q R u *ᵥ HH T b u w y) ⬝ᵥ (Gi a b c P Q R u *ᵥ HH T b u w y)) -
      (a - b) * (c - b) * (w ⬝ᵥ w) ^ 2 * (HH T b u w y ⬝ᵥ y) := by
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨p, q, r, hp, -, hr, e1, e2, e3, z⟩ := D.vals hu hw w0 y hy
  rw [e1, e2, e3]; ring

omit hw in
/-- The spectral gap. -/
lemma gapb : ∃ k : ℝ, 0 < k ∧ ∀ {w : V16}, T u u *ᵥ w = 0 → ∀ y, (P u + Q u + R u) *ᵥ y = y →
    k * (w ⬝ᵥ w) ^ 2 * (HH T b u w y ⬝ᵥ y) ≤ HH T b u w (Gi a b c P Q R u *ᵥ HH T b u w y) ⬝ᵥ (Gi a b c P Q R u *ᵥ HH T b u w y) := by
  have a1 : 0 < (a - b) ^ 2 := by have := D.ha; have := D.hb; nlinarith
  have b1 : 0 < (c - b) ^ 2 := pow_pos (sub_pos.2 D.bl) 2
  refine ⟨min ((a - b) ^ 2) ((c - b) ^ 2), lt_min a1 b1, fun {w} hw y hy => ?_⟩
  by_cases w0 : w = 0
  · subst w0; simp [HH]
  obtain ⟨p, q, r, hp, -, hr, e1, e2, e3, z⟩ := D.vals hu hw w0 y hy
  rw [e1, e3]
  have m1 := mul_nonneg (sub_nonneg.2 (min_le_left ((a - b) ^ 2) ((c - b) ^ 2))) (mul_nonneg (D.cA hu).le hp)
  have m2 := mul_nonneg (sub_nonneg.2 (min_le_right ((a - b) ^ 2) ((c - b) ^ 2))) (mul_nonneg (D.cB hu).le hr)
  have m3 := mul_nonneg (pow_nonneg (nn w) 4) (add_nonneg m1 m2)
  linarith
end D3
end g1
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section g2
lemma lin0 {g F : ℝ} (h : ∀ t : ℝ, 0 ≤ t * g + t * t * F) : g = 0 := by
  have h1 : 0 ≤ F := by
    have := h 1; have := h (-1); linarith
  have k := h (-g / (F + 1))
  have e : -g / (F + 1) * g + -g / (F + 1) * (-g / (F + 1)) * F = -(g ^ 2 / (F + 1) ^ 2) := by field_simp; ring
  rw [e] at k
  by_contra hg
  have : 0 < g ^ 2 / (F + 1) ^ 2 := by positivity
  linarith

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)

lemma HaddL (l : ℝ) (u w z z' : V16) : HH T l u w (z + z') = HH T l u w z + HH T l u w z' := by
  simp only [HH, mulVec_add, smul_add]; abel
lemma HsmL (l : ℝ) (u w z : V16) (t : ℝ) : HH T l u w (t • z) = t • HH T l u w z := by
  simp only [HH, mulVec_smul, smul_sub]; module
lemma HPe (l : ℝ) (u w w' z : V16) : HP T l u w w' z = HH T l u (w + w') z - HH T l u w z - HH T l u w' z := by
  have := HHp T l u w w' z 1
  rw [one_smul, one_smul, one_mul, one_smul] at this
  rw [this]; abel

include D
lemma HsymL (l : ℝ) (u w z z' : V16) : HH T l u w z ⬝ᵥ z' = HH T l u w z' ⬝ᵥ z := by
  simp only [HH, sub_dotProduct, smul_dotProduct, adjL _ _ z', adjL _ _ z, D.ht, dotProduct_comm z, adjL (Dat.Lm T u w).transpose, transpose_transpose]
lemma HPsym (l : ℝ) (u w w' z z' : V16) : HP T l u w w' z ⬝ᵥ z' = HP T l u w w' z' ⬝ᵥ z := by
  simp only [HPe, sub_dotProduct, D.HsymL l u _ z z']
omit D in
lemma HPadd (l : ℝ) (u w w' z z' : V16) : HP T l u w w' (z + z') = HP T l u w w' z + HP T l u w w' z' := by
  simp only [HPe, HaddL]; abel

variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma HPfix (l : ℝ) {w w' : V16} (hw : T u u *ᵥ w = 0) (hw' : T u u *ᵥ w' = 0) (z : V16) :
    (P u + Q u + R u) *ᵥ HP T l u w w' z = HP T l u w w' z := by
  have h := D.ker_add hu hw hw' 1
  rw [one_smul] at h
  rw [HPe, mulVec_sub, mulVec_sub, D.HfixL hu h, D.HfixL hu hw, D.HfixL hu hw']

/-- No mixed term gives a zero of the form. -/
lemma gapS {w0 w1 : V16} (h0 : T u u *ᵥ w0 = 0) (h1 : T u u *ᵥ w1 = 0) (n0 : w0 ≠ 0) (v : V16) (hv : (P u + Q u + R u) *ᵥ v = v)
    (f0 : HH T b u w0 v = 0) (f1 : HP T b u w0 w1 v = 0) : HH T b u w1 v = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = HH T b u w1 v := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Gi a b c P Q R u *ᵥ g := ⟨_, rfl⟩
  have e : ∀ t : ℝ, HH T b u (w0 + t • w1) v = (t * t) • g := fun t => by
    rw [HHp, f0, f1, ← hg]; simp
  obtain ⟨k, k0, hk⟩ := D.gapb hu
  have bd : ∀ t : ℝ, t ≠ 0 → k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) ^ 2 * (g ⬝ᵥ v) ≤ t * t * (HH T b u (w0 + t • w1) y ⬝ᵥ y) := fun t ht => by
    have := hk (D.ker_add hu h0 h1 t) v hv
    rw [e, mulVec_smul, ← hy, HsmL] at this
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    refine le_of_mul_le_mul_left ?_ (mul_self_pos.2 ht)
    linarith
  have wp : 0 < w0 ⬝ᵥ w0 := lt_of_not_ge fun h => n0 (nz h)
  have hz : g ⬝ᵥ v = 0 := by
    refine le_antisymm ?_ (by rw [hg]; exact D.psdb hu h1 v hv)
    by_contra hc
    push Not at hc
    have ct : Continuous fun t : ℝ => t * t * (HH T b u (w0 + t • w1) y ⬝ᵥ y) - k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) ^ 2 * (g ⬝ᵥ v) := by
      simp only [HHp, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      fun_prop
    have lt0 : (fun t : ℝ => t * t * (HH T b u (w0 + t • w1) y ⬝ᵥ y) - k * ((w0 + t • w1) ⬝ᵥ (w0 + t • w1)) ^ 2 * (g ⬝ᵥ v)) 0 < 0 := by
      have : 0 < k * (w0 ⬝ᵥ w0) ^ 2 * (g ⬝ᵥ v) := by positivity
      simpa using this
    have ev := (ct.tendsto 0).eventually (gt_mem_nhds lt0)
    obtain ⟨t, h2, h3⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    have := bd t h3
    linarith
  exact D.zerob hu h1 v hv (by rw [← hg]; exact hz)

lemma HPdiag {w0 w1 : V16} (h0 : T u u *ᵥ w0 = 0) (h1 : T u u *ᵥ w1 = 0) (z : V16) (hz : (P u + Q u + R u) *ᵥ z = z)
    (f0 : HH T b u w0 z = 0) : HP T b u w0 w1 z ⬝ᵥ z = 0 := by
  refine lin0 (F := HH T b u w1 z ⬝ᵥ z) fun t => ?_
  have := D.psdb hu (D.ker_add hu h0 h1 t) z hz
  rw [HHp, f0] at this
  simpa only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, zero_add] using this

/-- The polar form vanishes on the kernel. -/
lemma HPkill {w0 w1 : V16} (h0 : T u u *ᵥ w0 = 0) (h1 : T u u *ᵥ w1 = 0) (z z' : V16) (hz : (P u + Q u + R u) *ᵥ z = z)
    (hz' : (P u + Q u + R u) *ᵥ z' = z') (f0 : HH T b u w0 z = 0) (f0' : HH T b u w0 z' = 0) : HP T b u w0 w1 z ⬝ᵥ z' = 0 := by
  have k := D.HPdiag hu h0 h1 (z + z') (by rw [mulVec_add, hz, hz']) (by rw [HaddL, f0, f0', add_zero])
  rw [HPadd, add_dotProduct, dotProduct_add, dotProduct_add, D.HPdiag hu h0 h1 z hz f0, D.HPdiag hu h0 h1 z' hz' f0', D.HPsym b u w0 w1 z' z] at k
  linarith

lemma Qfix {v : V16} (hv : Q u *ᵥ v = v) : (P u + Q u + R u) *ᵥ v = v := by
  have t := D.tr u hu
  conv_lhs => rw [← hv, mulVec_mulVec]
  simp only [Matrix.add_mul, t.i2, t.o12, t.o32, zero_add, add_zero, hv]

lemma Lu' : Dat.Lm T u u = -T u u := mext fun y => by rw [Dat.Lspec, D.bianchi, neg_mulVec]

lemma Hself (z : V16) : HH T b u u z = T u u *ᵥ (T u u *ᵥ z) - b • (T u u *ᵥ z) := by
  rw [HH, D.Lu' hu, transpose_neg, D.ht, neg_mulVec, neg_mulVec, mulVec_neg, neg_neg, hu, mul_one]

lemma Hu0 {v : V16} (hv : Q u *ᵥ v = v) : HH T b u u v = 0 := by
  have t := D.tr u hu
  have Tv : T u u *ᵥ v = b • v := by
    have e : T u u * Q u = b • Q u := by
      rw [t.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t.i2, t.o12, t.o32, smul_zero, zero_add, add_zero]
    have := congrArg (fun M => M *ᵥ v) e
    simpa only [← mulVec_mulVec, hv, smul_mulVec] using this
  rw [D.Hself hu, Tv, mulVec_smul, Tv, sub_self]

/-- The form on the block is a sum of four squares. -/
lemma secX {x : V16} (hx : T u u *ᵥ x = 0) {v : V16} (hv : Q u *ᵥ v = v) :
    HH T b u x v ⬝ᵥ v = (a * (a - b))⁻¹ * (P u *ᵥ HP T b u u x v ⬝ᵥ P u *ᵥ HP T b u u x v) + (c * (c - b))⁻¹ * (R u *ᵥ HP T b u u x v ⬝ᵥ R u *ᵥ HP T b u u x v) := by
  have t := D.tr u hu
  have Ku := D.self0 u
  have Nv := D.Qfix hu hv
  have H0 := D.Hu0 hu hv
  obtain ⟨β, hβ⟩ : ∃ β, β = HP T b u u x v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ β, β = HH T b u x v := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = HH T b u x v ⬝ᵥ v := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ y, y = Gi a b c P Q R u *ᵥ β := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ y, y = Gi a b c P Q R u *ᵥ g := ⟨_, rfl⟩
  have Nβ : (P u + Q u + R u) *ᵥ β = β := by rw [hβ]; exact D.HPfix hu b Ku hx v
  have QQ : Q u *ᵥ (Q u *ᵥ β) = Q u *ᵥ β := by rw [mulVec_mulVec, t.i2]
  have Qβ : Q u *ᵥ β = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    rw [← Tr.sqf t.s2 t.i2, dotProduct_comm]
    conv_lhs => arg 1; rw [hβ]
    exact D.HPkill hu Ku hx v _ Nv (D.Qfix hu QQ) H0 (D.Hu0 hu QQ)
  have βv : β ⬝ᵥ v = 0 := by rw [← hv, ← sym_dot t.s2, Qβ, zero_dotProduct]
  have F : ∀ s : ℝ, HH T b u (u + s • x) (h + s • h') ⬝ᵥ (h + s • h') - (((a - b) + (c - b)) * ((u + s • x) ⬝ᵥ (u + s • x)) * (T u u *ᵥ (h + s • h') ⬝ᵥ (h + s • h')) -
      (a - b) * (c - b) * ((u + s • x) ⬝ᵥ (u + s • x)) ^ 2 * X) = 0 := by
    have ct : Continuous fun s : ℝ => HH T b u (u + s • x) (h + s • h') ⬝ᵥ (h + s • h') - (((a - b) + (c - b)) * ((u + s • x) ⬝ᵥ (u + s • x)) * (T u u *ᵥ (h + s • h') ⬝ᵥ (h + s • h')) -
      (a - b) * (c - b) * ((u + s • x) ⬝ᵥ (u + s • x)) ^ 2 * X) := by
      simp only [HHp, HaddL, HsmL, HPe, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, sub_dotProduct, dotProduct_smul, smul_eq_mul]
      fun_prop
    have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) ct (continuous_const (y := (0 : ℝ))) fun s hs => by
      have s0 : s ≠ 0 := hs
      have k := D.cubr hu (D.ker_add hu Ku hx s) v Nv
      have e1 : HH T b u (u + s • x) v = s • (β + s • g) := by
        rw [HHp, H0, zero_add, ← hβ, ← hg]; module
      have e2 : Gi a b c P Q R u *ᵥ (s • (β + s • g)) = s • (h + s • h') := by
        rw [mulVec_smul, mulVec_add, mulVec_smul, hh, hh']
      have e3 : g ⬝ᵥ v = X := by rw [hg, hX]
      have e4 : (β + s • g) ⬝ᵥ v = s * X := by rw [add_dotProduct, βv, smul_dotProduct, e3, smul_eq_mul, zero_add]
      rw [e1, e2, HsmL, mulVec_smul] at k
      obtain ⟨y2, hy2⟩ : ∃ y, y = h + s • h' := ⟨_, rfl⟩
      obtain ⟨x2, hx2⟩ : ∃ y, y = u + s • x := ⟨_, rfl⟩
      rw [← hy2, ← hx2, smul_dotProduct s (β + s • g) v, e4] at k
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at k
      rw [← hy2, ← hx2]
      refine mul_left_cancel₀ (mul_ne_zero s0 s0) ?_
      show s * s * (_ - _) = s * s * 0
      linear_combination k
    exact fun s => congrFun this s
  have F0 := F 0
  simp only [zero_smul, add_zero] at F0
  have Th : T u u *ᵥ h = β := by rw [hh, mulVec_mulVec, D.TG hu, Nβ]
  have b1 : β ⬝ᵥ β = P u *ᵥ β ⬝ᵥ P u *ᵥ β + R u *ᵥ β ⬝ᵥ R u *ᵥ β := by
    conv_lhs => arg 1; rw [← Nβ]
    simp only [add_mulVec, add_dotProduct, Tr.sqf t.s1 t.i1, Tr.sqf t.s2 t.i2, Tr.sqf t.s3 t.i3, Qβ, zero_dotProduct, add_zero]
  have b2 : β ⬝ᵥ h = a⁻¹ * (P u *ᵥ β ⬝ᵥ P u *ᵥ β) + c⁻¹ * (R u *ᵥ β ⬝ᵥ R u *ᵥ β) := by
    rw [hh, dotProduct_comm]
    simp only [Gi, add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, Tr.sqf t.s1 t.i1, Tr.sqf t.s2 t.i2, Tr.sqf t.s3 t.i3, Qβ, zero_dotProduct, mul_zero, add_zero]
  rw [D.Hself hu, Th, sub_dotProduct, sym_dot (D.ht u u), Th, smul_dotProduct, hu, b1, b2, smul_eq_mul] at F0
  rw [← hX, ← hβ]
  have ha := D.ha.ne
  have hc := D.hc.ne'
  have hA : a - b ≠ 0 := by have := D.ha; have := D.hb; intro h; linarith
  have hB : c - b ≠ 0 := sub_ne_zero.2 D.bl.ne'
  refine mul_left_cancel₀ (mul_ne_zero hA hB) ?_
  field_simp at F0 ⊢
  linear_combination F0
end D3
end g2
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section g3

/-- The values of a polynomial vector field. -/
private noncomputable def ev (W : Fin 16 → MvPolynomial (Fin 16) ℝ) (x : V16) : V16 := fun l => MvPolynomial.eval x (W l)

lemma ev_cont (W : Fin 16 → MvPolynomial (Fin 16) ℝ) : Continuous (ev W) :=
  continuous_pi fun l => MvPolynomial.continuous_eval (W l)

/-- A polynomial with a square of odd half degree is odd. -/
lemma oddp (f : MvPolynomial (Fin 16) ℝ) (m : ℕ) (hm : Odd m) (x : V16)
    (h : ∀ s : ℝ, MvPolynomial.eval (s • x) f * MvPolynomial.eval (s • x) f = (s * s) ^ m * (MvPolynomial.eval x f * MvPolynomial.eval x f)) :
    MvPolynomial.eval (-x) f = -MvPolynomial.eval x f := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = MvPolynomial.eval x f := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Polynomial ℝ, g = MvPolynomial.aeval (fun i => Polynomial.C (x i) * Polynomial.X) f := ⟨_, rfl⟩
  have eg : ∀ s : ℝ, g.eval s = MvPolynomial.eval (s • x) f := fun s => by
    rw [hg, ← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have e1 : (Polynomial.evalRingHom s).comp (algebraMap ℝ (Polynomial ℝ)) = RingHom.id ℝ := RingHom.ext fun r => by
      show (algebraMap ℝ (Polynomial ℝ) r).eval s = r
      rw [Polynomial.algebraMap_eq]; exact Polynomial.eval_C
    rw [e1]
    have e2 : (fun i => (Polynomial.evalRingHom s) (Polynomial.C (x i) * Polynomial.X)) = s • x := by
      funext i
      show Polynomial.eval s (Polynomial.C (x i) * Polynomial.X) = s * x i
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
    rw [e2]; rfl
  have k : (g - Polynomial.C κ * Polynomial.X ^ m) * (g + Polynomial.C κ * Polynomial.X ^ m) = 0 := by
    refine Polynomial.funext fun s => ?_
    have := h s
    rw [← eg, ← hκ, mul_pow] at this
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    linear_combination this
  have o1 : ∀ ε : ℝ, g = Polynomial.C ε * Polynomial.X ^ m → MvPolynomial.eval (-x) f = -MvPolynomial.eval x f := fun ε he => by
    have a1 := eg 1
    have a2 := eg (-1)
    rw [he] at a1 a2
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, hm.neg_one_pow, one_smul, neg_one_smul] at a1 a2
    rw [← a1, ← a2]; ring
  rcases mul_eq_zero.1 k with h | h
  · exact o1 κ (sub_eq_zero.1 h)
  · exact o1 (-κ) (by rw [eq_neg_of_add_eq_zero_left h, Polynomial.C_neg, neg_mul])

/-- An odd continuous function on a plane has a zero. -/
lemma bu {ℓ : V16 → ℝ} (ct : Continuous ℓ) (odd : ∀ x, ℓ (-x) = -ℓ x) (Y : Submodule ℝ V16) (h2 : 2 ≤ Module.finrank ℝ Y) :
    ∃ x ∈ Y, x ≠ 0 ∧ ℓ x = 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h2
  let γ : ℝ → V16 := fun θ => Real.cos θ • (f 0 : V16) + Real.sin θ • (f 1 : V16)
  have cγ : Continuous γ := by fun_prop
  have g0 : γ 0 = f 0 := by simp [γ]
  have g1 : γ Real.pi = -(f 0 : V16) := by simp [γ]
  have mm : (0 : ℝ) ∈ Set.range (ℓ ∘ γ) := by
    have o : (ℓ ∘ γ) Real.pi = -(ℓ ∘ γ) 0 := by simp only [Function.comp, g0, g1, odd]
    rcases le_total ((ℓ ∘ γ) 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge (ct.comp cγ) ⟨0, h⟩ ⟨Real.pi, by rw [o]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge (ct.comp cγ) ⟨Real.pi, by rw [o]; linarith⟩ ⟨0, h⟩
  obtain ⟨θ, hθ⟩ := mm
  refine ⟨γ θ, Y.add_mem (Y.smul_mem _ (f 0).2) (Y.smul_mem _ (f 1).2), fun h0 => ?_, hθ⟩
  have h1 : Real.cos θ • f 0 + Real.sin θ • f 1 = 0 := Subtype.ext h0
  have := Fintype.linearIndependent_iff.1 hf ![Real.cos θ, Real.sin θ] (by simpa [Fin.sum_univ_two] using h1)
  have c0 : Real.cos θ = 0 := this 0
  have s0 : Real.sin θ = 0 := this 1
  have := Real.sin_sq_add_cos_sq θ
  rw [c0, s0] at this; norm_num at this

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

/-- The eigenvector field of the simple eigenvalue. -/
lemma facW : ∃ (d : ℕ) (W : Fin 16 → MvPolynomial (Fin 16) ℝ), (∀ x, ev W (-x) = -ev W x) ∧
    ∀ (s : ℝ) (v : V16), v ⬝ᵥ v = 1 → ev W (s • v) ⬝ᵥ ev W (s • v) = (s * s) ^ (2 * d + 1) ∧
      T (s • v) (s • v) *ᵥ ev W (s • v) = (c * (s * s)) • ev W (s • v) ∧
      ∀ z, (s * s) ^ (2 * d + 1) • R v *ᵥ z = (ev W (s • v) ⬝ᵥ z) • ev W (s • v) := by
  obtain ⟨d, W, hW⟩ := D.fac
  have h1 : ∀ (s : ℝ) (v : V16), v ⬝ᵥ v = 1 → ev W (s • v) ⬝ᵥ ev W (s • v) = (s * s) ^ (2 * d + 1) := fun s v hv => by
    simp only [dotProduct, ev, hW s v hv, ← Finset.mul_sum]
    have := D.t3 v hv
    rw [D.r1] at this
    simp only [Matrix.trace, Matrix.diag] at this
    rw [this]; simp
  have h3 : ∀ (s : ℝ) (v : V16), v ⬝ᵥ v = 1 → ∀ z, (s * s) ^ (2 * d + 1) • R v *ᵥ z = (ev W (s • v) ⬝ᵥ z) • ev W (s • v) := fun s v hv z => by
    ext l
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, ev]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination -(z i) * hW s v hv l i
  refine ⟨d, W, fun x => ?_, fun s v hv => ⟨h1 s v hv, ?_, h3 s v hv⟩⟩
  · ext l
    refine oddp (W l) (2 * d + 1) ⟨d, rfl⟩ x fun s => ?_
    by_cases x0 : x = 0
    · subst x0
      have h0 : MvPolynomial.eval (0 : V16) (W l) * MvPolynomial.eval (0 : V16) (W l) = 0 := by
        have := hW 0 (Pi.single 0 1) (by simp) l l
        simpa using this
      rw [smul_zero, h0, mul_zero]
    obtain ⟨r, v, -, hv, rfl⟩ := normalize x0
    rw [smul_smul, hW _ v hv, hW _ v hv]; ring
  · by_cases s0 : s = 0
    · subst s0; simp
    have t := D.tr v hv
    have sp : (s * s) ^ (2 * d + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero s0 s0)
    have e1 : R v *ᵥ ev W (s • v) = ev W (s • v) := by
      have := h3 s v hv (ev W (s • v))
      rw [h1 s v hv] at this
      exact smul_right_injective _ sp this
    have e2 : T v v * R v = c • R v := by
      rw [t.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t.i3, t.o13, t.o23, smul_zero, zero_add]
    have e3 : T v v *ᵥ ev W (s • v) = c • ev W (s • v) := by
      have := congrArg (fun M => M *ᵥ ev W (s • v)) e2
      simpa only [← mulVec_mulVec, e1, smul_mulVec] using this
    rw [Dat.hTs, smul_mulVec, e3, smul_smul, mul_comm c]

variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

/-- Eigenvectors give kernel vectors of the form. -/
lemma kerb {w : V16} (hw : T u u *ᵥ w = 0) {e : V16} (he : T w w *ᵥ e = (b * (w ⬝ᵥ w)) • e) :
    HH T b u w (Gi a b c P Q R u *ᵥ (Dat.Lm T u w *ᵥ e)) = 0 := by
  have h1 : (Dat.Lm T u w).transpose *ᵥ (Gi a b c P Q R u *ᵥ (Dat.Lm T u w *ᵥ e)) = T w w *ᵥ e := by
    rw [D.Tww hu hw]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have h2 : T u u *ᵥ (Gi a b c P Q R u *ᵥ (Dat.Lm T u w *ᵥ e)) = Dat.Lm T u w *ᵥ e := by
    rw [mulVec_mulVec, D.TG hu, mulVec_mulVec, D.NL hu hw]
  rw [HH, h1, h2, he, mulVec_smul, sub_self]

lemma rkP : (P u).rank = 3 := by
  have t := D.tr u hu
  have e := rank_proj t.s1 t.i1
  rw [D.t1 u hu] at e
  have : (P u).rank = p := by exact_mod_cast e
  have := D.pq; have := D.q4; have := D.r1; omega

/-- A zero space of dimension five is the full kernel. -/
lemma big (N : Submodule ℝ V16) (h5 : 5 ≤ Module.finrank ℝ N) (v : V16) (hv : Q u *ᵥ v = v)
    (hN : ∀ w ∈ N, T u u *ᵥ w = 0 ∧ HH T b u w v = 0) {w1 : V16} (hw1 : T u u *ᵥ w1 = 0) : HH T b u w1 v = 0 := by
  by_contra hne
  have t := D.tr u hu
  have Nv := D.Qfix hu hv
  obtain ⟨d, W, hodd, hW⟩ := D.facW
  let β : V16 →ₗ[ℝ] V16 := MX T b 1 u w1 v
  have eβ : ∀ w, β w = HP T b u w w1 v := fun w => by
    show (1 : M16) *ᵥ HP T b u w w1 v = _
    exact one_mulVec _
  let g : N →ₗ[ℝ] LinearMap.range (P u).mulVecLin := (((P u).mulVecLin ∘ₗ β) ∘ₗ N.subtype).codRestrict _ fun y => ⟨_, rfl⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℝ (LinearMap.range g) ≤ (P u).rank := Submodule.finrank_le _
  rw [D.rkP hu] at d2
  have d5 : 2 ≤ Module.finrank ℝ ((LinearMap.ker g).map N.subtype) := by rw [Submodule.finrank_map_subtype_eq]; omega
  let ℓ : V16 → ℝ := fun x => β x ⬝ᵥ Gi a b c P Q R u *ᵥ (Dat.Lm T u x *ᵥ ev W x)
  have ct : Continuous ℓ := by
    have c1 : Continuous β := β.continuous_of_finiteDimensional
    have c2 : Continuous (Dat.Lm T u) := (Dat.Lm T u).continuous_of_finiteDimensional
    exact c1.dotProduct (continuous_const.matrix_mulVec (c2.matrix_mulVec (ev_cont W)))
  obtain ⟨x, hxY, x0, hx⟩ := bu ct (fun x => by
    simp only [ℓ, map_neg, hodd, neg_mulVec, mulVec_neg, neg_neg, neg_dotProduct]) _ d5
  obtain ⟨⟨w, hwN⟩, hg, rfl⟩ := hxY
  obtain ⟨hw, hwv⟩ := hN w hwN
  have w0 : w ≠ 0 := x0
  have Pβ : P u *ᵥ β w = 0 := congrArg Subtype.val (show g ⟨w, hwN⟩ = 0 from hg)
  have hℓ : β w ⬝ᵥ Gi a b c P Q R u *ᵥ (Dat.Lm T u w *ᵥ ev W w) = 0 := hx
  have Nβ : (P u + Q u + R u) *ᵥ β w = β w := by rw [eβ]; exact D.HPfix hu b hw hw1 v
  have β0 : β w ≠ 0 := fun h => hne (D.gapS hu hw hw1 w0 v Nv hwv (by rw [← eβ]; exact h))
  obtain ⟨y, hy⟩ : ∃ y, y = Gi a b c P Q R u *ᵥ β w := ⟨_, rfl⟩
  have Ty : T u u *ᵥ y = β w := by rw [hy, mulVec_mulVec, D.TG hu, Nβ]
  have Ny : (P u + Q u + R u) *ᵥ y = y := by rw [hy, mulVec_mulVec, D.NG hu]
  obtain ⟨ξ, h1, h2⟩ := D.rep hu hw w0 y Ny
  have LL : ∀ e, β w ⬝ᵥ Gi a b c P Q R u *ᵥ (Dat.Lm T u w *ᵥ e) = ξ ⬝ᵥ T w w *ᵥ e := fun e => by
    rw [← sym_dot (D.Gt hu), ← hy, ← sym_dot (D.ht w w), h2, dotProduct_comm, adjL, dotProduct_comm]
  obtain ⟨s, v', hs0, hv', hwv'⟩ := normalize w0
  have t' := D.tr v' hv'
  have wn : w ⬝ᵥ w = s * s := by rw [hwv', Dat.hnn s hv']
  have sp : 0 < s * s := mul_self_pos.2 hs0
  obtain ⟨k1, k2, k3⟩ := hW s v' hv'
  rw [← hwv'] at k1 k2 k3
  -- the component of the simple eigenvalue
  have R0 : R v' *ᵥ ξ = 0 := by
    rw [LL, k2, dotProduct_smul, smul_eq_mul] at hℓ
    have h3 := (mul_eq_zero.1 hℓ).resolve_left (mul_ne_zero D.hc.ne' sp.ne')
    have := k3 ξ
    rw [dotProduct_comm, h3, zero_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ sp.ne')
  -- the component of the block
  have Q0 : Q v' *ᵥ ξ = 0 := by
    have he : T w w *ᵥ (Q v' *ᵥ ξ) = (b * (w ⬝ᵥ w)) • (Q v' *ᵥ ξ) := by
      have e2 : T v' v' * Q v' = b • Q v' := by
        rw [t'.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t'.i2, t'.o12, t'.o32, smul_zero, zero_add, add_zero]
      rw [wn, hwv', Dat.hTs, smul_mulVec, mulVec_mulVec, e2, smul_mulVec, smul_smul, mul_comm b]
    have h3 := LL (Q v' *ᵥ ξ)
    rw [eβ, D.HPkill hu hw hw1 v _ Nv (by rw [mulVec_mulVec, D.NG hu]) hwv (D.kerb hu hw he), he, dotProduct_smul, smul_eq_mul] at h3
    have h4 := (mul_eq_zero.1 h3.symm).resolve_left (mul_ne_zero D.hb.ne' (by rw [wn]; exact sp.ne'))
    rw [dotProduct_comm, Tr.sqf t'.s2 t'.i2] at h4
    exact dotProduct_self_eq_zero.1 h4
  -- the sign of the form
  have q1 : T u u *ᵥ y ⬝ᵥ y ≤ 0 := by
    have : T u u *ᵥ y ⬝ᵥ y = T w w *ᵥ ξ ⬝ᵥ ξ := by
      rw [← h1, adjL, ← h2, dotProduct_comm]
    rw [this, hwv', Dat.hTs, smul_mulVec, smul_dotProduct, t'.split, Q0, R0]
    simp only [dotProduct_zero, mul_zero, add_zero, smul_eq_mul]
    have := D.ha
    have := nn (P v' *ᵥ ξ)
    exact mul_nonpos_of_nonneg_of_nonpos sp.le (mul_nonpos_of_nonpos_of_nonneg D.ha.le this)
  have q2 : T u u *ᵥ y ⬝ᵥ y = b⁻¹ * (Q u *ᵥ β w ⬝ᵥ Q u *ᵥ β w) + c⁻¹ * (R u *ᵥ β w ⬝ᵥ R u *ᵥ β w) := by
    rw [Ty, dotProduct_comm, hy]
    simp only [Gi, add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, Tr.sqf t.s1 t.i1, Tr.sqf t.s2 t.i2, Tr.sqf t.s3 t.i3, Pβ, zero_dotProduct, mul_zero, zero_add]
  rw [q2] at q1
  have hb := inv_pos.2 D.hb
  have hc := inv_pos.2 D.hc
  have m1 := mul_nonneg hb.le (nn (Q u *ᵥ β w))
  have m2 := mul_nonneg hc.le (nn (R u *ᵥ β w))
  have z1 := dotProduct_self_eq_zero.1 ((mul_eq_zero.1 (by linarith : b⁻¹ * (Q u *ᵥ β w ⬝ᵥ Q u *ᵥ β w) = 0)).resolve_left hb.ne')
  have z2 := dotProduct_self_eq_zero.1 ((mul_eq_zero.1 (by linarith : c⁻¹ * (R u *ᵥ β w ⬝ᵥ R u *ᵥ β w) = 0)).resolve_left hc.ne')
  apply β0
  rw [← Nβ]
  simp only [add_mulVec, Pβ, z1, z2, add_zero]
end D3
end g3
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section g4
/-- A square root of a projection of rank at most m with m columns. -/
lemma colm {m : ℕ} {P : Matrix (Fin 16) (Fin 16) ℝ} (h1 : P.transpose = P) (h2 : P * P = P) (hr : P.rank ≤ m) :
    ∃ C : Matrix (Fin 16) (Fin m) ℝ, C * C.transpose = P ∧ P * C = C := by
  obtain ⟨x, e, k1, k2, k3, k4⟩ := spec h1
  have he : ∀ i, e i ≠ 0 → e i = 1 := by
    intro i hi
    have a1 := congrArg (fun M => M *ᵥ x i ⬝ᵥ x i) h2
    simp only [← mulVec_mulVec, k2, mulVec_smul, smul_dotProduct, k1, if_true, smul_eq_mul, mul_one] at a1
    exact mul_left_cancel₀ hi (by rw [a1, mul_one])
  rw [k4] at hr
  obtain ⟨f⟩ : Nonempty ({i // e i ≠ 0} ↪ Fin m) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]; exact hr
  classical
  let C : Matrix (Fin 16) (Fin m) ℝ := Matrix.of fun a s => ∑ i : {i // e i ≠ 0}, if f i = s then x i a else 0
  have hC : C * C.transpose = P := by
    have e1 : ∀ a b, (C * C.transpose) a b = ∑ i : {i // e i ≠ 0}, x i a * x i b := by
      intro a b
      simp only [Matrix.mul_apply, C, transpose_apply, of_apply, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases h : f i = s
        · rw [if_neg (show ¬ f j = s from fun h' => hj (f.injective (h'.trans h.symm))), mul_zero]
        · rw [if_neg h, zero_mul]
      · simp
    ext a b
    rw [e1]
    have e2 : P a b = ∑ i, (x i b) * (e i * x i a) := by
      have := congrFun (congrArg (fun v => P *ᵥ v) (k3 (Pi.single b 1))) a
      simp only [mulVec_sum, mulVec_smul, k2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one, mulVec_single_one] at this
      exact this
    rw [e2, ← Fintype.sum_subtype_add_sum_subtype (fun i => e i ≠ 0)]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ e i ≠ 0})) (fun i _ => by rw [not_not.1 i.2]; ring), add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [he i i.2]; ring
  refine ⟨C, hC, ?_⟩
  have z : (P * C - C) * (P * C - C).transpose = 0 := by
    have hC2 : ∀ X : Matrix (Fin 16) (Fin 16) ℝ, C * (C.transpose * X) = P * X := fun X => by rw [← Matrix.mul_assoc, hC]
    simp only [transpose_sub, transpose_mul, h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hC, hC2, h2, sub_self]
  have z' : (P * C - C) * (P * C - C).conjTranspose = 0 := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact z
  have := Matrix.self_mul_conjTranspose_eq_zero.1 z'
  exact sub_eq_zero.1 this

lemma ortC {m : ℕ} {P : M16} {C : Matrix (Fin 16) (Fin m) ℝ} (h1 : C * C.transpose = P) (h2 : P * C = C) (hr : P.rank = m) : C.transpose * C = 1 := by
  have r1 : m ≤ (C.transpose * C).rank := by
    rw [Matrix.rank_transpose_mul_self]
    have h := Matrix.rank_mul_le_left C C.transpose
    rw [h1, hr] at h
    exact h
  have hd := det_of_rank r1
  have e : (C.transpose * C) * (C.transpose * C) = C.transpose * C := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, h1, h2]
  have := congrArg (fun M => (C.transpose * C)⁻¹ * M) e
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul] at this

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D
variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

lemma rkQ : (Q u).rank = 4 := by
  have t := D.tr u hu
  have e := rank_proj t.s2 t.i2
  rw [D.t2 u hu, D.q4] at e
  exact_mod_cast e
lemma rkPR : (P u + R u).rank = 4 := by
  have t := D.tr u hu
  have e := rank_proj (W := P u + R u) (by rw [transpose_add, t.s1, t.s3]) (by
    simp only [Matrix.add_mul, Matrix.mul_add, t.i1, t.i3, t.o13, t.o31, add_zero, zero_add])
  rw [trace_add, D.t1 u hu, D.t3 u hu] at e
  have e' : (P u + R u).rank = p + r := by exact_mod_cast e
  have := D.pq; have := D.q4; have := D.r1; omega
lemma rkN : (P u + Q u + R u).rank = 8 := by
  have t := D.tr u hu
  have e := rank_proj t.Nt t.NN
  rw [trace_add, trace_add, D.t1 u hu, D.t2 u hu, D.t3 u hu] at e
  have e' : (P u + Q u + R u).rank = p + q + r := by exact_mod_cast e
  rw [e', D.pq]
lemma rkK : (1 - (P u + Q u + R u)).rank = 8 := by
  have t := D.tr u hu
  have e := rank_proj (W := 1 - (P u + Q u + R u)) (by rw [transpose_sub, transpose_one, t.Nt]) (by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, t.NN]; simp)
  rw [trace_sub, trace_one, trace_add, trace_add, D.t1 u hu, D.t2 u hu, D.t3 u hu, Fintype.card_fin] at e
  have h8 : (p : ℝ) + q + r = 8 := by exact_mod_cast D.pq
  rw [h8] at e
  have : (((1 - (P u + Q u + R u)).rank : ℕ) : ℝ) = (8 : ℕ) := by rw [e]; norm_num
  exact_mod_cast this

/-- Decomposition along the kernel of the form. -/
lemma dec {w : V16} (hw : T u u *ᵥ w = 0) (w0 : w ≠ 0) (inj : ∀ v, Q u *ᵥ v = v → HH T b u w v ⬝ᵥ v = 0 → v = 0) (y : V16)
    (hy : (P u + Q u + R u) *ᵥ y = y) : ∃ v k, Q u *ᵥ v = v ∧ HH T b u w k = 0 ∧ y = v + k := by
  have t := D.tr u hu
  obtain ⟨s, v', hs0, hv', hwv'⟩ := normalize w0
  have t' := D.tr v' hv'
  have wn : w ⬝ᵥ w = s * s := by rw [hwv', Dat.hnn s hv']
  have sp : 0 < s * s := mul_self_pos.2 hs0
  have e2 : T w w * Q v' = (b * (w ⬝ᵥ w)) • Q v' := by
    have : T v' v' * Q v' = b • Q v' := by
      rw [t'.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t'.i2, t'.o12, t'.o32, smul_zero, zero_add, add_zero]
    rw [wn, hwv', Dat.hTs, Matrix.smul_mul, this, smul_smul, mul_comm b]
  obtain ⟨B, hB⟩ : ∃ B, B = Gi a b c P Q R u * (Dat.Lm T u w * Q v') := ⟨_, rfl⟩
  have Bx : ∀ x, HH T b u w (B *ᵥ x) = 0 := fun x => by
    have he : T w w *ᵥ (Q v' *ᵥ x) = (b * (w ⬝ᵥ w)) • (Q v' *ᵥ x) := by rw [mulVec_mulVec, e2, smul_mulVec]
    have := D.kerb hu hw he
    rw [hB]; simpa only [mulVec_mulVec] using this
  have rB : 4 ≤ B.rank := by
    rw [← D.rkQ hv', ← rank_smul' (Q v') (mul_ne_zero D.hb.ne' (by rw [wn]; exact sp.ne') : b * (w ⬝ᵥ w) ≠ 0), ← e2, D.Tww hu hw, hB]
    simp only [Matrix.mul_assoc]
    exact Matrix.rank_mul_le_right _ _
  have NB : (P u + Q u + R u) * B = B := by rw [hB, ← Matrix.mul_assoc, D.NG hu]
  have NQ : (P u + Q u + R u) * Q u = Q u := by simp only [Matrix.add_mul, t.i2, t.o12, t.o32, zero_add, add_zero]
  have bot : LinearMap.range (Q u).mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩
    simp only [mulVecLin_apply] at hz ⊢
    refine (Submodule.mem_bot ℝ).2 (inj _ (by rw [mulVec_mulVec, t.i2]) ?_)
    rw [← hz, Bx, zero_dotProduct]
  have s1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Q u).mulVecLin) (LinearMap.range B.mulVecLin)
  rw [bot, finrank_bot, add_zero] at s1
  have s2 : LinearMap.range (Q u).mulVecLin ⊔ LinearMap.range B.mulVecLin ≤ LinearMap.range (P u + Q u + R u).mulVecLin := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩; exact ⟨Q u *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, NQ]⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨B *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, NB]⟩
  have s3 := Submodule.eq_of_le_of_finrank_le s2 (by
    have q1 : Module.finrank ℝ (LinearMap.range (Q u).mulVecLin) = 4 := D.rkQ hu
    have q2 : 4 ≤ Module.finrank ℝ (LinearMap.range B.mulVecLin) := rB
    have q3 : Module.finrank ℝ (LinearMap.range (P u + Q u + R u).mulVecLin) = 8 := D.rkN hu
    omega)
  have : y ∈ LinearMap.range (Q u).mulVecLin ⊔ LinearMap.range B.mulVecLin := by rw [s3]; exact ⟨y, hy⟩
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨z, rfl⟩, h⟩ := Submodule.mem_sup.1 this
  exact ⟨Q u *ᵥ x, B *ᵥ z, by rw [mulVec_mulVec, t.i2], Bx z, h.symm⟩
end D3

/-- Eight squares are not four squares, with a common denominator. -/
lemma no4 (g : Fin 4 → MvPolynomial (Fin 8) ℝ) (e : MvPolynomial (Fin 8) ℝ) (he : e ≠ 0)
    (h : ∑ i, g i * g i = e * e * ∑ i, MvPolynomial.X i * MvPolynomial.X i) : False := by
  apply OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.G.Cas.cassels 7
  let φ := algebraMap (MvPolynomial (Fin 8) ℝ) (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.G.Cas.MvRatFunc (Fin 8) ℝ)
  have h0 : φ e ≠ 0 := fun h => he (IsFractionRing.injective (MvPolynomial (Fin 8) ℝ) (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.G.Cas.MvRatFunc (Fin 8) ℝ) (h.trans (map_zero _).symm))
  refine ⟨![φ (g 0) / φ e, φ (g 1) / φ e, φ (g 2) / φ e, φ (g 3) / φ e, 0, 0, 0], ?_⟩
  have k := congrArg φ h
  rw [map_mul φ (e * e), map_mul, Fin.sum_univ_four] at k
  simp only [map_add, map_mul] at k
  have e7 : ∀ x0 x1 x2 x3 : OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.G.Cas.MvRatFunc (Fin 8) ℝ, ∑ i, (![x0, x1, x2, x3, 0, 0, 0] : Fin 7 → _) i * (![x0, x1, x2, x3, 0, 0, 0] : Fin 7 → _) i =
      x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 := fun x0 x1 x2 x3 => by
    simp [Fin.sum_univ_succ]; ring
  rw [e7]
  refine mul_left_cancel₀ (mul_ne_zero h0 h0) ?_
  refine k.symm.trans ?_
  field_simp
end g4
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section g4b

lemma adjT {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : M *ᵥ x ⬝ᵥ y = x ⬝ᵥ M.transpose *ᵥ y := by
  rw [mulVec_transpose, dotProduct_comm x, ← dotProduct_mulVec, dotProduct_comm]

/-- The matrix of the polar form at the base point. -/
private noncomputable def Mh (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (l : ℝ) (u x : V16) : M16 :=
  Dat.Lm T u u * (Dat.Lm T u x).transpose + Dat.Lm T u x * (Dat.Lm T u u).transpose - (2 * l * (u ⬝ᵥ x)) • T u u

lemma Mhv (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (l : ℝ) (u x z : V16) : Mh T l u x *ᵥ z = HP T l u u x z := by
  simp only [Mh, HP, sub_mulVec, add_mulVec, smul_mulVec, mulVec_mulVec]

/-- A linear family of matrices of size four. -/
private def Yf (Y : Fin 8 → Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 8 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := ∑ k, ξ k • Y k

lemma Yf_add (Y : Fin 8 → Matrix (Fin 4) (Fin 4) ℝ) (ξ η : Fin 8 → ℝ) : Yf Y (ξ + η) = Yf Y ξ + Yf Y η := by
  simp only [Yf, Pi.add_apply, add_smul, Finset.sum_add_distrib]
lemma Yf_smul (Y : Fin 8 → Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) (ξ : Fin 8 → ℝ) : Yf Y (t • ξ) = t • Yf Y ξ := by
  simp only [Yf, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- A singular linear family has a kernel vector for a subspace of dimension five. -/
lemma sing (Y : Fin 8 → Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ ξ, (Yf Y ξ).det = 0) :
    ∃ e : Fin 4 → ℝ, e ≠ 0 ∧ ∃ N : Submodule ℝ (Fin 8 → ℝ), 5 ≤ Module.finrank ℝ N ∧ ∀ ξ ∈ N, Yf Y ξ *ᵥ e = 0 := by
  obtain ⟨x, -, hm⟩ := (measure fun ξ : Fin 8 → ℝ => 4 - (Yf Y ξ).rank).wf.has_min Set.univ ⟨0, trivial⟩
  have le4 : ∀ ξ, (Yf Y ξ).rank ≤ 4 := fun ξ => Matrix.rank_le_width _
  have hmax : ∀ ξ, (Yf Y ξ).rank ≤ (Yf Y x).rank := fun ξ => by
    have h1 : ¬ (4 - (Yf Y ξ).rank < 4 - (Yf Y x).rank) := hm ξ trivial
    have := le4 ξ
    have := le4 x
    omega
  obtain ⟨e, e0, he⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (h x)
  have r3 : (Yf Y x).rank ≤ 3 := by
    by_contra hc
    have := det_of_rank (A := Yf Y x) (by omega)
    rw [h x] at this
    exact not_isUnit_zero this
  have rg : ∀ η, ∃ z, Yf Y x *ᵥ z = Yf Y η *ᵥ e := fun η => by
    have := lim_range (fun t => Yf Y x + t • Yf Y η) (fun _ => Yf Y η *ᵥ e) (by fun_prop) continuous_const
      (Filter.Eventually.of_forall fun t => by
        simp only [zero_smul, add_zero]
        rw [← Yf_smul, ← Yf_add]; exact hmax _) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      refine ⟨t⁻¹ • e, ?_⟩
      rw [mulVec_smul, add_mulVec, he, zero_add, smul_mulVec, smul_smul, inv_mul_cancel₀ ht', one_smul])
    simpa using this
  let g : (Fin 8 → ℝ) →ₗ[ℝ] LinearMap.range (Yf Y x).mulVecLin :=
    LinearMap.codRestrict _ { toFun := fun η => Yf Y η *ᵥ e, map_add' := fun η ζ => by rw [Yf_add, add_mulVec], map_smul' := fun t η => by rw [Yf_smul, smul_mulVec]; rfl } rg
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℝ (LinearMap.range g) ≤ (Yf Y x).rank := Submodule.finrank_le _
  rw [Module.finrank_fin_fun] at d1
  exact ⟨e, e0, LinearMap.ker g, by omega, fun ξ hξ => congrArg Subtype.val (show g ξ = 0 from hξ)⟩

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D
variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

/-- Some vector of the block is an eigenvector for each kernel vector. -/
theorem exZ : ∃ z, Q u *ᵥ z = z ∧ z ≠ 0 ∧ ∀ w, T u u *ᵥ w = 0 → HH T b u w z = 0 := by
  have t := D.tr u hu
  have A0 := D.cA hu
  have B0 := D.cB hu
  obtain ⟨F, F1, F2⟩ := colm t.s2 t.i2 (D.rkQ hu).le
  have F3 := ortC F1 F2 (D.rkQ hu)
  obtain ⟨C2, C1, C3⟩ := colm (P := P u + R u) (by rw [transpose_add, t.s1, t.s3]) (by
    simp only [Matrix.add_mul, Matrix.mul_add, t.i1, t.i3, t.o13, t.o31, add_zero, zero_add]) (D.rkPR hu).le
  obtain ⟨K, K1, K2⟩ := colm (P := 1 - (P u + Q u + R u)) (by rw [transpose_sub, transpose_one, t.Nt]) (by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, t.NN]; simp) (D.rkK hu).le
  have K3 := ortC K1 K2 (D.rkK hu)
  obtain ⟨α, hα⟩ : ∃ α, α = Real.sqrt ((a * (a - b))⁻¹) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ α, α = Real.sqrt ((c * (c - b))⁻¹) := ⟨_, rfl⟩
  have α2 : α * α = (a * (a - b))⁻¹ := by rw [hα, Real.mul_self_sqrt (inv_pos.2 A0).le]
  have γ2 : γ * γ = (c * (c - b))⁻¹ := by rw [hγ, Real.mul_self_sqrt (inv_pos.2 B0).le]
  obtain ⟨E, hE⟩ : ∃ E, E = (α • P u + γ • R u) * C2 := ⟨_, rfl⟩
  have E1 : E * E.transpose = (a * (a - b))⁻¹ • P u + (c * (c - b))⁻¹ • R u := by
    rw [hE, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C2, C1, transpose_add, transpose_smul, transpose_smul, t.s1, t.s3, ← α2, ← γ2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t.i1, t.i3, t.o13, t.o31, smul_zero, add_zero, zero_add, smul_smul]
  have QF : ∀ e, Q u *ᵥ (F *ᵥ e) = F *ᵥ e := fun e => by rw [mulVec_mulVec, F2]
  have Fe : ∀ v, Q u *ᵥ v = v → v = F *ᵥ (F.transpose *ᵥ v) := fun v hv => by rw [mulVec_mulVec, F1, hv]
  have F0 : ∀ e, F *ᵥ e = 0 → e = 0 := fun e he => by
    have := congrArg (fun v => F.transpose *ᵥ v) he
    simpa only [mulVec_mulVec, F3, one_mulVec, mulVec_zero] using this
  have TK : ∀ ξ, T u u *ᵥ (K *ᵥ ξ) = 0 := fun ξ => by
    rw [← K2, ← mulVec_mulVec, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, t.AN, sub_self, zero_mulVec]
  have Kn : ∀ ξ, K *ᵥ ξ ⬝ᵥ K *ᵥ ξ = ξ ⬝ᵥ ξ := fun ξ => by
    rw [adjT, mulVec_mulVec, K3, one_mulVec]
  have Ks : ∀ ξ, K *ᵥ ξ = ∑ k, ξ k • (K *ᵥ Pi.single k 1) := fun ξ => by
    conv_lhs => rw [show ξ = ∑ k, ξ k • (Pi.single k 1 : Fin 8 → ℝ) from by funext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [mulVec_sum, mulVec_smul]
  have Kon : ∀ w, T u u *ᵥ w = 0 → w = K *ᵥ (K.transpose *ᵥ w) := fun w hw => by
    rw [mulVec_mulVec, K1, sub_mulVec, one_mulVec, ← D.GT' hu, ← mulVec_mulVec, hw, mulVec_zero, sub_zero]
  obtain ⟨Y, hY⟩ : ∃ Y : Fin 8 → Matrix (Fin 4) (Fin 4) ℝ, Y = fun k => E.transpose * Mh T b u (K *ᵥ Pi.single k 1) * F := ⟨_, rfl⟩
  have Yv : ∀ ξ, Yf Y ξ = E.transpose * Mh T b u (K *ᵥ ξ) * F := fun ξ => by
    have e : Mh T b u (K *ᵥ ξ) = ∑ k, ξ k • Mh T b u (K *ᵥ Pi.single k 1) := by
      rw [Ks]
      simp only [Mh, map_sum, map_smul, transpose_sum, transpose_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, dotProduct_sum, dotProduct_smul,
        smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_smul, smul_smul, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by congr 1; ring
    rw [e, Yf, hY]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  -- the form on the block
  have sx : ∀ ξ e, Yf Y ξ *ᵥ e ⬝ᵥ Yf Y ξ *ᵥ e = HH T b u (K *ᵥ ξ) (F *ᵥ e) ⬝ᵥ (F *ᵥ e) := fun ξ e => by
    rw [D.secX hu (TK ξ) (QF e), Yv, ← mulVec_mulVec, ← mulVec_mulVec, Mhv]
    obtain ⟨β, hβ⟩ : ∃ β, β = HP T b u u (K *ᵥ ξ) (F *ᵥ e) := ⟨_, rfl⟩
    rw [← hβ, adjT, transpose_transpose, mulVec_mulVec, E1, dotProduct_comm, add_mulVec, smul_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_dotProduct,
      Tr.sqf t.s1 t.i1, Tr.sqf t.s3 t.i3, smul_eq_mul, smul_eq_mul]
  have sp : ∀ ξ e e', Yf Y ξ *ᵥ e ⬝ᵥ Yf Y ξ *ᵥ e' = HH T b u (K *ᵥ ξ) (F *ᵥ e) ⬝ᵥ (F *ᵥ e') := fun ξ e e' => by
    have k := sx ξ (e + e')
    rw [mulVec_add, mulVec_add, HaddL] at k
    simp only [add_dotProduct, dotProduct_add] at k
    rw [sx ξ e, sx ξ e', D.HsymL b u _ (F *ᵥ e') (F *ᵥ e), dotProduct_comm (Yf Y ξ *ᵥ e') (Yf Y ξ *ᵥ e)] at k
    linarith
  by_cases hs : ∀ ξ, (Yf Y ξ).det = 0
  · -- the singular case
    obtain ⟨e, e0, N, hN, he⟩ := sing Y hs
    refine ⟨F *ᵥ e, QF e, fun h => e0 (F0 e h), fun w hw => ?_⟩
    have iK : Function.Injective K.mulVecLin := fun x y hxy => by
      have := congrArg (fun v => K.transpose *ᵥ v) (show K *ᵥ x = K *ᵥ y from hxy)
      simpa only [mulVec_mulVec, K3, one_mulVec] using this
    refine D.big hu (N.map K.mulVecLin) (by rw [← (Submodule.equivMapOfInjective K.mulVecLin iK N).finrank_eq]; exact hN) _ (QF e) ?_ hw
    rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨TK ξ, D.zerob hu (TK ξ) _ (D.Qfix hu (QF e)) ?_⟩
    have := sx ξ e
    rw [he ξ hξ, zero_dotProduct] at this
    exact this.symm
  · -- the regular case
    exfalso
    push Not at hs
    obtain ⟨ξ0, h0⟩ := hs
    obtain ⟨d, W, -, hW⟩ := D.facW
    let zz : (Fin 8 → ℝ) → (Fin 4 → ℝ) := fun ξ => (F.transpose * Gi a b c P Q R u * Dat.Lm T u (K *ᵥ ξ)) *ᵥ ev W (K *ᵥ ξ)
    have core : ∀ ξ, (Yf Y ξ).det ≠ 0 → ((c - b) * b ^ 2) * ((Yf Y ξ).adjugate.transpose *ᵥ zz ξ ⬝ᵥ (Yf Y ξ).adjugate.transpose *ᵥ zz ξ) =
        c * ((Yf Y ξ).det ^ 2 * (ξ ⬝ᵥ ξ) ^ (2 * d + 1)) := by
      intro ξ hd
      obtain ⟨M, hM⟩ : ∃ M, M = Yf Y ξ := ⟨_, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, x = K *ᵥ ξ := ⟨_, rfl⟩
      have Tx : T u u *ᵥ x = 0 := by rw [hx]; exact TK ξ
      have xn : x ⬝ᵥ x = ξ ⬝ᵥ ξ := by rw [hx]; exact Kn ξ
      have x0 : x ≠ 0 := fun h => hd (by
        have z0 : ξ = 0 := dotProduct_self_eq_zero.1 (by rw [← xn, h, zero_dotProduct])
        rw [z0]
        have : Yf Y 0 = 0 := by simp [Yf]
        rw [this]; exact Matrix.det_zero)
      have np : 0 < x ⬝ᵥ x := lt_of_not_ge fun h => x0 (nz h)
      obtain ⟨n, hn⟩ : ∃ n, n = x ⬝ᵥ x := ⟨_, rfl⟩
      obtain ⟨s, v', hs0, hv', hwv'⟩ := normalize x0
      have ns : n = s * s := by rw [hn, hwv', Dat.hnn s hv']
      obtain ⟨k1, k2, -⟩ := hW s v' hv'
      rw [← hwv', ← ns] at k1 k2
      obtain ⟨ω, hω⟩ : ∃ ω, ω = ev W x := ⟨_, rfl⟩
      rw [← hω] at k1 k2
      obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Gi a b c P Q R u *ᵥ (Dat.Lm T u x *ᵥ ω) := ⟨_, rfl⟩
      have ez : zz ξ = F.transpose *ᵥ ζ := by
        simp only [zz, ← hx, ← hω, hζ, mulVec_mulVec, Matrix.mul_assoc]
      have Nζ : (P u + Q u + R u) *ᵥ ζ = ζ := by rw [hζ, mulVec_mulVec, D.NG hu]
      have h1 : Dat.Lm T u x *ᵥ ω = T u u *ᵥ ζ := by rw [hζ, mulVec_mulVec, D.TG hu, mulVec_mulVec, D.NL hu Tx]
      have h2 : T x x *ᵥ ω = (Dat.Lm T u x).transpose *ᵥ ζ := by
        rw [D.Tww hu Tx, hζ]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      have Hζ : HH T b u x ζ = ((c - b) * n) • (T u u *ᵥ ζ) := by
        rw [D.Hr hu Tx b h1 h2, k2, ← hn, ← sub_smul, mulVec_smul, h1]; congr 1; ring
      have Tζ : T u u *ᵥ ζ ⬝ᵥ ζ = c * n * n ^ (2 * d + 1) := by
        rw [← h1, adjL, ← h2, k2, dotProduct_smul, k1, smul_eq_mul]
      obtain ⟨v, k, hv, hk, hvk⟩ := D.dec hu Tx x0 (fun v hv h => by
        rw [Fe v hv, hx, ← sx, ← hM] at h
        have h3 := dotProduct_self_eq_zero.1 h
        have h4 : F.transpose *ᵥ v = 0 := by
          by_contra h5
          exact hd (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, h5, by rw [← hM]; exact h3⟩)
        rw [Fe v hv, h4, mulVec_zero]) ζ Nζ
      obtain ⟨e, he⟩ : ∃ e, e = F.transpose *ᵥ v := ⟨_, rfl⟩
      have hve : v = F *ᵥ e := by rw [he]; exact Fe v hv
      have Hv : HH T b u x v = ((c - b) * n) • (T u u *ᵥ ζ) := by
        rw [← Hζ, hvk, HaddL, hk, add_zero]
      have Me : M.transpose *ᵥ (M *ᵥ e) = ((c - b) * n * b) • (F.transpose *ᵥ ζ) := by
        have g : ∀ e', M.transpose *ᵥ (M *ᵥ e) ⬝ᵥ e' = (((c - b) * n * b) • (F.transpose *ᵥ ζ)) ⬝ᵥ e' := fun e' => by
          have g1 : T u u *ᵥ (F *ᵥ e') = b • (F *ᵥ e') := by
            have e2 : T u u * Q u = b • Q u := by
              rw [t.hJ]; simp only [Matrix.add_mul, Matrix.smul_mul, t.i2, t.o12, t.o32, smul_zero, zero_add, add_zero]
            rw [← QF e', mulVec_mulVec, e2, smul_mulVec]
          rw [adjT, transpose_transpose, hM, sp ξ e e', ← hx, ← hve, Hv, smul_dotProduct, smul_dotProduct, sym_dot (D.ht u u), g1, dotProduct_smul,
            dotProduct_comm ζ, adjT, dotProduct_comm e', smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring
        funext i
        have := g (Pi.single i 1)
        rwa [dotProduct_single, dotProduct_single, mul_one, mul_one] at this
      have M2 : M *ᵥ e ⬝ᵥ M *ᵥ e = (c - b) * n * (c * n * n ^ (2 * d + 1)) := by
        rw [hM, sx, ← hx, ← hve, D.HsymL b u x v v]
        have g1 : HH T b u x v ⬝ᵥ k = 0 := by rw [D.HsymL, hk, zero_dotProduct]
        have g2 : HH T b u x v ⬝ᵥ ζ = HH T b u x v ⬝ᵥ v := by
          conv_lhs => rw [hvk]
          rw [dotProduct_add, g1, add_zero]
        rw [← g2, Hv, smul_dotProduct, Tζ, smul_eq_mul]
      have M3 : M.det • (M *ᵥ e) = ((c - b) * n * b) • (M.adjugate.transpose *ᵥ (F.transpose *ᵥ ζ)) := by
        rw [← mulVec_smul M.adjugate.transpose, ← Me, mulVec_mulVec (M *ᵥ e), ← transpose_mul, mul_adjugate, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
      have M4 := congrArg (fun z => z ⬝ᵥ z) M3
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at M4
      rw [M2] at M4
      rw [← hM, ez, ← xn, ← hn]
      have cb : (c - b) * n ^ 2 ≠ 0 := mul_ne_zero (sub_ne_zero.2 D.bl.ne') (pow_ne_zero 2 (by rw [hn]; exact np.ne'))
      refine mul_left_cancel₀ cb ?_
      linear_combination -M4
    -- polynomial form
    let YY : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 8) ℝ) := Matrix.of fun i j => ∑ k, MvPolynomial.X k * MvPolynomial.C (Y k i j)
    have eY : ∀ ξ, YY.map (MvPolynomial.eval ξ) = Yf Y ξ := fun ξ => by
      ext i j; simp [YY, Yf, Matrix.sum_apply]
    let WK : Fin 16 → MvPolynomial (Fin 8) ℝ := fun l => MvPolynomial.aeval (fun l' => ∑ k, MvPolynomial.X k * MvPolynomial.C (K l' k)) (W l)
    have eW : ∀ ξ l, MvPolynomial.eval ξ (WK l) = ev W (K *ᵥ ξ) l := fun ξ l => by
      simp only [WK, ev, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
      have e1 : (MvPolynomial.eval ξ).comp (algebraMap ℝ (MvPolynomial (Fin 8) ℝ)) = RingHom.id ℝ := RingHom.ext fun r => MvPolynomial.eval_C r
      have e2 : (fun l' => (MvPolynomial.eval ξ) (∑ k, MvPolynomial.X k * MvPolynomial.C (K l' k))) = K *ᵥ ξ := by
        funext l'
        rw [map_sum]
        show _ = ∑ k, K l' k * ξ k
        exact Finset.sum_congr rfl fun k _ => by rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_comm]
      rw [e1, e2]; rfl
    let zp : Fin 4 → MvPolynomial (Fin 8) ℝ := fun j => ∑ k, ∑ l, MvPolynomial.X k * MvPolynomial.C ((F.transpose * Gi a b c P Q R u * Dat.Lm T u (K *ᵥ Pi.single k 1)) j l) * WK l
    have ezp : ∀ ξ j, MvPolynomial.eval ξ (zp j) = zz ξ j := fun ξ j => by
      have e : F.transpose * Gi a b c P Q R u * Dat.Lm T u (K *ᵥ ξ) = ∑ k, ξ k • (F.transpose * Gi a b c P Q R u * Dat.Lm T u (K *ᵥ Pi.single k 1)) := by
        rw [Ks]; simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul]
      simp only [zp, zz, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, eW]
      rw [e, sum_mulVec, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    let gp : Fin 4 → MvPolynomial (Fin 8) ℝ := fun i => ∑ j, YY.adjugate j i * zp j
    have egp : ∀ ξ i, MvPolynomial.eval ξ (gp i) = ((Yf Y ξ).adjugate.transpose *ᵥ zz ξ) i := fun ξ i => by
      have : (YY.adjugate).map (MvPolynomial.eval ξ) = (Yf Y ξ).adjugate := by
        rw [← eY]; exact RingHom.map_adjugate (MvPolynomial.eval ξ) YY
      simp only [gp, map_sum, map_mul, ezp, mulVec, dotProduct, transpose_apply, ← this, Matrix.map_apply]
    have edet : ∀ ξ, MvPolynomial.eval ξ YY.det = (Yf Y ξ).det := fun ξ => by
      rw [RingHom.map_det, ← eY]; rfl
    let qq : MvPolynomial (Fin 8) ℝ := ∑ i, MvPolynomial.X i * MvPolynomial.X i
    have eq8 : ∀ ξ, MvPolynomial.eval ξ qq = ξ ⬝ᵥ ξ := fun ξ => by simp [qq, dotProduct]
    have dne : YY.det ≠ 0 := fun h => h0 (by rw [← edet, h, map_zero])
    have qne : qq ≠ 0 := fun h => by
      have := eq8 (Pi.single 0 1)
      rw [h] at this; simp at this
    have k0 : 0 < (c - b) * b ^ 2 / c := div_pos (mul_pos (sub_pos.2 D.bl) (pow_pos D.hb 2)) D.hc
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.sqrt ((c - b) * b ^ 2 / c) := ⟨_, rfl⟩
    have τ2 : τ * τ = (c - b) * b ^ 2 / c := by rw [hτ, Real.mul_self_sqrt k0.le]
    refine no4 (fun i => MvPolynomial.C τ * gp i) (YY.det * qq ^ d) (mul_ne_zero dne (pow_ne_zero _ qne)) ?_
    refine mul_left_cancel₀ dne (MvPolynomial.funext fun ξ => ?_)
    rw [map_mul, map_mul, edet]
    by_cases hd : (Yf Y ξ).det = 0
    · rw [hd, zero_mul, zero_mul]
    congr 1
    have k := core ξ hd
    have e1 : MvPolynomial.eval ξ (∑ i, MvPolynomial.C τ * gp i * (MvPolynomial.C τ * gp i)) =
        (τ * τ) * ((Yf Y ξ).adjugate.transpose *ᵥ zz ξ ⬝ᵥ (Yf Y ξ).adjugate.transpose *ᵥ zz ξ) := by
      simp only [map_sum, map_mul, MvPolynomial.eval_C, egp, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : MvPolynomial.eval ξ (YY.det * qq ^ d * (YY.det * qq ^ d) * ∑ i, MvPolynomial.X i * MvPolynomial.X i) = (Yf Y ξ).det ^ 2 * (ξ ⬝ᵥ ξ) ^ (2 * d + 1) := by
      rw [show (∑ i, MvPolynomial.X i * MvPolynomial.X i : MvPolynomial (Fin 8) ℝ) = qq from rfl]
      simp only [map_mul, map_pow, edet, eq8]; ring
    have hc := D.hc.ne'
    rw [e1, e2, τ2]
    field_simp
    linear_combination k
end D3
end g4b
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section m3b
namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D
variable {u : V16} (hu : u ⬝ᵥ u = 1)
include hu

/-- Rigidity of the negative block. -/
lemma rigid {w1 : V16} (hw1 : T u u *ᵥ w1 = 0) (v : V16) (hv : P u *ᵥ v = v) : HH T a u w1 v = 0 := by
  have t := D.tr u hu
  have Lu : Dat.Lm T u u = -T u u := mext fun y => by rw [Dat.Lspec, D.bianchi, neg_mulVec]
  have Tv : T u u *ᵥ v = a • v := by rw [← hv, mulVec_mulVec, t.JP, smul_mulVec]
  have Hu : HH T a u u v = 0 := by
    rw [HH, Lu, transpose_neg, D.ht, neg_mulVec, neg_mulVec, mulVec_neg, neg_neg, Tv, mulVec_smul, Tv, hu, mul_one, sub_self]
  have Ku := D.self0 u
  obtain ⟨z0, z1', z2', z3'⟩ := D.exZ hu
  obtain ⟨s0', z, hs0', hz1, hz0⟩ := normalize z2'
  have Qz : Q u *ᵥ z = z := by
    rw [hz0, mulVec_smul] at z1'; exact smul_right_injective _ hs0' z1'
  have Hz : ∀ w, T u u *ᵥ w = 0 → HH T b u w z = 0 := fun w hw => by
    have := z3' w hw
    rw [hz0, HsmL] at this; exact (smul_eq_zero.1 this).resolve_left hs0'
  have vz : T u u *ᵥ z ⬝ᵥ v = 0 := by
    rw [sym_dot (D.ht u u), Tv, dotProduct_smul, ← Qz, sym_dot t.s2, ← hv, mulVec_mulVec, t.o21, zero_mulVec, dotProduct_zero, smul_zero]
  have Ha : ∀ w, T u u *ᵥ w = 0 → z ⬝ᵥ HH T a u w v = 0 := fun w hw => by
    rw [dotProduct_comm, D.HsymL]
    have e : HH T a u w z = HH T b u w z + ((b - a) * (w ⬝ᵥ w)) • (T u u *ᵥ z) := by simp only [HH]; module
    rw [e, Hz w hw, zero_add, smul_dotProduct, vz, smul_zero]
  have Hb : ∀ w w', T u u *ᵥ w = 0 → T u u *ᵥ w' = 0 → z ⬝ᵥ HP T a u w w' v = 0 := fun w w' hw hw' => by
    have := D.ker_add hu hw hw' 1
    rw [one_smul] at this
    rw [HPe, dotProduct_sub, dotProduct_sub, Ha _ this, Ha _ hw, Ha _ hw', sub_zero, sub_zero]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Q u + R u - vecMulVec z z := ⟨_, rfl⟩
  have ZQ : ∀ x, z ⬝ᵥ x = 0 → Z *ᵥ x = (Q u + R u) *ᵥ x := fun x hx => by
    rw [hZ, sub_mulVec, vecMulVec_mulVec, hx]; simp
  have rq : Z.rank ≤ 4 := by
    have zR : R u *ᵥ z = 0 := by rw [← Qz, mulVec_mulVec, t.o32, zero_mulVec]
    have m1 : (Q u + R u) * vecMulVec z z = vecMulVec z z := by rw [mul_vecMulVec, add_mulVec, Qz, zR, add_zero]
    have m2 : vecMulVec z z * (Q u + R u) = vecMulVec z z := by
      have := congrArg Matrix.transpose m1
      rwa [transpose_mul, transpose_vecMulVec, transpose_add, t.s2, t.s3] at this
    have m3 : vecMulVec z z * vecMulVec z z = vecMulVec z z := by rw [mul_vecMulVec, vecMulVec_mulVec, hz1]; simp
    have e := rank_proj (W := Z) (by rw [hZ, transpose_sub, transpose_add, t.s2, t.s3, transpose_vecMulVec]) (by
      rw [hZ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, m1, m2, m3]
      simp only [Matrix.add_mul, Matrix.mul_add, t.i2, t.i3, t.o23, t.o32, add_zero, zero_add, sub_self, sub_zero])
    rw [hZ, trace_sub, trace_add, D.t2 u hu, D.t3 u hu, trace_vecMulVec, hz1, D.q4, D.r1, ← hZ] at e
    have : ((Z.rank : ℕ) : ℝ) = (4 : ℕ) := by rw [e]; norm_num
    exact (by exact_mod_cast this : Z.rank = 4).le
  -- a subspace of dimension four on which the form is zero
  have k1 := LinearMap.finrank_range_add_finrank_ker (T u u).mulVecLin
  rw [Module.finrank_fin_fun] at k1
  have k2 : Module.finrank ℝ (LinearMap.range (T u u).mulVecLin) = 8 := D.hr u (D.u0 hu)
  let g : LinearMap.ker (T u u).mulVecLin →ₗ[ℝ] LinearMap.range Z.mulVecLin :=
    ((MX T a Z u u v) ∘ₗ (LinearMap.ker (T u u).mulVecLin).subtype).codRestrict _ fun y => ⟨_, rfl⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℝ (LinearMap.range g) ≤ Z.rank := Submodule.finrank_le _
  obtain ⟨N, hN⟩ : ∃ N, N = (LinearMap.ker g).map (LinearMap.ker (T u u).mulVecLin).subtype := ⟨_, rfl⟩
  have d5 : 4 ≤ Module.finrank ℝ N := by rw [hN, Submodule.finrank_map_subtype_eq]; omega
  have Nz : ∀ w0 ∈ N, T u u *ᵥ w0 = 0 ∧ HH T a u w0 v = 0 := by
    intro w0 h0
    rw [hN] at h0
    obtain ⟨⟨w, hw⟩, hg, rfl⟩ := h0
    refine ⟨hw, D.stepX hu v hv Ku hw (D.u0 hu) Hu ?_⟩
    show (Q u + R u) *ᵥ HP T a u u w v = 0
    rw [← ZQ _ (Hb _ _ Ku hw), HPc]
    exact congrArg Subtype.val (show g ⟨w, hw⟩ = 0 from hg)
  let f : N →ₗ[ℝ] LinearMap.range Z.mulVecLin :=
    ((MX T a Z u w1 v) ∘ₗ N.subtype).codRestrict _ fun y => ⟨_, rfl⟩
  have e1 := LinearMap.finrank_range_add_finrank_ker f
  by_cases hk : LinearMap.ker f = ⊥
  · -- the map is onto, so the mixed block is zero at some shift of w1
    rw [hk, finrank_bot, add_zero] at e1
    have e2 : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by
      have : Module.finrank ℝ (LinearMap.range Z.mulVecLin) = Z.rank := rfl
      omega))
    obtain ⟨⟨w0, h0⟩, hf⟩ : (⟨Z *ᵥ (-HH T a u w1 v), ⟨_, rfl⟩⟩ : LinearMap.range Z.mulVecLin) ∈ LinearMap.range f := by
      rw [e2]; trivial
    obtain ⟨z1, z2⟩ := Nz w0 h0
    have hf' : (Q u + R u) *ᵥ HP T a u w0 w1 v = (Q u + R u) *ᵥ (-HH T a u w1 v) := by
      rw [← ZQ _ (Hb _ _ z1 hw1), ← ZQ _ (by rw [dotProduct_neg, Ha _ hw1, neg_zero])]; exact congrArg Subtype.val hf
    have hs : T u u *ᵥ (w0 + (1 : ℝ) • w1) = 0 := D.ker_add hu z1 hw1 1
    have hz : HH T a u (w0 + (1 : ℝ) • w1) v ⬝ᵥ v = 0 := by
      have l := D.low hu hs v hv
      have m0 : (Q u + R u) *ᵥ HH T a u (w0 + (1 : ℝ) • w1) v = 0 := by
        rw [HHp, z2, zero_add, one_smul, mul_one, one_smul, mulVec_add, hf', mulVec_neg, neg_add_cancel]
      rw [m0, dotProduct_zero] at l
      by_cases s0 : w0 + (1 : ℝ) • w1 = 0
      · rw [s0]; simp [HH]
      have sp : 0 < (w0 + (1 : ℝ) • w1) ⬝ᵥ (w0 + (1 : ℝ) • w1) := lt_of_not_ge fun h => s0 (nz h)
      have k : 0 < -a * min b c * ((w0 + (1 : ℝ) • w1) ⬝ᵥ (w0 + (1 : ℝ) • w1)) :=
        mul_pos (mul_pos (by have := D.ha; linarith) (lt_min D.hb D.hc)) sp
      exact le_antisymm (nonpos_of_mul_nonpos_right l k) (D.psd hu hs v (D.Pfix hu v hv))
    have hz2 := D.zero hu hs v hv hz
    by_cases s0 : w0 + (1 : ℝ) • w1 = 0
    · have : w1 = (-1 : ℝ) • w0 := by
        rw [one_smul] at s0
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right s0
      have h3 : HH T a u w1 v = HH T a u w0 v := by
        rw [this]; simp only [HH, map_smul, transpose_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; module
      rw [h3, z2]
    -- the form is zero at w0 and at the sum, so it is zero at w1
    refine D.zero hu hw1 v hv ?_
    have q1 := D.psd hu (D.ker_add hu z1 hw1 (-1)) v (D.Pfix hu v hv)
    have q2 := D.psd hu (D.ker_add hu z1 hw1 (1 / 2)) v (D.Pfix hu v hv)
    have q3 := D.psd hu hw1 v (D.Pfix hu v hv)
    rw [HHp, z2] at q1 q2 hz
    simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, zero_add] at q1 q2 hz
    linarith
  · obtain ⟨⟨w, hw⟩, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    obtain ⟨z1, z2⟩ := Nz w hw
    exact D.stepX hu v hv z1 hw1 (fun h => h2 (Subtype.ext h)) z2 (by
      rw [← ZQ _ (Hb _ _ z1 hw1)]; exact congrArg Subtype.val (show f ⟨w, hw⟩ = 0 from h1))

/-- The negative part of the operator at a kernel vector, by the projection at u. -/
lemma rigP {w : V16} (hw : T u u *ᵥ w = 0) :
    T w w * ((T w w - (b * (w ⬝ᵥ w)) • 1) * (T w w - (c * (w ⬝ᵥ w)) • 1)) =
      ((a⁻¹) ^ 2 * (a * (a - b) * (a - c)) * (w ⬝ᵥ w) ^ 2) • ((Dat.Lm T u w).transpose * P u * Dat.Lm T u w) := by
  have t := D.tr u hu
  by_cases w0 : w = 0
  · subst w0; simp
  obtain ⟨L, hL⟩ : ∃ L, L = Dat.Lm T u w := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = w ⬝ᵥ w := ⟨_, rfl⟩
  have np : 0 < n := by rw [hn]; exact lt_of_not_ge fun h => w0 (nz h)
  have a0 := D.ha.ne
  -- S P = a^2 n P
  have SP : L * (L.transpose * P u) = (a ^ 2 * n) • P u := mext fun y => by
    have h1 := D.rigid hu hw (P u *ᵥ y) (by rw [mulVec_mulVec, t.i1])
    have h2 : T u u *ᵥ (P u *ᵥ y) = a • (P u *ᵥ y) := by rw [mulVec_mulVec, t.JP, smul_mulVec]
    rw [HH, h2, sub_eq_zero, ← hL, ← hn] at h1
    rw [← mulVec_mulVec, ← mulVec_mulVec, h1, smul_mulVec, smul_smul]; ring_nf
  have PS : P u * (L * L.transpose) = (a ^ 2 * n) • P u := by
    have := congrArg Matrix.transpose SP
    simpa only [transpose_mul, transpose_transpose, transpose_smul, t.s1, Matrix.mul_assoc] using this
  obtain ⟨G, hG⟩ : ∃ G, G = a⁻¹ • P u + b⁻¹ • Q u + c⁻¹ • R u := ⟨_, rfl⟩
  have GP : P u * G = a⁻¹ • P u := by
    rw [hG]; simp only [Matrix.mul_add, Matrix.mul_smul, t.i1, t.o12, t.o13, smul_zero, add_zero]
  have TL := D.TL hu hw
  rw [← hG, ← hL] at TL
  obtain ⟨X, hX⟩ : ∃ X, X = (a ^ 2 * n)⁻¹ • (L.transpose * P u * L) := ⟨_, rfl⟩
  have an : a ^ 2 * n ≠ 0 := by positivity
  have PL : ∀ Y : M16, P u * (L * (L.transpose * Y)) = (a ^ 2 * n) • (P u * Y) := fun Y => by
    have := congrArg (fun M => M * Y) PS
    simpa only [Matrix.mul_assoc, Matrix.smul_mul] using this
  have X2 : X * X = X := by
    rw [hX]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL]
    rw [← Matrix.mul_assoc (P u) (P u), t.i1]
    simp only [smul_smul, inv_mul_cancel₀ an, mul_one]
  have XT : X * T w w = (a * n) • X := by
    rw [TL, hX]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL]
    rw [← Matrix.mul_assoc (P u) G, GP]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; field_simp
  have Xt : X.transpose = X := by
    rw [hX]; simp only [transpose_smul, transpose_mul, transpose_transpose, t.s1, Matrix.mul_assoc]
  have Xr : X.rank = p := by
    refine le_antisymm ?_ ?_
    · have e := rank_proj t.s1 t.i1
      rw [D.t1 u hu] at e
      have e' : (P u).rank = p := by exact_mod_cast e
      rw [← e', hX, rank_smul' _ (inv_ne_zero an), Matrix.mul_assoc]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
    · have e := rank_proj t.s1 t.i1
      rw [D.t1 u hu] at e
      have e' : (P u).rank = p := by exact_mod_cast e
      have e2 : P u = (a ^ 2 * n)⁻¹ • ((a ^ 2 * n)⁻¹ • (P u * L * ((a ^ 2 * n) • X) * (L.transpose * P u))) := by
        rw [hX]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, PL, smul_smul, SP, t.i1]
        conv_lhs => rw [← one_smul ℝ (P u)]
        congr 1; field_simp
      rw [← e']
      conv_lhs => rw [e2]
      rw [rank_smul' _ (inv_ne_zero an), rank_smul' _ (inv_ne_zero an)]
      refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
      rw [rank_smul' _ an]
  obtain ⟨s, v', hs0, hv', hwv⟩ := normalize w0
  have t' := D.tr v' hv'
  have ns : n = s * s := by rw [hn, hwv, Dat.hnn s hv']
  have Tw : T w w = n • T v' v' := by rw [hwv, Dat.hTs, ← ns]
  -- X lies in the negative eigenspace
  have XJ : X * T v' v' = a • X := by
    have := XT
    rw [Tw, Matrix.mul_smul, mul_comm a n, mul_smul] at this
    exact smul_right_injective _ np.ne' this
  have e3 : X * P v' = X := by
    have h1 := congrArg (fun M => X * M) t'.cub
    simp only [Matrix.mul_smul] at h1
    have g : ∀ z : ℝ, X * (T v' v' - z • 1) = (a - z) • X := fun z => by
      rw [Matrix.mul_sub, XJ, Matrix.mul_smul, Matrix.mul_one, sub_smul]
    rw [← Matrix.mul_assoc, XJ, Matrix.smul_mul, ← Matrix.mul_assoc, g, Matrix.smul_mul, g, smul_smul, smul_smul] at h1
    have k : a * (a - b) * (a - c) ≠ 0 := by
      have := D.ha; have := D.hb; have := D.hc
      exact mul_ne_zero (mul_ne_zero a0 (by linarith)) (by linarith)
    exact (smul_right_injective _ k (by simpa only [mul_assoc] using h1)).symm
  have e4 : P v' * X = X := by
    have := congrArg Matrix.transpose e3
    rwa [transpose_mul, Xt, t'.s1] at this
  have e5 : P v' = X := by
    have h1 : (P v' - X).trace = 0 := by
      have r1 := rank_proj Xt X2
      rw [Xr] at r1
      rw [trace_sub, D.t1 v' hv', ← r1, sub_self]
    have h2 : (P v' - X).transpose = P v' - X := by rw [transpose_sub, t'.s1, Xt]
    have h3 : (P v' - X) * (P v' - X) = P v' - X := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, t'.i1, e4, e3, X2]; abel
    have h4 := rank_proj h2 h3
    rw [h1] at h4
    have h5 : (P v' - X).rank = 0 := by exact_mod_cast h4
    exact sub_eq_zero.1 (rank0 h5)
  have e6 : T w w * ((T w w - (b * n) • 1) * (T w w - (c * n) • 1)) = (n ^ 3) • (T v' v' * ((T v' v' - b • 1) * (T v' v' - c • 1))) := by
    rw [Tw, mul_comm b n, mul_comm c n, mul_smul, mul_smul, ← smul_sub, ← smul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [← hn, ← hL, e6, t'.cub, e5, hX, smul_smul, smul_smul]
  congr 1; field_simp
end D3
end m3b
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
open scoped ComplexOrder
section m4

/-- The complex extension for three eigenvalues. -/
private structure C3 (TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC) (a b c : ℂ) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  ab : a - b ≠ 0
  ac : a - c ≠ 0
  bc : b - c ≠ 0
  hs : ∀ u v, TC u v = TC v u
  ht : ∀ u v, (TC u v).transpose = TC u v
  hp : ∀ u v x y, TC u v *ᵥ x ⬝ᵥ y = TC x y *ᵥ u ⬝ᵥ v
  cub : ∀ u, u ⬝ᵥ u = 1 → ∀ y, TC u u *ᵥ ((TC u u - a • 1) *ᵥ ((TC u u - b • 1) *ᵥ ((TC u u - c • 1) *ᵥ y))) = 0
  rk : ∀ u, (TC u u).rank ≤ 8
  ea : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - a • 1).rank
  eb : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - b • 1).rank
  ec : ∀ u, u ⬝ᵥ u = 1 → 11 ≤ (TC u u - c • 1).rank

namespace C3
variable {TC : VC →ₗ[ℂ] VC →ₗ[ℂ] MC} {a b c : ℂ} (C : C3 TC a b c)
include C

omit C in
lemma sh (A : MC) (μ ν : ℂ) {d : VC} (h : A *ᵥ d = μ • d) : (A - ν • 1) *ᵥ d = (μ - ν) • d := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]

lemma nope {w u z : VC} (hw : w ⬝ᵥ w = 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) (hu : TC w w *ᵥ u = 0)
    (hz : z ⬝ᵥ z = 0) (hd : w ⬝ᵥ z ≠ 0) {μ : ℂ} (hμ : TC u u *ᵥ w = μ • w)
    (ss : ∀ d y : VC, TC u u *ᵥ y = d + μ • y → TC u u *ᵥ d = μ • d → d = 0)
    (hr : 11 ≤ (TC u u - μ • 1).rank) : False := by
  let W := LinearMap.ker (Matrix.of ![w, z]).mulVecLin
  let M : VC →ₗ[ℂ] VC :=
    { toFun := fun y => (2 : ℂ) • (TC w y *ᵥ u)
      map_add' := fun y y' => by rw [map_add, add_mulVec, smul_add]
      map_smul' := fun c y => by rw [map_smul, smul_mulVec, smul_comm]; rfl }
  have hx : ∀ y ∈ W, ∃ x, TC w w *ᵥ x = M y ∧ TC u u *ᵥ y ⬝ᵥ y - μ * (y ⬝ᵥ y) = x ⬝ᵥ TC w w *ᵥ x := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    obtain ⟨x, h1, h2⟩ := cone2 C.hs C.ht C.hp hw hmax hu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
      (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, hz, smul_zero, smul_zero])
      (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
    refine ⟨x, h1, ?_⟩
    rw [← h2, hμ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp; ring
  let g : W →ₗ[ℂ] LinearMap.range (TC w w).mulVecLin := (M ∘ₗ W.subtype).codRestrict _ fun y => by
    obtain ⟨x, h1, -⟩ := hx y y.2
    exact ⟨x, h1⟩
  have d1 := LinearMap.finrank_range_add_finrank_ker g
  have d2 : Module.finrank ℂ (LinearMap.range g) ≤ (TC w w).rank := Submodule.finrank_le _
  have d3 := C.rk w
  have d4 : 14 ≤ Module.finrank ℂ W := two_ker w z
  have d5 : (LinearMap.ker g).map W.subtype ≤ LinearMap.ker (TC u u - μ • 1).mulVecLin := by
    rintro _ ⟨⟨y, hy⟩, hy0, rfl⟩
    have My : M y = 0 := congrArg Subtype.val (show g ⟨y, hy⟩ = 0 from hy0)
    show (TC u u - μ • 1) *ᵥ y = 0
    obtain ⟨x0, k1, k2⟩ := hx y hy
    rw [k1, My, dotProduct_zero] at k2
    obtain ⟨y1, y2⟩ := mem_two.1 hy
    have St : ∀ x y : VC, TC u u *ᵥ x ⬝ᵥ y = x ⬝ᵥ TC u u *ᵥ y := sdC (C.ht u u)
    have o : ∀ y', w ⬝ᵥ y' = 0 → z ⬝ᵥ y' = 0 → ((TC u u - μ • 1) *ᵥ y) ⬝ᵥ y' = 0 := by
      intro y' h1 h2
      have hy' : y' ∈ W := mem_two.2 ⟨h1, h2⟩
      obtain ⟨x1, l1, l2⟩ := hx y' hy'
      obtain ⟨x2, l3, l4⟩ := hx (y + y') (W.add_mem hy hy')
      have e : TC w w *ᵥ x2 = TC w w *ᵥ x1 := by rw [l3, map_add, My, zero_add, l1]
      have e2 : x2 ⬝ᵥ TC w w *ᵥ x2 = x1 ⬝ᵥ TC w w *ᵥ x1 := by
        rw [e, ← sdC (C.ht w w), e, dotProduct_comm]
      rw [e2, ← l2] at l4
      simp only [mulVec_add, add_dotProduct, dotProduct_add] at l4
      rw [show TC u u *ᵥ y' ⬝ᵥ y = TC u u *ᵥ y ⬝ᵥ y' by rw [St, dotProduct_comm], dotProduct_comm y' y] at l4
      simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination (1 / 2 : ℂ) * l4 - (1 / 2 : ℂ) * k2
    obtain ⟨d, hd'⟩ : ∃ d, d = (TC u u - μ • 1) *ᵥ y := ⟨_, rfl⟩
    rw [← hd'] at o ⊢
    have dd : d = TC u u *ᵥ y - μ • y := by rw [hd', sub_mulVec, smul_mulVec, one_mulVec]
    have dw : d ⬝ᵥ w = 0 := by
      rw [dd, sub_dotProduct, St, hμ, dotProduct_smul, smul_dotProduct, sub_self]
    have e := dec hw hz hd o dw
    have Ad : TC u u *ᵥ d = μ • d := by rw [e, mulVec_smul, hμ, smul_comm]
    exact ss d y (by rw [dd]; abel) Ad
  have d6 := Submodule.finrank_mono d5
  rw [Submodule.finrank_map_subtype_eq] at d6
  have d7 := rn (TC u u - μ • 1)
  omega

lemma max_case {w : VC} (hw : w ⬝ᵥ w = 0) (w0 : w ≠ 0) (hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank)
    (hn : ∃ x, TC w w *ᵥ x = 0 ∧ x ⬝ᵥ x ≠ 0) :
    ∃ u, u ⬝ᵥ u = 1 ∧ TC u u *ᵥ w = 0 := by
  obtain ⟨x, hx, hxx⟩ := hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ⬝ᵥ x) (n := 2) (by norm_num)
  have s0 : s ≠ 0 := by rintro rfl; exact hxx (by rw [← hs]; simp)
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ • x := ⟨_, rfl⟩
  have u1 : u ⬝ᵥ u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, ← hs, smul_eq_mul, smul_eq_mul]; field_simp
  have wu : TC w w *ᵥ u = 0 := by rw [hu, mulVec_smul, hx, smul_zero]
  obtain ⟨z, hz⟩ : ∃ z : VC, z = star w := ⟨_, rfl⟩
  have zz : z ⬝ᵥ z = 0 := by
    have := congrArg star hw
    rw [star_zero] at this
    rw [hz, ← this]; simp [dotProduct]
  have hd : w ⬝ᵥ z ≠ 0 := by
    rw [hz]; exact fun h => w0 (dotProduct_star_self_eq_zero.1 ((dotProduct_comm _ _).trans h))
  obtain ⟨v, hv⟩ : ∃ v, v = TC u u *ᵥ w := ⟨_, rfl⟩
  have e := dec (v := v) hw zz hd (fun y y1 y2 => by
      obtain ⟨x, h1, -⟩ := cone2 C.hs C.ht C.hp hw hmax wu (y := y) (z := (-(y ⬝ᵥ y) / (2 * (w ⬝ᵥ z))) • z) y1
        (by rw [dotProduct_smul, dotProduct_comm y z, y2, smul_zero]) (by rw [dotProduct_smul, smul_dotProduct, zz, smul_zero, smul_zero])
        (by rw [dotProduct_smul, smul_eq_mul]; field_simp; ring)
      have k := congrArg (fun q => q ⬝ᵥ u) h1
      simp only [smul_dotProduct, smul_eq_mul] at k
      rw [sdC (C.ht w w), wu, dotProduct_zero, C.hp w y u u] at k
      rw [hv]; linear_combination (-1 / 2 : ℂ) * k) (by rw [hv, C.hp u u w w, wu, zero_dotProduct])
  obtain ⟨l, hl⟩ : ∃ l, l = (v ⬝ᵥ z) / (w ⬝ᵥ z) := ⟨_, rfl⟩
  rw [← hl, hv] at e
  have ev : ∀ {d : VC} {μ : ℂ}, TC u u *ᵥ d = μ • d → TC u u *ᵥ ((TC u u - a • 1) *ᵥ ((TC u u - b • 1) *ᵥ ((TC u u - c • 1) *ᵥ d))) =
      ((μ - c) * ((μ - b) * ((μ - a) * μ))) • d := fun {d μ} h => by
    simp only [sh _ μ _ h, mulVec_smul, h, smul_smul, mul_assoc]
  have cb := C.cub u u1 w
  rw [ev e] at cb
  have cb2 := (smul_eq_zero.1 cb).resolve_right w0
  have ab := C.ab
  have ac := C.ac
  have bc := C.bc
  -- semisimplicity at a simple root
  have com : ∀ (d y : VC) (μ : ℂ), TC u u *ᵥ y = d + μ • y → ∀ ν, (TC u u - ν • 1) *ᵥ y = d + (μ - ν) • y := fun d y μ h ν => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_smul]; abel
  have ssg : ∀ (d y : VC) (μ : ℂ), TC u u *ᵥ y = d + μ • y → TC u u *ᵥ d = μ • d →
      ((μ - c) * ((μ - b) * ((μ - a) * μ))) = 0 →
      ((μ - b) * ((μ - a) * μ) + (μ - c) * ((μ - a) * μ) + (μ - c) * ((μ - b) * μ) + (μ - c) * ((μ - b) * (μ - a))) • d = 0 := fun d y μ h h' h0 => by
    have k := C.cub u u1 y
    simp only [com d y μ h, sh _ μ _ h', mulVec_add, mulVec_smul, h, h'] at k
    have h0' := congrArg (fun x : ℂ => x • y) h0
    linear_combination (norm := module) k - h0'
  rcases mul_eq_zero.1 cb2 with h | h
  · exfalso
    obtain rfl : l = c := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.ec u u1)
    have k := ssg d y l h1 h2 (by rw [sub_self, zero_mul])
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - b) * ((l - a) * l) ≠ 0 := mul_ne_zero (fun h => bc (by linear_combination -h)) (mul_ne_zero (fun h => ac (by linear_combination -h)) C.c0)
    intro h; exact this (by linear_combination h)
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    obtain rfl : l = b := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.eb u u1)
    have k := ssg d y l h1 h2 (by ring)
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - c) * ((l - a) * l) ≠ 0 := mul_ne_zero bc (mul_ne_zero (fun h => ab (by linear_combination -h)) C.b0)
    intro h; exact this (by linear_combination h)
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    obtain rfl : l = a := sub_eq_zero.1 h
    refine C.nope hw hmax wu zz hd e (fun d y h1 h2 => ?_) (C.ea u u1)
    have k := ssg d y l h1 h2 (by ring)
    refine (smul_eq_zero.1 k).resolve_left ?_
    have : (l - c) * ((l - b) * l) ≠ 0 := mul_ne_zero ac (mul_ne_zero ab C.a0)
    intro h; exact this (by linear_combination h)
  · rw [h, zero_smul] at e
    exact ⟨u, u1, e⟩

omit C in
lemma rk_sc (k : ℂ) (A : MC) : (k • A).rank ≤ A.rank := by
  have h : k • A = (k • (1 : MC)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

omit C in
/-- A polynomial that vanishes at the nonzero null vectors of maximal rank vanishes at each null vector. -/
lemma all (hs : ∀ u v, TC u v = TC v u) (f : MvPolynomial (Fin 16) ℝ)
    (h : ∀ w : VC, w ⬝ᵥ w = 0 → w ≠ 0 → (∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank) → MvPolynomial.aeval w f = 0)
    (w0 : VC) (h0 : w0 ⬝ᵥ w0 = 0) : MvPolynomial.aeval w0 f = 0 := by
  have ne : ∃ v : VC, v ⬝ᵥ v = 0 ∧ v ≠ 0 := by
    refine ⟨Pi.single 0 1 + Complex.I • Pi.single 1 1, ?_, fun h => ?_⟩
    · simp [add_dotProduct, dotProduct_add]
    · have := congrFun h 0; simp at this
  obtain ⟨⟨w, hw, wn⟩, -, hm⟩ := (measure fun v : {v : VC // v ⬝ᵥ v = 0 ∧ v ≠ 0} => 16 - (TC v v).rank).wf.has_min Set.univ ⟨⟨ne.choose, ne.choose_spec⟩, trivial⟩
  have le16 : ∀ v : VC, (TC v v).rank ≤ 16 := fun v => Matrix.rank_le_width (TC v v)
  have hmax : ∀ v, v ⬝ᵥ v = 0 → (TC v v).rank ≤ (TC w w).rank := fun v hv => by
    by_cases v0 : v = 0
    · subst v0; simp
    have h1 : ¬ (16 - (TC v v).rank < 16 - (TC w w).rank) := hm ⟨v, hv, v0⟩ trivial
    have := le16 v
    have := le16 w
    omega
  obtain ⟨e, e1, e2, e3⟩ : ∃ e, w ⬝ᵥ e = 0 ∧ e ⬝ᵥ w0 = 0 ∧ e ⬝ᵥ e + 2 * (w ⬝ᵥ w0) = 0 := by
    by_cases hd : w ⬝ᵥ w0 = 0
    · exact ⟨0, by simp, by simp, by simp [hd]⟩
    obtain ⟨y, y1, y2, y3⟩ : ∃ y, w ⬝ᵥ y = 0 ∧ w0 ⬝ᵥ y = 0 ∧ y ⬝ᵥ y ≠ 0 := by
      by_contra hh
      push Not at hh
      obtain ⟨y, hy, yn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.of ![w, w0]).mulVecLin) (by
        intro h
        have := two_ker w w0
        rw [h, finrank_bot] at this; omega)
      obtain ⟨y1, y2⟩ := mem_two.1 hy
      have := dec (v := y) hw h0 hd (fun y' h1 h2 => by
        have k := hh (y + y') (by rw [dotProduct_add, y1, h1, add_zero]) (by rw [dotProduct_add, y2, h2, add_zero])
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hh y y1 y2, hh y' h1 h2, dotProduct_comm y' y] at k
        linear_combination (1 / 2 : ℂ) * k) (by rw [dotProduct_comm]; exact y1)
      rw [dotProduct_comm y w0, y2, zero_div, zero_smul] at this
      exact yn this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(2 * (w ⬝ᵥ w0)) / (y ⬝ᵥ y)) (n := 2) (by norm_num)
    refine ⟨s • y, by rw [dotProduct_smul, y1, smul_zero], by rw [smul_dotProduct, dotProduct_comm, y2, smul_zero], ?_⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs]; field_simp; ring
  let γ : ℝ → VC := fun t => w + (t : ℂ) • e + ((t : ℂ) * t) • w0
  have g0 : ∀ t, γ t ⬝ᵥ γ t = 0 := fun t => by
    simp only [γ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw, e1, e2, h0, dotProduct_comm e w, dotProduct_comm w0 w, dotProduct_comm w0 e,
      smul_eq_mul]
    linear_combination ((t : ℂ) * t) * e3
  have hc : Continuous fun t : ℝ => TC (γ t) (γ t) := by
    simp only [γ, cexp hs]
    fun_prop
  have hγ : Continuous γ := by fun_prop
  have ev := rank_lowerC (fun t => TC (γ t) (γ t)) hc
  have g00 : γ 0 = w := by simp [γ]
  have A0 : TC (γ 0) (γ 0) = TC w w := by rw [g00]
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 0 := (hγ.tendsto 0).eventually (isOpen_ne.mem_nhds (by rw [g00]; exact wn))
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (w i) * Polynomial.X ^ 2 + Polynomial.C (e i) * Polynomial.X + Polynomial.C (w0 i)) f
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.aeval ((s ^ 2) • w + s • e + w0) f := fun s => by
    have h1 := MvPolynomial.map_aeval (fun i => Polynomial.C (w i) * Polynomial.X ^ 2 + Polynomial.C (e i) * Polynomial.X + Polynomial.C (w0 i)) (Polynomial.evalRingHom s) f
    rw [show P.eval s = Polynomial.evalRingHom s P from rfl, h1, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext r; simp
    · funext i; simp; ring
  have van : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → P.eval ((t : ℂ)⁻¹) = 0 := by
    filter_upwards [ev, ev2] with t ht hn t0
    rw [A0] at ht
    have tc : (t : ℂ) ≠ 0 := by exact_mod_cast t0
    have e' : (((t : ℂ)⁻¹) ^ 2) • w + ((t : ℂ)⁻¹) • e + w0 = (((t : ℂ)⁻¹) ^ 2) • γ t := by
      simp only [γ, smul_add, smul_smul]
      congr 2
      · congr 1; field_simp
      · rw [show ((t : ℂ)⁻¹) ^ 2 * ((t : ℂ) * t) = 1 by field_simp, one_smul]
    rw [hP, e']
    have k0 : ((t : ℂ)⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero tc)
    refine h _ (by rw [smul_dotProduct, dotProduct_smul, g0, smul_zero, smul_zero]) (smul_ne_zero k0 hn) fun v hv => ((hmax v hv).trans ht).trans ?_
    have : TC (γ t) (γ t) = ((((t : ℂ)⁻¹) ^ 2)⁻¹ * (((t : ℂ)⁻¹) ^ 2)⁻¹) • TC ((((t : ℂ)⁻¹) ^ 2) • γ t) ((((t : ℂ)⁻¹) ^ 2) • γ t) := by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
      rw [show (((t : ℂ)⁻¹) ^ 2)⁻¹ * (((t : ℂ)⁻¹) ^ 2)⁻¹ * ((t : ℂ)⁻¹) ^ 2 * ((t : ℂ)⁻¹) ^ 2 = 1 by field_simp, one_smul]
    conv_lhs => rw [this]
    exact rk_sc _ _
  have P0 : P = 0 := by
    have hinf : ({t : ℝ | t ≠ 0 → P.eval ((t : ℂ)⁻¹) = 0} \ {0}).Infinite := (infinite_of_mem_nhds (0 : ℝ) van).diff (Set.finite_singleton 0)
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((hinf.image (f := fun t : ℝ => ((t : ℂ)⁻¹)) (fun x _ y _ hxy => by
      exact_mod_cast inv_injective hxy)).mono ?_)
    rintro _ ⟨t, ⟨ht, h2⟩, rfl⟩
    exact ht h2
  have := hP 0
  rw [P0] at this
  simpa using this.symm
end C3
end m4
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
section m5
variable (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16)

lemma TRm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u v : Fin 16 → R) :
    (TR T R u v).map φ = TR T S (φ ∘ u) (φ ∘ v) := by
  ext i j; exact TRn T φ u v i j

/-- The operator shifted by a multiple of the squared norm. -/
private def SH (R : Type) [CommRing R] [Algebra ℝ R] (b : ℝ) (u : Fin 16 → R) : Matrix (Fin 16) (Fin 16) R :=
  TR T R u u - (algebraMap ℝ R b * (u ⬝ᵥ u)) • 1

lemma SHm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (b : ℝ) (u : Fin 16 → R) :
    (SH T R b u).map φ = SH T S b (φ ∘ u) := by
  ext i j
  simp only [SH, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, AlgHom.commutes, dpn, TRn, Matrix.one_apply, apply_ite φ, map_one, map_zero]

/-- The numerator of the projection. -/
private def FF (R : Type) [CommRing R] [Algebra ℝ R] (b c : ℝ) (u : Fin 16 → R) : Matrix (Fin 16) (Fin 16) R :=
  TR T R u u * (SH T R b u * SH T R c u)

lemma FFm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (b c : ℝ) (u : Fin 16 → R) :
    (FF T R b c u).map φ = FF T S b c (φ ∘ u) := by
  have h : ∀ X Y : Matrix (Fin 16) (Fin 16) R, (X * Y).map φ = X.map φ * Y.map φ := fun X Y => by
    ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  rw [FF, h, h, TRm, SHm, SHm, FF]

/-- The derivative applied to a vector. -/
private def LR (R : Type) [CommRing R] [Algebra ℝ R] (u : Fin 16 → R) : (Fin 16 → R) →ₗ[R] Matrix (Fin 16) (Fin 16) R where
  toFun w := Matrix.of fun i j => 2 * (TR T R u (Pi.single j 1) *ᵥ w) i
  map_add' w w' := by ext i j; simp only [of_apply, mulVec_add, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' r w := by ext i j; simp only [of_apply, mulVec_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma LRm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (u w : Fin 16 → R) :
    (LR T R u w).map φ = LR T S (φ ∘ u) (φ ∘ w) := by
  ext i j
  have e : φ ∘ (Pi.single j 1 : Fin 16 → R) = Pi.single j 1 := by
    funext k; simp only [Function.comp_apply, Pi.single_apply, apply_ite φ, map_one, map_zero]
  have := congrFun (mvn T φ u (Pi.single j 1) w) i
  rw [e, Function.comp_apply] at this
  simp only [LR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, of_apply, map_mul, map_ofNat, this]

/-- The kernel component. -/
private def kv (R : Type) [CommRing R] [Algebra ℝ R] (a b c : ℝ) (u z : Fin 16 → R) : Fin 16 → R :=
  SH T R a u *ᵥ (SH T R b u *ᵥ (SH T R c u *ᵥ z))

lemma mvm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (M : Matrix (Fin 16) (Fin 16) R) (z : Fin 16 → R) :
    φ ∘ (M *ᵥ z) = M.map φ *ᵥ (φ ∘ z) := by
  ext i; simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

lemma kvm {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S) (a b c : ℝ) (u z : Fin 16 → R) :
    φ ∘ kv T R a b c u z = kv T S a b c (φ ∘ u) (φ ∘ z) := by
  rw [kv, mvm, mvm, mvm, SHm, SHm, SHm, kv]

variable {T}

lemma SHr (b : ℝ) (u : V16) : SH T ℝ b u = T u u - (b * (u ⬝ᵥ u)) • 1 := by rw [SH, TRr]; rfl
lemma SHs (b ρ : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) : SH T ℝ b (ρ • v) = (ρ * ρ) • (T v v - b • 1) := by
  rw [SHr, Dat.hTs, Dat.hnn ρ hv, smul_sub, smul_smul, mul_comm b]
lemma FFr (b c : ℝ) (u : V16) : FF T ℝ b c u = T u u * ((T u u - (b * (u ⬝ᵥ u)) • 1) * (T u u - (c * (u ⬝ᵥ u)) • 1)) := by
  rw [FF, SHr, SHr, TRr]
lemma FFs (b c ρ : ℝ) {v : V16} (hv : v ⬝ᵥ v = 1) : FF T ℝ b c (ρ • v) = (ρ * ρ) ^ 3 • (T v v * ((T v v - b • 1) * (T v v - c • 1))) := by
  rw [FF, SHs _ _ hv, SHs _ _ hv, TRr, Dat.hTs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
lemma LRr (u w : V16) : LR T ℝ u w = Dat.Lm T u w := by
  ext i j; simp only [LR, Dat.Lm, LinearMap.coe_mk, AddHom.coe_mk, of_apply, TRr]

/-- The trace of the numerator. -/
lemma trX {a b c : ℝ} {P Q R : V16 → M16} {p : ℕ} (h : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u))
    (ht : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)) (u : V16) : (FF T ℝ b c u).trace = a * (a - b) * (a - c) * p * (u ⬝ᵥ u) ^ 3 := by
  by_cases h0 : u = 0
  · subst h0; simp [FFr]
  obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
  rw [FFs _ _ _ hv, (h v hv).cub, smul_smul, trace_smul, ht v hv, Dat.hnn ρ hv, smul_eq_mul]; ring

namespace Tr
variable {a b c : ℝ} {J P Q R : M16} (t : Tr a b c J P Q R)
include t
lemma perm2 : Tr b a c J Q P R := ⟨t.s2, t.s1, t.s3, t.i2, t.i1, t.i3, t.o21, t.o12, t.o23, t.o32, t.o13, t.o31, by rw [t.hJ]; abel⟩
lemma perm3 : Tr c a b J R P Q := ⟨t.s3, t.s1, t.s2, t.i3, t.i1, t.i2, t.o31, t.o13, t.o32, t.o23, t.o12, t.o21, by rw [t.hJ]; abel⟩
lemma full : J * ((J - a • 1) * ((J - b • 1) * (J - c • 1))) = 0 := by
  have e : J * ((J - a • 1) * ((J - b • 1) * (J - c • 1))) = (J - a • 1) * (J * ((J - b • 1) * (J - c • 1))) := by
    simp only [← Matrix.mul_assoc]; congr 2
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, t.cub, Matrix.mul_smul, Matrix.sub_mul, t.JP, Matrix.smul_mul, Matrix.one_mul, sub_self, smul_zero]
end Tr

namespace D3
variable {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

lemma fullR (u : V16) : TR T ℝ u u * (SH T ℝ a u * (SH T ℝ b u * SH T ℝ c u)) = 0 := by
  by_cases h0 : u = 0
  · subst h0; simp [TRr]
  obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
  rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, Dat.hTs]
  simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).full, smul_zero]

/-- The kernel identity as a polynomial identity. -/
lemma idR (u z : V16) : (a ^ 2 * (u ⬝ᵥ u) ^ 4) • FF T ℝ b c (kv T ℝ a b c u z) =
    ((kv T ℝ a b c u z ⬝ᵥ kv T ℝ a b c u z) ^ 2) • ((LR T ℝ u (kv T ℝ a b c u z)).transpose * FF T ℝ b c u * LR T ℝ u (kv T ℝ a b c u z)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = kv T ℝ a b c u z := ⟨_, rfl⟩
  have kw : T u u *ᵥ w = 0 := by
    have := congrArg (fun M => M *ᵥ z) (D.fullR u)
    rw [hw, kv]; simpa only [← mulVec_mulVec, TRr, zero_mulVec] using this
  rw [← hw]
  by_cases h0 : u = 0
  · subst h0; simp [FFr, LRr]
  obtain ⟨ρ, v, hr0, hv, rfl⟩ := normalize h0
  have kv : T v v *ᵥ w = 0 := by
    rw [Dat.hTs, smul_mulVec] at kw
    exact (smul_eq_zero.1 kw).resolve_left (mul_ne_zero hr0 hr0)
  have Ls : Dat.Lm T (ρ • v) w = ρ • Dat.Lm T v w := mext fun y => by
    rw [Dat.Lspec, smul_mulVec, Dat.Lspec, map_smul, LinearMap.smul_apply, smul_mulVec, smul_comm]
  rw [FFr, D.rigP hv kv, FFs _ _ _ hv, (D.tr v hv).cub, LRr, Ls, Dat.hnn ρ hv]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  have := D.ha.ne
  field_simp
end D3
end m5
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
section m5b
/-- The rank bound extends to complex vectors. -/
lemma D3.no8 {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R) (u : VC)
    (h : 9 ≤ (TR T ℂ u u).rank) : False := by
  obtain ⟨L, K, hLK⟩ := minor9 (TR T ℂ u u) h
  apply hLK
  exact trans (ι := Fin 16 ⊕ ((Fin 9 × Fin 16) ⊕ (Fin 16 × Fin 9))) (fun R _ _ x =>
      ((Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j)))) * TR T R (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)) *
        (Matrix.of fun i j => x (Sum.inr (Sum.inr (i, j)))) : Matrix (Fin 9) (Fin 9) R).det)
    (fun R S _ _ _ _ φ x => by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, TRn, of_apply]
      rfl)
    (fun x => by
      simp only [TRr]
      by_contra hd
      have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
      rw [Fintype.card_fin] at h1
      have h2 := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right (Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j))) : Matrix (Fin 9) (Fin 16) ℝ)
        (T (fun i => x (Sum.inl i)) (fun i => x (Sum.inl i)))) |> (h1.symm.le.trans ·)
      by_cases h0 : (fun i => x (Sum.inl i) : V16) = 0
      · rw [h0] at h2; simp at h2
      · rw [D.hr _ h0] at h2; omega)
    (Sum.elim u (Sum.elim (fun i => L i.1 i.2) fun i => K i.1 i.2))
end m5b
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
section m6

/-- Lower bound of the rank after a shift by one of three eigenvalues. -/
lemma shift3 {A : MC} {a b c : ℂ} (k0 : a * (a - b) * (a - c) ≠ 0) (hc : A * ((A - a • 1) * ((A - b • 1) * (A - c • 1))) = 0) {p : ℕ} (hp : p ≤ 5)
    (ht : (A * ((A - b • 1) * (A - c • 1))).trace = a * (a - b) * (a - c) * p) : 11 ≤ (A - a • 1).rank := by
  obtain ⟨k, hk⟩ : ∃ k, k = a * (a - b) * (a - c) := ⟨_, rfl⟩
  rw [← hk] at k0 ht
  obtain ⟨F, hF⟩ : ∃ F, F = A * ((A - b • 1) * (A - c • 1)) := ⟨_, rfl⟩
  rw [← hF] at ht
  have h1 : A * F = a • F := by
    have e : A * F - a • F = A * ((A - a • 1) * ((A - b • 1) * (A - c • 1))) := by
      rw [hF]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
      module
    rw [hc] at e; exact sub_eq_zero.1 e
  have sh : ∀ z : ℂ, (A - z • 1) * F = (a - z) • F := fun z => by
    rw [Matrix.sub_mul, h1, Matrix.smul_mul, Matrix.one_mul, sub_smul]
  have h2 : F * F = k • F := by
    conv_lhs => arg 1; rw [hF]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, sh, Matrix.mul_smul, sh, Matrix.mul_smul, Matrix.mul_smul, h1, smul_smul, smul_smul, hk]; congr 1; ring
  obtain ⟨E, hE⟩ : ∃ E, E = k⁻¹ • F := ⟨_, rfl⟩
  have hi : E * E = E := by
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul]; congr 1; field_simp
  have tE : E.trace = (p : ℂ) := by rw [hE, trace_smul, ht, smul_eq_mul]; field_simp
  have r1 := rk_idem hi tE
  have e1 : (1 : MC) - E = (A - a • 1) * ((-k⁻¹) • (A * A + (a - b - c) • A + (a ^ 2 - (b + c) * a + b * c) • 1)) := by
    rw [hE, hF]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    have e0 : (1 : MC) = (k⁻¹ * (a * (a - b) * (a - c))) • 1 := by rw [← hk, inv_mul_cancel₀ k0, one_smul]
    conv_lhs => arg 1; rw [e0]
    module
  have r2 : (1 : MC).rank ≤ ((1 : MC) - E).rank + E.rank := by
    conv_lhs => rw [show (1 : MC) = (1 - E) + E by abel]
    rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Matrix.rank_one, Fintype.card_fin, r1, e1] at r2
  have := Matrix.rank_mul_le_left (A - a • 1) ((-k⁻¹) • (A * A + (a - b - c) • A + (a ^ 2 - (b + c) * a + b * c) • 1))
  omega

lemma SHc {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} (b : ℝ) {u : VC} (hu : u ⬝ᵥ u = 1) : SH T ℂ b u = TR T ℂ u u - (b : ℂ) • 1 := by
  rw [SH, hu, mul_one]; rfl

namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

omit D in
lemma trC {a b c : ℝ} {P Q R : V16 → M16} {p : ℕ} (h : ∀ u : V16, u ⬝ᵥ u = 1 → Tr a b c (T u u) (P u) (Q u) (R u))
    (ht : ∀ u : V16, u ⬝ᵥ u = 1 → (P u).trace = (p : ℝ)) {u : VC} (hu : u ⬝ᵥ u = 1) :
    (TR T ℂ u u * ((TR T ℂ u u - (b : ℂ) • 1) * (TR T ℂ u u - (c : ℂ) • 1))).trace = (a : ℂ) * (a - b) * (a - c) * p := by
  have := trans (ι := Fin 16) (fun R _ _ x => (FF T R b c x).trace - algebraMap ℝ R (a * (a - b) * (a - c) * p) * (x ⬝ᵥ x) ^ 3)
    (fun R S _ _ _ _ φ x => by
      rw [map_sub, map_mul, AlgHom.commutes, map_pow, dpn, ← FFm]
      simp only [Matrix.trace, Matrix.diag, map_sum, Matrix.map_apply])
    (fun x => by rw [trX h ht x]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring) u
  rw [FF, SHc _ hu, SHc _ hu, hu] at this
  simp only [Complex.coe_algebraMap] at this
  push_cast at this
  linear_combination this

lemma mkC : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast D.ha.ne
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast D.hb.ne'
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast D.hc.ne'
  have hab : (a : ℂ) - b ≠ 0 := by
    have : a - b ≠ 0 := by have := D.ha; have := D.hb; intro h; linarith
    exact_mod_cast this
  have hac : (a : ℂ) - c ≠ 0 := by
    have : a - c ≠ 0 := by have := D.ha; have := D.hc; intro h; linarith
    exact_mod_cast this
  have hbc : (b : ℂ) - c ≠ 0 := by
    have : b - c ≠ 0 := sub_ne_zero.2 D.bc
    exact_mod_cast this
  have hba : (b : ℂ) - a ≠ 0 := fun h => hab (by linear_combination -h)
  have hca : (c : ℂ) - a ≠ 0 := fun h => hac (by linear_combination -h)
  have hcb : (c : ℂ) - b ≠ 0 := fun h => hbc (by linear_combination -h)
  have ht : ∀ u v, (TR T ℂ u v).transpose = TR T ℂ u v := fun u v => by
    ext l m
    simp only [transpose_apply, TRa]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← congrFun (congrFun (D.ht (Pi.single i 1) (Pi.single k 1)) l) m, transpose_apply]
  have cubG : ∀ {a b c : ℝ} (_ : ∀ u : V16, TR T ℝ u u * (SH T ℝ a u * (SH T ℝ b u * SH T ℝ c u)) = 0) (u : VC), u ⬝ᵥ u = 1 →
      TR T ℂ u u * ((TR T ℂ u u - (a : ℂ) • 1) * ((TR T ℂ u u - (b : ℂ) • 1) * (TR T ℂ u u - (c : ℂ) • 1))) = 0 := by
    intro a b c h u hu
    ext l m
    have := trans (ι := Fin 16) (fun R _ _ x => (TR T R x x * (SH T R a x * (SH T R b x * SH T R c x))) l m)
      (fun R S _ _ _ _ φ x => by
        rw [← TRm T φ, ← SHm T φ, ← SHm T φ, ← SHm T φ]
        simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply])
      (fun x => by rw [h x]; rfl) u
    rw [SHc _ hu, SHc _ hu, SHc _ hu] at this
    exact this
  have qr := D.qr
  have hp5 := D.hp5
  have f1 := D.fullR
  have f2 : ∀ u : V16, TR T ℝ u u * (SH T ℝ b u * (SH T ℝ a u * SH T ℝ c u)) = 0 := fun u => by
    by_cases h0 : u = 0
    · subst h0; simp [TRr]
    obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
    rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, Dat.hTs]
    simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).perm2.full, smul_zero]
  have f3 : ∀ u : V16, TR T ℝ u u * (SH T ℝ c u * (SH T ℝ a u * SH T ℝ b u)) = 0 := fun u => by
    by_cases h0 : u = 0
    · subst h0; simp [TRr]
    obtain ⟨ρ, v, -, hv, rfl⟩ := normalize h0
    rw [SHs _ _ hv, SHs _ _ hv, SHs _ _ hv, TRr, Dat.hTs]
    simp only [Matrix.smul_mul, Matrix.mul_smul, (D.tr v hv).perm3.full, smul_zero]
  refine ⟨ha, hb, hc, hab, hac, hbc, fun u v => ?_, ht, fun u v x y => ?_, fun u hu y => ?_, fun u => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · ext l m
    rw [TRa, TRa, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [D.hs (Pi.single k 1) (Pi.single i 1), mul_comm (u k)]
  · have := trans (ι := Fin 4 × Fin 16) (fun R _ _ x => (TR T R (fun i => x (0, i)) (fun i => x (1, i)) *ᵥ fun i => x (2, i)) ⬝ᵥ (fun i => x (3, i)) -
        (TR T R (fun i => x (2, i)) (fun i => x (3, i)) *ᵥ fun i => x (0, i)) ⬝ᵥ (fun i => x (1, i)))
      (fun R S _ _ _ _ φ x => by simp only [map_sub, dpn, mvn]; rfl)
      (fun x => by simp only [TRr]; rw [D.hp, sub_self]) (fun i => (![u, v, x, y] : Fin 4 → VC) i.1 i.2)
    exact sub_eq_zero.1 this
  · simp only [mulVec_mulVec]
    rw [cubG f1 u hu, zero_mulVec]
  · by_contra hh
    have h8 : 9 ≤ (TR T ℂ u u).rank := by omega
    exact D.no8 u h8
  · exact shift3 (mul_ne_zero (mul_ne_zero ha hab) hac) (cubG f1 u hu) (p := p) hp5 (trC D.tr D.t1 hu)
  · exact shift3 (mul_ne_zero (mul_ne_zero hb hba) hbc) (cubG f2 u hu) (p := q) (by omega) (trC (fun v hv => (D.tr v hv).perm2) D.t2 hu)
  · exact shift3 (mul_ne_zero (mul_ne_zero hc hca) hcb) (cubG f3 u hu) (p := r) (by omega) (trC (fun v hv => (D.tr v hv).perm3) D.t3 hu)
end D3
end m6
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B Topology Filter
open scoped ComplexOrder
section m7
namespace D3
variable {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
include D

lemma idC (C : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ)) {u w : VC} (hu : u ⬝ᵥ u = 1) (hk : TR T ℂ u u *ᵥ w = 0) (l i : Fin 16) :
    (a : ℂ) ^ 2 * FF T ℂ b c w l i = (w ⬝ᵥ w) ^ 2 * ((LR T ℂ u w).transpose * FF T ℂ b c u * LR T ℂ u w) l i := by
  obtain ⟨z, hz⟩ : ∃ z, z = (-((a : ℂ) * b * c))⁻¹ • w := ⟨_, rfl⟩
  have k0 : (-((a : ℂ) * b * c)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero C.a0 C.b0) C.c0)
  have sh : ∀ (s : ℝ) (t : ℂ), SH T ℂ s u *ᵥ (t • w) = (-(s : ℂ) * t) • w := fun s t => by
    rw [SH, sub_mulVec, mulVec_smul, hk, smul_zero, hu, smul_mulVec, one_mulVec, smul_smul, mul_one, zero_sub, ← neg_smul, neg_mul]; rfl
  have wz : kv T ℂ a b c u z = w := by
    rw [kv, hz, sh, sh, sh]
    have e : -(a : ℂ) * (-(b : ℂ) * (-(c : ℂ) * (-((a : ℂ) * b * c))⁻¹)) = 1 := by
      rw [show -(a : ℂ) * (-(b : ℂ) * (-(c : ℂ) * (-((a : ℂ) * b * c))⁻¹)) = (-((a : ℂ) * b * c)) * (-((a : ℂ) * b * c))⁻¹ by ring]
      exact mul_inv_cancel₀ k0
    rw [e, one_smul]
  have := trans (ι := Fin 2 × Fin 16) (fun R _ _ x =>
      (algebraMap ℝ R (a ^ 2) * ((fun i => x (0, i)) ⬝ᵥ (fun i => x (0, i))) ^ 4) * FF T R b c (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i))) l i -
      ((kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)) ⬝ᵥ kv T R a b c (fun i => x (0, i)) (fun i => x (1, i))) ^ 2) *
        ((LR T R (fun i => x (0, i)) (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)))).transpose * FF T R b c (fun i => x (0, i)) *
          LR T R (fun i => x (0, i)) (kv T R a b c (fun i => x (0, i)) (fun i => x (1, i)))) l i)
    (fun R S _ _ _ _ φ x => by
      have e0 : (φ ∘ fun i => x (0, i)) = fun i => (φ ∘ x) (0, i) := rfl
      have e1 : (φ ∘ fun i => x (1, i)) = fun i => (φ ∘ x) (1, i) := rfl
      rw [← e0, ← e1, ← kvm T φ, ← FFm T φ, ← FFm T φ, ← LRm T φ]
      simp only [map_sub, map_mul, map_pow, AlgHom.commutes, dpn, Matrix.mul_apply, map_sum, Matrix.map_apply, Matrix.transpose_apply])
    (fun x => by
      have := congrFun (congrFun (D.idR (fun i => x (0, i)) (fun i => x (1, i))) l) i
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [this, sub_self]) (fun i => (![u, z] : Fin 2 → VC) i.1 i.2)
  have e0 : (fun i => (![u, z] : Fin 2 → VC) 0 i) = u := rfl
  have e1 : (fun i => (![u, z] : Fin 2 → VC) 1 i) = z := rfl
  simp only [e0, e1, wz, hu, one_pow, mul_one, Complex.coe_algebraMap] at this
  push_cast at this
  exact sub_eq_zero.1 this

/-- The cube of the operator is zero at each null vector. -/
theorem van (C : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ)) (z : VC) (hz : z ⬝ᵥ z = 0) : TR T ℂ z z * (TR T ℂ z z * TR T ℂ z z) = 0 := by
  have nul : ∀ (b c : ℝ) (w : VC), w ⬝ᵥ w = 0 → FF T ℂ b c w = TR T ℂ w w * (TR T ℂ w w * TR T ℂ w w) := fun b c w hw => by
    simp only [FF, SH, hw, mul_zero, zero_smul, sub_zero]
  rw [← nul b c z hz]
  ext l i
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Fin 16) ℝ, f = FF T (MvPolynomial (Fin 16) ℝ) b c MvPolynomial.X l i := ⟨_, rfl⟩
  have ev : ∀ z : VC, MvPolynomial.aeval z f = FF T ℂ b c z l i := by
    intro z
    have e : (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] ℂ) ∘ MvPolynomial.X = z := funext fun i => MvPolynomial.aeval_X z i
    have := congrFun (congrFun (FFm T (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] ℂ) b c MvPolynomial.X) l) i
    rw [e, Matrix.map_apply, ← hf] at this
    exact this
  rw [← ev, Matrix.zero_apply]
  refine C3.all C.hs f (fun w hw w0 hm => ?_) z hz
  rw [ev]
  by_cases hn : ∃ x, TR T ℂ w w *ᵥ x = 0 ∧ x ⬝ᵥ x ≠ 0
  · obtain ⟨u, u1, hk⟩ := C.max_case hw w0 hm hn
    have := D.idC C u1 hk l i
    rw [hw, zero_pow two_ne_zero, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ C.a0)
  · push Not at hn
    rw [nul b c w hw, iso_sq (C.ht w w) (C.rk w) hn, Matrix.mul_zero, Matrix.zero_apply]
end D3
end m7
end

section
open Matrix OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.K.B
section m8

lemma q16r (u : V16) : MvPolynomial.eval u q16 = u ⬝ᵥ u := by simp [q16, dotProduct]
lemma q16c (z : VC) : MvPolynomial.aeval z q16 = z ⬝ᵥ z := by simp [q16, dotProduct]
lemma q16n : q16 ≠ 0 := fun h => by
  have := q16r (Pi.single 0 1)
  rw [h] at this; simp at this

/-- Two polynomials that agree at the nonzero vectors are equal. -/
lemma pext {f g : MvPolynomial (Fin 16) ℝ} (h : ∀ u : V16, u ≠ 0 → MvPolynomial.eval u f = MvPolynomial.eval u g) : f = g := by
  refine mul_left_cancel₀ q16n (MvPolynomial.funext fun u => ?_)
  rw [map_mul, map_mul]
  by_cases h0 : u = 0
  · subst h0; rw [q16r]; simp
  · rw [h u h0]

/-- Division of the factor by the squared norm. -/
lemma desc {E : V16 → M16} (hdiv : ∀ l, ∃ f : MvPolynomial (Fin 16) ℝ, (∀ z : VC, z ⬝ᵥ z = 0 → MvPolynomial.aeval z f = 0) ∧
      ∀ (r : ℝ) (v : V16), v ⬝ᵥ v = 1 → MvPolynomial.eval (r • v) f = (r * r) ^ 3 * E v l l) :
    ∀ (d : ℕ) (C : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ)),
      (∀ (r : ℝ) (v : V16), r ≠ 0 → v ⬝ᵥ v = 1 →
        (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose = ((r * r) ^ (2 * d + 1)) • E v) →
      ∃ C : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ), ∀ (r : ℝ) (v : V16), r ≠ 0 → v ⬝ᵥ v = 1 →
        (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose = (r * r) • E v := by
  intro d
  induction d with
  | zero => intro C hC; exact ⟨C, fun r v hr hv => by rw [hC r v hr hv]; simp⟩
  | succ d ih =>
    intro C hC
    have ent : ∀ (r : ℝ) (v : V16), r ≠ 0 → v ⬝ᵥ v = 1 → ∀ l i, MvPolynomial.eval (r • v) (C l 0) * MvPolynomial.eval (r • v) (C i 0) =
        (r * r) ^ (2 * (d + 1) + 1) * E v l i := fun r v hr hv l i => by
      have := congrFun (congrFun (hC r v hr hv) l) i
      rw [Matrix.mul_apply, Fin.sum_univ_one] at this
      simpa using this
    have dv : ∀ l, ∃ c, C l 0 = q16 * c := fun l => by
      obtain ⟨f, f1, f2⟩ := hdiv l
      refine null_dvd _ fun z hz => ?_
      have e : C l 0 * C l 0 = q16 ^ (2 * d) * f := pext fun u hu => by
        obtain ⟨r, v, hr, hv, rfl⟩ := normalize hu
        rw [map_mul, ent r v hr hv, map_mul, map_pow, q16r, f2 r v hv, Dat.hnn r hv]; ring
      have := congrArg (MvPolynomial.aeval z) e
      rw [map_mul, map_mul, f1 z hz, mul_zero] at this
      exact mul_self_eq_zero.1 this
    choose c hc using dv
    refine ih (Matrix.of fun l _ => c l) fun r v hr hv => ?_
    ext l i
    have k := ent r v hr hv l i
    rw [hc l, hc i, map_mul, map_mul, q16r, Dat.hnn r hv] at k
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.map_apply, Matrix.transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    have rr : (r * r) * (r * r) ≠ 0 := mul_ne_zero (mul_ne_zero hr hr) (mul_ne_zero hr hr)
    refine mul_left_cancel₀ rr ?_
    linear_combination k

/-- A factor of degree one gives a quadratic projection. -/
lemma lastq {E : V16 → M16} (C : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ)) (hC : ∀ (r : ℝ) (v : V16), r ≠ 0 → v ⬝ᵥ v = 1 →
        (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose = (r * r) • E v) :
    ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : V16, u ⬝ᵥ u = 1 → ∀ l i, E u l i = ∑ j, ∑ k, u j * u k * B l i j k := by
  have ex : ∀ l i, ∃ B : Fin 16 → Fin 16 → ℝ, ∀ u : V16, u ⬝ᵥ u = 1 → E u l i = ∑ j, ∑ k, u j * u k * B j k := by
    intro l i
    have ent : ∀ (r : ℝ) (v : V16), r ≠ 0 → v ⬝ᵥ v = 1 → MvPolynomial.eval (r • v) (C l 0 * C i 0) = (r * r) * E v l i := fun r v hr hv => by
      have := congrFun (congrFun (hC r v hr hv) l) i
      rw [Matrix.mul_apply, Fin.sum_univ_one] at this
      rw [map_mul]; simpa using this
    obtain ⟨B, hB⟩ := quartic (q16 * (C l 0 * C i 0)) _ rfl fun r u => by
      rw [map_mul, map_mul (MvPolynomial.eval u), q16r, q16r]
      by_cases hr : r = 0
      · subst hr; simp
      by_cases h0 : u = 0
      · subst h0; simp
      obtain ⟨s, v, hs, hv, rfl⟩ := normalize h0
      rw [smul_smul, ent _ v (mul_ne_zero hr hs) hv, ent _ v hs hv, Dat.hnn _ hv, Dat.hnn _ hv]; ring
    refine ⟨B, fun u hu => ?_⟩
    have := hB u
    have k := ent 1 u one_ne_zero hu
    rw [one_smul, one_mul, one_mul] at k
    rw [map_mul, q16r, hu, one_mul, one_mul, k] at this
    exact this
  choose B hB using ex
  exact ⟨B, fun u hu l i => hB l i u hu⟩

/-- The projection of the simple eigenvalue is quadratic. -/
theorem D3.lastR {T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16} {a b c : ℝ} {p q r : ℕ} {P Q R : V16 → M16} (D : D3 T a b c p q r P Q R)
    (C : C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ)) (d : ℕ) (W : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ))
    (hW : ∀ (r : ℝ) (v : V16), r ≠ 0 → v ⬝ᵥ v = 1 →
        (W.map (MvPolynomial.eval (r • v))) * (W.map (MvPolynomial.eval (r • v))).transpose = ((r * r) ^ (2 * d + 1)) • R v) :
    ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : V16, u ⬝ᵥ u = 1 → ∀ l i, R u l i = ∑ j, ∑ k, u j * u k * B l i j k := by
  have k0 : c * (c - a) * (c - b) ≠ 0 := mul_ne_zero (mul_ne_zero D.hc.ne' (by have := D.ha; have := D.hc; intro h; linarith)) (sub_ne_zero.2 D.bc.symm)
  have hdiv : ∀ l, ∃ f : MvPolynomial (Fin 16) ℝ, (∀ z : VC, z ⬝ᵥ z = 0 → MvPolynomial.aeval z f = 0) ∧
      ∀ (r : ℝ) (v : V16), v ⬝ᵥ v = 1 → MvPolynomial.eval (r • v) f = (r * r) ^ 3 * R v l l := by
    intro l
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Fin 16) ℝ, f = FF T (MvPolynomial (Fin 16) ℝ) a b MvPolynomial.X l l := ⟨_, rfl⟩
    have ev : ∀ {S : Type} [CommRing S] [Algebra ℝ S] (z : Fin 16 → S), MvPolynomial.aeval z f = FF T S a b z l l := by
      intro S _ _ z
      have e : (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] S) ∘ MvPolynomial.X = z := funext fun i => MvPolynomial.aeval_X z i
      have := congrFun (congrFun (FFm T (MvPolynomial.aeval z : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] S) a b MvPolynomial.X) l) l
      rw [e, Matrix.map_apply, ← hf] at this
      exact this
    refine ⟨MvPolynomial.C (c * (c - a) * (c - b))⁻¹ * f, fun z hz => ?_, fun r v hv => ?_⟩
    · have : FF T ℂ a b z = 0 := by
        simp only [FF, SH, hz, mul_zero, zero_smul, sub_zero]; exact D.van C z hz
      rw [map_mul, ev, this, Matrix.zero_apply, mul_zero]
    · have e2 : MvPolynomial.eval (r • v) f = FF T ℝ a b (r • v) l l := ev _
      have e3 : FF T ℝ a b (r • v) = ((r * r) ^ 3 * (c * (c - a) * (c - b))) • R v := by
        rw [FFs _ _ _ hv, (D.tr v hv).perm3.cub, smul_smul]
      rw [map_mul, MvPolynomial.eval_C, e2, e3, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((r * r) ^ 3 * R v l l) * inv_mul_cancel₀ k0
  obtain ⟨C1, h1⟩ := desc hdiv d W hW
  exact lastq C1 h1

theorem gen4 (hone : ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
        (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    ∀ t ∈ σ, m t = 1 →
    ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ)),
      ∀ (r : ℝ) (v : Fin 16 → ℝ), ∑ i, v i * v i = 1 →
        (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose =
          ((r * r) ^ (2 * d + 1)) • E t v ∧
        (C.map (MvPolynomial.eval (r • v))).transpose * (C.map (MvPolynomial.eval (r • v))) =
          ((r * r) ^ (2 * d + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (mk : ∀ (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b c : ℝ) (p q r : ℕ) (P Q R : V16 → M16), D3 T a b c p q r P Q R → C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ))
    (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    {α β γ δ : ℝ} (hα : α ∈ σ) (hβ : β ∈ σ) (hγ : γ ∈ σ) (hδ : δ ∈ σ) (hβγ : β ≠ γ) (hβδ : β ≠ δ) (hγδ : γ ≠ δ)
    (hσ : ∀ f : ℝ → Matrix (Fin 16) (Fin 16) ℝ, ∑ t ∈ σ, f t = f α + (f β + (f γ + f δ)))
    (m7 : m β + m γ + m δ = 8) (mb : m β ≤ 5) (mg : m γ + m δ ≤ 5) (mc : m γ = 4) (md : m δ = 1) {ε : ℝ} (e1 : ε * (β - α) < 0) (e2 : 0 < ε * (γ - α)) (e3 : 0 < ε * (δ - α)) (e4 : ε * (γ - α) < ε * (δ - α)) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  obtain ⟨d, W, hW⟩ := hone R σ m E hR h δ hδ md
  obtain ⟨hR1, hR2, hR3⟩ := hR
  let I : Matrix (Fin 16) (Fin 16) ℝ := 1
  have hI : ∀ a b, I a b = I b a := fun a b => congrFun (congrFun
    (transpose_one (n := Fin 16) (α := ℝ)).symm a) b
  let R' : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    ε * (R i j k l - α * (I l i * I j k - I l j * I i k))
  obtain ⟨T, hTu, hs, ht, hp⟩ := bil (R := R')
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R j i k l - α * (I l j * I i k - I l i * I j k)))
      linear_combination ε * hR1 i j k l)
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) =
        -(ε * (R i j l k - α * (I k i * I j l - I k j * I i l)))
      rw [hI k i, hI j l, hI k j, hI i l]
      linear_combination ε * hR2 i j k l)
    (fun i j k l => by
      show ε * (R i j k l - α * (I l i * I j k - I l j * I i k)) +
        ε * (R j k i l - α * (I l j * I k i - I l k * I j i)) +
        ε * (R k i j l - α * (I l k * I i j - I l i * I k j)) = 0
      rw [hI k i, hI j i, hI k j]
      linear_combination ε * hR3 i j k l)
  -- the shifted Jacobi operator
  have hsh : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → T u u =
      ε • ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) - α • (1 - vecMulVec u u)) := by
    intro u hu
    rw [hTu]
    ext l i
    have e1 : ∑ j, ∑ k, u j * u k * I j k = 1 := by
      rw [← hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [I, Matrix.one_apply]
    have e2 : ∑ j, ∑ k, u j * u k * (I l j * I i k) = u l * u i := by
      simp [I, Matrix.one_apply]
    simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    have e3 : ∑ j, ∑ k, u j * u k * R' i j k l = ε * ((∑ j, ∑ k, u j * u k * R i j k l) -
        α * (I l i * (∑ j, ∑ k, u j * u k * I j k) - ∑ j, ∑ k, u j * u k * (I l j * I i k))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      show u j * u k * (ε * (R i j k l - α * (I l i * I j k - I l j * I i k))) = _
      ring
    rw [e3, e1, e2, mul_one]
  have hsum := hσ
  have hrk : ∀ t ∈ σ, ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E t u).rank = m t := by
    intro t htσ u hu
    obtain ⟨k1, k2, k3, -⟩ := (h u hu).1 t htσ
    have e := rank_proj k1 k2
    rw [k3] at e
    exact_mod_cast e
  have hJu : ∀ u : Fin 16 → ℝ,
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).mulVec u = 0 := by
    intro u
    ext l
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    have e : ∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i =
        -∑ i, (∑ j, ∑ k, u j * u k * R i j k l) * u i := by
      conv_lhs => simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hR1 j i k l]
      ring
    linarith
  have hTr : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → Tr (ε * (β - α)) (ε * (γ - α)) (ε * (δ - α)) (T u u) (E β u) (E γ u) (E δ u) := by
    intro u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    refine ⟨(k1 β hβ).1, (k1 γ hγ).1, (k1 δ hδ).1, (k1 β hβ).2.1, (k1 γ hγ).2.1, (k1 δ hδ).2.1, k2 β hβ γ hγ hβγ, k2 γ hγ β hβ hβγ.symm,
      k2 β hβ δ hδ hβδ, k2 δ hδ β hβ hβδ.symm, k2 γ hγ δ hδ hγδ, k2 δ hδ γ hγ hγδ.symm, ?_⟩
    have e : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        α • E α u + (β • E β u + (γ • E γ u + δ • E δ u)) := by
      rw [← hsum fun t => t • E t u]
      have e4 : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * (1 - vecMulVec u u) =
          Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hJu]
        simp
      conv_lhs => rw [← e4, ← k3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs => (k1 s hs).2.2.2
    rw [hsh u hu, e, ← k3, hsum fun t => E t u]
    module
  have hE0 : ∀ t ∈ σ, ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (E t u).mulVec u = 0 := by
    intro t htσ u hu
    obtain ⟨k1, k2, k3⟩ := h u hu
    have e1 : E t u * ∑ s ∈ σ, E s u = E t u := by
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem t htσ, (k1 t htσ).2.1]
      intro s hs hst
      exact k2 t htσ s hs (Ne.symm hst)
    rw [← e1, k3, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, hu]
    simp
  have hker : ∀ u : Fin 16 → ℝ, u ⬝ᵥ u = 1 → (T u u).mulVec u = 0 := by
    intro u hu
    rw [(hTr u hu).hJ, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, hE0 β hβ u hu, hE0 γ hγ u hu, hE0 δ hδ u hu, smul_zero, smul_zero, smul_zero,
      add_zero, add_zero]
  obtain ⟨a, ha⟩ : ∃ a, a = ε * (β - α) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = ε * (γ - α) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = ε * (δ - α) := ⟨_, rfl⟩
  have hbc : b ≠ c := fun he => by
    have e0 : ε ≠ 0 := by rintro rfl; simp at e1
    rw [hb, hc] at he
    exact hγδ (by have := mul_left_cancel₀ e0 he; linarith)
  rw [← ha, ← hb, ← hc] at hTr
  rw [← ha] at e1
  rw [← hb] at e2
  rw [← hc] at e3
  rw [← hb, ← hc] at e4
  have D : D3 T a b c (m β) (m γ) (m δ) (E β) (E γ) (E δ) := ⟨e1, e2, e3, hbc, m7, mb, mg, mc, md, e4,
    ⟨d, fun l => W l 0, fun s v hv l i => by
      have := congrFun (congrFun (hW s v hv).1 l) i
      rw [Matrix.mul_apply, Fin.sum_univ_one] at this
      simpa using this⟩, hs, ht, hp, hTr,
    fun u hu => ((h u hu).1 β hβ).2.2.1, fun u hu => ((h u hu).1 γ hγ).2.2.1, fun u hu => ((h u hu).1 δ hδ).2.2.1, hker⟩
  obtain ⟨B, hB⟩ := D.lastR (mk _ _ _ _ _ _ _ _ _ _ D) d W fun r v _ hv => (hW r v hv).1
  refine ⟨δ, hδ, fun i l j k => B l i j k, fun u hu => ?_⟩
  ext l i
  exact (hB u hu l i).symm

theorem fin1 (hone : ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ),
    ((∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
        (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u) →
    ∀ t ∈ σ, m t = 1 →
    ∃ (d : ℕ) (C : Matrix (Fin 16) (Fin 1) (MvPolynomial (Fin 16) ℝ)),
      ∀ (r : ℝ) (v : Fin 16 → ℝ), ∑ i, v i * v i = 1 →
        (C.map (MvPolynomial.eval (r • v))) * (C.map (MvPolynomial.eval (r • v))).transpose =
          ((r * r) ^ (2 * d + 1)) • E t v ∧
        (C.map (MvPolynomial.eval (r • v))).transpose * (C.map (MvPolynomial.eval (r • v))) =
          ((r * r) ^ (2 * d + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (mk : ∀ (T : V16 →ₗ[ℝ] V16 →ₗ[ℝ] M16) (a b c : ℝ) (p q r : ℕ) (P Q R : V16 → M16), D3 T a b c p q r P Q R → C3 (TR T ℂ) (a : ℂ) (b : ℂ) (c : ℂ))
    (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) * E t u = t • E t u) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
      ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u)
    (h4 : σ.card = 4) (h7 : ∃ α ∈ σ, ∃ β ∈ σ, ∃ γ ∈ σ, ∃ δ ∈ σ, m α = 7 ∧ m β = 3 ∧ m γ = 4 ∧ m δ = 1 ∧
      ((β < α ∧ α < γ ∧ γ < δ) ∨ (δ < γ ∧ γ < α ∧ α < β))) :
    ∃ t ∈ σ, ∃ B : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k) = E t u := by
  classical
  obtain ⟨α, hα, β, hβ, γ, hγ, δ, hδ, m1, m2, m3, m4, ho⟩ := h7
  have o1 : α ≠ β := by rintro rfl; omega
  have o2 : α ≠ γ := by rintro rfl; omega
  have o3 : α ≠ δ := by rintro rfl; omega
  have o4 : β ≠ γ := by rintro rfl; omega
  have o5 : β ≠ δ := by rintro rfl; omega
  have o6 : γ ≠ δ := by rintro rfl; omega
  have sum4 : ∀ {M : Type} [AddCommMonoid M] (f : ℝ → M), ∑ t ∈ ({α, β, γ, δ} : Finset ℝ), f t = f α + (f β + (f γ + f δ)) := fun f => by
    rw [Finset.sum_insert (by simp [o1, o2, o3]), Finset.sum_insert (by simp [o4, o5]), Finset.sum_pair o6]
  have sub : ({α, β, γ, δ} : Finset ℝ) ⊆ σ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have c4 : ({α, β, γ, δ} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [o1, o2, o3]), Finset.card_insert_of_notMem (by simp [o4, o5]), Finset.card_pair o6]
  have hσ : ({α, β, γ, δ} : Finset ℝ) = σ := Finset.eq_of_subset_of_card_le sub (by rw [h4, c4])
  have hsum : ∀ (f : ℝ → Matrix (Fin 16) (Fin 16) ℝ), ∑ t ∈ σ, f t = f α + (f β + (f γ + f δ)) := fun f => by
    conv_lhs => rw [← hσ]
    exact sum4 f
  rcases ho with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact gen4 hone mk R σ m E hR h hα hβ hγ hδ o4 o5 o6 hsum (by omega) (by omega) (by omega) m3 m4 (ε := 1)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact gen4 hone mk R σ m E hR h hα hβ hγ hδ o4 o5 o6 hsum (by omega) (by omega) (by omega) m3 m4 (ε := -1)
      (by linarith) (by linarith) (by linarith) (by linarith)
end m8
end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.OQ

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro R σ m E hR h h4 h7
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.OQ.fin1 (fun R σ m E hR h t ht hm => OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.LF.T3.final1 R σ m E t hR h ht hm)
    (fun _ _ _ _ _ _ _ _ _ _ D => D.mkC) R σ m E hR h h4 h7
