import OMAStatements.S_mo_151692
import Mathlib

namespace OMA_Helpers
open Real OMA.S_mo_151692

lemma const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (D : X → ℂ)
    (hD : Continuous D) (h : ∀ x, ∃ n : ℤ, D x = n * (2 * π * Complex.I)) (x y : X) :
    D x = D y := by
  choose n hn using h
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : (Int.cast ∘ n : X → ℝ) = fun x => (D x / (2 * π * Complex.I)).re := by
      funext x
      rw [hn, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
      simp
    rw [this]
    fun_prop
  rw [hn x, hn y, PreconnectedSpace.constant ‹_› hc]

lemma lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (x₀ : X) (f : X → ℂ) (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) : ∃ L : X → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = f x := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x => (⟨f x, h0 x⟩ : {z : ℂ // z ≠ 0}), by fun_prop⟩ x₀ (Complex.log (f x₀))
    (Subtype.ext (Complex.exp_log (h0 x₀)))
  exact ⟨F, F.continuous, fun x => congrArg Subtype.val (congrFun hF x)⟩

lemma cont_loop {X : Type*} [TopologicalSpace X] (A B : X → Circ) (t : X → ℝ)
    (h1 : Continuous fun x => (A x).c) (h2 : ∀ i, Continuous fun x => (A x).b i)
    (h3 : Continuous fun x => (B x).c) (h4 : ∀ i, Continuous fun x => (B x).b i)
    (ht : Continuous t) : Continuous fun x => loop (A x) (B x) (t x) := by
  have a := h2 2
  have b := h4 0
  have c := h4 1
  unfold loop Circ.pt
  fun_prop

lemma loop_per (A B : Circ) : loop A B (2 * π) = loop A B 0 := by
  simp [loop, Circ.pt]

lemma loop_ne {A B : Circ} (h : Disj A B) (θ : ℝ) : loop A B θ ≠ 0 := by
  intro h0
  have hr := congrArg Complex.re h0
  have hi := congrArg Complex.im h0
  simp only [loop, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im] at hr hi
  set x := B.pt θ - A.c with hx
  have hs := A.b.sum_sq_inner_right x
  have hx2 := A.b.sum_repr x
  simp only [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply] at hs hx2
  have hi' : inner ℝ (A.b 2) x = 0 := by linarith
  rw [hi'] at hs hx2
  set u := inner ℝ (A.b 0) x
  set v := inner ℝ (A.b 1) x
  have hn : ‖(⟨u, v⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linarith
  have hz : (⟨u, v⟩ : ℂ) ≠ 0 := by
    intro h; rw [h] at hn; simp at hn
  apply h (Complex.arg ⟨u, v⟩) θ
  have hc := Complex.cos_arg hz
  have hs' := Complex.sin_arg (⟨u, v⟩ : ℂ)
  rw [hn] at hc hs'
  simp only [div_one] at hc hs'
  rw [Circ.pt, hc, hs']
  have : B.pt θ = A.c + x := by rw [hx]; abel
  rw [this, ← hx2]
  simp

lemma disj_of {A B : Circ} (h : ∀ θ, loop A B θ ≠ 0) : Disj A B := by
  intro θ φ he
  apply h φ
  have e : B.pt φ - A.c = cos θ • A.b 0 + sin θ • A.b 1 := by rw [← he, Circ.pt]; abel
  have hs := A.b.sum_sq_inner_right (B.pt φ - A.c)
  have h0 : inner ℝ (A.b 0) (B.pt φ - A.c) = cos θ := by
    rw [e]; simp [inner_add_right, inner_smul_right, A.b.inner_eq_ite]
  have h1 : inner ℝ (A.b 1) (B.pt φ - A.c) = sin θ := by
    rw [e]; simp [inner_add_right, inner_smul_right, A.b.inner_eq_ite]
  have h2 : inner ℝ (A.b 2) (B.pt φ - A.c) = 0 := by
    rw [e]; simp [inner_add_right, inner_smul_right, A.b.inner_eq_ite]
  rw [Fin.sum_univ_three, h0, h1, h2] at hs
  have hs2 : ‖B.pt φ - A.c‖ ^ 2 = 1 := by rw [← hs]; linarith [cos_sq_add_sin_sq θ]
  rw [loop, h2, hs2]
  simp

lemma winds_iff {A B : Circ} {L : ℝ → ℂ} (hL : Continuous L)
    (h : ∀ θ, Complex.exp (L θ) = loop A B θ) (k : ℤ) :
    Winds A B k ↔ L (2 * π) - L 0 = (k : ℂ) * (2 * π * Complex.I) := by
  refine ⟨fun ⟨M, hM, hM1, hM2⟩ => ?_, fun hk => ⟨L, hL, h, hk⟩⟩
  have := const (fun x => L x - M x) (hL.sub hM) (fun x => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h x).trans (hM1 x).symm)
    exact ⟨n, by rw [hn]; ring⟩) (2 * π) 0
  rw [← hM2]
  linear_combination this

lemma uniq {A B : Circ} {k l : ℤ} (h1 : Winds A B k) (h2 : Winds A B l) : k = l := by
  obtain ⟨L, hL, h, hk⟩ := h1
  have := (winds_iff hL h l).1 h2
  rw [hk] at this
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero this

lemma part1 (A B : Circ) (h : Disj A B) : ∃! k : ℤ, Winds A B k := by
  obtain ⟨L, hL, hL1⟩ := lift (0 : ℝ) (loop A B)
    (cont_loop (fun _ => A) (fun _ => B) id (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) continuous_id) (loop_ne h)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hL1 (2 * π)).trans ((loop_per A B).trans (hL1 0).symm))
  exact ⟨n, ⟨L, hL, hL1, by rw [hn]; ring⟩, fun m hm => uniq hm ⟨L, hL, hL1, by rw [hn]; ring⟩⟩

lemma part2 (P Q : ℝ → Circ) (hP : Moves P) (hQ : Moves Q)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, Disj (P s) (Q s)) (k : ℤ) :
    Winds (P 0) (Q 0) k ↔ Winds (P 1) (Q 1) k := by
  let c : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hc : Continuous c := by fun_prop
  have hc1 : ∀ s, c s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨L, hL, hL1⟩ := lift ((0, 0) : ℝ × ℝ)
    (fun p => loop (P (c p.1)) (Q (c p.1)) p.2)
    (cont_loop (fun p : ℝ × ℝ => P (c p.1)) (fun p => Q (c p.1)) Prod.snd
      (hP.1.comp (hc.comp continuous_fst)) (fun i => (hP.2 i).comp (hc.comp continuous_fst))
      (hQ.1.comp (hc.comp continuous_fst)) (fun i => (hQ.2 i).comp (hc.comp continuous_fst))
      continuous_snd)
    (fun p => loop_ne (h _ (hc1 _)) _)
  have key := const (fun s : ℝ => L (s, 2 * π) - L (s, 0)) (by fun_prop) (fun s => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hL1 (s, 2 * π)).trans ((loop_per _ _).trans (hL1 (s, 0)).symm))
    exact ⟨n, by rw [hn]; ring⟩) 0 1
  have c0 : c 0 = 0 := by simp [c]
  have c1 : c 1 = 1 := by simp [c]
  rw [winds_iff (L := fun θ => L (0, θ)) (by fun_prop) (fun θ => by rw [hL1]; simp only [c0]),
    winds_iff (L := fun θ => L (1, θ)) (by fun_prop) (fun θ => by rw [hL1]; simp only [c1]), key]

noncomputable def cA : Circ := ⟨0, EuclideanSpace.basisFun (Fin 3) ℝ⟩
noncomputable def cB (a : ℝ) : Circ :=
  ⟨EuclideanSpace.single 0 a, (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap 1 2)⟩

lemma loop_ex (a θ : ℝ) :
    loop cA (cB a) θ = ((a ^ 2 + 2 * a * cos θ : ℝ) : ℂ) + (sin θ : ℝ) * Complex.I := by
  have e0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hn : ‖(cB a).pt θ - cA.c‖ ^ 2 - 1 = a ^ 2 + 2 * a * cos θ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, cA, cB, Circ.pt, e0]
    linarith [cos_sq_add_sin_sq θ]
  have hi : inner ℝ (cA.b 2) ((cB a).pt θ - cA.c) = sin θ := by
    simp [cA, cB, Circ.pt, e0, EuclideanSpace.inner_single_left]
  rw [loop, hn, hi]

lemma w0 : Winds cA (cB 10) 0 := by
  have hs : ∀ θ, loop cA (cB 10) θ ∈ Complex.slitPlane := fun θ => by
    left
    rw [loop_ex, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
    linarith [neg_one_le_cos θ]
  have hc : Continuous (loop cA (cB 10)) :=
    cont_loop (fun _ => cA) (fun _ => cB 10) id (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) continuous_id
  exact ⟨fun θ => Complex.log (loop cA (cB 10) θ), hc.clog hs,
    fun θ => Complex.exp_log (Complex.slitPlane_ne_zero (hs θ)), by simp [loop_per]⟩

lemma w1 : Winds cA (cB (1 / 2)) 1 := by
  have hs : ∀ θ : ℝ, 1 + Complex.exp (-(θ * Complex.I)) / 4 ∈ Complex.slitPlane := fun θ => by
    left
    have : (Complex.exp (-(θ * Complex.I))).re = cos θ := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, cos_neg]
    have h4 : (Complex.exp (-(θ * Complex.I)) / 4).re = cos θ / 4 := by
      rw [← this]; exact Complex.div_ofNat_re _ 4
    rw [Complex.add_re, h4, Complex.one_re]
    linarith [neg_one_le_cos θ]
  refine ⟨fun θ => θ * Complex.I + Complex.log (1 + Complex.exp (-(θ * Complex.I)) / 4),
    ?_, fun θ => ?_, ?_⟩
  · exact (by fun_prop : Continuous fun θ : ℝ => (θ : ℂ) * Complex.I).add
      (Continuous.clog (by fun_prop) hs)
  · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs θ)), loop_ex, mul_add,
      mul_div_assoc', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Complex.exp_mul_I]
    push_cast
    ring
  · have : Complex.exp (-(((2 * π : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [Complex.exp_neg]; push_cast; rw [Complex.exp_two_pi_mul_I]; simp
    simp only [this]
    simp

lemma disj_of_winds {A B : Circ} {k : ℤ} (h : Winds A B k) : Disj A B := by
  obtain ⟨L, -, h, -⟩ := h
  exact disj_of fun θ => by rw [← h]; exact Complex.exp_ne_zero _

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_151692.main := by
  refine ⟨part1, fun n C hC hd i j hij k => part2 _ _ (hC i) (hC j)
    (fun s hs => hd s hs i j hij) k, cA, cB (1 / 2), cB 10, disj_of_winds w1, disj_of_winds w0,
    w1, w0, ?_⟩
  rintro ⟨P, Q, hP, hQ, hd, h1, h2, h3, h4⟩
  have := (part2 P Q hP hQ hd 1).1 (by rw [h1, h2]; exact w1)
  rw [h3, h4] at this
  exact absurd (uniq this w0) (by norm_num)
