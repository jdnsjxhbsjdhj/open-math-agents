import OMAStatements.S_mo_71184
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_71184

noncomputable def ru (a : ℂ) (b : ℝ) (u : ℂ) (t : ℝ) : ℂ :=
  a * a * u + b * b * (starRingEnd ℂ) u - 2 * Complex.I * t * a * b
noncomputable def rt (a : ℂ) (b : ℝ) (u : ℂ) (t : ℝ) : ℝ :=
  t * (a.re ^ 2 + a.im ^ 2 - b ^ 2) + 2 * b * (a.re * u.im + a.im * u.re)

lemma ru_re (a : ℂ) (b : ℝ) (u : ℂ) (t : ℝ) : (ru a b u t).re =
    (a.re ^ 2 - a.im ^ 2) * u.re - 2 * a.re * a.im * u.im + b ^ 2 * u.re + 2 * t * a.im * b := by
  simp [ru]; ring
lemma ru_im (a : ℂ) (b : ℝ) (u : ℂ) (t : ℝ) : (ru a b u t).im =
    (a.re ^ 2 - a.im ^ 2) * u.im + 2 * a.re * a.im * u.re - b ^ 2 * u.im - 2 * t * a.re * b := by
  simp [ru]; ring

lemma rot_norm (a : ℂ) (b : ℝ) (u : ℂ) (t : ℝ) (h : a.re ^ 2 + a.im ^ 2 + b ^ 2 = 1) :
    Complex.normSq (ru a b u t) + rt a b u t ^ 2 = Complex.normSq u + t ^ 2 := by
  rw [Complex.normSq_apply, Complex.normSq_apply, ru_re, ru_im, rt]
  linear_combination (u.re ^ 2 + u.im ^ 2 + t ^ 2) * (a.re ^ 2 + a.im ^ 2 + b ^ 2 + 1) * h

lemma rot_inv_u (a : ℂ) (b : ℝ) (u : ℂ) (t : ℝ) (h : a.re ^ 2 + a.im ^ 2 + b ^ 2 = 1) :
    ru ((starRingEnd ℂ) a) (-b) (ru a b u t) (rt a b u t) = u := by
  apply Complex.ext
  · rw [ru_re, ru_re, ru_im, rt, Complex.conj_re, Complex.conj_im]
    linear_combination u.re * (a.re ^ 2 + a.im ^ 2 + b ^ 2 + 1) * h
  · rw [ru_im, ru_re, ru_im, rt, Complex.conj_re, Complex.conj_im]
    linear_combination u.im * (a.re ^ 2 + a.im ^ 2 + b ^ 2 + 1) * h

lemma rot_inv_t (a : ℂ) (b : ℝ) (u : ℂ) (t : ℝ) (h : a.re ^ 2 + a.im ^ 2 + b ^ 2 = 1) :
    rt ((starRingEnd ℂ) a) (-b) (ru a b u t) (rt a b u t) = t := by
  rw [rt, ru_re, ru_im, rt, Complex.conj_re, Complex.conj_im]
  linear_combination t * (a.re ^ 2 + a.im ^ 2 + b ^ 2 + 1) * h

noncomputable def ca (w : ℂ) : ℂ := ((2 / (1 + (w.re ^ 2 + w.im ^ 2)) : ℝ) : ℂ) * w
noncomputable def cb (w : ℂ) : ℝ := (1 - (w.re ^ 2 + w.im ^ 2)) / (1 + (w.re ^ 2 + w.im ^ 2))

lemma cab (w : ℂ) : (ca w).re ^ 2 + (ca w).im ^ 2 + cb w ^ 2 = 1 := by
  have h : 1 + (w.re ^ 2 + w.im ^ 2) ≠ 0 := by positivity
  simp only [ca, cb, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  ring

lemma cd_re : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.re := Complex.reCLM.contDiff
lemma cd_im : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.im := Complex.imCLM.contDiff
lemma cd_of : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff
lemma cd_conj : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℂ => (starRingEnd ℂ) x) :=
  Complex.conjCLE.contDiff

lemma cd_ca : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ca := by
  unfold ca
  refine (cd_of.comp (contDiff_const.div (contDiff_const.add
    ((cd_re.pow 2).add (cd_im.pow 2))) ?_)).mul contDiff_id
  intro w; positivity
lemma cd_cb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cb := by
  unfold cb
  refine (contDiff_const.sub ((cd_re.pow 2).add (cd_im.pow 2))).div (contDiff_const.add
    ((cd_re.pow 2).add (cd_im.pow 2))) ?_
  intro w; positivity

lemma cd_rot (f : ℂ → ℂ) (g : ℂ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 =>
      ((ru (f p.2.1) (g p.2.1) p.1 p.2.2, p.2.1, rt (f p.2.1) (g p.2.1) p.1 p.2.2) : R5)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => p.1) := contDiff_fst
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => p.2.1) := contDiff_snd.fst
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => p.2.2) := contDiff_snd.snd
  have hF := hf.comp h2
  have hG := hg.comp h2
  have hGc := cd_of.comp hG
  have h3c := cd_of.comp h3
  refine ContDiff.prodMk ?_ (h2.prodMk ?_)
  · unfold ru
    exact (((hF.mul hF).mul h1).add ((hGc.mul hGc).mul (cd_conj.comp h1))).sub
      (((contDiff_const.mul h3c).mul hF).mul hGc)
  · unfold rt
    exact (h3.mul ((((cd_re.comp hF).pow 2).add ((cd_im.comp hF).pow 2)).sub (hG.pow 2))).add
      ((contDiff_const.mul hG).mul (((cd_re.comp hF).mul (cd_im.comp h1)).add
        ((cd_im.comp hF).mul (cd_re.comp h1))))

lemma ext_S : Extends !![1, 2; 0, 1] := by
  refine ⟨_, _, cd_rot ca cb cd_ca cd_cb,
    cd_rot (fun w => (starRingEnd ℂ) (ca w)) (fun w => - cb w) (cd_conj.comp cd_ca) cd_cb.neg,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, w, t⟩
    simp only [rot_inv_u _ _ _ _ (cab w), rot_inv_t _ _ _ _ (cab w)]
  · rintro ⟨u, w, t⟩
    have h : ((starRingEnd ℂ) (ca w)).re ^ 2 + ((starRingEnd ℂ) (ca w)).im ^ 2
        + (- cb w) ^ 2 = 1 := by
      have := cab w
      simpa using this
    have e1 := rot_inv_u _ _ u t h
    have e2 := rot_inv_t _ _ u t h
    rw [Complex.conj_conj, neg_neg] at e1 e2
    simp only [e1, e2]
  · rintro ⟨u, w, t⟩
    have := rot_norm _ _ u t (cab w)
    simp only [rho]
    linarith
  · intro x y
    have hn : (Complex.exp (y * Complex.I)).re ^ 2 + (Complex.exp (y * Complex.I)).im ^ 2 = 1 := by
      rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact Real.cos_sq_add_sin_sq y
    have ha : ca (Complex.exp (y * Complex.I)) = Complex.exp (y * Complex.I) := by
      rw [ca, hn]; norm_num
    have hb : cb (Complex.exp (y * Complex.I)) = 0 := by
      rw [cb, hn]; norm_num
    simp only [torus, ha, hb]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [ru]
      simp [← Complex.exp_add]
      congr 1; ring
    · simp
    · simp [rt]

lemma ext_mul {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : Extends A) (hB : Extends B) :
    Extends (A * B) := by
  obtain ⟨F, G, h1, h2, h3, h4, h5, h6⟩ := hA
  obtain ⟨F', G', h1', h2', h3', h4', h5', h6'⟩ := hB
  refine ⟨F ∘ F', G' ∘ G, h1.comp h1', h2'.comp h2, h3.comp h3', h4.comp h4', ?_, ?_⟩
  · intro p; simp [h5, h5']
  · intro x y
    simp only [Function.comp, h6', h6, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    congr 1 <;> ring

lemma ext_swap : Extends !![0, 1; 1, 0] := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => ((p.2.1, p.1, p.2.2) : R5)) :=
    contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd)
  refine ⟨_, _, hc, hc, fun p => rfl, fun p => rfl, ?_, ?_⟩
  · intro p; simp only [rho]; ring
  · intro x y; simp [torus]

lemma ext_D : Extends !![-1, 0; 0, 1] := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : R5 => (((starRingEnd ℂ) p.1, p.2.1, p.2.2) : R5)) :=
    (cd_conj.comp contDiff_fst).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)
  refine ⟨_, _, hc, hc, fun p => by simp, fun p => by simp, ?_, ?_⟩
  · intro p; simp [rho]
  · intro x y; simp [torus, ← Complex.exp_conj]

lemma ext_one : Extends !![1, 0; 0, 1] := by
  simpa using ext_mul ext_swap ext_swap

lemma st_swap {a b c d : ℤ} (h : Extends !![c, d; a, b]) : Extends !![a, b; c, d] := by
  simpa using ext_mul ext_swap h
lemma st_neg {a b c d : ℤ} (h : Extends !![-a, -b; c, d]) : Extends !![a, b; c, d] := by
  simpa using ext_mul ext_D h
lemma st_sub {a b c d : ℤ} (h : Extends !![a - 2 * c, b - 2 * d; c, d]) :
    Extends !![a, b; c, d] := by
  simpa using ext_mul ext_S h
lemma st_add {a b c d : ℤ} (h : Extends !![a + 2 * c, b + 2 * d; c, d]) :
    Extends !![a, b; c, d] := by
  apply st_neg
  apply st_sub
  apply st_neg
  convert h using 3 <;> ring_nf

lemma ext_diag (a d : ℤ) (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1) :
    Extends !![a, 0; 0, d] := by
  have h1 : ∀ e : ℤ, (e = 1 ∨ e = -1) → Extends !![e, 0; 0, 1] := by
    rintro e (rfl | rfl)
    · exact ext_one
    · exact ext_D
  have h2 : Extends !![d, 0; 0, 1] := h1 d hd
  have h3 := ext_mul (ext_mul (ext_mul ext_swap h2) ext_swap) (h1 a ha)
  simpa using h3

lemma ext_upper (n : ℕ) : ∀ (a b d : ℤ), b.natAbs ≤ n → (a = 1 ∨ a = -1) → (d = 1 ∨ d = -1) →
    b % 2 = 0 → Extends !![a, b; 0, d] := by
  induction n with
  | zero =>
    intro a b d hb ha hd _
    obtain rfl : b = 0 := by omega
    exact ext_diag a d ha hd
  | succ n ih =>
    intro a b d hb ha hd h2
    by_cases h0 : b = 0
    · subst h0; exact ext_diag a d ha hd
    by_cases hs : (b - 2 * d).natAbs < b.natAbs
    · apply st_sub
      have := ih a (b - 2 * d) d (by omega) ha hd (by omega)
      simpa using this
    · apply st_add
      have := ih a (b + 2 * d) d (by omega) ha hd (by omega)
      simpa using this

lemma ext_c0 (a b d : ℤ) (h : a * d = 1 ∨ a * d = -1) (h2 : (b + d) % 2 = 1) :
    Extends !![a, b; 0, d] := by
  have ha : a = 1 ∨ a = -1 := by
    rcases h with h | h
    · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one d h)
    · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (-d) (by linarith))
  have hd : d = 1 ∨ d = -1 := by
    rcases ha with rfl | rfl <;> omega
  exact ext_upper _ a b d le_rfl ha hd (by omega)

lemma ext_all (n : ℕ) : ∀ (a b c d : ℤ), a.natAbs + c.natAbs ≤ n →
    (a * d - b * c = 1 ∨ a * d - b * c = -1) → (a + c) % 2 = 1 → (b + d) % 2 = 1 →
    Extends !![a, b; c, d] := by
  induction n with
  | zero => intro a b c d h _ h1 _; omega
  | succ n ih =>
    intro a b c d hn hdet h1 h2
    by_cases hc : c = 0
    · subst hc
      exact ext_c0 a b d (by simpa using hdet) h2
    by_cases ha : a = 0
    · subst ha
      apply st_swap
      refine ext_c0 c d b ?_ (by omega)
      rcases hdet with h | h
      · right; linarith
      · left; linarith
    by_cases s1 : (a - 2 * c).natAbs < a.natAbs
    · exact st_sub (ih _ _ _ _ (by omega)
        (by rcases hdet with h | h
            · left; linarith
            · right; linarith) (by omega) (by omega))
    by_cases s2 : (a + 2 * c).natAbs < a.natAbs
    · exact st_add (ih _ _ _ _ (by omega)
        (by rcases hdet with h | h
            · left; linarith
            · right; linarith) (by omega) (by omega))
    apply st_swap
    by_cases s3 : (c - 2 * a).natAbs < c.natAbs
    · exact st_sub (ih _ _ _ _ (by omega)
        (by rcases hdet with h | h
            · right; linarith
            · left; linarith) (by omega) (by omega))
    · exact st_add (ih _ _ _ _ (by omega)
        (by rcases hdet with h | h
            · right; linarith
            · left; linarith) (by omega) (by omega))

lemma parity (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (h1 : a * c % 2 = 0) (h2 : b * d % 2 = 0) : (a + c) % 2 = 1 ∧ (b + d) % 2 = 1 := by
  have h3 : (a * d - b * c) % 2 = 1 := by omega
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
  rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
  simp [Int.sub_emod, Int.add_emod, Int.mul_emod, ha, hb, hc, hd] at h1 h2 h3 ⊢

lemma ext_main (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1 ∨ A.det = -1)
    (hq : PreservesQ A) : Extends A := by
  rw [Matrix.det_fin_two] at hdet
  have h1 := hq 1 0
  have h2 := hq 0 1
  simp only [mul_one, mul_zero, add_zero, zero_add, Int.ModEq] at h1 h2
  obtain ⟨p1, p2⟩ := parity _ _ _ _ hdet (by simpa using h1) (by simpa using h2)
  rw [Matrix.eta_fin_two A]
  exact ext_all _ _ _ _ _ le_rfl hdet p1 p2

lemma conj_eq : T4 * T3 * T4⁻¹ = !![2, 1; -1, 0] := by
  have : T4⁻¹ = !![1, 0; 1, 1] := by
    apply Matrix.inv_eq_right_inv
    simp [T4, Matrix.one_fin_two]
  rw [this]
  simp [T4, T3]

lemma conj_q : PreservesQ (T4 * T3 * T4⁻¹) := by
  rw [conj_eq]
  intro x y
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  apply Int.modEq_iff_dvd.2
  exact ⟨x * x + x * y, by ring⟩

end OMA_Helpers

open OMA.S_mo_71184 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_71184.main := by
  refine ⟨?_, ext_main _ ?_ conj_q, ext_main, conj_q, ?_, ?_⟩
  · intro x y
    simp only [rho, torus, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linarith [Real.cos_sq_add_sin_sq x, Real.cos_sq_add_sin_sq y]
  · left
    rw [conj_eq, Matrix.det_fin_two]
    simp
  · intro h
    have := h 0 1
    simp [T3, Int.ModEq] at this
  · intro h
    have := h 1 0
    simp [T4, Int.ModEq] at this
