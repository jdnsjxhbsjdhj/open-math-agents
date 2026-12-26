import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H2

open scoped Classical Topology
noncomputable section

private def B {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R] (u v : Fin n → R) : R :=
  ∑ i, ∑ j, u i * (Q i j : R) * v j

private lemma B_symm {n : ℕ} {Q : Fin n → Fin n → ℤ} (hQ : ∀ i j, Q i j = Q j i)
    {R : Type} [CommRing R] (u v : Fin n → R) : B Q u v = B Q v u := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hQ j i]
  ring

private lemma B_add_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u₁ u₂ v : Fin n → R) : B Q (u₁ + u₂) v = B Q u₁ v + B Q u₂ v := by
  unfold B
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma B_add_right {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u v₁ v₂ : Fin n → R) : B Q u (v₁ + v₂) = B Q u v₁ + B Q u v₂ := by
  unfold B
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma B_sub_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u₁ u₂ v : Fin n → R) : B Q (u₁ - u₂) v = B Q u₁ v - B Q u₂ v := by
  unfold B
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma B_sub_right {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u v₁ v₂ : Fin n → R) : B Q u (v₁ - v₂) = B Q u v₁ - B Q u v₂ := by
  unfold B
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma B_smul_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (c : R) (u v : Fin n → R) : B Q (c • u) v = c * B Q u v := by
  unfold B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma B_smul_right {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (c : R) (u v : Fin n → R) : B Q u (c • v) = c * B Q u v := by
  unfold B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma B_zero_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (v : Fin n → R) : B Q 0 v = 0 := by
  simp [B]

private lemma B_zero_right {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u : Fin n → R) : B Q u 0 = 0 := by
  simp [B]

private lemma B_sum_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    {ι : Type*} (s : Finset ι) (u : ι → Fin n → R) (v : Fin n → R) :
    B Q (∑ k ∈ s, u k) v = ∑ k ∈ s, B Q (u k) v := by
  induction s using Finset.induction_on with
  | empty => simp [B_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, B_add_left, ih, Finset.sum_insert ha]

private lemma B_int_cast_real {n : ℕ} (Q : Fin n → Fin n → ℤ) (u v : Fin n → ℤ) :
    B Q (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) = ((B Q (R := ℤ) u v : ℤ) : ℝ) := by
  unfold B
  push_cast
  rfl

private def mkComplex {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℂ :=
  fun i => (x i : ℂ) + Complex.I * (y i : ℂ)

private lemma mkComplex_re_im {n : ℕ} (η : Fin n → ℂ) :
    mkComplex (fun i => (η i).re) (fun i => (η i).im) = η := by
  ext i
  simpa [mkComplex, mul_comm Complex.I] using Complex.re_add_im (η i)

private lemma B_mkComplex_self_re {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) :
    (B Q (mkComplex x y) (mkComplex x y)).re = B Q x x - B Q y y := by
  unfold B mkComplex
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

private lemma B_mkComplex_self_im {n : ℕ} {Q : Fin n → Fin n → ℤ} (hQ : ∀ i j, Q i j = Q j i)
    (x y : Fin n → ℝ) :
    (B Q (mkComplex x y) (mkComplex x y)).im = 2 * B Q x y := by
  have h1 : (B Q (mkComplex x y) (mkComplex x y)).im = B Q x y + B Q y x := by
    unfold B mkComplex
    rw [Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    ring
  rw [h1, B_symm hQ y x]
  ring

private lemma B_mkComplex_star_re {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) :
    (B Q (mkComplex x y) (star (mkComplex x y))).re = B Q x x + B Q y y := by
  unfold B mkComplex
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma B_real_mkComplex_re {n : ℕ} (Q : Fin n → Fin n → ℤ) (v x y : Fin n → ℝ) :
    (B Q (fun i => (v i : ℂ)) (mkComplex x y)).re = B Q v x := by
  unfold B mkComplex
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

private lemma B_real_mkComplex_im {n : ℕ} (Q : Fin n → Fin n → ℤ) (v x y : Fin n → ℝ) :
    (B Q (fun i => (v i : ℂ)) (mkComplex x y)).im = B Q v y := by
  unfold B mkComplex
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

private lemma B_real_mkComplex_eq_zero_iff {n : ℕ} (Q : Fin n → Fin n → ℤ) (v x y : Fin n → ℝ) :
    B Q (fun i => (v i : ℂ)) (mkComplex x y) = 0 ↔ B Q v x = 0 ∧ B Q v y = 0 := by
  rw [Complex.ext_iff, B_real_mkComplex_re, B_real_mkComplex_im]
  simp

private lemma per_mkComplex_iff {n : ℕ} {Q : Fin n → Fin n → ℤ} (hQ : ∀ i j, Q i j = Q j i)
    (x y : Fin n → ℝ) :
    (B Q (mkComplex x y) (mkComplex x y) = 0 ∧
      0 < (B Q (mkComplex x y) (star (mkComplex x y))).re) ↔
      (B Q x x = B Q y y ∧ B Q x y = 0 ∧ 0 < B Q x x) := by
  rw [Complex.ext_iff, B_mkComplex_self_re, B_mkComplex_self_im hQ, B_mkComplex_star_re]
  simp only [Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private lemma continuous_B_real {n : ℕ} (Q : Fin n → Fin n → ℤ) :
    Continuous (fun uv : (Fin n → ℝ) × (Fin n → ℝ) => B Q uv.1 uv.2) := by
  unfold B
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply i).comp continuous_fst).mul continuous_const).mul
    ((continuous_apply j).comp continuous_snd)

private lemma continuous_mkComplex {n : ℕ} :
    Continuous (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => mkComplex xy.1 xy.2) := by
  refine continuous_pi fun i => ?_
  exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)))

private lemma continuousAt_comp' {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {g : β → γ} {f : α → β} {x : α}
    (hg : ContinuousAt g (f x)) (hf : ContinuousAt f x) :
    ContinuousAt (fun a => g (f a)) x :=
  hg.comp hf

private lemma continuousAt_finsetSum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hEq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_B_real {α : Type*} [TopologicalSpace α] {n : ℕ}
    (Q : Fin n → Fin n → ℤ) {f g : α → Fin n → ℝ} {x : α}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => B Q (f a) (g a)) x := by
  unfold B
  refine continuousAt_finsetSum _ fun i _ => continuousAt_finsetSum _ fun j _ => ?_
  have hfi : ContinuousAt (fun a => f a i) x := (continuous_apply i).continuousAt.comp hf
  have hgj : ContinuousAt (fun a => g a j) x := (continuous_apply j).continuousAt.comp hg
  exact (hfi.mul continuousAt_const).mul hgj

/-! Part 1: Gram-Schmidt helper definitions (top-level to keep term size small) -/

private def gsOrth {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  y - (B Q x y / B Q x x) • x

private def gsScale {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  Real.sqrt (B Q x x / B Q (gsOrth Q x y) (gsOrth Q x y)) • gsOrth Q x y

private def gsComplex {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) : Fin n → ℂ :=
  mkComplex x (gsScale Q x y)

private lemma gsOrth_orth {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) : B Q x (gsOrth Q x y) = 0 := by
  simp only [gsOrth, B_sub_right, B_smul_right]
  field_simp [hx]
  ring

private lemma gsScale_orth {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) : B Q x (gsScale Q x y) = 0 := by
  simp only [gsScale, B_smul_right, gsOrth_orth Q hx, mul_zero]

private lemma gsScale_norm_eq {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : 0 < B Q x x) (hy' : 0 < B Q (gsOrth Q x y) (gsOrth Q x y)) :
    B Q x x = B Q (gsScale Q x y) (gsScale Q x y) := by
  simp only [gsScale, B_smul_left, B_smul_right]
  set r := Real.sqrt (B Q x x / B Q (gsOrth Q x y) (gsOrth Q x y))
  have hr2 : r * r = B Q x x / B Q (gsOrth Q x y) (gsOrth Q x y) :=
    Real.mul_self_sqrt (le_of_lt (div_pos hx hy'))
  calc B Q x x = (B Q x x / B Q (gsOrth Q x y) (gsOrth Q x y)) *
          B Q (gsOrth Q x y) (gsOrth Q x y) := by field_simp [ne_of_gt hy']
    _ = (r * r) * B Q (gsOrth Q x y) (gsOrth Q x y) := by rw [hr2]
    _ = r * (r * B Q (gsOrth Q x y) (gsOrth Q x y)) := by ring

private lemma gsScale_orth_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {v x y : Fin n → ℝ}
    (hvx : B Q v x = 0) (hvy : B Q v y = 0) : B Q v (gsScale Q x y) = 0 := by
  simp only [gsScale, gsOrth, B_smul_right, B_sub_right, hvx, hvy, mul_zero, sub_zero]

private lemma continuousAt_gsOrth {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) :
    ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q p.1 p.2) (x, y) := by
  have hBxy : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => B Q p.1 p.2) (x, y) :=
    (continuous_B_real Q).continuousAt
  have hBxx : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => B Q p.1 p.1) (x, y) :=
    continuousAt_B_real Q continuousAt_fst continuousAt_fst
  exact continuousAt_snd.sub ((hBxy.div hBxx hx).smul continuousAt_fst)

private lemma continuousAt_gsScale {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) (hy' : B Q (gsOrth Q x y) (gsOrth Q x y) ≠ 0) :
    ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsScale Q p.1 p.2) (x, y) := by
  have hO := continuousAt_gsOrth Q hx (y := y)
  have hBxx : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => B Q p.1 p.1) (x, y) :=
    continuousAt_B_real Q continuousAt_fst continuousAt_fst
  have hBO : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      B Q (gsOrth Q p.1 p.2) (gsOrth Q p.1 p.2)) (x, y) :=
    continuousAt_B_real Q hO hO
  exact (continuousAt_comp' (g := Real.sqrt) Real.continuous_sqrt.continuousAt
    (hBxx.div hBO hy')).smul hO

private lemma continuousAt_gsComplex {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) (hy' : B Q (gsOrth Q x y) (gsOrth Q x y) ≠ 0) :
    ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q p.1 p.2) (x, y) :=
  continuousAt_comp' (g := fun uv : (Fin n → ℝ) × (Fin n → ℝ) => mkComplex uv.1 uv.2)
    continuous_mkComplex.continuousAt (continuousAt_fst.prodMk (continuousAt_gsScale Q hx hy'))

/-! Part 2: Primitive integral vectors -/

private lemma exists_primitive_of_ne_zero {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (v : Fin n → ℤ) (hv : v ≠ 0) (hviso : B Q v v = 0) :
    ∃ (α : Fin n → ℤ) (g : ℕ), 0 < g ∧ v = (g : ℤ) • α ∧ α ≠ 0 ∧ B Q α α = 0 ∧
      ∀ β : Fin n → ℤ,
        (∃ r : ℝ, (fun i => (β i : ℝ)) = r • (fun i => (α i : ℝ))) → ∃ k : ℤ, β = k • α := by
  let g : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)
  have hg_pos : 0 < g := by
    by_contra hle
    have hg0 : g = 0 := by omega
    apply hv
    ext i
    have hdv : g ∣ (v i).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ i) (f := fun j => (v j).natAbs)
    rw [hg0] at hdv
    exact Int.natAbs_eq_zero.mp (zero_dvd_iff.mp hdv)
  let α : Fin n → ℤ := fun i => v i / (g : ℤ)
  have hdiv : ∀ i, (g : ℤ) * α i = v i := by
    intro i
    have hdvd_nat : g ∣ (v i).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ i) (f := fun j => (v j).natAbs)
    have hdvd_int : (g : ℤ) ∣ v i := Int.ofNat_dvd_left.mpr hdvd_nat
    exact Int.mul_ediv_cancel' hdvd_int
  have hv_eq : v = (g : ℤ) • α := by
    ext i
    exact (hdiv i).symm
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hv
    rw [hv_eq, h0, smul_zero]
  have hg_int_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hg_pos)
  have hα_iso : B Q α α = 0 := by
    have h1 : B Q ((g : ℤ) • α) ((g : ℤ) • α) = 0 := by rwa [← hv_eq]
    rw [B_smul_left, B_smul_right] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact (hg_int_ne h2).elim
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact (hg_int_ne h3).elim
      · exact h3
  have hgcd1 : Finset.univ.gcd (fun i => (α i).natAbs) = 1 := by
    set d := Finset.univ.gcd (fun i => (α i).natAbs)
    have hgd : g * d ∣ g := by
      refine Finset.dvd_gcd fun i _ => ?_
      have hd_i : d ∣ (α i).natAbs := Finset.gcd_dvd (Finset.mem_univ i) (f := fun j => (α j).natAbs)
      have hmul_abs : (v i).natAbs = g * (α i).natAbs := by
        have := congr_arg Int.natAbs (hdiv i)
        simpa [Int.natAbs_mul] using this.symm
      rw [hmul_abs]
      exact Nat.mul_dvd_mul_left g hd_i
    have hd1 : d ∣ 1 := by
      have : g * d ∣ g * 1 := by simpa using hgd
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
    exact Nat.dvd_one.mp hd1
  refine ⟨α, g, hg_pos, hv_eq, hα_ne, hα_iso, fun β ⟨r, hr⟩ => ?_⟩
  have hex_i : ∃ i₀ : Fin n, α i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hα_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  let q : ℚ := (β i₀ : ℚ) / (α i₀ : ℚ)
  have hq_real : (q : ℝ) = r := by
    have h1 : (β i₀ : ℝ) = r * (α i₀ : ℝ) := congr_fun hr i₀
    have hαR : (α i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
    have h2 : r = (β i₀ : ℝ) / (α i₀ : ℝ) := eq_div_of_mul_eq hαR h1.symm
    rw [h2]
    simp [q]
  have hq_all : ∀ i, (β i : ℚ) = q * (α i : ℚ) := by
    intro i
    have h1 : (β i : ℝ) = (q : ℝ) * (α i : ℝ) := by
      rw [hq_real]
      exact congr_fun hr i
    exact_mod_cast h1
  have hden_dvd : ∀ i, q.den ∣ (α i).natAbs := by
    intro i
    have h1 := hq_all i
    rw [← Rat.num_div_den q] at h1
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h2 : (β i : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (α i : ℚ) := by
      field_simp [hden_ne] at h1 ⊢
      linarith
    have h3 : β i * (q.den : ℤ) = q.num * α i := by exact_mod_cast h2
    have h4 : q.den ∣ (q.num * α i).natAbs := by
      have h5 := congr_arg Int.natAbs h3
      rw [Int.natAbs_mul] at h5
      exact ⟨(β i).natAbs, by rw [← h5, Int.natAbs_natCast, mul_comm]⟩
    rw [Int.natAbs_mul] at h4
    exact q.reduced.symm.dvd_of_dvd_mul_left h4
  have hden1 : q.den = 1 := by
    have hd : q.den ∣ Finset.univ.gcd (fun i => (α i).natAbs) :=
      Finset.dvd_gcd fun i _ => hden_dvd i
    rw [hgcd1] at hd
    exact Nat.dvd_one.mp hd
  refine ⟨q.num, ?_⟩
  ext i
  have h1 := hq_all i
  rw [← Rat.num_div_den q, hden1] at h1
  simp only [Nat.cast_one, div_one] at h1
  exact_mod_cast h1

/-! Part 3: Nonzero kernel vector of a 2 x 3 real system and real null pair in P0^perp -/

private lemma exists_ne_zero_orth_two (a b : Fin 3 → ℝ) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ (∑ k : Fin 3, c k * a k = 0) ∧ (∑ k : Fin 3, c k * b k = 0) := by
  let c0 := a 1 * b 2 - a 2 * b 1
  let c1 := a 2 * b 0 - a 0 * b 2
  let c2 := a 0 * b 1 - a 1 * b 0
  let cross : Fin 3 → ℝ := ![c0, c1, c2]
  by_cases hcross : cross ≠ 0
  · refine ⟨cross, hcross, ?_, ?_⟩
    · simp [Fin.sum_univ_three, cross, c0, c1, c2]; ring
    · simp [Fin.sum_univ_three, cross, c0, c1, c2]; ring
  · push Not at hcross
    have h0 : a 1 * b 2 - a 2 * b 1 = 0 := congr_fun hcross 0
    have h1 : a 2 * b 0 - a 0 * b 2 = 0 := congr_fun hcross 1
    have h2 : a 0 * b 1 - a 1 * b 0 = 0 := congr_fun hcross 2
    by_cases ha0 : a 0 ≠ 0
    · refine ⟨![-a 1, a 0, 0], ?_, ?_, ?_⟩
      · intro h; exact ha0 (congr_fun h 1)
      · simp [Fin.sum_univ_three]; ring
      · simp [Fin.sum_univ_three]; linarith
    · push Not at ha0
      by_cases ha1 : a 1 ≠ 0
      · refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
        · intro h; have := congr_fun h 0; norm_num at this
        · simp [Fin.sum_univ_three, ha0]
        · simp only [Fin.sum_univ_three]
          have : a 1 * b 0 = 0 := by rw [ha0, zero_mul] at h2; linarith
          have hb0 : b 0 = 0 := (mul_eq_zero.mp this).resolve_left ha1
          simp [hb0]
      · push Not at ha1
        by_cases ha2 : a 2 ≠ 0
        · refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
          · intro h; have := congr_fun h 0; norm_num at this
          · simp [Fin.sum_univ_three, ha0]
          · simp only [Fin.sum_univ_three]
            have : a 2 * b 0 = 0 := by rw [ha0, zero_mul] at h1; linarith
            have hb0 : b 0 = 0 := (mul_eq_zero.mp this).resolve_left ha2
            simp [hb0]
        · push Not at ha2
          by_cases hb0 : b 0 ≠ 0
          · refine ⟨![-b 1, b 0, 0], ?_, ?_, ?_⟩
            · intro h; exact hb0 (congr_fun h 1)
            · simp [Fin.sum_univ_three, ha0, ha1, ha2]
            · simp [Fin.sum_univ_three]; ring
          · push Not at hb0
            refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
            · intro h; have := congr_fun h 0; norm_num at this
            · simp [Fin.sum_univ_three, ha0]
            · simp [Fin.sum_univ_three, hb0]

private lemma exists_real_null_pair {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hQpos : ∃ p : Fin 3 → Fin n → ℝ,
      ∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < B Q (∑ k, c k • p k) (∑ k, c k • p k))
    {x₀ y₀ eR : Fin n → ℝ}
    (hxy_eq : B Q x₀ x₀ = B Q y₀ y₀) (hxy_orth : B Q x₀ y₀ = 0) (hx0_pos : 0 < B Q x₀ x₀)
    (heR_iso : B Q eR eR = 0) (horth : ¬ (B Q eR x₀ = 0 ∧ B Q eR y₀ = 0)) :
    ∃ v₀ z₀ : Fin n → ℝ,
      B Q v₀ v₀ = 0 ∧ B Q v₀ x₀ = 0 ∧ B Q v₀ y₀ = 0 ∧ B Q v₀ z₀ = 1 ∧ B Q eR v₀ ≠ 0 := by
  have hy0_pos : 0 < B Q y₀ y₀ := by linarith
  obtain ⟨p, hp⟩ := hQpos
  obtain ⟨c, hc_ne, hc_x, hc_y⟩ :=
    exists_ne_zero_orth_two (fun k => B Q (p k) x₀) (fun k => B Q (p k) y₀)
  let wPlus : Fin n → ℝ := ∑ k, c k • p k
  have hwPlus_pos : 0 < B Q wPlus wPlus := hp c hc_ne
  have hwPlus_x : B Q wPlus x₀ = 0 := by rw [B_sum_left]; simpa [B_smul_left] using hc_x
  have hwPlus_y : B Q wPlus y₀ = 0 := by rw [B_sum_left]; simpa [B_smul_left] using hc_y
  let sPlus : ℝ := Real.sqrt (B Q wPlus wPlus)
  have hsPlus_pos : 0 < sPlus := Real.sqrt_pos.mpr hwPlus_pos
  let uPlus : Fin n → ℝ := sPlus⁻¹ • wPlus
  have huPlus_norm : B Q uPlus uPlus = 1 := by
    rw [B_smul_left, B_smul_right]
    have hsq : sPlus * sPlus = B Q wPlus wPlus := Real.mul_self_sqrt (le_of_lt hwPlus_pos)
    field_simp [ne_of_gt hsPlus_pos]
    linarith
  have huPlus_x : B Q uPlus x₀ = 0 := by rw [B_smul_left, hwPlus_x, mul_zero]
  have huPlus_y : B Q uPlus y₀ = 0 := by rw [B_smul_left, hwPlus_y, mul_zero]
  let ax := B Q eR x₀ / B Q x₀ x₀
  let ay := B Q eR y₀ / B Q y₀ y₀
  let e1 : Fin n → ℝ := eR - ax • x₀ - ay • y₀
  have he1_x : B Q e1 x₀ = 0 := by
    simp only [e1, B_sub_left, B_smul_left, B_symm hQsymm y₀ x₀, hxy_orth, mul_zero, sub_zero, ax]
    field_simp [ne_of_gt hx0_pos]
    ring
  have he1_y : B Q e1 y₀ = 0 := by
    simp only [e1, B_sub_left, B_smul_left, hxy_orth, mul_zero, sub_zero, ay]
    field_simp [ne_of_gt hy0_pos]
    ring
  let au := B Q e1 uPlus
  let e2 : Fin n → ℝ := e1 - au • uPlus
  have he2_x : B Q e2 x₀ = 0 := by
    simp only [e2, B_sub_left, B_smul_left, he1_x, huPlus_x, mul_zero, sub_zero]
  have he2_y : B Q e2 y₀ = 0 := by
    simp only [e2, B_sub_left, B_smul_left, he1_y, huPlus_y, mul_zero, sub_zero]
  have he2_u : B Q e2 uPlus = 0 := by
    simp only [e2, B_sub_left, B_smul_left, huPlus_norm, mul_one, au, sub_self]
  have he1_sq : B Q e1 e1 = -((B Q eR x₀)^2 / B Q x₀ x₀) - (B Q eR y₀)^2 / B Q y₀ y₀ := by
    have h1 : B Q e1 e1 = B Q e1 eR := by
      simp only [e1, B_sub_right, B_smul_right]
      have h1x : B Q e1 x₀ = 0 := he1_x
      have h1y : B Q e1 y₀ = 0 := he1_y
      simp only [e1] at h1x h1y
      rw [h1x, h1y]
      ring
    rw [h1]
    simp only [e1, B_sub_left, B_smul_left, heR_iso, B_symm hQsymm x₀ eR, B_symm hQsymm y₀ eR, ax, ay]
    field_simp [ne_of_gt hx0_pos, ne_of_gt hy0_pos]
    ring
  have he2_neg : B Q e2 e2 < 0 := by
    have h2 : B Q e2 e2 = B Q e1 e1 - au ^ 2 := by
      simp only [e2, B_sub_left, B_sub_right, B_smul_left, B_smul_right,
        B_symm hQsymm uPlus e1, huPlus_norm, au]
      ring
    rw [h2, he1_sq]
    have hsum_pos : 0 < (B Q eR x₀)^2 / B Q x₀ x₀ + (B Q eR y₀)^2 / B Q y₀ y₀ := by
      rcases not_and_or.mp horth with hx | hy
      · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hx) hx0_pos)
          (div_nonneg (sq_nonneg _) (le_of_lt hy0_pos))
      · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (le_of_lt hx0_pos))
          (div_pos (sq_pos_of_ne_zero hy) hy0_pos)
    have hau_sq : 0 ≤ au ^ 2 := sq_nonneg au
    linarith
  let sMinus : ℝ := Real.sqrt (- B Q e2 e2)
  have hsMinus_pos : 0 < sMinus := Real.sqrt_pos.mpr (by linarith)
  let uMinus : Fin n → ℝ := sMinus⁻¹ • e2
  have huMinus_norm : B Q uMinus uMinus = -1 := by
    rw [B_smul_left, B_smul_right]
    have hsq : sMinus * sMinus = - B Q e2 e2 := Real.mul_self_sqrt (by linarith)
    field_simp [ne_of_gt hsMinus_pos]
    linarith
  have huMinus_x : B Q uMinus x₀ = 0 := by rw [B_smul_left, he2_x, mul_zero]
  have huMinus_y : B Q uMinus y₀ = 0 := by rw [B_smul_left, he2_y, mul_zero]
  have huMinus_u : B Q uMinus uPlus = 0 := by rw [B_smul_left, he2_u, mul_zero]
  have heR_uMinus_ne : B Q eR uMinus ≠ 0 := by
    have h1 : B Q eR e2 = B Q e2 e2 := by
      have h2 : B Q e2 e2 = B Q e2 eR := by
        have : B Q e2 e1 = B Q e2 eR := by
          simp only [e1, B_sub_right, B_smul_right, he2_x, he2_y, mul_zero, sub_zero]
        rw [← this]
        simp only [e2, B_sub_right, B_smul_right]
        have hu' : B Q e2 uPlus = 0 := he2_u
        simp only [e2] at hu'
        rw [hu']
        ring
      rw [h2, B_symm hQsymm e2 eR]
    rw [B_smul_right, h1]
    exact mul_ne_zero (inv_ne_zero (ne_of_gt hsMinus_pos)) (ne_of_lt he2_neg)
  let σ : ℝ := if B Q eR (uPlus + uMinus) ≠ 0 then 1 else -1
  have hσ_sq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  refine ⟨uPlus + σ • uMinus, (1 / 2 : ℝ) • (uPlus - σ • uMinus), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [B_add_left, B_add_right, B_smul_left, B_smul_right,
      huPlus_norm, huMinus_norm, huMinus_u, B_symm hQsymm uPlus uMinus]
    calc 1 + σ * 0 + σ * (0 + σ * -1) = 1 - σ * σ := by ring
      _ = 0 := by rw [hσ_sq]; ring
  · simp only [B_add_left, B_smul_left, huPlus_x, huMinus_x, mul_zero, add_zero]
  · simp only [B_add_left, B_smul_left, huPlus_y, huMinus_y, mul_zero, add_zero]
  · simp only [B_smul_right, B_add_left, B_sub_right, B_smul_left,
      huPlus_norm, huMinus_norm, huMinus_u, B_symm hQsymm uPlus uMinus]
    calc (1 / 2 : ℝ) * (1 + σ * 0 - σ * (0 + σ * -1)) = (1 / 2 : ℝ) * (1 + σ * σ) := by ring
      _ = 1 := by rw [hσ_sq]; ring
  · by_cases h : B Q eR (uPlus + uMinus) ≠ 0
    · simp [σ, h]
    · push Not at h
      have hsum : B Q eR uPlus + B Q eR uMinus = 0 := by rwa [B_add_right] at h
      simp only [σ, h, ne_eq, not_true_eq_false, ↓reduceIte, neg_smul, one_smul,
        ← sub_eq_add_neg, B_sub_right]
      intro hsub
      apply heR_uMinus_ne
      linarith

/-! Part 4: Finding an integral isotropic vector orthogonal to a nearby period point -/

private def nullPhi {n : ℕ} (Q : Fin n → Fin n → ℤ) (eR w : Fin n → ℝ) : Fin n → ℝ :=
  (2 * B Q eR w) • w - (B Q w w) • eR

private def projPerp {n : ℕ} (Q : Fin n → Fin n → ℤ) (z₀ a v : Fin n → ℝ) : Fin n → ℝ :=
  a - (B Q v a / B Q v z₀) • z₀

private lemma continuous_nullPhi {n : ℕ} (Q : Fin n → Fin n → ℤ) (eR : Fin n → ℝ) :
    Continuous (nullPhi Q eR) := by
  have h1 : Continuous (fun w => B Q eR w) :=
    (continuous_B_real Q).comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous (fun w => B Q w w) :=
    (continuous_B_real Q).comp (continuous_id.prodMk continuous_id)
  exact ((continuous_const.mul h1).smul continuous_id).sub (h2.smul continuous_const)

private lemma continuousAt_projPerp {n : ℕ} (Q : Fin n → Fin n → ℤ) {z₀ a v : Fin n → ℝ}
    (hvz : B Q v z₀ ≠ 0) : ContinuousAt (projPerp Q z₀ a) v := by
  have h1 : ContinuousAt (fun u => B Q u a) v :=
    ((continuous_B_real Q).comp (continuous_id.prodMk continuous_const)).continuousAt
  have h2 : ContinuousAt (fun u => B Q u z₀) v :=
    ((continuous_B_real Q).comp (continuous_id.prodMk continuous_const)).continuousAt
  exact continuousAt_const.sub ((h1.div h2 hvz).smul continuousAt_const)

lemma exists_nearby_period_with_primitive_iso {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hQpos : ∃ p : Fin 3 → Fin n → ℝ,
      ∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < B Q (∑ k, c k • p k) (∑ k, c k • p k))
    (hQiso : ∃ e : Fin n → ℤ, e ≠ 0 ∧ B Q e e = 0)
    {U : Set (Fin n → ℂ)} (hUopen : IsOpen U)
    {η₀ : Fin n → ℂ} (hη₀U : η₀ ∈ U)
    (hη₀Per : B Q η₀ η₀ = 0 ∧ 0 < (B Q η₀ (star η₀)).re) :
    ∃ (x₂ y₂ : Fin n → ℝ) (α : Fin n → ℤ),
      mkComplex x₂ y₂ ∈ U ∧
      B Q x₂ x₂ = B Q y₂ y₂ ∧ B Q x₂ y₂ = 0 ∧ 0 < B Q x₂ x₂ ∧
      α ≠ 0 ∧ B Q α α = 0 ∧
      B Q (fun i => (α i : ℝ)) x₂ = 0 ∧ B Q (fun i => (α i : ℝ)) y₂ = 0 ∧
      ∀ β : Fin n → ℤ,
        (∃ r : ℝ, (fun i => (β i : ℝ)) = r • (fun i => (α i : ℝ))) → ∃ k : ℤ, β = k • α := by
  let x₀ : Fin n → ℝ := fun i => (η₀ i).re
  let y₀ : Fin n → ℝ := fun i => (η₀ i).im
  have hη₀_eq : mkComplex x₀ y₀ = η₀ := mkComplex_re_im η₀
  have hP0 : B Q x₀ x₀ = B Q y₀ y₀ ∧ B Q x₀ y₀ = 0 ∧ 0 < B Q x₀ x₀ := by
    rw [← hη₀_eq] at hη₀Per
    exact (per_mkComplex_iff hQsymm x₀ y₀).mp hη₀Per
  rcases hP0 with ⟨hxy_eq, hxy_orth, hx0_pos⟩
  have hy0_pos : 0 < B Q y₀ y₀ := by linarith
  obtain ⟨e, he_ne, he_iso⟩ := hQiso
  let eR : Fin n → ℝ := fun i => (e i : ℝ)
  have heR_iso : B Q eR eR = 0 := by rw [B_int_cast_real, he_iso]; simp
  by_cases horth : B Q eR x₀ = 0 ∧ B Q eR y₀ = 0
  · obtain ⟨α, g, hg_pos, he_eq, hα_ne, hα_iso, hα_prim⟩ :=
      exists_primitive_of_ne_zero e he_ne he_iso
    have hgR_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    have heR_smul : eR = (g : ℝ) • (fun i => (α i : ℝ)) := by
      ext i
      have := congr_fun he_eq i
      simp only [eR, Pi.smul_apply, smul_eq_mul] at this ⊢
      exact_mod_cast this
    have hαx : B Q (fun i => (α i : ℝ)) x₀ = 0 := by
      have h1 := horth.1
      rw [heR_smul, B_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgR_ne
    have hαy : B Q (fun i => (α i : ℝ)) y₀ = 0 := by
      have h1 := horth.2
      rw [heR_smul, B_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgR_ne
    exact ⟨x₀, y₀, α, by rwa [hη₀_eq], hxy_eq, hxy_orth, hx0_pos, hα_ne, hα_iso, hαx, hαy, hα_prim⟩
  · obtain ⟨v₀, z₀, hv₀_iso, hv₀_x, hv₀_y, hv₀_z₀, heR_v₀_ne⟩ :=
      exists_real_null_pair hQsymm hQpos hxy_eq hxy_orth hx0_pos heR_iso horth
    let v1 := nullPhi Q eR v₀
    have hv1_eq : v1 = (2 * B Q eR v₀) • v₀ := by simp [v1, nullPhi, hv₀_iso]
    have hv1_z₀ : B Q v1 z₀ = 2 * B Q eR v₀ := by rw [hv1_eq, B_smul_left, hv₀_z₀, mul_one]
    have hv1_z₀_ne : B Q v1 z₀ ≠ 0 := by rw [hv1_z₀]; exact mul_ne_zero two_ne_zero heR_v₀_ne
    have hv1_x : B Q v1 x₀ = 0 := by rw [hv1_eq, B_smul_left, hv₀_x, mul_zero]
    have hv1_y : B Q v1 y₀ = 0 := by rw [hv1_eq, B_smul_left, hv₀_y, mul_zero]
    have hpx_v1 : projPerp Q z₀ x₀ v1 = x₀ := by simp [projPerp, hv1_x]
    have hpy_v1 : projPerp Q z₀ y₀ v1 = y₀ := by simp [projPerp, hv1_y]
    have hgsO_v1 : gsOrth Q x₀ y₀ = y₀ := by simp [gsOrth, hxy_orth]
    have hgsS_v1 : gsScale Q x₀ y₀ = y₀ := by
      simp [gsScale, hgsO_v1, hxy_eq, div_self (ne_of_gt hy0_pos)]
    have hgsC_v1 : gsComplex Q x₀ y₀ = η₀ := by simp [gsComplex, hgsS_v1, hη₀_eq]
    have hcont_phi : ContinuousAt (nullPhi Q eR) v₀ := (continuous_nullPhi Q eR).continuousAt
    have hcont_px : ContinuousAt (fun w => projPerp Q z₀ x₀ (nullPhi Q eR w)) v₀ :=
      continuousAt_comp' (continuousAt_projPerp Q hv1_z₀_ne) hcont_phi
    have hcont_py : ContinuousAt (fun w => projPerp Q z₀ y₀ (nullPhi Q eR w)) v₀ :=
      continuousAt_comp' (continuousAt_projPerp Q hv1_z₀_ne) hcont_phi
    have hcont_pair : ContinuousAt
        (fun w => (projPerp Q z₀ x₀ (nullPhi Q eR w), projPerp Q z₀ y₀ (nullPhi Q eR w))) v₀ :=
      hcont_px.prodMk hcont_py
    have hpair_val : (projPerp Q z₀ x₀ (nullPhi Q eR v₀), projPerp Q z₀ y₀ (nullPhi Q eR v₀)) =
        (x₀, y₀) := Prod.ext hpx_v1 hpy_v1
    have hcont_C : ContinuousAt (fun w =>
        gsComplex Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w))) v₀ := by
      have h1 : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q p.1 p.2)
          (projPerp Q z₀ x₀ (nullPhi Q eR v₀), projPerp Q z₀ y₀ (nullPhi Q eR v₀)) := by
        rw [hpair_val]
        exact continuousAt_gsComplex Q (ne_of_gt hx0_pos) (by rw [hgsO_v1]; exact ne_of_gt hy0_pos)
      exact continuousAt_comp'
        (g := fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q p.1 p.2)
        (f := fun w => (projPerp Q z₀ x₀ (nullPhi Q eR w), projPerp Q z₀ y₀ (nullPhi Q eR w)))
        h1 hcont_pair
    have hcont_Bz : ContinuousAt (fun w => B Q (nullPhi Q eR w) z₀) v₀ :=
      continuousAt_B_real Q hcont_phi continuousAt_const
    have hcont_Bx : ContinuousAt (fun w =>
        B Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ x₀ (nullPhi Q eR w))) v₀ :=
      continuousAt_B_real Q hcont_px hcont_px
    have hcont_O : ContinuousAt (fun w =>
        gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w))) v₀ := by
      have hO : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q p.1 p.2)
          (projPerp Q z₀ x₀ (nullPhi Q eR v₀), projPerp Q z₀ y₀ (nullPhi Q eR v₀)) := by
        rw [hpair_val]
        exact continuousAt_gsOrth Q (ne_of_gt hx0_pos) (y := y₀)
      exact continuousAt_comp'
        (g := fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q p.1 p.2)
        (f := fun w => (projPerp Q z₀ x₀ (nullPhi Q eR w), projPerp Q z₀ y₀ (nullPhi Q eR w)))
        hO hcont_pair
    have hcont_By' : ContinuousAt (fun w =>
        B Q (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w)))
          (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w)))) v₀ :=
      continuousAt_B_real Q hcont_O hcont_O
    have hev : ∀ᶠ w in 𝓝 v₀,
        gsComplex Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w)) ∈ U ∧
        B Q (nullPhi Q eR w) z₀ ≠ 0 ∧
        0 < B Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ x₀ (nullPhi Q eR w)) ∧
        0 < B Q (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w)))
              (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w))) := by
      have h1 : gsComplex Q (projPerp Q z₀ x₀ (nullPhi Q eR v₀))
          (projPerp Q z₀ y₀ (nullPhi Q eR v₀)) ∈ U := by
        change gsComplex Q (projPerp Q z₀ x₀ v1) (projPerp Q z₀ y₀ v1) ∈ U
        rw [hpx_v1, hpy_v1, hgsC_v1]
        exact hη₀U
      have h2 : 0 < B Q (projPerp Q z₀ x₀ (nullPhi Q eR v₀))
          (projPerp Q z₀ x₀ (nullPhi Q eR v₀)) := by
        change 0 < B Q (projPerp Q z₀ x₀ v1) (projPerp Q z₀ x₀ v1)
        rwa [hpx_v1]
      have h3 : 0 < B Q (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR v₀))
          (projPerp Q z₀ y₀ (nullPhi Q eR v₀)))
          (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR v₀))
          (projPerp Q z₀ y₀ (nullPhi Q eR v₀))) := by
        change 0 < B Q (gsOrth Q (projPerp Q z₀ x₀ v1) (projPerp Q z₀ y₀ v1))
          (gsOrth Q (projPerp Q z₀ x₀ v1) (projPerp Q z₀ y₀ v1))
        rwa [hpx_v1, hpy_v1, hgsO_v1]
      exact (hcont_C.eventually (hUopen.mem_nhds h1)).and
        ((hcont_Bz.eventually_ne hv1_z₀_ne).and
          ((hcont_Bx.eventually (Ioi_mem_nhds h2)).and (hcont_By'.eventually (Ioi_mem_nhds h3))))
    obtain ⟨W, hW_sub, hW_open, hv₀W⟩ := mem_nhds_iff.mp hev
    have hdense : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    obtain ⟨q, hqW⟩ := hdense.exists_mem_open hW_open ⟨v₀, hv₀W⟩
    rcases hW_sub hqW with ⟨hqU, hqBz, hqBx, hqBy'⟩
    let wR : Fin n → ℝ := fun i => (q i : ℝ)
    let D : ℕ := ∏ i : Fin n, (q i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
    have hD_real_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    let wZ : Fin n → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hwZ_eq : (fun i => (wZ i : ℝ)) = (D : ℝ) • wR := by
      ext i
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      simp only [wZ, wR, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne, Rat.cast_def (q i)]
      field_simp [hden_ne]
    let αRaw : Fin n → ℤ := (2 * B Q e wZ) • wZ - (B Q wZ wZ) • e
    have hαRaw_real : (fun i => (αRaw i : ℝ)) = ((D : ℝ) * (D : ℝ)) • nullPhi Q eR wR := by
      ext i
      have hBew : ((B Q e wZ : ℤ) : ℝ) = (D : ℝ) * B Q eR wR := by
        rw [← B_int_cast_real Q e wZ, hwZ_eq, B_smul_right]
      have hBww : ((B Q wZ wZ : ℤ) : ℝ) = (D : ℝ) * (D : ℝ) * B Q wR wR := by
        rw [← B_int_cast_real Q wZ wZ, hwZ_eq, B_smul_left, B_smul_right]
        ring
      simp only [αRaw, nullPhi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      have hwZ_i : (wZ i : ℝ) = (D : ℝ) * wR i := congr_fun hwZ_eq i
      rw [hBew, hBww, hwZ_i]
      change 2 * ((D : ℝ) * B Q eR wR) * ((D : ℝ) * wR i) -
          (D : ℝ) * (D : ℝ) * B Q wR wR * eR i =
        (D : ℝ) * (D : ℝ) * (2 * B Q eR wR * wR i - B Q wR wR * eR i)
      ring
    have hαRaw_iso : B Q αRaw αRaw = 0 := by
      simp only [αRaw, B_sub_left, B_sub_right, B_smul_left, B_smul_right,
        B_symm hQsymm wZ e, he_iso, mul_zero]
      ring
    have hαRaw_ne : αRaw ≠ 0 := by
      intro h0
      apply hqBz
      have h1 : ((D : ℝ) * (D : ℝ)) • nullPhi Q eR wR = 0 := by
        rw [← hαRaw_real, h0]
        ext i; simp
      have hD2 : (D : ℝ) * (D : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hD_real_pos) (ne_of_gt hD_real_pos)
      have h2 : nullPhi Q eR wR = 0 := (smul_eq_zero.mp h1).resolve_left hD2
      change B Q (nullPhi Q eR wR) z₀ = 0
      rw [h2, B_zero_left]
    obtain ⟨α, g, hg_pos, hαRaw_eq, hα_ne, hα_iso, hα_prim⟩ :=
      exists_primitive_of_ne_zero αRaw hαRaw_ne hαRaw_iso
    let vq := nullPhi Q eR wR
    let x2 := projPerp Q z₀ x₀ vq
    let y1 := projPerp Q z₀ y₀ vq
    let y2 := gsScale Q x2 y1
    have hvq_z₀ : B Q vq z₀ ≠ 0 := hqBz
    have hvq_x2 : B Q vq x2 = 0 := by
      simp only [x2, projPerp, B_sub_right, B_smul_right]
      field_simp [hvq_z₀]
      ring
    have hvq_y1 : B Q vq y1 = 0 := by
      simp only [y1, projPerp, B_sub_right, B_smul_right]
      field_simp [hvq_z₀]
      ring
    have hvq_y2 : B Q vq y2 = 0 := gsScale_orth_left Q hvq_x2 hvq_y1
    have hα_rel : (g : ℝ) • (fun i => (α i : ℝ)) = ((D : ℝ) * (D : ℝ)) • vq := by
      rw [← hαRaw_real]
      ext i
      have := congr_fun hαRaw_eq i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      exact_mod_cast this.symm
    have hgR_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    have hα_x2 : B Q (fun i => (α i : ℝ)) x2 = 0 := by
      have h1 : B Q ((g : ℝ) • (fun i => (α i : ℝ))) x2 = 0 := by
        rw [hα_rel, B_smul_left, hvq_x2, mul_zero]
      rw [B_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgR_ne
    have hα_y2 : B Q (fun i => (α i : ℝ)) y2 = 0 := by
      have h1 : B Q ((g : ℝ) • (fun i => (α i : ℝ))) y2 = 0 := by
        rw [hα_rel, B_smul_left, hvq_y2, mul_zero]
      rw [B_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgR_ne
    exact ⟨x2, y2, α, hqU, gsScale_norm_eq Q hqBx hqBy', gsScale_orth Q (ne_of_gt hqBx), hqBx,
      hα_ne, hα_iso, hα_x2, hα_y2, hα_prim⟩

/-! Part 5: Baire category generic perturbation inside alpha^perp -/

private lemma exists_orth_sep {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQnd : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    {α β : Fin n → ℤ} (hα_ne : α ≠ 0)
    (hnot : ¬ ∃ r : ℝ, (fun i => (β i : ℝ)) = r • (fun i => (α i : ℝ))) :
    ∃ h : Fin n → ℝ, B Q (fun i => (α i : ℝ)) h = 0 ∧ B Q (fun i => (β i : ℝ)) h ≠ 0 := by
  let αR : Fin n → ℝ := fun i => (α i : ℝ)
  let βR : Fin n → ℝ := fun i => (β i : ℝ)
  have hαR_ne : αR ≠ 0 := by
    intro h0
    apply hα_ne
    ext i
    have := congr_fun h0 i
    exact Int.cast_eq_zero.mp this
  have hex_v0 : ∃ v₀ : Fin n → ℝ, B Q αR v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hαR_ne (hQnd αR hall)
  obtain ⟨v₀, hv₀⟩ := hex_v0
  by_contra hno
  push Not at hno
  apply hnot
  let r : ℝ := B Q βR v₀ / B Q αR v₀
  refine ⟨r, ?_⟩
  have hdiff : βR - r • αR = 0 := by
    refine hQnd _ fun w => ?_
    let h : Fin n → ℝ := w - (B Q αR w / B Q αR v₀) • v₀
    have hh_α : B Q αR h = 0 := by
      simp only [h, B_sub_right, B_smul_right]
      field_simp [hv₀]
      ring
    have hh_β : B Q βR h = 0 := hno h hh_α
    simp only [h, B_sub_right, B_smul_right] at hh_β
    simp only [B_sub_left, B_smul_left, r]
    have : B Q βR w = B Q αR w / B Q αR v₀ * B Q βR v₀ := sub_eq_zero.mp hh_β
    rw [this]
    field_simp [hv₀]
    ring
  exact sub_eq_zero.mp hdiff

lemma baire_generic_in_perp {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hQnd : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    {U : Set (Fin n → ℂ)} (hUopen : IsOpen U)
    {x₂ y₂ : Fin n → ℝ} {α : Fin n → ℤ}
    (hmemU : mkComplex x₂ y₂ ∈ U)
    (hxy_eq : B Q x₂ x₂ = B Q y₂ y₂) (hxy_orth : B Q x₂ y₂ = 0) (hx₂_pos : 0 < B Q x₂ x₂)
    (hα_ne : α ≠ 0) (hα_iso : B Q α α = 0)
    (hα_x : B Q (fun i => (α i : ℝ)) x₂ = 0) (hα_y : B Q (fun i => (α i : ℝ)) y₂ = 0)
    (hα_prim : ∀ β : Fin n → ℤ,
      (∃ r : ℝ, (fun i => (β i : ℝ)) = r • (fun i => (α i : ℝ))) → ∃ k : ℤ, β = k • α) :
    ∃ η ∈ U, (B Q η η = 0 ∧ 0 < (B Q η (star η)).re) ∧
      ∃ α' : Fin n → ℤ, α' ≠ 0 ∧ B Q α' α' = 0 ∧
        ∀ β : Fin n → ℤ, B Q (fun i => (β i : ℂ)) η = 0 ↔ ∃ k : ℤ, β = k • α' := by
  let αR : Fin n → ℝ := fun i => (α i : ℝ)
  let Wset : Set (Fin n → ℝ) := { u | B Q αR u = 0 }
  have hW_closed : IsClosed Wset :=
    isClosed_eq ((continuous_B_real Q).comp (continuous_const.prodMk continuous_id)) continuous_const
  let _ : CompleteSpace Wset := hW_closed.completeSpace_coe
  let z0 : Wset := ⟨0, B_zero_right Q αR⟩
  let shift (p : Wset × Wset) : (Fin n → ℝ) × (Fin n → ℝ) := (x₂ + p.1.1, y₂ + p.2.1)
  have hshift0 : shift (z0, z0) = (x₂, y₂) := by simp [shift, z0]
  have hcont_shift : Continuous shift :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_const.add (continuous_subtype_val.comp continuous_snd))
  have hy₂_pos : 0 < B Q y₂ y₂ := by linarith
  have hgsO0 : gsOrth Q x₂ y₂ = y₂ := by simp [gsOrth, hxy_orth]
  have hgsS0 : gsScale Q x₂ y₂ = y₂ := by
    simp [gsScale, hgsO0, hxy_eq, div_self (ne_of_gt hy₂_pos)]
  have hgsC0 : gsComplex Q x₂ y₂ = mkComplex x₂ y₂ := by simp [gsComplex, hgsS0]
  have hcont_G : ContinuousAt (fun p : Wset × Wset => gsComplex Q (shift p).1 (shift p).2) (z0, z0) := by
    have h1 : ContinuousAt (fun q : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q q.1 q.2)
        (shift (z0, z0)) := by
      rw [hshift0]
      exact continuousAt_gsComplex Q (ne_of_gt hx₂_pos) (by rw [hgsO0]; exact ne_of_gt hy₂_pos)
    exact continuousAt_comp' (g := fun q : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q q.1 q.2)
      h1 hcont_shift.continuousAt
  have hcont_BX : Continuous (fun p : Wset × Wset => B Q (shift p).1 (shift p).1) :=
    (continuous_B_real Q).comp ((continuous_fst.comp hcont_shift).prodMk (continuous_fst.comp hcont_shift))
  have hcont_O : ContinuousAt (fun p : Wset × Wset => gsOrth Q (shift p).1 (shift p).2) (z0, z0) := by
    have hO : ContinuousAt (fun q : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q q.1 q.2)
        (shift (z0, z0)) := by
      rw [hshift0]
      exact continuousAt_gsOrth Q (ne_of_gt hx₂_pos) (y := y₂)
    exact continuousAt_comp' (g := fun q : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q q.1 q.2)
      hO hcont_shift.continuousAt
  have hcont_BY' : ContinuousAt (fun p : Wset × Wset =>
      B Q (gsOrth Q (shift p).1 (shift p).2) (gsOrth Q (shift p).1 (shift p).2)) (z0, z0) :=
    continuousAt_B_real Q hcont_O hcont_O
  have hev0 : ∀ᶠ p in 𝓝 (z0, z0),
      gsComplex Q (shift p).1 (shift p).2 ∈ U ∧
      0 < B Q (shift p).1 (shift p).1 ∧
      0 < B Q (gsOrth Q (shift p).1 (shift p).2) (gsOrth Q (shift p).1 (shift p).2) := by
    have h1 : gsComplex Q (shift (z0, z0)).1 (shift (z0, z0)).2 ∈ U := by
      rw [hshift0, hgsC0]; exact hmemU
    have h2 : 0 < B Q (shift (z0, z0)).1 (shift (z0, z0)).1 := by rw [hshift0]; exact hx₂_pos
    have h3 : 0 < B Q (gsOrth Q (shift (z0, z0)).1 (shift (z0, z0)).2)
        (gsOrth Q (shift (z0, z0)).1 (shift (z0, z0)).2) := by
      rw [hshift0, hgsO0]; exact hy₂_pos
    exact (hcont_G.eventually (hUopen.mem_nhds h1)).and
      ((hcont_BX.continuousAt.eventually (Ioi_mem_nhds h2)).and
        (hcont_BY'.eventually (Ioi_mem_nhds h3)))
  obtain ⟨V₀, hV₀_sub, hV₀_open, hz0V₀⟩ := mem_nhds_iff.mp hev0
  let Bad := { β : Fin n → ℤ // ¬ ∃ k : ℤ, β = k • α }
  let O (b : Bad) : Set (Wset × Wset) := { p | B Q (fun i => (b.1 i : ℝ)) (shift p).1 ≠ 0 }
  have hO_open : ∀ b : Bad, IsOpen (O b) := fun b =>
    isOpen_ne.preimage ((continuous_B_real Q).comp
      (continuous_const.prodMk (continuous_fst.comp hcont_shift)))
  have hO_dense : ∀ b : Bad, Dense (O b) := by
    intro b
    have hnotR : ¬ ∃ r : ℝ, (fun i => (b.1 i : ℝ)) = r • αR := fun hr => b.2 (hα_prim b.1 hr)
    obtain ⟨h, hh_α, hh_β⟩ := exists_orth_sep hQnd hα_ne hnotR
    rw [Metric.dense_iff]
    intro p ε hε
    by_cases hp : p ∈ O b
    · exact ⟨p, Metric.mem_ball_self hε, hp⟩
    · have hp0 : B Q (fun i => (b.1 i : ℝ)) (shift p).1 = 0 := not_not.mp hp
      let t : ℝ := ε / (2 * (‖h‖ + 1))
      have ht_pos : 0 < t := div_pos hε (by positivity)
      have ht_norm : ‖t • h‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have h1 : ‖h‖ < ‖h‖ + 1 := lt_add_one ‖h‖
        have hden : 0 < 2 * (‖h‖ + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith
      let u' : Wset := ⟨p.1.1 + t • h, by
        change B Q αR (p.1.1 + t • h) = 0
        rw [B_add_right, B_smul_right, p.1.2, hh_α, mul_zero, add_zero]⟩
      refine ⟨(u', p.2), ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        change dist (p.1.1 + t • h) p.1.1 < ε
        simpa [dist_eq_norm] using ht_norm
      · change B Q (fun i => (b.1 i : ℝ)) (x₂ + (p.1.1 + t • h)) ≠ 0
        have heq : x₂ + (p.1.1 + t • h) = (shift p).1 + t • h := by simp [shift, add_assoc]
        rw [heq, B_add_right, B_smul_right, hp0, zero_add]
        exact mul_ne_zero (ne_of_gt ht_pos) hh_β
  have hdense_inter : Dense (⋂ b : Bad, O b) := dense_iInter_of_isOpen hO_open hO_dense
  obtain ⟨p, hpV₀, hpO⟩ := hdense_inter.inter_open_nonempty V₀ hV₀_open ⟨(z0, z0), hz0V₀⟩
  rcases hV₀_sub hpV₀ with ⟨hpU, hpBX, hpBY'⟩
  have hα_X : B Q αR (shift p).1 = 0 := by
    change B Q αR (x₂ + p.1.1) = 0
    rw [B_add_right, p.1.2, add_zero]
    exact hα_x
  have hα_Y0 : B Q αR (shift p).2 = 0 := by
    change B Q αR (y₂ + p.2.1) = 0
    rw [B_add_right, p.2.2, add_zero]
    exact hα_y
  have hα_Y : B Q αR (gsScale Q (shift p).1 (shift p).2) = 0 := gsScale_orth_left Q hα_X hα_Y0
  refine ⟨gsComplex Q (shift p).1 (shift p).2, hpU,
    (per_mkComplex_iff hQsymm (shift p).1 (gsScale Q (shift p).1 (shift p).2)).mpr
      ⟨gsScale_norm_eq Q hpBX hpBY', gsScale_orth Q (ne_of_gt hpBX), hpBX⟩,
    α, hα_ne, hα_iso, fun β => ?_⟩
  constructor
  · intro hβ0
    by_contra hnot
    have hmem : p ∈ O ⟨β, hnot⟩ := Set.mem_iInter.mp hpO ⟨β, hnot⟩
    have hre : B Q (fun i => (β i : ℝ)) (shift p).1 = 0 := by
      have h1 := (B_real_mkComplex_eq_zero_iff Q (fun i => (β i : ℝ))
        (shift p).1 (gsScale Q (shift p).1 (shift p).2)).mp
      have hcast : (fun i => ((β i : ℝ) : ℂ)) = (fun i => (β i : ℂ)) := by ext i; simp
      rw [hcast] at h1
      exact (h1 hβ0).1
    exact hmem hre
  · rintro ⟨k, rfl⟩
    have hcast : (fun i => (((k • α) i : ℤ) : ℂ)) = (k : ℂ) • (fun i => (α i : ℂ)) := by
      ext i; simp
    rw [hcast, B_smul_left]
    have hα0 : B Q (fun i => (α i : ℂ)) (gsComplex Q (shift p).1 (shift p).2) = 0 := by
      have h1 := (B_real_mkComplex_eq_zero_iff Q αR (shift p).1
        (gsScale Q (shift p).1 (shift p).2)).mpr ⟨hα_X, hα_Y⟩
      have hcast' : (fun i => (αR i : ℂ)) = (fun i => (α i : ℂ)) := by ext i; simp [αR]
      rwa [hcast'] at h1
    rw [hα0, mul_zero]

end

end OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1.H2
  dsimp
  intro n Q hQsymm hQnd hQpos hQiso U hUopen ⟨η₀, hη₀U, hη₀Per⟩
  obtain ⟨x₂, y₂, α, hmemU, hxy_eq, hxy_orth, hx₂_pos, hα_ne, hα_iso, hα_x, hα_y, hα_prim⟩ :=
    OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H2.exists_nearby_period_with_primitive_iso
      hQsymm hQpos hQiso hUopen hη₀U hη₀Per
  exact OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H2.baire_generic_in_perp
    hQsymm hQnd hUopen hmemU hxy_eq hxy_orth hx₂_pos hα_ne hα_iso hα_x hα_y hα_prim
